//! One open file (`toolchain/lsp.md`, 編集に対する再検査): its text, and what each command of it came to.
//!
//! After an edit the text is read again as far as the edit reaches (`shomei_elab::front::again`).  A command that was
//! not read again keeps what was found of it, unless something it read of the environment is not what it was: what each
//! command reads is recorded, and so is what a command that changed declares now and declared before
//! (`shomei_elab::reads`).  An edit in the proof of a theorem changes nothing for the commands after it: only the
//! theorem is elaborated again, and that from the state before the tactic that was edited
//! (`shomei_elab::elab::steps`).
//!
//! The elaborator and the kernel stand somewhere in the file each.  Going back is going back to a state that was kept;
//! going on takes the commands on the way up again: a theorem as it was made, without its proof being elaborated.
//! The kernel holds theorems as statements: whether a proof is right is asked of the proof alone, and no declaration
//! can observe it.  A theorem whose proof is in error is there for the ones after it, as in Lean; the error stands
//! where it is.
use super::settle;
use crate::kernel::{Checker, Mark, Outcome};
use crate::proofs::readable;
use crate::server::{Loaded, is_cutoff};
use crate::statements::{first_line, innermost, is_example, is_theorem, kind_name, span, without_proof};
use rustc_hash::FxHashSet;
use shomei_elab::driver::{FileElab, ImportOf, Outcome as Made, Syntax};
use shomei_elab::editor::{Point, Said, Weight};
use shomei_elab::elab::display_info::Recorded;
use shomei_elab::front::again::{ReadCommand, Reading};
use shomei_elab::modules::Exported;
use shomei_elab::name::Name;
use shomei_elab::parse::stx::Stx;
use shomei_elab::reads::{self, Arrived, ReadSet};
use shomei_elab::record::Record;
use shomei_store::env::View;
use shomei_store::{Decl, NameId};
use std::ops::Range;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

/// How many states of proofs are kept.
const KEPT_STATES: usize = 4000;

/// Something to tell the reader of the file.
#[derive(Clone, Debug, PartialEq)]
pub struct Report {
    pub weight: Weight,
    /// Where, in bytes of the text.
    pub range: Range<usize>,
    pub message: String,
    /// A tag for what is not an error of the file: `unsupported`, `depends`, `cutoff`, `undecided`.
    pub code: Option<&'static str>,
}

/// What a command gives the ones after it.
#[derive(Clone, Debug, Default, PartialEq)]
struct Effect {
    /// The constants a source can name, as they are seen: a theorem without its proof.
    decls: Vec<Decl>,
    /// What the environment holds about them.
    records: Vec<Record>,
    /// The attributes of the declaration, as written: some last as long as their section and leave no record.
    attributes: String,
    /// The command changes the scope of the ones after it.
    scope: bool,
}

/// What was found of a command.
struct Done {
    effect: Effect,
    reads: ReadSet,
    /// In the text the command was read in.
    reports: Vec<Report>,
    /// What the kernel holds of it, and the elaborator takes up again: none for what is elaborated again.
    decls: Vec<Decl>,
    adoptable: bool,
    /// Something in it is not supported.
    unsupported: bool,
    /// What it would have declared, had it been supported: its name as written, and with its namespace.
    absent: Vec<String>,
    /// How many tactics were taken from kept states, and how many were run.
    steps: (usize, usize),
}

/// A command of the text.
struct Slot {
    command: Arc<ReadCommand>,
    shift: i64,
    /// The text it was read in: its syntax has its places there.
    text: Arc<str>,
    done: Option<Done>,
    /// What stood here before the edit gave the commands after it; none: nothing stood here.
    was: Option<Vec<Effect>>,
    /// What changed before this command and is not looked at yet.
    arrives: Arrived,
    shown: Option<Arc<Recorded>>,
}

/// The elaborator and the kernel, each before a command of the file.
struct State {
    env: Arc<shomei_store::env::Env>,
    elab: FileElab,
    checker: Checker,
    everything: View,
    elab_at: usize,
    kernel_at: usize,
    /// The elaborator's states before the commands so far, with the number of the environment there.
    points: Vec<(Point, u64)>,
    marks: Vec<Mark>,
    /// The number of the environment the elaborator is at.
    place: u64,
}

/// What was done since the document was asked last, for tests and for the log.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Work {
    /// Commands the reader read.
    pub read: usize,
    /// Commands elaborated with a verdict.
    pub checked: usize,
    /// Commands taken up again on the way to one.
    pub replayed: usize,
    /// Tactics taken from kept states, and run.
    pub taken: usize,
    pub run: usize,
}

pub struct Document {
    loaded: Loaded,
    module: String,
    options: Vec<(String, String)>,
    text: Arc<str>,
    reading: Option<Reading>,
    state: Option<State>,
    /// Why there is no state: the header does not read, or an import is not there.
    header: Vec<Report>,
    slots: Vec<Slot>,
    /// The first command that is not known to stand as it is.
    next: usize,
    arrived: Arrived,
    pub work: Work,
}

/// What came of a step ([`Document::advance`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Advance {
    /// Every command is done.
    Finished,
    /// One more command is done.
    Going,
    /// The command was stopped: it is as it was.
    Stopped,
}

/// A name declared in the file.
#[derive(Clone, Debug)]
pub struct Symbol {
    pub name: String,
    pub kind: String,
    pub range: Range<usize>,
    pub selection: Range<usize>,
}

/// What a constant of the file is, for hovering.
#[derive(Clone, Debug)]
pub struct Hover {
    pub range: Range<usize>,
    pub name: String,
    pub ty: String,
    pub constant: bool,
}

impl Document {
    /// A file of the module `module`, without text yet, on the environment of the pack at `pack`.
    pub fn open(pack: &std::path::Path, module: &str, options: Vec<(String, String)>) -> Result<Document, String> {
        Ok(Document::new(Loaded::open(pack)?, module, options))
    }

    /// Do every command that is not done.
    pub fn finish(&mut self) {
        let never = Arc::new(AtomicBool::new(false));
        while self.advance(&never) != Advance::Finished {}
    }

    pub(crate) fn new(loaded: Loaded, module: &str, options: Vec<(String, String)>) -> Document {
        Document {
            loaded,
            module: module.to_string(),
            options,
            text: "".into(),
            reading: None,
            state: None,
            header: Vec::new(),
            slots: Vec::new(),
            next: 0,
            arrived: Arrived::default(),
            work: Work::default(),
        }
    }

    pub fn text(&self) -> &Arc<str> {
        &self.text
    }

    /// The text is `text` now.
    pub fn edit(&mut self, text: &str) {
        let previous = self.reading.take();
        let reading = self.loaded.session.read_again(&self.module, text, previous.as_ref());
        self.work.read += reading.read;
        self.text = text.into();
        let same_header = previous.as_ref().is_some_and(|p| p.imports() == reading.imports() && p.is_module() == reading.is_module()) && self.state.is_some();
        if !same_header {
            self.slots.clear();
            self.state = None;
            self.arrived = Arrived::default();
        }
        // The commands that stand: the first ones as they are, the last ones moved.
        let new = reading.commands();
        let old = std::mem::take(&mut self.slots);
        let first = old.iter().zip(new).take_while(|(slot, (command, shift))| Arc::ptr_eq(&slot.command, command) && slot.shift == *shift).count();
        let most = old.len().min(new.len()) - first;
        let last = old.iter().rev().zip(new.iter().rev()).take(most).take_while(|(slot, (command, _))| Arc::ptr_eq(&slot.command, command)).count();
        let (gone_to, new_to) = (old.len() - last, new.len() - last);
        let (mut gone, mut effects) = (Arrived::default(), Vec::new());
        let mut slots = Vec::with_capacity(new.len());
        for (i, mut slot) in old.into_iter().enumerate() {
            if i < first {
                slots.push(slot);
            } else if i < gone_to {
                // What it gave when the commands after it were elaborated.
                merge(&mut gone, std::mem::take(&mut slot.arrives));
                effects.extend(slot.was.take().or_else(|| slot.done.take().map(|d| vec![d.effect])).unwrap_or_default());
            } else {
                if i == gone_to {
                    for (command, shift) in &new[first..new_to] {
                        slots.push(Slot { command: command.clone(), shift: *shift, text: self.text.clone(), done: None, was: None, arrives: Arrived::default(), shown: None });
                    }
                }
                slot.shift = new[slots.len()].1;
                slots.push(slot);
            }
        }
        for (command, shift) in new.iter().skip(slots.len()) {
            slots.push(Slot { command: command.clone(), shift: *shift, text: self.text.clone(), done: None, was: None, arrives: Arrived::default(), shown: None });
        }
        self.slots = slots;
        // One command for one: compared when the new one is done.  Otherwise what the old ones gave is gone.
        if new_to - first == 1 && gone_to > first {
            self.slots[first].was = Some(effects);
        } else {
            let names = self.loaded.session.names();
            for effect in &effects {
                arrive(&mut gone, effect, names);
            }
        }
        if self.next > first {
            // What had changed before a command not looked at again yet: the ones before `next` stand.
            let ahead = std::mem::take(&mut self.arrived);
            let at = if self.next >= gone_to { self.next - gone_to + new_to } else { first };
            if let Some(slot) = self.slots.get_mut(at) {
                merge(&mut slot.arrives, ahead);
            }
            self.next = first;
        }
        if let Some(slot) = self.slots.get_mut(first) {
            merge(&mut slot.arrives, gone);
        }
        if let Some(state) = &mut self.state {
            state.forget_after(first, gone_to - first == 1 && new_to - first == 1);
        }
        self.reading = Some(reading);
        if self.state.is_none() {
            self.begin();
        }
    }

    /// The elaborator at the beginning of the file.
    fn begin(&mut self) {
        self.next = 0;
        self.header.clear();
        let reading = self.reading.as_ref().expect("a text was read");
        let mut imports: Vec<ImportOf> = reading.imports().iter().map(|i| ImportOf { module: i.module.clone(), public: i.exported, all: i.all, meta: meta_import(&self.text, &i.module, i.exported) }).collect();
        if !imports.iter().any(|i| i.module == "Init") && !self.text.trim_start().starts_with("prelude") {
            imports.insert(0, ImportOf { module: "Init".into(), public: true, all: false, meta: false });
        }
        let env = &self.loaded.env;
        let missing: Vec<&str> = imports.iter().map(|i| i.module.as_str()).filter(|m| env.store.names.find_dotted(m).is_none_or(|n| env.module_index(n).is_none())).collect();
        if !missing.is_empty() {
            for module in missing {
                let at = self.text.find(module).unwrap_or(0);
                self.header.push(Report {
                    weight: Weight::Error,
                    range: at..at + module.len().min(self.text.len() - at),
                    message: format!("the module {module} is not in the environment that is open: nothing after the imports is checked"),
                    code: None,
                });
            }
            return;
        }
        let made = FileElab::new(env.clone(), self.loaded.info.clone(), &self.module, reading.is_module(), &imports, &self.text, &self.options)
            .and_then(|elab| Ok((elab, Checker::new(env.clone())?)));
        match made {
            Ok((mut elab, checker)) => {
                elab.keep_steps(KEPT_STATES);
                self.state = Some(State { env: env.clone(), elab, checker, everything: View::everything(env.module_count()), elab_at: 0, kernel_at: 0, points: Vec::new(), marks: Vec::new(), place: 1 });
            }
            Err(message) => self.header.push(Report { weight: Weight::Error, range: 0..0, message, code: None }),
        }
    }

    /// How many commands the text has, and how many of the first are done.
    pub fn progress(&self) -> (usize, usize) {
        (self.slots.len(), if self.state.is_some() { self.next } else { self.slots.len() })
    }

    /// Where the first command that is not done begins.
    pub fn done_to(&self) -> usize {
        match self.slots.get(self.next) {
            Some(_) if self.state.is_some() => self.range(self.next).start,
            _ => self.text.len(),
        }
    }

    /// Do the next command.  `stop`: a flag that ends it when raised.
    pub fn advance(&mut self, stop: &Arc<AtomicBool>) -> Advance {
        if self.state.is_none() || self.next == self.slots.len() {
            self.arrived = Arrived::default();
            return Advance::Finished;
        }
        let i = self.next;
        merge(&mut self.arrived, std::mem::take(&mut self.slots[i].arrives));
        let met = self.slots[i].done.as_ref().is_some_and(|d| d.reads.meets(&self.arrived));
        if self.slots[i].done.is_none() || met {
            // What it was made in is not what it was.
            if let Some(done) = self.slots[i].done.take() {
                self.slots[i].was = Some(vec![done.effect]);
            }
            shomei_elab::lsp::set_limits(None, Some(stop.clone()));
            let found = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.check(i)));
            let cut = shomei_elab::lsp::was_cut();
            shomei_elab::lsp::set_limits(None, None);
            let done = match found {
                Ok(done) if !cut => done,
                Ok(_) => return Advance::Stopped,
                Err(_) => {
                    // The state is not to be trusted after a panic: the commands before are taken up again.
                    self.state = None;
                    self.begin();
                    self.next = i;
                    let (start, end) = span(&self.slots[i].command.command.stx).unwrap_or_default();
                    let report = Report { weight: Weight::Error, range: start..end, message: "Shomei stopped on this command with a panic".into(), code: Some("panic") };
                    Done { effect: Effect::default(), reads: ReadSet::default(), reports: vec![report], decls: Vec::new(), adoptable: true, unsupported: false, absent: Vec::new(), steps: (0, 0) }
                }
            };
            self.work.checked += 1;
            (self.work.taken, self.work.run) = (self.work.taken + done.steps.0, self.work.run + done.steps.1);
            let slot = &mut self.slots[i];
            let was = slot.was.take();
            let same = !met && was.as_ref().is_some_and(|was| was.len() == 1 && !was[0].scope && was[0] == done.effect);
            if !same {
                let names = self.loaded.session.names();
                for effect in was.iter().flatten().chain([&done.effect]) {
                    arrive(&mut self.arrived, effect, names);
                }
            }
            slot.done = Some(done);
            slot.shown = None;
        }
        self.next += 1;
        Advance::Going
    }

    fn range(&self, i: usize) -> Range<usize> {
        self.reading.as_ref().expect("a text was read").range(i)
    }

    /// The command as the elaborator is given it.
    fn syntax(&self, i: usize) -> (Stx, Syntax) {
        let command = &self.slots[i].command.command;
        (command.stx.clone(), Some(Arc::new(command.syntax.clone())))
    }

    /// Bring the elaborator before the command `i`: every one before it is done.
    fn stand_before(&mut self, i: usize) {
        let state = self.state.as_mut().expect("the file has a state");
        if state.elab_at > i {
            state.elab.return_to(&state.points[i].0);
            state.place = state.points[i].1;
            state.points.truncate(i + 1);
            state.elab_at = i;
        }
        while self.state.as_ref().expect("the file has a state").elab_at < i {
            self.keep_point();
            let at = self.state.as_ref().expect("the file has a state").elab_at;
            self.take_up(at);
        }
        self.keep_point();
    }

    fn keep_point(&mut self) {
        let state = self.state.as_mut().expect("the file has a state");
        if state.points.len() == state.elab_at {
            let point = state.elab.point();
            state.points.push((point, state.place));
        }
    }

    /// Take up the command `at`, which was done before, where the elaborator is.
    fn take_up(&mut self, at: usize) {
        self.work.replayed += 1;
        let (stx, syntax) = self.syntax(at);
        let slot = &self.slots[at];
        let done = slot.done.as_ref().expect("a command before the one asked about is done");
        let state = self.state.as_mut().expect("the file has a state");
        state.elab.enter_text(&slot.text);
        let mut adopted = false;
        if done.adoptable {
            let consts: Vec<_> = done.decls.iter().flat_map(|d| d.consts().iter().filter_map(|c| shomei_elab::env::const_of_decl(d, c.name.into(), false)).collect::<Vec<_>>()).map(|c| (c, Exported::AsIs)).collect();
            adopted = state.elab.adopt(&stx, consts, &done.effect.records).is_ok();
        }
        if !adopted {
            state.elab.enter_place(state.place);
            reads::begin();
            if !done.unsupported {
                state.elab.command(&stx, syntax);
            } else if let Some(stub) = without_proof(state.elab.names(), &stx) {
                state.elab.command(&stub, syntax);
            }
            reads::take();
        }
        state.elab.said();
        state.place = after(state.place, &slot.text[slot.command.command.start as usize..slot.command.command.end as usize], adopted);
        state.elab_at = at + 1;
    }

    /// Bring the kernel before the command `i`.
    fn kernel_before(&mut self, i: usize) {
        let state = self.state.as_mut().expect("the file has a state");
        if state.kernel_at > i {
            state.rewind_kernel(i);
        }
        while state.kernel_at < i {
            if state.marks.len() == state.kernel_at {
                state.marks.push(state.checker.mark());
            }
            for decl in &self.slots[state.kernel_at].done.as_ref().expect("a command before the one asked about is done").decls {
                state.checker.check(&state.everything, &as_statement(decl));
            }
            state.kernel_at += 1;
        }
        if state.marks.len() == state.kernel_at {
            state.marks.push(state.checker.mark());
        }
    }

    /// Elaborate the command `i` and have the kernel judge what it made.
    fn check(&mut self, i: usize) -> Done {
        self.stand_before(i);
        let (stx, syntax) = self.syntax(i);
        let slot = &self.slots[i];
        let (read, text, part) = (slot.command.reads(), slot.text.clone(), slot.command.command.start as usize..slot.command.command.end as usize);
        let one = slot.was.clone();
        let state = self.state.as_mut().expect("the file has a state");
        let (theorem, attributes, only_declares) = {
            let names = state.elab.names();
            let inner = innermost(names, &stx);
            let kind = kind_name(names, inner);
            let declares = matches!(kind.as_str(), "Lean.Parser.Command.declaration" | "lemma");
            // declModifiers: the documentation, then the attributes.
            let attributes = inner.args().first().and_then(|m| m.args().get(1)).filter(|_| declares).and_then(span).map(|(a, b)| text[a..b].to_string()).unwrap_or_default();
            // What else stands before the declaration (`open … in`) is over with it.
            (is_theorem(names, inner), attributes, declares)
        };
        state.elab.enter_text(&text);
        state.elab.enter_place(state.place);
        let records = state.elab.records();
        reads::begin();
        let mut outcome = state.elab.command(&stx, syntax.clone());
        let read_set = reads::take();
        let steps = state.elab.steps();
        let mut said = state.elab.said();
        if shomei_elab::lsp::was_cut() {
            state.elab_at = i + 1;
            self.stand_before(i);
            return Done { effect: Effect::default(), reads: read_set, reports: Vec::new(), decls: Vec::new(), adoptable: false, unsupported: false, absent: Vec::new(), steps };
        }
        let mut reports = Vec::new();
        let mut absent = Vec::new();
        let unsupported = std::mem::take(&mut outcome.unsupported);
        let left_out = !unsupported.is_empty() || outcome.errors.iter().any(|e| e.starts_with("command not supported"));
        if left_out {
            let (start, end) = span(&stx).unwrap_or_default();
            let what = unsupported.first().cloned().unwrap_or_else(|| "this command".into());
            reports.push(Report { weight: Weight::Warning, range: start..head_end(&text, start, end), message: format!("not checked: Shomei does not support {}", first_line(&what)), code: Some("unsupported") });
            said.clear();
            // The statement of a theorem stands by itself when it is elaborated without the proof.
            state.elab.return_to(&state.points[i].0);
            let stub = theorem.then(|| without_proof(state.elab.names(), &stx)).flatten();
            outcome = match stub {
                Some(stub) => {
                    let made = state.elab.command(&stub, syntax);
                    state.elab.said();
                    if !made.errors.is_empty() || !made.unsupported.is_empty() {
                        state.elab.return_to(&state.points[i].0);
                        Made { consts: Vec::new(), errors: Vec::new(), unsupported: Vec::new() }
                    } else {
                        made
                    }
                }
                None => Made { consts: Vec::new(), errors: Vec::new(), unsupported: Vec::new() },
            };
            if let Some(declared) = crate::statements::declared_ident(state.elab.names(), &stx) {
                let own = state.elab.names().display(declared).to_string();
                let ns = state.elab.namespace();
                absent = if ns.is_empty() { vec![own] } else { vec![format!("{ns}.{own}"), own] };
            }
        }
        // A command that does not read to its end says so; what is elaborated of it is for the ones after it.
        if !read {
            said.retain(|s| s.weight != Weight::Error);
        }
        let failed = !outcome.errors.is_empty() || left_out || !read;
        let consts = state.elab.declarations(&outcome.consts);
        let mut decls: Vec<Decl> = Vec::new();
        let whole = consts.iter().all(Option::is_some);
        for (constant, decl) in outcome.consts.iter().zip(consts) {
            match decl {
                Some(decl) => decls.push(decl),
                None if failed => {}
                None => {
                    let (start, end) = span(&stx).unwrap_or_default();
                    let name = state.elab.display(constant.name);
                    reports.push(Report { weight: Weight::Warning, range: start..head_end(&text, start, end), message: format!("not checked: the kernel is not given `{name}` (a declaration of this kind is not checked here yet)"), code: Some("unsupported") });
                }
            }
        }
        let made = state.elab.records_since(records).iter().filter(|r| !matches!(r, Record::DeclRanges { .. })).cloned().collect::<Vec<_>>();
        let effect = Effect {
            decls: decls.iter().filter(|d| !theorem || !state.elab.is_internal_name(d.main_name())).map(as_statement).collect(),
            records: made,
            attributes: attributes.clone(),
            scope: !only_declares,
        };
        state.elab_at = i + 1;
        state.place = after(state.place, &text[part], false);
        for said in said {
            reports.push(report(&text, said));
        }
        // The kernel.
        let judged = whole && !failed;
        let same = one.is_some_and(|was| was.len() == 1 && was[0] == effect && !effect.scope);
        let mut verdict: Option<(String, Weight, &'static str)> = None;
        if theorem && same && state.kernel_at > i {
            // It holds the statement already: the proof is asked about apart, under names of its own.
            if judged {
                let own: Vec<NameId> = outcome.consts.iter().map(|c| c.name.id()).collect();
                let apart = state.elab.declarations_apart(&outcome.consts, &own, "edited");
                let mark = state.checker.mark();
                for decl in apart.into_iter().flatten() {
                    verdict = judge(state.checker.check(&state.everything, &decl));
                    if verdict.is_some() {
                        break;
                    }
                }
                if state.checker.rewind(&mark).is_err() {
                    state.restart_kernel();
                }
            }
        } else {
            self.kernel_before(i);
            let state = self.state.as_mut().expect("the file has a state");
            let mark = state.checker.mark();
            if judged {
                for decl in &decls {
                    verdict = judge(state.checker.check(&state.everything, decl));
                    if verdict.is_some() {
                        break;
                    }
                }
            }
            // The ones after it take a theorem as its statement, whatever came of its proof.
            if !judged || verdict.is_some() || theorem {
                let _ = state.checker.rewind(&mark);
                for decl in &decls {
                    state.checker.check(&state.everything, &as_statement(decl));
                }
            }
            state.kernel_at = i + 1;
        }
        if let Some((message, weight, code)) = verdict {
            let (start, end) = span(&stx).unwrap_or_default();
            reports.push(Report { weight, range: start..head_end(&text, start, end), message, code: Some(code) });
        }
        for report in &mut reports {
            if is_cutoff(&report.message) {
                report.code = Some("cutoff");
            }
        }
        let state = self.state.as_ref().expect("the file has a state");
        // A theorem without attributes is what its declarations and its records say.
        let adoptable = theorem && attributes.is_empty() && !left_out && whole && !decls.is_empty() && !self.reading.as_ref().is_some_and(Reading::is_module) && !stands_in(state.elab.names(), &stx);
        // An error about a name that an unsupported command would have declared is not the file's.
        let depends = |read: &ReadSet| -> Option<String> {
            let absent: FxHashSet<&str> = self.slots[..i].iter().filter_map(|s| s.done.as_ref()).filter(|d| d.effect.decls.is_empty()).flat_map(|d| d.absent.iter().map(String::as_str)).collect();
            if absent.is_empty() {
                return None;
            }
            let mut found: Vec<String> = read.names.iter().map(|n| state.elab.display(*n)).filter(|n| absent.contains(n.as_str())).collect();
            found.sort();
            found.pop()
        };
        if reports.iter().any(|r| r.weight == Weight::Error)
            && let Some(name) = depends(&read_set)
        {
            for report in reports.iter_mut().filter(|r| r.weight == Weight::Error) {
                report.weight = Weight::Warning;
                report.code = Some("depends");
                report.message = format!("not checked: this depends on `{name}`, which Shomei does not support here ({})", first_line(&report.message));
            }
        }
        Done { effect, reads: read_set, reports, decls, adoptable, unsupported: left_out, absent, steps }
    }

    /// Everything there is to tell of the text so far, in the order of the text.
    pub fn reports(&self) -> Vec<Report> {
        let mut out = self.header.clone();
        if let Some(reading) = &self.reading {
            out.extend(reading.parse_errors(0).into_iter().map(|(at, message)| {
                let at = (at as usize).min(self.text.len());
                Report { weight: Weight::Error, range: at..at, message, code: None }
            }));
        }
        for slot in self.slots.iter().take(self.next) {
            for report in slot.done.iter().flat_map(|d| &d.reports) {
                let moved = |at: usize| (at as i64 + slot.shift).max(0) as usize;
                out.push(Report { range: moved(report.range.start)..moved(report.range.end), ..report.clone() });
            }
        }
        out.sort_by_key(|r| (r.range.start, r.range.end));
        out
    }

    /// What to ask the host of the commands Shomei does not support, all but the ones `known` has: none when there is
    /// nothing to ask, or the file is a `module`, which is not asked about.
    pub fn question(&self, known: impl Fn(&settle::Key) -> bool) -> Option<settle::Question> {
        let reading = self.reading.as_ref().filter(|r| !r.is_module())?;
        self.state.as_ref()?;
        let (options, before) = settle::options_as_commands(&self.options);
        let commands: Vec<(usize, settle::Key)> = (0..self.next)
            .filter(|&i| self.slots[i].done.as_ref().is_some_and(|d| d.unsupported))
            .map(|i| (i, settle::key(&self.text[..self.range(i).end])))
            .filter(|(_, key)| !known(key))
            .map(|(i, key)| (i + before, key))
            .collect();
        let last = commands.last()?.0 - before;
        let body = format!("{options}{}", &self.text[self.range(0).start..self.range(last).end]);
        Some(settle::Question { imports: reading.imports().iter().map(|i| i.module.clone()).collect(), body, commands })
    }

    /// The key a verdict of the host about the command at the byte `at` has.
    pub fn key_at(&self, at: usize) -> Option<settle::Key> {
        self.command_at(at).map(|i| settle::key(&self.text[..self.range(i).end]))
    }

    /// The command at the byte `at`; it is done when it is among the first [`Document::progress`]`.1`.
    pub fn command_at(&self, at: usize) -> Option<usize> {
        let reading = self.reading.as_ref()?;
        (0..self.slots.len()).rev().find(|&i| reading.range(i).start <= at)
    }

    /// What is shown of the command `i`: it is elaborated once more for it, the first time it is asked for.
    fn shown(&mut self, i: usize) -> Option<Arc<Recorded>> {
        if let Some(shown) = &self.slots[i].shown {
            return Some(shown.clone());
        }
        self.state.as_ref()?;
        self.stand_before(i);
        let (stx, syntax) = self.syntax(i);
        let text = self.slots[i].text.clone();
        let notes = self.slots[i].command.command.syntax.clone();
        let state = self.state.as_mut()?;
        state.elab.enter_text(&text);
        state.elab.enter_place(0);
        let notations = state.elab.notations(&notes);
        let found = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let recorded = state.elab.record(&stx, syntax, notations);
            state.elab.return_to(&state.points[i].0);
            recorded
        }));
        match found {
            Ok(recorded) => {
                let recorded = Arc::new(recorded);
                self.slots[i].shown = Some(recorded.clone());
                Some(recorded)
            }
            Err(_) => {
                let next = self.next;
                self.state = None;
                self.begin();
                self.next = next;
                None
            }
        }
    }

    /// The goals at the byte `at`, for a command that is done: none when no proof is there.  An error when the
    /// command is one Shomei has no states of.
    pub fn goals_at(&mut self, at: usize) -> Result<Option<Vec<crate::proofs::Goal>>, String> {
        let Some(i) = self.command_at(at).filter(|&i| i < self.next) else { return Ok(None) };
        if self.slots[i].done.as_ref().is_some_and(|d| d.unsupported) {
            return Err("Shomei does not support something in this declaration: it has no goals to show".into());
        }
        let inner = (at as i64 - self.slots[i].shift) as u32;
        let text = self.slots[i].text.clone();
        let Some(shown) = self.shown(i) else { return Ok(None) };
        Ok(shown.goals_at(&text, inner).map(|goals| goals.iter().map(readable).collect()))
    }

    /// The identifier at the byte `at`, for a command that is done.
    pub fn hover_at(&mut self, at: usize) -> Option<Hover> {
        let i = self.command_at(at).filter(|&i| i < self.next)?;
        let inner = (at as i64 - self.slots[i].shift) as u32;
        let shown = self.shown(i)?;
        let term = shown.term_at(inner)?;
        let moved = |at: u32| (at as i64 + self.slots[i].shift) as usize;
        Some(Hover { range: moved(term.start)..moved(term.end), name: term.name.clone(), ty: term.ty.clone(), constant: term.constant.is_some() })
    }

    /// The declarations of the file by what is written.
    pub fn symbols(&self) -> Vec<Symbol> {
        let names = self.loaded.session.names();
        let mut out = Vec::new();
        for slot in &self.slots {
            let stx = &slot.command.command.stx;
            let inner = innermost(names, stx);
            let kind = kind_name(names, inner);
            if is_example(names, inner) || !matches!(kind.as_str(), "Lean.Parser.Command.declaration" | "lemma") {
                continue;
            }
            let Some(declared) = crate::statements::declared_ident(names, stx) else { continue };
            let Some(place) = place_of(stx, declared) else { continue };
            let own = names.display(declared).to_string();
            let name = match own.strip_prefix("_root_.") {
                Some(own) => own.to_string(),
                None if slot.command.command.namespace == Name::ANON => own,
                None => format!("{}.{own}", names.display(slot.command.command.namespace)),
            };
            let word = match kind.as_str() {
                "lemma" => "theorem".to_string(),
                _ => inner.args().get(1).map(|d| kind_name(names, d)).unwrap_or_default().rsplit('.').next().unwrap_or_default().to_string(),
            };
            let moved = |at: usize| (at as i64 + slot.shift) as usize;
            let (start, end) = span(stx).unwrap_or_default();
            out.push(Symbol { name, kind: word, range: moved(start)..moved(end), selection: moved(place.start)..moved(place.end) });
        }
        out
    }

    /// The type of the constant `name` and the module it is in, as far as the file sees it from its end.
    pub fn module_of(&self, name: &str) -> Option<String> {
        let env = &self.loaded.env;
        let id = env.store.names.find_dotted(name)?;
        let row = env.find_anywhere(id)?.row;
        let modules = (0..env.module_count() as u32).find(|&m| {
            let module = env.module(m);
            (module.first_unit..module.first_unit + module.units).contains(&row.unit)
        })?;
        Some(env.store.names.display(env.module(modules).name).to_string())
    }

    /// The namespaces open at the byte `at`, the innermost first, with the root last.
    pub fn namespaces_at(&self, at: usize) -> Vec<String> {
        let names = self.loaded.session.names();
        let mut out = Vec::new();
        if let Some(i) = self.command_at(at) {
            let command = &self.slots[i].command.command;
            let mut ns = command.namespace;
            while ns != Name::ANON {
                out.push(names.display(ns).to_string());
                ns = names.prefix(ns);
            }
            for open in command.opens.iter() {
                if let shomei_elab::elab::OpenDecl::Simple(ns, _) = open {
                    out.push(names.display(*ns).to_string());
                }
            }
        }
        out.push(String::new());
        out
    }

    /// The names of the environment that a source can use, sorted, without the file's own.
    pub fn imported_names(&self) -> Vec<String> {
        self.state.as_ref().map(|s| s.elab.imported_names()).unwrap_or_default()
    }

    /// Whether the elaborator stands in the same environment as when the names were asked for: the header is the same.
    pub fn has_state(&self) -> bool {
        self.state.is_some()
    }
}

impl State {
    /// Bring the kernel back to before the command `i`.
    fn rewind_kernel(&mut self, i: usize) {
        if self.checker.rewind(&self.marks[i]).is_ok() {
            self.marks.truncate(i + 1);
            self.kernel_at = i;
        } else {
            self.restart_kernel();
        }
    }

    fn restart_kernel(&mut self) {
        self.checker = Checker::new(self.env.clone()).expect("the kernel begins as it did");
        self.marks.clear();
        self.kernel_at = 0;
    }

    /// The commands from `first` on are not the ones the states after it are of.
    /// `replaced`: one command stands where one stood, and what the kernel holds may be what it is to hold.
    fn forget_after(&mut self, first: usize, replaced: bool) {
        if !replaced && self.kernel_at > first {
            self.rewind_kernel(first);
        }
        if self.elab_at > first {
            self.elab.return_to(&self.points[first].0);
            self.place = self.points[first].1;
            self.elab_at = first;
        }
        self.points.truncate(first + 1);
    }
}

/// Whether the header imports `module` with `meta`: what it brings is not for ordinary code.  The reader does not
/// keep the word; the words before the name of the module do.
fn meta_import(text: &str, module: &str, public: bool) -> bool {
    let words: Vec<&str> = text.split_whitespace().collect();
    (1..words.len()).filter(|&i| words[i] == module).any(|i| {
        let before: Vec<&str> = words[..i].iter().rev().copied().skip_while(|w| *w == "all").take(3).collect();
        before.first() == Some(&"import") && before.get(1) == Some(&"meta") && (before.get(2) == Some(&"public")) == public
    })
}

/// The number of the environment after the command `text` where the number was `place`.
fn after(place: u64, text: &str, adopted: bool) -> u64 {
    use sha2::Digest;
    let mut hash = sha2::Sha256::new();
    hash.update(place.to_le_bytes());
    hash.update([adopted as u8]);
    hash.update(text);
    u64::from_le_bytes(hash.finalize()[..8].try_into().expect("eight bytes")).max(1)
}

/// A theorem as an axiom of its statement; anything else as it is.
fn as_statement(decl: &Decl) -> Decl {
    match decl {
        Decl::Thm { val, .. } => Decl::Axiom { val: val.clone(), is_unsafe: false },
        other => other.clone(),
    }
}

fn judge(outcome: Outcome) -> Option<(String, Weight, &'static str)> {
    match outcome {
        Outcome::Accepted => None,
        Outcome::Rejected(message) => Some((format!("the kernel rejects it: {}", first_line(&message)), Weight::Error, "rejected")),
        Outcome::Undecided(message) => Some((format!("the kernel has no verdict on it: {}", first_line(&message)), Weight::Warning, "undecided")),
        Outcome::Refused(_) => Some(("it mentions a constant the kernel does not have".into(), Weight::Error, "rejected")),
    }
}

/// Whether the command stands under `… in`: a scope of its own, which taking up the declaration does not open.
fn stands_in(names: &shomei_elab::name::Names, stx: &Stx) -> bool {
    !std::ptr::eq(innermost(names, stx), stx)
}

fn merge(into: &mut Arrived, from: Arrived) {
    into.names.extend(from.names);
    into.classes.extend(from.classes);
    into.class_bits.extend(from.class_bits);
    into.namespaces.extend(from.namespaces);
    into.everything |= from.everything;
}

/// What the effect of a command that changed may mean for the commands after it.
fn arrive(arrived: &mut Arrived, effect: &Effect, names: &shomei_elab::name::Names) {
    // Records and attributes reach what no name tells (`simp` sets, instances).
    arrived.everything |= effect.scope || !effect.attributes.is_empty() || !effect.records.is_empty();
    let mut seen = FxHashSet::default();
    for decl in &effect.decls {
        for constant in decl.consts() {
            let name = Name::from(constant.name);
            arrived.names.insert(name);
            let mut prefix = names.prefix(name);
            while prefix != Name::ANON && seen.insert(prefix) {
                arrived.namespaces.insert(prefix);
                prefix = names.prefix(prefix);
            }
        }
    }
}

/// A message of the elaborator with its place in bytes of `text`.
fn report(text: &str, said: Said) -> Report {
    let offset = |(line, column): (usize, usize)| -> usize {
        let start = if line <= 1 { 0 } else { text.match_indices('\n').nth(line - 2).map_or(text.len(), |(i, _)| i + 1) };
        text[start..].char_indices().nth(column).map_or(text.len(), |(i, _)| start + i)
    };
    let start = offset(said.start);
    let end = said.end.map_or(start, offset).max(start);
    Report { weight: said.weight, range: start..end, message: said.text.trim_end().to_string(), code: None }
}

/// The end of the first line of `text[start..end]`: what is said of a whole declaration stands at its head.
fn head_end(text: &str, start: usize, end: usize) -> usize {
    text[start..end].find('\n').map_or(end, |n| start + n)
}

/// Where the identifier `declared` stands in the declaration.
fn place_of(stx: &Stx, declared: Name) -> Option<Range<usize>> {
    match stx {
        Stx::Ident(_, _, name, _) if *name == declared => span(stx).map(|(a, b)| a..b),
        Stx::Node(_, _, args) => args.iter().find_map(|a| place_of(a, declared)),
        _ => None,
    }
}
