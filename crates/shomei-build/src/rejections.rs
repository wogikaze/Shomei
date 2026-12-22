//! What the host rejects, Shomei does not accept (M1.2, the test of rejection; `quality/conformance.md`).
//!
//! Two sources of statements that the host rejects:
//!
//! - Statements of a project that pass, broken mechanically ([`check_mutants`]): a binder's type replaced, an
//!   argument dropped or added, an operand replaced.  Each broken statement is put into its file right after the
//!   theorem it was made from, on that theorem's last line, so that every line of the file is where it was and
//!   what the host made of the file still belongs where it did.  The host elaborates the file with the proofs
//!   left out and says which of the statements it has an error for; Shomei elaborates each of them where it
//!   stands.  A statement as it was written is put in beside the broken ones: the host accepts it when the
//!   statement was put in rightly.
//! - The statements of Lean's own tests of errors ([`check_official`]): each file is elaborated by the host as it
//!   is but for the proofs of theorems, and by Shomei with nothing of the host's to take up, so as far as Shomei elaborates the file itself
//!   (theorems and examples, and the commands that change their scope).  A file leaves what is asked here at its
//!   first declaration of another kind; later milestones move that point.
//!
//! In both, what is not allowed is a statement that the host has an error for and that Shomei made without one.
use crate::statements::{
    HostModule, ModuleWork, Prepared, StatementOptions, StatementReport, Verdict, declared_ident, elaborate_module, first_line, innermost, is_example,
    is_theorem, kind_name, lean_options, names_it, prepare,
};
use rustc_hash::FxHashMap;
use shomei_elab::name::Names;
use shomei_elab::parse::stx::Stx;
use shomei_host::{Host, HostError, Message, Workspace};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

type Result<T> = std::result::Result<T, HostError>;

/// What marks the name of a statement put into a file.
const MARK: &str = "_shomeiMutant";

/// How many statements are broken.
#[derive(Clone, Debug)]
pub struct MutantOptions {
    /// The modules statements are taken from, at most.
    pub modules: usize,
    /// The theorems of a module that are broken, at most.
    pub theorems: usize,
    /// The broken statements made of a theorem, at most.
    pub each: usize,
    /// What the choice of modules, theorems and changes is drawn from.
    pub seed: u64,
    /// The host's elaborations of files that run at once.
    pub jobs: usize,
}

impl Default for MutantOptions {
    fn default() -> Self {
        Self { modules: 40, theorems: 8, each: 3, seed: 0x5348_4f4d_4549, jobs: 4 }
    }
}

/// What Shomei made of a statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Taken {
    /// A statement, without an error or anything unsupported.
    Accepted,
    /// An error.
    Rejected(String),
    /// Something Shomei does not support: the statement is the host's to elaborate.
    Unsupported(String),
}

/// A statement put into a file.
#[derive(Clone, Debug)]
pub struct Mutant {
    pub module: String,
    /// The theorem it was made from.
    pub theorem: String,
    pub line: usize,
    /// What was changed (`as written` for the statement as it was).
    pub change: &'static str,
    pub text: String,
    /// Whether the host has an error for it.
    pub host_rejects: bool,
    pub shomei: Taken,
}

/// What breaking the statements of a project found.
#[derive(Clone, Debug, Default)]
pub struct MutantReport {
    pub mutants: Vec<Mutant>,
    /// The modules statements were put into.
    pub modules: usize,
    /// Modules whose statements were not read as they were put in (the file with them has other commands than
    /// expected): nothing is said of them.
    pub not_read: usize,
    /// Theorems whose statement as written the host did not accept where it was put: nothing is said of them.
    pub not_placed: usize,
    pub seconds: f64,
}

impl MutantReport {
    /// The broken statements (not the ones as written).
    pub fn broken(&self) -> impl Iterator<Item = &Mutant> {
        self.mutants.iter().filter(|m| m.change != AS_WRITTEN)
    }

    /// The statements that the host has an error for and Shomei made: there must be none.
    pub fn violations(&self) -> Vec<&Mutant> {
        self.mutants.iter().filter(|m| m.host_rejects && m.shomei == Taken::Accepted).collect()
    }

    pub fn summary(&self) -> String {
        let broken: Vec<&Mutant> = self.broken().collect();
        let rejected: Vec<&&Mutant> = broken.iter().filter(|m| m.host_rejects).collect();
        let count = |f: &dyn Fn(&Mutant) -> bool| rejected.iter().filter(|m| f(m)).count();
        let written: Vec<&Mutant> = self.mutants.iter().filter(|m| m.change == AS_WRITTEN).collect();
        format!(
            "{} broken statements in {} modules in {:.1} s: the host rejects {}; of those Shomei accepts {}, rejects {} with an error, leaves {} to the host as unsupported; \
             of the {} the host accepts, Shomei accepts {}; of {} statements as written, Shomei accepts {} ({} modules not read, {} theorems not placed)",
            broken.len(),
            self.modules,
            self.seconds,
            rejected.len(),
            count(&|m| m.shomei == Taken::Accepted),
            count(&|m| matches!(m.shomei, Taken::Rejected(_))),
            count(&|m| matches!(m.shomei, Taken::Unsupported(_))),
            broken.len() - rejected.len(),
            broken.iter().filter(|m| !m.host_rejects && m.shomei == Taken::Accepted).count(),
            written.len(),
            written.iter().filter(|m| m.shomei == Taken::Accepted).count(),
            self.not_read,
            self.not_placed,
        )
    }
}

const AS_WRITTEN: &str = "as written";

/// A source of choices that is the same every time (xorshift64*).
struct Draw(u64);

impl Draw {
    fn of(seed: u64, text: &str) -> Draw {
        // FNV-1a over the text, mixed with the seed.
        let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ seed;
        for b in text.bytes() {
            h = (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
        }
        Draw(h | 1)
    }

    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// The items in an order drawn from the source.
    fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            let j = (self.next() % (i as u64 + 1)) as usize;
            items.swap(i, j);
        }
    }
}

/// Where the first token of a tree begins and where its last token ends, in the file.
fn first_pos(stx: &Stx) -> Option<usize> {
    match stx {
        Stx::Missing => None,
        Stx::Atom(info, _) | Stx::Ident(info, ..) => info.pos().map(|p| p as usize),
        Stx::Node(_, _, args) => args.iter().find_map(first_pos),
    }
}

fn last_end(stx: &Stx) -> Option<usize> {
    match stx {
        Stx::Missing => None,
        Stx::Atom(info, _) | Stx::Ident(info, ..) => info.end().map(|p| p as usize),
        Stx::Node(_, _, args) => args.iter().rev().find_map(last_end),
    }
}

fn span(stx: &Stx) -> Option<(usize, usize)> {
    Some((first_pos(stx)?, last_end(stx)?))
}

/// A change to the text of a statement: the bytes `start..end` of the file replaced.
struct Edit {
    start: usize,
    end: usize,
    with: &'static str,
    change: &'static str,
}

/// The changes that break a statement, found in the tree of its signature.  None at all when the signature has a
/// tactic block in it: its text does not stand on one line.
fn edits(names: &Names, text: &str, stx: &Stx, out: &mut Vec<Edit>) -> Option<()> {
    let Stx::Node(_, _, args) = stx else { return Some(()) };
    let kind = kind_name(names, stx);
    match kind.as_str() {
        "Lean.Parser.Term.byTactic" | "Lean.Parser.Term.do" => return None,
        "Lean.Parser.Term.explicitBinder" | "Lean.Parser.Term.implicitBinder" | "Lean.Parser.Term.strictImplicitBinder" | "Lean.Parser.Term.instBinder" => {
            // `(x y : T)`, `{x : T}`, `⦃x : T⦄`: the type after the colon; `[C]`, `[i : C]`: the class.
            let ty = match kind.as_str() {
                "Lean.Parser.Term.instBinder" => args.get(2),
                _ => args.get(2).and_then(|spec| spec.args().get(1)),
            };
            if let Some((start, end)) = ty.and_then(span) {
                let with = if matches!(&text[start..end], "Nat" | "ℕ") { "Prop" } else { "Nat" };
                out.push(Edit { start, end, with, change: "a binder's type replaced" });
            }
        }
        "Lean.Parser.Term.app" => {
            // f a b: the last argument dropped; one more given.
            if let (Some(f), Some(list)) = (args.first(), args.get(1))
                && let Some(last) = list.args().last()
                && let Some((_, end)) = span(last)
            {
                let before = match list.args().len() {
                    1 => last_end(f),
                    n => last_end(&list.args()[n - 2]),
                };
                if let Some(start) = before {
                    out.push(Edit { start, end, with: "", change: "an argument dropped" });
                }
                out.push(Edit { start: end, end, with: " (0 : Nat) (0 : Nat)", change: "arguments added" });
            }
        }
        _ => {
            // a ∘ b, for an infix notation ∘ (its kind is named `term_∘_`): the operand on the right replaced.
            if args.len() == 3
                && kind.rsplit('.').next().is_some_and(|last| last.trim_start_matches('«').starts_with("term_"))
                && matches!(args[1], Stx::Atom(..))
                && !matches!(args[0], Stx::Atom(..))
                && let Some((start, end)) = span(&args[2])
            {
                out.push(Edit { start, end, with: "\"shomei\"", change: "an operand replaced" });
            }
        }
    }
    for arg in args.iter() {
        edits(names, text, arg, out)?;
    }
    Some(())
}

/// A statement to put into a file after the command it was made from.
#[derive(Clone)]
struct Planned {
    theorem: String,
    name: String,
    change: &'static str,
    text: String,
}

/// The statements made from the theorem command `stx`: the one as written, and at most `each` broken ones, each
/// on one line, named after the theorem with [`MARK`].  None when the command is not one whose statement can be
/// put on a line.
fn mutants_of(names: &Names, text: &str, start: usize, stx: &Stx, theorem: &str, each: usize, draw: &mut Draw) -> Option<Vec<Planned>> {
    let inner = innermost(names, stx);
    // declaration: modifiers, `theorem` declId declSig declVal (a `lemma`: the same parts in a group).
    let parts = inner.args().get(1)?.args();
    let (decl_id, signature) = (parts.get(1)?, parts.get(2)?);
    let ident = decl_id.args().first()?;
    let (id_start, id_end) = span(ident)?;
    let (_, decl_id_end) = span(decl_id)?;
    let (sig_start, sig_end) = span(signature)?;
    let inner_start = first_pos(inner)?;
    // What the command is written under (`open … in`), without the documentation and the attributes.
    let under = text.get(start..inner_start)?;
    let written = text.get(sig_start..sig_end)?;
    let on_one_line = |s: &str| !s.contains("--") && !s.contains("/-") && !s.contains('«');
    if !on_one_line(under) || !on_one_line(written) || !on_one_line(&text[id_start..decl_id_end]) {
        return None;
    }
    let mut found = Vec::new();
    edits(names, text, signature, &mut found)?;
    found.retain(|e| e.start >= sig_start && e.end <= sig_end);
    draw.shuffle(&mut found);
    // One of each kind of change first, then whatever is left.
    let mut chosen: Vec<&Edit> = Vec::new();
    for edit in &found {
        if chosen.len() < each && !chosen.iter().any(|c| c.change == edit.change) {
            chosen.push(edit);
        }
    }
    for edit in &found {
        if chosen.len() < each && !chosen.iter().any(|c| std::ptr::eq(*c, edit)) {
            chosen.push(edit);
        }
    }
    let flat = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    let make = |n: usize, change: &'static str, signature: String| -> Planned {
        let name = format!("{}{MARK}{n}", &text[id_start..id_end]);
        let line = format!("{} theorem {name}{} {} := sorry", flat(under), &text[id_end..decl_id_end], flat(&signature));
        Planned { theorem: theorem.to_string(), name, change, text: line.trim_start().to_string() }
    };
    let mut out = vec![make(0, AS_WRITTEN, written.to_string())];
    for (n, edit) in chosen.iter().enumerate() {
        let broken = format!("{}{}{}", &text[sig_start..edit.start], edit.with, &text[edit.end..sig_end]);
        out.push(make(n + 1, edit.change, broken));
    }
    Some(out)
}

/// A statement where it was put: the line (from 1) and the columns (in characters) it takes, and its bytes in
/// the file.
struct Placed {
    planned: Planned,
    line: usize,
    columns: std::ops::Range<usize>,
    bytes: std::ops::Range<usize>,
}

/// The text of a file with statements put in, each group at the end of the last line of the command it follows.
fn put_in(text: &str, groups: &[(usize, Vec<Planned>)]) -> (String, Vec<Placed>) {
    let mut groups: Vec<&(usize, Vec<Planned>)> = groups.iter().collect();
    groups.sort_by_key(|(at, _)| *at);
    let mut out = String::with_capacity(text.len() + 4096);
    let mut placed = Vec::new();
    let mut from = 0;
    for (at, group) in groups {
        let at = *at;
        out.push_str(&text[from..at]);
        from = at;
        let line_start = out.rfind('\n').map_or(0, |i| i + 1);
        let line = out[..line_start].matches('\n').count() + 1;
        for planned in group {
            out.push(' ');
            let (begin, first) = (out[line_start..].chars().count(), out.len());
            out.push_str(&planned.text);
            let end = out[line_start..].chars().count();
            placed.push(Placed { planned: planned.clone(), line, columns: begin..end, bytes: first..out.len() });
        }
    }
    out.push_str(&text[from..]);
    (out, placed)
}

/// A file with statements put in, waiting for the host.
struct Pending {
    module: String,
    path: PathBuf,
    options: Vec<(String, String)>,
    placed: Vec<Placed>,
    /// What Shomei made of each statement, by the name it gave it (the name as written, in its namespace).
    shomei: Vec<(String, Taken)>,
}

fn taken(verdict: &Verdict) -> Taken {
    match verdict {
        Verdict::Agrees | Verdict::NotInHost | Verdict::Differs(_) => Taken::Accepted,
        Verdict::Failed(error) => Taken::Rejected(first_line(error).to_string()),
        Verdict::Unsupported(what) => Taken::Unsupported(first_line(what).to_string()),
    }
}

/// Break statements of the project at `workspace` that pass (`report`, of [`crate::statements::check_statements`])
/// and see what the host and Shomei make of them.
pub fn check_mutants(host: &Host, workspace: &Workspace, options: &StatementOptions, report: &StatementReport, plan: &MutantOptions) -> Result<MutantReport> {
    let started = Instant::now();
    // The theorems to break: of the modules drawn, the theorems drawn among those whose statements agree.
    let mut passing: BTreeMap<&str, Vec<(&str, usize)>> = BTreeMap::new();
    for theorem in report.theorems.iter().filter(|t| t.verdict == Verdict::Agrees) {
        passing.entry(theorem.module.as_str()).or_default().push((theorem.name.as_str(), theorem.command));
    }
    let mut modules: Vec<&str> = passing.keys().copied().collect();
    modules.sort_by_key(|m| Draw::of(plan.seed, m).next());
    modules.truncate(plan.modules);
    let chosen: FxHashMap<&str, Vec<(&str, usize)>> = modules
        .iter()
        .map(|&module| {
            let mut theorems = passing[module].clone();
            Draw::of(plan.seed, module).shuffle(&mut theorems);
            theorems.truncate(plan.theorems);
            (module, theorems)
        })
        .collect();

    let mut prepared = prepare(host, workspace, options)?;
    let dir = options.exports.clone().unwrap_or_else(|| workspace.root.join(".lake/shomei")).join("mutants");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| HostError(format!("{}: {e}", dir.display())))?;
    let mut out = MutantReport::default();
    let mut pending: Vec<Pending> = Vec::new();
    let modules = std::mem::take(&mut prepared.modules);
    for module in &modules {
        let records_bytes = prepared.records_bytes(module);
        let own = prepared.project.contains_key(&module.display);
        if let Some(text) = prepared.sources.get(&module.display).and_then(|path| std::fs::read_to_string(path).ok()) {
            let parsed = prepared.session.read(&module.display, &text);
            let lean = if own { lean_options(workspace, &module.display) } else { Vec::new() };
            // The file with the statements put in, when the module is one of those drawn.
            let mut with_mutants = None;
            if let Some(theorems) = chosen.get(module.display.as_str()) {
                let names = &prepared.names;
                let mut groups = Vec::new();
                for &(theorem, k) in theorems {
                    let Some(command) = parsed.commands.get(k) else { continue };
                    let declared = declared_ident(names, &command.stx).map(|d| names.display(d).trim_start_matches("_root_.").to_string());
                    if !declared.is_some_and(|d| names_it(theorem, &d)) {
                        continue;
                    }
                    // After the command's last token, with nothing else on that line.
                    let Some(at) = last_end(&command.stx) else { continue };
                    let rest = &text[at..text[at..].find('\n').map_or(text.len(), |i| at + i)];
                    if !rest.trim().is_empty() {
                        continue;
                    }
                    let mut draw = Draw::of(plan.seed, theorem);
                    if let Some(made) = mutants_of(names, &text, command.start as usize, &command.stx, theorem, plan.each, &mut draw) {
                        groups.push((at, made));
                    }
                }
                // A change may have made a text that does not parse: such a statement is taken out again.
                let parse_errors = |file: &shomei_elab::front::ParsedFile| -> Vec<usize> {
                    file.notes
                        .iter()
                        .filter_map(|n| match n {
                            shomei_elab::front::Note::ParseError { pos, .. } => Some(*pos as usize),
                            _ => None,
                        })
                        .collect()
                };
                let own_errors = parse_errors(&parsed).len();
                for _ in 0..4 {
                    groups.retain(|(_, group)| group.len() > 1);
                    if groups.is_empty() {
                        break;
                    }
                    let expected = parsed.commands.len() + groups.iter().map(|(_, g)| g.len()).sum::<usize>();
                    let (mutated, placed) = put_in(&text, &groups);
                    let read = prepared.session.read(&module.display, &mutated);
                    let errors = parse_errors(&read);
                    // Every statement is a command of its own, and the file's own commands are where they were.
                    if errors.len() == own_errors && read.commands.len() == expected {
                        with_mutants = Some((mutated, read, placed));
                        break;
                    }
                    // The statements an error is in, or the one before it (an error is found where the next
                    // token is).
                    let mut bad: Vec<&str> = Vec::new();
                    for &at in &errors {
                        let hit = placed.iter().rev().find(|p| p.bytes.start <= at);
                        if let Some(p) = hit.filter(|p| p.planned.change != AS_WRITTEN) {
                            bad.push(p.planned.name.as_str());
                        }
                    }
                    if bad.is_empty() {
                        break;
                    }
                    let bad: Vec<String> = bad.into_iter().map(str::to_string).collect();
                    for (_, group) in &mut groups {
                        group.retain(|planned| !bad.contains(&planned.name));
                    }
                }
                if with_mutants.is_none() && !groups.is_empty() {
                    out.not_read += 1;
                }
            }
            let mut aside = StatementReport::default();
            let finished = match &with_mutants {
                Some((mutated, read, _)) => {
                    let work = ModuleWork {
                        env: &prepared.env,
                        info: &prepared.info,
                        module,
                        text: mutated,
                        parsed: read,
                        records_bytes: &records_bytes,
                        options: &lean,
                        judge: false,
                        marked: Some(MARK),
                        native: false,
                    };
                    elaborate_module(&work, &mut prepared.names, &mut aside)?
                }
                None => {
                    let work = ModuleWork {
                        env: &prepared.env,
                        info: &prepared.info,
                        module,
                        text: &text,
                        parsed: &parsed,
                        records_bytes: &records_bytes,
                        options: &lean,
                        judge: false,
                        marked: None,
                        native: false,
                    };
                    elaborate_module(&work, &mut prepared.names, &mut aside)?
                }
            };
            if let Some((mutated, _, placed)) = with_mutants {
                let path = dir.join(format!("{}.lean", module.display));
                std::fs::write(&path, &mutated).map_err(|e| HostError(format!("{}: {e}", path.display())))?;
                let shomei = aside.theorems.iter().map(|t| (t.name.clone(), taken(&t.verdict))).collect();
                // The proofs say nothing of the statements: the host leaves them out.
                let mut options = lean.clone();
                options.push(("debug.proofAsSorry".into(), "true".into()));
                pending.push(Pending { module: module.display.clone(), path, options, placed, shomei });
                out.modules += 1;
            }
            let mut interface = parsed.interface.clone();
            for (_, def) in &mut interface.macros {
                if let Some(done) = finished.get(&def.decl) {
                    *def = done.clone();
                }
            }
            prepared.session.add_module(&module.display, &interface);
        }
        prepared.join(module, &records_bytes)?;
    }

    // The host's word on each file, a few files at a time.
    let answers = host_answers(host, workspace, &pending, plan.jobs, options.timeout)?;
    for (file, messages) in pending.into_iter().zip(answers) {
        let rejects = |placed: &Placed| messages.iter().any(|m| m.error && m.line == placed.line && placed.columns.contains(&m.column));
        // The theorems whose statement as written the host does not accept where it was put say nothing.
        let misplaced: Vec<String> = file.placed.iter().filter(|p| p.planned.change == AS_WRITTEN && rejects(p)).map(|p| p.planned.theorem.clone()).collect();
        out.not_placed += misplaced.len();
        for placed in &file.placed {
            if misplaced.contains(&placed.planned.theorem) {
                continue;
            }
            let found = file.shomei.iter().find(|(name, _)| names_it(name, &placed.planned.name));
            let shomei = found.map_or_else(|| Taken::Unsupported("the statement was not reached".into()), |(_, taken)| taken.clone());
            out.mutants.push(Mutant {
                module: file.module.clone(),
                theorem: placed.planned.theorem.clone(),
                line: placed.line,
                change: placed.planned.change,
                text: placed.planned.text.clone(),
                host_rejects: rejects(placed),
                shomei,
            });
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    out.seconds = started.elapsed().as_secs_f64();
    Ok(out)
}

/// What the host says of each file, in the order of the files.
fn host_answers(host: &Host, workspace: &Workspace, files: &[Pending], jobs: usize, timeout: Duration) -> Result<Vec<Vec<Message>>> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let answers: Vec<std::sync::Mutex<Option<Result<Vec<Message>>>>> = files.iter().map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..jobs.max(1).min(files.len().max(1)) {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(file) = files.get(i) else { break };
                    let answer = host.elaborate_file(workspace, &file.path, &file.options, timeout);
                    *answers[i].lock().unwrap() = Some(answer);
                }
            });
        }
    });
    answers.into_iter().map(|a| a.into_inner().unwrap().expect("every file was given to the host")).collect()
}

/// A statement of a test file.
#[derive(Clone, Debug)]
pub struct OfficialCase {
    pub file: String,
    pub line: usize,
    pub name: String,
    pub host_rejects: bool,
    pub shomei: Taken,
}

/// What elaborating Lean's tests of errors found.
#[derive(Clone, Debug, Default)]
pub struct OfficialReport {
    /// The statements Shomei reached: of theorems and examples that come before anything only the host
    /// elaborates.
    pub cases: Vec<OfficialCase>,
    pub files: usize,
    /// Files with at least one statement reached.
    pub files_reached: usize,
    /// Files left out: they import what the pack does not hold, or the host gave no answer in time.
    pub files_left_out: usize,
    /// Files in which Shomei stopped with a panic: there must be none.
    pub crashes: Vec<String>,
    pub seconds: f64,
}

impl OfficialReport {
    pub fn violations(&self) -> Vec<&OfficialCase> {
        self.cases.iter().filter(|c| c.host_rejects && c.shomei == Taken::Accepted).collect()
    }

    pub fn summary(&self) -> String {
        let rejected: Vec<&OfficialCase> = self.cases.iter().filter(|c| c.host_rejects).collect();
        let count = |f: &dyn Fn(&OfficialCase) -> bool| rejected.iter().filter(|c| f(c)).count();
        format!(
            "{} files ({} left out, {} with statements reached) in {:.1} s: {} statements reached; the host rejects {}; of those Shomei accepts {}, \
             rejects {} with an error, leaves {} to the host as unsupported; {} crashes",
            self.files,
            self.files_left_out,
            self.files_reached,
            self.seconds,
            self.cases.len(),
            rejected.len(),
            count(&|c| c.shomei == Taken::Accepted),
            count(&|c| matches!(c.shomei, Taken::Rejected(_))),
            count(&|c| matches!(c.shomei, Taken::Unsupported(_))),
            self.crashes.len(),
        )
    }
}

/// The range of a theorem's or an example's statement in its file: a theorem's from its name to the end of its
/// signature; an example's signature alone (what Lean says at the keyword `example` may be about its body).
fn statement_span(names: &Names, stx: &Stx) -> Option<(usize, usize)> {
    let inner = innermost(names, stx);
    let parts = inner.args().get(1)?.args();
    if is_example(names, inner) {
        return span(parts.get(1)?);
    }
    Some((first_pos(parts.get(1)?)?, last_end(parts.get(2)?)?))
}

/// Elaborate the test files `files` (Lean's tests of errors), each alone over the environment of the project at
/// `workspace` (its pack: Lean's own libraries), and see what the host and Shomei make of their statements.
pub fn check_official(host: &Host, workspace: &Workspace, options: &StatementOptions, files: &[PathBuf], jobs: usize, timeout: Duration) -> Result<OfficialReport> {
    let started = Instant::now();
    let mut prepared = prepare(host, workspace, options)?;
    let mut out = OfficialReport { files: files.len(), ..OfficialReport::default() };
    // The host's word on each file first, a few files at a time.  The proofs of theorems are left out: an error
    // in a proof is reported at the theorem's name, where an error in its statement may be reported too, and
    // what is asked here is about statements.
    let without_proofs = [("debug.proofAsSorry".to_string(), "true".to_string())];
    let next = std::sync::atomic::AtomicUsize::new(0);
    let answers: Vec<std::sync::Mutex<Option<Vec<Message>>>> = files.iter().map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..jobs.max(1).min(files.len().max(1)) {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(file) = files.get(i) else { break };
                    *answers[i].lock().unwrap() = host.elaborate_alone(file, &without_proofs, timeout).ok();
                }
            });
        }
    });
    for (file, answer) in files.iter().zip(answers) {
        let shown = file.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        let (Some(messages), Ok(text)) = (answer.into_inner().unwrap(), std::fs::read_to_string(file)) else {
            out.files_left_out += 1;
            continue;
        };
        let reached = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| official_file(&mut prepared, &shown, &text, &messages)));
        match reached {
            Ok(Ok(Some(cases))) => {
                out.files_reached += usize::from(!cases.is_empty());
                out.cases.extend(cases);
            }
            Ok(Ok(None)) => out.files_left_out += 1,
            Ok(Err(error)) => return Err(error),
            Err(_) => out.crashes.push(shown),
        }
    }
    out.seconds = started.elapsed().as_secs_f64();
    Ok(out)
}

/// The statements of one test file that Shomei reached.  None when the file imports what the pack does not hold.
fn official_file(prepared: &mut Prepared, shown: &str, text: &str, messages: &[Message]) -> Result<Option<Vec<OfficialCase>>> {
    const MODULE: &str = "ShomeiOfficialTest";
    let parsed = prepared.session.read(MODULE, text);
    if parsed.notes.iter().any(|n| matches!(n, shomei_elab::front::Note::Import { .. })) {
        return Ok(None);
    }
    let store = &prepared.env.store;
    let mut imports = Vec::new();
    for import in &parsed.interface.imports {
        let Some(module) = store.names.find_dotted(&import.module) else { return Ok(None) };
        imports.push(shomei_store::aux::Import { module, all: import.all, exported: import.exported, meta: false });
    }
    // Every file but a `prelude` imports `Init`.
    if let Some(init) = store.names.find_dotted("Init")
        && !text.trim_start().starts_with("prelude")
        && !imports.iter().any(|i| i.module == init)
    {
        imports.insert(0, shomei_store::aux::Import { module: init, all: false, exported: true, meta: false });
    }
    let name = prepared.names.of(MODULE).id();
    let module = HostModule::empty(name, MODULE.to_string(), parsed.is_module, imports);
    let work = ModuleWork { env: &prepared.env, info: &prepared.info, module: &module, text, parsed: &parsed, records_bytes: &[], options: &[], judge: true, marked: None, native: true };
    let mut report = StatementReport::default();
    elaborate_module(&work, &mut prepared.names, &mut report)?;
    // Where a line begins, to turn a message's line and column into a place in the file.
    let line_starts: Vec<usize> = std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect();
    let offset_of = |message: &Message| -> usize {
        let start = line_starts.get(message.line.saturating_sub(1)).copied().unwrap_or(text.len());
        text[start..].char_indices().nth(message.column).map_or(text.len(), |(i, _)| start + i)
    };
    let errors: Vec<usize> = messages.iter().filter(|m| m.error).map(offset_of).collect();
    let names = &prepared.names;
    let mut cases = Vec::new();
    for theorem in &report.theorems {
        // A statement left out after something only the host elaborates is not one Shomei reached.
        if matches!(&theorem.verdict, Verdict::Unsupported(why) if why.starts_with("after ")) {
            continue;
        }
        let Some(command) = parsed.commands.get(theorem.command) else { continue };
        let inner = innermost(names, &command.stx);
        if !is_theorem(names, inner) && !is_example(names, inner) {
            continue;
        }
        let Some((start, end)) = statement_span(names, &command.stx) else { continue };
        let host_rejects = errors.iter().any(|&at| start <= at && at < end);
        let shomei = match &theorem.verdict {
            Verdict::Agrees | Verdict::NotInHost | Verdict::Differs(_) => Taken::Accepted,
            Verdict::Failed(error) => Taken::Rejected(first_line(error).to_string()),
            Verdict::Unsupported(what) => Taken::Unsupported(first_line(what).to_string()),
        };
        cases.push(OfficialCase { file: shown.to_string(), line: theorem.line, name: theorem.name.clone(), host_rejects, shomei });
    }
    Ok(Some(cases))
}

/// The Lean files of a directory, in the order of their names.
pub fn lean_files(dir: &Path) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir)
        .map(|entries| entries.filter_map(|e| e.ok()).map(|e| e.path()).filter(|p| p.extension().is_some_and(|x| x == "lean")).collect())
        .unwrap_or_default();
    files.sort();
    files
}
