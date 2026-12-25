//! Terms written out and read back (`toolchain/server-api.md`, 再パース可能な表示; M1.4).
//!
//! A term is written in the form that is meant to read back (`shomei_elab::display`), the text is parsed and
//! elaborated again where a reader of it would stand, and the text is marked as one that reads back only when
//! what comes out is the term (D24).  The term is the same when it is the same term of the store up to the
//! numbering of hygienic binder names, which no text can write (`shomei_store::s2`).
//!
//! [`check_display`] does this for the statements of a project's theorems and for parts of them: each statement
//! as a whole (a closed type), and its parts under the binders they stand under (the type of each binder, the
//! arguments of the conclusion), each as a closed function of those binders.  What is measured is how many of
//! the texts are marked (premise V12).  The reader stands in a file that imports the theorem's module and has
//! nothing open.
use crate::statements::{HostModule, ModuleWork, StatementOptions, StatementReport, declared_ident, elaborate_module, first_line, innermost, is_theorem, lean_options, names_it, prepare};
use shomei_elab::display::Form;
use shomei_elab::driver::{FileElab, ImportOf, Syntax};
use shomei_elab::expr::{E, Expr};
use shomei_host::{Host, HostError, Workspace};
use shomei_store::{Decl, ExprId, NameId};
use std::sync::Arc;
use std::collections::BTreeMap;
use std::time::Instant;

type Result<T> = std::result::Result<T, HostError>;

/// The steps reading a text back may take (thousands of the elaborator's steps, as Lean's `maxHeartbeats`): a
/// text is checked every time it is given out, and one that takes more to read than a hundredth of what Lean
/// allows a whole declaration is not marked.
pub const READ_BACK_STEPS: u64 = 2000;

/// The bytes a text that is meant to read back may have.  A term with much sharing is exponentially longer
/// written out than it is (megabytes, for statements about towers of structures), and a text of that length is
/// of no use to whoever is to send it back.
pub const TEXT_LIMIT: usize = 1 << 16;

/// What writing terms out and reading them back found.
#[derive(Clone, Debug, Default)]
pub struct DisplayReport {
    /// The statements written out, and those whose text read back as the statement.
    pub statements: usize,
    pub statements_marked: usize,
    /// Of these, the statements of the theorems written in the sources (the others are theorems made for a
    /// definition or a type: equations, injectivity, the cases of a `match`).
    pub written: usize,
    pub written_marked: usize,
    /// The texts not marked that have `_` where the term has what no text can write (a private constant, …).
    pub unwritable: usize,
    /// The times a text was written again with a binder's name between `«` and `»`: the reader took the name
    /// for a token.
    pub escaped: usize,
    /// The parts of statements written out, and those whose text read back as the part.
    pub parts: usize,
    pub parts_marked: usize,
    /// Marked texts that a second reader, with nothing of the first, did not read as the term: there must be
    /// none.
    pub violations: Vec<String>,
    /// Why texts were not marked, each with how many, and the first texts of each kind.
    pub reasons: BTreeMap<String, usize>,
    pub examples: BTreeMap<String, Vec<String>>,
    /// The bytes of the marked statements' texts, and of all the statements as the reader for people writes
    /// them.
    pub bytes: usize,
    pub readable_bytes: usize,
    /// The marked texts that are in the short form (the others have everything written).
    pub short: usize,
    /// Of those, the ones written with the display builtins (as a reader is shown the term, but for types).
    pub shown: usize,
    /// Why short texts did not read back, each with how many, and the first texts of each kind.
    pub short_reasons: BTreeMap<String, usize>,
    pub short_examples: BTreeMap<String, Vec<String>>,
    /// The first statements as the reader for people writes them, each with its theorem's name.
    pub readable: Vec<(String, String)>,
    /// The constants that are written with a notation.
    pub notations: usize,
    pub modules: usize,
    pub seconds: f64,
}

impl DisplayReport {
    pub fn summary(&self) -> String {
        let rate = |marked: usize, all: usize| 100.0 * marked as f64 / all.max(1) as f64;
        format!(
            "{} statements in {} modules in {:.1} s: {} read back ({:.1} %), of the {} written in the sources {} ({:.1} %); {} parts: {} read back ({:.1} %); {} texts not marked have what no text can write, {} written again with a binder's name in «»; {} violations; {} of the marked texts are in the short form, {} with the display builtins; {} bytes a marked statement, {} bytes a statement for a reader",
            self.statements,
            self.modules,
            self.seconds,
            self.statements_marked,
            rate(self.statements_marked, self.statements),
            self.written,
            self.written_marked,
            rate(self.written_marked, self.written),
            self.parts,
            self.parts_marked,
            rate(self.parts_marked, self.parts),
            self.unwritable,
            self.escaped,
            self.violations.len(),
            self.short,
            self.shown,
            self.bytes / self.statements_marked.max(1),
            self.readable_bytes / self.statements.max(1),
        )
    }
}

/// A term to write out and read back: a statement (a type) or a part of one.
struct Item {
    theorem: String,
    term: ExprId,
    levels: Vec<NameId>,
    part: bool,
    /// The theorem is written in the sources.
    written: bool,
    /// The text written last, what it has `_` for (the term has something no text can write), and whether it
    /// was cut short.
    text: String,
    unwritable: Option<&'static str>,
    too_long: bool,
    /// The binder names that the reader takes for tokens, written between `«` and `»`.
    escaped: rustc_hash::FxHashSet<String>,
    /// The form whose text read back as the term; else why the text written last did not.
    marked: Option<Form>,
    reason: Option<(String, Option<String>)>,
}

impl Item {
    fn new(theorem: &str, term: ExprId, levels: Vec<NameId>, part: bool, written: bool) -> Item {
        Item { theorem: theorem.to_string(), term, levels, part, written, text: String::new(), unwritable: None, too_long: false, escaped: Default::default(), marked: None, reason: None }
    }

    /// Write the term in the form `form`.
    fn write(&mut self, elab: &FileElab, form: Form, notations: &shomei_elab::display::Notations) {
        let written = elab.written(self.term, form, notations, !self.part, &self.escaped, TEXT_LIMIT);
        (self.text, self.unwritable, self.too_long) = (written.text, written.unwritable, written.too_long);
    }
}

/// The parts of a statement that are written out: under the binders `∀ x₁ … xₙ,` of the statement, the type of
/// each binder and the arguments of the conclusion, each as `fun x₁ … xₖ => part`, at most `limit` of them.
fn parts_of(elab: &mut FileElab, statement: ExprId, limit: usize) -> Vec<ExprId> {
    let st = elab.store();
    let mut binders: Vec<(shomei_elab::name::Name, shomei_elab::expr::BI, Expr)> = Vec::new();
    let mut found: Vec<(usize, Expr)> = Vec::new();
    let mut at: Expr = statement.into();
    while let E::Pi(n, bi, t, b) = st.get(at) {
        // The first binder's type is closed as it is: a statement of its own kind, already covered.
        if !binders.is_empty() {
            found.push((binders.len(), t));
        }
        binders.push((n, bi, t));
        at = b;
    }
    let (_, args) = st.app_args(at);
    found.extend(args.iter().map(|&a| (binders.len(), a)));
    let mut out = Vec::new();
    for (depth, part) in found.into_iter().rev().take(limit) {
        let mut term = part;
        for &(n, bi, t) in binders[..depth].iter().rev() {
            term = st.lam(n, bi, t, term);
        }
        if let Some(lasting) = st.persist(term) {
            out.push(lasting.into());
        }
    }
    out
}

/// The universe parameters a term mentions, in the order of `all`.
fn levels_in(elab: &mut FileElab, term: ExprId, all: &[NameId]) -> Vec<NameId> {
    let params = shomei_elab::display::level_params(elab.store(), term.into());
    all.iter().copied().filter(|n| params.contains(&shomei_elab::name::Name::from(*n))).collect()
}

/// Write out and read back the statements of the theorems of the project at `workspace`, and parts of them
/// (at most `parts` of a statement).
pub fn check_display(host: &Host, workspace: &Workspace, options: &StatementOptions, parts: usize) -> Result<DisplayReport> {
    let started = Instant::now();
    let mut prepared = prepare(host, workspace, options)?;
    let mut report = DisplayReport::default();
    let modules = std::mem::take(&mut prepared.modules);
    for module in &modules {
        let records_bytes = prepared.records_bytes(module);
        let own = prepared.project.contains_key(&module.display);
        let wanted = own && (options.only.is_empty() || options.only.iter().any(|p| module.display.starts_with(p.as_str())));
        let mut written: Vec<String> = Vec::new();
        if let Some(text) = prepared.sources.get(&module.display).and_then(|path| std::fs::read_to_string(path).ok()) {
            // The module as the statements' check processes it: its scopes followed, the host's part taken up.
            let parsed = prepared.session.read(&module.display, &text);
            let lean = if own { lean_options(workspace, &module.display) } else { Vec::new() };
            let work = ModuleWork {
                env: &prepared.env,
                extent: None,
                info: &prepared.info,
                module,
                text: &text,
                parsed: &parsed,
                records_bytes: &records_bytes,
                options: &lean,
                judge: false,
                marked: None,
                native: false,
                holes: false,
                optimistic: None,
                proofs: false,
                ahead: &[],
                parts: None,
            };
            if wanted {
                // The theorems the file declares, as they are written.
                let names = &prepared.names;
                written = parsed
                    .commands
                    .iter()
                    .filter(|c| is_theorem(names, innermost(names, &c.stx)))
                    .filter_map(|c| declared_ident(names, &c.stx).map(|d| names.display(d).trim_start_matches("_root_.").to_string()))
                    .collect();
            }
            let mut aside = StatementReport::default();
            let finished = elaborate_module(&work, &mut prepared.names, &mut aside)?.macros;
            let mut interface = parsed.interface.clone();
            for (_, def) in &mut interface.macros {
                if let Some(done) = finished.get(&def.decl) {
                    *def = done.clone();
                }
            }
            prepared.session.add_module(&module.display, &interface);
        }
        prepared.join(module, &records_bytes)?;
        if wanted {
            let (before, began) = (report.statements + report.parts, Instant::now());
            display_module(&mut prepared, module, &written, parts, &mut report)?;
            report.modules += 1;
            if std::env::var_os("SHOMEI_SHOW_PROGRESS").is_some() {
                let resident = std::fs::read_to_string("/proc/self/statm").ok().and_then(|s| s.split(' ').nth(1)?.parse::<f64>().ok()).unwrap_or(0.0) * 4096.0 / (1u64 << 30) as f64;
                eprintln!("[display] {}: {} texts in {:.1} s; {resident:.1} GiB resident", module.display, report.statements + report.parts - before, began.elapsed().as_secs_f64());
            }
        }
    }
    report.seconds = started.elapsed().as_secs_f64();
    Ok(report)
}

/// A reader of texts: an elaborator of a file that imports `module` and nothing else, with nothing open.
fn reader(prepared: &crate::statements::Prepared, module: &HostModule, name: &str, text: &str) -> Result<FileElab> {
    let imports = [ImportOf { module: module.display.clone(), public: false, all: false, meta: false }];
    FileElab::new(prepared.env.clone(), prepared.info.clone(), name, false, &imports, text, &[]).map_err(HostError)
}

fn display_module(prepared: &mut crate::statements::Prepared, module: &HostModule, written: &[String], parts: usize, report: &mut DisplayReport) -> Result<()> {
    // The file the texts are read in: one command for each, after an import of the module.
    const READER: &str = "ShomeiDisplay.Reader";
    let header = format!("import {}\n", module.display);
    let mut elab = reader(prepared, module, READER, &header)?;
    elab.set_step_budget(Some(READ_BACK_STEPS));
    let mut items: Vec<Item> = Vec::new();
    for decl in module.theorems() {
        let Decl::Thm { val, .. } = decl else { continue };
        let theorem = prepared.env.store.names.display(val.name).to_string();
        let written = written.iter().any(|declared| names_it(&theorem, declared));
        items.push(Item::new(&theorem, val.ty, val.lparams.clone(), false, written));
        for part in parts_of(&mut elab, val.ty, parts) {
            let levels = levels_in(&mut elab, part, &val.lparams);
            items.push(Item::new(&theorem, part, levels, true, written));
        }
    }
    if items.is_empty() {
        return Ok(());
    }
    // The notations in force in a file that imports the module.
    let probe = prepared.session.read(READER, &format!("{header}example : True := True.intro\n"));
    let notations = probe.commands.first().map(|c| elab.notations(&c.syntax)).unwrap_or_default();
    report.notations = report.notations.max(notations.len());
    // For a reader.
    for item in items.iter().filter(|i| !i.part) {
        let text = elab.readable(item.term, &notations);
        report.readable_bytes += text.len();
        if report.readable.len() < 400 {
            report.readable.push((item.theorem.clone(), text));
        }
    }
    // A second reader, for the texts the first marks.  (With room to spare: what the first reader found within
    // its steps, the second is not to lose to a cache it does not have.)
    let mut second = reader(prepared, module, READER, &header)?;
    second.set_step_budget(Some(10 * READ_BACK_STEPS));
    // The short form first; what does not read back in it, with everything written.
    for form in [Form::Short, Form::Plain, Form::Explicit] {
        read_back(prepared, module, &header, &mut elab, &mut second, &notations, form, &mut items, report)?;
        if form == Form::Plain {
            for item in items.iter().filter(|i| i.marked.is_none()) {
                let (why, more) = item.reason.clone().unwrap_or_else(|| ("the text was not read".to_string(), None));
                *report.short_reasons.entry(why.clone()).or_default() += 1;
                let examples = report.short_examples.entry(why).or_default();
                if examples.len() < 3 {
                    examples.push(format!("{}: {}\n      {}", item.theorem, item.text.chars().take(500).collect::<String>(), more.unwrap_or_default()));
                }
            }
        }
    }
    for item in &items {
        if item.part {
            report.parts += 1;
        } else {
            report.statements += 1;
            report.written += item.written as usize;
        }
        match (&item.marked, &item.reason) {
            (Some(form), _) => {
                report.short += (*form != Form::Explicit) as usize;
                report.shown += (*form == Form::Short) as usize;
                if item.part {
                    report.parts_marked += 1;
                } else {
                    report.statements_marked += 1;
                    report.written_marked += item.written as usize;
                    report.bytes += item.text.len();
                }
            }
            (None, reason) => {
                let (why, more) = reason.clone().unwrap_or_else(|| ("the text was not read".to_string(), None));
                // A text with `_` in it that does not read back: the elaborator did not find what no text can
                // write.
                let (why, more) = match item.unwritable {
                    Some(what) => {
                        report.unwritable += 1;
                        (format!("the term has {what}, which no text can write"), Some(more.map_or(why.clone(), |more| format!("{why}: {more}"))))
                    }
                    None => (why, more),
                };
                *report.reasons.entry(why.clone()).or_default() += 1;
                let examples = report.examples.entry(why).or_default();
                if examples.len() < 3 {
                    let text: String = item.text.chars().take(400).collect();
                    examples.push(match more {
                        Some(more) => format!("{}: {text}\n      {more}", item.theorem),
                        None => format!("{}: {text}", item.theorem),
                    });
                }
            }
        }
    }
    Ok(())
}

/// Write the items that are not marked yet in the form `form`, read the texts back, and mark the ones that read
/// back as their terms.
#[allow(clippy::too_many_arguments)]
fn read_back(
    prepared: &mut crate::statements::Prepared,
    module: &HostModule,
    header: &str,
    elab: &mut FileElab,
    second: &mut FileElab,
    notations: &shomei_elab::display::Notations,
    form: Form,
    items: &mut [Item],
    report: &mut DisplayReport,
) -> Result<()> {
    const READER: &str = "ShomeiDisplay.Reader";
    // The items of this round, and whether the text of each parses.
    let round: Vec<usize> = (0..items.len()).filter(|&i| items[i].marked.is_none()).collect();
    let mut parses: rustc_hash::FxHashMap<usize, bool> = Default::default();
    for &i in &round {
        items[i].write(elab, form, notations);
        if items[i].too_long {
            items[i].reason = Some((format!("the text would be longer than {} KiB", TEXT_LIMIT >> 10), None));
        }
        parses.insert(i, !items[i].too_long);
    }
    // `example : T := sorry` for a type, `example := (t)` for a term, one on a line: the parser gives the tree of
    // each text.  A text that does not parse is taken out, and the rest is read again.
    let mut parsed;
    let mut kept: Vec<usize>;
    loop {
        kept = round.iter().copied().filter(|i| parses[i]).collect();
        let mut source = header.to_string();
        let mut line_of_item: Vec<usize> = Vec::new();
        for &i in &kept {
            line_of_item.push(source.matches('\n').count());
            let text = items[i].text.replace('\n', " ");
            match items[i].part {
                false => source.push_str(&format!("example : {text} := sorry\n")),
                true => source.push_str(&format!("example := ({text})\n")),
            }
        }
        parsed = prepared.session.read(READER, &source);
        // The lines the parser has an error on.
        let line_starts: Vec<usize> = std::iter::once(0).chain(source.match_indices('\n').map(|(i, _)| i + 1)).collect();
        let mut bad: Vec<(usize, String)> = parsed
            .notes
            .iter()
            .filter_map(|n| match n {
                // An error found at the first token of a line is about the line before, which did not end.
                shomei_elab::front::Note::ParseError { pos, message } => {
                    let pos = *pos as usize;
                    let line = line_starts.partition_point(|&s| s <= pos).saturating_sub(1);
                    let at = (0..=pos.min(source.len())).rev().find(|&at| source.is_char_boundary(at)).unwrap_or(0);
                    let before: String = source[..at].chars().rev().take(60).collect::<Vec<_>>().into_iter().rev().collect();
                    let near: String = source[at..].chars().take(30).collect();
                    let said = format!("{} at `{before}⟨here⟩{near}`", first_line(message));
                    Some((if line_starts.get(line) == Some(&pos) { line.saturating_sub(1) } else { line }, said))
                }
                _ => None,
            })
            .collect();
        bad.sort();
        bad.dedup_by_key(|(line, _)| *line);
        if bad.is_empty() {
            break;
        }
        let mut changed = false;
        for (line, said) in bad {
            let at = line_of_item.iter().rposition(|&l| l <= line).unwrap_or(0);
            let Some(&i) = kept.get(at) else { continue };
            if !parses[&i] {
                continue;
            }
            // A binder named by a word that is a token here: written again with the name between `«` and `»`.
            if let Some(word) = shomei_elab::display::unexpected_word(&said)
                && items[i].escaped.insert(word)
            {
                let before = std::mem::take(&mut items[i].text);
                items[i].write(elab, form, notations);
                if items[i].text != before && !items[i].too_long {
                    report.escaped += 1;
                    changed = true;
                    continue;
                }
            }
            parses.insert(i, false);
            items[i].reason = Some(("the text does not parse".to_string(), Some(said)));
            changed = true;
        }
        if !changed {
            break;
        }
    }
    let readable = parsed.commands.len() == kept.len() && !parsed.notes.iter().any(|n| matches!(n, shomei_elab::front::Note::ParseError { .. }));
    let tree_of = |k: usize, is_type: bool| -> Option<shomei_elab::parse::stx::Stx> {
        // declaration: modifiers, `example` optDeclSig declVal
        let example = parsed.commands.get(k)?.stx.args().get(1)?.clone();
        let (signature, value) = (example.args().get(1)?, example.args().get(2)?);
        match is_type {
            // optDeclSig: binders (typeSpec)?; typeSpec: `:` type
            true => signature.args().get(1)?.args().first()?.args().get(1).cloned(),
            // declValSimple: `:=` term …; the term is `(t)`
            false => value.args().get(1)?.args().get(1).cloned(),
        }
    };
    let store = &prepared.env.store;
    let is_theorem = |_: NameId| false;
    let progress = std::env::var_os("SHOMEI_SHOW_PROGRESS").is_some();
    for (k, &i) in kept.iter().enumerate() {
        let item = &mut items[i];
        let Some(tree) = readable.then(|| tree_of(k, !item.part)).flatten() else {
            item.reason = Some(("the text does not parse".to_string(), None));
            continue;
        };
        let syntax: Syntax = parsed.commands.get(k).map(|c| Arc::new(c.syntax.clone()) as Arc<dyn shomei_elab::elab::lean_meta::SyntaxView>);
        let began = Instant::now();
        let (read, outcome) = elab.term(&tree, &item.levels, !item.part, syntax.clone());
        if progress && began.elapsed().as_secs_f64() > 1.0 {
            eprintln!("[display]   {:.1} s to read {} bytes of {} ({})", began.elapsed().as_secs_f64(), item.text.len(), item.theorem, outcome.errors.first().map_or("read", |e| first_line(e)).chars().take(80).collect::<String>());
        }
        // A statement on its own is the same up to the names of its bound variables; a part is the same term.
        let same = |read: Option<ExprId>| {
            read.is_some_and(|read| {
                let mut comparison = shomei_store::s2::Comparison::new(store, &is_theorem);
                read == item.term || if item.part { comparison.reads_back(item.term, read) } else { comparison.reads_back_closed(item.term, read) }
            })
        };
        if !same(read) {
            item.reason = Some(match (read, outcome.errors.first().or(outcome.unsupported.first())) {
                (Some(read), _) => (
                    "the text reads back as another term".to_string(),
                    if item.part { shomei_store::s2::first_difference_read(store, item.term, read) } else { shomei_store::s2::first_difference_read_closed(store, item.term, read) },
                ),
                (None, Some(error)) if error.contains("(deterministic) timeout") => ("reading the text back takes more steps than a text is given".to_string(), None),
                (None, Some(error)) => {
                    // The message without what it is about.
                    let line = first_line(error);
                    (line.split(['`', '\'']).next().unwrap_or(line).trim().chars().take(60).collect(), Some(line.chars().take(300).collect()))
                }
                (None, None) => ("the text reads back as nothing".to_string(), None),
            });
            continue;
        }
        // What is marked reads back as the term for anyone who reads it.
        let (again, second_outcome) = second.term(&tree, &item.levels, !item.part, syntax);
        if !same(again) {
            let how = match again {
                Some(again) => if item.part { shomei_store::s2::first_difference_read(store, item.term, again) } else { shomei_store::s2::first_difference_read_closed(store, item.term, again) }.unwrap_or_else(|| "another term".to_string()),
                None => second_outcome.errors.first().or(second_outcome.unsupported.first()).map_or("nothing", |e| first_line(e)).to_string(),
            };
            report.violations.push(format!("{}: {}: the second reader reads {how}: {}", module.display, item.theorem, item.text.chars().take(2000).collect::<String>()));
        }
        item.marked = Some(form);
    }
    Ok(())
}
