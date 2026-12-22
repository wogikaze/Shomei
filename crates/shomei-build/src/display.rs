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
use crate::statements::{HostModule, ModuleWork, StatementOptions, StatementReport, elaborate_module, first_line, lean_options, prepare};
use shomei_elab::display::Display;
use shomei_elab::driver::{FileElab, ImportOf, Syntax};
use shomei_elab::expr::{E, Expr};
use shomei_host::{Host, HostError, Workspace};
use shomei_store::{Decl, ExprId, NameId};
use std::collections::BTreeMap;
use std::rc::Rc;
use std::time::Instant;

type Result<T> = std::result::Result<T, HostError>;

/// What writing terms out and reading them back found.
#[derive(Clone, Debug, Default)]
pub struct DisplayReport {
    /// The statements written out, and those whose text read back as the statement.
    pub statements: usize,
    pub statements_marked: usize,
    /// The parts of statements written out, and those whose text read back as the part.
    pub parts: usize,
    pub parts_marked: usize,
    /// Marked texts that a second reader, with nothing of the first, did not read as the term: there must be
    /// none.
    pub violations: Vec<String>,
    /// Why texts were not marked, each with how many.
    pub reasons: BTreeMap<String, usize>,
    /// The bytes of the statements' texts, and of the statements as the reader for people writes them.
    pub bytes: usize,
    pub readable_bytes: usize,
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
            "{} statements in {} modules in {:.1} s: {} read back ({:.1} %); {} parts: {} read back ({:.1} %); {} violations; {} bytes a statement written to read back, {} for a reader",
            self.statements,
            self.modules,
            self.seconds,
            self.statements_marked,
            rate(self.statements_marked, self.statements),
            self.parts,
            self.parts_marked,
            rate(self.parts_marked, self.parts),
            self.violations.len(),
            self.bytes / self.statements.max(1),
            self.readable_bytes / self.statements.max(1),
        )
    }
}

/// A term to write out and read back: a statement (a type) or a part of one.
struct Item {
    theorem: String,
    term: ExprId,
    levels: Vec<NameId>,
    is_type: bool,
    part: bool,
    text: String,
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
    use shomei_elab::level::{LNode, Level};
    let st = elab.store();
    let mut params: rustc_hash::FxHashSet<shomei_elab::name::Name> = Default::default();
    fn of_level(st: &shomei_elab::env::Store, l: Level, params: &mut rustc_hash::FxHashSet<shomei_elab::name::Name>) {
        match st.lv.get(l) {
            LNode::Zero | LNode::MVar(_) => {}
            LNode::Param(n) => {
                params.insert(n);
            }
            LNode::Succ(a) => of_level(st, a, params),
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                of_level(st, a, params);
                of_level(st, b, params);
            }
        }
    }
    let mut seen: rustc_hash::FxHashSet<Expr> = Default::default();
    let mut pending: Vec<Expr> = vec![term.into()];
    while let Some(e) = pending.pop() {
        if !seen.insert(e) {
            continue;
        }
        match st.get(e) {
            E::Sort(l) => of_level(st, l, &mut params),
            E::Const(_, ls) => {
                for &l in st.lv.list_get(ls) {
                    of_level(st, l, &mut params);
                }
            }
            E::App(f, a) => pending.extend([f, a]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => pending.extend([t, b]),
            E::Let(_, t, v, b, _) => pending.extend([t, v, b]),
            E::Proj(_, _, x) | E::MData(_, x) => pending.push(x),
            E::BVar(_) | E::FVar(_) | E::MVar(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) => {}
        }
    }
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
        if let Some(text) = prepared.sources.get(&module.display).and_then(|path| std::fs::read_to_string(path).ok()) {
            // The module as the statements' check processes it: its scopes followed, the host's part taken up.
            let parsed = prepared.session.read(&module.display, &text);
            let lean = if own { lean_options(workspace, &module.display) } else { Vec::new() };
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
                holes: false,
                optimistic: None,
            };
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
            display_module(&mut prepared, module, parts, &mut report)?;
            report.modules += 1;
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

fn display_module(prepared: &mut crate::statements::Prepared, module: &HostModule, parts: usize, report: &mut DisplayReport) -> Result<()> {
    // The file the texts are read in: one command for each, after an import of the module.
    const READER: &str = "ShomeiDisplay.Reader";
    let header = format!("import {}\n", module.display);
    let mut elab = reader(prepared, module, READER, &header)?;
    let mut items: Vec<Item> = Vec::new();
    for decl in module.theorems() {
        let Decl::Thm { val, .. } = decl else { continue };
        let theorem = prepared.env.store.names.display(val.name).to_string();
        let statement = Display::new(elab.store()).reparsable(val.ty.into());
        report.bytes += statement.len();
        items.push(Item { theorem: theorem.clone(), term: val.ty, levels: val.lparams.clone(), is_type: true, part: false, text: statement });
        for part in parts_of(&mut elab, val.ty, parts) {
            let levels = levels_in(&mut elab, part, &val.lparams);
            let text = Display::new(elab.store()).reparsable(part.into());
            items.push(Item { theorem: theorem.clone(), term: part, levels, is_type: false, part: true, text });
        }
    }
    if items.is_empty() {
        return Ok(());
    }
    // `example : T := sorry` for a type, `example := (t)` for a term: the parser gives the tree of each text.
    let mut source = header.clone();
    for item in &items {
        match item.is_type {
            true => source.push_str(&format!("example : {} := sorry\n", item.text)),
            false => source.push_str(&format!("example := ({})\n", item.text)),
        }
    }
    let parsed = prepared.session.read(READER, &source);
    // For a reader: with the notations in force in a file that imports the module.
    if let Some(first) = parsed.commands.first() {
        let notations = elab.notations(&first.syntax);
        report.notations = report.notations.max(notations.len());
        for item in items.iter().filter(|i| !i.part) {
            let text = elab.readable(item.term, &notations);
            report.readable_bytes += text.len();
            if report.readable.len() < 400 {
                report.readable.push((item.theorem.clone(), text));
            }
        }
    }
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
    let readable = parsed.commands.len() == items.len() && !parsed.notes.iter().any(|n| matches!(n, shomei_elab::front::Note::ParseError { .. }));
    // A second reader, for the texts the first marks.
    let mut second = reader(prepared, module, READER, &header)?;
    let store = &prepared.env.store;
    let is_theorem = |_: NameId| false;
    for (k, item) in items.iter().enumerate() {
        if item.part {
            report.parts += 1;
        } else {
            report.statements += 1;
        }
        let tree = if readable { tree_of(k, item.is_type) } else { None };
        let Some(tree) = tree else {
            *report.reasons.entry("the text does not parse".into()).or_default() += 1;
            continue;
        };
        let syntax: Syntax = parsed.commands.get(k).map(|c| Rc::new(c.syntax.clone()) as Rc<dyn shomei_elab::elab::lean_meta::SyntaxView>);
        let (read, outcome) = elab.term(&tree, &item.levels, item.is_type, syntax.clone());
        let same = |read: Option<ExprId>| read.is_some_and(|read| read == item.term || shomei_store::s2::Comparison::new(store, &is_theorem).types_agree(read, item.term));
        if !same(read) {
            let why = match (read, outcome.errors.first().or(outcome.unsupported.first())) {
                (Some(_), _) => "the text reads back as another term".to_string(),
                (None, Some(error)) => {
                    // The message without what it is about.
                    let line = first_line(error);
                    line.split(['`', '\'']).next().unwrap_or(line).trim().chars().take(60).collect()
                }
                (None, None) => "the text reads back as nothing".to_string(),
            };
            *report.reasons.entry(why).or_default() += 1;
            continue;
        }
        if item.part {
            report.parts_marked += 1;
        } else {
            report.statements_marked += 1;
        }
        // What is marked reads back as the term for anyone who reads it.
        let (again, _) = second.term(&tree, &item.levels, item.is_type, syntax);
        if !same(again) {
            report.violations.push(format!("{}: {}: {}", module.display, item.theorem, item.text.chars().take(200).collect::<String>()));
        }
    }
    Ok(())
}
