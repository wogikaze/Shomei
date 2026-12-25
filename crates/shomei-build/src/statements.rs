//! The statements of a project's theorems, elaborated by Shomei and compared with the host's (M1.2,
//! `quality/conformance.md`).
//!
//! A project's files are elaborated in import order, each command by command.  A theorem's statement is elaborated
//! by Shomei, with `sorry` for its proof, and compared with the statement the host made: the name, the universe
//! parameters and the type, with binder names and binder kinds (S2).  Everything else of the environment is the
//! host's: after each command, what the host made of it is taken up — the constants whose declaration ranges lie in
//! the command, and the records of what else the environment holds about them — so that every statement is
//! elaborated in the environment Lean elaborated it in, whatever Shomei made of the statements before it.
//!
//! What the host's records do not hold, Shomei follows itself: the commands that change the scope, the attributes
//! that last as long as their section, the commands that are macros.  When something of that kind is not followed,
//! the statements after it in the file are not taken as Shomei's ([`Run::taint`]).
//!
//! This is a measurement and a gate, not a way of building: nothing here is checked by the kernel, and what the host
//! made is taken on trust.  The project check (`project.rs`) is what decides.
//!
//! For looking into a result, two switches of the environment: `SHOMEI_DEBUG_THEOREM=name` prints what Shomei and
//! the host made of the theorems whose names end so, and `SHOMEI_SHOW_UNPLACED` what of the host's no command was
//! found for.  `SHOMEI_SHOW_COMMANDS` tells each command before it is elaborated: the last one told is the one a run
//! stands still at.
use crate::elab_data;
use crate::pack_build::{PackOptions, build_pack, is_current, locate};
use crate::project::{dependency_roots, outside_pack, project_modules};
use rustc_hash::{FxHashMap, FxHashSet};
use shomei_elab::clock::{Split, Timer};
use shomei_elab::driver::{FileElab, ImportOf, Stated, Syntax, read_records};
use shomei_elab::elab::lean_meta::catalog;
use shomei_elab::env::consts_of_decl;
use shomei_elab::front::{Note, Session};
use shomei_elab::modules::Exported;
use shomei_elab::name::{Name, Names};
use shomei_elab::parse::stx::Stx;
use shomei_elab::record::Record;
use shomei_host::read::{read_aux, read_decls};
use shomei_host::{DeclFiles, ExportRequest, Host, HostError, Workspace};
use shomei_store::aux::{ConstKind, Entry};
use shomei_store::env::ModuleAux;
use shomei_store::name::NameId;
use shomei_store::{Decl, pack};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::{Duration, Instant};

mod definitions;
pub(crate) use definitions::Definitions;
pub use definitions::{DefinitionRecord, Made};

type Result<T> = std::result::Result<T, HostError>;

fn fail<T>(message: impl Into<String>) -> Result<T> {
    Err(HostError(message.into()))
}

/// How the statements of a project are checked.
#[derive(Clone, Debug)]
pub struct StatementOptions {
    /// The targets of the project to check (its default targets when empty).
    pub targets: Vec<String>,
    /// The roots of the dependencies' pack, when they are not to be found from the project's imports.
    pub pack_roots: Option<Vec<String>>,
    pub pack_options: PackOptions,
    /// Where the host's files for the project's modules are (`.lake/shomei` of the project by default): the project
    /// check writes them.
    pub exports: Option<PathBuf>,
    /// Only the modules whose names start with one of these are elaborated; the others are taken from the host.
    pub only: Vec<String>,
    /// Elaborate each file once before anything of the host's is there for it, recording what each command reads,
    /// and keep what stands when the host's part arrives (`architecture/fallback.md`, the declaration stage).
    pub optimistic: bool,
    pub timeout: Duration,
}

impl Default for StatementOptions {
    fn default() -> Self {
        Self { targets: Vec::new(), pack_roots: None, pack_options: PackOptions::default(), exports: None, only: Vec::new(), optimistic: false, timeout: Duration::from_secs(3600) }
    }
}

/// What came of one theorem's statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Shomei's statement is the host's.
    Agrees,
    /// Shomei made a statement, and it is not the host's: an S2 violation.
    Differs(String),
    /// Shomei met something it does not support, and made no statement.
    Unsupported(String),
    /// Shomei's elaboration ended in an error, with nothing unsupported noted.
    Failed(String),
    /// Shomei made a statement the host has none for: Lean did not accept the theorem (S1), or names it otherwise.
    NotInHost,
}

#[derive(Clone, Debug)]
pub struct TheoremRecord {
    pub module: String,
    pub name: String,
    /// The command of the file that declares it, by index, and the line the command begins at.
    pub command: usize,
    pub line: usize,
    pub verdict: Verdict,
    /// The processor time the statement took.
    pub seconds: f64,
    /// What Shomei made of the theorem's proof, and the time that took.
    pub proof: Proof,
    pub proof_seconds: f64,
    /// Where the time of both went (all of it `rest` while the clock is off).
    pub split: Split,
    /// The parts its proof was taken into, when proofs are taken apart.
    pub parts: Vec<crate::parts::PartRecord>,
}

/// What Shomei made of a theorem's proof.
#[derive(Clone, Debug, Default)]
pub enum Proof {
    /// The proof was not elaborated: the statement is not Shomei's, or proofs were not asked for.
    #[default]
    NotTried,
    /// The theorem as its command came to it with its proof, and before it what the proof made for itself that
    /// the host did not make the same (auxiliary lemmas, matchers: names no source refers to), each under a name
    /// of its own (`…._shomei`) so that it stands beside the host's.  Whether they stand is the kernel's to say.
    Own { theorem: Decl, apart: Vec<Decl> },
    /// The proof needs something Shomei does not support.
    Unsupported(String),
    /// The proof ended in an error.
    Failed(String),
}

/// The outcome of checking a project's statements.
#[derive(Clone, Debug, Default)]
pub struct StatementReport {
    pub theorems: Vec<TheoremRecord>,
    /// The commands that declare something else, when proofs are asked for ([`ModuleWork::proofs`]).
    pub definitions: Vec<DefinitionRecord>,
    /// The modules elaborated.
    pub modules: usize,
    pub commands: usize,
    /// Commands elaborated by Shomei besides theorems (scope commands) that ended in an error.
    pub scope_errors: Vec<String>,
    /// Constants and records of the host that no command could be found for: they were taken up before the
    /// module's first command.
    pub unplaced_constants: usize,
    pub unplaced_records: usize,
    /// What the host's constants could not be taken up for.
    pub adoption_errors: Vec<String>,
    /// Where the statements of a file stopped being taken as Shomei's, and why: a command that changes what the
    /// commands after it are elaborated in was not followed.
    pub taints: Vec<String>,
    /// `local` attributes that only tactics read and that could not be applied.
    pub tactic_attribute_errors: usize,
    /// With [`StatementOptions::optimistic`]: the theorems whose statements, made before the host's part of the
    /// file was there, stood when it arrived, and the ones that were made again.
    pub kept: Vec<String>,
    pub remade: Vec<String>,
    pub seconds: f64,
}

/// The counts of a report by verdict.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Tally {
    pub agrees: usize,
    pub differs: usize,
    pub unsupported: usize,
    pub failed: usize,
    pub not_in_host: usize,
}

impl StatementReport {
    /// What another report says besides, of other modules.
    pub(crate) fn absorb(&mut self, other: StatementReport) {
        self.theorems.extend(other.theorems);
        self.definitions.extend(other.definitions);
        self.modules += other.modules;
        self.commands += other.commands;
        self.scope_errors.extend(other.scope_errors);
        self.unplaced_constants += other.unplaced_constants;
        self.unplaced_records += other.unplaced_records;
        self.adoption_errors.extend(other.adoption_errors);
        self.taints.extend(other.taints);
        self.tactic_attribute_errors += other.tactic_attribute_errors;
        self.kept.extend(other.kept);
        self.remade.extend(other.remade);
        self.seconds += other.seconds;
    }

    pub fn tally(&self) -> Tally {
        let mut t = Tally::default();
        for theorem in &self.theorems {
            match theorem.verdict {
                Verdict::Agrees => t.agrees += 1,
                Verdict::Differs(_) => t.differs += 1,
                Verdict::Unsupported(_) => t.unsupported += 1,
                Verdict::Failed(_) => t.failed += 1,
                Verdict::NotInHost => t.not_in_host += 1,
            }
        }
        t
    }

    pub fn summary(&self) -> String {
        let t = self.tally();
        let total = self.theorems.len().max(1);
        format!(
            "{} theorems in {} modules ({} commands) in {:.1} s: {} agree ({:.1} %), {} differ, {} not in the host, {} unsupported, {} failed",
            self.theorems.len(),
            self.modules,
            self.commands,
            self.seconds,
            t.agrees,
            100.0 * t.agrees as f64 / total as f64,
            t.differs,
            t.not_in_host,
            t.unsupported,
            t.failed
        )
    }

    /// What Shomei did not support or failed at, by its first line, most frequent first.
    pub fn reasons(&self) -> Vec<(String, usize)> {
        let mut counts: FxHashMap<String, usize> = FxHashMap::default();
        for theorem in &self.theorems {
            let reason = match &theorem.verdict {
                Verdict::Unsupported(r) => format!("unsupported: {}", r.lines().next().unwrap_or("")),
                Verdict::Failed(r) => format!("failed: {}", r.lines().next().unwrap_or("")),
                _ => continue,
            };
            *counts.entry(reason).or_default() += 1;
        }
        let mut list: Vec<(String, usize)> = counts.into_iter().collect();
        list.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        list
    }
}

/// The kinds of commands Shomei elaborates itself besides theorems: the ones that change the scope declarations
/// are elaborated in.
const SCOPE_COMMANDS: [&str; 12] = [
    "Lean.Parser.Command.namespace",
    "Lean.Parser.Command.section",
    "Lean.Parser.Command.end",
    "Lean.Parser.Command.open",
    "Lean.Parser.Command.variable",
    "Lean.Parser.Command.universe",
    "Lean.Parser.Command.set_option",
    "Lean.Parser.Command.include",
    "Lean.Parser.Command.omit",
    "Lean.Parser.Command.export",
    "Lean.Parser.Command.noncomputableSection",
    "Lean.Parser.Command.eoi",
];

/// The kinds of commands of which nothing is elaborated here: all they do is in what the host made of them (the
/// constants, and the records of what else the environment holds) or in what the reader follows (syntax and
/// macros).  The `local` attributes of a declaration are not in the records: they are applied here.  A command of
/// another kind is followed through its macro; when it has none, nothing after it in the file is taken as
/// Shomei's ([`Run::taint`]).
const ADOPTED_COMMANDS: [&str; 34] = [
    "Lean.Parser.Command.declaration",
    "lemma",
    "Lean.Parser.Command.mutual",
    "Lean.Parser.Command.moduleDoc",
    "Lean.Parser.Command.deriving",
    "Lean.Parser.Command.attribute",
    "Lean.Parser.Command.addDocString",
    "Lean.Parser.Command.syntax",
    "Lean.Parser.Command.syntaxAbbrev",
    "Lean.Parser.Command.syntaxCat",
    "Lean.Parser.Command.macro",
    "Lean.Parser.Command.macro_rules",
    "Lean.Parser.Command.notation",
    "Lean.Parser.Command.mixfix",
    "Lean.Parser.Command.elab",
    "Lean.Parser.Command.elab_rules",
    "Lean.Parser.Command.binderPredicate",
    "Lean.Parser.Command.classAbbrev",
    "Lean.Parser.Command.initialize_simps_projections",
    "Lean.Parser.Command.registerTryTactic",
    "Lean.Parser.Command.check",
    "Lean.Parser.Command.eval",
    "Lean.Parser.Command.print",
    "Lean.Parser.Command.printAxioms",
    "Lean.Parser.Command.synth",
    "Lean.Parser.Command.reduce",
    "Lean.Elab.ConfigEval.declareTacticConfig",
    "Mathlib.Notation3.notation3",
    "Batteries.Tactic.Alias.alias",
    "Batteries.Tactic.Alias.aliasLR",
    "commandSuppress_compilation",
    "adaptationNoteCmd",
    "Architect.blueprintComment",
    "Lean.Parser.Command.eoi",
];

/// The commands among those that leave nothing in the environment or in the scope.
const NOTHING_COMMANDS: [&str; 8] = [
    "Lean.Parser.Command.moduleDoc",
    "Lean.Parser.Command.check",
    "Lean.Parser.Command.eval",
    "Lean.Parser.Command.print",
    "Lean.Parser.Command.printAxioms",
    "Lean.Parser.Command.synth",
    "Lean.Parser.Command.reduce",
    "Lean.Parser.Command.eoi",
];

/// The attributes that only tactics read.  A `local` one that could not be applied changes no statement that is
/// elaborated without running a tactic, and statements that run one are not Shomei's yet.
const TACTIC_ATTRIBUTES: [&str; 25] = [
    "simp", "simps", "simpsAttr", "ext", "aesop", "grind", "norm_cast", "push_cast", "fun_prop", "gcongr", "norm_num", "positivity",
    "continuity", "measurability", "mono", "field_simps", "congr", "symm", "refl", "trans", "bound", "simproc", "gcongrAttr",
    "push", "pushAttr",
];

pub(crate) fn kind_name(names: &Names, stx: &Stx) -> String {
    stx.node_kind().map(|k| names.display(k).to_string()).unwrap_or_default()
}

/// Whether `full`, a constant's name, is what a declaration written as `declared` in some namespace declares.
pub(crate) fn names_it(full: &str, declared: &str) -> bool {
    full == declared || full.strip_suffix(declared).is_some_and(|before| before.ends_with('.'))
}

/// The command under the `… in` and the `#guard_msgs in` of `stx`.
pub(crate) fn innermost<'a>(names: &Names, stx: &'a Stx) -> &'a Stx {
    let mut at = stx;
    while matches!(kind_name(names, at).as_str(), "Lean.Parser.Command.in" | "Lean.guardMsgsCmd") {
        match at.args().last() {
            Some(next) => at = next,
            None => break,
        }
    }
    at
}

/// `stx` with the command under its `… in` replaced by what `f` makes of it.  None when `f` gives none, and under
/// `#guard_msgs in`: what is written there may be there to fail.
fn map_innermost(names: &Names, stx: &Stx, f: &mut dyn FnMut(&Stx) -> Option<Stx>) -> Option<Stx> {
    match kind_name(names, stx).as_str() {
        "Lean.guardMsgsCmd" => None,
        "Lean.Parser.Command.in" => {
            let Stx::Node(info, kind, args) = stx else { return None };
            let mut args: Vec<Stx> = args.to_vec();
            let last = args.len().checked_sub(1)?;
            args[last] = map_innermost(names, &args[last], f)?;
            Some(Stx::Node(*info, *kind, args.into()))
        }
        _ => f(stx),
    }
}

/// Where the first token of a tree begins and where its last token ends, in the file.
pub(crate) fn first_pos(stx: &Stx) -> Option<usize> {
    match stx {
        Stx::Missing => None,
        Stx::Atom(info, _) | Stx::Ident(info, ..) => info.pos().map(|p| p as usize),
        Stx::Node(_, _, args) => args.iter().find_map(first_pos),
    }
}

pub(crate) fn last_end(stx: &Stx) -> Option<usize> {
    match stx {
        Stx::Missing => None,
        Stx::Atom(info, _) | Stx::Ident(info, ..) => info.end().map(|p| p as usize),
        Stx::Node(_, _, args) => args.iter().rev().find_map(last_end),
    }
}

pub(crate) fn span(stx: &Stx) -> Option<(usize, usize)> {
    Some((first_pos(stx)?, last_end(stx)?))
}

/// Whether the command (with nothing around it) declares a theorem.
pub(crate) fn is_theorem(names: &Names, inner: &Stx) -> bool {
    match kind_name(names, inner).as_str() {
        "lemma" => true,
        "Lean.Parser.Command.declaration" => inner.args().get(1).is_some_and(|d| kind_name(names, d) == "Lean.Parser.Command.theorem"),
        _ => false,
    }
}

/// Whether the command (with nothing around it) is an `example`.
pub(crate) fn is_example(names: &Names, inner: &Stx) -> bool {
    kind_name(names, inner) == "Lean.Parser.Command.declaration" && inner.args().get(1).is_some_and(|d| kind_name(names, d) == "Lean.Parser.Command.example")
}

/// The identifier a declaration declares, when `stx` is one (through `… in`).
pub(crate) fn declared_ident(names: &Names, stx: &Stx) -> Option<Name> {
    let stx = innermost(names, stx);
    let inner = match kind_name(names, stx).as_str() {
        "Lean.Parser.Command.declaration" | "lemma" => stx.args().get(1)?,
        _ => return None,
    };
    // keyword, declId, …
    let decl_id = inner.args().get(1)?;
    match decl_id.args().first()? {
        Stx::Ident(_, _, name, _) => Some(*name),
        _ => None,
    }
}

/// The theorem `stx` declares with `sorry` for its proof and without attributes or documentation, through
/// `… in`; none when `stx` declares no theorem.  `examples`: an `example` that gives a type counts as one.
fn statement_command(names: &Names, stx: &Stx, examples: bool) -> Option<Stx> {
    theorem_command(names, stx, examples, false)
}

/// The theorem `stx` declares with `sorry` for its proof, and everything else as written.
pub(crate) fn without_proof(names: &Names, stx: &Stx) -> Option<Stx> {
    map_innermost(names, stx, &mut |inner| catalog::theorem_without_proof(names, inner))
}

/// The same with the theorem's proof kept (`proof`): what is elaborated to get the theorem as Shomei proves it.
fn theorem_command(names: &Names, stx: &Stx, examples: bool, proof: bool) -> Option<Stx> {
    map_innermost(names, stx, &mut |inner| {
        let as_theorem = if examples { catalog::example_as_theorem(names, inner, names.of("example")) } else { None };
        let inner = as_theorem.as_ref().unwrap_or(inner);
        let stubbed = if proof { catalog::theorem_with_proof(names, inner)? } else { catalog::theorem_without_proof(names, inner)? };
        // declModifiers: the documentation and the attributes say nothing of the statement.
        let Stx::Node(info, kind, args) = &stubbed else { return None };
        let Stx::Node(modifiers_info, modifiers_kind, modifiers) = args.first()? else { return None };
        let mut modifiers: Vec<Stx> = modifiers.to_vec();
        let none = Stx::node(names.of("null"), Vec::new());
        for slot in modifiers.iter_mut().take(2) {
            *slot = none.clone();
        }
        let modifiers = Stx::Node(*modifiers_info, *modifiers_kind, modifiers.into());
        Some(Stx::Node(*info, *kind, vec![modifiers, args[1].clone()].into()))
    })
}

/// Whether the attribute instance (of `attribute [...]` or of `@[...]`) is one the host's records do not hold: a
/// `local` one, or an erasure (`-attr`), which lasts as long as the section it is in.
fn is_unrecorded(names: &Names, instance: &Stx) -> bool {
    match kind_name(names, instance).as_str() {
        "Lean.Parser.Command.eraseAttr" => true,
        "Lean.Parser.Term.attrInstance" => {
            // attrKind attr
            let how = instance.args().first().and_then(|k| k.args().first()).and_then(|k| k.args().first());
            how.is_some_and(|k| kind_name(names, k) == "Lean.Parser.Term.local")
        }
        _ => false,
    }
}

/// The name of the attribute of an instance, as far as its syntax tells.
fn attribute_name(names: &Names, instance: &Stx) -> String {
    let Some(attr) = instance.args().get(1) else { return String::new() };
    if let Stx::Ident(_, _, name, _) = attr {
        return names.display(*name).to_string();
    }
    let kind = kind_name(names, attr);
    if kind == "Lean.Parser.Attr.simple"
        && let Some(Stx::Ident(_, _, name, _)) = attr.args().first()
    {
        return names.display(*name).to_string();
    }
    kind.rsplit('.').next().unwrap_or_default().to_string()
}

/// The command `attribute [...] ids` (through `… in`) as far as the host's records do not hold it: with its
/// `local` attributes and its erasures alone, and their names.  None when it has none, or is no such command.
fn unrecorded_attributes(names: &Names, stx: &Stx) -> Option<(Stx, Vec<String>)> {
    let mut found = Vec::new();
    let command = map_innermost(names, stx, &mut |inner| {
        if kind_name(names, inner) != "Lean.Parser.Command.attribute" {
            return None;
        }
        // `attribute [` instances `]` ids
        let Stx::Node(info, kind, args) = inner else { return None };
        let Stx::Node(list_info, list_kind, list) = args.get(2)? else { return None };
        let comma = list.iter().find(|a| matches!(a, Stx::Atom(..))).cloned();
        let mut kept: Vec<Stx> = Vec::new();
        for instance in list.iter().filter(|i| is_unrecorded(names, i)) {
            if !kept.is_empty() {
                kept.push(comma.clone()?);
            }
            kept.push(instance.clone());
            found.push(attribute_name(names, instance));
        }
        if kept.is_empty() {
            return None;
        }
        let mut args: Vec<Stx> = args.to_vec();
        args[2] = Stx::Node(*list_info, *list_kind, kept.into());
        Some(Stx::Node(*info, *kind, args.into()))
    })?;
    Some((command, found))
}

/// The `local` attributes among the `@[...]` of the declaration `inner`.
fn local_attributes_of(names: &Names, inner: &Stx) -> Vec<Stx> {
    // declModifiers: docComment? attributes? …; attributes: `@[` instances `]`
    let Some(attributes) = inner.args().first().and_then(|m| m.args().get(1)).and_then(|a| a.args().first()) else { return Vec::new() };
    let Some(list) = attributes.args().get(1) else { return Vec::new() };
    list.args().iter().filter(|i| is_unrecorded(names, i)).cloned().collect()
}

fn has_atom(stx: &Stx, text: &str) -> bool {
    match stx {
        Stx::Atom(_, atom) => atom.trim() == text,
        Stx::Node(_, _, args) => args.iter().any(|a| has_atom(a, text)),
        _ => false,
    }
}

/// Whether the declaration is `local instance …`.
fn is_local_instance(names: &Names, inner: &Stx) -> bool {
    if kind_name(names, inner) != "Lean.Parser.Command.declaration" {
        return false;
    }
    let Some(instance) = inner.args().get(1) else { return false };
    kind_name(names, instance) == "Lean.Parser.Command.instance" && instance.args().first().is_some_and(|kind| has_atom(kind, "local"))
}

/// What the host's files say of the modules outside the pack, as a module's share of them.
pub(crate) struct HostModule {
    pub(crate) name: NameId,
    pub(crate) display: String,
    pub(crate) is_module: bool,
    pub(crate) imports: Vec<shomei_store::aux::Import>,
    decls: Vec<Decl>,
    /// The declarations the module is elaborated against: its own, and the ones it lists that the host wrote with
    /// another module (Lean lets two modules that are not imported together declare the same name; the host's
    /// export has each name once).
    elab_decls: Vec<Decl>,
    private: Vec<Entry>,
    exported: Vec<Entry>,
}

impl HostModule {
    /// The theorems the host made of the module.
    pub(crate) fn theorems(&self) -> impl Iterator<Item = &Decl> {
        self.decls.iter().filter(|d| matches!(d, Decl::Thm { .. }))
    }

    /// A module the host made nothing of: a file that is elaborated with nothing to take up.
    pub(crate) fn empty(name: NameId, display: String, is_module: bool, imports: Vec<shomei_store::aux::Import>) -> Self {
        HostModule { name, display, is_module, imports, decls: Vec::new(), elab_decls: Vec::new(), private: Vec::new(), exported: Vec::new() }
    }
}

/// How a module shows its constants to importers: the kind each has in the exported view.
fn exported_kinds(module: &HostModule) -> Option<FxHashMap<NameId, ConstKind>> {
    module.is_module.then(|| {
        let mut kinds = FxHashMap::default();
        for entry in &module.exported {
            if let Entry::Consts { names, kinds: k } = entry {
                kinds.extend(names.iter().copied().zip(k.iter().copied()));
            }
        }
        kinds
    })
}

fn kind_of(decl: &Decl, name: NameId) -> ConstKind {
    match decl {
        Decl::Axiom { .. } => ConstKind::Axiom,
        Decl::Def { .. } => ConstKind::Def,
        Decl::Thm { .. } => ConstKind::Thm,
        Decl::Opaque { .. } => ConstKind::Opaque,
        Decl::Quot { .. } => ConstKind::Quot,
        Decl::Inductive { types, ctors, .. } => {
            if types.iter().any(|t| t.val.name == name) {
                ConstKind::Induct
            } else if ctors.iter().any(|c| c.val.name == name) {
                ConstKind::Ctor
            } else {
                ConstKind::Rec
            }
        }
    }
}

/// The session that reads a project's modules, for threads to take turns with.
pub(crate) struct Reader(std::sync::Mutex<Session>);

impl Reader {
    fn new(session: Session) -> Self {
        Reader(std::sync::Mutex::new(session))
    }

    fn session(&self) -> std::sync::MutexGuard<'_, Session> {
        self.0.lock().expect("a reader that did not stop within a file")
    }

    /// [`Session::read`], over the environment as it is.
    pub(crate) fn read(&self, module: &str, text: &str) -> shomei_elab::front::ParsedFile {
        self.session().read(module, text)
    }

    /// [`Session::add_module`], of a module that is not in the environment yet.
    pub(crate) fn add_module(&self, name: &str, interface: &shomei_elab::front::Interface) {
        self.session().add_module(name, interface)
    }

    /// [`Reader::read`], over the environment as it was at `extent`.
    pub(crate) fn read_within(&self, extent: shomei_store::env::Extent, module: &str, text: &str) -> shomei_elab::front::ParsedFile {
        let mut session = self.session();
        session.within(Some(extent));
        let parsed = session.read(module, text);
        session.within(None);
        parsed
    }

    /// [`Reader::add_module`], as when the environment was as at `extent`.
    pub(crate) fn add_module_within(&self, extent: shomei_store::env::Extent, name: &str, interface: &shomei_elab::front::Interface) {
        let mut session = self.session();
        session.within(Some(extent));
        session.add_module(name, interface);
        session.within(None);
    }
}

/// What the checks of a project's statements work on: the environment of its dependencies, and what the host made
/// of each of its modules.
pub(crate) struct Prepared {
    pub(crate) env: Arc<shomei_store::env::Env>,
    pub(crate) info: shomei_elab::info::Info,
    pub(crate) session: Reader,
    pub(crate) names: Names,
    pub(crate) modules: Vec<HostModule>,
    /// The modules whose statements are checked: the project's own.
    pub(crate) project: std::collections::BTreeMap<String, PathBuf>,
    /// The sources of the modules outside the pack: the project's, and those of its dependencies that the pack
    /// does not hold, which are read for their syntax and their scopes.
    pub(crate) sources: std::collections::BTreeMap<String, PathBuf>,
    meta_dir: PathBuf,
    meta_file: FxHashMap<String, usize>,
}

impl Prepared {
    /// The module of that name, among the modules outside the pack.
    pub(crate) fn module(&self, display: &str) -> Option<usize> {
        self.modules.iter().position(|m| m.display == display)
    }
}

pub(crate) fn prepare(host: &Host, workspace: &Workspace, options: &StatementOptions) -> Result<Prepared> {
    let project = project_modules(workspace, &options.targets)?;
    if project.is_empty() {
        return fail(format!("{}: the project has no modules to check", workspace.root.display()));
    }
    let roots = match &options.pack_roots {
        Some(roots) => roots.clone(),
        None => dependency_roots(workspace, host, &project)?,
    };
    let location = locate(workspace, &roots)?;
    let open = |path: &std::path::Path| pack::open(path).map_err(|e| HostError(format!("{}: {e}", path.display())));
    let with_data = |pack: pack::Pack| elab_data::open(&location.pack, &pack.info).map(|data| (pack, data));
    let usable = |p: &pack::Pack| is_current(&p.info) && elab_data::is_present(&location.pack, &p.info);
    let find = || location.pack.is_file().then(|| open(&location.pack).ok()).flatten().filter(usable).and_then(|p| with_data(p).ok());
    let (opened, base_info) = elab_data::found_or_made(&location.pack, find, || {
        let pack_options = PackOptions { exports: Some(location.exports.clone()), ..options.pack_options.clone() };
        build_pack(host, workspace, &roots, &location.pack, &pack_options)?;
        with_data(open(&location.pack)?)
    })?;
    crate::catalog::read_or_make(workspace, &location.pack, options.pack_options.threads)?;
    crate::catalog::enforce(&opened.env, &location.pack, false);
    let pack::Pack { env, parser, macros, .. } = opened;
    let mut sources = project.clone();
    sources.extend(outside_pack(workspace, host, &env, &project)?);
    let env = Arc::new(env);
    let store = &env.store;

    // The host's files for the project's modules: the project check writes them.
    let exports = options.exports.clone().unwrap_or_else(|| workspace.root.join(".lake/shomei"));
    let files = DeclFiles { decls: exports.join("decls.ndjson"), modules: exports.join("decls.modules.ndjson"), axioms: None };
    let (aux_private, aux_exported) = (exports.join("aux.private.ndjson"), exports.join("aux.exported.ndjson"));
    for file in [&files.decls, &files.modules, &aux_private, &aux_exported] {
        if !file.is_file() {
            return fail(format!("{}: the host's files for the project are not there; the project check writes them", file.display()));
        }
    }
    let mut stream: Vec<(u32, Decl)> = Vec::new();
    let listed = read_decls(store, &files, |module, decl| {
        stream.push((module, decl));
        Ok(())
    })?;
    let private = read_aux(store, &aux_private)?;
    let exported = read_aux(store, &aux_exported)?;
    let loaded = Loaded {
        env: env.clone(),
        parser: parser.as_slice(),
        macros: macros.as_slice(),
        info: base_info,
        listed: &listed,
        stream: &stream,
        private: &private,
        exported: &exported,
        exports: &exports,
    };
    prepare_with(host, workspace, loaded, project, sources, options.timeout)
}

/// What a project check has in hand when the statements of its modules are to be elaborated: the pack's
/// environment with what the pack carries for reading and for elaborating, and the host's files for the modules
/// outside the pack, as read.
pub(crate) struct Loaded<'a> {
    pub(crate) env: Arc<shomei_store::env::Env>,
    pub(crate) parser: &'a [u8],
    pub(crate) macros: &'a [u8],
    pub(crate) info: shomei_elab::info::Info,
    pub(crate) listed: &'a [shomei_host::read::ModuleDecls],
    pub(crate) stream: &'a [(u32, Decl)],
    pub(crate) private: &'a shomei_store::aux::AuxInfo,
    pub(crate) exported: &'a shomei_store::aux::AuxInfo,
    /// Where the host's files are: its elaboration data goes there too.
    pub(crate) exports: &'a std::path::Path,
}

pub(crate) fn prepare_with(
    host: &Host,
    workspace: &Workspace,
    loaded: Loaded,
    project: std::collections::BTreeMap<String, PathBuf>,
    sources: std::collections::BTreeMap<String, PathBuf>,
    timeout: Duration,
) -> Result<Prepared> {
    let Loaded { env, parser, macros, info: base_info, listed, stream, private, exported, exports } = loaded;
    let store = &env.store;
    let entries_of = |aux: &shomei_store::aux::AuxInfo, name: NameId| -> Vec<Entry> {
        aux.module_index(name).map(|i| aux.entries_of(i).cloned().collect()).unwrap_or_default()
    };
    let mut modules: Vec<HostModule> = Vec::new();
    let mut module_of_block: FxHashMap<u32, usize> = FxHashMap::default();
    for (block, module) in listed.iter().enumerate() {
        if env.module_index(module.info.name).is_some() {
            continue;
        }
        module_of_block.insert(block as u32, modules.len());
        modules.push(HostModule {
            name: module.info.name,
            display: store.names.display(module.info.name).to_string(),
            is_module: module.info.is_module,
            imports: module.info.imports.clone(),
            decls: Vec::new(),
            elab_decls: Vec::new(),
            private: entries_of(private, module.info.name),
            exported: entries_of(exported, module.info.name),
        });
    }
    for (block, decl) in stream {
        if let Some(&index) = module_of_block.get(block) {
            modules[index].decls.push(decl.clone());
        }
    }
    // What a module lists and another module's block holds: the host writes a constant once, of the first module that
    // has it, which may be one of the pack that the module at hand does not see.
    let mut home: FxHashMap<NameId, (usize, usize)> = FxHashMap::default();
    for (m, module) in modules.iter().enumerate() {
        for (d, decl) in module.decls.iter().enumerate() {
            for c in decl.consts() {
                home.entry(c.name).or_insert((m, d));
            }
        }
    }
    for m in 0..modules.len() {
        let own: FxHashSet<NameId> = modules[m].decls.iter().flat_map(|d| d.consts().into_iter().map(|c| c.name)).collect();
        let mut borrowed: Vec<(usize, usize)> = Vec::new();
        let mut of_the_pack: Vec<u32> = Vec::new();
        for entry in &modules[m].private {
            if let Entry::Consts { names, .. } = entry {
                for name in names {
                    if own.contains(name) {
                        continue;
                    }
                    if let Some(&(other, d)) = home.get(name) {
                        if other != m && !borrowed.contains(&(other, d)) {
                            borrowed.push((other, d));
                        }
                    } else if let Some(c) = env.find_anywhere(*name)
                        && !of_the_pack.contains(&c.row.unit)
                    {
                        of_the_pack.push(c.row.unit);
                    }
                }
            }
        }
        let mut elab_decls = modules[m].decls.clone();
        elab_decls.extend(borrowed.into_iter().map(|(other, d)| modules[other].decls[d].clone()));
        elab_decls.extend(of_the_pack.into_iter().map(|unit| env.decl(unit)));
        modules[m].elab_decls = elab_decls;
    }

    // The elaboration data of the same modules.
    let meta_dir = exports.join("elab-meta");
    let export_note = std::fs::read_to_string(exports.join("export.ok")).unwrap_or_default();
    let wanted = format!("{export_note}\n{}", shomei_host::tool::elab_meta_version_id());
    if std::fs::read_to_string(exports.join("elab-meta.ok")).ok().as_deref() != Some(wanted.as_str()) {
        let _ = std::fs::remove_file(exports.join("elab-meta.ok"));
        let _ = std::fs::remove_dir_all(&meta_dir);
        let names: Vec<String> = modules.iter().map(|m| m.display.clone()).collect();
        let request = ExportRequest { roots: names.clone(), only: Some(names), ..ExportRequest::default() };
        host.export_elab_meta(workspace, &request, &meta_dir, timeout)?;
        std::fs::write(exports.join("elab-meta.ok"), &wanted).map_err(|e| HostError(format!("{}: {e}", exports.display())))?;
    }
    let listed_meta = std::fs::read_to_string(meta_dir.join("modules.txt")).map_err(|e| HostError(format!("{}: {e}", meta_dir.display())))?;
    let meta_file: FxHashMap<String, usize> = listed_meta.lines().enumerate().map(|(i, m)| (m.to_string(), i)).collect();

    let session = Session::of_pack(env.clone(), parser, macros).map_err(HostError)?;
    let names = Names::new(env.clone());
    Ok(Prepared { env, info: base_info, session: Reader::new(session), names, modules, project, sources, meta_dir, meta_file })
}

impl Prepared {
    /// The elaboration data the host wrote for a module.
    pub(crate) fn records_bytes(&self, module: &HostModule) -> Vec<u8> {
        match self.meta_file.get(module.display.as_str()) {
            Some(i) => std::fs::read(self.meta_dir.join(format!("{i}.jsonl"))).unwrap_or_default(),
            None => Vec::new(),
        }
    }

    /// The module as the host made it joins the environment, for the modules after it.
    pub(crate) fn join(&mut self, module: &HostModule, records_bytes: &[u8]) -> Result<()> {
        let env = &self.env;
        let declared: FxHashSet<NameId> = module.decls.iter().flat_map(|d| d.consts().into_iter().map(|c| c.name)).collect();
        let mut also_holds = Vec::new();
        for entry in &module.private {
            if let Entry::Consts { names, .. } = entry {
                also_holds.extend(names.iter().copied().filter(|n| !declared.contains(n) && env.find_anywhere(*n).is_some()));
            }
        }
        let keep = |e: &Entry| !matches!(e, Entry::Consts { .. });
        let aux = ModuleAux {
            exported: exported_kinds(module),
            entries: module.private.iter().filter(|e| keep(e)).cloned().collect(),
            exported_entries: module.is_module.then(|| module.exported.iter().filter(|e| keep(e)).cloned().collect()),
            also_holds,
        };
        let index = env.add_module(module.name, module.is_module, &module.imports, &module.decls, &aux).map_err(HostError)?;
        shomei_elab::driver::add_module_records(&mut self.info, &mut self.names, records_bytes, index, &module.display);
        Ok(())
    }
}

/// Check the statements of the theorems of the project at `workspace`.
pub fn check_statements(host: &Host, workspace: &Workspace, options: &StatementOptions) -> Result<StatementReport> {
    let started = Instant::now();
    let mut prepared = prepare(host, workspace, options)?;
    let mut report = StatementReport::default();
    let modules = std::mem::take(&mut prepared.modules);
    for module in &modules {
        let records_bytes = prepared.records_bytes(module);
        let own = prepared.project.contains_key(&module.display);
        let judge = own && (options.only.is_empty() || options.only.iter().any(|p| module.display.starts_with(p.as_str())));
        if let Some(text) = prepared.sources.get(&module.display).and_then(|path| std::fs::read_to_string(path).ok()) {
            let parsed = prepared.session.read(&module.display, &text);
            let mut interface = parsed.interface.clone();
            let lean = if own { lean_options(workspace, &module.display) } else { Vec::new() };
            // First with nothing of the host's for the file, when asked: what stands of that is kept.
            let before = match options.optimistic && judge {
                true => Some(elaborate_with_holes(&prepared.env, prepared.env.extent(), &prepared.info, module, &text, &parsed, &lean)?),
                false => None,
            };
            let work = ModuleWork {
                env: &prepared.env,
                extent: None,
                info: &prepared.info,
                module,
                text: &text,
                parsed: &parsed,
                records_bytes: &records_bytes,
                options: &lean,
                judge,
                marked: None,
                native: false,
                holes: false,
                optimistic: before.as_deref(),
                proofs: false,
                ahead: &[],
                parts: None,
            };
            // A module whose statements are not asked for is elaborated all the same for its scopes: the macros it
            // defines are finished where they are defined.
            let mut aside = StatementReport::default();
            let finished = elaborate_module(&work, &mut prepared.names, if judge { &mut report } else { &mut aside })?.macros;
            // The modules after this one expand with its macros as the elaborator finished them.
            for (_, def) in &mut interface.macros {
                if let Some(done) = finished.get(&def.decl) {
                    *def = done.clone();
                }
            }
            if judge {
                report.modules += 1;
                report.commands += parsed.commands.len();
            }
            prepared.session.add_module(&module.display, &interface);
        }
        prepared.join(module, &records_bytes)?;
    }
    report.seconds = started.elapsed().as_secs_f64();
    Ok(report)
}

/// Elaborate a module's file before anything of the host's is there for it: the theorems' statements as far as
/// they can be made, the declarations of other kinds left as holes.  What each command came to, with what it read.
pub(crate) fn elaborate_with_holes(
    env: &Arc<shomei_store::env::Env>,
    extent: shomei_store::env::Extent,
    info: &shomei_elab::info::Info,
    module: &HostModule,
    text: &str,
    parsed: &shomei_elab::front::ParsedFile,
    options: &[(String, String)],
) -> Result<Vec<Option<Optimistic>>> {
    let empty = HostModule::empty(module.name, module.display.clone(), module.is_module, module.imports.clone());
    let work = ModuleWork {
        env,
        extent: Some(extent),
        info,
        module: &empty,
        text,
        parsed,
        records_bytes: &[],
        options,
        judge: true,
        marked: None,
        native: true,
        holes: true,
        optimistic: None,
                proofs: false,
                ahead: &[],
                parts: None,
    };
    let mut aside = StatementReport::default();
    // The names the elaboration makes are the session's: a copy of the table would name them apart.
    let mut names = Names::new(env.clone());
    Ok(elaborate_module(&work, &mut names, &mut aside)?.optimistic)
}

/// The Lean options the module is built with: those of the library of the project it belongs to.
pub(crate) fn lean_options(workspace: &Workspace, module: &str) -> Vec<(String, String)> {
    let of_lib = workspace.libs.iter().find(|lib| lib.roots.iter().any(|root| module == root || module.starts_with(&format!("{root}."))));
    let Some(lib) = of_lib.or(workspace.libs.first()) else { return Vec::new() };
    lib.options
        .iter()
        .map(|(name, value)| {
            let value = match value {
                shomei_host::workspace::OptionValue::Bool(b) => b.to_string(),
                shomei_host::workspace::OptionValue::Nat(n) => n.to_string(),
                shomei_host::workspace::OptionValue::Str(s) => s.clone(),
            };
            (name.clone(), value)
        })
        .collect()
}

/// One module to work on: its text as read, and what the host made of it.
pub(crate) struct ModuleWork<'a> {
    pub(crate) env: &'a Arc<shomei_store::env::Env>,
    /// How much of the environment is there for the module, when more was added already (None: all of it).
    pub(crate) extent: Option<shomei_store::env::Extent>,
    pub(crate) info: &'a shomei_elab::info::Info,
    pub(crate) module: &'a HostModule,
    pub(crate) text: &'a str,
    pub(crate) parsed: &'a shomei_elab::front::ParsedFile,
    pub(crate) records_bytes: &'a [u8],
    pub(crate) options: &'a [(String, String)],
    /// Whether the statements of the module's theorems are elaborated and compared.
    pub(crate) judge: bool,
    /// The statements of the theorems whose names contain this are elaborated too (statements put into a file
    /// to see what Shomei makes of them).
    pub(crate) marked: Option<&'a str>,
    /// Nothing of the host's is there to take up: the theorems Shomei makes stay, a declaration of another kind
    /// ends what is Shomei's in the file, and the statement of an `example` is elaborated as a theorem's.
    pub(crate) native: bool,
    /// With `native`: the declarations of other kinds are holes the host fills later, not the end of what is
    /// Shomei's; what each command reads is recorded.
    pub(crate) holes: bool,
    /// What the commands came to in an elaboration with holes (by command): a statement made there stands here
    /// when what it read is not among what has arrived since.
    pub(crate) optimistic: Option<&'a [Option<Optimistic>]>,
    /// Whether the proofs of the theorems whose statements are Shomei's are elaborated too.
    pub proofs: bool,
    /// Declarations written in modules before this one that are not in the environment yet (the order the kernel
    /// is given the declarations in puts them in a module after this one): the file's elaborator is given the
    /// ones of the modules the file sees, as Lean has them when it elaborates the file.
    pub ahead: &'a [Ahead<'a>],
    /// Whether and how the proofs are taken apart.
    pub parts: Option<&'a crate::parts::PartsWork>,
}

/// A declaration given to a file's elaborator ahead of its place in the environment ([`ModuleWork::ahead`]).
pub(crate) struct Ahead<'a> {
    /// The module it is written in, by its index in the environment, and what that module shows its importers
    /// (none: everything).
    pub module: u32,
    pub shown: Option<&'a FxHashMap<NameId, ConstKind>>,
    pub decl: &'a Decl,
}

/// What a command came to when the file was elaborated before the host's part of it was there.
#[derive(Clone, Debug)]
pub(crate) struct Optimistic {
    reads: shomei_elab::reads::ReadSet,
    /// It went as it would with everything there, as far as it can tell: no error in a command that changes the
    /// scope, nothing left out.
    clean: bool,
    /// Of a theorem command: the statements made, the errors, what was unsupported, the time taken.
    theorem: Option<(Vec<Stated>, Vec<String>, Vec<String>, f64)>,
}

/// What elaborating a module gives besides its report.
pub(crate) struct Elaborated {
    /// The macros the module defines, as finished.
    pub(crate) macros: FxHashMap<Name, shomei_elab::front::macros::MacroDef>,
    /// With [`ModuleWork::holes`]: what each command came to.
    pub(crate) optimistic: Vec<Option<Optimistic>>,
}

/// Where the host's constants and records of a module belong among the module's commands.
struct Placement {
    records: Vec<Record>,
    /// The declarations (indices into the module's) and records of each command.
    decls_of: Vec<Vec<usize>>,
    records_of: Vec<Vec<usize>>,
    /// Those no command was found for: taken up before the first command.
    early_decls: Vec<usize>,
    early_records: Vec<usize>,
    /// The constants with a declaration range, with where it begins.
    range_of: FxHashMap<Name, usize>,
    line_starts: Vec<usize>,
}

impl Placement {
    fn line_of(&self, offset: usize) -> usize {
        self.line_starts.partition_point(|&s| s <= offset)
    }
}

/// The declaration a record of the host is about: the record is taken up with the command that declares it, or
/// with the `attribute` command that gave it the attribute.  None for a record that no command is to bring: a
/// namespace and an alias of `export` are registered as the commands that make them are elaborated here, and a
/// use of another module says nothing to the elaborator.
pub(crate) fn subject(record: &Record) -> Option<Name> {
    use shomei_elab::record::Tag;
    Some(match record {
        Record::Tag(Tag::Namespace, _) | Record::Alias { .. } | Record::ExtraModUse { .. } | Record::DeclRanges { .. } => return None,
        Record::Tag(_, name)
        | Record::Reducibility { name, .. }
        | Record::Simproc { name, .. }
        | Record::LibEntry { name, .. }
        | Record::Instance { name, .. }
        | Record::DefaultInstance { name, .. }
        | Record::Class { name, .. }
        | Record::Structure { name, .. }
        | Record::AuxParentProjection { name, .. }
        | Record::Projection { name, .. }
        | Record::NoConfusion { name, .. }
        | Record::SparseCasesOn { name, .. }
        | Record::Matcher { name, .. }
        | Record::CongrKinds { name, .. }
        | Record::Congr { name, .. }
        | Record::FunIndInfo { name, .. }
        | Record::StructuralRec { name, .. }
        | Record::Ext { name, .. }
        | Record::Refl { name, .. }
        | Record::PartialFixpointMonotone { name, .. }
        | Record::NoIndex { name, .. }
        | Record::Coe { name, .. }
        | Record::CustomEliminator { name, .. }
        | Record::UnificationHint { name, .. }
        | Record::IndirectModUse { name, .. }
        | Record::DeprecatedArg { name, .. }
        | Record::GrindSymbolPrio { name, .. } => *name,
        Record::SimpThm { thm, proof, .. } => (*thm).or(*proof)?,
        Record::SimpUnfold { unfold, .. } | Record::SimpUnfoldThms { unfold, .. } => *unfold,
        Record::Macro { decl, .. } | Record::TermElab { decl, .. } => *decl,
        Record::GrindEmatch { thm, .. } => *thm,
        Record::GrindExt { ext, .. } => *ext,
        Record::GrindCases { cases, .. } => *cases,
        Record::GrindInj { inj, .. } => *inj,
        Record::GrindFunCC { fun_cc, .. } => *fun_cc,
    })
}

/// The attributes that make a record of this kind when an `attribute` command gives them, by name; none for a
/// record that only a declaration makes.
fn attributes_of(names: &Names, record: &Record) -> Vec<String> {
    use shomei_elab::record::Tag;
    let one = |s: &str| vec![s.to_string()];
    match record {
        Record::Instance { .. } => one("instance"),
        Record::DefaultInstance { .. } => one("default_instance"),
        Record::Reducibility { .. } => ["reducible", "irreducible", "semireducible", "instance_reducible", "implicit_reducible"].map(str::to_string).to_vec(),
        Record::SimpThm { set, .. } if matches!(names.display(*set).to_string().as_str(), "Mathlib.Tactic.Push.pushExt" | "Mathlib.Tactic.Push.pullExt") => {
            vec!["push".into(), "pushAttr".into()]
        }
        Record::LibEntry { set, .. } => match names.display(*set).to_string().as_str() {
            "Lean.Meta.Symm.symmExt" => one("symm"),
            "Batteries.Tactic.transExt" => one("trans"),
            "Mathlib.Tactic.GCongr.gcongrExt" => one("gcongr"),
            "Mathlib.Tactic.GCongr.forwardExt" => one("gcongr_forward"),
            set if set.starts_with("Aesop.ruleSet.") => ["aesop", "bound", "bound_forward", "measurability", "continuity"].map(str::to_string).to_vec(),
            _ => one("fun_prop"),
        },
        Record::SimpThm { set, .. } | Record::SimpUnfold { set, .. } | Record::SimpUnfoldThms { set, .. } => one(&names.display(*set)),
        Record::Simproc { set, .. } if names.display(*set).to_string() == "Mathlib.Meta.NormNum.normNumExt" => one("norm_num"),
        Record::Simproc { set, .. } if names.display(*set).to_string() == "Mathlib.Meta.Positivity.positivityExt" => one("positivity"),
        Record::Simproc { set, .. } => vec![names.display(*set).to_string(), "simproc".into()],
        Record::Ext { .. } => one("ext"),
        Record::Refl { .. } => one("refl"),
        Record::Coe { .. } | Record::Tag(Tag::CoeDecl, _) => one("coe"),
        Record::Congr { .. } => one("congr"),
        Record::UnificationHint { .. } => one("unification_hint"),
        Record::CustomEliminator { .. } => vec!["induction_eliminator".into(), "cases_eliminator".into()],
        Record::PartialFixpointMonotone { .. } => one("partial_fixpoint_monotone"),
        Record::Tag(Tag::ElabAsElim, _) => one("elab_as_elim"),
        Record::Tag(Tag::MatchPattern, _) => one("match_pattern"),
        Record::Tag(Tag::ElabWithoutExpectedType, _) => one("elab_without_expected_type"),
        Record::GrindEmatch { .. } | Record::GrindExt { .. } | Record::GrindCases { .. } | Record::GrindInj { .. } | Record::GrindFunCC { .. } | Record::GrindSymbolPrio { .. } => {
            one("grind")
        }
        _ => Vec::new(),
    }
}

/// An `attribute [...] ids` command of a file: the attributes it gives that the host records (not the `local`
/// ones, not the erasures), and the declarations it names, as written.
struct AttributeCommand {
    command: usize,
    attributes: Vec<String>,
    targets: Vec<String>,
}

fn attribute_commands(names: &Names, parsed: &shomei_elab::front::ParsedFile) -> Vec<AttributeCommand> {
    let mut out = Vec::new();
    for (k, command) in parsed.commands.iter().enumerate() {
        let inner = innermost(names, &command.stx);
        if kind_name(names, inner) != "Lean.Parser.Command.attribute" {
            continue;
        }
        let instances = inner.args().get(2).map(|list| list.args()).unwrap_or_default();
        let attributes: Vec<String> = instances
            .iter()
            .filter(|i| kind_name(names, i) == "Lean.Parser.Term.attrInstance" && !is_unrecorded(names, i))
            .map(|i| attribute_name(names, i))
            .collect();
        let targets: Vec<String> = inner
            .args()
            .get(4)
            .map(|ids| ids.args())
            .unwrap_or_default()
            .iter()
            .filter_map(|id| match id {
                Stx::Ident(_, _, name, _) => Some(names.display(*name).trim_start_matches("_root_.").to_string()),
                _ => None,
            })
            .collect();
        if !attributes.is_empty() {
            out.push(AttributeCommand { command: k, attributes, targets });
        }
    }
    out
}

/// Whether `name` is one a deriving handler gives a constant under the type it derives for: `T.ofNat` and
/// `T.ofNat_ctorIdx` of an enumeration, `T.match_on_same_ctor` (a name with macro scopes) and its `het`.
fn named_by_a_handler(names: &Names, name: Name) -> bool {
    let is = |part: &shomei_elab::name::Part, text: &str| matches!(part, shomei_elab::name::Part::Str(s) if names.sym_str(*s) == text);
    let parts = names.parts(name);
    parts.last().is_some_and(|p| is(p, "ofNat") || is(p, "ofNat_ctorIdx")) || parts.iter().any(|p| is(p, "match_on_same_ctor"))
}

/// The declarations of `decls` that use each of those at `wanted`, by name.  A wanted one that uses another comes
/// before it.
fn users_of(store: &shomei_store::store::Store, decls: &[Decl], wanted: &[usize]) -> Vec<(Name, Vec<Name>)> {
    use shomei_store::expr::E;
    let place: FxHashMap<NameId, usize> = wanted.iter().enumerate().map(|(at, &i)| (decls[i].main_name(), at)).collect();
    let mut users: Vec<Vec<Name>> = vec![Vec::new(); wanted.len()];
    // Of the wanted ones, those each is used by.
    let mut waits: Vec<Vec<usize>> = vec![Vec::new(); wanted.len()];
    for decl in decls {
        let mut seen: FxHashSet<shomei_store::ExprId> = FxHashSet::default();
        let mut stack = decl.exprs();
        let mut used: FxHashSet<usize> = FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match store.node(e).view() {
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, body) | E::Pi(_, _, t, body) => stack.extend([t, body]),
                E::Let(_, t, v, body, _) => stack.extend([t, v, body]),
                E::MData(_, y) | E::Proj(_, _, y) => stack.push(y),
                E::Const(n, _) => used.extend(place.get(&n)),
                _ => {}
            }
        }
        let user = decl.main_name();
        for at in used {
            if place.get(&user) != Some(&at) {
                users[at].push(user.into());
                waits[at].extend(place.get(&user));
            }
        }
    }
    let mut order: Vec<usize> = Vec::new();
    while let Some(at) = (0..wanted.len()).find(|at| !order.contains(at) && waits[*at].iter().all(|u| order.contains(u))) {
        order.push(at);
    }
    order.into_iter().map(|at| (decls[wanted[at]].main_name().into(), std::mem::take(&mut users[at]))).collect()
}

fn place(work: &ModuleWork, names: &mut Names) -> Result<Placement> {
    let (module, text, parsed) = (work.module, work.text, work.parsed);
    let store = &work.env.store;
    let records = read_records(names, work.records_bytes).map_err(|e| HostError(format!("{}: {e}", module.display)))?;
    // Where things are: a declaration range gives a line (from 1) and a column (in characters).
    let line_starts: Vec<usize> = std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect();
    let offset_of = |line: u32, column: u32| -> usize {
        let start = line_starts.get((line as usize).saturating_sub(1)).copied().unwrap_or(text.len());
        text[start..].char_indices().nth(column as usize).map_or(text.len(), |(i, _)| start + i)
    };
    let command_at = |offset: usize| -> Option<usize> {
        let k = parsed.commands.partition_point(|c| (c.end as usize) <= offset);
        (k < parsed.commands.len() && (parsed.commands[k].start as usize) <= offset).then_some(k)
    };
    let mut range_of: FxHashMap<Name, usize> = FxHashMap::default();
    for record in &records {
        if let Record::DeclRanges { name, range, .. } = record {
            range_of.insert(*name, offset_of(range[0], range[1]));
        }
    }
    let private_root: Option<Name> = records.iter().find_map(|record| match record {
        Record::DeclRanges { name, .. } if names.is_private(*name) => {
            let parts = names.parts(*name);
            let cut = parts.iter().position(|p| matches!(p, shomei_elab::name::Part::Num(0)))?;
            Some(parts[..=cut].iter().fold(Name::ANON, |n, p| names.mk(n, *p)))
        }
        _ => None,
    });
    // The command of a constant: the one its declaration range begins in, or that of the nearest prefix of its
    // name that has one (what a declaration makes besides itself is named under it).
    // A declaration that is public has auxiliary declarations with private names (`_private.Module.0.Name.aux`):
    // their prefixes are looked up by the public form too.
    let public_form = |names: &Names, name: Name| -> Option<Name> {
        let parts = names.parts(name);
        let cut = parts.iter().position(|p| matches!(p, shomei_elab::name::Part::Num(0)))?;
        if !matches!(parts.first(), Some(shomei_elab::name::Part::Str(s)) if names.sym_str(*s) == "_private") {
            return None;
        }
        Some(parts[cut + 1..].iter().fold(Name::ANON, |n, p| names.mk(n, *p)))
    };
    // What a deriving handler names under the type is of the command it ran for, which may be a later one.
    let mut of_handlers: FxHashMap<Name, usize> = FxHashMap::default();
    // And the other way about: the instance of a private type is private, its `instInhabitedT.default` is not.
    let private_form = |names: &Names, name: Name| -> Option<Name> {
        let own = private_root.filter(|_| name != Name::ANON && !names.is_private(name))?;
        Some(names.parts(name).iter().fold(own, |n, p| names.mk(n, *p)))
    };
    let command_of = |names: &Names, of_handlers: &FxHashMap<Name, usize>, mut name: Name| -> Option<usize> {
        loop {
            if let Some(&k) = of_handlers.get(&name) {
                return Some(k);
            }
            if let Some(&offset) = range_of.get(&name) {
                return command_at(offset);
            }
            if let Some(&offset) = public_form(names, name).and_then(|public| range_of.get(&public)) {
                return command_at(offset);
            }
            if let Some(&offset) = private_form(names, name).and_then(|private| range_of.get(&private)) {
                return command_at(offset);
            }
            if name == Name::ANON {
                return None;
            }
            name = names.prefix(name);
        }
    };

    let by_handlers: Vec<usize> = (0..module.elab_decls.len())
        .filter(|&i| {
            let name = Name::from(module.elab_decls[i].main_name());
            !range_of.contains_key(&name) && named_by_a_handler(names, name)
        })
        .collect();
    if !by_handlers.is_empty() {
        for (name, users) in users_of(store, &module.elab_decls, &by_handlers) {
            // The users come after what they use, and are resolved first.
            let first = users.iter().filter_map(|&u| command_of(names, &of_handlers, u)).min();
            of_handlers.extend(first.map(|k| (name, k)));
        }
    }

    let count = parsed.commands.len();
    let mut decls_of: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut early_decls: Vec<usize> = Vec::new();
    for (i, decl) in module.elab_decls.iter().enumerate() {
        let placed = decl.consts().iter().find_map(|c| command_of(names, &of_handlers, c.name.into()));
        match placed {
            Some(k) => decls_of[k].push(i),
            None => early_decls.push(i),
        }
    }

    // A record belongs to the command that declares what it is about, or to the `attribute` command after it
    // that gave the attribute.  Of the records of one kind about one declaration, the last ones are those of the
    // `attribute` commands that name it, in order; the ones before them are the declaration's own.
    let attribute_commands = attribute_commands(names, parsed);
    let mut records_of: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut early_records: Vec<usize> = Vec::new();
    let mut groups: FxHashMap<(Name, Vec<String>), Vec<usize>> = FxHashMap::default();
    let mut order: Vec<(Name, Vec<String>)> = Vec::new();
    for (i, record) in records.iter().enumerate() {
        let Some(name) = subject(record) else { continue };
        let key = (name, attributes_of(names, record));
        let group = groups.entry(key.clone()).or_default();
        if group.is_empty() {
            order.push(key);
        }
        group.push(i);
    }
    for key in order {
        let (name, attributes) = &key;
        let group = &groups[&key];
        let declared = command_of(names, &of_handlers, *name);
        let full = names.display(*name).to_string();
        let given: Vec<usize> = attribute_commands
            .iter()
            .filter(|a| declared.is_none_or(|d| a.command > d))
            .filter(|a| a.attributes.iter().any(|x| attributes.contains(x)) && a.targets.iter().any(|t| names_it(&full, t)))
            .map(|a| a.command)
            .collect();
        let own = group.len().saturating_sub(given.len());
        for (n, &i) in group.iter().enumerate() {
            let placed = if n < own { declared } else { Some(given[n - own]) };
            match placed.or(given.first().copied()) {
                Some(k) => records_of[k].push(i),
                None => early_records.push(i),
            }
        }
    }
    for of_command in &mut records_of {
        of_command.sort_unstable();
    }
    early_records.sort_unstable();
    // The proof an `attribute [simp] f` command makes for its simp theorem (`f._simp_1`) is named under `f`, and is the
    // `attribute` command's all the same: that of the first command with a record of it.
    let mut proof_at: FxHashMap<NameId, usize> = FxHashMap::default();
    for (k, of_command) in records_of.iter().enumerate() {
        for &i in of_command {
            if let Record::SimpThm { proof: Some(proof), .. } = &records[i] {
                proof_at.entry(proof.id()).or_insert(k);
            }
        }
    }
    for k in 0..count {
        for i in std::mem::take(&mut decls_of[k]) {
            let name = module.elab_decls[i].main_name();
            let aux = names.last_str(name.into()).is_some_and(|s| s.starts_with("_simp_"));
            let to = proof_at.get(&name).copied().filter(|&at| aux && at > k).unwrap_or(k);
            decls_of[to].push(i);
        }
        decls_of[k].sort_unstable();
    }
    if std::env::var_os("SHOMEI_SHOW_UNPLACED").is_some() {
        for &i in early_decls.iter().take(12) {
            eprintln!("[unplaced] {}: {}", module.display, store.names.display(module.elab_decls[i].main_name()));
        }
        for &i in early_records.iter().take(12) {
            eprintln!("[unplaced] {}: {}", module.display, records[i].to_json(names).to_string().chars().take(160).collect::<String>());
        }
    }
    Ok(Placement { records, decls_of, records_of, early_decls, early_records, range_of, line_starts })
}

/// Take up what the host made of command `k` (`None`: what no command was found for).
fn adopt_host(elab: &mut FileElab, work: &ModuleWork, placement: &Placement, k: Option<usize>, stx: &Stx) -> std::result::Result<(), String> {
    let module = work.module;
    let (decls, recs) = match k {
        Some(k) => (&placement.decls_of[k], &placement.records_of[k]),
        None => (&placement.early_decls, &placement.early_records),
    };
    if decls.is_empty() && recs.is_empty() {
        return Ok(());
    }
    let shown = exported_kinds(module);
    let export_of = |decl: &Decl, name: NameId| -> Exported {
        match &shown {
            None => Exported::AsIs,
            Some(kinds) => match kinds.get(&name) {
                None => Exported::Absent,
                Some(kind) if *kind == kind_of(decl, name) => Exported::AsIs,
                Some(_) => Exported::Axiom,
            },
        }
    };
    let mut consts = Vec::new();
    for &i in decls {
        let decl = &module.elab_decls[i];
        // One of another module's that the file has through its imports is there already.
        if i >= module.decls.len() && decl.consts().iter().any(|c| elab.finds(c.name)) {
            continue;
        }
        for c in consts_of_decl(decl) {
            let export = export_of(decl, c.name.id());
            consts.push((c, export));
        }
    }
    let recs: Vec<Record> = recs.iter().map(|&i| placement.records[i].clone()).collect();
    elab.adopt(stx, consts, &recs)
}

pub(crate) fn first_line(text: &str) -> &str {
    text.lines().next().unwrap_or("")
}

/// The work on the commands of one module, in order.
struct Run<'a> {
    elab: FileElab,
    work: &'a ModuleWork<'a>,
    placement: &'a Placement,
    /// The host's theorems of the module: their universe parameters and types.
    host_theorems: FxHashMap<NameId, (&'a Vec<NameId>, shomei_store::ExprId)>,
    report: &'a mut StatementReport,
    /// Why the statements from here on are not taken as Shomei's: a command before them changed what they are
    /// elaborated in (the scope, an attribute in force for the section, the file's syntax), and it was not
    /// followed here.  Such a statement could come out differently without anything going wrong in it (S2).
    tainted: Option<String>,
    /// With holes: what each command came to.
    made: Vec<Option<Optimistic>>,
    /// With holes: the command being worked on left something out (a `local` attribute of a declaration that is
    /// a hole).
    left_out: bool,
    /// What has arrived from the host so far that an elaboration with holes did not have.
    arrived: shomei_elab::reads::Arrived,
    /// A command that changes what the commands after it are elaborated in did not go, with holes, as it goes
    /// now: nothing made with holes after it stands.
    diverged: bool,
}

impl<'a> Run<'a> {
    /// Take up what the host made of the command `k` (`None`: of what no command was found for).
    fn adopt(&mut self, stx: &Stx, k: Option<usize>, line: usize) {
        self.adopt_but(stx, k, line, None)
    }

    /// [`Run::adopt`]; `same`: a constant that was there with holes just as it arrives now (a theorem whose
    /// statement was made then), so that what read it then read what is there now.
    fn adopt_but(&mut self, stx: &Stx, k: Option<usize>, line: usize, same: Option<NameId>) {
        if self.work.optimistic.is_some() {
            self.note_arrival(k, same);
        }
        if let Err(error) = adopt_host(&mut self.elab, self.work, self.placement, k, stx) {
            let error = first_line(&error).to_string();
            self.report.adoption_errors.push(format!("{}: {error}", self.work.module.display));
            self.taint(line, format!("what the host made could not be taken up: {error}"));
        }
    }

    /// What the host made of the command `k` joins what has arrived: its constants, the namespaces their names
    /// make, the classes it registers instances of.
    fn note_arrival(&mut self, k: Option<usize>, same: Option<NameId>) {
        let (decls, records) = match k {
            Some(k) => (&self.placement.decls_of[k], &self.placement.records_of[k]),
            None => (&self.placement.early_decls, &self.placement.early_records),
        };
        let names = self.elab.names();
        let arrived = &mut self.arrived;
        let class = |arrived: &mut shomei_elab::reads::Arrived, class: Name| {
            if arrived.classes.insert(class) {
                arrived.class_bits.push(shomei_elab::reads::class_bits_of(names.lean_hash(class)));
            }
        };
        for &i in decls {
            for constant in self.work.module.elab_decls[i].consts() {
                let name = Name::from(constant.name);
                if same != Some(constant.name) {
                    arrived.names.insert(name);
                }
                let mut prefix = names.prefix(name);
                while prefix != Name::ANON {
                    arrived.namespaces.insert(prefix);
                    prefix = names.prefix(prefix);
                }
            }
        }
        for &i in records {
            let record = &self.placement.records[i];
            match record {
                Record::Instance { class: Some(c), .. } | Record::DefaultInstance { class: c, .. } => class(arrived, *c),
                Record::Instance { class: None, .. } | Record::UnificationHint { .. } => arrived.everything = true,
                // What only tactics read, and what says of a constant what its declaration says too.
                Record::SimpThm { .. } | Record::SimpUnfold { .. } | Record::SimpUnfoldThms { .. } | Record::DeclRanges { .. } => continue,
                Record::Tag(shomei_elab::record::Tag::Defeq | shomei_elab::record::Tag::BackwardDefeq | shomei_elab::record::Tag::Protected, _) => continue,
                _ => {}
            }
            if let Some(about) = subject(record) {
                arrived.names.insert(about);
            }
        }
    }

    fn taint(&mut self, line: usize, why: String) {
        if self.tainted.is_none() {
            self.report.taints.push(format!("{}:{line}: {why}", self.work.module.display));
            self.tainted = Some(why);
        }
    }

    /// Elaborate the command `stx`, which changes what the commands after it are elaborated in.  `tactics_only`:
    /// all it changes is what tactics read.
    fn native(&mut self, stx: &Stx, line: usize, syntax: &Syntax, what: &str, tactics_only: bool) {
        let outcome = self.elab.command(stx, syntax.clone());
        self.settle(&outcome, line, what, tactics_only);
    }

    fn settle(&mut self, outcome: &shomei_elab::driver::Outcome, line: usize, what: &str, tactics_only: bool) {
        let Some(error) = outcome.errors.first().or(outcome.unsupported.first()) else { return };
        let error = first_line(error);
        self.report.scope_errors.push(format!("{}:{line}: {what}: {error}", self.work.module.display));
        if tactics_only {
            self.report.tactic_attribute_errors += 1;
        } else {
            self.taint(line, format!("`{what}`: {error}"));
        }
    }

    /// The constant that the declaration of the command `k` written as `declared` declares (an instance without a
    /// name: the one constant of the command with a place in the file).
    fn declared_const(&self, k: usize, declared: Option<&str>) -> Option<NameId> {
        let (module, store) = (self.work.module, &self.work.env.store);
        let mut placed = self.placement.decls_of[k]
            .iter()
            .flat_map(|&i| module.elab_decls[i].consts())
            .map(|c| c.name)
            .filter(|name| self.placement.range_of.contains_key(&Name::from(*name)));
        match declared {
            Some(declared) => placed.find(|name| names_it(&store.names.display(*name).to_string(), declared)),
            None => placed.next(),
        }
    }

    /// What a command does that is neither a theorem's statement nor in what the host made of it: followed here,
    /// or else the rest of the file is not taken as Shomei's.
    fn follow(&mut self, stx: &Stx, k: usize, line: usize, syntax: &Syntax, depth: usize) {
        let (inner, kind, unrecorded) = {
            let names = self.elab.names();
            let inner = innermost(names, stx).clone();
            let kind = kind_name(names, &inner);
            (inner, kind, unrecorded_attributes(names, stx))
        };
        let short = kind.rsplit('.').next().unwrap_or_default().to_string();
        if SCOPE_COMMANDS.contains(&kind.as_str()) {
            self.native(stx, line, syntax, &short, false);
        } else if let Some((command, attributes)) = unrecorded {
            let tactics_only = attributes.iter().all(|a| TACTIC_ATTRIBUTES.contains(&a.as_str()));
            self.native(&command, line, syntax, &format!("attribute [{}]", attributes.join(", ")), tactics_only);
        } else if self.work.holes && ADOPTED_COMMANDS.contains(&kind.as_str()) {
            // A hole: the host fills it.  Its `local` attributes are left out until then.
            let names = self.elab.names();
            let in_mutual = inner.args().get(1).is_some_and(|list| list.args().iter().any(|d| is_local_instance(names, d) || !local_attributes_of(names, d).is_empty()));
            self.left_out |= is_local_instance(names, &inner) || !local_attributes_of(names, &inner).is_empty() || in_mutual;
        } else if self.work.native && ADOPTED_COMMANDS.contains(&kind.as_str()) && !NOTHING_COMMANDS.contains(&kind.as_str()) {
            self.taint(line, format!("the command `{kind}`, which only the host elaborates"));
        } else if ADOPTED_COMMANDS.contains(&kind.as_str()) {
            self.local_parts(&inner, k, line, syntax);
        } else if kind.is_empty() {
            self.taint(line, "a command that did not parse".into());
        } else if depth >= 16 {
            self.taint(line, format!("the command `{kind}`, whose macros do not end"));
        } else {
            match self.elab.expand_command(&inner, syntax.clone()) {
                Ok(Some(commands)) => {
                    for command in commands {
                        // Each command of the expansion under what the command was written under.
                        let wrapped = map_innermost(self.elab.names(), stx, &mut |_| Some(command.clone()));
                        match wrapped {
                            Some(wrapped) => self.follow(&wrapped, k, line, syntax, depth + 1),
                            None => self.taint(line, format!("the command `{kind}` under `#guard_msgs`")),
                        }
                    }
                }
                Ok(None) => self.taint(line, format!("the command `{kind}`")),
                Err(error) => self.taint(line, format!("the command `{kind}`: {}", first_line(&error))),
            }
        }
    }

    /// The parts of a declaration taken from the host that the host's records do not hold: its `local`
    /// attributes, which are applied here.
    fn local_parts(&mut self, inner: &Stx, k: usize, line: usize, syntax: &Syntax) {
        let (instances, attributes, local_instance, in_mutual, declared) = {
            let names = self.elab.names();
            let in_mutual = kind_name(names, inner) == "Lean.Parser.Command.mutual"
                && inner.args().get(1).is_some_and(|list| list.args().iter().any(|d| is_local_instance(names, d) || !local_attributes_of(names, d).is_empty()));
            let instances = local_attributes_of(names, inner);
            let attributes: Vec<String> = instances.iter().map(|i| attribute_name(names, i)).collect();
            let declared = declared_ident(names, inner).map(|d| names.display(d).to_string());
            (instances, attributes, is_local_instance(names, inner), in_mutual, declared)
        };
        if in_mutual {
            return self.taint(line, "a `local` attribute in a `mutual` block".into());
        }
        if !local_instance && instances.is_empty() {
            return;
        }
        let declared = declared.as_deref().map(|d| d.trim_start_matches("_root_."));
        let Some(decl) = self.declared_const(k, declared) else {
            return self.taint(line, "a `local` attribute of a declaration that is not among the host's constants".into());
        };
        if local_instance && let Err(error) = self.elab.local_instance(inner, decl) {
            let error = first_line(&error).to_string();
            self.report.scope_errors.push(format!("{}:{line}: local instance: {error}", self.work.module.display));
            self.taint(line, format!("`local instance`: {error}"));
        }
        if !instances.is_empty() {
            let tactics_only = attributes.iter().all(|a| TACTIC_ATTRIBUTES.contains(&a.as_str()));
            let outcome = self.elab.attributes(inner, decl, &instances, syntax.clone());
            self.settle(&outcome, line, &format!("@[local {}]", attributes.join(", ")), tactics_only);
        }
    }

    /// How a statement Shomei made compares with the host's.
    fn judge(&self, s: &Stated) -> Verdict {
        let store = &self.work.env.store;
        let Some((lparams, ty)) = self.host_theorems.get(&s.name) else { return Verdict::NotInHost };
        if **lparams != s.lparams {
            let show = |ps: &[NameId]| ps.iter().map(|p| store.names.display(*p).to_string()).collect::<Vec<_>>().join(", ");
            return Verdict::Differs(format!("universe parameters: [{}] for the host's [{}]", show(&s.lparams), show(lparams)));
        }
        let is_theorem = |_: NameId| false;
        let mut comparison = shomei_store::s2::Comparison::new(store, &is_theorem);
        if comparison.types_agree(s.ty, *ty) {
            return Verdict::Agrees;
        }
        let what = shomei_store::s2::first_difference(store, s.ty, *ty).unwrap_or_else(|| "the types differ".into());
        Verdict::Differs(format!("{what}\n  shomei: {}\n  host:   {}", self.elab.show(s.ty.into()), self.elab.show((*ty).into())))
    }

    /// What the command `k` came to with its proof, as declarations for the kernel: the theorem `name`, and what
    /// its proof made besides.  Of the latter, a declaration that is the host's of the same name (S2) is left to
    /// the host's; one that is not, or that the host did not make, is kept apart under a name of its own when its
    /// name is one no source refers to or one Lean makes on demand, and stands in the way otherwise (the environment would not be the
    /// host's).
    fn own_proof(&mut self, k: usize, consts: &[shomei_elab::env::Const], name: String) -> Proof {
        let (module, store) = (self.work.module, &self.work.env.store);
        let made = self.elab.declarations(consts);
        // One whose kind the kernel is not given here (an inductive type, a term not closed): which, for the census.
        let not_given = |made: &[Option<Decl>]| {
            let at = made.iter().position(Option::is_none).unwrap_or_default();
            let what = consts.get(at).map(|c| self.elab.names().display(c.name).to_string()).unwrap_or_default();
            Proof::Unsupported(format!("a declaration the kernel is not given here, `{what}`"))
        };
        if made.iter().any(Option::is_none) {
            return not_given(&made);
        }
        let made: Vec<Decl> = made.into_iter().flatten().collect();
        let hosts: FxHashMap<NameId, &Decl> = self.placement.decls_of[k].iter().map(|&i| &module.elab_decls[i]).map(|d| (d.main_name(), d)).collect();
        let is_theorem = |_: NameId| false;
        let mut apart: Vec<NameId> = Vec::new();
        let mut theorem = None;
        for (index, decl) in made.iter().enumerate() {
            let this = decl.main_name();
            if store.names.display(this) == name {
                theorem = Some(index);
                continue;
            }
            let same = hosts.get(&this).is_some_and(|host| shomei_store::s2::Comparison::new(store, &is_theorem).compare(host, decl).is_empty());
            if same {
                continue;
            }
            let on_demand = !hosts.contains_key(&this) && self.elab.is_reserved_name(this);
            if !on_demand && !self.elab.is_internal_name(this) {
                return Proof::Unsupported(match hosts.contains_key(&this) {
                    true => format!("the proof makes `{}` otherwise than the host", store.names.display(this)),
                    false => format!("the proof makes `{}`, which the host does not make", store.names.display(this)),
                });
            }
            apart.push(this);
        }
        let Some(theorem) = theorem else { return Proof::Unsupported("the proof made no theorem of the name".into()) };
        let made = self.elab.declarations_apart(consts, &apart, &name);
        if made.iter().any(Option::is_none) {
            return Proof::Unsupported("a declaration the kernel is not given here under a name of its own".into());
        }
        let mut made: Vec<Decl> = made.into_iter().flatten().collect();
        let theorem = made.remove(theorem);
        // What is left to the host's is not given to the kernel a second time.
        let apart: Vec<Decl> = made.into_iter().filter(|d| store.names.display(d.main_name()).ends_with("._shomei")).collect();
        Proof::Own { theorem, apart }
    }

    /// The statement of the theorem of the command `k`: elaborated, and compared with the host's.
    fn theorem(&mut self, command: &shomei_elab::front::Command, k: usize, line: usize, syntax: &Syntax) {
        let (module, store) = (self.work.module, &self.work.env.store);
        let (declared, stubbed) = {
            let names = self.elab.names();
            let declared = declared_ident(names, &command.stx).map(|d| names.display(d).trim_start_matches("_root_.").to_string());
            (declared, statement_command(names, &command.stx, self.work.native))
        };
        // The theorem by the host's name for it: the one of the command with a place in the file.
        let host_name = |run: &Self| -> String {
            run.placement.decls_of[k]
                .iter()
                .filter_map(|&i| match &module.elab_decls[i] {
                    Decl::Thm { val, .. } if run.placement.range_of.contains_key(&Name::from(val.name)) => Some(store.names.display(val.name).to_string()),
                    _ => None,
                })
                .find(|n| declared.as_deref().is_none_or(|d| names_it(n, d)))
                .or(declared.clone())
                .unwrap_or_else(|| "example".into())
        };
        let left_out = match (&self.tainted, &stubbed) {
            (Some(why), _) => Some(format!("after {why}")),
            (None, None) => Some("a theorem under `#guard_msgs`".into()),
            (None, Some(_)) => None,
        };
        let Some(stubbed) = stubbed.filter(|_| left_out.is_none()) else {
            let verdict = Verdict::Unsupported(left_out.unwrap_or_default());
            let name = host_name(self);
            self.report.theorems.push(TheoremRecord { module: module.display.clone(), name, command: k, line, verdict, seconds: 0.0, proof: Proof::NotTried, proof_seconds: 0.0, split: Split::default(), parts: Vec::new() });
            return;
        };
        // What the command came to with holes stands when nothing it read has arrived since.
        let before = self.work.optimistic.and_then(|made| made.get(k)).and_then(Option::as_ref);
        let stands = before.filter(|made| !self.diverged && !made.reads.meets(&self.arrived)).and_then(|made| made.theorem.clone());
        if self.work.optimistic.is_some() {
            let name = host_name(self);
            if stands.is_some() { self.report.kept.push(name) } else { self.report.remade.push(name) }
        }
        let (stated, outcome, seconds, split) = match stands {
            Some((stated, errors, unsupported, seconds)) => (stated, shomei_elab::driver::Outcome { consts: Vec::new(), errors, unsupported }, seconds, Split::default()),
            None => {
                let started = Timer::start();
                // With nothing of the host's to take up, a theorem stays as Shomei made it (an example makes none).
                let keep = self.work.native && declared.is_some();
                if self.work.holes {
                    shomei_elab::reads::begin();
                }
                // The tactic steps of a statement are recorded when it is elaborated with its proof.
                shomei_elab::tactic_dump::pause(true);
                let (stated, outcome) = self.elab.statement(&stubbed, syntax.clone(), keep);
                shomei_elab::tactic_dump::pause(false);
                let (time, split) = started.stop();
                let seconds = time.as_secs_f64();
                if self.work.holes {
                    let reads = shomei_elab::reads::take();
                    self.made[k] = Some(Optimistic { reads, clean: true, theorem: Some((stated.clone(), outcome.errors.clone(), outcome.unsupported.clone(), seconds)) });
                }
                (stated, outcome, seconds, split)
            }
        };
        if let Ok(wanted) = std::env::var("SHOMEI_DEBUG_THEOREM")
            && declared.as_deref().is_some_and(|d| wanted == "*" || d.ends_with(&wanted))
        {
            for c in &outcome.consts {
                eprintln!("[debug] made {} : {}", self.elab.display(c.name), self.elab.show(c.ty));
            }
            for &i in &self.placement.decls_of[k] {
                for c in consts_of_decl(&module.elab_decls[i]) {
                    eprintln!("[debug] host {} : {}", self.elab.display(c.name), self.elab.show(c.ty));
                }
            }
            for error in outcome.errors.iter().chain(&outcome.unsupported) {
                eprintln!("[debug] error: {error}");
            }
        }
        // A statement made with an error in it (Lean puts `sorry` where it found one) is no statement.
        let clean = outcome.errors.is_empty() && outcome.unsupported.is_empty();
        let mut judged = false;
        let mut agreeing = Vec::new();
        for s in stated.iter().filter(|_| clean) {
            // What the elaboration made besides the theorem (auxiliary lemmas) is not a statement of the file.
            let name = store.names.display(s.name).to_string();
            if declared.as_deref().is_some_and(|d| !names_it(&name, d)) {
                continue;
            }
            judged = true;
            let verdict = self.judge(s);
            if matches!(verdict, Verdict::Agrees) {
                agreeing.push(self.report.theorems.len());
            }
            self.report.theorems.push(TheoremRecord { module: module.display.clone(), name, command: k, line, verdict, seconds, proof: Proof::NotTried, proof_seconds: 0.0, split, parts: Vec::new() });
        }
        // The proof, for a theorem whose statement is Shomei's: the command once more with its proof.  What it
        // adds to the environment is given up as the statement's was (the host's part of the command is taken up
        // next); what it made is kept apart for the kernel.
        if self.work.proofs && !self.work.native && !self.work.holes && declared.is_some() && agreeing.len() == 1 {
            let with_proof = theorem_command(self.elab.names(), &command.stx, false, true);
            if let Some(with_proof) = with_proof {
                let started = Timer::start();
                let (_, outcome) = self.elab.proof(&with_proof, syntax.clone());
                let parts: Vec<crate::parts::PartRecord> = self
                    .elab
                    .take_parts()
                    .into_iter()
                    .map(|p| crate::parts::PartRecord { name: self.elab.names().display(p.name).to_string(), outcome: p.outcome, range: p.range, has_let: p.has_let, seconds: p.seconds })
                    .collect();
                let proof = if !outcome.unsupported.is_empty() {
                    Proof::Unsupported(outcome.unsupported.join("; "))
                } else if let Some(error) = outcome.errors.first() {
                    Proof::Failed(error.clone())
                } else {
                    self.own_proof(k, &outcome.consts, self.report.theorems[agreeing[0]].name.clone())
                };
                if let Ok(wanted) = std::env::var("SHOMEI_DEBUG_THEOREM")
                    && declared.as_deref().is_some_and(|d| wanted == "*" || d.ends_with(&wanted))
                {
                    for error in outcome.errors.iter().chain(&outcome.unsupported) {
                        eprintln!("[debug] proof of {}: {error}", declared.as_deref().unwrap_or(""));
                    }
                    for c in &outcome.consts {
                        eprintln!("[debug] proof made {} : {}", self.elab.display(c.name), self.elab.show(c.ty));
                    }
                }
                let record = &mut self.report.theorems[agreeing[0]];
                record.proof = proof;
                record.parts = parts;
                let (time, split) = started.stop();
                record.proof_seconds = time.as_secs_f64();
                record.split += split;
            }
        }
        if !judged {
            let verdict = if !outcome.unsupported.is_empty() {
                Verdict::Unsupported(outcome.unsupported.join("; "))
            } else {
                Verdict::Failed(outcome.errors.first().cloned().unwrap_or_else(|| "no theorem was made".into()))
            };
            let name = host_name(self);
            self.report.theorems.push(TheoremRecord { module: module.display.clone(), name, command: k, line, verdict, seconds, proof: Proof::NotTried, proof_seconds: 0.0, split, parts: Vec::new() });
        }
    }
}

/// Elaborate the commands of a module: the statements of its theorems when `work.judge`, and what changes the
/// scope of the commands after; the rest is the host's.  The macros the module defines, as finished.
pub(crate) fn elaborate_module(work: &ModuleWork, names: &mut Names, report: &mut StatementReport) -> Result<Elaborated> {
    let (env, module, text, parsed) = (work.env, work.module, work.text, work.parsed);
    let store = &env.store;
    let mut finished: FxHashMap<Name, shomei_elab::front::macros::MacroDef> = FxHashMap::default();
    let imports: Vec<ImportOf> = module
        .imports
        .iter()
        .map(|i| ImportOf { module: store.names.display(i.module).to_string(), public: i.exported, all: i.all, meta: i.meta })
        .collect();
    let mut elab = FileElab::new_within(env.clone(), work.extent.unwrap_or_else(|| env.extent()), work.info.clone(), &module.display, module.is_module, &imports, text, work.options).map_err(HostError)?;
    if let Some(parts) = work.parts {
        elab.take_apart(parts.share.clone(), parts.least, parts.split);
    }
    let placement = place(work, names)?;
    report.unplaced_constants += placement.early_decls.iter().map(|&i| module.elab_decls[i].consts().len()).sum::<usize>();
    report.unplaced_records += placement.early_records.len();
    let host_theorems = module
        .elab_decls
        .iter()
        .filter_map(|d| match d {
            Decl::Thm { val, .. } => Some((val.name, (&val.lparams, val.ty))),
            _ => None,
        })
        .collect();
    let mut run = Run {
        elab,
        work,
        placement: &placement,
        host_theorems,
        report,
        tainted: None,
        made: if work.holes { vec![None; parsed.commands.len()] } else { Vec::new() },
        left_out: false,
        arrived: Default::default(),
        diverged: false,
    };
    if let Some(Note::Import { module }) = parsed.notes.iter().find(|n| matches!(n, Note::Import { .. })) {
        run.taint(1, format!("the import of {module}, which is not there"));
    }

    let show_commands = std::env::var_os("SHOMEI_SHOW_COMMANDS").is_some();
    for (k, command) in parsed.commands.iter().enumerate() {
        let line = placement.line_of(command.start as usize);
        if k == 0 {
            // What the modules the file sees declare and the environment does not have yet: in the file's private
            // scope only (the statements were elaborated without them, and stay what they were), each as the file
            // sees its module (without what that module does not show, unless the file imports all of it).
            let mut ahead = Vec::new();
            for given in work.ahead {
                let Some(all) = run.elab.sees_module(given.module) else { continue };
                for constant in given.decl.consts() {
                    if run.elab.sees(constant.name) {
                        continue;
                    }
                    let hidden = match (all, given.shown) {
                        (true, _) | (false, None) => false,
                        (false, Some(kinds)) => match kinds.get(&constant.name) {
                            None => continue,
                            Some(kind) => *kind != kind_of(given.decl, constant.name),
                        },
                    };
                    if let Some(c) = shomei_elab::env::const_of_decl(given.decl, constant.name.into(), hidden) {
                        ahead.push((c, Exported::Absent));
                    }
                }
            }
            if !ahead.is_empty()
                && let Err(error) = run.elab.adopt(&command.stx, ahead, &[])
            {
                run.report.adoption_errors.push(format!("{}: {}", module.display, first_line(&error)));
            }
            run.adopt(&command.stx, None, line);
        }
        let syntax: Syntax = Some(Arc::new(command.syntax.clone()));
        let was_tainted = run.tainted.is_some();
        if show_commands {
            eprintln!("[command] {}:{line}", work.module.display);
        }
        // What the reader could not follow of the command.
        for note in &parsed.notes[command.notes.clone()] {
            let why = match note {
                Note::ParseError { message, .. } => format!("a command that did not parse ({})", first_line(message)),
                Note::Syntax { message, .. } => format!("an extension of the syntax that was not followed ({})", first_line(message)),
                Note::UnknownEffect { kind } => format!("the command `{kind}`, which runs code"),
                _ => continue,
            };
            run.taint(line, why);
        }
        let (inner, theorem, marked, local) = {
            let names = run.elab.names();
            let inner = innermost(names, &command.stx);
            let theorem = is_theorem(names, inner) || (work.native && !work.holes && is_example(names, inner));
            let marked = work.marked.is_some_and(|mark| declared_ident(names, inner).is_some_and(|d| names.display(d).contains(mark)));
            (inner.clone(), theorem, marked, !local_attributes_of(names, inner).is_empty())
        };
        // What the command came to with holes: whether the commands after it were elaborated then in what they
        // are elaborated in now.
        let before = work.optimistic.and_then(|made| made.get(k)).and_then(Option::as_ref);
        let diverges = before.is_some_and(|made| !made.clean || (!theorem && made.reads.meets(&run.arrived)));
        if theorem {
            if work.judge || marked {
                run.theorem(command, k, line, &syntax);
            }
            if work.holes {
                // The `local` attributes of the theorem wait for the host's part.
                if local {
                    match &mut run.made[k] {
                        Some(made) => made.clean = false,
                        none => *none = Some(Optimistic { reads: Default::default(), clean: false, theorem: None }),
                    }
                }
            } else {
                // A statement made with holes that is the host's was there then as it arrives now.
                let same = before.and_then(|made| made.theorem.as_ref()).and_then(|(stated, errors, unsupported, _)| {
                    let one = stated.first().filter(|_| errors.is_empty() && unsupported.is_empty() && stated.len() == 1)?;
                    (run.judge(one) == Verdict::Agrees).then_some(one.name)
                });
                run.adopt_but(&command.stx, Some(k), line, same);
                run.local_parts(&inner, k, line, &syntax);
            }
        } else {
            if work.holes {
                shomei_elab::reads::begin();
                run.left_out = false;
            }
            let attempt = run.define(&command.stx, k, &syntax);
            // What the host made of the command first: a macro's template may name it.
            run.adopt(&command.stx, Some(k), line);
            if let Some(attempt) = attempt {
                run.compare_definition(attempt, k, line);
            }
            if !command.defined.is_empty() {
                for def in run.elab.finish_macros(&command.defined) {
                    finished.insert(def.decl, def);
                }
            } else {
                run.follow(&command.stx, k, line, &syntax, 0);
            }
            if work.holes {
                let reads = shomei_elab::reads::take();
                let clean = !run.left_out && run.tainted.is_none();
                run.made[k] = (!was_tainted).then_some(Optimistic { reads, clean, theorem: None });
            }
        }
        // What the reader decided from the text alone (`language/syntax-extension.md`), seen again with the
        // environment in hand: the namespaces its `open`s meant, and the declarations it named the syntax by.
        if run.tainted.is_none() {
            // The same things open, however often and in whatever order each was opened.
            let same = |a: &[shomei_elab::elab::OpenDecl], b: &[shomei_elab::elab::OpenDecl]| a.iter().all(|o| b.contains(o)) && b.iter().all(|o| a.contains(o));
            if !same(run.elab.opens(), &command.opens) {
                run.taint(line, "an `open` that the reader took to mean other namespaces than it does".into());
            } else if !work.native {
                let unknown = command.added.iter().find_map(|(_, entry)| match entry {
                    shomei_elab::parse::state::Entry::Parser { decl, .. } | shomei_elab::parse::state::Entry::Category { decl, .. } => (!run.elab.sees(decl.id())).then_some(*decl),
                    _ => None,
                });
                if let Some(decl) = unknown {
                    let name = run.elab.display(decl);
                    run.taint(line, format!("syntax that the reader named `{name}`, which the host did not declare"));
                }
            }
        }
        if work.holes && run.tainted.is_some() && !was_tainted {
            // What ended Shomei's part of the file may be a hole's doing: nothing after it is said to stand.
            match &mut run.made[k] {
                Some(made) => made.clean = false,
                none => *none = Some(Optimistic { reads: Default::default(), clean: false, theorem: None }),
            }
        }
        run.diverged |= diverges;
    }
    Ok(Elaborated { macros: finished, optimistic: run.made })
}
