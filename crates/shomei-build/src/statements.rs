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
//! This is a measurement and a gate, not a way of building: nothing here is checked by the kernel, and what the host
//! made is taken on trust.  The project check (`project.rs`) is what decides.
use crate::elab_data;
use crate::pack_build::{PackOptions, build_pack, is_current, locate};
use crate::project::{dependency_roots, project_modules};
use rustc_hash::{FxHashMap, FxHashSet};
use shomei_elab::driver::{FileElab, ImportOf, Stated, read_records};
use shomei_elab::elab::lean_meta::catalog;
use shomei_elab::env::consts_of_decl;
use shomei_elab::front::Session;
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
use std::rc::Rc;
use std::sync::Arc;
use std::time::{Duration, Instant};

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
    pub timeout: Duration,
}

impl Default for StatementOptions {
    fn default() -> Self {
        Self { targets: Vec::new(), pack_roots: None, pack_options: PackOptions::default(), exports: None, only: Vec::new(), timeout: Duration::from_secs(3600) }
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
    pub line: usize,
    pub verdict: Verdict,
    pub seconds: f64,
}

/// The outcome of checking a project's statements.
#[derive(Clone, Debug, Default)]
pub struct StatementReport {
    pub theorems: Vec<TheoremRecord>,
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

/// The name a record is about: the value of its first field.
fn subject(names: &mut Names, record: &Record) -> Option<Name> {
    let json = record.to_json(names);
    let (_, value) = json.as_object()?.iter().next()?;
    let parts = value.as_array()?;
    let mut name = Name::ANON;
    for part in parts {
        name = match part {
            serde_json::Value::String(s) => names.str(name, s),
            other => names.num(name, other.as_u64()?),
        };
    }
    Some(name)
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

fn kind_name(names: &Names, stx: &Stx) -> String {
    stx.node_kind().map(|k| names.display(k).to_string()).unwrap_or_default()
}

/// The identifier a declaration declares, when `stx` is one (through `… in`).
fn declared_ident(names: &Names, stx: &Stx) -> Option<Name> {
    let kind = kind_name(names, stx);
    if kind == "Lean.Parser.Command.in" {
        return declared_ident(names, stx.args().last()?);
    }
    let inner = match kind.as_str() {
        "Lean.Parser.Command.declaration" => stx.args().get(1)?,
        "lemma" => stx.args().get(1)?,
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
/// `… in`; none when `stx` declares no theorem.
fn statement_command(names: &Names, stx: &Stx) -> Option<Stx> {
    if kind_name(names, stx) == "Lean.Parser.Command.in" {
        let Stx::Node(info, kind, args) = stx else { return None };
        let mut args: Vec<Stx> = args.to_vec();
        let last = args.len().checked_sub(1)?;
        args[last] = statement_command(names, &args[last])?;
        return Some(Stx::Node(*info, *kind, args.into()));
    }
    let stubbed = catalog::theorem_without_proof(names, stx)?;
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
}

/// Whether the command is an `attribute` command of `local` attributes only, which the host's records do not hold.
fn is_local_attribute(names: &Names, stx: &Stx) -> bool {
    if kind_name(names, stx) != "Lean.Parser.Command.attribute" {
        return false;
    }
    // `attribute [` instances `]` ids
    let Some(instances) = stx.args().get(2) else { return false };
    let mut any = false;
    for instance in instances.args() {
        let kind = kind_name(names, instance);
        if kind == "Lean.Parser.Term.attrInstance" {
            any = true;
            // attrKind attr
            let scoped_or_local = instance.args().first().and_then(|k| k.args().first()).and_then(|k| k.args().first());
            let is_local = scoped_or_local.is_some_and(|k| kind_name(names, k) == "Lean.Parser.Term.local");
            if !is_local {
                return false;
            }
        } else if kind == "Lean.Parser.Command.eraseAttr" {
            return false;
        }
    }
    any
}

/// What the host's files say of the modules outside the pack, as a module's share of them.
struct HostModule {
    name: NameId,
    display: String,
    is_module: bool,
    imports: Vec<shomei_store::aux::Import>,
    decls: Vec<Decl>,
    private: Vec<Entry>,
    exported: Vec<Entry>,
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

/// Check the statements of the theorems of the project at `workspace`.
pub fn check_statements(host: &Host, workspace: &Workspace, options: &StatementOptions) -> Result<StatementReport> {
    let started = Instant::now();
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
    let usable = |p: &pack::Pack| is_current(&p.info) && elab_data::is_present(&location.pack, &p.info);
    let opened = match location.pack.is_file().then(|| open(&location.pack).ok()).flatten().filter(usable) {
        Some(pack) => pack,
        None => {
            let pack_options = PackOptions { exports: Some(location.exports.clone()), ..options.pack_options.clone() };
            build_pack(host, workspace, &roots, &location.pack, &pack_options)?;
            open(&location.pack)?
        }
    };
    let base_info = elab_data::open(&location.pack, &opened.info)?;
    let pack::Pack { env, parser, macros, .. } = opened;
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
            private: entries_of(&private, module.info.name),
            exported: entries_of(&exported, module.info.name),
        });
    }
    for (block, decl) in stream {
        if let Some(&index) = module_of_block.get(&block) {
            modules[index].decls.push(decl);
        }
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
        host.export_elab_meta(workspace, &request, &meta_dir, options.timeout)?;
        std::fs::write(exports.join("elab-meta.ok"), &wanted).map_err(|e| HostError(format!("{}: {e}", exports.display())))?;
    }
    let listed_meta = std::fs::read_to_string(meta_dir.join("modules.txt")).map_err(|e| HostError(format!("{}: {e}", meta_dir.display())))?;
    let meta_file: FxHashMap<&str, usize> = listed_meta.lines().enumerate().map(|(i, m)| (m, i)).collect();

    let mut session = Session::of_pack(env.clone(), parser.as_slice(), macros.as_slice()).map_err(HostError)?;
    let mut names = Names::new(env.clone());
    let mut info = base_info;
    let mut report = StatementReport::default();

    for module in &modules {
        let records_bytes = match meta_file.get(module.display.as_str()) {
            Some(i) => std::fs::read(meta_dir.join(format!("{i}.jsonl"))).unwrap_or_default(),
            None => Vec::new(),
        };
        let source = project.get(&module.display).filter(|_| options.only.is_empty() || options.only.iter().any(|p| module.display.starts_with(p.as_str())));
        let text = source.and_then(|path| std::fs::read_to_string(path).ok());
        if let Some(text) = text {
            let parsed = session.read(&module.display, &text);
            let options = lean_options(workspace, &module.display);
            let finished = elaborate_module(&env, &info, &mut names, module, &text, &parsed, &records_bytes, &options, &mut report)?;
            // The modules after this one expand with its macros as the elaborator finished them.
            let mut interface = parsed.interface.clone();
            for (_, def) in &mut interface.macros {
                if let Some(done) = finished.get(&def.decl) {
                    *def = done.clone();
                }
            }
            session.add_module(&module.display, &interface);
            report.modules += 1;
            report.commands += parsed.commands.len();
        } else if let Some(path) = project.get(&module.display)
            && let Ok(text) = std::fs::read_to_string(path)
        {
            // Not elaborated here, but read: the modules after it parse with its syntax.
            let parsed = session.read(&module.display, &text);
            session.add_module(&module.display, &parsed.interface);
        }

        // The module as the host made it joins the environment for the modules after it.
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
        shomei_elab::driver::add_module_records(&mut info, &mut names, &records_bytes, index, &module.display);
    }
    report.seconds = started.elapsed().as_secs_f64();
    Ok(report)
}

/// The Lean options the module is built with: those of the library of the project it belongs to.
fn lean_options(workspace: &Workspace, module: &str) -> Vec<(String, String)> {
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

#[allow(clippy::too_many_arguments)]
fn elaborate_module(
    env: &Arc<shomei_store::env::Env>,
    info: &shomei_elab::info::Info,
    names: &mut Names,
    module: &HostModule,
    text: &str,
    parsed: &shomei_elab::front::ParsedFile,
    records_bytes: &[u8],
    options: &[(String, String)],
    report: &mut StatementReport,
) -> Result<FxHashMap<Name, shomei_elab::front::macros::MacroDef>> {
    let store = &env.store;
    let mut finished: FxHashMap<Name, shomei_elab::front::macros::MacroDef> = FxHashMap::default();
    let imports: Vec<ImportOf> = module
        .imports
        .iter()
        .map(|i| ImportOf { module: store.names.display(i.module).to_string(), public: i.exported, all: i.all, meta: i.meta })
        .collect();
    let mut elab = FileElab::new(env.clone(), info.clone(), &module.display, module.is_module, &imports, text, options).map_err(HostError)?;
    let records = read_records(names, records_bytes).map_err(|e| HostError(format!("{}: {e}", module.display)))?;

    // Where things are: a declaration range gives a line (from 1) and a column (in characters).
    let line_starts: Vec<usize> = std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect();
    let offset_of = |line: u32, column: u32| -> usize {
        let start = line_starts.get((line as usize).saturating_sub(1)).copied().unwrap_or(text.len());
        text[start..].char_indices().nth(column as usize).map_or(text.len(), |(i, _)| start + i)
    };
    let line_of = |offset: usize| line_starts.partition_point(|&s| s <= offset);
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
    let command_of = |names: &Names, mut name: Name| -> Option<usize> {
        loop {
            if let Some(&offset) = range_of.get(&name) {
                return command_at(offset);
            }
            if let Some(&offset) = public_form(names, name).and_then(|public| range_of.get(&public)) {
                return command_at(offset);
            }
            if name == Name::ANON {
                return None;
            }
            name = names.prefix(name);
        }
    };

    let count = parsed.commands.len();
    let mut decls_of: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut early_decls: Vec<usize> = Vec::new();
    for (i, decl) in module.decls.iter().enumerate() {
        let placed = decl.consts().iter().find_map(|c| command_of(names, c.name.into()));
        match placed {
            Some(k) => decls_of[k].push(i),
            None => early_decls.push(i),
        }
    }
    let mut records_of: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut early_records: Vec<usize> = Vec::new();
    for (i, record) in records.iter().enumerate() {
        if matches!(record, Record::DeclRanges { .. }) {
            continue;
        }
        let placed = subject(names, record).and_then(|name| command_of(names, name));
        match placed {
            Some(k) => records_of[k].push(i),
            None => early_records.push(i),
        }
    }
    if std::env::var_os("SHOMEI_SHOW_UNPLACED").is_some() {
        for &i in early_decls.iter().take(12) {
            eprintln!("[unplaced] {}: {}", module.display, store.names.display(module.decls[i].main_name()));
        }
    }
    report.unplaced_constants += early_decls.iter().map(|&i| module.decls[i].consts().len()).sum::<usize>();
    report.unplaced_records += early_records.len();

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
    let host_theorems: FxHashMap<NameId, (&Vec<NameId>, shomei_store::ExprId)> = module
        .decls
        .iter()
        .filter_map(|d| match d {
            Decl::Thm { val, .. } => Some((val.name, (&val.lparams, val.ty))),
            _ => None,
        })
        .collect();
    let adopt = |elab: &mut FileElab, stx: &Stx, decls: &[usize], recs: &[usize], report: &mut StatementReport| {
        let mut consts = Vec::new();
        for &i in decls {
            let decl = &module.decls[i];
            for c in consts_of_decl(decl) {
                let export = export_of(decl, c.name.id());
                consts.push((c, export));
            }
        }
        let recs: Vec<Record> = recs.iter().map(|&i| records[i].clone()).collect();
        if let Err(error) = elab.adopt(stx, consts, &recs) {
            report.adoption_errors.push(format!("{}: {}", module.display, error.lines().next().unwrap_or("")));
        }
    };

    for (k, command) in parsed.commands.iter().enumerate() {
        if k == 0 && (!early_decls.is_empty() || !early_records.is_empty()) {
            adopt(&mut elab, &command.stx, &early_decls, &early_records, report);
        }
        let syntax: shomei_elab::driver::Syntax = Some(Rc::new(command.syntax.clone()));
        let kind = kind_name(elab.names(), &command.stx);
        if !command.defined.is_empty() {
            // What the host made of the command first: a macro's template may name it.
            if !decls_of[k].is_empty() || !records_of[k].is_empty() {
                adopt(&mut elab, &command.stx, &decls_of[k], &records_of[k], report);
            }
            for def in elab.finish_macros(&command.defined) {
                finished.insert(def.decl, def);
            }
            continue;
        }
        let line = line_of(command.start as usize);
        if let Some(stubbed) = statement_command(elab.names(), &command.stx) {
            let started = Instant::now();
            let (stated, outcome) = elab.statement(&stubbed, syntax);
            let seconds = started.elapsed().as_secs_f64();
            if let Ok(wanted) = std::env::var("SHOMEI_DEBUG_THEOREM")
                && declared_ident(elab.names(), &command.stx).is_some_and(|d| elab.display(d).ends_with(&wanted))
            {
                for c in &outcome.consts {
                    eprintln!("[debug] made {} : {}", elab.display(c.name), elab.show(c.ty));
                    if let Some(value) = c.value_if_ready().filter(|_| !matches!(c.kind, shomei_elab::env::Kind::Thm { .. })) {
                        eprintln!("[debug]   := {}", elab.show(value));
                    }
                }
                for &i in &decls_of[k] {
                    for c in consts_of_decl(&module.decls[i]) {
                        eprintln!("[debug] host {} : {}", elab.display(c.name), elab.show(c.ty));
                    }
                }
                if let Ok(other) = std::env::var("SHOMEI_DEBUG_CONST") {
                    for decl in &module.decls {
                        for c in consts_of_decl(decl) {
                            if elab.display(c.name) == other {
                                eprintln!("[debug] host {} : {}", other, elab.show(c.ty));
                                if let Some(value) = c.value_if_ready() {
                                    eprintln!("[debug]   := {}", elab.show(value));
                                    for made in &outcome.consts {
                                        if let Some(mine) = made.value_if_ready() {
                                            eprintln!("[debug]   against {}: {:?}", elab.display(made.name), elab.eqv_difference(mine, value));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // The theorem the command is for: the host's theorem with a declaration range in the command whose
            // name ends as the declared identifier does.
            let declared = declared_ident(elab.names(), &command.stx);
            let declared_text = declared.map(|d| elab.display(d));
            let mut judged: FxHashSet<NameId> = FxHashSet::default();
            let judge = |s: &Stated| -> Verdict {
                match host_theorems.get(&s.name) {
                    None => Verdict::NotInHost,
                    Some((lparams, ty)) => {
                        if **lparams != s.lparams {
                            let show = |ps: &[NameId]| ps.iter().map(|p| store.names.display(*p).to_string()).collect::<Vec<_>>().join(", ");
                            return Verdict::Differs(format!("universe parameters: [{}] for the host's [{}]", show(&s.lparams), show(lparams)));
                        }
                        let is_theorem = |_: NameId| false;
                        let mut comparison = shomei_store::s2::Comparison::new(store, &is_theorem);
                        if comparison.types_agree(s.ty, *ty) {
                            Verdict::Agrees
                        } else {
                            let what = shomei_store::s2::first_difference(store, s.ty, *ty).unwrap_or_else(|| "the types differ".into());
                            Verdict::Differs(format!("{what}\n  shomei: {}\n  host:   {}", elab.show(s.ty.into()), elab.show((*ty).into())))
                        }
                    }
                }
            };
            // A statement made with an error in it (Lean puts `sorry` where it found one) is no statement.
            let clean = outcome.errors.is_empty() && outcome.unsupported.is_empty();
            for s in stated.iter().filter(|_| clean) {
                // What the elaboration made besides the theorem (auxiliary lemmas) is not a statement of the file.
                let name = Name::from(s.name);
                if !range_of.contains_key(&name) && host_theorems.contains_key(&s.name) && declared_text.as_deref().is_some_and(|d| !store.names.display(s.name).ends_with(d)) {
                    continue;
                }
                if declared_text.as_deref().is_some_and(|d| !store.names.display(s.name).ends_with(d)) {
                    continue;
                }
                judged.insert(s.name);
                report.theorems.push(TheoremRecord { module: module.display.clone(), name: store.names.display(s.name).to_string(), line, verdict: judge(s), seconds });
            }
            if judged.is_empty() {
                // No statement was made: the theorem is the host's one of that name in this command.
                let name = decls_of[k]
                    .iter()
                    .filter_map(|&i| match &module.decls[i] {
                        Decl::Thm { val, .. } if range_of.contains_key(&Name::from(val.name)) => Some(store.names.display(val.name).to_string()),
                        _ => None,
                    })
                    .find(|n| declared_text.as_deref().is_none_or(|d| n.ends_with(d)))
                    .or(declared_text.clone())
                    .unwrap_or_else(|| "?".into());
                let verdict = if !outcome.unsupported.is_empty() {
                    Verdict::Unsupported(outcome.unsupported.join("; "))
                } else {
                    Verdict::Failed(outcome.errors.first().cloned().unwrap_or_else(|| "no theorem was made".into()))
                };
                report.theorems.push(TheoremRecord { module: module.display.clone(), name, line, verdict, seconds });
            }
            adopt(&mut elab, &command.stx, &decls_of[k], &records_of[k], report);
        } else if SCOPE_COMMANDS.contains(&kind.as_str()) || is_local_attribute(elab.names(), &command.stx) {
            let outcome = elab.command(&command.stx, syntax);
            if let Some(error) = outcome.errors.first() {
                report.scope_errors.push(format!("{}:{line}: {kind}: {}", module.display, error.lines().next().unwrap_or("")));
            }
            if !decls_of[k].is_empty() || !records_of[k].is_empty() {
                adopt(&mut elab, &command.stx, &decls_of[k], &records_of[k], report);
            }
        } else if !decls_of[k].is_empty() || !records_of[k].is_empty() {
            adopt(&mut elab, &command.stx, &decls_of[k], &records_of[k], report);
        }
    }
    Ok(finished)
}
