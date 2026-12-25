//! Reading a whole file before any of it is elaborated
//! (`architecture/pipeline.md`, `language/syntax-extension.md`).
//!
//! Lean parses a command, elaborates it, and parses the next one with what
//! the elaboration left: new syntax, another namespace, opened namespaces.
//! Here the commands that change how the rest of the file reads are followed
//! as they are parsed, from their syntax alone:
//!
//! - `namespace`, `section`, `end`, `open` and `… in`, for the namespaces
//!   whose scoped syntax is in force;
//! - `syntax`, `declare_syntax_cat`, `notation`, the mixfix commands,
//!   `macro` and `macro_rules`, for the parsers and macros they add;
//! - the declarations, for the namespaces their names make.
//!
//! What a file adds this way depends on its text and its imports only, so
//! the files of a project can be read in parallel, each as soon as the files
//! it imports are read.
//!
//! Two things are taken on trust here and checked when the file is
//! elaborated, where the environment is known exactly: the namespaces an
//! `open` refers to (a declaration's auxiliary constants can make a
//! namespace that the text does not show), and the names the generated
//! syntax kinds get (a constant of the file can take a name first).
//!
//! The parsers themselves are leap-elab's, as are the commands that extend
//! syntax (`crate::elab::syntax_cmds`); this driver is Shomei's.

mod host;
pub mod again;
pub mod macros;
mod wire;

use crate::elab::OpenDecl;
use crate::elab::syntax_cmds;
use crate::env::{Const, Env, Store};
use crate::name::{Name, Part};
use crate::parse::eval::NsScope;
use crate::parse::module::{Frontend, Kind};
use crate::parse::parsers::{AliasInfo, Parsers, PlainStore, Src, TopScope};
use crate::parse::state::{Entry, Export, Import, Module};
use crate::parse::stx::{Info, Stx};
use macros::{MacroDef, Macros, Scopes};
use rustc_hash::{FxHashMap, FxHashSet};
use shomei_store::env::{Env as StoreEnv, Extent, ImportOf, View, fact};
use std::sync::Arc;

/// Why a command, or a file, is not Shomei's to elaborate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Note {
    /// A parse error: where it is and what it says.
    ParseError { pos: u32, message: String },
    /// The command's kind has a macro or an elaborator that is code.
    Opaque { kind: String },
    /// The command runs code with effects on the environment that cannot be
    /// known (`run_cmd` and the like): the module goes to the host.
    UnknownEffect { kind: String },
    /// A command that extends syntax could not be followed.
    Syntax { pos: u32, message: String },
    /// A parser the file names could not be read.
    Parser { decl: String, message: String },
    /// An `open` of a namespace that is not known here.
    Namespace { name: String },
    /// A module the file imports is not available.
    Import { module: String },
}

/// A command of a file.
#[derive(Clone, Debug)]
pub struct Command {
    pub stx: Stx,
    /// The byte range of the command in the file.
    pub start: u32,
    pub end: u32,
    /// The namespace it is in.
    pub namespace: Name,
    /// What was found about it, by index into [`ParsedFile::notes`].
    pub notes: std::ops::Range<usize>,
    /// The parser entries the command added for importers, as followed
    /// here.
    pub added: Vec<(Option<Name>, Entry)>,
    /// The macros and elaborators in force when the command begins.
    pub syntax: macros::Snapshot,
    /// The macros the command defines, as read: the identifiers of their templates are resolved against the
    /// environment the reader has, which holds none of the file's own declarations.
    pub defined: Vec<Arc<macros::MacroDef>>,
    /// What is open after the command, as the reader took the `open`s so far (from the text alone): the
    /// elaborator, which knows every namespace, says whether it took them the same way.
    pub opens: Arc<Vec<OpenDecl>>,
}

/// What a file gives its importers to parse with.
#[derive(Clone, Debug, Default)]
pub struct Interface {
    pub imports: Vec<Import>,
    /// The parser-extension entries, global or scoped to a namespace, in the
    /// order the file added them.
    pub entries: Vec<(Option<Name>, Entry)>,
    /// The declarations those entries name (parser descriptions): constants
    /// for reading syntax, no part of the checked environment (D25).
    pub consts: Vec<Const>,
    /// The macros, global or scoped to a namespace.
    pub macros: Vec<(Option<Name>, MacroDef)>,
    /// The kinds with an elaborator that is code.
    pub elabs: Vec<(Option<Name>, Name)>,
    /// The parser aliases the file registers (`register_parser_alias`).
    pub aliases: Vec<(Name, AliasInfo)>,
    /// The namespaces the file registers.
    pub namespaces: Vec<Name>,
}

/// How the reading of the source of a module of the environment compares
/// with what the host recorded when it elaborated the module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Recorded {
    /// The parser entries followed from the source alone are the recorded
    /// ones.
    pub agrees: bool,
    /// How many times the source was read: more than once when commands
    /// that could not be followed added entries, which were then taken from
    /// the record.
    pub passes: u32,
    /// After the last reading, the entries added are the recorded ones.
    pub settled: bool,
}

/// A file as read.
pub struct ParsedFile {
    pub module: Name,
    pub is_module: bool,
    pub header: Stx,
    pub commands: Vec<Command>,
    pub notes: Vec<Note>,
    pub interface: Interface,
    /// For the source of a module of the environment.
    pub recorded: Option<Recorded>,
}

/// What to take from the host's record while reading the source of a module
/// of the environment, by the position commands start at.
#[derive(Clone, Default, PartialEq, Eq)]
struct Plan {
    /// Entries to register before a command is parsed.
    before: FxHashMap<u32, Vec<(Option<Name>, Entry)>>,
    /// Entries to register after a command.
    after: FxHashMap<u32, Vec<(Option<Name>, Entry)>>,
    /// Commands whose own entries are not the recorded ones: what they add
    /// is taken from the record.
    suppress: FxHashSet<u32>,
}

impl Plan {
    /// The plan that brings a reading in line with the record: the entries
    /// of the record that the reading did not make go where they are
    /// missing.
    fn from(commands: &[Command], notes: &[Note], recorded: &[(Option<Name>, Entry)], previous: &Plan) -> Plan {
        let mut plan = Plan { suppress: previous.suppress.clone(), ..Plan::default() };
        let mut at = 0usize;
        // Where the entries of a gap go: the first command since the last
        // agreement that something was found about.
        let mut owner: Option<(u32, bool)> = None;
        let mut last: Option<u32> = None;
        let put = |plan: &mut Plan, owner: Option<(u32, bool)>, fallback: Option<u32>, entries: &[(Option<Name>, Entry)]| {
            if entries.is_empty() {
                return;
            }
            let (start, before) = owner.or(fallback.map(|s| (s, false))).unwrap_or((0, true));
            let slot = if before { &mut plan.before } else { &mut plan.after };
            slot.entry(start).or_default().extend(entries.iter().cloned());
        };
        for command in commands {
            if command.added.is_empty() {
                if owner.is_none() && !command.notes.is_empty() {
                    // A command that did not parse lacks syntax that an
                    // earlier command added; another one is itself the
                    // source of what is missing.
                    let parse_error = notes[command.notes.clone()].iter().any(|n| matches!(n, Note::ParseError { .. }));
                    owner = Some((command.start, parse_error));
                }
                last = Some(command.start);
                continue;
            }
            let n = command.added.len();
            let found = (at..=recorded.len().saturating_sub(n)).find(|&j| recorded[j..j + n] == command.added[..]);
            match found {
                Some(j) => {
                    put(&mut plan, owner, last, &recorded[at..j]);
                    at = j + n;
                    owner = None;
                }
                None => {
                    plan.suppress.insert(command.start);
                    if owner.is_none() {
                        owner = Some((command.start, false));
                    }
                }
            }
            last = Some(command.start);
        }
        put(&mut plan, owner, last, &recorded[at..]);
        plan
    }
}

impl ParsedFile {
    pub fn parse_errors(&self) -> usize {
        self.notes.iter().filter(|n| matches!(n, Note::ParseError { .. })).count()
    }

    /// Whether every command was read without anything that takes the
    /// reading of the file out of Shomei's hands.
    pub fn is_clean(&self) -> bool {
        self.notes.iter().all(|n| matches!(n, Note::Opaque { .. }))
    }
}

/// The names of the commands that are followed.
struct Kinds {
    null: Name,
    namespace: Name,
    section: Name,
    end: Name,
    open: Name,
    open_simple: Name,
    open_scoped: Name,
    open_only: Name,
    open_hiding: Name,
    open_renaming: Name,
    open_renaming_item: Name,
    in_: Name,
    mutual: Name,
    set_option: Name,
    declaration: Name,
    structure: Name,
    inductive: Name,
    coinductive: Name,
    class_inductive: Name,
    instance: Name,
    theorem: Name,
    example: Name,
    initialize: Name,
    with_weak_namespace: Name,
    suppress_compilation: Name,
    unsuppress_compilation: Name,
    scoped_ns: Name,
    notation: Name,
    notation3: Name,
    mixfix: Name,
    attr_kind: Name,
    scoped: Name,
    root: Name,
    /// Kinds whose presence in a body makes an auxiliary declaration under
    /// the declaration's name.
    aux_makers: Vec<Name>,
    /// Commands that run code with unknown effects.
    unknown_effect: Vec<Name>,
}

impl Kinds {
    fn new(names: &crate::name::Names) -> Self {
        let c = |s: &str| names.of(&format!("Lean.Parser.Command.{s}"));
        let t = |s: &str| names.of(&format!("Lean.Parser.Term.{s}"));
        Self {
            null: names.of("null"),
            namespace: c("namespace"),
            section: c("section"),
            end: c("end"),
            open: c("open"),
            open_simple: c("openSimple"),
            open_scoped: c("openScoped"),
            open_only: c("openOnly"),
            open_hiding: c("openHiding"),
            open_renaming: c("openRenaming"),
            open_renaming_item: c("openRenamingItem"),
            in_: c("in"),
            mutual: c("mutual"),
            set_option: c("set_option"),
            declaration: c("declaration"),
            structure: c("structure"),
            inductive: c("inductive"),
            coinductive: c("coinductive"),
            class_inductive: c("classInductive"),
            instance: c("instance"),
            theorem: c("theorem"),
            example: c("example"),
            initialize: c("initialize"),
            with_weak_namespace: c("withWeakNamespace"),
            suppress_compilation: names.of("commandSuppress_compilation"),
            unsuppress_compilation: names.of("commandUnsuppress_compilationIn_"),
            scoped_ns: names.of("Mathlib.Tactic.scopedNS"),
            notation: c("notation"),
            notation3: names.of("Mathlib.Notation3.notation3"),
            mixfix: c("mixfix"),
            attr_kind: t("attrKind"),
            scoped: t("scoped"),
            root: names.of("_root_"),
            aux_makers: vec![t("match"), t("matchAlts"), t("letrec"), c("whereDecls"), t("whereDecls"), t("fun")],
            unknown_effect: vec![names.of("Lean.runCmd"), names.of("Lean.runElab"), names.of("Lean.runMeta")],
        }
    }
}

/// One `namespace` or `section` that is open.
#[derive(Clone)]
struct Frame {
    /// What `end` names to close it: a component of the namespace, the
    /// section's name, or nothing.
    header: Name,
    ns: Name,
    opens: Arc<Vec<OpenDecl>>,
    /// The `hygiene` option.
    hygiene: bool,
    /// Inside a `public section`.
    public: bool,
}

/// What reading a file keeps: the scopes, the constants and macros the file
/// has made so far, and the tables it reads names and terms from.
pub struct FileState<'a> {
    st: &'a mut Store,
    store: &'a Arc<StoreEnv>,
    /// Every module in full: what parser declarations are read from.
    full: &'a Env,
    /// What the file sees, with the constants it has made.
    env: Env,
    view: View,
    /// The view with the file's own module in full, when the file is the source of a module of the environment.
    view_with_own: Option<View>,
    module: Name,
    /// The module's index, when the file is the source of a module of the
    /// environment (a dependency).
    own: Option<u32>,
    text: Arc<str>,
    k: &'a Kinds,
    frames: Vec<Frame>,
    /// The namespaces the file has registered.
    namespaces: FxHashSet<Name>,
    macros: Macros,
    scopes: Scopes,
    exporting: bool,
    /// Where the command being followed starts.
    command_pos: u32,
    /// What the command being followed adds is taken from the host's
    /// record, not from the command.
    suppress: bool,
    /// The macros the command being read has defined so far.
    defined: Vec<Arc<MacroDef>>,
    notes: Vec<Note>,
    interface: Interface,
    /// The parser declarations the file made, to forget after it.
    made: Vec<Name>,
}

impl NsScope for FileState<'_> {
    fn current(&self) -> Name {
        self.frame().ns
    }
    fn opened(&self) -> Vec<Name> {
        self.frame()
            .opens
            .iter()
            .filter_map(|o| match o {
                OpenDecl::Simple(ns, _) => Some(*ns),
                OpenDecl::Explicit(..) => None,
            })
            .collect()
    }
    fn is_namespace(&self, n: Name) -> bool {
        self.namespaces.contains(&n) || self.store.has_fact(&self.view, n.id(), fact::NAMESPACE)
    }
}

impl crate::parse::parsers::Host for FileState<'_> {
    fn names(&self) -> &crate::name::Names {
        &self.st.names
    }
    fn names_mut(&mut self) -> &mut crate::name::Names {
        &mut self.st.names
    }
    fn ex(&self) -> &crate::expr::Exprs {
        &self.st.ex
    }
    fn env(&self) -> &Env {
        self.full
    }
    fn env_get(&self, n: Name) -> Option<&Const> {
        // The file's own, then any module's: a parser is read from its
        // declaration whatever the file may see of the declaration's body.
        self.env.get_added(n).or_else(|| self.full.get_eager(n))
    }
    fn resolve_global(&mut self, id: Name, opened: &[Name]) -> Vec<(Name, Vec<Name>)> {
        // The name of a parser, as a quotation gives it (`` `(p| …) ``).
        let mut opens: Vec<OpenDecl> = self.frame().opens.to_vec();
        opens.extend(opened.iter().map(|&ns| OpenDecl::Simple(ns, Vec::new())));
        self.resolve_parser_with(id, Arc::new(opens))
    }
    fn runs_lean(&self) -> bool {
        false
    }
    fn lean_eval(
        &mut self,
        parser: crate::parse::engine::LeanParser,
        _: &[crate::parse::engine::Pid],
        _: &mut crate::parse::engine::Graph,
    ) -> Result<(u32, crate::parse::engine::PInfo), String> {
        Err(format!("parser {} is written in Lean, which does not run here", self.st.names.display(parser.name())))
    }
    fn lean_run(
        &mut self,
        _: u32,
        _: &str,
        _: &crate::parse::engine::Ctx,
        _: &mut crate::parse::engine::St,
        _: &mut dyn FnMut(
            &mut dyn crate::parse::parsers::Host,
            crate::parse::engine::Pid,
            &str,
            &crate::parse::engine::Ctx,
            &mut crate::parse::engine::St,
        ),
    ) -> Result<(), String> {
        Err("parsers written in Lean do not run here".into())
    }
}

/// What name resolution reads, for a file being read.
struct FileNames<'a, 'b> {
    fs: &'a mut FileState<'b>,
    opens: Arc<Vec<OpenDecl>>,
    /// Whether the declarations the environment holds of the file's own
    /// module count ([`FileState::own`]).
    with_own: bool,
}

impl FileNames<'_, '_> {
    /// The view the facts about names are read in: with the module's own (its `export`s, what it protects) when
    /// its own declarations are in scope.
    fn facts_view(&self) -> &View {
        match &self.fs.view_with_own {
            Some(view) if self.with_own => view,
            _ => &self.fs.view,
        }
    }
}

impl crate::elab::resolve::GlobalNames for FileNames<'_, '_> {
    fn names(&mut self) -> &mut crate::name::Names {
        &mut self.fs.st.names
    }
    fn contains(&mut self, n: Name) -> bool {
        self.has_decl(n)
    }
    fn has_decl(&self, n: Name) -> bool {
        self.fs.env.contains(n) || self.with_own && self.fs.own_declares(n)
    }
    fn is_protected(&self, n: Name) -> bool {
        self.fs.store.has_fact(self.facts_view(), n.id(), fact::PROTECTED)
    }
    fn alias_targets(&self, n: Name) -> Vec<Name> {
        self.fs.store.facts(self.facts_view(), n.id(), fact::ALIAS).map(|f| Name(f.a)).collect()
    }
    fn private_modules(&self) -> Vec<Name> {
        vec![self.fs.module]
    }
    fn open_decls(&self) -> Arc<Vec<OpenDecl>> {
        self.opens.clone()
    }
}

impl<'a> FileState<'a> {
    fn frame(&self) -> &Frame {
        self.frames.last().expect("a scope")
    }

    fn frame_mut(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("a scope")
    }

    fn display(&self, n: Name) -> String {
        self.st.names.display(n)
    }

    fn resolve_with(&mut self, id: Name, opens: Arc<Vec<OpenDecl>>) -> Vec<(Name, Vec<Name>)> {
        let ns = self.frame().ns;
        crate::elab::resolve::resolve_global_name(&mut FileNames { fs: self, opens, with_own: false }, ns, id)
    }

    /// What an identifier of a quotation resolves to where it is written.  In the source of a module of the
    /// environment, the module's own declarations are in scope like the imported ones: the environment has them
    /// (all of them: also the ones the module declares after this place).
    fn resolve_quoted(&mut self, id: Name, opens: Arc<Vec<OpenDecl>>) -> Vec<(Name, Vec<Name>)> {
        let ns = self.frame().ns;
        let with_own = self.own.is_some();
        crate::elab::resolve::resolve_global_name(&mut FileNames { fs: self, opens, with_own }, ns, id)
    }

    /// Whether the environment holds `n` as a declaration of the file's own
    /// module.
    fn own_declares(&self, n: Name) -> bool {
        self.own.is_some_and(|own| self.store.find_anywhere(n.id()).is_some_and(|c| c.row.module == own))
    }

    /// The constants the name of a parser may refer to.  In the source of a
    /// module of the environment, that includes the parsers the module
    /// declares by other means than the commands followed here (a
    /// definition of a parser description): the environment has them.
    fn resolve_parser(&mut self, id: Name) -> Vec<(Name, Vec<Name>)> {
        let opens = self.frame().opens.clone();
        self.resolve_parser_with(id, opens)
    }

    fn resolve_parser_with(&mut self, id: Name, opens: Arc<Vec<OpenDecl>>) -> Vec<(Name, Vec<Name>)> {
        let found = self.resolve_with(id, opens.clone());
        if !found.is_empty() || self.own.is_none() {
            return found;
        }
        let ns = self.frame().ns;
        crate::elab::resolve::resolve_global_name(&mut FileNames { fs: self, opens, with_own: true }, ns, id)
    }

    /// Lean's `resolveNamespace`: the innermost enclosing namespace in
    /// which `x` is one, then what the `open`s make of it.
    fn resolve_namespace(&mut self, x: Name) -> Vec<Name> {
        let mut out = Vec::new();
        let mut ns = self.frame().ns;
        loop {
            if ns.is_anon() {
                let y = self.st.names.strip_prefix(self.k.root, x).unwrap_or(x);
                if self.is_namespace(y) {
                    out.push(y);
                }
                break;
            }
            let c = self.st.names.append(ns, x);
            if self.is_namespace(c) {
                out.push(c);
                break;
            }
            ns = self.st.names.prefix(ns);
        }
        let opens = self.frame().opens.clone();
        for o in opens.iter().rev() {
            if let OpenDecl::Simple(ns, exs) = o
                && !exs.contains(&x)
            {
                let c = self.st.names.append(*ns, x);
                if self.is_namespace(c) {
                    out.push(c);
                }
            }
        }
        out
    }

    /// The namespaces an identifier of an `open` names: the ones a macro
    /// resolved it to where it was written, or what it resolves to here.
    fn namespaces_of(&mut self, id: &Stx) -> Vec<Name> {
        let Stx::Ident(_, _, name, pre) = id else { return Vec::new() };
        let pre: Vec<Name> = pre
            .iter()
            .filter_map(|p| match p {
                crate::syntax::Pre::Namespace(ns) => Some(*ns),
                _ => None,
            })
            .collect();
        if !pre.is_empty() {
            return pre;
        }
        let found = self.resolve_namespace(*name);
        if found.is_empty() {
            let name = self.display(*name);
            self.notes.push(Note::Namespace { name });
        }
        found
    }

    /// Register a namespace and the ones it is in.
    fn register_namespace(&mut self, mut ns: Name) {
        while !ns.is_anon() && self.namespaces.insert(ns) {
            if !self.store.has_fact(&self.view, ns.id(), fact::NAMESPACE) {
                self.interface.namespaces.push(ns);
            }
            ns = self.st.names.prefix(ns);
        }
    }

    fn push_frame(&mut self, header: Name, ns: Name) {
        let top = self.frame().clone();
        self.frames.push(Frame { header, ns, ..top });
        self.macros.push();
    }

    fn pop_frame(&mut self) -> bool {
        if self.frames.len() <= 1 {
            return false;
        }
        self.frames.pop();
        self.macros.pop();
        true
    }

    /// A fresh hygienic name.
    fn fresh_name(&mut self, base: &str) -> Name {
        let k = self.scopes.fresh();
        let b = self.st.names.of(base);
        crate::elab::hygiene::add_macro_scope(&mut self.st.names, self.scopes.ctx, b, k)
    }
}

/// The parser state of one thread over an environment: the parsers of the
/// dependencies, read as files need them.
pub struct Session {
    store: Arc<StoreEnv>,
    st: Store,
    full: Env,
    export: Export,
    ps: Parsers,
    k: Kinds,
    /// What the modules read so far give their importers, by module.
    interfaces: FxHashMap<String, Arc<Interface>>,
    /// The parser declarations that could not be read, with why.
    failures: Vec<(String, String)>,
    /// How much of the environment is there ([`Session::within`]).
    extent: Option<Extent>,
}

/// The parser state of a file being read, with the session's tables.
struct Reading<'a, 'b> {
    fs: FileState<'b>,
    fe: Frontend,
    ps: &'a mut Parsers,
}

/// The index of the module `name` of `store` as it was at `extent`.
fn there(store: &StoreEnv, extent: Option<Extent>, name: Name) -> Option<u32> {
    store.module_index(name.id()).filter(|&index| extent.is_none_or(|e| index < e.modules))
}

impl Session {
    /// A session over `store` (a pack, with the modules added to it), whose
    /// parser state the host wrote as `parser_state` (the pack's section).
    pub fn new(store: Arc<StoreEnv>, parser_state: &str) -> Result<Session, String> {
        let mut st = Store::new(store.clone());
        let full = Env::new(store.clone(), View::everything(store.module_count()));
        if parser_state.is_empty() {
            return Err("the environment has no parser state: rebuild the pack".into());
        }
        let export = Export::from_jsonl(parser_state, &mut st.names);
        let mut ps = {
            let mut tables = PlainStore { st: &mut st, env: &full, ns: &TopScope };
            Parsers::new(&mut Src::new(&mut tables, None), &export)
        };
        ps.dependencies(&export);
        let k = Kinds::new(&st.names);
        Ok(Session { store, st, full, export, ps, k, interfaces: FxHashMap::default(), failures: Vec::new(), extent: None })
    }

    /// A session over an opened pack's environment, with what the pack
    /// carries for reading: the parser state the host wrote, and the macros
    /// of its modules.
    pub fn of_pack(store: Arc<StoreEnv>, parser_state: &[u8], macros: &[u8]) -> Result<Session, String> {
        let mut session = Session::new(store, &String::from_utf8_lossy(parser_state))?;
        session.add_dependency_syntax(DependencySyntax::from_bytes(macros)?)?;
        Ok(session)
    }

    pub fn names(&self) -> &crate::name::Names {
        &self.st.names
    }

    /// Take the environment for what it was at `extent` (None: as it is): the modules added to it since are not
    /// there, until this is called again.
    pub fn within(&mut self, extent: Option<Extent>) {
        self.extent = extent;
    }

    /// The index of the environment's module `name`, when it is there for this session ([`Session::within`]).
    fn module_index(&self, name: Name) -> Option<u32> {
        there(&self.store, self.extent, name)
    }

    /// Whether the parser state has the module `name`.
    pub fn has_module(&self, name: &str) -> bool {
        self.export.has_module(name)
    }

    /// The parser entries the parser state records for the module `name`:
    /// what the host registered when it elaborated the module.
    pub fn recorded_entries(&self, name: &str) -> Option<Vec<(Option<Name>, Entry)>> {
        self.export.materialize_module(name).map(|m| m.entries)
    }

    /// Make a module that was read known to this session: its importers
    /// read with what it declares.
    ///
    /// Of a module of the environment (a dependency in the pack), the parser
    /// entries, constants and namespaces are the environment's, as the host
    /// recorded them; what reading its source adds is its macros.
    pub fn add_module(&mut self, name: &str, interface: &Interface) {
        let module = self.st.names.of(name);
        let mut interface = interface.clone();
        // Lean's own libraries: their macros give way to a native port where there is one.
        let toolchain = matches!(name.split('.').next(), Some("Init" | "Std" | "Lean"));
        for (_, def) in &mut interface.macros {
            def.toolchain = toolchain;
        }
        // Lean's table of aliases is one for the process, whichever module registered an alias.
        for (alias, info) in &interface.aliases {
            self.ps.add_alias(*alias, *info);
        }
        if self.module_index(module).is_some() {
            interface.entries.clear();
            interface.consts.clear();
            interface.namespaces.clear();
        } else {
            self.export
                .add(name.to_string(), Module { imports: interface.imports.clone(), entries: interface.entries.clone() });
        }
        self.interfaces.insert(name.to_string(), Arc::new(interface));
    }

    /// The macros that the modules `modules`, read before and given in
    /// import order, give a file that imports them all: the global ones in
    /// force, the scoped ones ready for their namespaces.
    pub fn macros_of(&self, modules: &[&str]) -> Macros {
        let mut macros = Macros::default();
        for module in modules {
            let Some(interface) = self.interfaces.get(*module) else { continue };
            for (scope, def) in &interface.macros {
                macros.add_macro(scope.map_or(Kind::Global, Kind::Scoped), def.clone());
            }
            for (scope, kind) in &interface.elabs {
                macros.add_elab(scope.map_or(Kind::Global, Kind::Scoped), *kind);
            }
        }
        macros
    }

    /// Expand every macro application in `stx` as far as `macros` go
    /// ([`macros::expand_all`]), as in a module named `module`.
    pub fn expand(&mut self, macros: &Macros, module: &str, stx: &Stx) -> macros::Expanded {
        let ctx = self.st.names.of(module);
        macros::expand_all(&mut self.st.names, macros, &stx.to_syntax(), &mut Scopes::new(ctx))
    }

    /// The parser entries that `state` (a parser state the host wrote)
    /// records for the module `module`.
    pub fn entries_in(&mut self, state: &str, module: &str) -> Option<Vec<(Option<Name>, Entry)>> {
        Export::from_jsonl(state, &mut self.st.names).materialize_module(module).map(|m| m.entries)
    }

    /// An entry in words, for a report.
    pub fn describe(&self, entry: &(Option<Name>, Entry)) -> String {
        let names = &self.st.names;
        let scope = entry.0.map(|ns| format!(" (scoped to {})", names.display(ns))).unwrap_or_default();
        let text = match &entry.1 {
            Entry::Token(t) => format!("token {:?}", t.as_str()),
            Entry::Kind(k) => format!("kind {}", names.display(*k)),
            Entry::Category { cat, .. } => format!("category {}", names.display(*cat)),
            Entry::Parser { cat, decl, prio } => format!("parser {} in {} at {prio}", names.display(*decl), names.display(*cat)),
        };
        format!("{text}{scope}")
    }

    /// The modules of the environment, in import order.
    pub fn modules(&self) -> Vec<String> {
        (0..self.store.module_count() as u32).map(|i| self.store.store.names.display(self.store.module(i).name)).collect()
    }

    /// The parser declarations that could not be read so far, with why.
    pub fn failures(&self) -> &[(String, String)] {
        &self.failures
    }

    /// Read the file `text` of module `module`.
    ///
    /// The source of a module of the environment is read against the
    /// host's record of the module: where commands that cannot be followed
    /// here added parser entries (a command that is code, a parser defined
    /// as a function), the entries are taken from the record, and the
    /// source is read again with them in place.
    pub fn read(&mut self, module: &str, text: &str) -> ParsedFile {
        let name = self.st.names.of(module);
        let recorded = self.module_index(name).and_then(|_| self.recorded_entries(module));
        let mut plan = Plan::default();
        let mut passes = 0;
        loop {
            let mut parsed = self.read_once(module, text, &plan, None).into_file();
            passes += 1;
            let Some(recorded) = &recorded else { return parsed };
            let made: Vec<(Option<Name>, Entry)> = parsed.commands.iter().flat_map(|c| c.added.iter().cloned()).collect();
            let settled = parsed.interface.entries == *recorded;
            let agrees = passes == 1 && made == *recorded;
            let next = if settled { plan.clone() } else { Plan::from(&parsed.commands, &parsed.notes, recorded, &plan) };
            if settled || next == plan || passes >= 6 {
                parsed.recorded = Some(Recorded { agrees, passes, settled });
                return parsed;
            }
            plan = next;
        }
    }

    /// Read the text again after an edit, from the reading `previous` as far as it goes ([`again`]).  Not for the
    /// source of a module of the environment, which is read against the host's record.
    pub fn read_again(&mut self, module: &str, text: &str, previous: Option<&again::Reading>) -> again::Reading {
        let name = self.st.names.of(module);
        let again = again::Again::new(previous, name, text, self.interfaces.len());
        self.read_once(module, text, &Plan::default(), Some(again))
    }

    /// Without `again` the states between the commands are not kept.
    fn read_once(&mut self, module: &str, text: &str, plan: &Plan, again: Option<again::Again>) -> again::Reading {
        let keeps = again.is_some();
        let mut again = again.unwrap_or_else(|| again::Again::new(None, Name::ANON, "", 0));
        let Session { store, st, full, export, ps, k, interfaces, failures, extent } = self;
        let extent = *extent;
        let module_name = st.names.of(module);
        let text: Arc<str> = text.into();
        // The header, read with the builtin state alone.
        let (fe, header) = {
            let mut tables = PlainStore { st, env: full, ns: &TopScope };
            Frontend::new(ps, &mut Src::new(&mut tables, None), &text)
        };
        let is_module = fe.is_module;
        let mut notes = Vec::new();
        // A module that is not there is left out: the host reports it.
        let (imports, missing): (Vec<Import>, Vec<Import>) = fe.imports.iter().cloned().partition(|i| export.has_module(&i.module));
        for import in missing {
            notes.push(Note::Import { module: import.module });
        }
        let mut fe = fe;
        fe.imports = imports.clone();
        again.header(fe.file.pos, &imports, is_module);
        // What the file sees of the environment's modules: the ones it
        // imports, and the ones it reaches through the modules read here
        // (a project's own), as Lean's import follows them.
        let mut known: Vec<ImportOf> = Vec::new();
        let mut reached: FxHashMap<String, (bool, bool)> = FxHashMap::default();
        let mut work: Vec<(String, bool, bool)> = imports.iter().map(|i| (i.module.clone(), !is_module || i.all, i.exported)).collect();
        if again.previous().is_some() {
            work.clear();
        }
        while let Some((module, all, exported)) = work.pop() {
            let name = st.names.of(&module);
            if there(store, extent, name).is_some() {
                known.push(ImportOf { module: name.id(), all, exported });
                continue;
            }
            let before = reached.get(&module).copied();
            let merged = before.map_or((all, exported), |(a, e)| (a || all, e || exported));
            if before == Some(merged) {
                continue;
            }
            reached.insert(module.clone(), merged);
            let Some(interface) = interfaces.get(&module) else { continue };
            for import in &interface.imports {
                // Beyond the first step, a module's imports are followed
                // when they are public, or when the module is seen in full.
                if !import.exported && !merged.0 {
                    continue;
                }
                work.push((import.module.clone(), !is_module || merged.0 && import.all, merged.1 && import.exported));
            }
        }
        let view = match again.previous() {
            Some(previous) => previous.view.clone(),
            None => store.view(is_module, &known).unwrap_or_else(|message| {
                notes.push(Note::Import { module: message });
                View::empty(store.module_count())
            }),
        };
        let header_notes = match again.previous() {
            Some(previous) => previous.header_notes.clone(),
            None => std::mem::take(&mut notes),
        };
        let of = again::ReadingOf { module: module_name, text: text.clone(), is_module, header, known: interfaces.len(), view: view.clone(), header_notes };
        let root = Frame { header: Name::ANON, ns: Name::ANON, opens: Arc::new(Vec::new()), hygiene: true, public: false };
        let mut reading = Reading {
            fs: FileState {
                st,
                store,
                full,
                env: Env::new_within(store.clone(), view.clone(), extent.unwrap_or_else(|| store.extent())),
                view_with_own: there(store, extent, module_name).map(|own| {
                    let mut with_own = view.clone();
                    with_own.set(own, shomei_store::env::Access::All);
                    with_own
                }),
                view,
                module: module_name,
                own: there(store, extent, module_name),
                text: text.clone(),
                k,
                frames: vec![root],
                namespaces: FxHashSet::default(),
                macros: Macros::default(),
                scopes: Scopes::new(module_name),
                exporting: false,
                command_pos: 0,
                suppress: false,
                defined: Vec::new(),
                notes,
                interface: Interface { imports: imports.clone(), ..Interface::default() },
                made: Vec::new(),
            },
            fe,
            ps,
        };
        reading.import_interfaces(export, interfaces, &imports, is_module);
        if again.previous().is_none() {
            let Reading { fs, fe, ps } = &mut reading;
            fe.start_plain(ps, &mut Src::new(fs, None), export);
        }
        // The parsers that are code and were tried so far, in the order of their names.
        let mut tried: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
        again.begin(&mut reading.fs, &mut reading.fe, &mut tried);
        loop {
            let start = reading.fe.file.pos;
            if keeps && again.before(&reading.fs, &reading.fe, &tried) {
                break;
            }
            if let Some(entries) = plan.before.get(&start) {
                reading.take_recorded(entries);
            }
            let stx = {
                let Reading { fs, fe, ps } = &mut reading;
                fe.next_command(ps, &mut Src::new(fs, None))
            };
            if Frontend::is_eoi(reading.ps, &stx) {
                // What stands between the last command and the end and is no command (the parser passed over
                // it to reach the end) is an error of the file like any other.
                for (pos, _, message) in reading.fe.file.errors.clone() {
                    reading.fs.notes.push(Note::ParseError { pos, message });
                }
                break;
            }
            let failed = !reading.fe.file.errors.is_empty();
            for (pos, _, message) in reading.fe.file.errors.clone() {
                reading.fs.notes.push(Note::ParseError { pos, message });
            }
            // A parser that is code is one of the alternatives wherever
            // its category is read, and declines nearly everywhere.  It
            // counts where the command did not parse without it: there
            // it may be what the text is written in.
            // (The command before may have ended early for the same reason:
            // the parsers tried so far in the file count.)
            tried.extend(reading.fe.file.unsupported.drain().map(|(decl, _)| decl.0));
            if failed {
                for &decl in &tried {
                    let decl = reading.fs.display(Name(decl));
                    reading.fs.notes.push(Note::Parser { decl, message: "the parser is code, which does not run here".into() });
                }
            }
            let namespace = reading.fs.frame().ns;
            let syntax = reading.fs.macros.snapshot();
            let first_entry = reading.fs.interface.entries.len();
            reading.fs.suppress = plan.suppress.contains(&start);
            reading.command(&stx, 0);
            reading.fs.suppress = false;
            let added = reading.fs.interface.entries[first_entry..].to_vec();
            let defined = std::mem::take(&mut reading.fs.defined);
            if let Some(entries) = plan.after.get(&start) {
                reading.take_recorded(entries);
            }
            let end = reading.fe.file.pos;
            let terminal = Frontend::is_terminal(reading.ps, &stx);
            let opens = reading.fs.frame().opens.clone();
            let notes = std::mem::take(&mut reading.fs.notes);
            again.read(Command { stx, start, end, namespace, notes: 0..0, added, syntax, defined, opens }, notes);
            if terminal {
                break;
            }
        }
        let Reading { mut fs, ps, .. } = reading;
        // The parsers of this file's declarations are its own: another file
        // may give the same names to other declarations.
        for decl in &fs.made {
            ps.forget_local(*decl);
        }
        for (decl, message) in ps.failures.drain(..) {
            failures.push((fs.st.names.display(decl), message));
        }
        let tail = std::mem::take(&mut fs.notes);
        again.finish(of, &fs, tail)
    }
}

impl Reading<'_, '_> {
    /// Bring in what the modules of the project that the file imports
    /// declare for reading: their constants, macros and namespaces.  (Their
    /// parser entries come with the parser state, like a dependency's.)
    fn import_interfaces(
        &mut self,
        export: &Export,
        interfaces: &FxHashMap<String, Arc<Interface>>,
        imports: &[Import],
        is_module: bool,
    ) {
        if interfaces.is_empty() {
            return;
        }
        for module in export.parser_sources(imports, is_module) {
            let Some(interface) = interfaces.get(module) else { continue };
            for c in &interface.consts {
                self.fs.env.add(c.clone());
            }
            for ns in &interface.namespaces {
                self.fs.namespaces.insert(*ns);
            }
            for (scope, def) in &interface.macros {
                let how = scope.map_or(Kind::Global, Kind::Scoped);
                self.fs.macros.add_macro(how, def.clone());
            }
            let toolchain = matches!(module.split('.').next(), Some("Init" | "Std" | "Lean"));
            for (scope, kind) in &interface.elabs {
                let how = scope.map_or(Kind::Global, Kind::Scoped);
                if toolchain {
                    self.fs.macros.add_toolchain_elab(how, *kind);
                } else {
                    self.fs.macros.add_elab(how, *kind);
                }
            }
        }
    }

    fn note(&mut self, note: Note) {
        self.fs.notes.push(note);
    }

    /// Register parser entries of the host's record of the module: the ones
    /// of a command that is not followed here.  Their declarations are the
    /// environment's.
    fn take_recorded(&mut self, entries: &[(Option<Name>, Entry)]) {
        for (scope, entry) in entries {
            let how = scope.map_or(Kind::Global, Kind::Scoped);
            let registered = {
                let Reading { fs, fe, ps } = self;
                let cats = fe.scope().cats.keys().copied().collect();
                // One entry as it is: the record lists a parser's tokens and kinds as entries of their own.
                ps.read(&mut Src::new(fs, None), &cats, entry).map(|x| fe.apply(&x, how))
            };
            match registered {
                Ok(()) => self.fs.interface.entries.push((*scope, entry.clone())),
                Err(message) => {
                    let decl = match entry {
                        Entry::Parser { decl, .. } => self.fs.display(*decl),
                        _ => String::new(),
                    };
                    self.note(Note::Parser { decl, message });
                }
            }
        }
    }

    fn ident(stx: &Stx) -> Option<Name> {
        match stx {
            Stx::Ident(_, _, n, _) => Some(*n),
            _ => None,
        }
    }

    fn arg(stx: &Stx, i: usize) -> Stx {
        stx.args().get(i).cloned().unwrap_or(Stx::Missing)
    }

    /// `activateScoped`: the syntax and macros scoped to `ns` come into force.
    fn activate(&mut self, ns: Name) {
        let Reading { fs, fe, ps } = self;
        fe.activate_with(ps, &mut Src::new(fs, None), ns);
        fs.macros.activate(ns);
    }

    fn push_scope(&mut self, header: Name, ns: Name) {
        self.fs.push_frame(header, ns);
        self.fe.push_scope();
    }

    fn pop_scope(&mut self) {
        if self.fs.pop_frame() {
            self.fe.pop_scope();
        }
    }

    /// Follow one command.  `depth` counts the macro expansions around it.
    fn command(&mut self, stx: &Stx, depth: u32) {
        let Some(kind) = stx.node_kind() else { return };
        let k = self.fs.k;
        if (kind == k.scoped_ns || kind == k.notation3 || kind == k.suppress_compilation || kind == k.unsuppress_compilation)
            && !self.fs.st.names.builtin_in_force(kind)
        {
            // A command of a library that is code, and not the code that is followed here.
            self.note(Note::Opaque { kind: self.fs.display(kind) });
            return;
        }
        if kind == k.namespace {
            // Lean's `addNamespace`: a scope for each component, its scoped entries activated.
            let id = Self::ident(&Self::arg(stx, 1)).unwrap_or(Name::ANON);
            for part in self.fs.st.names.parts(id) {
                let header = self.fs.st.names.mk(Name::ANON, part);
                let ns = self.fs.st.names.mk(self.fs.frame().ns, part);
                self.push_scope(header, ns);
                self.fs.register_namespace(ns);
                self.activate(ns);
            }
        } else if kind == k.section {
            let id = Self::ident(&Self::arg(&Self::arg(stx, 2), 0));
            let headers: Vec<Name> = match id {
                Some(id) => self.fs.st.names.parts(id).into_iter().map(|p| self.fs.st.names.mk(Name::ANON, p)).collect(),
                None => vec![Name::ANON],
            };
            // `sectionHeader`: `@[expose]`, `public`, `noncomputable`, `meta`.
            let public = !Self::arg(&Self::arg(stx, 0), 1).args().is_empty();
            for header in headers {
                let ns = self.fs.frame().ns;
                self.push_scope(header, ns);
                if public {
                    self.fs.frame_mut().public = true;
                }
            }
        } else if kind == k.end {
            // One scope for each component of the name; one without a name.
            let n = Self::ident(&Self::arg(&Self::arg(stx, 1), 0)).map_or(1, |id| self.fs.st.names.num_parts(id).max(1));
            for _ in 0..n {
                self.pop_scope();
            }
        } else if kind == k.open {
            self.open(&Self::arg(stx, 1));
        } else if kind == k.in_ {
            // `expandInCmd`: `section cmd₁ end_local_scope 1 cmd₂ end`.
            let ns = self.fs.frame().ns;
            self.push_scope(Name::ANON, ns);
            self.command(&Self::arg(stx, 0), depth);
            self.fe.end_local_scope(1);
            self.fs.macros.end_local_scope(1);
            self.command(&Self::arg(stx, 2), depth);
            self.pop_scope();
        } else if kind == k.mutual {
            for inner in Self::arg(stx, 1).args() {
                self.command(inner, depth);
            }
        } else if kind == k.with_weak_namespace {
            let id = Self::ident(&Self::arg(stx, 1)).unwrap_or(Name::ANON);
            self.with_weak_namespace(id, &Self::arg(stx, 2), depth);
        } else if kind == k.scoped_ns {
            self.scoped_ns(stx, depth);
        } else if kind == k.suppress_compilation {
            // Mathlib's `suppress_compilation` marks the definitions after it `noncomputable`: nothing that a
            // check of proofs sees.
        } else if kind == k.unsuppress_compilation {
            // `unsuppress_compilation in cmd` is `cmd` as far as its declarations go.
            if let Some(inner) = Self::arg(stx, 1).args().get(1) {
                self.command(inner, depth);
            }
        } else if kind == k.set_option {
            self.set_option(stx);
        } else if kind == k.declaration {
            self.declaration(stx);
        } else if kind == k.initialize {
            // What an initializer registers shows when it is used: the declaration itself is opaque.  One
            // registration is read from the text: a parser alias.
            if !self.parser_alias(stx) {
                self.note(Note::Opaque { kind: self.fs.display(kind) });
            }
        } else if k.unknown_effect.contains(&kind) {
            self.note(Note::UnknownEffect { kind: self.fs.display(kind) });
        } else if kind == k.null {
            // A sequence of commands, as a macro makes it.
            for inner in stx.args() {
                self.command(inner, depth);
            }
        } else if !self.syntax_command(stx) {
            self.other(stx, kind, depth);
        }
    }

    /// `initialize register_parser_alias (kind := k)? "name"? decl`: the alias `name` (the identifier as
    /// written, without a name) for the parser declaration `decl`.  Whether `stx` is one that was followed.
    fn parser_alias(&mut self, stx: &Stx) -> bool {
        fn find<'s>(stx: &'s Stx) -> Option<&'s Stx> {
            match stx {
                Stx::Node(_, _, args) => {
                    if matches!(args.first(), Some(Stx::Atom(_, text)) if text.trim_end() == "register_parser_alias") {
                        return Some(stx);
                    }
                    args.iter().find_map(find)
                }
                _ => None,
            }
        }
        let Some(call) = find(stx) else { return false };
        // `register_parser_alias`, the kind, the name, the declaration, the alias's information.
        let (name, decl_id, info) = (Self::arg(call, 2), Self::arg(call, 3), Self::arg(call, 4));
        let Some(id) = Self::ident(&decl_id) else { return false };
        if !info.args().is_empty() {
            // An alias with information of its own (a stack size, no grouping) is not read here.
            return false;
        }
        let found = self.fs.resolve_parser(id);
        let [(decl, fields)] = found.as_slice() else { return false };
        if !fields.is_empty() {
            return false;
        }
        let decl = *decl;
        // The parsers the declaration takes: its parameters.
        let Some(c) = self.fs.env.get_eager(decl).or_else(|| self.fs.full.get_eager(decl)) else { return false };
        let mut ty = c.ty;
        let mut arity = 0;
        while let crate::expr::E::Pi(_, _, _, body) = self.fs.st.ex.get(ty) {
            ty = body;
            arity += 1;
        }
        let alias = match name.args().first() {
            Some(lit) => match lit.args().first() {
                Some(Stx::Atom(_, text)) => syntax_cmds::decode_str(text),
                _ => None,
            },
            None => Some(self.fs.display(id)),
        };
        let Some(alias) = alias else { return false };
        let alias = self.fs.st.names.of(&alias);
        // `ParserAliasInfo`'s defaults: one node, its arguments grouped.
        let info = AliasInfo { decl, stack_sz: Some(1), auto_group: true, arity, kind: Some(decl), resolves_name: true };
        self.ps.add_alias(alias, info);
        self.fs.interface.aliases.push((alias, info));
        true
    }

    /// `with_weak_namespace id cmd` (Lean's `withWeakNamespace`): `cmd` in
    /// the namespace `id`, relative to the current one unless it starts
    /// with `_root_`, with the scoped entries in force staying so.
    fn with_weak_namespace(&mut self, id: Name, cmd: &Stx, depth: u32) {
        let names = &self.fs.st.names;
        let ns = match names.strip_prefix(self.fs.k.root, id) {
            Some(rest) => rest,
            None => names.append(self.fs.frame().ns, id),
        };
        self.fs.register_namespace(ns);
        let old = std::mem::replace(&mut self.fs.frame_mut().ns, ns);
        self.command(cmd, depth);
        self.fs.frame_mut().ns = old;
    }

    /// Mathlib's `scoped[NS] cmd`: `with_weak_namespace _root_.NS` around
    /// `cmd` made `scoped`, for a notation or a mixfix command.  (Of an
    /// `attribute` command it makes the attributes scoped, which is the
    /// elaborator's to follow.)
    fn scoped_ns(&mut self, stx: &Stx, depth: u32) {
        let k = self.fs.k;
        let (doc, attrs, ns, cmd) = (Self::arg(stx, 0), Self::arg(stx, 1), Self::arg(stx, 4), Self::arg(stx, 6));
        let Some(ns) = Self::ident(&ns) else { return };
        let rooted = self.fs.st.names.append(k.root, ns);
        let Some(kind) = cmd.node_kind() else { return };
        if kind != k.notation && kind != k.mixfix && kind != k.notation3 {
            // The namespace is one from here on, whatever the command is.
            self.with_weak_namespace(rooted, &Stx::Missing, depth);
            return;
        }
        // The command with the doc comment and attributes written before `scoped[NS]`, and `scoped` as its
        // attribute kind.
        let atom = Stx::Atom(Info::None, "scoped".into());
        let scoped = Stx::node(k.attr_kind, vec![Stx::node(k.null, vec![Stx::node(k.scoped, vec![atom])])]);
        let mut args = cmd.args().to_vec();
        if args.len() < 3 {
            return;
        }
        (args[0], args[1], args[2]) = (doc, attrs, scoped);
        let inner = Stx::node(kind, args);
        self.with_weak_namespace(rooted, &inner, depth);
    }

    /// A command that is none of the followed ones: one a macro expands, or
    /// one that is code.
    fn other(&mut self, stx: &Stx, kind: Name, depth: u32) {
        if self.fs.macros.has_elab(kind) {
            // An elaborator that is code comes before the macros only for its own kind's
            // newer registrations; either way the command is not Shomei's.
            self.note(Note::Opaque { kind: self.fs.display(kind) });
            return;
        }
        if !self.fs.macros.has_macro(kind) {
            return;
        }
        if depth >= 64 {
            let pos = position(stx).unwrap_or(0);
            self.note(Note::Syntax { pos, message: format!("macro expansion of {} does not end", self.fs.display(kind)) });
            return;
        }
        let defs = self.fs.macros.of_kind(kind);
        let syntax = stx.to_syntax();
        let fs = &mut self.fs;
        match macros::expand_with(&mut fs.st.names, &defs, &syntax, &mut fs.scopes) {
            macros::Expansion::To(expansion) => self.command(&expansion.to_stx(), depth + 1),
            macros::Expansion::Opaque(_) => self.note(Note::Opaque { kind: self.fs.display(kind) }),
            macros::Expansion::None | macros::Expansion::Declined => {}
        }
    }

    fn open(&mut self, o: &Stx) {
        let Some(kind) = o.node_kind() else { return };
        let k = self.fs.k;
        if kind == k.open_simple {
            for id in Self::arg(o, 0).args() {
                for ns in self.fs.namespaces_of(id) {
                    Arc::make_mut(&mut self.fs.frame_mut().opens).push(OpenDecl::Simple(ns, Vec::new()));
                    self.activate(ns);
                }
            }
        } else if kind == k.open_scoped {
            for id in Self::arg(o, 1).args() {
                for ns in self.fs.namespaces_of(id) {
                    self.activate(ns);
                }
            }
        } else if kind == k.open_only {
            let nss = self.fs.namespaces_of(&Self::arg(o, 0));
            for id in Self::arg(o, 2).args() {
                let Some(x) = Self::ident(id) else { continue };
                // `resolveNameUsingNamespaces`: the first of the namespaces that has the name.
                let full = nss
                    .iter()
                    .map(|&ns| self.fs.st.names.append(ns, x))
                    .find(|&c| self.fs.env.contains(c))
                    .or_else(|| nss.first().map(|&ns| self.fs.st.names.append(ns, x)));
                if let Some(full) = full {
                    Arc::make_mut(&mut self.fs.frame_mut().opens).push(OpenDecl::Explicit(x, full));
                }
            }
        } else if kind == k.open_hiding {
            let Some(&ns) = self.fs.namespaces_of(&Self::arg(o, 0)).first() else { return };
            let hidden: Vec<Name> = Self::arg(o, 2).args().iter().filter_map(Self::ident).collect();
            Arc::make_mut(&mut self.fs.frame_mut().opens).push(OpenDecl::Simple(ns, hidden));
            self.activate(ns);
        } else if kind == k.open_renaming {
            let Some(&ns) = self.fs.namespaces_of(&Self::arg(o, 0)).first() else { return };
            for item in Self::arg(o, 2).args() {
                if item.node_kind() != Some(k.open_renaming_item) {
                    continue;
                }
                let (Some(from), Some(to)) = (Self::ident(&Self::arg(item, 0)), Self::ident(&Self::arg(item, 2))) else { continue };
                let full = self.fs.st.names.append(ns, from);
                Arc::make_mut(&mut self.fs.frame_mut().opens).push(OpenDecl::Explicit(to, full));
            }
        }
    }

    /// `set_option`: of the options, `hygiene` decides how quotations are read.
    fn set_option(&mut self, stx: &Stx) {
        let Some(option) = Self::ident(&Self::arg(stx, 1)) else { return };
        if self.fs.display(option) != "hygiene" {
            return;
        }
        let value = Self::arg(stx, 2);
        let text = match &value {
            Stx::Atom(_, text) => text.to_string(),
            other => other.args().first().map_or(String::new(), |a| match a {
                Stx::Atom(_, text) => text.to_string(),
                _ => String::new(),
            }),
        };
        self.fs.frame_mut().hygiene = text != "false";
    }

    /// The namespaces a declaration registers (Lean's `registerNamePrefixes`
    /// as its constants are added): the ones its name is in, and its name
    /// itself when constants are made under it.
    fn declaration(&mut self, stx: &Stx) {
        let k = self.fs.k;
        let inner = Self::arg(stx, 1);
        let Some(kind) = inner.node_kind() else { return };
        if kind == k.example {
            return;
        }
        let decl_id = if kind == k.instance { Self::arg(&Self::arg(&inner, 3), 0) } else { Self::arg(&inner, 1) };
        let Some(id) = Self::ident(&Self::arg(&decl_id, 0)) else { return };
        let id = self.fs.st.names.erase_macro_scopes(id);
        let names = &self.fs.st.names;
        let full = match names.strip_prefix(k.root, id) {
            Some(rest) => rest,
            None => names.append(self.fs.frame().ns, id),
        };
        let prefix = names.prefix(full);
        self.fs.register_namespace(prefix);
        // A type has its constructors and recursor under its name.  A definition has what its body makes: a
        // matcher, a local function.  (A theorem's are made apart from the rest of the file.)
        let own = kind == k.structure
            || kind == k.inductive
            || kind == k.coinductive
            || kind == k.class_inductive
            || (kind != k.theorem && Self::mentions(&inner, &k.aux_makers));
        if own {
            self.fs.register_namespace(full);
        }
    }

    fn mentions(stx: &Stx, kinds: &[Name]) -> bool {
        match stx {
            Stx::Node(_, kind, args) => kinds.contains(kind) || args.iter().any(|a| Self::mentions(a, kinds)),
            _ => false,
        }
    }

    /// A command that extends syntax; whether `stx` is one.
    fn syntax_command(&mut self, stx: &Stx) -> bool {
        let mut cmd = host::CmdHost { r: self };
        let Some(result) = syntax_cmds::command(&mut cmd, stx) else { return false };
        self.fs.command_pos = position(stx).unwrap_or(0);
        match result {
            Ok(out) => self.apply(out),
            Err(e) => self.syntax_error(e),
        }
        true
    }

    fn syntax_error(&mut self, e: syntax_cmds::Error) {
        let pos = e.at.as_ref().and_then(|s| s.head_pos()).unwrap_or(self.fs.command_pos);
        let message = e.message.formatted().unwrap_or("").to_string();
        self.note(Note::Syntax { pos, message });
    }

    /// Take what a command that extends syntax made: its constants, parser
    /// entries and macros.
    fn apply(&mut self, out: syntax_cmds::Out) {
        if self.fs.suppress {
            // What the command adds is not what the host recorded for it: it is taken from the record, and the
            // command counts as one that is not followed.
            self.note(Note::Opaque { kind: "a command whose syntax is taken from the host's record".into() });
            return;
        }
        let syntax_cmds::Out { consts, parser, errors, macros, native_macros, elabs, .. } = out;
        for (c, _) in consts {
            self.fs.made.push(c.name);
            self.fs.interface.consts.push(c.clone());
            self.fs.env.add(c);
        }
        for (entry, how) in parser {
            let registered = {
                let Reading { fs, fe, ps } = self;
                fe.register(ps, &mut Src::new(fs, None), &entry, how)
            };
            match registered {
                // A node kind on its own is among its parser's entries.
                Ok(_) if matches!(entry, Entry::Kind(_)) => {}
                Ok(entries) => {
                    for (entry, how) in entries {
                        match how {
                            Kind::Global => self.fs.interface.entries.push((None, entry)),
                            Kind::Scoped(ns) => self.fs.interface.entries.push((Some(ns), entry)),
                            Kind::Local => {}
                        }
                    }
                }
                Err(message) => {
                    let decl = match &entry {
                        Entry::Parser { decl, .. } => self.fs.display(*decl),
                        _ => String::new(),
                    };
                    self.note(Note::Parser { decl, message });
                }
            }
        }
        let mut native: FxHashMap<Name, syntax_cmds::native_macro::NativeMacro> =
            native_macros.into_iter().map(|(_, m)| (m.decl, m)).collect();
        for (kind, decl, how) in macros {
            let def = MacroDef { kind, decl, native: native.remove(&decl), toolchain: false };
            match how {
                Kind::Global => self.fs.interface.macros.push((None, def.clone())),
                Kind::Scoped(ns) => self.fs.interface.macros.push((Some(ns), def.clone())),
                Kind::Local => {}
            }
            let def = self.fs.macros.add_macro(how, def);
            self.fs.defined.push(def);
        }
        for (kind, how) in elabs {
            match how {
                Kind::Global => self.fs.interface.elabs.push((None, kind)),
                Kind::Scoped(ns) => self.fs.interface.elabs.push((Some(ns), kind)),
                Kind::Local => {}
            }
            self.fs.macros.add_elab(how, kind);
        }
        for e in errors {
            self.syntax_error(e);
        }
    }
}

/// The position of the first token of `stx`.
pub fn position(stx: &Stx) -> Option<u32> {
    stx.head_info().and_then(Info::pos)
}

/// A name's last component as text, for a name that ends in one.
pub fn last_component(names: &crate::name::Names, n: Name) -> Option<String> {
    match names.part(n) {
        Part::Str(s) => Some(names.sym_str(s).to_string()),
        Part::Num(_) => None,
    }
}

/// The version of what [`DependencySyntax`] holds and of the reading that
/// makes it.  A pack made by another version is made again.
pub const SYNTAX_VERSION: u32 = 7;

/// What reading the sources of an environment's modules gives beyond the
/// host's record of them: the macros that expand without running code, the
/// syntax kinds whose meaning is code, and the parser aliases.  A pack
/// carries it ([`DependencySyntax::to_bytes`]), so that a file that imports
/// the modules is read without their sources.
#[derive(Default, serde::Serialize, serde::Deserialize)]
pub struct DependencySyntax {
    /// By module, in import order, each as [`Interface::to_bytes`] makes it;
    /// the modules that add nothing are left out.
    pub modules: Vec<(String, Vec<u8>)>,
}

/// The totals of reading the sources of an environment's modules.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DependencyStats {
    pub modules: usize,
    pub without_source: usize,
    pub commands: usize,
    pub parse_errors: usize,
    /// Modules whose parser entries, followed from the source, are the
    /// host's record of them.
    pub as_recorded: usize,
    /// Macros that expand here, and macros that are code.
    pub templates: usize,
    pub opaque_macros: usize,
}

impl Interface {
    /// The part of the interface of a module of the environment that the
    /// environment does not have: its macros, the kinds whose meaning is
    /// code, and its parser aliases.
    pub fn beyond_the_record(&self) -> Interface {
        Interface { macros: self.macros.clone(), elabs: self.elabs.clone(), aliases: self.aliases.clone(), ..Interface::default() }
    }

    /// Whether the interface gives its importers nothing.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
            && self.consts.is_empty()
            && self.macros.is_empty()
            && self.elabs.is_empty()
            && self.aliases.is_empty()
            && self.namespaces.is_empty()
    }
}

impl DependencySyntax {
    /// From what reading each module gave ([`Interface::beyond_the_record`]
    /// as bytes), in import order.
    pub fn of_modules(modules: Vec<(String, Vec<u8>)>) -> DependencySyntax {
        DependencySyntax { modules }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = SYNTAX_VERSION.to_le_bytes().to_vec();
        bincode::serialize_into(&mut out, self).expect("macros serialize");
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<DependencySyntax, String> {
        if bytes.is_empty() {
            return Ok(DependencySyntax::default());
        }
        let stale = || "the pack's macros were read by another version of Shomei: rebuild the pack".to_string();
        let (version, rest) = bytes.split_at_checked(4).ok_or_else(stale)?;
        if version != SYNTAX_VERSION.to_le_bytes() {
            return Err(stale());
        }
        bincode::deserialize(rest).map_err(|e| format!("the pack's macros cannot be read: {e}"))
    }
}

impl Session {
    /// Make the macros of the environment's modules known, as a pack
    /// carries them.
    pub fn add_dependency_syntax(&mut self, syntax: DependencySyntax) -> Result<(), String> {
        for (module, bytes) in syntax.modules {
            self.add_module_bytes(&module, &bytes)?;
        }
        Ok(())
    }

    /// An interface as bytes for another reader ([`Interface::to_bytes`]).
    pub fn interface_bytes(&self, interface: &Interface, consts: bool) -> Vec<u8> {
        interface.to_bytes(&self.st.names, consts)
    }

    /// [`Session::add_module`], of an interface another reader made.
    pub fn add_module_bytes(&mut self, name: &str, bytes: &[u8]) -> Result<(), String> {
        let interface = Interface::from_bytes(&self.st.names, bytes)?;
        self.add_module(name, &interface);
        Ok(())
    }
}
