//! The term elaborator: Lean's `TermElabM` on the engine.
pub mod ac;
pub mod app;
mod app_builder;
pub mod cbv;
pub mod axiom_example;
mod uses_sorry;
#[cfg(test)]
mod synth_tests;

mod auto_param;
pub mod binders;
pub mod builtin_term;
mod coinductive;
pub mod command;
pub mod constructions;
mod cases_on_same_ctor;
mod computed_fields;
mod config_eval;
mod core_macros;
mod inductive;
pub mod congr;
mod congr_bang;
pub mod congr_simp;
pub mod conv;
pub mod decl;
pub mod def_deriving;
mod deriving;
mod deriving_json;
mod deprecated_syntax;
mod deriving_stx;
pub mod do_elab;
pub mod elim;
pub mod eqn_proofs;
mod match_cond_eq;
pub mod ext;
pub mod ext_attr;
pub mod goal;
mod location;
mod grind;
pub mod grind_attr;
pub mod hygiene;
pub mod induction;
mod ind_pred_below;
pub mod initialize;
pub mod info_tree;
pub mod injective;
pub mod instances;
pub mod match_elab;
pub mod matcher;
pub mod solve_overlap;
pub mod steps;
pub mod display_info;
pub mod pattern_vars;
pub mod meta_cases;
pub mod method_specs;
pub mod native_macros;
pub mod norm_cast;
mod linarith;
mod lets;
mod mathlib_degree;
mod mathlib_module;
mod mathlib_more;
mod order;
mod cancel_iso;
mod conv_more;
mod dep_rewrite;
mod generalize_proofs;
mod move_add;
mod mathlib_small;
mod mathlib_tactics;
mod fun_prop;
mod abel;
mod atom_config;
mod aesop;
mod exists_eq;
mod linear_combination;
mod search;
mod mathlib_cases;
mod mathlib_goals;
mod field_simp;
mod gcongr;
mod interval_cases;
mod mathlib_terms;
mod term_congr;
mod positivity;
mod push;
mod norm_num;
mod ring;
pub mod norm_cast_attr;
pub mod kinds;
pub mod lean_meta;
pub(crate) mod log;
pub mod let_rec;
mod library_procs;
pub mod local_entries;
mod module_list;
mod level_errors;
pub mod mutual_def;
mod mvar_errors;
pub mod notation;
mod calc;
pub mod omega;
pub mod omega_tac;
pub mod predef;
pub mod rcases;
mod recover;
mod reducibility;
pub mod resolve;
pub mod simp;
mod simpa;
pub mod simp_arith;
pub mod simp_args;
pub mod simp_attr;
pub mod simp_lit;
mod simp_procs;
mod sint_procs;
mod width_procs;
pub mod simp_stats;
pub mod size_of;
pub mod split;
pub mod split_match;
pub mod structinst;
pub mod sub_proof;
pub mod sym;
pub mod syntax_cmds;
pub mod tactic;
mod tactic_config;
pub mod tactic_basic;
pub mod unsafe_partial;
mod wrap_instance;
mod stx_tmpl;

use crate::core::Core;
use crate::expr::{E, Expr, BI};
use crate::level::Level;
use crate::meta::{Ctx, Ex, MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use kinds::Kinds;
use local_entries::LocalEntries;
use module_list::{ListKind, ModuleList, ModuleMarks, TaskEntryMark};
use crate::record::RecordLayer;
use rustc_hash::FxHashSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpenDecl {
    Simple(Name, Vec<Name>),
    Explicit(Name, Name),
}

/// The scope a declaration is elaborated in (namespaces, `open`s, `variable`s, `universe`s).
#[derive(Clone, Debug, Default)]
pub struct Scope {
    pub ns: Name,
    pub opens: std::sync::Arc<Vec<OpenDecl>>,
    pub univs: Vec<Name>,
    /// Unique section-variable names from Lean's `include` and `omit` commands.
    pub includes: Vec<Name>,
    pub omits: Vec<Name>,
    /// Namespaces whose scoped entries are active.
    pub active: LocalEntries<Name>,
    pub unification_hint_scope: LocalEntries<crate::info::UnificationHintScope>,
    pub(crate) instance_scope: LocalEntries<crate::info::InstanceScopeEvent>,
    /// `local` `@[ext]` theorems, in the order they were added.
    pub local_ext: LocalEntries<crate::info::ExtEntry>,
    /// `attribute [-ext]` (`true`) and the `ext` attribute's `addEntry` (`false`) of each theorem, in order: the erased
    /// theorems (`ExtTheorems.erased`) are those whose last change erased them (`Scope::ext_erased`).
    pub ext_erasures: LocalEntries<(Name, bool)>,
    /// The simproc attribute's `erase` (`attribute [-simp]`, `true`) and its `addCore` (`false`) of each simproc, in
    /// order: the erased simprocs are those whose last change erased them (`Scope::erased_simprocs`).
    pub simproc_erasures: LocalEntries<(Name, bool)>,
    /// The innermost scope that delimits local simp entries.
    pub simp_depth: usize,
    pub(crate) red_scope: LocalEntries<crate::info::RedScopeEvent>,
    /// The module's `local` native macros (`syntax_cmds::native_macro`), by declaration order.
    pub local_macros: LocalEntries<(u64, std::sync::Arc<syntax_cmds::native_macro::NativeMacro>)>,
    /// Default body exposure from an enclosing `@[expose] section`.
    pub expose: bool,
    /// An enclosing `meta section` (Lean's `Scope.isMeta`).
    pub meta: bool,
    /// An enclosing `noncomputable section` (Lean's `Scope.isNoncomputable`).
    pub noncomputable: bool,
    /// An enclosing `public section` (Lean's `Scope.isPublic`): in a `module` file, its declarations are public.
    pub public: bool,
    /// The `variable` binders as Lean keeps them (`Scope.varDecls`, after `replaceBinderAnnotation`).
    pub var_decls: Vec<Syntax>,
    /// One unique name per identifier of `var_decls` (`Scope.varUIds`).
    pub var_uids: Vec<Name>,
    /// The `variable`s in scope, from `var_decls` and `var_uids`.
    pub vars: Vec<decl::Var>,
    /// The `set_option`s in force, in order, over the project's options (Lean's `Scope.opts`).
    pub options: lean_meta::ScopeOptions,
}

/// The pending synthetic metavariables, oldest first, and their kinds: persistent, so that saving
/// the elaboration state is cheap (Lean's `pendingMVars` and `syntheticMVars`).
/// The file build's parser state while a command runs (`Elab::parser_frontend`). It is given the elaborator, whose
/// parser view it refreshes.
pub trait ParserFrontend<C: crate::core::Core> {
    /// Apply `effects` to the parser state at once, returning every expanded `(entry, scope)` registered.
    fn apply(&mut self, e: &mut Elab<C>, effects: Vec<command::ParserEffect>) -> Result<Vec<(crate::parse::state::Entry, crate::parse::module::Kind)>, String>;
    /// Apply the parser registrations and scopes of the selected environment.
    fn select_layers(&mut self, e: &mut Elab<C>, visibility: &dyn Fn(RecordLayer) -> Option<bool>) -> Result<(), String>;
    /// Recover the concrete frontend after the command finishes.
    fn into_any(self: Box<Self>) -> Box<dyn std::any::Any>;
}

/// The local attribute entries of a scope (Lean's local entries of scoped environment extensions).
#[derive(Default)]
pub struct LocalAttrs {
    instances: LocalEntries<crate::info::InstanceScopeEvent>,
    simproc_erasures: LocalEntries<(Name, bool)>,
    red: LocalEntries<crate::info::RedScopeEvent>,
    ext: LocalEntries<crate::info::ExtEntry>,
    ext_erasures: LocalEntries<(Name, bool)>,
}

/// Definitions `compileDecls` compiles once the command has added them, with what it reports of their errors, at the
/// reference Lean compiles them at (a definition's `preDef.ref`), which its messages take their position from. A
/// realization's (`realizeConst`'s) compiles in the environment of the constant it was realized for.
/// Auxiliary declarations, their registrations and compilation queue entries drained by `commit_command_aux`.
#[derive(Clone)]
pub(super) struct CommandAuxCommit {
    pub(super) mark: usize,
    pub(super) aux_decls: Vec<decl::AuxDecl>,
    /// The auxiliary registrations (matchers, sparse `casesOn`s, reducibility) the commit's `commit_aux_info` took,
    /// each at its position: a rollback takes them back with the declarations.
    pub(super) aux_registrations: Vec<(usize, AuxRegistration)>,
    pub(super) compile_queue: Vec<(usize, CompileGroup)>,
    pub(super) inline_marks: Vec<(usize, (Name, u8, bool))>,
    pub(super) implemented_by: Vec<(usize, (Name, Name))>,
}

#[derive(Clone)]
pub(super) struct CompileGroup {
    names: Vec<Name>,
    errors: CompileErrors,
    reference: Syntax,
    realized_for: Option<Name>,
}

/// Compiler diagnostics for a declaration group. The variants match `Leap.CompileErrors`.
#[derive(Clone, Copy, Debug)]
#[repr(u8)]
enum CompileErrors {
    Report,
    Ignore,
    MetaOnly,
}

impl Scope {
    pub(crate) fn sync<C: crate::core::Core>(&self, m: &mut C) {
        m.set_instance_scope(self.instance_scope.shared());
        m.set_unification_hint_scope(self.unification_hint_scope.shared());
        m.set_reducibility_scope(self.red_scope.shared());
    }

    /// Activate namespace `ns`, in environment layer `layer`.
    fn open_namespace(&mut self, ns: Name, info: &crate::info::Info, layer: RecordLayer) {
        let action = crate::info::UnificationHintAction::Open(ns);
        self.unification_hint_scope.push(crate::info::UnificationHintScope { after: info.unification_hints.entries.len(), action }, layer);
        self.instance_event(info, crate::info::InstanceScopeAction::Open(ns), layer);
        if !self.active.contains(&ns) {
            self.red_scope.push(crate::info::RedScopeEvent {
                after: info.red.extra_len(), change: crate::info::RedScopeChange::Open(ns),
            }, layer);
        }
        self.active.push(ns, layer);
    }

    /// An operation on the active instances, after the instances registered so far, in environment layer `layer`.
    fn instance_event(&mut self, info: &crate::info::Info, action: crate::info::InstanceScopeAction, layer: RecordLayer) {
        self.instance_scope.push(crate::info::InstanceScopeEvent { after: info.instance_record_count(), action }, layer);
    }

    /// The simprocs erased in this scope.
    pub fn erased_simprocs(&self) -> impl Iterator<Item = Name> + '_ {
        let changes = &self.simproc_erasures;
        changes.iter().enumerate().filter(|&(i, &(n, erased))| erased && !changes[i + 1..].iter().any(|c| c.0 == n)).map(|(_, c)| c.0)
    }

    /// Whether the last change of `n` in `ext_erasures` erased it.
    pub fn ext_erased(&self, n: Name) -> bool {
        self.ext_erasures.iter().rev().find(|c| c.0 == n).is_some_and(|c| c.1)
    }

    fn local_attrs_len(&self) -> [usize; 5] {
        [self.instance_scope.mark(), self.simproc_erasures.mark(), self.red_scope.mark(), self.local_ext.mark(), self.ext_erasures.mark()]
    }
    /// The local attribute entries added since the lengths `local_attrs_len` gave.
    fn local_attrs_since(&self, [a, b, c, d, e]: [usize; 5]) -> LocalAttrs {
        LocalAttrs {
            instances: self.instance_scope.since(a)
                .filtered(|event| matches!(event.action, crate::info::InstanceScopeAction::Local(..) | crate::info::InstanceScopeAction::Erase(_))),
            simproc_erasures: self.simproc_erasures.since(b),
            red: self.red_scope.since(c).filtered(|event| matches!(event.change, crate::info::RedScopeChange::Local(..))),
            ext: self.local_ext.since(d),
            ext_erasures: self.ext_erasures.since(e),
        }
    }
    fn add_local_attrs(&mut self, l: LocalAttrs) {
        self.instance_scope.append(&l.instances);
        self.simproc_erasures.append(&l.simproc_erasures);
        self.red_scope.append(&l.red);
        self.local_ext.append(&l.ext);
        self.ext_erasures.append(&l.ext_erasures);
    }

    /// The local entries of `other`, a scope at the same depth.
    pub(crate) fn take_local_entries(&mut self, other: &Scope) {
        self.active.clone_from(&other.active);
        self.unification_hint_scope.clone_from(&other.unification_hint_scope);
        self.instance_scope.clone_from(&other.instance_scope);
        self.simproc_erasures.clone_from(&other.simproc_erasures);
        self.red_scope.clone_from(&other.red_scope);
        self.local_ext.clone_from(&other.local_ext);
        self.ext_erasures.clone_from(&other.ext_erasures);
        self.local_macros.clone_from(&other.local_macros);
    }

    /// Project the scoped entries of the selected environment.
    fn select_layers(&mut self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) {
        self.active.select_layers(visibility);
        self.unification_hint_scope.select_layers(visibility);
        self.instance_scope.select_layers(visibility);
        self.simproc_erasures.select_layers(visibility);
        self.red_scope.select_layers(visibility);
        self.local_ext.select_layers(visibility);
        self.ext_erasures.select_layers(visibility);
        self.local_macros.select_layers(visibility);
    }

    /// Keep the entries of the environment the command leaves.
    fn settle_layers(&mut self) {
        self.active.settle_layers();
        self.unification_hint_scope.settle_layers();
        self.instance_scope.settle_layers();
        self.simproc_erasures.settle_layers();
        self.red_scope.settle_layers();
        self.local_ext.settle_layers();
        self.ext_erasures.settle_layers();
        self.local_macros.settle_layers();
    }
}

pub type Pending = im::Vector<u32>;
pub type PersistentMap<K, V> = im::HashMap<K, V, rustc_hash::FxBuildHasher>;
pub type PersistentSet<K> = im::HashSet<K, rustc_hash::FxBuildHasher>;
pub type Synth = im::HashMap<u32, SynthKind, std::hash::BuildHasherDefault<rustc_hash::FxHasher>>;
/// The reference each synthetic metavariable was registered at (`SyntheticMVarDecl.stx`).
pub type SynthRefs = im::HashMap<u32, Syntax, std::hash::BuildHasherDefault<rustc_hash::FxHasher>>;

#[derive(Clone, Debug)]
pub enum SynthKind {
    TypeClass { note: Option<crate::meta::InstanceNote> },
    /// `.coe header? expectedType e f? mkErrorMsg?`: the error header (empty for none), the application whose argument
    /// `e` is (for "Application type mismatch"), and `calc`'s message for its endpoints.
    Coe { e: Expr, expected: Expr, header: String, f: Option<Expr>, calc: Option<calc::Endpoints> },
    /// A postponed term, resumed in its metavariable's local context (`resumePostponed`'s `mvarId.withContext`).
    Postponed { stx: Syntax, context: std::sync::Arc<SavedTermContext> },
    /// A tactic's saved term reader and the conditions under which it is ready to run, in its metavariable's local
    /// context (`runTactic`'s `mvarId.withContext`).
    Tactic { stx: Syntax, context: std::sync::Arc<SavedTermContext>, kind: tactic::TacticKind, delay_on_mvars: bool },
}

/// The lexical context of a term or tactic resumed by synthetic metavariable synthesis.
#[derive(Debug)]
pub struct SavedTermContext {
    err_to_sorry: bool,
    opens: std::sync::Arc<Vec<OpenDecl>>,
    scope_options: lean_meta::ScopeOptions,
    inherited_options: lean_meta::SavedOptions,
    reader: lean_meta::TermReader,
    options: crate::meta::Opts,
    decl_name: Name,
    level_names: Vec<Name>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Postpone {
    Yes,
    No,
    Partial,
}

/// `useImplicitLambda`'s outcome, with the elaborated lambda when it applied.
enum ImplicitLambda {
    No,
    Done(Expr),
    Postpone,
}

/// The context an attribute is applied in: whether it is a declaration's own (its name generator, else the
/// command's) and whether elaboration exports, which an attribute Lean applies after compilation runs in again.
#[derive(Clone)]
pub struct AttrCtx {
    pub decl_attrs: bool,
    pub check_deprecated: bool,
    pub aux_name_base: Name,
    pub aux_name_idx: usize,
    pub aux_name_parents: Vec<usize>,
    /// The namespace and the namespaces whose scoped entries were active where the attribute was applied: a
    /// declaration `A.b` applies its attributes inside namespace `A` (`expandNamespacedDeclaration`), also those
    /// that run after compilation, at the end of the command.
    pub ns: Name,
    pub active: LocalEntries<Name>,
}

enum AfterCompilation {
    Attribute(Name, Syntax, AttrCtx),
    ParserEntries(Vec<(crate::parse::state::Entry, crate::parse::module::Kind)>),
    DeclarationRange(Name, Syntax, Syntax),
}

/// Per-command pending work isolated across nested `elab_command` / `elab_nested_declaration` calls.
struct SavedCommandWork {
    compile_queue: Vec<CompileGroup>,
    after_compile: Vec<AfterCompilation>,
    after_compile_ranges: smallvec::SmallVec<[(Name, Syntax); 1]>,
    decl_quotation: Option<hygiene::HandlerQuotation>,
    class_def_checks: Vec<(Name, Syntax)>,
    inline_marks: Vec<(Name, u8, bool)>,
    implemented_by: Vec<(Name, Name)>,
    decl_doc_lctx: Option<(crate::meta::Ctx, u64)>,
}

/// A staged auxiliary registration. When its layer is suspended, the registration's value stays with the
/// layer until its environment is selected again.
#[derive(Clone)]
pub(super) struct AuxRegistration {
    layer: RecordLayer,
    restore: decl::AuxRestore,
    suspended: Option<decl::AuxRestore>,
}

/// The module's declarations marked `meta` (Lean's `markMeta`), with an insertion log so environment
/// checkpoints (`save_env`/`restore_env`/`env_forward`/`replay_env`, `with_discarded_environment`) can
/// roll back and replay marks in sync with `effects.entries`.
#[derive(Default, Clone)]
pub struct MarkedMeta {
    set: PersistentSet<Name>,
    log: im::Vector<Name>,
}

impl MarkedMeta {
    pub fn insert(&mut self, n: Name) -> bool {
        if self.set.insert(n).is_none() {
            self.log.push_back(n);
            true
        } else {
            false
        }
    }

    pub fn contains(&self, n: &Name) -> bool {
        self.set.contains(n)
    }

    pub fn len(&self) -> usize {
        self.log.len()
    }

    pub fn clear(&mut self) {
        self.set.clear();
        self.log.clear();
    }

    pub fn truncate(&mut self, len: usize) {
        let keep = len.min(self.log.len());
        let tail = self.log.split_off(keep);
        for n in tail {
            self.set.remove(&n);
        }
    }

    pub fn since(&self, len: usize) -> Vec<Name> {
        if len >= self.log.len() {
            return Vec::new();
        }
        self.log.clone().split_off(len).into_iter().collect()
    }

    pub fn extend(&mut self, names: &[Name]) {
        for &n in names {
            self.insert(n);
        }
    }
}

#[derive(Clone, Default)]
pub(crate) struct TaskLog {
    /// Top-level `messages.snapshot_tasks.len()` when this native snapshot task started.
    pub(crate) lean_before: usize,
    pub(crate) log: log::MessageLog,
}

#[derive(Clone)]
pub(super) struct DeclKernelPos {
    pub(super) async_check: bool,
    pub(super) task_logs_at: usize,
    /// Unique marker ID placed in the live `snapshotTasks` array at `addDecl` time when `async_check` is true.
    pub(super) marker_id: Option<u64>,
    pub(super) msg_pos: usize,
    pub(super) seq: u64,
    /// Raw `MessageLog` at `addDecl` time for an async check that did not already emit a `warnIfUsesSorry`
    /// snapshot task (`AddDecl.lean:183`, `CoreM.lean:789`), marked reported only if the kernel refuses.
    pub(super) inherited_log: Option<lean_meta::LeanMessageLog>,
}

pub(in crate::elab) struct LiveAddDecl {
    pub(in crate::elab) async_check: bool,
    pub(in crate::elab) marker_id: Option<u64>,
    pub(in crate::elab) inherited_log: Option<lean_meta::LeanMessageLog>,
}

pub struct Elab<C: Core> {
    /// The lifetime of native term and local-context indices, advanced by `reset`.
    reset_generation: u64,
    pub m: C,
    reference: Syntax,
    messages: log::MessageLog,
    /// The taking apart of proofs into independent parts, when asked for.
    pub sub_proofs: Option<Box<sub_proof::SubProofs>>,
    /// The proof states kept from one elaboration to the next, when asked for.
    pub steps: Option<Box<steps::Steps<C>>>,
    /// What is recorded of a declaration for an editor, when asked for.
    pub display: Option<Box<display_info::Recorder>>,
    /// The messages of the last command, with their places.
    pub said: Vec<crate::editor::Said>,
    /// The message logs of the command's snapshot tasks (`Core.logSnapshotTask`), used only when the
    /// Lean meta runtime is unloaded (otherwise native tasks append directly to `messages.snapshot_tasks`).
    task_logs: Vec<TaskLog>,
    /// Whether any native snapshot task in the current command logged an unreported error or `sorry`.
    task_had_err_or_sorry: bool,
    /// Nesting depth of active `in_task_log_of` scopes.
    task_log_depth: u32,
    /// Offset of the current `with_core_messages` scope inside the enclosing command's messages
    /// (`Command.liftCoreM` / `liftTermElabM` isolates `Core.State.messages` per declaration).
    core_msg_base: usize,
    /// Declarations for which `warn_if_declaration_uses_sorry` already emitted a marked snapshot task
    /// carrying the Core-local marked message log and `sorry` warning, keyed to its marker ID so
    /// `note_decl_kernel` reuses that exact task (`AddDecl.lean:181-198`).
    sorry_marker_decls: rustc_hash::FxHashMap<Name, u64>,
    /// Core's resolved `Elab.async` flag, marker ID pushed to `Core.State.snapshotTasks`, and inherited message log
    /// while inside `Lean.addDeclCore`, where `message_scope` is unset.
    pub(in crate::elab) live_add_decl: Option<LiveAddDecl>,
    /// The `elab_command`s running, which report the task logs started inside them.
    commands_running: usize,
    /// Whether the file command leaves its task logs for the frontend to report after its linters, which may run
    /// before its snapshot tasks are done (`runLintersAsync` without `Elab.async`).
    pub(crate) defer_task_logs: bool,
    pending_diagnostics: lean_meta::Captures,
    traces: lean_meta::traces::Traces,
    /// The traces before the innermost open trace node's: those of its body come after (Lean's `withTraceNode`
    /// runs its body on traces of its own).
    trace_floor: usize,
    module_messages: log::ModuleMessages,
    /// Where each declaration the module added was added (`addDecl`'s reference), for the kernel's later refusal.
    decl_refs: rustc_hash::FxHashMap<Name, Syntax>,
    /// Where `addDecl` added each declaration in the current command, for its kernel check (Lean's `addDecl` task
    /// under `Elab.async`).
    decl_kernel: rustc_hash::FxHashMap<Name, DeclKernelPos>,
    decl_kernel_seq: u64,
    /// The declarations added while elaboration errors were suppressed (after a parse error), whose kernel refusal
    /// Lean's `addDecl` logs into the suppressed log.
    suppressed_decls: rustc_hash::FxHashSet<Name>,
    pub k: Kinds,
    pub scope: Scope,
    /// Command-line options used to import the environment.
    pub project_options: Vec<(String, String)>,
    /// The position where the top-level command being elaborated begins (`Command.Context.cmdPos`, `doElab`'s
    /// `beginPos`): its first token's, the whitespace before it being the previous command's trailing whitespace.
    pub command_pos: u32,
    /// The number of top-level commands of the file entered so far (the end of input counts as one).
    pub top_level_commands: usize,
    /// Whether the top-level command is the end of input.
    pub end_of_input: bool,
    /// The namespaces this file's `namespace` and `section` commands registered.
    pub file_namespaces: PersistentSet<Name>,
    /// The namespaces the current command registered that importers do not know yet.
    pub new_namespaces: Vec<Name>,
    /// The elaboration data records the current command made, for importers (`TermElab.lean meta`'s kinds).
    pub new_entries: command::Entries,
    /// Whether commands come from a file being built (`new_file`), rather than a corpus preamble's replay, whose
    /// effects are already in the snapshot.
    pub in_file: bool,
    /// The short name of the declaration being elaborated (Lean's `shortDeclName`), for recursive calls.
    pub decl_short: Name,
    /// Lean's `auxDeclToFullName`: the locals standing for definitions being defined, with their full names.
    pub aux_rec_decls: std::sync::Arc<Vec<(u32, Name)>>,
    /// Equation generation locally disables tactic hygiene for its binder names.
    suppress_tactic_hygiene: bool,
    /// The index of the command's declaration name generator (`auxDeclNGen` outside declarations, prefix
    /// `_private.M.0`), which carries over from command to command.
    pub command_aux_name_idx: usize,
    /// The enclosing scopes, outermost first.
    pub scopes: Vec<command::OuterScope>,
    /// Monotonic identifier for newly created enclosing scopes (`OuterScope::id`).
    pub next_scope_id: u64,
    /// Changes whenever `scopes` does (a scope pushed or popped, Lean's scopes taken up).
    pub scope_generation: u64,
    /// The scopes open in the parser view: `scopes`' depth, except while Lean code elaborates commands on scopes of
    /// its own (`liftCommandElabM`'s), which the file's parser does not see.
    pub parser_scopes: usize,
    /// The effects of the commands since `take_effects`.
    pub effects: command::CommandEffects,
    /// Records committed by earlier commands of this module, in publication order.
    pub(crate) module_records: Vec<crate::record::Record>,
    /// The realizations a restore of the environment took back and no request realized again since: the restored
    /// environment lacks them, so the next request realizes them again (Lean's realization context hands back their
    /// constants and the environment takes them anew).
    pub(in crate::elab) dropped_realized: PersistentSet<Name>,
    /// The current macro scope supplied to quotations, set by command, term, do element and tactic entry.
    pub command_scope: u64,
    /// The macro scope a deriving handler's quotations take: a `withFreshMacroScope`'s, the command's outside one.
    pub(super) deriving_quot_scope: Option<u64>,
    /// The parser state the current command was parsed in, for syntax commands and quotations.
    pub parser_view: Option<syntax_cmds::elab_host::ParserView>,
    /// The source of the file being elaborated (Lean's `FileMap` text), which positions in commands refer to.
    pub file_text: std::sync::Arc<str>,
    pub file_lines: Vec<u32>,
    /// The deriving clause class a deriving handler runs for: the reference of the commands it makes.
    pub(crate) deriving_ref: Syntax,
    /// The declaration ranges of the definitions the running syntax command makes.
    pub(crate) syntax_ranges: syntax_cmds::elab_host::SyntaxRanges,
    /// The file build's parser frontend for the running command (a command Lean code has the engine elaborate
    /// changes the parser state as it returns, as `elabCommand` does).
    pub parser_frontend: Option<Box<dyn ParserFrontend<C>>>,
    /// Lean's `sectionFVars`: the section variables' unique names (`varUIds`) with their locals in the declaration.
    pub section_fvars: Vec<(Name, Expr)>,
    /// The section-variable local context (paired with `reset_generation`) captured before `addDecl`, for Verso
    /// docstrings (`addPreDefDocs docCtx`).
    pub(super) decl_doc_lctx: Option<(crate::meta::Ctx, u64)>,
    /// Lean's `letRecsToLift`: the `let rec` blocks registered, in registration order.
    pub let_recs_to_lift: Vec<Vec<let_rec::LetRecToLift>>,
    /// Lean's `defHeightOverrideExt`: the heights `getMaxHeight` takes for the structural `_f` helpers, abbreviations.
    pub height_overrides: rustc_hash::FxHashMap<Name, u32>,
    /// The height of the declaration being elaborated once its definition is made, before the command adds it.
    pub target_height: Option<(Name, u32)>,
    pub pending: Pending,
    level_errors: level_errors::LevelErrors,
    pub synth: Synth,
    pub synth_refs: SynthRefs,
    /// Universe names usable in the declaration, in order.
    /// Universe names of the declaration, oldest first (Lean keeps them newest first).
    pub level_names: Vec<Name>,
    /// Lean's `scopeLevelNames` of the declaration: its universe names before its own `.{…}`, the scope's and those
    /// its section variables bound.
    pub scope_level_names: Vec<Name>,
    /// Parameters made from level metavariables of the final declaration.
    pub extra_level_names: Vec<Name>,
    pub next_param_idx: u32,
    mvar_errors: mvar_errors::MVarErrors,
    pub may_postpone: bool,
    pub(super) err_to_sorry: bool,
    pub(super) check_deprecated: bool,
    /// `deprecatedSyntaxExt` of the module's environment: each deprecated syntax kind with its deprecation text, read
    /// at the first syntax step after the module begins and after each `deprecated_syntax` command.
    pub(super) deprecated_syntax: Option<rustc_hash::FxHashMap<Name, Option<std::sync::Arc<str>>>>,
    pub(super) tactic_recover: bool,
    /// The ambient Meta context of the tactic runner. Individual tactics can enter a goal's context.
    tactic_lctx: Option<crate::meta::Ctx>,
    /// Elaborate recursor applications using the expected motive (Lean's `heedElabAsElim`).
    pub heed_elab_as_elim: bool,
    /// Global simp lemmas, with the arguments left out, whose left side did not unify with a metavariable-free
    /// term in this declaration: unification at reducible transparency fails again on the same term.
    pub simp_unify_failed: rustc_hash::FxHashSet<(Name, u32, Expr)>,
    /// The version of the reducibility statuses `simp_unify_failed` and `simp_param_deps` hold results for.
    pub simp_red: u64,
    /// Simp's parameter information of metavariable-free functions, by function, number of arguments and
    /// transparency (as Lean's `getFunInfo` cache).
    pub simp_param_deps: rustc_hash::FxHashMap<(Expr, usize, crate::meta::Transparency), std::sync::Arc<Vec<simp::ParamDeps>>>,
    /// Whether the last simp theorem tried failed at unifying its left side.
    pub simp_last_unify_failed: bool,
    /// The simp theorems a constant gives (by constant and direction), with their keys, shared across
    /// declarations under the record of what the declaration that made them looked up (see `Core::shared_end`).
    pub simp_const_thms: rustc_hash::FxHashMap<(Name, bool), (std::sync::Arc<Vec<simp::ConstThm>>, crate::meta::Found)>,
    /// The simp theorems of constants this declaration made that cannot be shared with later ones (they read the
    /// hidden target or an auxiliary declaration of its own).
    pub simp_const_thms_decl: rustc_hash::FxHashMap<(Name, bool), std::sync::Arc<Vec<simp::ConstThm>>>,
    /// Local theorem indexes made of lists of declarations (`add_local_thms`).
    pub simp_local_blocks: rustc_hash::FxHashMap<Vec<(Name, bool, bool, u32)>, simp::LocalBlock>,
    /// The constants Lean has not enabled realizations for (`enableRealizationsForConst`) when it applies an
    /// attribute this elaborator runs as a command of its own after the one that makes it, by the declaration the
    /// attribute applies to: an inductive command's constants while its `sizeOf_spec` theorems get `grind =`.
    pub realizations_off: rustc_hash::FxHashMap<Name, std::sync::Arc<Vec<Name>>>,
    /// Owners without a realization context in any active declaration-attribute frame.
    realization_barriers: Vec<std::sync::Arc<Vec<Name>>>,
    /// Whether the synthesis step runs tactic blocks.
    run_tactics: bool,
    pub trace_simp: bool,
    /// The native simproc the dispatcher last found enabled, which a step it returns is recorded as.
    pub(super) simproc_fired: std::cell::RefCell<Option<String>>,
    /// omega's rendered head constant names, for this declaration.
    pub omega_heads: rustc_hash::FxHashMap<Name, std::sync::Arc<str>>,
    pub trace_omega: bool,
    pub module: Name,
    /// Errors raised while resuming postponed problems with `postponeOnError` off.
    pub errors: Vec<String>,
    pub trace: bool,
    pub depth: usize,
    /// Nesting of the native combinators that drop a failure's message (`first`'s alternatives before the last,
    /// `try`, `any_goals`, termination-proof probes): an unsolved-goals failure under them skips rendering its goals,
    /// as Lean's lazy message data would.
    pub discarding_errors: u32,
    /// Terms embedded in syntax by `leap.exprStx` nodes.
    pub expr_stx: Vec<Expr>,
    /// The info trees of the command being elaborated.
    pub info: info_tree::State,
    /// How many Lean callers have the native elaborator elaborate a command (`elabCommand`), which read its info
    /// trees: without one, no code reads a declaration's trees once it ends.
    pub info_readers: u32,
    /// The elaborators `elabToSyntax%` nodes stand for (Lean's `fixedTermElabs`).
    fixed_elabs: Vec<do_elab::FixedElab<C>>,
    fixed_elab_base: usize,
    do_actions: Vec<do_elab::DoAction<C>>,
    do_action_base: usize,
    term_reader: lean_meta::TermReader,
    /// Inside `withAutoBoundImplicit` with `autoImplicit` on: the implicit locals bound so far.
    pub auto_bound: Option<Vec<Expr>>,
    /// Identifiers excluded by enclosing auto-implicit contexts.
    pub auto_bound_forbidden: Vec<Name>,
    /// The auxiliary declarations the current declaration's elaboration added, in order.
    pub aux_decls: ModuleList<decl::AuxDecl>,
    /// Entries drained by `commit_command_aux` while a Lean command runs, so `restore_env` / `env_forward` can undo
    /// or replay commits that happened inside a speculative checkpoint.
    pub(super) command_aux_commits: Vec<CommandAuxCommit>,
    /// Declaration groups and their compiler diagnostic policies, in elaboration order.
    compile_queue: Vec<CompileGroup>,
    /// `afterCompilation` attributes and the syntax declaration ranges that follow them.
    after_compile: Vec<AfterCompilation>,
    /// Definition ranges to publish after the declaration's compilation and attributes.
    after_compile_ranges: smallvec::SmallVec<[(Name, Syntax); 1]>,
    /// The quotation context of the command's last declaration as it ended (`withInitQuotContext`'s), in which its
    /// compilation and `afterCompilation` attributes run.
    decl_quotation: Option<hygiene::HandlerQuotation>,
    /// The scopes the declaring command's quotations took when its syntax was made, which the declaration's quotation
    /// context takes on entry (`with_declaration_syntax`).
    quotation_scopes: usize,
    /// Declarations whose class reducibility is checked after compilation-time attributes.
    class_def_checks: Vec<(Name, Syntax)>,
    /// The options each of the module's declarations was made under, native and Lean's: its realizations run under
    /// them, as Lean's realization context keeps the options `enableRealizationsForConst` saw.
    declaration_options: PersistentMap<Name, (crate::meta::Opts, lean_meta::ScopeOptions)>,
    /// The declarations given an inline attribute (the kind as `InlineAttributeKind` numbers them), set before the
    /// command's definitions are compiled: by an attribute application (`true`) or Lean's `setInlineAttribute`.
    pub inline_marks: Vec<(Name, u8, bool)>,
    /// The declarations the command gave `@[extern]` (Lean's `isExtern`).
    pub extern_decls: PersistentSet<Name>,
    /// The declarations Lean's elaboration gives an implementation (`setImplementedBy`), set before the command's
    /// definitions are compiled.
    pub implemented_by: Vec<(Name, Name)>,
    /// The module's declarations marked `meta` (Lean's `markMeta`).
    pub marked_meta: MarkedMeta,
    /// The `extraModUses` entries `recordExtraModUseFromDecl` makes, by module, declaration, `isMeta` and the exporting
    /// view: they depend on the module's imports only.
    /// `isBuiltinSimproc`'s answers: Lean's builtin simproc declarations, fixed once its initializers ran.
    pub builtin_simprocs: rustc_hash::FxHashMap<Name, bool>,
    /// The extensions of `norm_num` in force where it last ran, and the instance paths its terms are made with.
    pub(in crate::elab) norm_nums: [Option<std::sync::Arc<norm_num::NormNums>>; 2],
    /// The tables of `Elab::lib_table`, by the extension.
    pub(in crate::elab) lib_tables: rustc_hash::FxHashMap<Name, std::sync::Arc<norm_num::LibTable>>,
    /// The rule sets of `aesop`, by the entries that make them.
    pub(in crate::elab) aesop_sets: aesop::RuleSets,
    /// The keys `fun_prop` finds a theorem by, on a morphism or from one property to another.
    pub(in crate::elab) fun_prop_keys: rustc_hash::FxHashMap<Name, std::sync::Arc<Vec<Vec<fun_prop::RKey>>>>,
    pub(in crate::elab) inst_paths: rustc_hash::FxHashMap<(&'static str, &'static str), std::sync::Arc<[Name]>>,
    /// The simproc tables made so far, by the entries of the environment they are made of (`simp_procs`).
    pub(in crate::elab) simproc_tables: rustc_hash::FxHashMap<u64, (std::sync::Arc<Vec<lean_meta::LeanSimproc>>, crate::meta::discr::Trie, crate::meta::discr::Trie)>,
    pub extra_mod_uses_of: rustc_hash::FxHashMap<(Name, Name, bool, bool), std::sync::Arc<[(Name, bool, bool)]>>,
    /// The handler declarations `expandEval` records for a tactic kind the native elaborator takes, by module, kind,
    /// the active namespaces' hash and whether a tactic (`lean_tactic_handler`).
    pub lean_handlers: rustc_hash::FxHashMap<(Name, Name, u64, bool), Option<(Name, bool)>>,
    /// Set by `eval_native_tactic` when the native elaborator has no handler of the tactic's kind.
    pub native_tactic_unhandled: bool,
    /// The macros of a kind that apply, by module, kind and the active namespaces' hash (`macro_candidates`).
    pub macro_candidates_of: rustc_hash::FxHashMap<(Name, Name, u64), std::sync::Arc<[(u32, bool, Name)]>>,
    /// The entries their matcher, sparse-case and reducibility registrations replaced, restored at `reset`.
    aux_restore: Vec<AuxRegistration>,
    /// The matchers and sparse `casesOn`s the module made before the current declaration (Lean's module-local
    /// `matcherExt` and `sparseCasesOnCacheExt`), from the corpus line.
    pub module_matchers: ModuleList<matcher::ModuleMatcher>,
    module_marks: ModuleMarks,
    /// The equation theorems registered for their definitions by `getEqnsFor?` in the module's environment, each
    /// with its definition (Lean's `eqnsExt` `mapInv`, not exported).
    pub(in crate::elab) eqn_thm_owner: im::HashMap<Name, Name>,
    /// The module's global and scoped (with their namespace) native macros, by declaration order.
    pub(in crate::elab) module_macros: LocalEntries<(u64, Option<Name>, std::sync::Arc<syntax_cmds::native_macro::NativeMacro>)>,
    /// The declaration order of the module's native macros.
    pub(in crate::elab) macro_seq: u64,
    /// The auxiliary lemmas the module made before the current declaration (Lean's module-local `auxLemmasExt`),
    /// from the corpus line, then the current declaration's.
    pub module_aux_lemmas: ModuleList<AuxLemma>,
    /// Whether the file erased an attribute whose set the native tactics still see: Lean's tactics may now do less.
    attr_erased: bool,
    /// The states of `grind`'s attributes that runs started from, by what they are made of.
    grind_bases: rustc_hash::FxHashMap<u64, grind::store::Base>,
    /// The structural and well-founded recursive definitions the file made (Lean's `Structural.eqnInfoExt` and
    /// `WF.eqnInfoExt`), under each function of their clique.
    pub(in crate::elab) rec_eqn_infos: rustc_hash::FxHashMap<Name, std::sync::Arc<predef::fun_ind::RecEqnInfo>>,
    /// The fresh names Lean's `mkAppM` would have drawn in the engine's application builder (`app_builder.rs`).
    pub(crate) app_builder_fresh: u64,
    /// The fixpoint information of the functions defined by `partial_fixpoint` and its lattice variants
    /// (`PartialFixpoint.eqnInfoExt`).
    pub(in crate::elab) pf_eqn_infos: rustc_hash::FxHashMap<Name, std::sync::Arc<predef::partial_fixpoint::EqnInfo>>,
    /// The argument correspondences of native functional principles.
    pub(in crate::elab) fun_ind_infos: rustc_hash::FxHashMap<Name, predef::fun_ind::FunIndInfo>,
    /// The declaration being elaborated, which auxiliary declarations are named after (Lean's `declName?`).
    pub decl_name: Name,
    /// The declaration auxiliary declarations are named after (Lean's `declName?` and the name generator's prefix,
    /// set by `withDeclName`/`withDeclNameForAuxNaming` while a helper's parts elaborate).
    pub aux_name_base: Name,
    /// The next index of Lean's declaration name generator for `aux_name_base` (`DeclNameGenerator.idx`).
    pub aux_name_idx: usize,
    /// The declaration name generator's branch indices (Lean's `parentIdxs`), outermost first.
    pub aux_name_parents: Vec<usize>,
    /// Whether the attributes applied are the declaration's own, applied in its elaboration (Lean's
    /// `applyAttributesAt` under `withDeclName`): Lean code they run names its auxiliary declarations with the
    /// declaration's name generator.
    pub decl_attrs: bool,
    /// The constants added on a branch of their own (realizations, an asynchronous theorem and its
    /// auxiliaries), whose name prefixes do not become namespaces: the branch's namespace registrations are not kept.
    pub(in crate::elab) branch_decls: rustc_hash::FxHashSet<Name>,
    /// The module's realizations made on an asynchronous proof's branch only: a later declaration's branch lacks them,
    /// and its `realizeConst` realizes them again.
    pub(in crate::elab) async_realized: PersistentSet<Name>,
    /// Each realization an asynchronous proof made, in order, and how many of them the frontend linters of the commands
    /// before took (`lint_realized`).
    async_log: Vec<Name>,
    async_linted: usize,
    /// While a command's frontend linters run: the realizations its asynchronous proofs made. A linter runs Lean code
    /// in a tactic's `ContextInfo`, the proof's environment, which holds them: Lean's `realizeConst` finds them there.
    pub(in crate::elab) linter_realized: rustc_hash::FxHashSet<Name>,
    /// Realizations an asynchronous proof made that stay on its branch (not reserved names): the module's
    /// environment does not contain them, so map-declaration extensions export no entry of theirs.
    pub(in crate::elab) branch_only_realized: PersistentSet<Name>,
    /// The module's private realizations the public view finds through `allRealizations` only: `addDecl` leaves
    /// them out of the public `asyncConstsMap` collection.
    pub(in crate::elab) private_realizations: PersistentSet<Name>,
    /// The constants `addAndCompileUnsafe` added (`_unsafe_rec` cliques and `unsafe` definitions), which have no
    /// realization context.
    pub(in crate::elab) unsafe_cliques: rustc_hash::FxHashSet<Name>,
    equation_views: predef::EquationViews,
    /// The realizations on the current declaration's branch.
    pub(in crate::elab) branch_realized: rustc_hash::FxHashSet<Name>,
    /// Inside `realize_const` for an imported constant (`importRealizationCtx?.env`): module-local caches start empty
    /// at the floor and non-imported constants realized earlier in this module are not yet on this realization branch.
    pub(in crate::elab) in_imported_realization: bool,
    pub(in crate::elab) realization_local_consts: rustc_hash::FxHashSet<Name>,
    pub(in crate::elab) realization_matcher_skip: (usize, usize),
    pub(in crate::elab) realization_aux_lemma_skip: (usize, usize),
    pub(in crate::elab) realization_snap: rustc_hash::FxHashMap<Name, (usize, usize)>,
    /// The command's constants Lean code declared again after going back from the environment of their earlier
    /// constant (`supersede_hidden`).
    pub(in crate::elab) superseded: rustc_hash::FxHashSet<Name>,
    /// The asynchronous theorem the current declaration installed at its signature when its proof never reached
    /// `commitConst`, with its elaborated attributes, which the main branch still applies.
    pub(super) abandoned_theorem: Option<(Name, Vec<Syntax>)>,
    /// The module's declarations the kernel refused that Lean's environment keeps as their preliminary constants
    /// (`publish_refused`): the module's constant of each is `addAsAxiom`'s axiom.
    pub(crate) refused_consts: Vec<Name>,
    /// Realization marks changed since the declaration began, for restoring failed branches.
    pub(in crate::elab) realized_undo: Vec<RealizationUndo>,
    /// What each realization key made: `realizeConst`'s memoized result.
    pub(in crate::elab) realized_by: PersistentMap<Name, Realization>,
    /// The owners of the realizations running (`realizeConst`'s action), native and Lean code's, innermost last. A
    /// realization runs in the environment its owner's context holds ([`Elab::can_realize_for`]); its `extraModUses`
    /// and `indirectModUseExt` entries stay there, as `realizeConst` replays it into its caller without them
    /// (`extraModUses`' `replay?` keeps only the entries the caller has, `indirectModUseExt` has none).
    pub(in crate::elab) realizing: Vec<Name>,
    /// Whether Lean code's reads changed the record layers the frames selected since the last command's end
    /// (`lean_meta::layers::select_for_read`): the command's end selects the frames' again.
    pub(in crate::elab) read_selected: bool,
    /// Where the module's published constants stood when the proof of each theorem being elaborated on a branch of its
    /// own (`elabAsync`) began.
    pub(in crate::elab) proof_branch_starts: rustc_hash::FxHashMap<Name, usize>,
    /// The constants each theorem elaborated on a branch of its own added there, in the order the module has them,
    /// itself among them: the theorem's nested constants in Lean's `Environment.asyncConstsMap`.
    pub proof_branches: PersistentMap<Name, std::sync::Arc<[Name]>>,
    /// The constants of `realized_by`: the module's, whichever Lean environment branch realized them, as Lean
    /// memoizes a realization for every branch.
    pub(in crate::elab) realized_consts: PersistentSet<Name>,
    /// The module's constants with a realization context (`enableRealizationsForConst`), from where Lean's elaborators
    /// and Lean code give them one, each with its place in the order they got one: only these, and imported constants,
    /// have constants realized for them.
    pub(in crate::elab) realizations_enabled: PersistentMap<Name, usize>,
    pub(in crate::elab) realization_env_len: PersistentMap<Name, usize>,
    pub(in crate::elab) realizing_env_len: Vec<usize>,
    /// The module's entries of the realizations its environment does not hold: made on a branch Lean code left, they
    /// stay memoized and return to the module when a request replays them into its environment.
    pub(in crate::elab) held_realizations: rustc_hash::FxHashMap<Name, HeldRealization>,
    /// The constant each realized constant was realized for (`realizeConst`'s `forConst`), and the realized constants
    /// of each: a realization lives in the context of its constant, and leaves with it.
    pub(in crate::elab) realized_for: rustc_hash::FxHashMap<Name, Vec<(Option<usize>, RealizationOwner)>>,
    pub(in crate::elab) realization_owners_generation: u64,
    pub(in crate::elab) realizations_of: rustc_hash::FxHashMap<Name, Vec<Name>>,
    /// The constants of the realizations asked for since a Lean caller asked, made now or found made: Lean's
    /// `realizeConst` replays a memoized realization into the caller's environment.
    pub(in crate::elab) replayed: Vec<Name>,
    /// Elaboration is on an asynchronous proof or realization branch; escaped realizations use global lookup.
    pub async_branch: bool,
    /// An asynchronous theorem proof exports reserved realizations through their original constant info.
    pub async_proof: bool,
    /// The `extraModUses` entries only asynchronous proofs recorded, with the declarations whose proofs did: the
    /// extension's local state of the main branch, and of every other proof branch, does not have them, though the
    /// module exports them (`asyncMode := .sync`).
    pub(in crate::elab) proof_mod_uses: rustc_hash::FxHashMap<(Name, bool, bool), smallvec::SmallVec<[Name; 1]>>,
    /// The command's heartbeat budget's start while an asynchronous proof runs on a budget of its own, which the command
    /// does not count, as the proof's task counts its heartbeats on its own thread (`wrapAsyncAsSnapshot`).
    pub(crate) command_heartbeats: Option<u64>,
    /// Inside an `example`, whose environment changes Lean discards (`withoutModifyingEnv`).
    /// The caller's `zetaDelta` of the arithmetic simprocs' atom comparisons (`simp_arith`), outside `simp`'s own.
    pub(super) arith_atom_zeta: Option<(bool, rustc_hash::FxHashSet<u32>)>,
    pub in_example: bool,
    /// The revision of the record logs when the innermost command being elaborated began (a top-level command or one
    /// Lean code elaborates, each with the commands its deriving handlers elaborate next, or a realization's run): the
    /// environments its Lean code works in hold the records logged since then (`LeapMeta.addedRecords`).
    pub(crate) command_records: usize,
    /// Whether a command starts in the public scope: its caller's environment `isExporting` (a command Lean code
    /// elaborates under `withExporting`); a command of the file starts outside it.
    pub command_exporting: bool,
    /// Whether the declaration's module is a `module` file (Lean's `env.header.isModule`).
    pub module_file: bool,
    /// The matcher `mk_matcher` closed, added once its info is known.
    pending_matcher: Option<(decl::AuxDecl, Option<crate::info::Red>)>,
    /// Elaborating a `match` pattern (Lean's `inPattern`): holes and `?x` make fresh natural metavariables.
    pub in_pattern: bool,
    /// Lean's `holesAsSyntheticOpaque` (set by `refine'`): `_` outside patterns makes a synthetic opaque metavariable.
    pub holes_as_synthetic_opaque: bool,
    /// Lean's `ignoreTCFailures` (Lean code's `elabPattern`): a failed instance search leaves its metavariable.
    pub ignore_tc_failures: bool,
    pub save_rec_app_syntax: bool,
    /// Lean's `suppressElabErrors`: the command being elaborated has a parse error (it has `missing` syntax) and
    /// `showPartialSyntaxErrors` is unset; its elaboration errors are discarded.
    pub suppress_elab_errors: bool,
    /// The body of the declaration being elaborated when it is a `by` block (Lean's `DefViewElabHeader.tacSnap?`):
    /// its tactics run incrementally.
    pub incremental_by: Option<Syntax>,
    /// Lean's `Term.Context.tacSnap?` is set: the running tactic is reached from the declaration's body `by` block
    /// through incremental tactics only.
    pub tac_incremental: bool,
    /// Set by `elab_patterns` when a pattern's type mismatch can be repaired by matching on an index of its
    /// discriminant's type (Lean's `PatternElabException`): the pattern's position and the path to the index.
    pub(in crate::elab) pattern_refinement: Option<(usize, Vec<usize>)>,
    /// The instances of the run with `@[method_specs]`.
    pub(in crate::elab) method_specs: rustc_hash::FxHashMap<Name, method_specs::MethodSpecsAttr>,
}


impl<C: Core> Elab<C> {
    /// Allocate a globally unique monotonic kernel-check sequence/marker ID (unique across commands
    /// and escaped/replayed `IO.Ref` snapshot tasks).
    pub(in crate::elab) fn alloc_decl_kernel_seq(&mut self) -> u64 {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT_MARKER_ID: AtomicU64 = AtomicU64::new(1);
        NEXT_MARKER_ID.fetch_add(1, Ordering::Relaxed)
    }

    /// Whether the declaration `n` was added under `Elab.async`, its kernel check then a task of its own.
    pub(crate) fn declared_async(&self, n: Name) -> bool {
        self.decl_kernel.get(&n).map_or(self.m.opts().elab_async, |p| p.async_check)
    }

    /// The marker ID pushed into `snapshotTasks` when `n` was added asynchronously, if any.
    pub(super) fn declared_marker_id(&self, n: Name) -> Option<u64> {
        self.decl_kernel.get(&n).and_then(|p| p.marker_id)
    }

    /// The command's native task-log count and sequence number when `n` was added (non-LeanMeta fallback).
    pub(super) fn declared_task_logs_at(&self, n: Name) -> Option<(usize, u64)> {
        self.decl_kernel.get(&n).map(|p| (p.task_logs_at, p.seq))
    }

    /// The command's own message-log position and sequence number when `n` was added synchronously.
    pub(crate) fn declared_sync_pos(&self, n: Name) -> (usize, u64) {
        self.decl_kernel.get(&n).map_or((self.messages.len(), u64::MAX), |p| (p.msg_pos, p.seq))
    }

    /// The raw `MessageLog` captured at `addDecl` time for an async declaration's checking task, if any.
    pub(super) fn declared_inherited_log(&self, n: Name) -> Option<lean_meta::LeanMessageLog> {
        self.decl_kernel.get(&n).and_then(|p| p.inherited_log.clone())
    }

    /// Roll the auxiliary declarations, auxiliary lemmas and module matchers back to these lengths.
    pub(crate) fn truncate_module_lists(&mut self, aux_decls: usize, aux_lemmas: usize, matchers: usize) {
        self.aux_decls.truncate(aux_decls);
        self.module_aux_lemmas.truncate(aux_lemmas);
        self.module_matchers.truncate(matchers);
    }

    fn mark_task_entries(&self) -> TaskEntryMark {
        self.module_marks.mark([
            self.aux_decls.len(), self.module_aux_lemmas.len(), self.module_matchers.len(),
        ])
    }

    /// `withNewMCtxDepth`: nested assignments and postponed universe constraints are local
    /// to the computation. Returned terms must have their local metavariables instantiated.
    fn with_new_mctx_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let scope = self.m.enter_depth_scope();
        let r = f(self);
        self.m.exit_depth_scope(scope);
        r
    }

    /// Lean's `env.isExporting`, which the engine's environment view follows (`Meta::exporting`).
    pub fn exporting(&self) -> bool {
        self.m.exporting()
    }
    /// Elaborating the header or value of an already deprecated declaration suppresses deprecation warnings.
    pub(super) fn with_deprecation_attrs<T>(&mut self, attrs: &[Syntax], f: impl FnOnce(&mut Self) -> T) -> T {
        self.with_deprecation_context(attrs.iter().any(|attr| self.attr_named(attr, "deprecated")), f)
    }

    pub(super) fn with_deprecation_context<T>(&mut self, deprecated: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let check = self.check_deprecated;
        self.check_deprecated &= !deprecated;
        let result = f(self);
        self.check_deprecated = check;
        result
    }

    /// Whether `a` is an attribute instance of the attribute named `n`: its name the first token of the attribute,
    /// an identifier's with its macro scopes erased (as Lean's `getAttrName` reads quotation-made attributes).
    pub(crate) fn attr_named(&self, a: &Syntax, n: &str) -> bool {
        self.attr_name(a).is_some_and(|x| x == n)
    }
    /// The name `elabAttr` gives attribute instance `a`: a simple attribute's identifier with its macro scopes erased,
    /// else the last component of the attribute syntax's kind.
    pub(crate) fn elab_attr_name(&self, a: &Syntax) -> Option<String> {
        let attr = a.arg(1);
        let names = &self.m.st_ref().names;
        if attr.kind() == self.k.attr_simple {
            let x = attr.arg(0).ident_name()?;
            return Some(names.display(names.erase_macro_scopes(x)).to_string());
        }
        names.last_str(attr.kind()).map(str::to_owned)
    }
    /// The name of attribute instance `a` (`getAttrName`): the first token of the attribute, an identifier's with its
    /// macro scopes erased.
    pub(crate) fn attr_name(&self, a: &Syntax) -> Option<String> {
        fn first_leaf(s: &Syntax) -> Option<Syntax> {
            if s.is_ident() || s.atom_val().is_some_and(|v| !v.is_empty()) {
                return Some(s.clone());
            }
            s.args().iter().find_map(first_leaf)
        }
        if a.kind() != self.k.attr_instance {
            return None;
        }
        let t = first_leaf(&a.arg(1))?;
        let names = &self.m.st_ref().names;
        Some(match t.ident_name() {
            Some(x) => names.display(names.erase_macro_scopes(x)).to_string(),
            None => t.head_token(names),
        })
    }
    /// Lean's `setExporting`, which every exporting change of the elaborator goes through (`replace_exporting`,
    /// `with_exporting`). In a `module` file the engine's view follows the flag in the public scope
    /// (`Meta::set_exporting`): there, while exporting, a definition whose body is not exposed is seen as its axiom, as
    /// in Lean's exporting environment. The public scope is entered where stock elaborates with exporting on: public
    /// signatures (definition headers, axiom types, inductive types with their constructors and fields) and exposed
    /// bodies (`with_public_def_view`), and native elaboration that Lean code calls (`options::with_core_rt`). Outside
    /// it the flag decides visibility only and constants are seen in the declaration's view, as stock sees them in
    /// private declarations and bodies that are not exposed (the fixtures' controls), in realizations
    /// (`private_nested_structural_fun_induction`) and in compilation (`compileDecls` runs `withoutExporting`). So
    /// each site is one of:
    /// - a stock `withExporting`/`withoutExporting` around elaboration, lookups or reduction: in the public scope the
    ///   view follows, outside it the declaration's view is in force;
    /// - a read of the flag for a visibility decision (a private name, a declaration's export, an auxiliary's name);
    /// - the flag put back to a value saved from it.
    /// Private constants stay in every view; name resolution rejects them in an exporting scope (`resolve.rs`). The
    /// checkpoint fixtures `exporting_scopes_hide_definitions` and `exporting_lean_callback` test the public scope's
    /// reach, with controls where the body unfolds.
    pub fn set_exporting(&mut self, exporting: bool) {
        self.m.set_exporting(exporting);
    }
    /// `withExporting`'s swap: the flag set to `exporting`, the old one returned.
    pub fn replace_exporting(&mut self, exporting: bool) -> bool {
        let old = self.exporting();
        self.set_exporting(exporting);
        old
    }

    fn with_exporting<T>(&mut self, exporting: bool, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if !self.module_file || self.exporting() == exporting {
            return f(self);
        }
        let saved = self.replace_exporting(exporting);
        let result = f(self);
        self.set_exporting(saved);
        result
    }

    pub fn new(mut m: C) -> Self {
        let k = Kinds::new(&mut m.st().names);
        Self::with_kinds(m, k)
    }

    /// An elaborator on `m` with the syntax kinds `k`, interned in `m`'s name table.
    pub fn with_kinds(m: C, k: Kinds) -> Self {
        let module_marks = ModuleMarks::default();
        Elab {
            reset_generation: 0,
            m,
            reference: Syntax::missing(),
            messages: Default::default(),
            sub_proofs: None,
            steps: None,
            display: None,
            said: Vec::new(),
            defer_task_logs: false,
            task_logs: Vec::new(),
            task_had_err_or_sorry: false,
            task_log_depth: 0,
            core_msg_base: 0,
            sorry_marker_decls: Default::default(),
            live_add_decl: None,
            commands_running: 0,
            pending_diagnostics: Default::default(),
            traces: Default::default(),
            trace_floor: 0,
            module_messages: Default::default(),
            decl_refs: Default::default(),
            decl_kernel: Default::default(),
            decl_kernel_seq: 0,
            suppressed_decls: Default::default(),
            k,
            scope: Scope::default(),
            project_options: Vec::new(),
            command_pos: 0,
            top_level_commands: 0,
            end_of_input: false,
            scopes: Vec::new(),
            next_scope_id: 1,
            scope_generation: 0,
            parser_scopes: 0,
            file_namespaces: PersistentSet::default(),
            new_namespaces: Vec::new(),
            new_entries: Default::default(),
            in_file: false,
            decl_short: Name::ANON,
            aux_rec_decls: Default::default(),
            suppress_tactic_hygiene: false,
            command_aux_name_idx: 1,
            effects: command::CommandEffects::default(),
            module_records: Vec::new(),
            dropped_realized: Default::default(),
            command_scope: hygiene::FRONTEND_SCOPE,
            deriving_quot_scope: None,
            parser_view: None,
            file_text: "".into(),
            file_lines: vec![0],
            deriving_ref: Syntax::missing(),
            syntax_ranges: Default::default(),
            parser_frontend: None,
            section_fvars: Vec::new(),
            decl_doc_lctx: None,
            let_recs_to_lift: Vec::new(),
            height_overrides: rustc_hash::FxHashMap::default(),
            target_height: None,
            pending: Pending::new(),
            level_errors: Default::default(),
            synth: Synth::default(),
            synth_refs: SynthRefs::default(),
            level_names: Vec::new(),
            scope_level_names: Vec::new(),
            extra_level_names: Vec::new(),
            next_param_idx: 1,
            mvar_errors: Default::default(),
            may_postpone: true,
            err_to_sorry: true,
            check_deprecated: true,
            deprecated_syntax: None,
            tactic_recover: true,
            tactic_lctx: None,
            heed_elab_as_elim: true,
            run_tactics: false,
            trace_simp: std::env::var_os("LEAP_TRACE_SIMP").is_some(),
            simproc_fired: Default::default(),
            omega_heads: Default::default(),
            trace_omega: std::env::var_os("LEAP_TRACE_OMEGA").is_some(),
            module: Name::ANON,
            errors: Vec::new(),
            trace: std::env::var_os("LEAP_TRACE").is_some(),
            discarding_errors: 0,
            depth: 0,
            expr_stx: Vec::new(),
            info: Default::default(),
            info_readers: 0,
            fixed_elabs: Vec::new(),
            fixed_elab_base: 0,
            do_actions: Vec::new(),
            do_action_base: 0,
            term_reader: Default::default(),
            auto_bound: None,
            auto_bound_forbidden: Vec::new(),
            aux_decls: ModuleList::new(&module_marks, ListKind::Declarations),
            command_aux_commits: Vec::new(),
            compile_queue: Vec::new(),
            after_compile: Vec::new(),
            after_compile_ranges: Default::default(),
            decl_quotation: None,
            quotation_scopes: 0,
            class_def_checks: Vec::new(),
            declaration_options: Default::default(),
            inline_marks: Vec::new(),
            extern_decls: Default::default(),
            implemented_by: Vec::new(),
            marked_meta: Default::default(),
            builtin_simprocs: Default::default(),
            simproc_tables: Default::default(),
            norm_nums: [None, None],
            lib_tables: Default::default(),
            aesop_sets: Default::default(),
            fun_prop_keys: Default::default(),
            inst_paths: Default::default(),
            extra_mod_uses_of: Default::default(),
            lean_handlers: Default::default(),
            native_tactic_unhandled: false,
            macro_candidates_of: Default::default(),
            aux_restore: Vec::new(),
            module_matchers: ModuleList::new(&module_marks, ListKind::Matchers),
            eqn_thm_owner: Default::default(),
            module_macros: LocalEntries::default(),
            macro_seq: 0,
            module_aux_lemmas: ModuleList::new(&module_marks, ListKind::Lemmas),
            attr_erased: false,
            grind_bases: rustc_hash::FxHashMap::default(),
            module_marks,
            rec_eqn_infos: Default::default(),
            pf_eqn_infos: Default::default(),
            app_builder_fresh: 0,
            fun_ind_infos: Default::default(),
            decl_name: Name::ANON,
            aux_name_base: Name::ANON,
            aux_name_idx: 1,
            aux_name_parents: Vec::new(),
            decl_attrs: false,
            branch_decls: Default::default(),
            async_realized: Default::default(),
            async_log: Vec::new(),
            async_linted: 0,
            linter_realized: Default::default(),
            equation_views: Default::default(),
            branch_only_realized: Default::default(),
            private_realizations: Default::default(),
            unsafe_cliques: Default::default(),
            branch_realized: Default::default(),
            in_imported_realization: false,
            realization_local_consts: Default::default(),
            realization_matcher_skip: (0, 0),
            realization_aux_lemma_skip: (0, 0),
            realization_snap: rustc_hash::FxHashMap::default(),
            superseded: Default::default(),
            abandoned_theorem: None,
            refused_consts: Vec::new(),
            realized_undo: Vec::new(),
            realized_by: Default::default(),
            realizing: Vec::new(),
            read_selected: false,
            proof_branch_starts: Default::default(),
            proof_branches: Default::default(),
            realized_consts: Default::default(),
            realizations_enabled: Default::default(),
            realization_env_len: Default::default(),
            realizing_env_len: Default::default(),
            held_realizations: Default::default(),
            realized_for: Default::default(),
            realization_owners_generation: 0,
            realizations_of: Default::default(),
            replayed: Vec::new(),
            async_branch: false,
            async_proof: false,
            proof_mod_uses: Default::default(),
            command_heartbeats: None,
            arith_atom_zeta: None,
            in_example: false,
            command_records: 0,
            command_exporting: false,
            module_file: false,
            pending_matcher: None,
            in_pattern: false,
            holes_as_synthetic_opaque: false,
            ignore_tc_failures: false,
            save_rec_app_syntax: true,
            suppress_elab_errors: false,
            incremental_by: None,
            tac_incremental: false,
            method_specs: Default::default(),
            pattern_refinement: None,
            simp_unify_failed: Default::default(),
            simp_red: 0,
            simp_param_deps: Default::default(),
            simp_last_unify_failed: false,
            simp_const_thms: Default::default(),
            simp_const_thms_decl: Default::default(),
            simp_local_blocks: Default::default(),
            realizations_off: Default::default(),
            realization_barriers: Vec::new(),
        }
    }

    /// The registrations of the auxiliary declarations registered since the `aux_restore` entry `from`, as they are
    /// now.
    pub(super) fn aux_registrations(&self, from: usize) -> Vec<decl::AuxRestore> {
        let info = self.m.info();
        self.aux_restore[from.min(self.aux_restore.len())..].iter().filter(|r| r.suspended.is_none()).map(|r| match &r.restore {
            decl::AuxRestore::Matcher(n, _) => decl::AuxRestore::Matcher(*n, info.matchers.get(n).map(|m| m.to_owned())),
            decl::AuxRestore::Sparse(n, _) => decl::AuxRestore::Sparse(*n, info.sparse_cases_on.get(n).map(|s| s.to_owned())),
            decl::AuxRestore::Red(n, _) => decl::AuxRestore::Red(*n, info.red.get(n).copied()),
        }).collect()
    }

    /// Put back registrations `aux_registrations` gave.
    pub(super) fn restore_aux_registrations(&mut self, made: Vec<decl::AuxRestore>) {
        for r in made {
            self.undo_aux(r);
        }
    }

    /// Select the registrations in force from the engine journal and from uncommitted auxiliaries.
    fn select_native_layers(&mut self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) {
        if self.aux_restore.is_empty() {
            self.m.select_record_layers(visibility);
            return;
        }
        let journal_changes = self.m.would_select_record_layers(visibility);
        let start = if journal_changes {
            // Replaying the engine journal restores a base snapshot that may precede (missing) or follow (containing)
            // any uncommitted auxiliary registration in `aux_restore`, so all of `aux_restore` must be unwound before
            // `select_record_layers` and its visible registrations re-applied after.
            0
        } else if let Some(start) = self.aux_restore.iter().position(|r| {
            visibility(r.layer).is_some_and(|seen| seen == r.suspended.is_some())
        }) {
            start
        } else {
            return;
        };
        let mut journal = std::mem::take(&mut self.aux_restore);
        let suffix = &mut journal[start..];
        let was_visible: Vec<_> = suffix.iter().map(|r| r.suspended.is_none()).collect();
        let mut changed_reds = Vec::new();
        for (entry, &was_visible) in suffix.iter().zip(&was_visible) {
            if visibility(entry.layer).is_some_and(|seen| seen != was_visible)
                && let decl::AuxRestore::Red(n, _) = entry.restore
            {
                changed_reds.push(n);
            }
        }
        let red_before = self.m.info().red.version();
        for (entry, &was_visible) in suffix.iter_mut().zip(&was_visible).rev() {
            if was_visible {
                let mut actual = entry.restore.clone();
                self.exchange_aux_raw(&mut actual);
                entry.suspended = Some(actual);
            }
        }
        let red_after_select = if journal_changes && self.m.select_record_layers(visibility) {
            let red_after_select = self.m.info().red.version();
            // A journal base taken while an auxiliary was registered can contain that registration, including one
            // already suspended before this selection; undo every entry in `suffix` so only the newly selected ones
            // remain after replay.
            for entry in suffix.iter().rev() {
                self.undo_aux_raw(entry.restore.clone());
            }
            red_after_select
        } else {
            red_before
        };
        for (entry, was_visible) in suffix.iter_mut().zip(was_visible) {
            if visibility(entry.layer).unwrap_or(was_visible) {
                let mut actual = entry.suspended.take().expect("a registration to select");
                self.exchange_aux_raw(&mut actual);
                entry.restore = actual;
            }
        }
        self.m.reconcile_aux_reducibility(red_after_select, &changed_reds);
        self.aux_restore = journal;
    }

    /// Take the registrations of the selected environment out of the staging list.
    /// The auxiliary registrations `commit_aux_info` takes, each at its position.
    pub(in crate::elab) fn committable_aux_registrations(&self) -> Vec<(usize, AuxRegistration)> {
        self.aux_restore.iter().enumerate().filter(|(_, r)| r.suspended.is_none()).map(|(i, r)| (i, r.clone())).collect()
    }

    fn take_aux_registrations(&mut self) -> Vec<AuxRegistration> {
        self.take_aux_registrations_since(0)
    }

    fn take_aux_registrations_since(&mut self, from: usize) -> Vec<AuxRegistration> {
        let from = from.min(self.aux_restore.len());
        if from == 0 && self.aux_restore.iter().all(|r| r.suspended.is_none()) {
            return std::mem::take(&mut self.aux_restore);
        }
        self.aux_restore.extract_if(from.., |r| r.suspended.is_none()).collect()
    }

    /// Swap an auxiliary declaration's cached registration with its saved value, without updating `xcache`.
    fn exchange_aux_raw(&mut self, r: &mut decl::AuxRestore) {
        let info = self.m.info_mut();
        match r {
            decl::AuxRestore::Matcher(n, value) => {
                *value = match value.take() {
                    Some(value) => info.matchers.insert(*n, value),
                    None => info.matchers.remove(n),
                };
            }
            decl::AuxRestore::Sparse(n, value) => {
                *value = match value.take() {
                    Some(value) => info.sparse_cases_on.insert(*n, value),
                    None => info.sparse_cases_on.remove(n),
                };
            }
            decl::AuxRestore::Red(n, value) => {
                *value = match value.take() {
                    Some(value) => info.red.insert(*n, value),
                    None => info.red.remove(n),
                };
            }
        }
    }

    /// Swap an auxiliary declaration's cached registration with its saved value.
    fn exchange_aux(&mut self, r: &mut decl::AuxRestore) {
        if let decl::AuxRestore::Red(n, _) = *r {
            let prev = self.m.info().red.version();
            self.exchange_aux_raw(r);
            self.m.note_aux_reducibility(n, prev);
        } else {
            self.exchange_aux_raw(r);
        }
    }

    fn undo_aux_raw(&mut self, mut r: decl::AuxRestore) { self.exchange_aux_raw(&mut r); }

    fn undo_aux(&mut self, mut r: decl::AuxRestore) { self.exchange_aux(&mut r); }

    pub fn reset(&mut self) {
        self.keep_or_drop_steps();
        let large_scratch = self.in_file && self.steps.is_none() && self.m.st_ref().ex.local_len() >= 1 << 20;
        // The info trees recorded so far outlive the declaration's terms as Lean's.
        self.freeze_info_trees();
        let forwarded = lean_meta::in_forwarded_command::<C>();
        if !forwarded { self.freeze_diagnostics(); }
        for entry in self.take_aux_registrations().into_iter().rev() {
            self.undo_aux(entry.restore);
        }
        // A command Lean code has the engine elaborate keeps the engine's terms: the Lean code holds some.
        if forwarded {
            self.m.reset_settings();
            lean_meta::reset_forwarded_indices(self);
        } else {
            self.m.reset();
            self.reset_generation += 1;
        }
        // A file's declaration elaborates with its scope's options.
        if self.in_file {
            for (k, v) in self.scope.options.iter() {
                self.m.opts_mut().set(k, v);
            }
        }
        lean_meta::forget_terms::<C>();
        self.branch_decls.clear();
        self.proof_branch_starts.clear();
        self.branch_realized.clear();
        self.realized_undo.clear();
        self.replayed.clear();
        self.pending.clear();
        self.level_errors.clear();
        self.synth.clear();
        self.synth_refs.clear();
        self.level_names.clear();
        self.extra_level_names.clear();
        self.next_param_idx = 1;
        self.mvar_errors = Default::default();
        self.may_postpone = true;
        self.errors.clear();
        self.expr_stx.clear();
        self.fixed_elab_base += self.fixed_elabs.len();
        self.fixed_elabs.clear();
        self.do_action_base += self.do_actions.len();
        self.do_actions.clear();
        // A declaration starts a fresh term state inside the command's lexical macro stack
        // (Command.runTermElabM). The enclosing macro expansion unwinds when its command returns.
        self.term_reader.fixed = Default::default();
        self.section_fvars.clear();
        self.decl_doc_lctx = None;
        self.let_recs_to_lift.clear();
        self.auto_bound = None;
        self.auto_bound_forbidden.clear();
        self.aux_decls.clear();
        self.command_aux_commits.clear();
        std::sync::Arc::make_mut(&mut self.aux_rec_decls).clear();
        self.simp_unify_failed.clear();
        self.simp_const_thms_decl.clear();
        self.omega_heads.clear();
        self.simp_param_deps.clear();
        // Sweep after the command's projections and info trees have both been dropped.
        // Sweeping while either still holds them advances the geometric scan interval
        // past the point where these chunks become free.
        let released_objects = self.in_file && self.info_readers == 0 && !forwarded
            && crate::lean_rt::obj::release_unused_small_objects() != 0;
        if self.in_file && !forwarded {
            self.m.st().ex.release_unused_pages();
        }
        if large_scratch || released_objects {
            // Large native declarations also free reduction caches and expression indexes. Return their
            // allocator pages while the kernel checks the exported terms in its own process.
            return_freed_memory();
        }
    }

    /// Syntax standing for an elaborated term.
    /// `Term.exprToSyntax` checks the expression's type and takes the scopes of the quotation and
    /// the hole's elaboration. The expression handle represents the assigned hole directly.
    fn expr_to_syntax(&mut self, e: Expr) -> R<Syntax> {
        self.fresh_macro_scope();
        self.m.infer(e)?;
        self.fresh_macro_scope();
        Ok(self.embed_expr(e))
    }

    fn embed_expr(&mut self, e: Expr) -> Syntax {
        let i = self.expr_stx.len();
        self.expr_stx.push(e);
        Syntax::node(self.k.expr_stx, vec![Syntax::atom(&i.to_string())])
    }

    pub fn n(&mut self, s: &str) -> Name {
        self.m.n(s)
    }
    pub fn show(&self, e: Expr) -> String {
        crate::pp::pp(&self.m, e, 8)
    }
    pub fn text(&self, s: &Syntax) -> String {
        s.text(&self.m.st_ref().names)
    }

    // Synthetic metavariables.

    pub fn register(&mut self, m: u32, k: SynthKind) {
        self.pending.push_back(m);
        self.synth.insert(m, k);
        let r = self.get_ref().clone();
        self.synth_refs.insert(m, r);
    }

    pub(super) fn register_instance_mvar(&mut self, id: u32, note: Option<crate::meta::InstanceNote>) {
        self.register(id, SynthKind::TypeClass { note });
    }

    /// `Term.mkInstMVar`: try synthesis before adding the request to the pending queue.
    pub fn mk_inst_mvar(&mut self, ty: Expr) -> R<Expr> {
        self.mk_inst_mvar_with_note(ty, None)
    }

    pub(super) fn mk_inst_mvar_with_note(&mut self, ty: Expr, note: Option<crate::meta::InstanceNote>) -> R<Expr> {
        let mv = self.m.new_mvar(ty, MKind::Synthetic);
        let id = self.mvar_id(mv);
        if !self.synth_inst_core_with_note(id, note.as_ref())? {
            self.register_instance_mvar(id, note);
        }
        Ok(mv)
    }
    pub fn mvar_id(&self, e: Expr) -> u32 {
        match self.m.st_ref().get(e) {
            E::MVar(i) => i,
            _ => panic!("not a metavariable"),
        }
    }

    /// `if (← occursCheck mvarId v) then mvarId.assign v`: a synthetic metavariable's solution, which replaces an
    /// assignment unification made meanwhile (where synthetic opaque metavariables were assignable), unless `v`
    /// mentions it.
    fn assign_checked(&mut self, id: u32, v: Expr) -> bool {
        if self.m.occurs_mvar(id, v) {
            return false;
        }
        self.m.set_assignment(id, v);
        true
    }

    /// `synthesizeInstMVarCore`: true if solved, false to retry later.
    pub fn synth_inst_core(&mut self, id: u32) -> R<bool> {
        let note = match self.synth.get(&id) {
            Some(SynthKind::TypeClass { note }) => note.clone(),
            _ => None,
        };
        self.synth_inst_core_with_note(id, note.as_ref())
    }

    fn inst_error(&mut self, kind: crate::meta::InstanceFailure, args: Vec<Expr>, note: Option<&crate::meta::InstanceNote>) -> Ex {
        use crate::meta::InstanceFailure;
        let mut text = String::from(match kind {
            InstanceFailure::Missing => "failed to synthesize an instance",
            InstanceFailure::Assignment => "failed to assign synthesized type class instance",
            InstanceFailure::Values => "synthesized instance differs from inferred instance",
            InstanceFailure::Types => "synthesized instance has an unexpected type",
            InstanceFailure::Stuck => "typeclass instance problem is stuck",
        });
        if let Some(crate::meta::InstanceNote::Text(s)) = note {
            text.push('\n');
            text.push_str(s);
        }
        let msg = crate::meta::Msg::Instance { kind, args, note: note.cloned() };
        Ex::error(self.structured_message(text, msg))
    }

    fn synth_inst_core_with_note(&mut self, id: u32, note: Option<&crate::meta::InstanceNote>) -> R<bool> {
        use crate::meta::InstanceFailure;
        let ty = self.m.mdecl(id).ty;
        let ty = self.m.instantiate_mvars(ty);
        let r = self.m.synth_instance(ty);
        match r {
            Ok(Some(v)) => {
                let mv = self.m.st().mvar(id);
                if self.m.is_assigned(id) {
                    let old = self.m.instantiate_mvars(mv);
                    if !self.m.is_def_eq(old, v)? {
                        if self.contains_pending_mvar(old) || self.contains_pending_mvar(v) {
                            return Ok(false);
                        }
                        let old_ty = self.m.infer(old)?;
                        let val_ty = self.m.infer(v)?;
                        if !self.m.is_def_eq(old_ty, val_ty)? {
                            return Err(self.inst_error(InstanceFailure::Types, vec![v, old_ty, val_ty], note));
                        }
                        return Err(self.inst_error(InstanceFailure::Values, vec![old, v], note));
                    }
                } else if !self.m.is_def_eq(mv, v)? {
                    return Err(self.inst_error(InstanceFailure::Assignment, vec![v], note));
                }
                Ok(true)
            }
            Err(ex) if ex.is_stuck() => Ok(false),
            Ok(None) if self.ignore_tc_failures => Ok(false),
            Ok(None) => Err(self.inst_error(InstanceFailure::Missing, vec![ty], note)),
            Err(e) => Err(e),
        }
    }
    /// `containsPendingMVar`: `e` mentions an unassigned metavariable, directly, through a delayed
    /// assignment or through the value of a let-variable.
    fn contains_pending_mvar(&mut self, e: Expr) -> bool {
        let mut seen = FxHashSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.m.st().get(e) {
                E::Pi(_, _, d, b) | E::Lam(_, _, d, b) => stack.extend([d, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::App(f, a) => stack.extend([f, a]),
                E::Proj(_, _, b) | E::MData(_, b) => stack.push(b),
                E::FVar(x) => stack.extend(self.m.fdecl(x).val),
                E::MVar(m) => {
                    let i = self.m.instantiate_mvars(e);
                    if i != e {
                        stack.push(i);
                    } else if let Some(p) = self.m.delayed(m).map(|d| d.pending) {
                        stack.push(self.m.st().mvar(p));
                    } else {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn synthesize_step(&mut self, postpone_on_error: bool) -> R<bool> {
        let pending: Vec<u32> = std::mem::take(&mut self.pending).into_iter().collect();
        let n = pending.len();
        let mut remaining = Pending::new();
        for (i, &id) in pending.iter().enumerate() {
            let ok = match self.synthesize_one(id, postpone_on_error) {
                Ok(b) => b,
                Err(e) => {
                    // Put back the unprocessed ones before failing.
                    remaining.push_back(id);
                    remaining.extend(pending[i + 1..].iter().copied());
                    let newer = std::mem::take(&mut self.pending);
                    remaining.append(newer);
                    self.pending = remaining;
                    return Err(e);
                }
            };
            if ok {
                self.synth.remove(&id);
            } else {
                remaining.push_back(id);
            }
        }
        let progress = remaining.len() != n;
        let newer = std::mem::take(&mut self.pending);
        remaining.append(newer);
        self.pending = remaining;
        Ok(progress || self.pending.len() != n)
    }

    fn synthesize_one(&mut self, id: u32, postpone_on_error: bool) -> R<bool> {
        if !self.m.tick() {
            return Err(self.m.limit_error("elaborator"));
        }
        let Some(k) = self.synth.get(&id).cloned() else { return Ok(true) };
        match k {
            SynthKind::TypeClass { note } => {
                // `synthesizePendingInstMVar`: a failure is logged, and the problem is done.
                let reference = self.synth_refs.get(&id).cloned().unwrap_or_else(Syntax::missing);
                let result = self.with_ref(&reference, |me| {
                    let saved = me.m.lctx();
                    me.m.set_lctx(me.m.mdecl(id).lctx);
                    let result = me.synth_inst_core_with_note(id, note.as_ref());
                    me.m.set_lctx(saved);
                    result
                });
                match result {
                    Err(ex) if ex.is_error() => {
                        self.log_exception(ex)?;
                        Ok(true)
                    }
                    r => r,
                }
            },
            SynthKind::Coe { e, expected, .. } => {
                let lctx = self.m.mdecl(id).lctx;
                let saved = self.m.lctx();
                self.m.set_lctx(lctx);
                let r: R<bool> = (|| {
                    let et = self.m.infer(e)?;
                    if self.m.with_transparency(T::Default, |m| m.is_def_eq(et, expected))? {
                        return Ok(self.assign_checked(id, e));
                    }
                    let reference = self.synth_refs.get(&id).cloned().unwrap_or_else(Syntax::missing);
                    match self.with_ref(&reference, |me| me.coerce_with_info(e, expected))? {
                        Some(c) => Ok(self.assign_checked(id, c)),
                        None => Ok(false),
                    }
                })();
                self.m.set_lctx(saved);
                match r {
                    Err(ex) if ex.is_stuck() => Ok(false),
                    r => r,
                }
            }
            SynthKind::Tactic { stx, context, kind, delay_on_mvars } => {
                if !self.run_tactics {
                    return Ok(false);
                }
                if delay_on_mvars {
                    let ty = self.m.mdecl(id).ty;
                    let ty = self.m.instantiate_mvars(ty);
                    if self.m.st_ref().ex.has_mvar(ty) {
                        return Ok(false);
                    }
                }
                self.run_saved_tactic(id, &stx, &context, kind)?;
                Ok(true)
            }
            SynthKind::Postponed { stx, context } => {
                let s = self.save_elab();
                let r = self.with_saved_term_context(&context, id, |me| me.with_ref(&stx, |me| {
                    let expected = me.m.mdecl(id).ty;
                    let expected = me.m.instantiate_mvars(expected);
                    me.with_info_hole(id, |me| {
                        let value = me.with_term_info_context(info_tree::Elaborator::Anonymous, &stx, Some(expected), |me| {
                            let recover = me.err_to_sorry;
                            me.err_to_sorry &= !postpone_on_error;
                            let value = me.elab_term(&stx, Some(expected), false, true);
                            me.err_to_sorry = recover;
                            me.ensure_has_type(Some(expected), value?)
                        })?;
                        let value = me.m.instantiate_mvars(value);
                        Ok(me.assign_checked(id, value))
                    })
                }));
                match r {
                    Ok(b) => Ok(b),
                    Err(ex) if ex.is_postpone() => {
                        self.restore_elab(&s);
                        Ok(false)
                    }
                    Err(e) if e.is_internal() || e.is_auto_bound() || e.is_abort() || e.is_abort_term() || e.is_abort_tactic() => Err(e),
                    Err(e) if postpone_on_error && !e.is_runtime() => {
                        self.restore_elab(&s);
                        Ok(false)
                    }
                    // An error resuming for good is logged; the term counts as done.
                    Err(e) if e.is_error() => {
                        self.log_exception(e)?;
                        Ok(true)
                    }
                    Err(e) => Err(e),
                }
            }
        }
    }

    /// Lean's `reportStuckSyntheticMVars`: the pending problems taken and reported, the first error raised. Other
    /// problems come first, then instance problems by the size and start of their syntax (those without a range
    /// last), as the most informative report is the innermost.
    fn report_stuck_synthetic_mvars(&mut self, ignore_stuck_tc: bool) -> R<()> {
        // Lean's `pendingMVars` lists the latest first.
        let mut problems: Vec<u32> = std::mem::take(&mut self.pending).into_iter().rev().filter(|id| self.synth.contains_key(id)).collect();
        let range = |me: &Self, id: u32| {
            let r = me.synth_refs.get(&id)?;
            Some((r.tail_end()? - r.head_pos()?, r.head_pos()?))
        };
        let is_tc = |me: &Self, id: u32| matches!(me.synth.get(&id), Some(SynthKind::TypeClass { .. }));
        // `mergeSort` (stable) with Lean's comparator.
        problems.sort_by(|&a, &b| {
            use std::cmp::Ordering::*;
            match (is_tc(self, a), is_tc(self, b)) {
                (true, true) => match (range(self, a), range(self, b)) {
                    (Some(r1), Some(r2)) => r1.cmp(&r2),
                    (None, Some(_)) => Greater,
                    (Some(_), None) => Less,
                    (None, None) => Equal,
                },
                (true, false) => Greater,
                (false, true) => Less,
                (false, false) => Equal,
            }
        });
        for id in problems {
            let r = self.synth_refs.get(&id).cloned().unwrap_or_else(Syntax::missing);
            self.with_ref(&r, |me| me.report_stuck_synthetic_mvar(id, ignore_stuck_tc))?;
        }
        Ok(())
    }

    /// Lean's `reportStuckSyntheticMVar`.
    fn report_stuck_synthetic_mvar(&mut self, id: u32, ignore_stuck_tc: bool) -> R<()> {
        use crate::meta::msg_data::MsgData;
        let d = self.m.mdecl(id).clone();
        let saved = self.m.lctx();
        self.m.set_lctx(d.lctx);
        let r = (|| match self.synth.get(&id).cloned() {
            Some(SynthKind::TypeClass { note }) => {
                if ignore_stuck_tc || self.has_errors()? {
                    return Ok(());
                }
                // `explainStuckTypeclassProblem` inspects the declared type before instantiating its arguments.
                Err(self.inst_error(crate::meta::InstanceFailure::Stuck, vec![d.ty], note.as_ref()))
            }
            Some(SynthKind::Coe { e, expected, header, f, calc }) => {
                if let Some(ends) = calc { return self.calc_failure(&ends, expected, e); }
                let e = self.m.instantiate_mvars(e);
                let et = self.m.infer(e)?;
                self.throw_type_mismatch_error(&header, expected, et, e, f)
            }
            Some(SynthKind::Tactic { delay_on_mvars: true, .. }) => {
                let ty = self.m.instantiate_mvars(d.ty);
                self.throw_msg(crate::md!["tactic execution is stuck, goal contains metavariables", MsgData::indent_expr(ty)])
            }
            // Lean's `unreachable!`: a postponed term or tactic block every earlier step left pending.
            Some(_) => {
                let ty = self.m.instantiate_mvars(d.ty);
                self.throw_msg(crate::md![
                    "internal error: synthetic metavariable left pending at the end of synthesis: ", ty,
                ])
            }
            None => Ok(()),
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `synthesizePending` for the instance arguments of a default instance: instance
    /// search until no progress, then a default instance for one of them, and again.
    fn synthesize_pending_insts(&mut self, mut ms: Vec<u32>) -> R<bool> {
        loop {
            loop {
                let n = ms.len();
                let mut rest = Vec::new();
                for m in ms {
                    let s = self.m.save();
                    if !self.synth_inst_core(m).unwrap_or(false) {
                        self.m.restore(s);
                        rest.push(m);
                    }
                }
                ms = rest;
                if ms.len() == n {
                    break;
                }
            }
            if ms.is_empty() {
                return Ok(true);
            }
            let Some(i) = self.first_using_default(&ms)? else { return Ok(false) };
            ms.remove(i);
        }
    }

    fn run_saved_tactic(&mut self, id: u32, stx: &Syntax, context: &SavedTermContext, kind: tactic::TacticKind) -> R<()> {
        self.with_saved_term_context(context, id, |me| {
            me.with_ref(stx, |me| me.with_info_hole(id, |me| me.run_tactic(id, stx, kind, true)))
        })
    }

    /// Lean's `runPendingTacticsAt`: execute just the tactic holes required by the expression.
    fn run_pending_tactics_at(&mut self, e: Expr) -> R<()> {
        for mut id in self.m.collect_mvars(e) {
            while let Some(delayed) = self.m.delayed(id) { id = delayed.pending; }
            if let Some(SynthKind::Tactic { stx, context, kind, .. }) = self.synth.get(&id).cloned() {
                if !self.m.is_assigned(id) {
                    self.run_saved_tactic(id, &stx, &context, kind)?;
                }
                self.synth.remove(&id);
            }
        }
        Ok(())
    }

    /// The first of `ms` a default instance solves (Lean's `synthesizeSomeUsingDefault?`).
    fn first_using_default(&mut self, ms: &[u32]) -> R<Option<usize>> {
        let prios = self.default_prios();
        for (i, &m) in ms.iter().enumerate() {
            for &prio in &prios {
                if self.try_default_instance(m, prio)? {
                    return Ok(Some(i));
                }
            }
        }
        Ok(None)
    }

    /// Default instance priorities, highest first.
    fn default_prios(&self) -> Vec<u32> {
        let mut prios: Vec<u32> = self.m.info().default_instances.values().flatten().map(|&(_, p, _)| p).collect();
        prios.sort_unstable();
        prios.dedup();
        prios.reverse();
        prios
    }

    pub(super) fn synthesize_using_default_pub(&mut self) -> R<bool> {
        self.synthesize_using_default()
    }
    fn synthesize_using_default(&mut self) -> R<bool> {
        if !self.pending.iter().any(|id| matches!(self.synth.get(id), Some(SynthKind::TypeClass { .. }))) {
            return Ok(false);
        }
        let pending = self.pending.clone();
        for prio in self.default_prios() {
            for &id in &pending {
                if !matches!(self.synth.get(&id), Some(SynthKind::TypeClass { .. })) {
                    continue;
                }
                if self.try_default_instance(id, prio)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn try_default_instance(&mut self, id: u32, prio: u32) -> R<bool> {
        let ty = self.m.mdecl(id).ty;
        let ty = self.m.instantiate_mvars(ty);
        let lctx = self.m.mdecl(id).lctx;
        let saved = self.m.lctx();
        self.m.set_lctx(lctx);
        let r = (|| {
            let Some(c) = self.m.is_class(ty)? else { return Ok(false) };
            let defs = self.m.default_instances(c);
            // Newest first, as the extension keeps them.
            for (inst, p) in defs.into_iter().rev() {
                if p != prio || self.m.is_hidden(inst) {
                    continue;
                }
                let s = self.m.save();
                let Some(ci) = self.m.find(inst) else { continue };
                let n = ci.lparams.len();
                let us = self.fresh_levels(n);
                let mut cand = self.m.st().cnst(inst, &us);
                let mut ct = self.m.infer(cand)?;
                let mut inst_mvars = Vec::new();
                loop {
                    ct = self.m.whnf(ct)?;
                    let E::Pi(_, bi, d, b) = self.m.st().get(ct) else { break };
                    let kind = if bi == BI::Inst { MKind::Synthetic } else { MKind::Natural };
                    let mv = self.m.new_mvar(d, kind);
                    if bi == BI::Inst {
                        inst_mvars.push(self.mvar_id(mv));
                    }
                    cand = self.m.st().app(cand, mv);
                    ct = self.m.st().instantiate1(b, mv);
                }
                let mv = self.m.st().mvar(id);
                let old = self.m.cfg_mut().assign_synthetic_opaque;
                self.m.cfg_mut().assign_synthetic_opaque = true;
                let ok = self.m.is_def_eq(mv, cand).unwrap_or(false);
                self.m.cfg_mut().assign_synthetic_opaque = old;
                if ok {
                    inst_mvars.reverse();
                    if self.synthesize_pending_insts(inst_mvars)? {
                        if self.trace {
                            eprintln!("default instance {} for {}", self.m.st().names.display(inst), self.show(ty));
                        }
                        self.synth.remove(&id);
                        self.pending.retain(|&x| x != id);
                        return Ok(true);
                    }
                }
                self.m.restore(s);
            }
            Ok(false)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `withSynthesize`: run `f`, then synthesize the metavariables it registered, without
    /// postponing.
    pub fn with_synthesize<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_synthesize_as(Postpone::No, f)
    }
    /// `withSynthesize (postpone := .yes)`: synthesize terms and try default instances.
    pub fn with_synthesize_partial<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_synthesize_as(Postpone::Yes, f)
    }
    /// `withSynthesizeLight`: synthesize new terms without trying default instances.
    pub(super) fn with_synthesize_light<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_synthesis_scope(|me| {
            let value = f(me)?;
            me.synthesize(Postpone::Yes)?;
            Ok(value)
        })
    }
    pub(super) fn with_synthesize_as<T>(&mut self, postpone: Postpone, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_synthesize_stuck_tc(postpone, false, f)
    }
    /// `withSynthesize` whose synthesis is `synthesizeSyntheticMVars (postpone) (ignoreStuckTC)`.
    pub(super) fn with_synthesize_stuck_tc<T>(&mut self, postpone: Postpone, ignore_stuck_tc: bool, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_synthesis_scope(|me| {
            let value = f(me)?;
            me.synthesize_stuck_tc(postpone, ignore_stuck_tc)?;
            if postpone == Postpone::Yes {
                me.synthesize_default_loop()?;
            }
            Ok(value)
        })
    }

    fn with_synthesis_scope<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = std::mem::take(&mut self.pending);
        let result = f(self);
        let new = std::mem::replace(&mut self.pending, saved);
        self.pending.extend(new);
        result
    }
    /// `synthesizeSyntheticMVars (postpone)`.
    pub fn synthesize(&mut self, postpone: Postpone) -> R<()> {
        self.synthesize_stuck_tc(postpone, false)
    }
    /// `synthesizeSyntheticMVars (postpone) (ignoreStuckTC)`: stuck instance problems are dropped, not reported, when
    /// `ignore_stuck_tc`.
    pub fn synthesize_stuck_tc(&mut self, postpone: Postpone, ignore_stuck_tc: bool) -> R<()> {
        // Lean's `loop` recurses under `withIncRecDepth`: each round one level deeper.
        let mut depth = 0;
        let r = (|| -> R<()> {
        loop {
            self.m.inc_rec_depth()?;
            depth += 1;
            if self.pending.is_empty() {
                break;
            }
            if self.synthesize_step(false)? {
                continue;
            }
            if postpone == Postpone::Yes {
                break;
            }
            let old = self.may_postpone;
            self.may_postpone = false;
            let r = self.synthesize_step(true);
            self.may_postpone = old;
            if r? {
                continue;
            }
            if self.synthesize_using_default()? {
                continue;
            }
            self.may_postpone = false;
            let r = self.synthesize_step(false);
            self.may_postpone = old;
            if r? {
                continue;
            }
            // Tactic blocks run last.
            self.run_tactics = true;
            let r = self.synthesize_step(false);
            self.run_tactics = false;
            if r? {
                continue;
            }
            if postpone == Postpone::No {
                self.report_stuck_synthetic_mvars(ignore_stuck_tc)?;
            }
            break;
        }
        Ok(())
        })();
        for _ in 0..depth {
            self.m.dec_rec_depth();
        }
        r?;
        if postpone == Postpone::No {
            self.finish_universe_constraints(false)?;
        }
        Ok(())
    }

    /// Lean's `universeConstraintsCheckpoint`: `f`, then the postponed universe constraints retried, those still
    /// stuck staying postponed and one that fails the error (`mkLevelErrorMessage`).
    pub(super) fn universe_constraints_checkpoint<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let r = f(self)?;
        self.finish_universe_constraints(true)?;
        Ok(r)
    }

    /// Lean's `processPostponedUniverseConstraints`: raise a failed constraint at its original reference, or
    /// report each distinct stuck pair before raising the first one.
    fn finish_universe_constraints(&mut self, may_postpone: bool) -> R<()> {
        use crate::meta::levels::PostponedFailure;

        let (entry, stuck) = match self.m.retry_postponed_levels(may_postpone)? {
            Ok(()) => return Ok(()),
            Err(PostponedFailure::Constraint(entry)) => (entry, false),
            Err(PostponedFailure::Stuck) => {
                let entries = self.m.postponed_levels().to_vec();
                let mut unique: Vec<crate::meta::Postponed> = Vec::new();
                let levels = &self.m.st_ref().lv;
                for entry in entries {
                    let same = |a, b| levels.same_level(a, b);
                    if !unique.iter().any(|p| {
                        (same(p.lhs, entry.lhs) && same(p.rhs, entry.rhs))
                            || (same(p.lhs, entry.rhs) && same(p.rhs, entry.lhs))
                    }) {
                        unique.push(entry);
                    }
                }
                let mut unique = unique.into_iter();
                let first = unique.next().expect("a stuck constraint remains postponed");
                for entry in unique {
                    let (reference, msg) = self.universe_constraint_error(entry, true)?;
                    self.log_at(&reference, log::Severity::Error, msg)?;
                }
                (first, true)
            }
        };
        let (_, msg) = self.universe_constraint_error(entry, stuck)?;
        Err(Ex::error(msg))
    }

    fn universe_constraint_error(
        &mut self, entry: crate::meta::Postponed, stuck: bool,
    ) -> R<(Syntax, log::MessageData)> {
        let reference = self.universe_constraint_reference(&entry)?;
        let mut roots = std::borrow::Cow::Borrowed(&[][..]);
        entry.extend_roots(&mut self.m, &mut roots);
        let data = crate::meta::msg_data::MsgData::UniverseConstraint { entry, stuck, roots: roots.into_owned() };
        let msg = self.with_ref(&reference, |e| Ok(e.msg(data)))?;
        Ok((reference, msg))
    }

    /// `synthesizeSyntheticMVarsUsingDefault`: synthesize with postponement, then apply default instances while
    /// they make progress.
    pub fn synthesize_with_defaults(&mut self) -> R<()> {
        self.synthesize(Postpone::Yes)?;
        self.synthesize_default_loop()
    }

    fn synthesize_default_loop(&mut self) -> R<()> {
        while self.synthesize_using_default()? {
            self.synthesize(Postpone::Yes)?;
        }
        Ok(())
    }

    // Elaboration entry points.

    /// Postpone if `e` (instantiated) is a metavariable.
    /// Lean's `tryPostponeIfMVar`: postpone when `e`'s reducible weak head normal form is a metavariable application
    /// (`isMVarApp`), as `ToType X` is while its concrete category instance is pending.
    pub fn try_postpone_if_mvar(&mut self, e: Expr) -> R<()> {
        if self.may_postpone {
            let e = self.m.whnf_r(e)?;
            if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(e)), E::MVar(_)) {
                return Err(Ex::postpone());
            }
        }
        Ok(())
    }
    pub fn try_postpone_if_none_or_mvar(&mut self, e: Option<Expr>) -> R<()> {
        match e {
            None => {
                if self.may_postpone {
                    return Err(Ex::postpone());
                }
                Ok(())
            }
            Some(e) => self.try_postpone_if_mvar(e),
        }
    }
    pub fn try_postpone(&mut self) -> R<()> {
        if self.may_postpone { Err(Ex::postpone()) } else { Ok(()) }
    }

    pub fn elab(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.elab_term(stx, expected, true, true)
    }
    pub fn elab_type(&mut self, stx: &Syntax) -> R<Expr> {
        let u = self.m.new_lmvar();
        let s = self.m.st().sort(u);
        let e = self.elab_term(stx, Some(s), true, true)?;
        self.with_ref(stx, |me| me.ensure_type(e))
    }
    /// Lean's `ensureType`: `e` itself if it is a type or its type unifies with a sort, else coerced to a sort; a
    /// term with a synthetic `sorry` aborts (its error is logged).
    pub fn ensure_type(&mut self, e: Expr) -> R<Expr> {
        let t = self.m.infer(e)?;
        let tw = self.m.whnf(t)?;
        if matches!(self.m.st().get(tw), E::Sort(_)) {
            return Ok(e);
        }
        let u = self.m.new_lmvar();
        let s = self.m.st().sort(u);
        if self.m.is_def_eq(t, s)? {
            return Ok(e);
        }
        if let Some(c) = self.coerce_to_sort(e)? {
            return Ok(c);
        }
        let e = self.m.instantiate_mvars(e);
        if self.has_synthetic_sorry(e) {
            return Err(Ex::abort_term());
        }
        let t = self.m.instantiate_mvars(t);
        self.throw_msg(crate::md!["type expected, got\n  (", e, " : ", t, ")"])
    }

    /// `elabTerm`, with postponement and implicit lambdas.
    pub fn elab_term(&mut self, stx: &Syntax, expected: Option<Expr>, catch_postpone: bool, implicit_lambda: bool) -> R<Expr> {
        self.with_ref(stx, |me| me.elab_term_at(stx, expected, catch_postpone, implicit_lambda))
    }

    fn elab_term_at(&mut self, stx: &Syntax, expected: Option<Expr>, catch_postpone: bool, implicit_lambda: bool) -> R<Expr> {
        if stx.is_missing() {
            return self.mk_synthetic_sorry_for(expected);
        }
        self.with_inc_rec_depth(|me| me.elab_term_at_depth(stx, expected, catch_postpone, implicit_lambda))
    }

    /// `elabTermAux` under its `withIncRecDepth`, in its `Elab.step` trace node.
    fn elab_term_at_depth(&mut self, stx: &Syntax, expected: Option<Expr>, catch_postpone: bool, implicit_lambda: bool) -> R<Expr> {
        use crate::meta::{msg_data::MsgData, trace::Class};
        let Some(from) = self.m.trace_open(Class::ElabStep) else {
            return self.elab_term_step(stx, expected, catch_postpone, implicit_lambda);
        };
        let r = self.elab_term_step(stx, expected, catch_postpone, implicit_lambda);
        if let Ok(e) = r {
            self.m.trace_data(Class::ElabStepResult, MsgData::Expr(e));
        }
        // `ToMessageData (Option Expr)`: an absent expected type is `<not-available>`.
        let expected = match expected {
            Some(t) => MsgData::Expr(t),
            None => MsgData::Text("<not-available>".into()),
        };
        let header = crate::md!["expected type: ", expected, ", term\n", MsgData::Syntax(stx.clone())];
        self.m.trace_close(Class::ElabStep, from, header, r.is_ok());
        r
    }

    fn elab_term_step(&mut self, stx: &Syntax, expected: Option<Expr>, catch_postpone: bool, implicit_lambda: bool) -> R<Expr> {
        let scope = self.fresh_macro_scope();
        self.with_macro_scope(scope, |me| {
            if me.check_deprecated {
                me.check_deprecated_syntax(stx)?;
            }
            // `elabTermAux`'s `expandMacroImpl?`, before implicit lambdas and elaborators: the expansion elaborated in turn.
            if let Some(x) = me.term_macro_expansion(stx)? {
                let el = info_tree::Elaborator::Anonymous;
                if me.in_pattern {
                    return me.elab_term(&x, expected, catch_postpone, implicit_lambda);
                }
                return me.with_info_context(
                    |me| me.with_macro_expansion_info(stx, &x, |me| me.elab_term(&x, expected, catch_postpone, implicit_lambda)),
                    |me, &e| me.mk_term_info(el, stx, e, expected, None, false),
                    |me| me.mk_partial_term_info(el, stx, expected, None),
                );
            }
            // A macro of the kind Lean would expand the term with is recorded, the native elaborator taking the term itself.
            me.record_term_macro(stx)?;
            me.elab_term_scoped(stx, expected, catch_postpone, implicit_lambda)
        })
    }

    /// The expansion of the term `stx` by the latest macro of its kind that applies when the module or a dependency
    /// declares one for it (Lean's own macros of a kind are the native elaborator's fallback); `None` for `by`
    /// blocks and the kinds the native elaborator takes as written (parentheses and type ascriptions).
    fn term_macro_expansion(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        let kind = stx.kind();
        if !matches!(&*stx.0, crate::syntax::Node::Node(..))
            || kind == self.k.by_tactic || kind == self.k.by_tactic_
        {
            return Ok(None);
        }
        if kind == self.k.paren || kind == self.k.type_ascription {
            self.fresh_macro_scope();
            return Ok(None);
        }
        // Where no macro of a dependency takes the syntax, Lean's own of the kind are next.
        match self.lean_meta_expand_dependency_macro(stx) {
            None | Some(Ok(None)) => {}
            Some(result) => return result,
        }

        // A builtin macro that rewrites a binder or a show term must surround elaboration
        // of the result, including postponed terms and tactics, with its macro stack entry.
        if let Some(result) = self.builtin_term_macro(stx) {
            return result;
        }
        match kind {
            kind if kind == self.k.assumption_term || kind == self.k.tuple => self.lean_meta_expand_imported_macro(stx).transpose(),
            kind if kind == self.k.show_term => {
                let term = Syntax::node(self.k.show_term_impl, stx.args().to_vec());
                Ok(Some(Syntax::node(self.k.no_implicit_lambda, vec![Syntax::atom("no_implicit_lambda%"), term])))
            }
            _ => Ok(None),
        }
    }

    /// `elab_term` after `elabTermAux`'s scopes: also the body of an implicit lambda (`elabImplicitLambdaAux`).
    fn elab_term_scoped(&mut self, stx: &Syntax, expected: Option<Expr>, catch_postpone: bool, implicit_lambda: bool) -> R<Expr> {
        if !self.m.tick() {
            return Err(self.m.limit_error("elaborator"));
        }
        // Lean disables implicit lambdas throughout elabPatterns, including constructor fields.
        if implicit_lambda && !self.in_pattern && let Some(et) = expected {
            match self.try_implicit_lambda(stx, et, catch_postpone)? {
                ImplicitLambda::Done(r) => return Ok(r),
                // A local variable whose type is still a metavariable: wait for its type.
                ImplicitLambda::Postpone if self.may_postpone => {
                    return if catch_postpone { self.postpone_elab_pub(stx, expected) } else { Err(Ex::postpone()) };
                }
                _ => {}
            }
        }
        // Postponing restores the whole elaborator state, pending problems included.
        let s = (catch_postpone && self.may_postpone).then(|| self.save_elab());
        if self.trace {
            let et = expected.map(|t| self.m.instantiate_mvars(t));
            eprintln!(
                "{:w$}elab {} : {}",
                "",
                self.text(stx).chars().take(120).collect::<String>(),
                et.map(|t| self.show(t)).unwrap_or("?".into()),
                w = self.depth * 2
            );
        }
        self.depth += 1;
        // `elabUsingElabFnsAux`: a postponed term is the info node's result, its hole.
        // `Syntax.getKind`: an identifier's is `ident`.
        let kind = if stx.is_ident() { self.m.st().names.of("ident") } else { stx.kind() };
        let r = self.with_term_info_context(info_tree::Elaborator::TermKind(kind), stx, expected, |me| {
            match (me.elab_dispatch(stx, expected), &s) {
                (Err(ex), Some(s)) if ex.is_postpone() && me.may_postpone => {
                    me.restore_elab(s);
                    me.postpone_elab(stx, expected)
                }
                (r, _) => me.recover_elab_fn(r, expected),
            }
        });
        let r = match r {
            Err(ex) if ex.is_unsupported_syntax() => self.elab_term_without_builtin(stx, expected, s.as_ref(), catch_postpone, implicit_lambda),
            r => r,
        };
        self.depth -= 1;
        if self.trace {
            match &r {
                Ok(e) => {
                    let e = self.m.instantiate_mvars(*e);
                    eprintln!("{:w$}=> {}", "", self.show(e).chars().take(200).collect::<String>(), w = self.depth * 2)
                }
                Err(x) => eprintln!("{:w$}!! {:?}", "", x, w = self.depth * 2),
            }
        }
        r
    }

    fn postpone_elab(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let ty = match expected {
            Some(t) => t,
            None => self.m.new_type_mvar(),
        };
        let mv = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        let id = self.mvar_id(mv);
        self.register(id, self.postponed_term(stx.clone()));
        Ok(mv)
    }

    fn postponed_term(&self, stx: Syntax) -> SynthKind {
        SynthKind::Postponed { stx, context: std::sync::Arc::new(self.save_term_context()) }
    }

    fn save_term_context(&self) -> SavedTermContext {
        SavedTermContext {
            err_to_sorry: self.err_to_sorry,
            opens: self.scope.opens.clone(),
            scope_options: self.scope.options.clone(),
            inherited_options: lean_meta::SavedOptions::capture(),
            reader: self.term_reader.clone(),
            options: *self.m.opts(),
            decl_name: self.decl_name,
            level_names: self.level_names.clone(),
        }
    }

    /// `f` resuming synthetic metavariable `id`: in its local context and the saved term context.
    fn with_saved_term_context<T>(&mut self, context: &SavedTermContext, id: u32, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let outer = self.m.lctx();
        let lctx = self.m.mdecl(id).lctx;
        self.m.set_lctx(lctx);
        let opens = std::mem::replace(&mut self.scope.opens, context.opens.clone());
        let scope_options = std::mem::replace(&mut self.scope.options, context.scope_options.clone());
        let options = std::mem::replace(self.m.opts_mut(), context.options);
        let levels = std::mem::replace(&mut self.level_names, context.level_names.clone());
        let decl = std::mem::replace(&mut self.decl_name, context.decl_name);
        let recover = std::mem::replace(&mut self.err_to_sorry, context.err_to_sorry);
        let reader = std::mem::replace(&mut self.term_reader, context.reader.clone());
        let r = context.inherited_options.with(|| f(self));
        self.term_reader = reader;
        self.err_to_sorry = recover;
        self.decl_name = decl;
        self.level_names = levels;
        *self.m.opts_mut() = options;
        self.scope.options = scope_options;
        self.scope.opens = opens;
        self.m.set_lctx(outer);
        r
    }

    /// Lean's `annotation?`: the term that `e` annotates with `kind` alone.
    pub(crate) fn annotation(&self, kind: Name, e: Expr) -> Option<Expr> {
        let st = self.m.st_ref();
        let E::MData(kv, x) = st.get(e) else { return None };
        match st.kv_entries(kv) {
            [(k, crate::expr::KVal::Bool(true))] if *k == kind => Some(x),
            _ => None,
        }
    }

    /// Lean's `cleanupAnnotations`: `e` without metadata and type annotations at the root.
    pub(crate) fn cleanup_annotations(&mut self, mut e: Expr) -> Expr {
        loop {
            let mut e2 = e;
            while let E::MData(_, x) = self.m.st_ref().get(e2) {
                e2 = x;
            }
            let e2 = self.m.consume_type_annotations(e2);
            if e2 == e {
                return e;
            }
            e = e2;
        }
    }

    /// Lean's `Expr.isTrue`.
    pub(crate) fn is_true(&mut self, e: Expr) -> bool {
        let e = self.cleanup_annotations(e);
        self.m.st_ref().is_const_of(e, self.m.k().true_)
    }

    /// Lean's `Expr.isFalse`.
    pub(crate) fn is_false(&mut self, e: Expr) -> bool {
        let e = self.cleanup_annotations(e);
        self.m.st_ref().is_const_of(e, self.m.k().false_)
    }

    /// Lean's `mkAnnotation`.
    pub(crate) fn mk_annotation(&mut self, kind: Name, e: Expr) -> Expr {
        let kv = self.m.st().kv(&[(kind, crate::expr::KVal::Bool(true))]);
        self.m.st().mdata(kv, e)
    }

    /// Lean's `blockImplicitLambda` checks syntax after stripping parentheses.
    fn blocks_implicit_lambda(&self, stx: &Syntax) -> bool {
        let k = stx.kind();
        let kk = &self.k;
        // The parenthesis elaborator performs its expansion before deciding on an implicit lambda for the result.
        if k == kk.paren || k == kk.explicit || k == kk.no_implicit_lambda || k == kk.type_ascription || k == kk.hole || k == kk.synthetic_hole {
            return true;
        }
        // `isTacticBlock` and `isExplicitApp`.
        if k == kk.by_tactic || k == kk.app && stx.arg(0).kind() == kk.explicit {
            return true;
        }
        if k == kk.fun_ {
            let b = stx.arg(1);
            if b.kind() == kk.basic_fun {
                return b.arg(0).args().iter().any(|binder|
                    binder.kind() == kk.implicit_binder || binder.kind() == kk.inst_binder);
            }
        }
        false
    }

    fn try_implicit_lambda(&mut self, stx: &Syntax, expected: Expr, catch_postpone: bool) -> R<ImplicitLambda> {
        if self.blocks_implicit_lambda(stx) || self.annotation(self.m.k().no_implicit_lambda, expected).is_some() {
            return Ok(ImplicitLambda::No);
        }
        let et = self.m.instantiate_mvars(expected);
        let et = self.m.whnf_forall(et)?;
        let E::Pi(_, bi, _, _) = self.m.st().get(et) else { return Ok(ImplicitLambda::No) };
        if bi != BI::Implicit && bi != BI::Inst {
            return Ok(ImplicitLambda::No);
        }
        if let Some(n) = stx.ident_name()
            && let Some((x, projs)) = self.resolve_local(n)
            && projs.is_empty()
        {
            let t = self.m.infer(x)?;
            let t = self.m.instantiate_mvars(t);
            let t = self.m.whnf_r(t)?;
            if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(t)), E::MVar(_)) {
                return Ok(ImplicitLambda::Postpone);
            }
        }
        let saved = self.m.lctx();
        let r = (|| {
            let mut t = et;
            let mut xs = Vec::new();
            loop {
                // Reduce only to find the next binder. The body still elaborates at the original
                // codomain, where unification can use the head of a reducible application.
                let reduced = self.m.whnf_forall(t)?;
                let E::Pi(x, bi, d, b) = self.m.st().get(reduced) else { break };
                if bi == BI::Default {
                    break;
                }
                // `withFreshMacroScope <| addMacroScope n`.
                let k = self.fresh_macro_scope();
                let x = self.add_scope(x, k);
                let h = self.m.push_local(x, d, None, bi, false);
                xs.push(h);
                t = self.m.st().instantiate1(b, h);
            }
            let body = self.elab_term_scoped(stx, Some(t), catch_postpone, false)?;
            // `elabImplicitLambdaAux`: `decorateErrorMessageWithLambdaImplicitVars` on what fails after the body.
            match self.ensure_has_type(Some(t), body).and_then(|body| self.m.mk_lambda(&xs, body)) {
                Err(ex) if ex.is_error() && !xs.is_empty() => {
                    use crate::meta::msg_data::MsgData;
                    let Ok(m) = ex.into_error() else { unreachable!("an error") };
                    let mut parts = vec![MsgData::Captured(m), "\nthe following variables have been introduced by the implicit lambda feature".into()];
                    for &x in &xs {
                        let ty = self.m.infer(x)?;
                        parts.push(MsgData::indent_d(crate::md![x, " : ", ty]));
                    }
                    parts.push("\nyou can disable implicit lambdas using `@` or writing a lambda expression with `{}` or `[]` binder annotations.".into());
                    self.throw_msg(MsgData::Compose(parts))
                }
                r => r,
            }
        })();
        self.m.set_lctx(saved);
        r.map(ImplicitLambda::Done)
    }

    // Types and coercions.

    pub fn ensure_has_type(&mut self, expected: Option<Expr>, e: Expr) -> R<Expr> {
        self.ensure_has_type_of(expected, e, None)
    }

    /// Lean's `ensureHasType expectedType e none f?`: with `f?` the function `e` is an argument of, a mismatch is
    /// `throwAppTypeMismatch`'s.
    pub fn ensure_has_type_of(&mut self, expected: Option<Expr>, e: Expr, f: Option<Expr>) -> R<Expr> {
        self.ensure_has_type_core(expected, e, f, "")
    }

    /// Lean's `ensureHasType expectedType e errorMsgHeader?`: a mismatch is reported under the header `header`.
    pub fn ensure_has_type_with_header(&mut self, expected: Option<Expr>, e: Expr, header: &str) -> R<Expr> {
        self.ensure_has_type_core(expected, e, None, header)
    }

    fn ensure_has_type_core(&mut self, expected: Option<Expr>, e: Expr, f: Option<Expr>, header: &str) -> R<Expr> {
        let Some(expected) = expected else { return Ok(e) };
        let et = self.m.infer(e)?;
        if self.m.is_def_eq(et, expected)? {
            return Ok(e);
        }
        if self.trace {
            let a = self.m.instantiate_mvars(et);
            let b = self.m.instantiate_mvars(expected);
            eprintln!("{:w$}ensure_has_type: {} =?= {} failed", "", self.show(a), self.show(b), w = self.depth * 2);
        }
        self.mk_coe(expected, e, f, header)
    }

    /// Lean's `throwTypeMismatchError header? expectedType eType e` (no header when `header` is empty).
    pub(crate) fn throw_type_mismatch<T>(&mut self, header: &str, expected: Expr, et: Expr, e: Expr) -> R<T> {
        let (ex, et, e) = (self.m.instantiate_mvars(expected), self.m.instantiate_mvars(et), self.m.instantiate_mvars(e));
        let header = if header.is_empty() { Name::ANON } else { self.m.st().names.str(Name::ANON, header) };
        let msg = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::TypeMismatch(header), args: vec![ex, et, e] };
        Err(Ex::error(self.structured_message("Type mismatch".into(), msg)))
    }

    /// Lean's `throwTypeMismatchError header? expectedType eType e f?`: for an argument of the application `f`,
    /// `throwAppTypeMismatch`.
    fn throw_type_mismatch_error<T>(&mut self, header: &str, expected: Expr, et: Expr, e: Expr, f: Option<Expr>) -> R<T> {
        let Some(f) = f else { return self.throw_type_mismatch(header, expected, et, e) };
        let e = self.m.instantiate_mvars(e);
        let args = vec![self.m.instantiate_mvars(f), e];
        let msg = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::AppTypeMismatch, args };
        Err(Ex::error(self.structured_message("Application type mismatch".into(), msg)))
    }

    /// Lean's `mkCoe`: the coercion, else postponed while it cannot be decided; when there is none or it fails (any
    /// exception but a runtime one), `throwTypeMismatchError`.
    fn mk_coe(&mut self, expected: Expr, e: Expr, f: Option<Expr>, header: &str) -> R<Expr> {
        match self.coerce_with_info(e, expected) {
            Ok(Some(c)) => Ok(c),
            Err(ex) if ex.is_stuck() => {
                // `.undef`: delay the coercion until the types are known.
                let mv = self.m.new_mvar(expected, MKind::SyntheticOpaque);
                let id = self.mvar_id(mv);
                self.register(id, SynthKind::Coe { e, expected, header: header.to_string(), f, calc: None });
                Ok(mv)
            }
            Err(ex) if ex.is_runtime() || ex.is_internal() => Err(ex),
            Ok(None) | Err(_) => {
                let et = self.m.infer(e)?;
                self.throw_type_mismatch_error(header, expected, et, e, f)
            }
        }
    }

    /// `coerce?`: `Ok(None)` if no coercion exists, `Err(Stuck)` if it cannot be decided yet.
    pub fn coerce(&mut self, e: Expr, expected: Expr) -> R<Option<Expr>> {
        self.coerce_collecting(e, expected, None)
    }

    fn coerce_with_info(&mut self, e: Expr, expected: Expr) -> R<Option<Expr>> {
        if !self.info.enabled {
            return self.coerce(e, expected);
        }
        let mut names = Vec::new();
        let result = self.coerce_collecting(e, expected, Some(&mut names))?;
        if result.is_some() {
            names.reverse();
            self.push_info_leaf(info_tree::Info::CoeExpansion { stx: self.get_ref().clone(), declarations: names });
        }
        Ok(result)
    }

    fn coerce_collecting(&mut self, e: Expr, expected: Expr, names: Option<&mut Vec<Name>>) -> R<Option<Expr>> {
        if let Some(r) = self.coerce_monad_lift(e, expected)? {
            return Ok(Some(r));
        }
        let ex = self.m.whnf_r(expected)?;
        if matches!(self.m.st().get(ex), E::Pi(..))
            && let Some(f) = self.coerce_to_function(e)?
        {
            let ft = self.m.infer(f)?;
            if self.m.is_def_eq(ft, expected)? {
                return Ok(Some(f));
            }
        }
        self.coerce_simple_collecting(e, expected, names)
    }

    /// Lean's `isTypeApp?`: `m α` of `t` at reducible transparency.
    fn type_app(&mut self, t: Expr) -> R<Option<(Expr, Expr)>> {
        let w = self.m.with_transparency(crate::meta::Transparency::Reducible, |m| m.whnf(t))?;
        Ok(match self.m.st_ref().get(w) {
            E::App(m, a) => Some((self.m.instantiate_mvars(m), self.m.instantiate_mvars(a))),
            _ => None,
        })
    }

    /// The domain and codomain sorts of a candidate monad constructor.
    fn type_ctor_sorts(&mut self, m: Expr) -> R<Option<(Level, Level)>> {
        let t = self.m.infer(m)?;
        let t = self.m.whnf(t)?;
        let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { return Ok(None) };
        let (E::Sort(a), E::Sort(c)) = (self.m.st_ref().get(d), self.m.st_ref().get(b)) else { return Ok(None) };
        Ok(Some((a, c)))
    }

    /// The universes `u, v` of a type constructor `m : Type u → Type v`.
    fn type_ctor_levels(&mut self, m: Expr) -> R<Option<(Level, Level)>> {
        let Some((a, c)) = self.type_ctor_sorts(m)? else { return Ok(None) };
        Ok(self.m.dec_level(a).zip(self.m.dec_level(c)))
    }

    /// Lean's `isMonad?`: a `Monad m` instance.
    fn monad_inst(&mut self, m: Expr) -> R<Option<Expr>> {
        let Some((u, v)) = self.type_ctor_levels(m)? else { return Ok(None) };
        let monad = self.n("Monad");
        let c = self.m.st().cnst(monad, &[u, v]);
        let ty = self.m.st().app(c, m);
        self.m.synth_instance(ty).or(Ok(None))
    }

    /// Lean's `getDecLevel`: the universe of `t`'s type, instantiated and normalized, minus one; `None` where
    /// `decLevel` fails (stock throws, which `coerceMonadLift?` takes as no coercion).
    fn get_dec_level(&mut self, t: Expr) -> R<Option<Level>> {
        let l = self.m.get_level(t)?;
        let l = self.m.normalize_level(l);
        Ok(self.m.dec_level(l))
    }

    /// Lean's `coerceMonadLift?`: `e : m α` at expected type `n β`, by `coeM` when `m` and `n`
    /// unify, else by `liftM` through `MonadLiftT m n` (`autoLift`), or by `liftCoeM` when `α` also needs a coercion.
    fn coerce_monad_lift(&mut self, e: Expr, expected: Expr) -> R<Option<Expr>> {
        let expected = self.m.instantiate_mvars(expected);
        let et = self.m.infer(e)?;
        let et = self.m.instantiate_mvars(et);
        let Some((n, beta)) = self.type_app(expected)? else { return Ok(None) };
        let Some((m, alpha)) = self.type_app(et)? else { return Ok(None) };
        let saved = self.save_elab();
        if self.m.is_def_eq(m, n)? {
            let Some(monad) = self.monad_inst(n)? else {
                self.restore_elab(&saved);
                return Ok(None);
            };
            // `Lean.Internal.coeM` with its `∀ a, CoeT α a β` instance synthesized.
            let r = (|| -> R<Option<Expr>> {
                let Some((u, v)) = self.type_ctor_levels(n)? else { return Ok(None) };
                let x = self.n("a");
                let coe_t = self.m.k().coe_t;
                let su = self.m.st().lv.succ(u);
                let ct = self.m.st().cnst(coe_t, &[su, su]);
                let saved_lctx = self.m.lctx();
                let a = self.m.push_local(x, alpha, None, BI::Default, false);
                let body = self.m.st().apps(ct, &[alpha, a, beta]);
                let pi = self.m.mk_forall(&[a], body);
                self.m.set_lctx(saved_lctx);
                let Some(inst) = self.m.synth_instance(pi?)? else { return Ok(None) };
                let coe_m = self.n("Lean.Internal.coeM");
                let f = self.m.st().cnst(coe_m, &[u, v]);
                let r = self.m.st().apps(f, &[m, alpha, beta, inst, monad, e]);
                Ok(Some(self.expand_coe(r)?))
            })();
            return match r {
                Ok(Some(r)) => Ok(Some(r)),
                _ => {
                    self.restore_elab(&saved);
                    Ok(None)
                }
            };
        }
        self.restore_elab(&saved);
        if !self.m.opts().auto_lift {
            return Ok(None);
        }
        // `liftM` through `MonadLiftT m n`, the domains of `m` and `n` at one universe.
        // Check both constructor types before `decLevel` can assign a universe.
        let Some((md, mc)) = self.type_ctor_sorts(m)? else { return Ok(None) };
        let Some((nd, nc)) = self.type_ctor_sorts(n)? else { return Ok(None) };
        let Some((u, v)) = self.m.dec_level(md).zip(self.m.dec_level(mc)) else { return Ok(None) };
        let Some((u2, w)) = self.m.dec_level(nd).zip(self.m.dec_level(nc)) else { return Ok(None) };
        let (su, su2) = (self.m.st().sort(u), self.m.st().sort(u2));
        if !self.m.is_def_eq(su, su2)? {
            return Ok(None);
        }
        let lift_t = self.n("MonadLiftT");
        let c = self.m.st().cnst(lift_t, &[u, v, w]);
        let ty = self.m.st().apps(c, &[m, n]);
        let Ok(Some(inst)) = self.m.synth_instance(ty) else { return Ok(None) };
        // `liftM.{u_1, u_2, u_3}` at `getDecLevel` of `α`, the given type and the expected type (the
        // universes normalized while they may hold metavariables, which order by creation).
        let (Some(u1), Some(u2), Some(u3)) = (self.get_dec_level(alpha)?, self.get_dec_level(et)?, self.get_dec_level(expected)?) else {
            return Ok(None);
        };
        let lift_m = self.n("liftM");
        let f = self.m.st().cnst(lift_m, &[u1, u2, u3]);
        let r = self.m.st().apps(f, &[m, n, inst, alpha, e]);
        let rt = self.m.infer(r)?;
        if self.m.is_def_eq(expected, rt)? {
            return Ok(Some(r));
        }
        // `liftCoeM` with `∀ a, CoeT α a β`; any failure is no coercion (Lean's `catch _ => return none`).
        let r = (|| -> R<Option<Expr>> {
            let Some(monad) = self.monad_inst(n)? else { return Ok(None) };
            let (ua, ub) = (self.m.get_level(alpha)?, self.m.get_level(beta)?);
            let coe_t = self.m.k().coe_t;
            let ct = self.m.st().cnst(coe_t, &[ua, ub]);
            let saved_lctx = self.m.lctx();
            let x = self.n("a");
            let a = self.m.push_local(x, alpha, None, BI::Default, false);
            let body = self.m.st().apps(ct, &[alpha, a, beta]);
            let pi = self.m.mk_forall(&[a], body);
            self.m.set_lctx(saved_lctx);
            let Some(coe) = self.m.synth_instance(pi?)? else { return Ok(None) };
            let lift_coe_m = self.n("Lean.Internal.liftCoeM");
            let f = self.m.st().cnst(lift_coe_m, &[u1, u2, u3]);
            let r = self.m.st().apps(f, &[m, n, alpha, beta, inst, coe, monad, e]);
            let r = self.expand_coe(r)?;
            let rt = self.m.infer(r)?;
            Ok(self.m.is_def_eq(expected, rt)?.then_some(r))
        })();
        Ok(r.unwrap_or(None))
    }

    fn coerce_simple(&mut self, e: Expr, expected: Expr) -> R<Option<Expr>> {
        self.coerce_simple_collecting(e, expected, None)
    }

    fn coerce_simple_collecting(&mut self, e: Expr, expected: Expr, mut names: Option<&mut Vec<Name>>) -> R<Option<Expr>> {
        let coe_t = self.m.k().coe_t;
        if self.m.find(coe_t).is_none() {
            return Ok(None);
        }
        let et = self.m.infer(e)?;
        let u = self.m.get_level(et)?;
        let v = self.m.get_level(expected)?;
        let c = self.m.st().cnst(coe_t, &[u, v]);
        let ty = self.m.st().apps(c, &[et, e, expected]);
        match self.m.synth_instance(ty)? {
            Some(inst) => {
                let f = self.n("CoeT.coe");
                let f = self.m.st().cnst(f, &[u, v]);
                let r = self.m.st().apps(f, &[et, e, expected, inst]);
                let r = self.expand_coe_collecting(r, &mut names)?;
                let rt = self.m.infer(r)?;
                if !self.m.is_def_eq(rt, expected)? {
                    return err("coerced expression has wrong type");
                }
                Ok(Some(r))
            }
            // `trySynthInstance`'s `.none`: the search found none. A search stuck on a metavariable (`.undef`) is the
            // `Stuck` error, which delays the coercion.
            None => Ok(None),
        }
    }

    pub fn coerce_to_function(&mut self, e: Expr) -> R<Option<Expr>> {
        let cf = self.m.k().coe_fun;
        if self.m.find(cf).is_none() {
            return Ok(None);
        }
        let a = self.m.infer(e)?;
        let u = self.m.get_level(a)?;
        let v = self.m.new_lmvar();
        let sv = self.m.st().sort(v);
        let arrow = self.m.st().pi(Name::ANON, BI::Default, a, sv);
        let g = self.m.new_mvar(arrow, MKind::Natural);
        let c = self.m.st().cnst(cf, &[u, v]);
        let ty = self.m.st().apps(c, &[a, g]);
        let inst = match self.m.synth_instance(ty) {
            Ok(Some(i)) => i,
            Ok(None) => return Ok(None),
            Err(ex) if ex.is_stuck() => return Ok(None),
            Err(x) => return Err(x),
        };
        let f = self.n("CoeFun.coe");
        let f = self.m.st().cnst(f, &[u, v]);
        let r = self.m.st().apps(f, &[a, g, inst, e]);
        let r = self.expand_coe(r)?;
        let t = self.m.infer(r)?;
        let t = self.m.whnf(t)?;
        if !matches!(self.m.st().get(t), E::Pi(..)) {
            return self.throw_coe_result_mismatch(e, r, inst, "function", "CoeFun");
        }
        Ok(Some(r))
    }

    pub fn coerce_to_sort(&mut self, e: Expr) -> R<Option<Expr>> {
        let cs = self.m.k().coe_sort;
        if self.m.find(cs).is_none() {
            return Ok(None);
        }
        let a = self.m.infer(e)?;
        let u = self.m.get_level(a)?;
        let v = self.m.new_lmvar();
        let sv = self.m.st().sort(v);
        let b = self.m.new_mvar(sv, MKind::Natural);
        let c = self.m.st().cnst(cs, &[u, v]);
        let ty = self.m.st().apps(c, &[a, b]);
        let inst = match self.m.synth_instance(ty) {
            Ok(Some(i)) => i,
            Ok(None) => return Ok(None),
            Err(ex) if ex.is_stuck() => return Ok(None),
            Err(x) => return Err(x),
        };
        let f = self.n("CoeSort.coe");
        let f = self.m.st().cnst(f, &[u, v]);
        let r = self.m.st().apps(f, &[a, b, inst, e]);
        let r = self.expand_coe(r)?;
        let t = self.m.infer(r)?;
        let t = self.m.whnf(t)?;
        if !matches!(self.m.st().get(t), E::Sort(_)) {
            return self.throw_coe_result_mismatch(e, r, inst, "type", "CoeSort");
        }
        Ok(Some(r))
    }

    /// `coerceToFunction?`/`coerceToSort?`'s error when the expanded coercion `r` of `e` is still not a `what`.
    fn throw_coe_result_mismatch<T>(&mut self, e: Expr, r: Expr, inst: Expr, what: &str, class: &str) -> R<T> {
        use crate::meta::msg_data::MsgData;
        self.throw_msg(MsgData::Compose(vec![
            "Failed to coerce".into(),
            MsgData::indent_expr(e),
            format!("\nto a {what}: After applying `{class}.coe`, result is still not a {what}").into(),
            MsgData::indent_expr(r),
            MsgData::Hint(format!("This is often due to incorrect `{class}` instances; the synthesized instance was")),
            MsgData::indent_expr(inst),
        ]))
    }

    /// `expandCoe`: unfold `@[coe_decl]` definitions (at instances transparency), each recorded as a dependency by
    /// the target of its projections (`recProjTarget`).
    pub fn expand_coe(&mut self, e: Expr) -> R<Expr> {
        self.expand_coe_collecting(e, &mut None)
    }

    fn expand_coe_collecting(&mut self, e: Expr, names: &mut Option<&mut Vec<Name>>) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        let coe = self.n("Coe.coe");
        let mut uses = Vec::new();
        let mut cache = rustc_hash::FxHashMap::default();
        let r = self.m.with_transparency(T::Instances, |m| expand_coe_go(m, e, 0, coe, names, &mut uses, &mut cache))?;
        for decl in uses {
            self.record_extra_mod_use_from_decl(decl, false)?;
        }
        Ok(r)
    }

    // Universe levels.

    /// `checkUniverseOffset`: the level offset literal `text`, which `maxUniverseOffset` bounds.
    fn universe_offset(&mut self, text: &str) -> R<u64> {
        let max = self.m.opts().max_universe_offset;
        match text.parse::<u64>() {
            Ok(v) if v <= max => Ok(v),
            _ => self.throw_msg(crate::md![
                format!("Universe level offset `{text}` exceeds maximum offset `{max}`"),
                crate::meta::msg_data::MsgData::Note(vec!["This code is probably misusing universe levels, since they are usually small natural numbers. If you are confident this is not the case, you can increase the limit using `set_option maxUniverseOffset <limit>`".into()]),
            ]),
        }
    }

    /// Lean's `elabLevel`, at the level's syntax (`withRef stx`).
    pub fn elab_level(&mut self, stx: &Syntax) -> R<Level> {
        self.with_ref(stx, |me| me.elab_level_core(stx))
    }

    fn elab_level_core(&mut self, stx: &Syntax) -> R<Level> {
        let k = stx.kind();
        if k == self.k.level_num || k == self.k.num {
            let v = self.universe_offset(stx.arg(0).atom_val().unwrap_or("0"))?;
            return Ok(self.m.st().lv.of_nat(v));
        }
        if k == self.k.level_add_lit {
            let l = self.elab_level(&stx.arg(0))?;
            let n = stx.arg(2);
            let v = self.universe_offset(n.arg(0).atom_val().or(n.atom_val()).unwrap_or("0"))?;
            return Ok(self.m.st().lv.add_offset(l, v));
        }
        let kk = &self.k;
        if k == kk.level_hole {
            return Ok(self.m.new_lmvar());
        }
        if k == kk.level_paren {
            return self.elab_level(&stx.arg(1));
        }
        if k == kk.level_max || k == kk.level_imax {
            // Right to left, as Lean's `foldrM` from the last argument: auto-bound universes are bound in that order.
            let args = stx.arg(1).args().to_vec();
            let (last, rest) = args.split_last().ok_or(Ex::error("max"))?;
            let mut r = self.elab_level(last)?;
            for a in rest.iter().rev() {
                let l = self.elab_level(a)?;
                r = if k == self.k.level_max { self.m.st().lv.max(l, r) } else { self.m.st().lv.imax(l, r) };
            }
            return Ok(r);
        }
        if let Some(n) = stx.ident_name() {
            if !self.level_names.contains(&n) {
                if !self.m.opts().auto_implicit || self.auto_bound.is_none() || !self.auto_bound_level_ok(n) {
                    use crate::meta::msg_data::MsgData;
                    // `mkIdent paramName`: the name as an identifier, its macro scopes sanitized.
                    return self.throw_msg(crate::md!["unknown universe level `", MsgData::Syntax(Syntax::ident(n)), "`"]);
                }
                self.level_names.push(n);
            }
            return Ok(self.m.st().lv.param(n));
        }
        if stx.kind() == self.k.level_ident {
            return self.elab_level(&stx.arg(0));
        }
        self.throw_msg(crate::md!["unexpected universe level syntax kind"])
    }

    /// A fresh universe parameter `u_i`, the first unused (`mkFreshLevelParam`), the newest of `level_names`.
    pub fn fresh_level_param(&mut self) -> Level {
        let mut i = 1;
        loop {
            let n = self.m.st().names.of(&format!("u_{i}"));
            if !self.level_names.contains(&n) {
                self.level_names.push(n);
                return self.m.st().lv.param(n);
            }
            i += 1;
        }
    }

    /// Lean's `levelMVarToParam` (`LevelMVarToParam.main`): `e` with the subterms that have metavariables rebuilt, an
    /// assigned metavariable followed (its value applied to the arguments, head-beta-reduced), each unassigned
    /// universe metavariable a fresh parameter `u_i` not among the level names, and every `max`/`imax` of a level it
    /// visits rebuilt by `mkLevelMax'`/`mkLevelIMax'` (`updateMax!`); then instantiated. The new parameters join the
    /// level names when `record`, the extra ones otherwise.
    pub fn level_mvar_to_param(&mut self, e: Expr, record: bool) -> Expr {
        let mut taken: Vec<Name> = Vec::new();
        let mut cache = rustc_hash::FxHashMap::default();
        let r = self.l2p_main(e, &mut taken, &mut cache);
        if record {
            self.level_names.extend(taken);
        } else {
            self.extra_level_names.extend(taken);
        }
        self.m.instantiate_mvars(r)
    }

    fn l2p_main(&mut self, e: Expr, taken: &mut Vec<Name>, cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if !self.m.st().ex.has_any_mvar(e) {
            return e;
        }
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let r = match self.m.st().get(e) {
            E::Proj(n, i, x) => {
                let x = self.l2p_main(x, taken, cache);
                self.m.st().mk(E::Proj(n, i, x))
            }
            E::Pi(n, bi, t, b) => {
                let (t, b) = (self.l2p_main(t, taken, cache), self.l2p_main(b, taken, cache));
                self.m.st().pi(n, bi, t, b)
            }
            E::Lam(n, bi, t, b) => {
                let (t, b) = (self.l2p_main(t, taken, cache), self.l2p_main(b, taken, cache));
                self.m.st().lam(n, bi, t, b)
            }
            E::Let(n, t, v, b, nd) => {
                let (t, v, b) = (self.l2p_main(t, taken, cache), self.l2p_main(v, taken, cache), self.l2p_main(b, taken, cache));
                self.m.st().mk(E::Let(n, t, v, b, nd))
            }
            E::App(..) | E::MVar(_) => {
                let (f, args) = self.m.st().app_args(e);
                let args = args.to_vec();
                self.l2p_app(f, &args, taken, cache)
            }
            E::MData(k, x) => {
                let x = self.l2p_main(x, taken, cache);
                self.m.st().mk(E::MData(k, x))
            }
            E::Const(n, us) => {
                let us: Vec<Level> = self.m.st().lv.list_get(us).to_vec();
                let us: Vec<Level> = us.into_iter().map(|u| self.l2p_level(u, taken)).collect();
                self.m.st().cnst(n, &us)
            }
            E::Sort(u) => {
                let u = self.l2p_level(u, taken);
                self.m.st().sort(u)
            }
            _ => e,
        };
        cache.insert(e, r);
        r
    }

    /// `visitApp`: an assigned metavariable at the head followed, its application head-beta-reduced.
    fn l2p_app(&mut self, f: Expr, args: &[Expr], taken: &mut Vec<Name>, cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if let E::MVar(m) = self.m.st().get(f) {
            if let Some(v) = self.m.assignment(m) {
                let r = self.l2p_app(v, args, taken, cache);
                return self.m.st().head_beta(r);
            }
            let args: Vec<Expr> = args.iter().map(|&a| self.l2p_main(a, taken, cache)).collect();
            return self.m.st().apps(f, &args);
        }
        let f = self.l2p_main(f, taken, cache);
        let args: Vec<Expr> = args.iter().map(|&a| self.l2p_main(a, taken, cache)).collect();
        self.m.st().apps(f, &args)
    }

    /// `visitLevel`.
    fn l2p_level(&mut self, u: Level, taken: &mut Vec<Name>) -> Level {
        use crate::level::LNode;
        match self.m.st().lv.get(u) {
            LNode::Succ(v) => {
                let v = self.l2p_level(v, taken);
                self.m.st().lv.succ(v)
            }
            LNode::Max(a, b) => {
                let (a, b) = (self.l2p_level(a, taken), self.l2p_level(b, taken));
                self.m.st().lv.max(a, b)
            }
            LNode::IMax(a, b) => {
                let (a, b) = (self.l2p_level(a, taken), self.l2p_level(b, taken));
                self.m.st().lv.imax(a, b)
            }
            LNode::MVar(m) => {
                if let Some(v) = self.m.lassignment(m) {
                    return self.l2p_level(v, taken);
                }
                if !self.m.is_lassignable(m) {
                    return u;
                }
                let mut i = 1;
                let n = loop {
                    let n = self.m.st().names.of(&format!("u_{i}"));
                    if !self.level_names.contains(&n) && !taken.contains(&n) {
                        break n;
                    }
                    i += 1;
                };
                taken.push(n);
                let p = self.m.st().lv.param(n);
                self.m.lassign_set(m, p);
                p
            }
            _ => u,
        }
    }

    fn collect_level_mvars(&mut self, e: Expr, out: &mut Vec<u32>, seen: &mut rustc_hash::FxHashSet<Expr>) {
        if !self.m.st().ex.has_lmvar(e) || !seen.insert(e) {
            return;
        }
        let lv = |me: &mut Self, l: Level, out: &mut Vec<u32>| {
            let l = me.m.instantiate_level(l);
            me.level_mvars_of(l, out);
        };
        match self.m.st().get(e) {
            E::Sort(l) => lv(self, l, out),
            E::Const(_, us) => {
                let us: Vec<Level> = self.m.st().lv.list_get(us).to_vec();
                for l in us {
                    lv(self, l, out);
                }
            }
            E::App(f, a) => {
                self.collect_level_mvars(f, out, seen);
                self.collect_level_mvars(a, out, seen);
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                self.collect_level_mvars(t, out, seen);
                self.collect_level_mvars(b, out, seen);
            }
            E::Let(_, t, v, b, _) => {
                self.collect_level_mvars(t, out, seen);
                self.collect_level_mvars(v, out, seen);
                self.collect_level_mvars(b, out, seen);
            }
            E::Proj(_, _, x) | E::MData(_, x) => self.collect_level_mvars(x, out, seen),
            _ => {}
        }
    }
    pub(in crate::elab) fn level_mvars_of(&self, l: Level, out: &mut Vec<u32>) {
        use crate::level::LNode;
        match self.m.st_ref().lv.get(l) {
            LNode::MVar(m) => {
                if !out.contains(&m) {
                    out.push(m)
                }
            }
            LNode::Succ(a) => self.level_mvars_of(a, out),
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                self.level_mvars_of(a, out);
                self.level_mvars_of(b, out);
            }
            _ => {}
        }
    }
}

/// `recProjTarget`: through the projection functions applied in `e` (`(f a).fst.snd`), the constant at the head of
/// their innermost structure argument, else `nm`.
fn rec_proj_target<C: Core>(m: &mut C, e: Expr, nm: Name) -> Name {
    let Some(info) = m.info().projections.get(&nm) else { return nm };
    let (_, args) = m.st().app_args(e);
    let Some(&target) = args.get(info.nparams as usize) else { return nm };
    let head = m.st().app_fn(target);
    match m.st().get(head) {
        E::Const(c, _) => rec_proj_target(m, target, c),
        _ => nm,
    }
}

/// `expandCoe`'s `Meta.transform`, whose cache visits each subterm the term shares once: a term's expansion is
/// computed from the term alone.
fn expand_coe_go<C: Core>(m: &mut C, e: Expr, depth: u32, coe: Name, names: &mut Option<&mut Vec<Name>>, uses: &mut Vec<Name>,
                          cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Expr> {
    if let Some(&r) = cache.get(&e) { return Ok(r); }
    let r = expand_coe_node(m, e, depth, coe, names, uses, cache)?;
    cache.insert(e, r);
    Ok(r)
}

fn expand_coe_node<C: Core>(m: &mut C, e: Expr, depth: u32, coe: Name, names: &mut Option<&mut Vec<Name>>, uses: &mut Vec<Name>,
                            cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Expr> {
    if depth > 64 {
        return Ok(e);
    }
    let f = m.st().app_fn(e);
    if let E::Const(c, _) = m.st().get(f)
        && m.info().coe_decls.contains(&c)
    {
        // Unfolding an instance projection unfolds the projection's target: that one is the dependency.
        uses.push(rec_proj_target(m, e, c));
    }
    if let E::Const(c, _) = m.st().get(f)
        && m.info().coe_decls.contains(&c)
        && let Some(e2) = m.unfold_definition(e)?
    {
        if c == coe && let Some(names) = names.as_deref_mut() {
            let (_, args) = m.st().app_args(e);
            if let Some(&inst) = args.get(2) && let Some(name) = m.st().head_const(inst) {
                names.push(name);
            }
        }
        let e2 = m.st().head_beta(e2);
        return expand_coe_go(m, e2, depth + 1, coe, names, uses, cache);
    }
    // `Meta.transform`: an application is rebuilt as it is (`mkAppN`); binders are rebuilt by `mkLambdaFVars`,
    // `mkForallFVars` and `mkLetFVars`, which head-beta-reduce the binder types.
    Ok(match m.st().get(e) {
        E::App(..) => {
            let (f, args) = m.st().app_args(e);
            let f2 = expand_coe_go(m, f, depth + 1, coe, names, uses, cache)?;
            let args2: Vec<Expr> = args.iter().map(|&a| expand_coe_go(m, a, depth + 1, coe, names, uses, cache)).collect::<R<_>>()?;
            m.st().apps(f2, &args2)
        }
        E::Lam(x, bi, t, b) => {
            let t2 = expand_coe_go(m, t, depth + 1, coe, names, uses, cache)?;
            let t2 = m.st().head_beta(t2);
            let b2 = expand_coe_go(m, b, depth + 1, coe, names, uses, cache)?;
            m.st().lam(x, bi, t2, b2)
        }
        E::Pi(x, bi, t, b) => {
            let t2 = expand_coe_go(m, t, depth + 1, coe, names, uses, cache)?;
            let t2 = m.st().head_beta(t2);
            let b2 = expand_coe_go(m, b, depth + 1, coe, names, uses, cache)?;
            m.st().pi(x, bi, t2, b2)
        }
        E::Let(x, t, v, b, nd) => {
            let t2 = expand_coe_go(m, t, depth + 1, coe, names, uses, cache)?;
            let t2 = m.st().head_beta(t2);
            let v2 = expand_coe_go(m, v, depth + 1, coe, names, uses, cache)?;
            let b2 = expand_coe_go(m, b, depth + 1, coe, names, uses, cache)?;
            m.st().mk(E::Let(x, t2, v2, b2, nd))
        }
        E::MData(kv, x) => {
            let x2 = expand_coe_go(m, x, depth + 1, coe, names, uses, cache)?;
            m.st().mdata(kv, x2)
        }
        E::Proj(s, i, x) => {
            let x2 = expand_coe_go(m, x, depth + 1, coe, names, uses, cache)?;
            m.st().mk(E::Proj(s, i, x2))
        }
        _ => e,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::elab) struct RealizationOwner {
    name: Name,
    installation: Option<u32>,
}

/// Branch-local state before a realization was added or replayed.
#[derive(Clone, Copy)]
pub(in crate::elab) struct RealizationUndo {
    name: Name,
    branch: bool,
    asynchronous: bool,
    proof_only: bool,
    export: Option<crate::modules::Exported>,
}

/// A memoized realization: the constants it made (its nested realizations' among them) and the records it took, one
/// unit that a request replays into the caller's environment.
#[derive(Clone)]
pub(in crate::elab) struct Realization {
    pub(in crate::elab) consts: std::sync::Arc<[Name]>,
    records: std::sync::Arc<[RealizationRecord]>,
}

#[derive(Clone)]
enum RealizationRecord {
    Installed(crate::record::Record),
    Pending(crate::record::Record),
}

/// Where the module's lists of constants, auxiliary declarations and records, and the replayed realizations, stood
/// when a realization began.
#[derive(Clone, Copy)]
pub(in crate::elab) struct RealizationStart {
    consts: usize,
    aux_decls: usize,
    records: usize,
    pending: usize,
    aux_registrations: usize,
    replayed: usize,
}

/// A realization's entries in the module's lists of constants, auxiliary declarations, auxiliary lemmas and matchers.
#[derive(Clone, Default)]
pub(in crate::elab) struct HeldRealization {
    consts: Vec<crate::env::Const>,
    aux_decls: Vec<decl::AuxDecl>,
    aux_lemmas: Vec<AuxLemma>,
    matchers: Vec<matcher::ModuleMatcher>,
}

/// The entries of `list` named `n`, taken out of it.
fn take_named<T>(list: &mut Vec<T>, n: Name, name: impl Fn(&T) -> Name) -> Vec<T> {
    let (taken, kept) = std::mem::take(list).into_iter().partition(|x| name(x) == n);
    *list = kept;
    taken
}

impl<C: Core> Elab<C> {
    /// The start of a realization, for `memoize_realization`.
    pub(in crate::elab) fn realization_start(&self) -> RealizationStart {
        RealizationStart { consts: self.effects.consts.len(), aux_decls: self.aux_decls.len(), records: self.effects.entries.len(),
            pending: self.new_entries.len(), aux_registrations: self.aux_restore.len(),
            replayed: self.replayed.len() }
    }

    /// The realization keyed on `key` made what the module's lists gained since `start`, with the constants of the
    /// memoized realizations its nested requests found: memoized for every later request, whichever branch makes it.
    pub(in crate::elab) fn memoize_realization(&mut self, key: Name, start: RealizationStart) {
        let mut seen = rustc_hash::FxHashSet::default();
        let consts: std::sync::Arc<[Name]> = self.replayed.get(start.replayed..).unwrap_or_default().iter().copied()
            .chain(self.effects.consts.get(start.consts..).unwrap_or_default().iter().map(|c| c.name))
            .chain(self.aux_decls.get(start.aux_decls..).unwrap_or_default().iter().map(|d| d.name))
            .filter(|&n| seen.insert(n)).collect();
        let records = self.effects.entries.visible_since(start.records).cloned()
            .chain(self.aux_restore.iter().skip(start.aux_registrations).filter(|r| r.suspended.is_none()).filter_map(|r| self.aux_record(&r.restore)))
            .map(RealizationRecord::Installed)
            .chain(self.new_entries.visible_since(start.pending).cloned().map(RealizationRecord::Pending))
            .collect();
        self.realized_consts.extend(consts.iter().copied());
        self.realized_by.insert(key, Realization { consts, records });
    }

    /// The realizations among the module's constants that the environment Lean code goes on with left (`held`): their
    /// entries leave the module's lists until a request replays them into the module's environment. The record
    /// layers leave with the selected environment independently of the constant lists.
    pub(in crate::elab) fn hold_realizations(&mut self, held: &[Name]) {
        for &n in held {
            self.hold_realization(n);
        }
    }

    /// Realization `n`, made on a branch the module's environment left, leaves the module's lists and stays held.
    fn hold_realization(&mut self, n: Name) {
        let held = HeldRealization {
            consts: take_named(&mut self.effects.consts, n, |c| c.name),
            aux_decls: self.aux_decls.extract_from(0, |d| d.name == n).collect(),
            aux_lemmas: self.module_aux_lemmas.extract_from(0, |l| l.name == n).collect(),
            matchers: self.module_matchers.extract_from(0, |m| m.name == n).collect(),
        };
        if !held.aux_decls.is_empty() {
            self.m.retract_pending_decide(&[n]);
        }
        self.unregister_name_prefixes(n);
        if !(held.consts.is_empty() && held.aux_decls.is_empty() && held.aux_lemmas.is_empty() && held.matchers.is_empty()) {
            self.held_realizations.insert(n, held);
        }
    }

    /// A request found the memoized realization keyed on `key`: its constants are replayed into the Lean caller's
    /// environment, and an enclosing realization's.
    pub(in crate::elab) fn note_replay(&mut self, key: Name) {
        if let Some(r) = self.realized_by.get(&key) {
            self.replayed.extend(r.consts.iter().copied());
        }
    }

    /// Realized constant `n` lives in the context of constant `owner`.
    pub(in crate::elab) fn note_realization_owner(&mut self, n: Name, owner: Name) {
        if n == owner { return; }
        let owner = RealizationOwner { name: owner, installation: self.m.engine().branch_installation(owner) };
        let installation = self.m.env().index_of(n).filter(|_| !self.m.branch_hides(n));
        let owners = self.realized_for.entry(n).or_default();
        if let Some((_, previous)) = owners.iter_mut().find(|entry| entry.0 == installation) {
            if previous.name != owner.name || *previous == owner { return; }
            *previous = owner;
        } else {
            owners.push((installation, owner));
            let owned = self.realizations_of.entry(owner.name).or_default();
            if !owned.contains(&n) { owned.push(n); }
        }
        self.realization_owners_generation += 1;
    }

    fn realization_owner(&self, n: Name, installation: Option<usize>) -> Option<RealizationOwner> {
        let owners = self.realized_for.get(&n)?;
        owners.iter().find(|&&(at, _)| at == installation)
            .or_else(|| owners.iter().find(|&&(at, _)| at.is_none())).map(|&(_, owner)| owner)
    }

    /// The realized constants that leave with constants `gone`: those realized for them, and so on.
    pub(in crate::elab) fn realizations_leaving_with(&self, gone: &[Name]) -> Vec<Name> {
        let mut out: Vec<Name> = Vec::new();
        let mut todo: Vec<Name> = gone.to_vec();
        while let Some(o) = todo.pop() {
            for &r in self.realizations_of.get(&o).map(|v| v.as_slice()).unwrap_or_default() {
                if !gone.contains(&r) && !out.contains(&r) {
                    out.push(r);
                    todo.push(r);
                }
            }
        }
        out
    }

    /// Realized constants `left` are no realizations of the module any more: a request realizes them again.
    pub(in crate::elab) fn forget_realizations(&mut self, left: &[Name]) {
        for n in left {
            self.realized_consts.remove(n);
            self.branch_realized.remove(n);
            self.async_realized.remove(n);
            self.held_realizations.remove(n);
            self.realized_by.remove(n);
            if let Some(owners) = self.realized_for.remove(n) {
                self.realization_owners_generation += 1;
                for (_, owner) in owners {
                    if let Some(v) = self.realizations_of.get_mut(&owner.name) {
                        v.retain(|x| x != n);
                    }
                }
            }
        }
        self.realized_by.retain(|_, r| !r.consts.iter().any(|m| left.contains(m)));
    }

    /// The constants of the memoized realization that made `n`: the one keyed on `n`, or one that made it nested. None
    /// once a restore of the native environment took `n` back (`dropped_realized`): the next request realizes it again.
    pub(in crate::elab) fn realization_of(&self, n: Name) -> Option<std::sync::Arc<[Name]>> {
        if !self.realized_consts.contains(&n) || self.dropped_realized.contains(&n) || self.m.find(n).is_none() { return None; }
        if let Some(r) = self.realized_by.get(&n) && r.consts.contains(&n) { return Some(r.consts.clone()); }
        self.realized_by.values().find(|r| r.consts.contains(&n)).map(|r| r.consts.clone())
    }

    /// Replay the records of the memo keyed on `n` in the caller's layer, including entries awaiting publication.
    pub(in crate::elab) fn replay_realization_records(&mut self, n: Name) {
        let Some(realization) = self.realized_by.get(&n) else { return };
        for entry in realization.records.clone().iter() {
            let (RealizationRecord::Installed(r) | RealizationRecord::Pending(r)) = entry;
            if self.effects.entries.contains(r) || self.new_entries.contains(r) {
                continue;
            }
            self.install_realization_record(entry);
        }
    }

    /// Copy the records of the memo keyed on `n` into the current layer, for an environment that sees none of the
    /// layers holding them (`Environment.replayConsts` onto an environment the realization's branch is not on).
    pub(in crate::elab) fn copy_realization_records(&mut self, n: Name) {
        let Some(realization) = self.realized_by.get(&n) else { return };
        for entry in realization.records.clone().iter() {
            self.install_realization_record(entry);
        }
    }

    fn install_realization_record(&mut self, entry: &RealizationRecord) {
        match entry {
            RealizationRecord::Installed(r) => {
                self.m.add_entry(r);
                self.effects.entries.push(r.clone());
            }
            RealizationRecord::Pending(r) => self.pend_entry(r.clone()),
        }
    }

    /// Restore a held realization's records in the native request's environment layer.
    pub(in crate::elab) fn restore_held_realization(&mut self, n: Name) {
        let held = self.held_realizations.contains_key(&n);
        self.restore_realization(n);
        if held {
            self.replay_realization_records(n);
        }
    }

    /// Realized constant `n` is on the caller's branch, and its held entries are the module's again until a command
    /// exports them or leaves the environment again.
    pub(in crate::elab) fn restore_realization(&mut self, n: Name) {
        // One an earlier declaration's asynchronous proof made is this branch's now.
        if self.async_realized.contains(&n) && !self.branch_realized.contains(&n) {
            self.note_realized(n);
        }
        let Some(held) = self.held_realizations.get(&n).cloned() else { return };
        if !self.effects.consts.iter().any(|c| c.name == n) {
            // An earlier discarded command cannot put the realization on the main branch. If the first kept
            // request is in a proof, a reserved name reaches the public view through `allRealizations`.
            if self.async_proof
                && !self.async_realized.contains(&n)
                && let Some(c) = held.consts.first()
                && let Some(owner) = self.realization_owner(n, self.m.env().index_of(n))
                && self.reserved_name(n).is_some()
            {
                let export = self.realized_export(owner.name, c, false);
                if self.m.adopt_const(c, export) {
                    self.note_realized(n);
                }
            }
            self.effects.consts.extend(held.consts);
        }
        if !self.aux_decls.iter().any(|d| d.name == n) { self.aux_decls.extend(held.aux_decls); }
        if !self.module_aux_lemmas.iter().any(|l| l.name == n) { self.module_aux_lemmas.extend(held.aux_lemmas); }
        if !self.module_matchers.iter().any(|m| m.name == n) { self.module_matchers.extend(held.matchers); }
    }
}

/// An entry of Lean's `auxLemmasExt`: the lemma and its key's flags besides the statement, whether it was made outside
/// the exporting context and whether it was to be tagged `@[defeq]`.
#[derive(Clone, Copy)]
pub struct AuxLemma {
    pub name: Name,
    pub ty: Expr,
    pub private: bool,
    pub defeq: bool,
    /// The host made it: its statement was written without metadata.
    pub adopted: bool,
}

impl<C: Core> Elab<C> {
    /// `f` with the simp sets' scope here: the namespaces whose scoped entries are active and the module being
    /// elaborated.
    pub(crate) fn with_simp_scope<T>(&self, f: impl FnOnce(&crate::info::SimpScope) -> T) -> T {
        let active = |ns: Name| self.scope.active.contains(&ns);
        f(&crate::info::SimpScope { active: &active, current: self.m.current_module() })
    }
}

/// Return the pages of memory this process has freed to the system (mimalloc's `mi_collect(true)`), those of the
/// segments threads that ended left behind included: freed memory otherwise stays committed until the allocator next
/// works on its pages, which a process that then mostly waits does not.
pub(crate) fn return_freed_memory() { crate::kernel::worker::collect_pages(); }

pub(crate) fn allocator_after_fork() { crate::kernel::worker::allocator_after_fork(); }
