//! The interface between the elaborator and a core: what the elaborator asks of `MetaM`.
//!
//! Terms cross the interface as `Expr` handles into the shared hash-consed store, which also
//! holds names and levels; the environment and the elaboration data are shared as well. Everything
//! else is the core's own: the metavariable context, the local contexts, saved states and any
//! internal representation of terms. A core quotes back to `Expr` only what the elaborator asks
//! for (results, assignments, declarations).
use crate::env::{Const, Env, Kind, Store};
use crate::expr::{BI, Expr};
use crate::info::Info;
use crate::known::Known;
use crate::level::{Level, Levels};
use crate::meta::defeq::{Cfg, FunInfo};
use crate::meta::{Ctx, Delayed, FVarDecl, MKind, MVarDecl, Meta, Opts, R, Saved, Snap, Transparency};
use crate::name::Name;
use num_bigint::BigUint;

/// Native recursion accounting, with a limit supplied by the active Lean reader when there is one.
#[derive(Clone, Copy, Default)]
pub struct RecursionDepth {
    pub(crate) current: u32,
    pub(crate) limit: Option<u32>,
}

impl RecursionDepth {
    pub(crate) fn enter(&mut self, option_limit: u32) -> R<()> {
        if let Some(pending) = crate::meta::take_pending() {
            return Err(pending.raise());
        }
        if !self.try_enter(option_limit) {
            return Err(crate::meta::Runtime::limit(crate::meta::RuntimeLimit::RecDepth, crate::meta::MAX_REC_DEPTH_MESSAGE).raise());
        }
        Ok(())
    }
    /// One level deeper, unless the limit or the native stack is reached: for a step that cannot fail, which records
    /// the limit itself (`Timeout::RecDepth`).
    pub(crate) fn try_enter(&mut self, option_limit: u32) -> bool {
        let limit = self.limit.unwrap_or(option_limit);
        if (limit != 0 && self.current == limit) || self.current == u32::MAX || !crate::stack::ok() {
            return false;
        }
        self.current += 1;
        true
    }
}

pub trait Core: 'static {
    /// A saved state of the metavariable context, to return to.
    type Saved: Clone;
    /// The changes since a saved state, to re-establish them later.
    type Snap: Clone;
    /// A state of the metavariable context that stays reachable while held.
    type Point: Clone;

    /// Declaration-time native environment and a fresh, discarded realization context.
    fn realization_environment(&mut self, imported: bool) -> crate::meta::realize::Environment;
    fn fork_realization(&mut self, env: &crate::meta::realize::Environment) -> Self;
    fn restore_realization(&mut self, inner: Self);
    /// A module `root` of no constants whose imports are `imports` (each a module, public, all and meta), for a running
    /// program's `importModules`: the native environment of its view, the view (as `Meta::module_view` gives it) and
    /// its import order (`Meta::module_import_order`). An import not among the modules, or imports that reach the
    /// build's current module, are refused. A `module` root imports at the server level when `server` holds.
    fn import_root(&mut self, root: Name, imports: &[(Name, bool, bool, bool)], is_module: bool, server: bool) -> Result<ImportRoot, ImportRootError>;
    /// The engine itself.
    fn engine(&mut self) -> &mut Meta;
    /// An engine of `of`'s names and known constants holding nothing else, to hold another engine's data while that
    /// one lends it (`std::mem::swap` with [`Core::engine`]).
    fn vacant(of: &Meta) -> Self;
    /// A persistent environment checkpoint, independent of metavariable assignments.
    fn environment_checkpoint(&self) -> crate::meta::realize::Checkpoint;
    /// Equal stamps around a computation: it changed neither the environment nor its checkpointed metadata.
    fn environment_stamp(&self) -> (usize, u64, u64, usize);
    /// Declarations and overlay records appended since a checkpoint, to resume the suspended branch.
    fn branch_entries(&self, base: &crate::meta::realize::Checkpoint) -> crate::meta::realize::BranchEntries;
    fn resume_branch_entries(&mut self, entries: &crate::meta::realize::BranchEntries);
    /// Restore the environment; whether its constants, metadata or module views changed.
    fn restore_environment(&mut self, saved: &crate::meta::realize::Checkpoint) -> bool;

    // Shared data.
    fn st(&mut self) -> &mut Store;
    fn st_ref(&self) -> &Store;
    fn env(&self) -> &Env;
    fn info(&self) -> &Info;
    fn info_mut(&mut self) -> &mut Info;
    fn k(&self) -> &Known;
    fn n(&mut self, s: &str) -> Name;
    fn fresh_name(&mut self, base: &str) -> Name;
    /// A constant visible to the elaborator (not the declaration being elaborated).
    fn find(&self, n: Name) -> Option<&Const>;
    /// Whether `find(n)` would return `Some(_)`, without decoding lazy constants.
    fn contains(&self, n: Name) -> bool { self.find(n).is_some() }
    /// The same lookup in the kernel's environment, including kernel-only installations.
    fn find_kernel(&self, n: Name) -> Option<&Const>;
    fn contains_kernel(&self, n: Name) -> bool { self.find_kernel(n).is_some() }
    /// See `Meta::resolve`.
    fn resolve(&self, n: Name) -> Option<crate::meta::Resolved<'_>>;
    /// See `Meta::resolve_kernel`.
    fn resolve_kernel(&self, n: Name) -> Option<crate::meta::Resolved<'_>>;
    /// See `Meta::materialize`.
    fn materialize<'a>(&'a self, r: crate::meta::Resolved<'a>) -> &'a Const;
    /// Whether installation `i` is kernel-only in the current module.
    fn is_kernel_only(&self, i: usize) -> bool;
    /// Whether installation `i` is an asynchronous theorem whose `commitConst` was never reached.
    fn is_commit_abandoned(&self, i: usize) -> bool;
    fn const_kind(&self, n: Name) -> Option<&Kind>;
    fn is_hidden(&self, n: Name) -> bool;
    /// See `Meta::branch_hides`.
    fn branch_hides(&self, n: Name) -> bool;
    /// See `Meta::sees_name_in_view`.
    fn sees_name_in_view(&self, n: Name) -> bool;
    /// See `Meta::suspend_branch_view`.
    fn suspend_branch_view(&mut self) -> bool;
    /// See `Meta::suspend_branch_view`.
    fn resume_branch_view(&mut self, viewing: bool);
    /// See `Meta::branch_take_up`.
    fn branch_take_up(&mut self, n: Name);
    /// See `Meta::replace_branch_view`.
    fn replace_branch_view(&mut self, hidden: crate::meta::BranchView) -> crate::meta::BranchState;
    fn swap_branch_view(&mut self, saved: &mut crate::meta::BranchState);
    /// See `Meta::finds_imported`.
    fn finds_imported(&self, n: Name) -> bool;
    /// See `Meta::find_revision`.
    fn find_revision(&self) -> (&crate::meta::Found, crate::meta::FindRevision);
    /// `Store::abstract_fvars_at`, skipping subterms whose free variables are all older than `xs`.
    fn abstract_fvars_newer_at(&mut self, e: Expr, off: u32, xs: &[u32]) -> Expr {
        self.st().abstract_fvars_at(e, off, xs)
    }
    /// `abstract_fvars_newer_at` with caller-precomputed `lower_bound` and a reusable traversal cache.
    fn abstract_fvars_with_cache(
        &mut self, e: Expr, off: u32, xs: &[u32], lower_bound: u32, cache: &mut Option<Box<crate::env::TCache>>,
    ) -> Expr {
        let _ = (lower_bound, cache);
        self.abstract_fvars_newer_at(e, off, xs)
    }
    /// Cached upper bound on `Expr.0` of every `E::FVar` subterm in `e`, if known.
    fn fvbound_get(&self, _e: Expr) -> Option<u32> {
        None
    }
    /// Whether a constant named `n` is in the current module's import closure or the module itself.
    fn sees_name(&self, n: Name) -> bool;
    /// The kernel's verdicts on the declarations `names` now: the pending declarations submitted, the checks waited
    /// for (`BuildKernel::finish`), and the refusals of `names` taken (the others stay for the module's kernel mark).
    /// Submit the declarations waiting in this environment's kernel queue. Their diagnostics remain available
    /// to the commands that declared them.
    fn submit_pending_kernel_declarations(&mut self) -> R<()>;
    fn kernel_refusals_of(&mut self, names: &[Name]) -> R<Vec<crate::kernel::worker::Refusal>>;
    /// The checked view of a rejected declaration, including when the kernel has no replacement.
    fn checked_kernel_replacement(&mut self, n: Name) -> R<Option<Option<Const>>>;
    /// See `BuildKernel::refuse`: a declaration the elaborator refuses before the kernel sees it.
    fn kernel_refuse(&mut self, n: Name, message: String, fallback: crate::kernel::worker::Fallback, replacement: Option<crate::env::Const>);
    /// See `Meta::loaded_copy`.
    fn loaded_copy(&self, n: Name) -> Option<usize>;
    /// Starts a computation whose result may be shared with later declarations, ended by `shared_end` with
    /// the mark returned (these nest).
    fn shared_begin(&mut self) -> bool;
    /// Ends the computation `shared_begin` started: the record of the constants this declaration has looked up,
    /// under which its result may be shared, or `None` when it tried to look up the hidden target.
    fn shared_end(&mut self, mark: bool) -> Option<crate::meta::Found>;
    /// Whether a result shared under `found` may be used in this declaration.
    fn shared_readable(&self, found: &crate::meta::Found) -> bool;
    /// Whether a result shared under `found` that read no auxiliary declaration of the declaration that made it may be
    /// used in this declaration: no hidden constant is among the constants that declaration looked up.
    fn shared_readable_without_aux(&self, found: &crate::meta::Found) -> bool;
    fn is_structure_like(&self, n: Name) -> Option<(Name, u32, u32)>;
    fn one_ctor_induct(&self, n: Name) -> Option<(Name, u32, u32)>;

    // The declaration being elaborated.
    fn reset(&mut self);
    /// `reset` of a declaration's settings only, its terms, contexts and metavariables kept.
    fn reset_settings(&mut self);
    /// Hide the declaration being elaborated and the constants its command added (the target first).
    fn set_hidden(&mut self, hidden: &[Name]);
    /// Add an auxiliary declaration the current declaration's elaboration made: `find` returns it, ahead of the
    /// hidden stock constant of the same name, until `reset`.
    fn add_aux(&mut self, c: Const, export: crate::modules::Exported);
    fn add_staged_aux(&mut self, c: Const, export: crate::modules::Exported, check: crate::meta::aux::Check);
    /// The auxiliary declarations' count, and their prefix of that count again.
    fn aux_len(&self) -> usize;
    /// Auxiliary constants in declaration order, including shadowed entries.
    fn aux_constants(&self) -> impl DoubleEndedIterator<Item = &Const>;
    /// The auxiliary declarations from the `n`-th on.
    fn truncate_aux(&mut self, len: usize);
    /// Add a constant a command's elaboration made (Lean's `addDecl`), for the rest of the run: `find` sees it at
    /// once, and importers that do not see the module's private part see it as `export` says.
    fn add_const(&mut self, c: Const, export: crate::modules::Exported);
    /// Add a refused preliminary constant while binding its already-checked kernel replacement axiom.
    fn add_const_held(&mut self, c: Const, export: crate::modules::Exported, replacement: Const);
    /// Register the structural pre-definition from which unfolding equations are stated.
    fn register_structural_eqn(&mut self, name: Name, info: crate::env::StructuralEqnInfo);
    /// Register `name`'s well-founded recursion information (`WF.eqnInfoExt`), its expressions made persistent.
    fn register_wf_eqn(&mut self, name: Name, info: crate::env::WfEqnInfo);
    /// Roll back the current module's additions and adoptions that Lean dropped with its environment.
    /// The kernel retracts the layers containing these declarations and checks their retained members again.
    fn forget_consts(&mut self, names: &[Name]) -> Result<(), String>;
    /// The current module's constant of name `n` is its earlier installation at index position `kept` again (none when
    /// that one is not indexed): the later one leaves the index and the kernel, which checks the earlier one again.
    /// Returns whether the later installation contributed a module entry.
    fn repoint_const(&mut self, n: Name, kept: Option<u32>) -> Result<bool, String>;
    /// Take up `c`, realized by the current module, as an identical constant another module added (`Meta::adopt_const`).
    fn adopt_const(&mut self, c: &Const, export: crate::modules::Exported) -> bool;
    /// The declarations of `n`'s well-founded recursion clique, when an import defined `n` by it (Lean's
    /// `WF.eqnInfoExt`).
    fn wf_decl_names(&self, n: Name) -> Option<&[Name]>;
    #[inline]
    fn env_get(&self, n: Name) -> Option<&Const> { self.env().get(self.st_ref(), n) }
    #[inline]
    fn env_at(&self, i: usize) -> &Const { self.env().at(self.st_ref(), i) }
    #[inline]
    fn const_value(&self, c: &Const) -> Option<Expr> { self.env().value(self.st_ref(), c) }
    #[inline]
    fn thm_value(&self, v: &crate::env::LazyExpr) -> Expr { self.env().thm_value(self.st_ref(), v) }
    #[inline]
    fn wf_info(&self, n: Name) -> Option<&crate::env::WfEqnInfo> { self.env().wf_get(self.st_ref(), n) }
    #[inline]
    fn structural_info(&self, n: Name) -> Option<&crate::env::StructuralEqnInfo> { self.env().structural_get(self.st_ref(), n) }

    /// `Meta::adopt_stand_in_realization`.
    fn adopt_stand_in_realization(&mut self, c: &Const, export: crate::modules::Exported) -> bool;
    /// Lean's `addDecl` of an inductive block (its types and constructors): checked by the kernel at once, then its
    /// types, constructors and the kernel's recursors added as `add_const` adds constants (see
    /// `Meta::declare_inductive`).
    fn declare_inductive(&mut self, block: &[Const], nested: crate::env::NestedRecursors) -> Result<(), String>;
    /// Lean's `computeSynthOrder` of the instance `decl` (see `Meta::compute_synth_order`).
    fn compute_synth_order(&mut self, decl: Name, strict: bool, trace: bool) -> R<crate::meta::synth_order::SynthOrder>;
    /// Lean's synchronous `addDecl` check of declarations a command publishes next, with a kernel attached: checked
    /// once and kept by the kernel unless `retract_declarations` takes them back (`BuildKernel::check_tentative`).
    fn check_declarations(&mut self, cs: &[&Const]) -> R<()> {
        let limits = crate::kernel::worker::Limits::from_options(self.opts());
        self.check_declaration_batch(cs, false, &limits)
    }
    /// Check and keep a batch. An explicit mutual block contains precisely the submitted definitions.
    fn check_declaration_batch(&mut self, cs: &[&Const], mutual: bool, limits: &crate::kernel::worker::Limits) -> R<()>;
    /// Check a closed, safe, standalone `decide +kernel` auxiliary theorem and keep it in an owned pending
    /// layer until identical publication consumes it or an intervening operation/scope exit retracts it.
    fn check_pending_decide(&mut self, c: &Const) -> R<()>;
    /// Retract owned pending `decide +kernel` layers whose names are in `names`.
    fn retract_pending_decide(&mut self, names: &[Name]);
    /// Retract all unconsumed owned pending `decide +kernel` layers.
    fn retract_all_pending_decide(&mut self);
    /// The kernel heartbeat budget of declarations checked after their command, keyed by their installation.
    fn limit_pending_declarations(&mut self, names: &[Name], heartbeats: u64, max_rec_depth: u32);
    /// Check a declaration against its live auxiliary prefix without publishing either. The auxiliary
    /// declarations are still owned by the surrounding term elaboration.
    fn check_staged_declaration_batch(&mut self, prefix: &[(Const, crate::kernel::worker::CheckLimit)], cs: &[&Const], mutual: bool, limits: &crate::kernel::worker::Limits) -> R<()>;
    /// Take back declarations `check_declarations` checked that will not be published.
    fn retract_declarations(&mut self, names: &[Name]) -> R<()>;
    /// The current module's constants `names`, which Lean code that went back from their environments declares again:
    /// the kernel takes them back and does not check them, the native index keeping them for the environments that
    /// have them.
    fn supersede_consts(&mut self, names: &[Name]) -> R<()>;
    /// The kernel holds `replacement` (`addAsAxiom`'s axiom) for the current module's constant of its name, a refused
    /// declaration Lean's environment keeps (`BuildKernel::hold`).
    fn kernel_holds(&mut self, replacement: Const);
    fn kernel_omit(&mut self, name: Name);
    /// See `Meta::abandon_commit`.
    fn abandon_commit(&mut self, name: Name);
    /// The structured exception of the last declaration the kernel refused, once.
    fn take_kernel_report(&mut self) -> Option<crate::kernel::report::Report>;
    /// Take up a record of `TermElab.lean meta` the current module adds (Lean's `modifyEnv` on an extension), in
    /// force at once.
    fn add_entry(&mut self, r: &crate::record::Record);
    /// Whether the current module's `extraModUses` has the dependency on `module` (exported, `meta`).
    fn has_extra_mod_use(&self, module: crate::name::Name, exported: bool, meta: bool) -> bool;
    /// The current module's `extraModUses`: the dependencies' modules, whether exported and whether `meta`.
    fn extra_mod_uses(&self) -> Vec<(crate::name::Name, bool, bool)>;
    /// Whether the current module's `indirectModUseExt` entries have attribute `kind` on declaration `decl`.
    fn has_indirect_mod_use(&self, decl: crate::name::Name, kind: &str) -> bool;
    /// Lean's `modifyEnv` or `setEnv` in `MetaM`, which drops the `Meta` caches, the `synthInstance` cache among them.
    fn meta_env_modified(&mut self);
    /// Log a record for the meta layer's states of the current module, in force for Lean code from now on
    /// (`Meta::log_entry`); return the layer that takes it for `add_logged_entry`.
    fn log_entry(&mut self, r: &crate::record::Record) -> crate::record::RecordLayer;
    /// `add_entry` of a record `log_entry` logged.
    fn add_logged_entry(&mut self, layer: crate::record::RecordLayer, r: &crate::record::Record);
    /// `add_entry` of a record whose entry the meta layer's extension state already holds (Lean code made it).
    fn add_held_entry(&mut self, r: &crate::record::Record);
    /// Take records in Lean environment layer `layer` from now on (`Meta::enter_record_layer`).
    fn enter_record_layer(&mut self, layer: crate::record::RecordLayer) -> (crate::record::RecordLayer, bool);
    /// Go back to the layer `enter_record_layer` left: whether the layer it entered took a record.
    fn leave_record_layer(&mut self, outer: (crate::record::RecordLayer, bool)) -> bool;
    /// Select the layers whose records the caller's environment sees.
    fn would_select_record_layers(&self, visibility: &dyn Fn(crate::record::RecordLayer) -> Option<bool>) -> bool;
    fn select_record_layers(&mut self, visibility: &dyn Fn(crate::record::RecordLayer) -> Option<bool>) -> bool;
    /// The records taken so far are the module's.
    fn settle_record_layers(&mut self);
    /// The layer a native scope's local entry is taken in from now on (`Meta::local_entry_layer`).
    fn local_entry_layer(&mut self) -> crate::record::RecordLayer;
    /// Register a local simp record down to its delimiting section.
    fn add_local_simp_entry(&mut self, r: &crate::record::Record, depth: usize);
    /// The local simp entries of the scopes from `depth` on end (`Info::leave_local_simp_scope`).
    fn leave_local_simp_scope(&mut self, depth: usize);
    /// Simp set `n` as the current declaration sees it.
    fn simp_set(&self, n: Name) -> Option<crate::info::SimpSetView<'_>>;
    /// The module being elaborated, if any.
    fn current_module(&self) -> Option<u32>;
    /// The simp attribute's `erase` from simp set `set` (`attribute [-simp]`, Lean's `SimpTheorems.erase` then
    /// `modifyState`) of the declarations and directions `origins` ([`crate::info::SimpSetView::erase_origins`]), in
    /// force until the scope at `depth` ends.
    fn erase_simp(&mut self, set: Name, origins: Vec<(Name, bool)>, depth: usize);
    /// The open namespaces, the local instances with their priorities in the order they were added, and the
    /// erased instances.
    fn set_instance_scope(&mut self, scope: &crate::info::InstanceScope);
    fn set_unification_hint_scope(&mut self, hints: &crate::info::UnificationHintScopes);
    fn set_reducibility_scope(&mut self, scope: &crate::info::RedScope);
    fn note_aux_reducibility(&mut self, name: Name, red_before: u64);
    fn reconcile_aux_reducibility(&mut self, red_before: u64, changed: &[Name]);
    fn stash_xcache(&mut self) -> crate::meta::xcache::XCache;
    fn restore_xcache(&mut self, xcache: crate::meta::xcache::XCache);

    /// Bring into force what the environment of Lean code calling the engine has beyond the module's: the simp
    /// records `simp`, `defeq`/`backward_defeq` tags `defeq_tags`, the other records `other`, and the scoped extension
    /// views, until `exit_entries` brings the engine's back.
    fn enter_entries(&mut self, simp: &std::sync::Arc<[crate::record::Record]>, defeq_tags: &std::sync::Arc<[(bool, Name)]>,
        other: &[crate::record::Record],
        instances: Option<&std::sync::Arc<crate::info::InstanceViewChange>>,
        hints: Option<&crate::info::UnificationHintView>, reducibility: &[(Name, crate::info::Red)],
    ) -> EntriesSaved;
    /// Bring the engine's entries back, with the records the native run added since `enter_entries`.
    fn exit_entries(&mut self, saved: EntriesSaved);
    /// Stamp identifying the active overlay and entry state for nested overlay deduplication.
    fn overlay_stamp(&self) -> (u64, u64, u64, usize, usize);
    fn opts(&self) -> &Opts;
    fn opts_mut(&mut self) -> &mut Opts;
    /// The project's options, which a command's scope options are set over.
    fn project_opts(&self) -> Opts;
    fn reset_command_caches(&mut self);
    fn enter_smart_unfolding(&mut self, enabled: bool) -> Option<Box<crate::meta::SmartUnfoldingSaved>>;
    fn exit_smart_unfolding(&mut self, saved: Option<Box<crate::meta::SmartUnfoldingSaved>>);
    fn reduction_diagnostics(&mut self) -> &mut crate::meta::diagnostics::Reduction;
    fn cfg_mut(&mut self) -> &mut Cfg;
    /// Whether the trace class `class` is on.
    fn trace_enabled(&self, class: crate::meta::trace::Class) -> bool;
    /// `Meta::trace_open`.
    fn trace_open(&mut self, class: crate::meta::trace::Class) -> Option<usize>;
    /// `Meta::trace_close`.
    fn trace_close(&mut self, class: crate::meta::trace::Class, from: usize, data: crate::meta::msg_data::MsgData, ok: bool);
    /// A trace leaf of `class`.
    fn trace_data(&mut self, class: crate::meta::trace::Class, data: crate::meta::msg_data::MsgData);
    /// Periodic checks of Lean's heartbeat budget and the native recursion stack.
    fn tick(&mut self) -> bool;
    /// The same checks now: Lean's `checkSystem` where Lean calls it on every step.
    fn check_system(&mut self) -> bool;
    /// The error of a heartbeat or recursion check at `site`.
    fn limit_error(&self, site: &str) -> crate::meta::Ex;
    /// `IO.getNumHeartbeats`, `IO.setNumHeartbeats`, and the start of a command's heartbeat budget.
    fn heartbeats(&mut self) -> u64;
    fn set_heartbeats(&mut self, n: u64);
    fn begin_heartbeats(&mut self);
    /// The heartbeat count the command's budget starts from.
    fn hb_core_init(&self) -> u64;
    /// Suspend the caller's budgets while an eagerly evaluated task runs in its own heartbeat context.
    fn enter_task_heartbeats(&mut self) -> crate::meta::Heartbeats;
    fn leave_task_heartbeats(&mut self, saved: crate::meta::Heartbeats);
    /// Save and restore the caller's heartbeat count and budgets around a realization.
    fn enter_realization_heartbeats(&mut self) -> crate::meta::RealizationHeartbeats;
    fn leave_realization_heartbeats(&mut self, mark: crate::meta::RealizationHeartbeats);
    /// Import work, which no command's count includes, begins and ends.
    fn import_work_begin(&mut self) -> crate::meta::ImportMark;
    fn import_work_end(&mut self, mark: crate::meta::ImportMark);

    // Local contexts.
    fn diagnostic_reader(&mut self) -> crate::meta::projection::DiagnosticReader;
    fn project_diagnostic(&mut self, reader: &crate::meta::projection::DiagnosticReader, roots: &[Expr]) -> crate::meta::projection::DiagnosticContext;
    fn tactic_version(&mut self) -> crate::meta::projection::TacticVersion;
    fn project_tactic_version(&mut self, version: &crate::meta::projection::TacticVersion, history: &mut crate::meta::projection::History, roots: Vec<Expr>, locals: &[Ctx]) -> crate::meta::projection::Metavariables;
    fn lctx(&self) -> Ctx;
    fn set_lctx(&mut self, c: Ctx);
    /// Re-enter an existing local declaration `fvar` in the current context (Lean's `withExistingLocalDecls`).
    fn push_existing_local(&mut self, fvar: u32) -> Ctx;
    fn fdecl(&self, x: u32) -> &FVarDecl;
    /// Mark free variable `x` as an implementation detail (Lean's `LocalDeclKind.implDetail`).
    fn set_local_kind(&mut self, x: u32, kind: crate::meta::LocalKind);
    /// Replace the type and value of `x`'s declaration (Lean's `LocalContext.modifyLocalDecl`); returns the old ones.
    fn set_local_type_value(&mut self, x: u32, ty: Expr, val: Option<Expr>) -> (Expr, Option<Expr>);
    /// The fresh names Lean's implementation of the engine's work so far would have drawn (`Meta::lean_fresh`).
    fn lean_fresh(&self) -> u64;
    /// Count `n` more fresh names that Lean's implementation of the engine's current work draws.
    fn draw_lean_fresh(&mut self, n: u64);
    fn fvar_id(&self, e: Expr) -> u32;
    fn push_local(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool) -> Expr;
    /// Extend the current context with a local Lean code declared (`Meta::push_lean_local`).
    fn push_lean_local(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: crate::meta::LocalKind) -> Expr;
    /// Extend the current context with a replacement declaration of `x` from `original`.
    fn push_local_alias(&mut self, original: Ctx, x: u32, ty: Expr, val: Option<Expr>, nondep: bool) -> Expr;
    /// Introduce a source binder with Lean’s `LocalDeclKind.ofBinderName`.
    fn push_binder(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool) -> Expr;
    /// Introduce an implementation-detail local (`LocalDeclKind.implDetail`).
    fn push_impl_detail(&mut self, name: Name, ty: Expr, val: Option<Expr>, nondep: bool) -> Expr;
    fn push_local_raw(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI) -> Expr;
    fn ctx_fvars(&self, c: Ctx) -> Vec<u32>;
    /// Whether variable `x` is in context `c`, and how many variables `c` has.
    fn ctx_contains(&self, c: Ctx, x: u32) -> bool;
    fn local_fvar(&self, c: Ctx, x: u32) -> Option<u32>;
    /// `Meta::local_index`.
    fn local_index(&self, ctx: Ctx, x: u32) -> Option<u32>;
    fn fvars_in_context(&mut self, c: Ctx, e: Expr) -> Expr;
    fn ctx_len(&self, c: Ctx) -> u32;
    fn ctx_find_name(&mut self, c: Ctx, name: Name) -> Option<u32>;
    /// The last declaration of `c` and its persistent prefix.
    fn ctx_tail(&self, c: Ctx) -> Option<(Ctx, u32)>;
    fn ctx_insts(&self, c: Ctx) -> Vec<u32>;
    fn ctx_erase(&mut self, c: Ctx, xs: &[u32]) -> Ctx;
    /// The context with the types after `base` stripped of binder annotations.
    fn cleanup_lctx_types(&mut self, c: Ctx, base: Ctx) -> Ctx;
    /// A free variable without a declaration (`meta::UNDECLARED`), `name` in Lean's errors.
    fn undeclared_fvar(&mut self, name: Name) -> Expr;
    /// Give the undeclared free variable `x` its declaration, added to the current context.
    fn declare_fvar(&mut self, x: u32, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: crate::meta::LocalKind);
    /// A metavariable without a declaration, `name` in Lean's errors.
    fn undeclared_mvar(&mut self, name: Name) -> Expr;
    /// A universe metavariable without a declaration (never assignable until one comes).
    fn undeclared_lmvar(&mut self, order: crate::meta::LMVarOrder) -> Level;
    /// The context `c` extended by the existing fvar `x` under the user name `name`.
    fn ctx_push(&mut self, c: Ctx, x: u32, name: Name) -> Ctx;
    /// The fvars of `c` with their user names in it, oldest first.
    fn ctx_named(&self, c: Ctx) -> Vec<(u32, Name)>;
    /// The user name of fvar `x` in context `c`.
    fn local_name(&self, c: Ctx, x: u32) -> Name;
    /// `c` extended by `x` under the user name `name` and binder info `bi` (`Meta::push_named_bi`).
    fn ctx_push_bi(&mut self, c: Ctx, x: u32, name: Name, bi: crate::expr::BI) -> Ctx;
    /// The binder info of `x` in context `c` (`Meta::local_bi`).
    fn local_bi(&self, c: Ctx, x: u32) -> crate::expr::BI;

    // Metavariables.
    fn new_mvar(&mut self, ty: Expr, kind: MKind) -> Expr;
    /// `forallMetaTelescopeReducing`: `t`'s binders as fresh metavariables, with their binder kinds, and the rest.
    fn meta_telescope_reducing(&mut self, t: Expr) -> R<(Vec<Expr>, Vec<BI>, Expr)> {
        let mut xs = Vec::new();
        let mut bis = Vec::new();
        let mut start = 0;
        let mut body = t;
        loop {
            while let crate::expr::E::Pi(n, bi, d, b) = self.st_ref().get(body) {
                let domain = self.st().instantiate_rev(d, &xs[start..]);
                let kind = if bi == BI::Inst { MKind::Synthetic } else { MKind::Natural };
                xs.push(self.new_mvar_named(domain, kind, n));
                bis.push(bi);
                body = b;
            }
            let target = self.st().instantiate_rev(body, &xs[start..]);
            body = self.whnf(target)?;
            if !matches!(self.st_ref().get(body), crate::expr::E::Pi(..)) { return Ok((xs, bis, target)); }
            start = xs.len();
        }
    }

    /// A metavariable with the user name (a goal's tag) `name`.
    fn new_mvar_named(&mut self, ty: Expr, kind: MKind, name: Name) -> Expr;
    fn set_mvar_kind(&mut self, m: u32, kind: MKind);
    fn set_mvar_user_name(&mut self, m: u32, name: Name);
    /// Declare `m` anew with the local context `c`.
    fn set_mvar_lctx(&mut self, m: u32, c: Ctx);
    /// Whether `e` and `p` have the same `HeadIndex` and the same number of arguments.
    fn same_head(&mut self, e: Expr, p: Expr) -> bool;
    fn find_user_mvar(&self, name: Name) -> Option<u32>;
    fn synthetic_hole(&mut self, name: Name, expected: Option<Expr>) -> R<Expr>;
    fn new_type_mvar(&mut self) -> Expr;
    fn new_lmvar(&mut self) -> Level;
    fn new_lean_lmvar(&mut self, order: crate::meta::LMVarOrder) -> Level;
    /// Lean's `hasAssignableMVar`.
    fn has_assignable_mvar(&self, e: Expr) -> bool;
    fn mdecl(&self, m: u32) -> &MVarDecl;
    fn instantiate_mvar_decl_mvars(&mut self, m: u32);
    /// Declare metavariable `m` anew (`Meta::redeclare_mvar`).
    fn redeclare_mvar(&mut self, m: u32, ty: Expr, lctx: Ctx, kind: MKind, depth: u32, user_name: Name);
    /// Set `m`'s `MetavarDecl.numScopeArgs` (`Meta::set_num_scope_args`).
    fn set_num_scope_args(&mut self, m: u32, n: u32);
    /// Declare universe metavariable `m` anew at `depth` (`Meta::redeclare_lmvar`).
    fn redeclare_lmvar(&mut self, m: u32, depth: u32);
    /// The depth universe metavariable `m` is declared at.
    fn lmvar_depth(&self, m: u32) -> u32;
    /// The number of metavariables created so far in this declaration (Lean's `mvarCounter`).
    fn num_mvars(&self) -> usize;
    fn num_lmvars(&self) -> usize;
    /// Revision of assignment presence, including delayed assignments and saved-state restores.
    fn assignment_revision(&self) -> u64;
    /// Metavariables assigned since `s` was saved, a superset of those assigned now and not then, when they are at
    /// most `limit` trail entries (`Meta::assigned_since`).
    fn assigned_since(&self, s: &Self::Saved, limit: usize) -> Option<Vec<u32>>;
    fn lassigned_since(&self, s: &Self::Saved, limit: usize) -> Option<Vec<u32>>;
    /// The assignment of `m`, if `m` exists and is assigned.
    fn assignment(&self, m: u32) -> Option<Expr>;
    fn is_assigned(&self, m: u32) -> bool;
    fn is_assignable(&self, m: u32) -> bool;
    fn delayed(&self, m: u32) -> Option<&Delayed>;
    fn assign_delayed(&mut self, m: u32, fvars: Vec<u32>, pending: u32);
    fn assign(&mut self, m: u32, v: Expr);
    /// Assign after checking the candidate against the metavariable's local context and occurs check.
    fn checked_assign(&mut self, m: u32, value: Expr) -> R<bool>;
    /// Lean's low-level assignment update, including replacement, restored by saved states and snapshots.
    fn set_assignment(&mut self, m: u32, v: Expr);
    fn lassignment(&self, m: u32) -> Option<Level>;
    fn is_lassignable(&self, m: u32) -> bool;
    fn lassign_set(&mut self, m: u32, l: Level) { self.set_level_assignment(m, Some(l)) }
    fn set_level_assignment(&mut self, m: u32, value: Option<Level>);
    fn occurs_mvar(&mut self, m: u32, e: Expr) -> bool;
    fn get_mvars(&mut self, e: Expr) -> Vec<u32>;
    fn collect_mvars(&mut self, e: Expr) -> Vec<u32>;
    fn new_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T;
    fn mctx_depth(&self) -> u32;
    fn set_level_floor(&mut self, depth: u32);
    fn level_floor(&self) -> u32;
    /// Identity of the innermost native metavariable depth scope, if any.
    fn native_mctx_scope(&self) -> Option<u64>;
    fn has_native_mctx_scope(&self, scope: u64) -> bool;
    /// Enter `withIncRecDepth`: one level deeper, or the `maxRecDepth` error at the limit.
    fn inc_rec_depth(&mut self) -> crate::meta::R<()>;
    /// Leave a level `inc_rec_depth` entered.
    fn dec_rec_depth(&mut self);
    fn recursion_depth(&self) -> RecursionDepth;
    /// Install the caller's recursion context and return the enclosing context.
    fn replace_recursion_depth(&mut self, depth: RecursionDepth) -> RecursionDepth;
    /// The core heartbeat budget (`Core.Context.initHeartbeats` and `maxHeartbeats`, in heartbeats) replaced, the
    /// earlier one returned: a Lean caller's, which `withCurrHeartbeats` may have restarted.
    fn replace_core_budget(&mut self, budget: (u64, u64)) -> (u64, u64);
    fn enter_depth_scope(&mut self) -> crate::meta::DepthScope;
    fn exit_depth_scope(&mut self, scope: crate::meta::DepthScope);
    /// Change the current depth without saving or restoring metavariable state.
    fn set_mctx_depth(&mut self, depth: u32);
    fn enter_depth(&mut self) -> u32 {
        let saved = self.level_floor();
        let depth = self.mctx_depth() + 1;
        self.set_mctx_depth(depth);
        self.set_level_floor(depth);
        saved
    }
    fn exit_depth(&mut self, saved: u32) {
        self.set_mctx_depth(self.mctx_depth().checked_sub(1).expect("metavariable context depth underflow"));
        self.set_level_floor(saved);
    }
    fn save(&self) -> Self::Saved;
    fn restore(&mut self, s: Self::Saved);
    /// Undo what happened since `p` (a `Point`), the metavariables made since included.
    fn restore_point(&mut self, p: Self::Point);
    /// Restore temporary metavariables to `p` while retaining tracked zeta-delta reductions.
    fn restore_point_preserving_zeta(&mut self, p: Self::Point);
    /// `Meta::point`, `Meta::at_point`, `Meta::goto_point`, `Point::saved`.
    fn point(&mut self) -> Self::Point;
    fn at_point(&self, p: &Self::Point) -> bool;
    fn goto_point(&mut self, p: &Self::Point) -> bool;
    fn point_saved(p: &Self::Point) -> &Self::Saved;
    /// Whether a restore undid metavariable or universe metavariable `id` (`Meta::undone`).
    fn undone_mvar(&self, id: u32) -> bool;
    fn undone_lmvar(&self, id: u32) -> bool;
    /// The undone metavariable and universe metavariable IDs, with the epochs of their changes.
    fn undone_ids(&self) -> (&crate::meta::Undone, &crate::meta::Undone);
    /// `Meta::undone_below`, `Meta::grew_since`.
    fn undone_below(&self, s: &Self::Saved) -> crate::meta::UndoneBelow;
    fn grew_since(&self, s: &Self::Saved, undone: &crate::meta::UndoneBelow) -> bool;
    fn snapshot(&self, base: &Self::Saved) -> Self::Snap;
    fn goto(&mut self, base: &Self::Saved, snap: &Self::Snap);
    /// `Meta::origin`, `Meta::adopt_snapshot`.
    fn origin(&self) -> Self::Saved;
    fn adopt_snapshot(&mut self, base: &Self::Saved, snap: &Self::Snap);
    /// `Meta::new_task_registers`, `Meta::swap_task_registers`.
    fn new_task_registers(&self) -> crate::meta::TaskRegisters;
    fn swap_task_registers(&mut self, r: &mut crate::meta::TaskRegisters);
    /// `Meta::switch_task_caches`.
    fn switch_task_caches(&mut self, out: &mut crate::meta::TaskRegisters, finished: bool);
    /// `processPostponed (mayPostpone := true) (exceptionOnFailure := true)`: retry the postponed level constraints,
    /// those still stuck staying postponed; the constraint `lhs =?= rhs` that fails, if one does.
    fn retry_postponed_levels(&mut self, may_postpone: bool) -> R<Result<(), crate::meta::levels::PostponedFailure>>;
    /// The postponed level constraints, `lhs =?= rhs`.
    fn postponed_levels(&self) -> &[crate::meta::Postponed];
    fn replace_postponed_levels(&mut self, levels: Vec<crate::meta::Postponed>) -> Vec<crate::meta::Postponed>;

    // Queries.
    fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T;
    /// Run `f` with structure eta on or off (Lean's `Meta.Config.etaStruct`, `.all` or `.none`).
    fn with_eta_struct<T>(&mut self, on: bool, f: impl FnOnce(&mut Self) -> T) -> T;
    fn enter_eta_struct(&mut self, on: bool) -> Option<crate::meta::EtaSaved>;
    fn exit_eta_struct(&mut self, saved: Option<crate::meta::EtaSaved>);
    /// Run `f` with Lean's `smartUnfolding` option as `on`.
    fn with_smart_unfolding<T>(&mut self, on: bool, f: impl FnOnce(&mut Self) -> T) -> T;
    /// Run `f` with Lean's `Meta.Config.zetaDelta` as `on`, the let variables of `set` unfolding regardless
    /// (`zetaDeltaSet`).
    fn with_zeta_delta<T>(&mut self, on: bool, set: rustc_hash::FxHashSet<u32>, f: impl FnOnce(&mut Self) -> T) -> T;
    /// The current `zetaDelta` and `zetaDeltaSet`.
    fn zeta_delta_config(&self) -> (bool, rustc_hash::FxHashSet<u32>);
    /// `with_zeta_delta` in two halves, for code outside `Core`; `None` when the configuration is already that.
    fn enter_zeta_delta(&mut self, on: bool, set: rustc_hash::FxHashSet<u32>) -> Option<crate::meta::ZetaSaved>;
    fn exit_zeta_delta(&mut self, saved: Option<crate::meta::ZetaSaved>);
    /// Lean's `withTrackingZetaDelta`: `f`'s result and the let variables unfolded in it.
    fn with_zeta_delta_tracking<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (T, rustc_hash::FxHashSet<u32>);
    /// `with_zeta_delta_tracking` in two halves, for code outside `Core`.
    fn enter_zeta_tracking(&mut self) -> crate::meta::ZetaTrackSaved;
    fn exit_zeta_tracking(&mut self, saved: crate::meta::ZetaTrackSaved) -> rustc_hash::FxHashSet<u32>;
    /// Whether the running zeta-delta tracking has seen the let variable `x` unfolded.
    fn zeta_tracked_contains(&self, x: u32) -> bool;
    /// Lean's `Meta.check`.
    fn check(&mut self, e: Expr) -> R<()>;
    /// Infer `e` with the independent kernel in the current local context, rejecting metavariables and hidden constants.
    /// Lean's `Kernel.whnf` or `Kernel.isDefEq` on terms of the current local context (`Meta::kernel_query`).
    fn kernel_query(&mut self, terms: &[Expr], op: crate::kernel::Op) -> R<crate::kernel::Answer>;
    fn check_with_kernel(&mut self, e: Expr) -> R<Expr>;
    /// Lean's `hasExposedBody`: whether `n`'s body is visible to importers of its module.
    fn has_exposed_body(&self, n: Name) -> bool;
    /// Whether `n` exists in the public environment, including an axiom export without its original body.
    fn contains_public(&self, n: Name) -> bool;
    /// Lean's `getDefaultInstances`: in the public scope, only those the public environment has.
    fn default_instances(&self, class: Name) -> Vec<(Name, u32)>;
    fn transparency(&self) -> Transparency;
    fn set_transparency(&mut self, t: Transparency);
    /// The engine's `Meta.Config` as Lean's `Config.toKey` packs it, the fields the engine has no setting for at
    /// Lean's defaults.
    fn meta_config_key(&self) -> u64;
    /// Take up the Meta settings of Lean code calling the engine: the `Meta.Config` its key packs, `zetaDeltaSet`,
    /// `univApprox`, `inTypeClassResolution`, `trackZetaDelta` and `customCanUnfoldPredicate?`, until
    /// `exit_meta_config` brings the engine's back.
    fn enter_meta_config(&mut self, key: u64, zeta_set: rustc_hash::FxHashSet<u32>, univ_approx: bool, in_tc: bool, track_zeta: bool, can_unfold: Option<crate::meta::CanUnfold>) -> MetaConfigSaved;
    /// Bring back the engine's settings; the let variables `whnf` unfolded under `trackZetaDelta`.
    fn exit_meta_config(&mut self, saved: MetaConfigSaved) -> rustc_hash::FxHashSet<u32>;
    fn is_def_eq(&mut self, t: Expr, s: Expr) -> R<bool>;
    /// Run in the module's exported constant view.
    fn with_exported_lookup<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T;
    /// Look constants up in the exported view or the declaration's until `leave_view` (`Meta::enter_view`).
    fn enter_view(&mut self, exported: bool) -> Option<crate::meta::ViewSaved>;
    /// Elaborate natively in the public scope until `leave_view` (`Meta::enter_public_view`).
    fn enter_public_view(&mut self) -> Option<crate::meta::ViewSaved>;
    fn leave_view(&mut self, saved: Option<crate::meta::ViewSaved>);
    fn is_def_eq_exported(&mut self, t: Expr, s: Expr) -> R<bool>;
    fn is_level_def_eq(&mut self, lhs: crate::level::Level, rhs: crate::level::Level) -> R<bool>;
    fn full_approx_def_eq(&mut self, t: Expr, s: Expr) -> R<bool>;
    fn whnf(&mut self, e: Expr) -> R<Expr>;
    fn whnf_r(&mut self, e: Expr) -> R<Expr>;
    /// Lean's `DiscrTree.reduceDT e root`.
    fn dt_reduce(&mut self, e: Expr, root: bool) -> R<Expr>;
    fn whnf_core(&mut self, e: Expr) -> R<Expr>;
    fn whnf_forall(&mut self, e: Expr) -> R<Expr>;
    fn unfold_definition(&mut self, e: Expr) -> R<Option<Expr>>;
    /// Lean's `unfoldDefinition? (ignoreTransparency := true)`.
    fn unfold_definition_any(&mut self, e: Expr) -> R<Option<Expr>>;
    /// Lean's `reduceMatcher?`.
    fn reduce_matcher(&mut self, e: Expr) -> R<crate::meta::whnf::Matcher>;
    /// The expression of Lean's `abstractMVars`.
    fn abstract_mvars_expr(&mut self, e: Expr) -> R<Expr>;
    /// Lean's `reduceRecMatcher?`, one matcher, recursor, quotient or auxiliary recursor step.
    fn reduce_rec_matcher(&mut self, e: Expr) -> R<Option<Expr>>;
    fn infer(&mut self, e: Expr) -> R<Expr>;
    fn get_level(&mut self, ty: Expr) -> R<Level>;
    fn is_type(&mut self, e: Expr) -> R<bool>;
    fn is_type_correct(&mut self, e: Expr) -> bool;
    /// Lean's `Meta.letToHave`.
    fn let_to_have(&mut self, e: Expr) -> R<Expr>;
    fn is_class(&mut self, ty: Expr) -> R<Option<Name>>;
    fn fun_info(&mut self, f: Expr, nargs: usize) -> R<FunInfo>;
    fn instantiate_mvars(&mut self, e: Expr) -> Expr;
    fn instantiate_level(&mut self, l: Level) -> Level;
    fn normalize_level(&mut self, l: Level) -> Level;
    /// `Level.normLt u v` on the levels as they are, assigned metavariables included.
    fn level_norm_lt(&self, u: Level, v: Level) -> bool;
    fn dec_level(&mut self, l: Level) -> Option<Level>;
    fn instantiate_value(&mut self, n: Name, us: Levels) -> Option<Expr>;
    fn synth_instance(&mut self, ty: Expr) -> R<Option<Expr>>;
    fn take_meta_traces(&mut self) -> Vec<crate::meta::trace::Event>;
    /// `Meta::suspend_can_unfold`, and `exit_can_unfold` to restore what it suspended.
    fn suspend_can_unfold(&mut self) -> Option<crate::meta::CanUnfoldSaved>;
    fn resume_can_unfold(&mut self, saved: Option<crate::meta::CanUnfoldSaved>);
    /// Lean's `checkExponent` (`Meta::check_exponent`).
    fn check_exponent(&mut self, n: &BigUint, warning: bool) -> bool;
    /// The exponents refused with a warning since the last call, for the caller's message log.
    fn take_refused_exponents(&mut self) -> Vec<BigUint>;
    /// Whether `whnf` reached `maxRecDepth` (`Timeout::RecDepth`), which then no longer fails `tick`.
    fn take_rec_depth_exceeded(&mut self) -> bool;
    /// Lean's `synthPending` on metavariable `m` at `synthPendingDepth` `depth`: synthesize an instance
    /// metavariable now; whether it assigned it.
    fn synth_pending(&mut self, m: u32, depth: u32) -> R<bool>;
    /// Lean's `SynthInstance.getInstances`: the instances that may solve the class goal `ty`, in the order the
    /// search tries them last to first, each a constant at fresh universe metavariables (or a local) with the
    /// positions of the arguments the search synthesizes (`synthOrder`).
    fn instance_candidates(&mut self, ty: Expr) -> R<Vec<(Expr, smallvec::SmallVec<[u32; 6]>)>>;

    // Abstraction and telescopes.
    fn mk_lambda(&mut self, xs: &[Expr], e: Expr) -> R<Expr>;
    fn mk_forall(&mut self, xs: &[Expr], e: Expr) -> R<Expr>;
    fn mk_binding(&mut self, lambda: bool, xs: &[u32], e: Expr, used_only: bool) -> R<Expr>;
    /// Lean's `mkBinding` over free variables and metavariables, with every flag (`Meta::mk_binding_vars`).
    fn mk_binding_vars(&mut self, xs: &[crate::meta::binding::Bound], e: Expr, o: crate::meta::binding::BindingOpts, fresh: &[Name]) -> R<Expr>;
    /// `mkLetFVars xs e (generalizeNondepLet := false) (usedLetOnly := used_let_only)`: the let variables `xs` bound
    /// as `let`s over `e`, the nondependent ones too; with `used_let_only`, only those `e` uses.
    fn mk_let_fvars(&mut self, xs: &[u32], e: Expr, used_let_only: bool) -> R<Expr>;
    fn elim_mvar_deps(&mut self, xs: &[u32], e: Expr) -> R<Expr>;
    fn forall_telescope(&mut self, t: Expr) -> (Vec<Expr>, Expr);
    fn forall_telescope_reducing(&mut self, t: Expr) -> R<(Vec<Expr>, Expr)>;
    fn instantiate_beta_rev(&mut self, e: Expr, args: &[Expr]) -> Expr;
    fn consume_type_annotations(&mut self, e: Expr) -> Expr;
    fn kabstract(&mut self, e: Expr, p: Expr, occs: &crate::meta::kabstract::Occurrences) -> R<Expr>;
    /// Whether `e` has the head and the number of arguments of `p`, as `kabstract` compares them.
    fn same_head_index(&mut self, e: Expr, p: Expr) -> bool;
    fn mk_nat_big(&mut self, n: BigUint) -> Expr;

    /// Lean's `mkNatAdd`: the canonical heterogeneous addition application at `Nat`.
    fn mk_nat_add(&mut self, a: Expr, b: Expr) -> Expr {
        let k = self.k();
        let (nat, add, inst, hadd) = (k.nat, k.inst_add_nat, k.inst_hadd, k.hadd);
        let st = self.st();
        let z = crate::level::LevelStore::ZERO;
        let nat = st.cnst(nat, &[]);
        let add = st.cnst(add, &[]);
        let inst = st.cnst(inst, &[z]);
        let inst = st.apps(inst, &[nat, add]);
        let hadd = st.cnst(hadd, &[z, z, z]);
        st.apps(hadd, &[nat, nat, nat, inst, a, b])
    }

    // For tactics.
    fn is_prop(&mut self, e: Expr) -> R<bool>;
    /// Lean's `evalNat`.
    fn eval_nat(&mut self, e: Expr) -> Option<num_bigint::BigUint>;
    /// Lean's `isOffset?`: `e` as `a + k`.
    fn is_nat_offset(&mut self, e: Expr) -> R<Option<(Expr, u64)>>;
    /// Lean's `withCanUnfoldAtMatcherPred` on (`true`) or off: `canUnfoldAtMatcher` in place of the transparency's and
    /// any custom predicate. Returns the previous setting.
    fn set_at_matcher(&mut self, on: bool) -> bool;
    fn is_proof(&mut self, e: Expr) -> R<bool>;
    /// Field `i` of a constructor application.
    fn project_core(&mut self, e: Expr, i: u32) -> R<Option<Expr>>;
    /// Reduce a projection by bringing its major premise to weak head normal form.
    fn project(&mut self, e: Expr, i: u32) -> R<Option<Expr>>;
    fn is_constructor_app(&mut self, e: Expr) -> Option<Name>;
    /// The values of the patterns in `trie` that `e` is an instance of (`getMatchWithExtra`), with the
    /// number of trailing arguments of `e` left out.
    /// Lean's `DiscrTree.getMatch`: the values whose keys match `e`.
    fn dt_get_match<T: crate::meta::discr::TrieRead + ?Sized>(&mut self, trie: &T, e: Expr) -> R<Vec<u32>>;
    fn dt_get_unify(&mut self, trie: &crate::meta::discr::Trie, e: Expr) -> R<Vec<u32>>;
    fn dt_get_match_with_extra<T: crate::meta::discr::MatchTree + ?Sized>(&mut self, trie: &T, e: Expr) -> R<Vec<(T::Value, u32)>>;
    fn dt_get_match_liberal<T: crate::meta::discr::MatchTree + ?Sized>(&mut self, trie: &T, e: Expr) -> R<Vec<(T::Value, u32)>>;
    /// `DiscrTree.mkPath` for a pattern, with wildcard application arguments when `no_index_at_args`.
    fn dt_path(&mut self, e: Expr, no_index_at_args: bool) -> R<Vec<crate::meta::discr::Key>>;
    /// Whether the current declaration sees entries module `m` added (see `Meta::visible_module`).
    fn visible_module(&self, m: u32) -> bool;
    /// Whether the current environment sees entries of the named module; without module filtering all entries
    /// of the snapshot are in scope.
    fn visible_module_named(&self, module: Name) -> bool;
    /// Effective `import all` modules whose private names may resolve in the current module.
    fn import_all_modules(&self) -> &[Name];
    /// Lean's `env.isExporting` (see `Meta::exporting`).
    fn exporting(&self) -> bool;
    fn set_exporting(&mut self, exporting: bool);
    /// Whether the current declaration sees an entry module `m` added on declaration `n` (see `Meta::visible_entry`).
    fn visible_entry(&self, m: u32, n: Name) -> bool;
    /// The module that declared the constant `n` when an import did (Lean's `findModuleOf?`); `None` for one of the
    /// current module, or with no modules.
    fn module_of(&self, n: Name) -> Option<Name>;
    /// The imported modules whose data the module loads that hold the constant `n`: the module that declared it and
    /// those that realized it independently (an auxiliary declaration such as `Ne.eq_def` that several imports made),
    /// over every copy of the name the module loads; none for one of the current module.
    fn module_holders(&self, n: Name) -> Vec<Name>;
    fn module_holder_pos(&self, n: Name, current: Name, positions: &rustc_hash::FxHashMap<Name, usize>) -> Option<Option<usize>>;
    /// Module `module`'s direct imports in source order, when the modules are known.
    fn module_imports(&self, module: Name) -> Option<(bool, Vec<(Name, bool, bool, bool)>)>;
    /// The header Lean's import gives module `module`, when the modules are known.
    fn module_header(&self, module: Name) -> Option<crate::modules::ModuleHeader>;
    /// Module `module` imports at the server level when `server` holds (`Modules::set_server_level`).
    fn set_server_level(&mut self, module: Name, server: bool);
    /// Whether module `module` imports at the server level (`Modules::server_level`): none without modules.
    fn server_level(&self, module: Name) -> bool;
    /// Whether module `module` is in the current module's environment (`Modules::loaded`): every module, without
    /// modules.
    fn loads_module(&self, module: Name) -> bool;
    /// Whether a module the current one imports exportedly declares namespace `n` (`registerNamespace`'s check: the
    /// namespace's visibility is public).
    fn namespace_exported(&mut self, n: Name) -> bool;
    /// The constants of module `module` in its private part, or in its exported one, in the environment's order.
    fn module_constants(&self, module: Name, private: bool) -> Vec<Name>;
    /// The names of module `module`'s constants as its `.olean` part of level `private` holds them, without decoding
    /// any constant ([`crate::modules::Modules::part_form`]).
    fn module_part_constant_names(&self, module: Name, private: bool) -> Vec<Name>;
    /// Module `module`'s constants as its `.olean` part of level `private` holds them, whatever the current module sees,
    /// without decoding any: each one's index and whether the part holds its axiom form
    /// ([`crate::modules::Modules::part_form`]).
    fn module_part_forms(&self, module: Name, private: bool) -> Vec<(usize, bool)>;
    /// Whether `module` uses the module system (`isModule`), without cloning its imports list.
    fn module_is_module(&self, module: Name) -> Option<bool>;
}

/// Why [`Core::import_root`] refused a program's imports.
pub enum ImportRootError {
    /// A module not among the build's.
    Unknown(Name),
    /// The imports reach the build's current module.
    Current(Name),
    /// A module of the build this process has not loaded: neither among the dependencies nor a module it installed or
    /// built, so neither its constants nor its kernel section are here.
    NotLoaded(Name),
}

/// A running program's import root ([`Core::import_root`]).
pub struct ImportRoot {
    pub environment: crate::meta::realize::Environment,
    pub view: Vec<(Name, bool)>,
    pub order: Vec<(Name, bool)>,
}

/// The engine's records and scope `Core::enter_entries` replaced.
pub enum EntriesSaved {
    Full {
        entries: crate::meta::localinst::EntriesSnapshot,
        hints: Option<std::sync::Arc<crate::meta::unification_hint::Overlay>>,
        xcache: Option<crate::meta::xcache::XCache>,
    },
    SimpOnly,
}

/// The reference core: Lean's `MetaM` on terms.
/// The engine's Meta settings `Core::enter_meta_config` replaced.
pub struct MetaConfigSaved {
    transparency: Transparency,
    cfg: crate::meta::defeq::Cfg,
    eta: Option<crate::meta::EtaSaved>,
    zeta: Option<crate::meta::ZetaSaved>,
    at_matcher: bool,
    can_unfold: Option<crate::meta::CanUnfoldSaved>,
    track: Option<crate::meta::ZetaTrackSaved>,
}

impl Core for Meta {
    type Saved = Saved;
    type Snap = Snap;
    type Point = std::sync::Arc<crate::meta::Point>;

    fn realization_environment(&mut self, imported: bool) -> crate::meta::realize::Environment { Meta::realization_environment(self, imported) }
    fn fork_realization(&mut self, env: &crate::meta::realize::Environment) -> Self { Meta::fork_realization(self, env) }
    fn restore_realization(&mut self, inner: Self) { Meta::restore_realization(self, inner) }
    fn import_root(&mut self, root: Name, imports: &[(Name, bool, bool, bool)], is_module: bool, server: bool) -> Result<ImportRoot, ImportRootError> {
        let modules = self.modules.as_mut().expect("an import root without the build's modules");
        let imports = imports.iter()
            .map(|&(m, public, all, meta)| modules.index(m).map(|i| (i, public, all, meta)).ok_or(ImportRootError::Unknown(m)))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(current) = modules.current && imports.iter().any(|&(i, ..)| modules.loaded(i).contains(current)) {
            return Err(ImportRootError::Current(modules.name(current)));
        }
        if let Some((_, sections)) = &self.root_kernels.sources.image
            && let Some(&(i, ..)) = imports.iter().find(|&&(i, ..)| {
                !sections.iter().any(|&(k, _)| k == self.root_kernels.sources.image_index(i))
                    && !self.root_kernels.sources.imported.iter().any(|(m, _)| m.index == i)
            })
        {
            return Err(ImportRootError::NotLoaded(modules.name(i)));
        }
        let r = modules.add_module(root, &imports, is_module);
        modules.set_server_level(r, server);
        let visible = modules.visible(r);
        let (view, order) = (modules.view(&visible), modules.import_order(r, &visible));
        let sources = &self.root_kernels.sources;
        let partial_axioms = crate::build::artifacts::seen_as_axioms(&sources.partial_axioms, modules, &visible);
        let imports: Vec<u32> = imports.iter().map(|&(i, ..)| i).collect();
        let sections = sources.closure(&imports).into_iter().map(|(module, at)| {
            let partial_axioms = crate::build::artifacts::module_partial_axioms(&sources.partial_axioms, modules, module.index);
            (crate::kernel::worker::NativeModule { partial_axioms, ..module.clone() }, at.clone())
        }).collect();
        self.root_kernels.add_root(r, crate::meta::realize::Root {
            name: self.st.names.display(root), imports, partial_axioms, sections, own_from: self.env.len(),
        });
        Ok(ImportRoot { environment: self.import_root_environment(root), view, order })
    }
    fn engine(&mut self) -> &mut Meta { self }
    fn vacant(of: &Meta) -> Self { Meta::vacant(of) }
    fn environment_checkpoint(&self) -> crate::meta::realize::Checkpoint { Meta::environment_checkpoint(self) }
    fn environment_stamp(&self) -> (usize, u64, u64, usize) { Meta::environment_stamp(self) }
    fn branch_entries(&self, base: &crate::meta::realize::Checkpoint) -> crate::meta::realize::BranchEntries { Meta::branch_entries(self, base) }
    fn resume_branch_entries(&mut self, entries: &crate::meta::realize::BranchEntries) { Meta::resume_branch_entries(self, entries); }
    fn restore_environment(&mut self, saved: &crate::meta::realize::Checkpoint) -> bool { Meta::restore_environment(self, saved) }

    fn st(&mut self) -> &mut Store {
        &mut self.st
    }
    fn st_ref(&self) -> &Store {
        &self.st
    }
    fn env(&self) -> &Env {
        &self.env
    }
    fn info(&self) -> &Info {
        &self.info
    }
    fn info_mut(&mut self) -> &mut Info {
        self.environment_generation += 1;
        &mut self.info
    }
    fn k(&self) -> &Known {
        &self.k
    }
    fn n(&mut self, s: &str) -> Name {
        Meta::n(self, s)
    }
    fn fresh_name(&mut self, base: &str) -> Name {
        Meta::fresh_name(self, base)
    }
    fn find(&self, n: Name) -> Option<&Const> {
        Meta::find(self, n)
    }
    fn contains(&self, n: Name) -> bool {
        Meta::contains(self, n)
    }
    fn find_kernel(&self, n: Name) -> Option<&Const> {
        Meta::find_kernel(self, n)
    }
    fn contains_kernel(&self, n: Name) -> bool {
        Meta::contains_kernel(self, n)
    }
    fn resolve(&self, n: Name) -> Option<crate::meta::Resolved<'_>> {
        Meta::resolve(self, n)
    }
    fn resolve_kernel(&self, n: Name) -> Option<crate::meta::Resolved<'_>> {
        Meta::resolve_kernel(self, n)
    }
    fn materialize<'a>(&'a self, r: crate::meta::Resolved<'a>) -> &'a Const {
        Meta::materialize(self, r)
    }
    fn is_kernel_only(&self, i: usize) -> bool {
        Meta::is_kernel_only(self, i)
    }
    fn is_commit_abandoned(&self, i: usize) -> bool {
        Meta::is_commit_abandoned(self, i)
    }
    fn const_kind(&self, n: Name) -> Option<&Kind> {
        Meta::const_kind(self, n)
    }
    fn sees_name(&self, n: Name) -> bool {
        Meta::sees_name(self, n)
    }
    fn submit_pending_kernel_declarations(&mut self) -> R<()> {
        self.select_kernel_branch();
        let Some(kernel) = self.kernel.as_mut() else { return Ok(()) };
        if !self.kernel_pending.is_empty() || kernel.has_parked() {
            let pending = self.kernel_pending.iter().map(|&n| {
                self.env.get(&self.st, n).ok_or_else(|| crate::meta::Ex::error("kernel check: pending declaration is absent"))
            }).collect::<R<Vec<_>>>()?;
            kernel.submit(&self.st, &self.env, &pending).map_err(crate::meta::Ex::error)?;
            self.kernel_pending.clear();
        }
        Ok(())
    }
    fn kernel_refusals_of(&mut self, names: &[Name]) -> R<Vec<crate::kernel::worker::Refusal>> {
        self.submit_pending_kernel_declarations()?;
        let Some(kernel) = self.kernel.as_mut() else { return Ok(Vec::new()) };
        kernel.finish().map_err(crate::meta::Ex::error)?;
        Ok(kernel.take_refusals_of(&self.st, names))
    }
    fn checked_kernel_replacement(&mut self, n: Name) -> R<Option<Option<Const>>> {
        self.select_kernel_branch();
        if self.aux_const(n).is_some() && self.aux.check(n) != crate::meta::aux::Check::Ordinary {
            let term = self.st.cnst(n, &[]);
            let (_, _, aux) = self.kernel_inputs(&[term])?;
            return Ok(Some(aux.into_iter().find(|c| c.name == n)));
        }
        let Some(kernel) = self.kernel.as_mut() else { return Ok(None) };
        if self.kernel_pending.contains(&n) || kernel.has_parked() {
            let pending = self.kernel_pending.iter().map(|&n| {
                self.env.get(&self.st, n).ok_or_else(|| crate::meta::Ex::error("kernel check: pending declaration is absent"))
            }).collect::<R<Vec<_>>>()?;
            kernel.submit(&self.st, &self.env, &pending).map_err(crate::meta::Ex::error)?;
            self.kernel_pending.clear();
        }
        kernel.checked_replacement(&mut self.st, &self.env, n).map_err(crate::meta::Ex::error)
    }
    fn kernel_refuse(&mut self, n: Name, message: String, fallback: crate::kernel::worker::Fallback, replacement: Option<crate::env::Const>) {
        if let Some(kernel) = &mut self.kernel {
            let replacement = replacement.map(|mut c| {
                c.ty = self.st.persist(c.ty).expect("the persistent segment is full");
                c
            });
            kernel.refuse(n, message, fallback, replacement);
        }
    }
    fn loaded_copy(&self, n: Name) -> Option<usize> {
        Meta::loaded_copy(self, n)
    }
    fn is_hidden(&self, n: Name) -> bool {
        Meta::is_hidden(self, n)
    }
    fn branch_hides(&self, n: Name) -> bool {
        Meta::branch_hides(self, n)
    }
    fn sees_name_in_view(&self, n: Name) -> bool {
        Meta::sees_name_in_view(self, n)
    }
    fn suspend_branch_view(&mut self) -> bool {
        Meta::suspend_branch_view(self)
    }
    fn resume_branch_view(&mut self, viewing: bool) {
        Meta::resume_branch_view(self, viewing)
    }
    fn replace_branch_view(&mut self, hidden: crate::meta::BranchView) -> crate::meta::BranchState {
        Meta::replace_branch_view(self, hidden)
    }
    fn swap_branch_view(&mut self, saved: &mut crate::meta::BranchState) {
        Meta::swap_branch_view(self, saved)
    }
    fn branch_take_up(&mut self, n: Name) {
        Meta::branch_take_up(self, n)
    }
    fn finds_imported(&self, n: Name) -> bool {
        Meta::finds_imported(self, n)
    }
    fn find_revision(&self) -> (&crate::meta::Found, crate::meta::FindRevision) {
        Meta::find_revision(self)
    }
    fn abstract_fvars_newer_at(&mut self, e: Expr, off: u32, xs: &[u32]) -> Expr {
        Meta::abstract_fvars_newer_at(self, e, off, xs)
    }
    fn abstract_fvars_with_cache(
        &mut self, e: Expr, off: u32, xs: &[u32], lower_bound: u32, cache: &mut Option<Box<crate::env::TCache>>,
    ) -> Expr {
        Meta::abstract_fvars_with_cache(self, e, off, xs, lower_bound, cache)
    }
    fn fvbound_get(&self, e: Expr) -> Option<u32> {
        Meta::fvbound_get(self, e)
    }
    fn shared_begin(&mut self) -> bool {
        Meta::shared_begin(self)
    }
    fn shared_end(&mut self, mark: bool) -> Option<crate::meta::Found> {
        Meta::shared_end(self, mark)
    }
    fn shared_readable(&self, found: &crate::meta::Found) -> bool {
        Meta::shared_readable(self, found)
    }
    fn shared_readable_without_aux(&self, found: &crate::meta::Found) -> bool {
        Meta::shared_readable_without_aux(self, found)
    }
    fn is_structure_like(&self, n: Name) -> Option<(Name, u32, u32)> {
        Meta::is_structure_like(self, n)
    }
    fn one_ctor_induct(&self, n: Name) -> Option<(Name, u32, u32)> {
        Meta::one_ctor_induct(self, n)
    }

    fn reset(&mut self) {
        Meta::reset(self)
    }
    fn reset_settings(&mut self) {
        Meta::reset_settings(self)
    }
    fn set_hidden(&mut self, hidden: &[Name]) {
        self.set_hidden_names(hidden);
    }
    fn add_aux(&mut self, c: Const, export: crate::modules::Exported) {
        self.aux.push(c, export);
    }
    fn add_staged_aux(&mut self, c: Const, export: crate::modules::Exported, check: crate::meta::aux::Check) {
        self.aux.push_checked(c, export, check);
    }
    fn aux_len(&self) -> usize {
        self.aux.len()
    }
    fn aux_constants(&self) -> impl DoubleEndedIterator<Item = &Const> {
        self.aux.iter()
    }
    fn truncate_aux(&mut self, len: usize) {
        Meta::truncate_aux(self, len);
    }
    fn register_structural_eqn(&mut self, name: Name, mut info: crate::env::StructuralEqnInfo) {
        info.ty = self.instantiate_mvars(info.ty);
        info.value = self.instantiate_mvars(info.value);
        info.ty = self.st.persist(info.ty).expect("persistent structural type");
        info.value = self.st.persist(info.value).expect("persistent structural value");
        info.module = self.modules.as_ref().and_then(|modules| modules.current).unwrap_or(u32::MAX);
        self.env.structural.insert(name, info);
        self.environment_generation += 1;
    }
    fn register_wf_eqn(&mut self, name: Name, mut info: crate::env::WfEqnInfo) {
        info.ty = self.instantiate_mvars(info.ty);
        info.value = self.instantiate_mvars(info.value);
        info.ty = self.st.persist(info.ty).expect("persistent well-founded recursion type");
        info.value = self.st.persist(info.value).expect("persistent well-founded recursion value");
        info.module = self.modules.as_ref().and_then(|modules| modules.current).unwrap_or(u32::MAX);
        self.env.wf.insert(name, info);
        self.environment_generation += 1;
    }
    fn add_const(&mut self, c: Const, export: crate::modules::Exported) {
        Meta::add_const(self, c, export)
    }
    fn add_const_held(&mut self, c: Const, export: crate::modules::Exported, replacement: Const) {
        Meta::add_const_with_held(self, c, export, replacement)
    }
    fn repoint_const(&mut self, n: Name, kept: Option<u32>) -> Result<bool, String> {
        let preliminary = self.env.index_of(n).is_some_and(|i| self.kernel.as_ref().is_some_and(|k| k.preliminary_only(i)));
        let retracted = self.kernel.as_mut().map(|k| k.retract(&self.env, &[n])).unwrap_or_default();
        if let Some(later) = self.env.index_of(n) {
            self.env.unlist(n, |i| i != later);
        }
        match kept {
            Some(i) => self.env.point(i as usize),
            None => self.env.forget(n),
        }
        self.environment_generation += 1;
        // The caches keyed by the name or by terms naming it answer for the constant that left.
        self.caches.clear();
        self.syntactic.clear();
        self.closed_let_to_have.clear();
        self.clear_config_stash();
        if let Some(kernel) = self.kernel.as_mut() {
            kernel.park(retracted);
        }
        Ok(!preliminary)
    }
    fn forget_consts(&mut self, names: &[Name]) -> Result<(), String> {
        // Constants of a realization branch or of another module's environment: not this one's.
        let names: Vec<Name> = names.iter().copied().filter(|&n| self.env.index_of(n).is_some()).collect();
        if names.is_empty() {
            return Ok(());
        }
        let mut retracted = self.kernel.as_mut().map(|k| k.retract(&self.env, &names)).unwrap_or_default();
        for &n in &names {
            let index = self.env.index_of(n).expect("a live declaration");
            if let Some(modules) = &mut self.modules
                && let Some(module) = modules.current
                && modules.remove_adoption(module, index)
            {
                self.environment_generation += 1;
                continue;
            }
            if !self.kernel_pending.contains(&n) && self.kernel.as_mut().is_some_and(|k| k.declared(&self.st, n)) {
                return Err(format!("{} was dropped with its environment after the kernel declared it", self.st.names.display(n)));
            }
            self.kernel_pending.retain(|&x| x != n);
            self.env.forget(n);
            // Its earlier installations, which branches Lean code went back from had, leave with it.
            let imported = self.env.imported_len();
            self.env.unlist(n, |i| i < imported);
        }
        retracted.retain(|installation| !names.contains(&installation.name));
        // The caches keyed by the names or by terms naming them answer for the constants that left.
        self.caches.clear();
        self.syntactic.clear();
        self.closed_let_to_have.clear();
        self.clear_config_stash();
        if let Some(kernel) = self.kernel.as_mut() {
            kernel.discard_parked(&names);
            kernel.park(retracted);
        }
        Ok(())
    }
    fn adopt_const(&mut self, c: &Const, export: crate::modules::Exported) -> bool {
        Meta::adopt_const(self, c, export)
    }
    fn wf_decl_names(&self, n: Name) -> Option<&[Name]> {
        self.wf_eqn_info(n).map(|i| i.decl_names.as_slice())
    }

    fn adopt_stand_in_realization(&mut self, c: &Const, export: crate::modules::Exported) -> bool {
        Meta::adopt_stand_in_realization(self, c, export)
    }
    fn compute_synth_order(&mut self, decl: Name, strict: bool, trace: bool) -> R<crate::meta::synth_order::SynthOrder> {
        Meta::compute_synth_order(self, decl, strict, trace)
    }
    fn declare_inductive(&mut self, block: &[Const], nested: crate::env::NestedRecursors) -> Result<(), String> {
        Meta::declare_inductive(self, block, nested)
    }
    fn retract_declarations(&mut self, names: &[Name]) -> R<()> {
        if let Some(kernel) = self.kernel.as_mut() {
            let retracted = kernel.retract(&self.env, names);
            kernel.discard_parked(names);
            kernel.park(retracted.into_iter().filter(|installation| !names.contains(&installation.name)));
        }
        Ok(())
    }
    fn supersede_consts(&mut self, names: &[Name]) -> R<()> {
        let pending = names.iter().filter(|&name| self.kernel_pending.contains(name)).filter_map(|&name| {
            let index = self.env.index_of(name)?;
            Some(crate::kernel::worker::Installation { name, index })
        }).collect::<Vec<_>>();
        self.kernel_pending.retain(|n| !names.contains(n));
        // The caches keyed by the names or by terms naming them answer for the constants declared again.
        self.caches.clear();
        self.syntactic.clear();
        self.closed_let_to_have.clear();
        self.clear_config_stash();
        if let Some(kernel) = self.kernel.as_mut() {
            let retracted = kernel.retract(&self.env, names);
            kernel.park(retracted.into_iter().chain(pending));
        }
        Ok(())
    }
    fn abandon_commit(&mut self, name: Name) {
        Meta::abandon_commit(self, name)
    }
    fn kernel_omit(&mut self, name: Name) {
        self.kernel_pending.retain(|&n| n != name);
        if let Some(kernel) = self.kernel.as_mut() {
            kernel.omit(&self.env, name);
        }
    }
    fn kernel_holds(&mut self, replacement: Const) {
        if let Some(kernel) = self.kernel.as_mut() {
            kernel.hold(&self.env, replacement.name, replacement);
        }
    }
    fn check_declaration_batch(&mut self, cs: &[&Const], mutual: bool, limits: &crate::kernel::worker::Limits) -> R<()> {
        // The declaration corpus checks the whole block in its gate. Diagnostic prefix builds run
        // without a kernel base. Both can elaborate commands that publish declarations.
        self.select_kernel_branch();
        let Some(kernel) = self.kernel.as_mut() else {
            self.kernel_missed = true;
            return Ok(());
        };
        let pending = self.kernel_pending.iter().map(|&n| {
            self.env.get(&self.st, n).ok_or_else(|| crate::meta::Ex::error("kernel check: pending declaration is absent"))
        }).collect::<R<Vec<_>>>()?;
        kernel.check_tentative(&mut self.st, &self.env, &pending, cs, mutual, limits).map_err(crate::meta::Ex::error)
    }
    fn check_pending_decide(&mut self, c: &Const) -> R<()> {
        self.select_kernel_branch();
        let limits = crate::kernel::worker::Limits::from_options(self.opts());
        let Some(kernel) = self.kernel.as_mut() else {
            self.kernel_missed = true;
            return Ok(());
        };
        let pending = self.kernel_pending.iter().map(|&n| {
            self.env.get(&self.st, n).ok_or_else(|| crate::meta::Ex::error("kernel check: pending declaration is absent"))
        }).collect::<R<Vec<_>>>()?;
        kernel.check_pending_decide(&mut self.st, &self.env, &pending, c, &limits).map_err(crate::meta::Ex::error)
    }
    fn retract_pending_decide(&mut self, names: &[Name]) {
        if let Some(kernel) = self.kernel.as_mut() {
            kernel.retract_pending_decide(&self.env, names);
        }
    }
    fn retract_all_pending_decide(&mut self) {
        if let Some(kernel) = self.kernel.as_mut() {
            kernel.retract_all_pending_decide(&self.env);
        }
    }
    fn limit_pending_declarations(&mut self, names: &[Name], heartbeats: u64, max_rec_depth: u32) {
        if let Some(kernel) = self.kernel.as_mut() {
            for &name in names {
                if let Some(index) = self.env.index_of(name) {
                    kernel.limit_pending(index, heartbeats, max_rec_depth);
                }
            }
        }
    }
    fn check_staged_declaration_batch(&mut self, prefix: &[(Const, crate::kernel::worker::CheckLimit)], cs: &[&Const], mutual: bool, limits: &crate::kernel::worker::Limits) -> R<()> {
        self.select_kernel_branch();
        let Some(kernel) = self.kernel.as_mut() else {
            self.kernel_missed = true;
            return Ok(());
        };
        let pending = self.kernel_pending.iter().map(|&n| {
            self.env.get(&self.st, n).ok_or_else(|| crate::meta::Ex::error("kernel check: pending declaration is absent"))
        }).collect::<R<Vec<_>>>()?;
        kernel.probe_declarations(&mut self.st, &self.env, &pending, prefix, cs, mutual, limits).map(|_| ()).map_err(crate::meta::Ex::error)
    }
    fn take_kernel_report(&mut self) -> Option<crate::kernel::report::Report> {
        self.kernel.as_mut().and_then(|k| k.take_report())
    }
    fn add_entry(&mut self, r: &crate::record::Record) {
        Meta::add_entry(self, r)
    }
    fn has_extra_mod_use(&self, module: crate::name::Name, exported: bool, meta: bool) -> bool {
        let current = self.modules.as_ref().and_then(|m| m.current).expect("an extra module use outside a module");
        self.info.extra_mod_uses.contains_key(&(current, module, exported, meta))
    }
    fn extra_mod_uses(&self) -> Vec<(crate::name::Name, bool, bool)> {
        let current = self.modules.as_ref().and_then(|m| m.current).expect("extra module uses outside a module");
        self.info.extra_mod_uses.keys().filter(|e| e.0 == current).map(|&(_, m, x, meta)| (m, x, meta)).collect()
    }
    fn has_indirect_mod_use(&self, decl: crate::name::Name, kind: &str) -> bool {
        let current = self.modules.as_ref().and_then(|m| m.current).expect("an indirect module use outside a module");
        self.info.indirect_mod_uses.contains_key(&(current, decl, kind.to_owned()))
    }
    fn meta_env_modified(&mut self) {
        self.environment_generation += 1;
    }
    fn log_entry(&mut self, r: &crate::record::Record) -> crate::record::RecordLayer {
        Meta::log_entry(self, r)
    }
    fn add_logged_entry(&mut self, layer: crate::record::RecordLayer, r: &crate::record::Record) {
        Meta::add_logged_entry(self, layer, r)
    }
    fn enter_record_layer(&mut self, layer: crate::record::RecordLayer) -> (crate::record::RecordLayer, bool) {
        Meta::enter_record_layer(self, layer)
    }
    fn leave_record_layer(&mut self, outer: (crate::record::RecordLayer, bool)) -> bool {
        Meta::leave_record_layer(self, outer)
    }
    fn would_select_record_layers(&self, visibility: &dyn Fn(crate::record::RecordLayer) -> Option<bool>) -> bool {
        Meta::would_select_record_layers(self, visibility)
    }
    fn select_record_layers(&mut self, visibility: &dyn Fn(crate::record::RecordLayer) -> Option<bool>) -> bool {
        Meta::select_record_layers(self, visibility)
    }
    fn settle_record_layers(&mut self) {
        Meta::settle_record_layers(self)
    }
    fn local_entry_layer(&mut self) -> crate::record::RecordLayer {
        Meta::local_entry_layer(self)
    }
    fn add_local_simp_entry(&mut self, r: &crate::record::Record, depth: usize) {
        self.take(self.record_layer, crate::meta::layers::Take::LocalSimp(r.clone(), depth));
    }
    fn leave_local_simp_scope(&mut self, depth: usize) {
        self.take(self.record_layer, crate::meta::layers::Take::LeaveSimpScope(depth));
    }
    fn simp_set(&self, n: Name) -> Option<crate::info::SimpSetView<'_>> {
        self.info.simp_set(n, self)
    }
    fn current_module(&self) -> Option<u32> {
        self.modules.as_ref().and_then(|m| m.current)
    }
    fn erase_simp(&mut self, set: Name, origins: Vec<(Name, bool)>, depth: usize) {
        self.take(self.record_layer, crate::meta::layers::Take::EraseSimp { set, origins: origins.into(), depth });
    }
    fn add_held_entry(&mut self, r: &crate::record::Record) {
        Meta::add_held_entry(self, r)
    }
    fn set_instance_scope(&mut self, scope: &crate::info::InstanceScope) {
        Meta::set_instance_scope(self, scope)
    }
    fn set_unification_hint_scope(&mut self, hints: &crate::info::UnificationHintScopes) {
        if self.unification_hint_scope != *hints {
            let entries = &self.info.unification_hints.entries;
            let keep = |e: &&crate::info::UnificationHintScope| match &e.action {
                crate::info::UnificationHintAction::Open(ns) => entries.iter().any(|h| h.scope == Some(*ns)),
                crate::info::UnificationHintAction::View(_) => true,
            };
            let same = self.unification_hint_scope.iter().filter(keep).eq(hints.iter().filter(keep));
            self.promote_simp_only();
            self.unification_hint_scope.clone_from(hints);
            if !same {
                self.environment_generation += 1;
                self.unification_hints_changed();
            }
        }
    }
    fn set_reducibility_scope(&mut self, scope: &crate::info::RedScope) {
        if self.info.red.set_scope(scope) {
            self.promote_simp_only();
            self.reducibility_view_changed();
        }
    }
    fn note_aux_reducibility(&mut self, name: Name, red_before: u64) {
        if self.xcache.red_version == red_before {
            let cut = self.env.index_of(name).unwrap_or_else(|| self.env.len());
            self.xcache.keep_older_than(cut);
            self.xcache.red_version = self.info.red.version();
        }
    }
    fn reconcile_aux_reducibility(&mut self, red_before: u64, changed: &[Name]) {
        if self.xcache.red_version == red_before {
            for &name in changed {
                let cut = self.env.index_of(name).unwrap_or_else(|| self.env.len());
                self.xcache.keep_older_than(cut);
            }
            self.xcache.red_version = self.info.red.version();
        }
    }
    fn stash_xcache(&mut self) -> crate::meta::xcache::XCache {
        let env = self.xcache.environment();
        std::mem::replace(&mut self.xcache, env)
    }
    fn restore_xcache(&mut self, mut xcache: crate::meta::xcache::XCache) {
        xcache.red_version = self.info.red.version();
        self.xcache = xcache;
    }
    fn enter_entries(&mut self, simp: &std::sync::Arc<[crate::record::Record]>, defeq_tags: &std::sync::Arc<[(bool, Name)]>,
        other: &[crate::record::Record],
        instances: Option<&std::sync::Arc<crate::info::InstanceViewChange>>,
        hints: Option<&crate::info::UnificationHintView>, reducibility: &[(Name, crate::info::Red)],
    ) -> EntriesSaved {
        if self.overlay_entries.is_empty() && self.entry_journals.is_empty()
            && other.is_empty() && instances.is_none()
        {
            let has_simp = !simp.is_empty() || !defeq_tags.is_empty();
            let saved_simp = has_simp.then(|| self.info.save_simp_state());
            let red_changes = !reducibility.is_empty()
                && reducibility.iter().any(|&(name, status)| self.info.red.get(&name).copied() != Some(status));
            let saved_red = red_changes.then(|| (self.info.red.clone(), self.synth.view));
            let saved_hints = hints.is_some().then(|| self.hint_overlay.clone());
            let saved_xcache = (hints.is_some() || !reducibility.is_empty())
                .then(|| { let env = self.xcache.environment(); std::mem::replace(&mut self.xcache, env) });
            self.simp_only_overlay = Some(crate::meta::localinst::SimpOnlyOverlay::Saved(
                crate::meta::localinst::LightSaved { simp: saved_simp, red: saved_red, hints: saved_hints, xcache: saved_xcache },
            ));
            self.overlay_entries.push(Vec::new());
            if has_simp {
                self.apply_entered_records(simp, defeq_tags, &[]);
            }
            if let Some(hints) = hints {
                self.enter_hint_overlay(hints);
            }
            if red_changes {
                for &(name, status) in reducibility {
                    self.info.red.insert(name, status);
                    self.info.red.add_extra(None, name, status);
                }
                self.reducibility_view_changed();
            }
            return EntriesSaved::SimpOnly;
        }
        self.promote_simp_only();
        let isolates_xcache = instances.is_some() || hints.is_some() || !reducibility.is_empty()
            || other.iter().any(|r| matches!(r,
                crate::record::Record::Instance { .. }
                | crate::record::Record::Reducibility { .. }
                | crate::record::Record::UnificationHint { .. }));
        let saved_xcache = isolates_xcache
            .then(|| { let env = self.xcache.environment(); std::mem::replace(&mut self.xcache, env) });
        let saved = EntriesSaved::Full { entries: self.save_entries(), hints: self.hint_overlay.clone(), xcache: saved_xcache };
        self.overlay_entries.push(Vec::new());
        // The caller's records are its environment's, in force for the native run only.
        self.apply_entered_records(simp, defeq_tags, other);
        if let Some(instances) = instances {
            self.enter_instance_view_change(instances.clone());
        }
        if let Some(hints) = hints {
            self.enter_hint_overlay(hints);
        }
        for &(name, status) in reducibility {
            self.info.red.insert(name, status);
            self.info.red.add_extra(None, name, status);
        }
        if !reducibility.is_empty() {
            self.reducibility_view_changed();
        }
        saved
    }
    fn overlay_stamp(&self) -> (u64, u64, u64, usize, usize) {
        (
            self.environment_generation,
            self.entries_version,
            self.info.red.version(),
            self.overlay_entries.len(),
            self.overlay_entries.last().map_or(0, Vec::len),
        )
    }
    fn exit_entries(&mut self, saved: EntriesSaved) {
        let (entries, hints, xcache) = match saved {
            EntriesSaved::SimpOnly => match self.simp_only_overlay.take().expect("exit_entries SimpOnly without enter_entries") {
                crate::meta::localinst::SimpOnlyOverlay::Saved(saved) => {
                    let added = self.overlay_entries.pop().expect("exit_entries without enter_entries");
                    debug_assert!(added.is_empty());
                    self.entries_changed();
                    if let Some(saved_simp) = saved.simp {
                        self.info.restore_simp_state(saved_simp);
                    }
                    if let Some(saved_hints) = saved.hints {
                        self.restore_hint_overlay(saved_hints);
                    }
                    if let Some((saved_red, saved_view)) = saved.red {
                        self.info.red = saved_red;
                        self.reducibility_view_changed();
                        self.synth.view = saved_view;
                    }
                    if let Some(mut xc) = saved.xcache {
                        xc.red_version = self.info.red.version();
                        self.xcache = xc;
                    }
                    return;
                }
                crate::meta::localinst::SimpOnlyOverlay::Promoted(entries, hints, xcache) => (entries, hints, xcache),
            },
            EntriesSaved::Full { entries, hints, xcache } => (entries, hints, xcache),
        };
        let added = self.overlay_entries.pop().expect("exit_entries without enter_entries");
        let (hidden, journal_xcache) = self.close_entry_journal(self.overlay_entries.len());
        self.restore_entries(entries);
        self.restore_hint_overlay(hints);
        if let Some(mut xc) = xcache.or(journal_xcache) {
            xc.red_version = self.info.red.version();
            self.xcache = xc;
        }
        // The caller's entries go; what the native run added stays, also for an enclosing overlay.
        for (layer, r) in &added {
            self.take_overlay_entry(*layer, r, hidden.sees(*layer));
        }
        if let Some(outer) = self.overlay_entries.last_mut() {
            outer.extend(added);
        }
    }
    fn opts(&self) -> &Opts {
        &self.opts
    }
    fn opts_mut(&mut self) -> &mut Opts {
        &mut self.opts
    }
    fn project_opts(&self) -> Opts {
        self.project_opts
    }
    fn reset_command_caches(&mut self) {
        self.view_epoch += 1;
        self.synth.clear_answers();
        self.caches.diagnostic_whnf.clear();
    }
    fn enter_smart_unfolding(&mut self, enabled: bool) -> Option<Box<crate::meta::SmartUnfoldingSaved>> {
        Meta::enter_smart_unfolding(self, enabled)
    }
    fn exit_smart_unfolding(&mut self, saved: Option<Box<crate::meta::SmartUnfoldingSaved>>) {
        Meta::exit_smart_unfolding(self, saved);
    }
    fn reduction_diagnostics(&mut self) -> &mut crate::meta::diagnostics::Reduction {
        &mut self.reduction_diagnostics
    }
    fn trace_enabled(&self, class: crate::meta::trace::Class) -> bool {
        Meta::trace_enabled(self, class)
    }
    fn trace_open(&mut self, class: crate::meta::trace::Class) -> Option<usize> {
        Meta::trace_open(self, class)
    }
    fn trace_close(&mut self, class: crate::meta::trace::Class, from: usize, data: crate::meta::msg_data::MsgData, ok: bool) {
        Meta::trace_close(self, class, from, data, ok)
    }
    fn trace_data(&mut self, class: crate::meta::trace::Class, data: crate::meta::msg_data::MsgData) {
        Meta::trace_leaf(self, class, |_| data)
    }
    fn cfg_mut(&mut self) -> &mut Cfg {
        &mut self.cfg
    }
    fn tick(&mut self) -> bool {
        Meta::tick(self)
    }
    fn check_system(&mut self) -> bool {
        Meta::check_system(self)
    }
    fn limit_error(&self, site: &str) -> crate::meta::Ex {
        Meta::limit_error(self, site)
    }
    fn heartbeats(&mut self) -> u64 {
        Meta::heartbeats(self)
    }
    fn set_heartbeats(&mut self, n: u64) {
        Meta::set_heartbeats(self, n)
    }
    fn begin_heartbeats(&mut self) {
        Meta::begin_heartbeats(self)
    }
    fn hb_core_init(&self) -> u64 {
        self.hb.core_init
    }
    fn enter_task_heartbeats(&mut self) -> crate::meta::Heartbeats {
        Meta::enter_task_heartbeats(self)
    }
    fn leave_task_heartbeats(&mut self, saved: crate::meta::Heartbeats) {
        Meta::leave_task_heartbeats(self, saved)
    }
    fn enter_realization_heartbeats(&mut self) -> crate::meta::RealizationHeartbeats {
        Meta::enter_realization_heartbeats(self)
    }
    fn leave_realization_heartbeats(&mut self, mark: crate::meta::RealizationHeartbeats) {
        Meta::leave_realization_heartbeats(self, mark)
    }
    fn import_work_begin(&mut self) -> crate::meta::ImportMark {
        Meta::import_work_begin(self)
    }
    fn import_work_end(&mut self, mark: crate::meta::ImportMark) {
        Meta::import_work_end(self, mark)
    }

    fn diagnostic_reader(&mut self) -> crate::meta::projection::DiagnosticReader {
        crate::meta::projection::DiagnosticReader::capture(self)
    }
    fn project_diagnostic(&mut self, reader: &crate::meta::projection::DiagnosticReader, roots: &[Expr]) -> crate::meta::projection::DiagnosticContext {
        reader.project(self, roots)
    }
    fn tactic_version(&mut self) -> crate::meta::projection::TacticVersion {
        crate::meta::projection::TacticVersion::capture(self)
    }
    fn project_tactic_version(&mut self, version: &crate::meta::projection::TacticVersion, history: &mut crate::meta::projection::History, roots: Vec<Expr>, locals: &[Ctx]) -> crate::meta::projection::Metavariables {
        version.project(self, history, roots, locals)
    }
    fn lctx(&self) -> Ctx {
        self.lctx
    }
    fn set_lctx(&mut self, c: Ctx) {
        self.lctx = c;
    }
    fn push_existing_local(&mut self, fvar: u32) -> Ctx {
        let prev = self.lctx;
        self.lctx = self.push_node_pub(prev, fvar);
        prev
    }
    fn set_local_kind(&mut self, x: u32, kind: crate::meta::LocalKind) {
        Meta::set_local_kind(self, x, kind)
    }
    fn set_local_type_value(&mut self, x: u32, ty: Expr, val: Option<Expr>) -> (Expr, Option<Expr>) {
        Meta::set_local_type_value(self, x, ty, val)
    }
    fn lean_fresh(&self) -> u64 {
        self.lean_fresh
    }
    fn draw_lean_fresh(&mut self, n: u64) {
        self.lean_fresh += n;
    }
    fn fdecl(&self, x: u32) -> &FVarDecl {
        Meta::fdecl(self, x)
    }
    fn fvar_id(&self, e: Expr) -> u32 {
        Meta::fvar_id(self, e)
    }
    fn push_local(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool) -> Expr {
        Meta::push_local(self, name, ty, val, bi, nondep)
    }
    fn push_lean_local(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: crate::meta::LocalKind) -> Expr {
        Meta::push_lean_local(self, name, ty, val, bi, nondep, kind)
    }
    fn push_local_alias(&mut self, original: Ctx, x: u32, ty: Expr, val: Option<Expr>, nondep: bool) -> Expr {
        Meta::push_local_alias(self, original, x, ty, val, nondep)
    }
    fn push_binder(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool) -> Expr {
        Meta::push_binder(self, name, ty, val, bi, nondep)
    }
    fn push_impl_detail(&mut self, name: Name, ty: Expr, val: Option<Expr>, nondep: bool) -> Expr {
        Meta::push_impl_detail(self, name, ty, val, nondep)
    }
    fn push_local_raw(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI) -> Expr {
        Meta::push_local_raw(self, name, ty, val, bi)
    }
    fn ctx_fvars(&self, c: Ctx) -> Vec<u32> {
        Meta::ctx_fvars(self, c)
    }
    fn local_fvar(&self, c: Ctx, x: u32) -> Option<u32> {
        Meta::local_fvar(self, c, x)
    }
    fn local_index(&self, ctx: Ctx, x: u32) -> Option<u32> {
        Meta::local_index(self, ctx, x)
    }
    fn fvars_in_context(&mut self, c: Ctx, e: Expr) -> Expr {
        Meta::fvars_in_context(self, c, e)
    }
    fn ctx_contains(&self, c: Ctx, x: u32) -> bool {
        Meta::ctx_contains(self, c, x)
    }
    fn ctx_len(&self, c: Ctx) -> u32 {
        Meta::ctx_len(self, c)
    }
    fn ctx_find_name(&mut self, c: Ctx, name: Name) -> Option<u32> {
        Meta::ctx_find_name(self, c, name)
    }
    fn ctx_tail(&self, c: Ctx) -> Option<(Ctx, u32)> {
        Meta::ctx_tail(self, c)
    }
    fn ctx_insts(&self, c: Ctx) -> Vec<u32> {
        Meta::ctx_insts(self, c)
    }
    fn ctx_erase(&mut self, c: Ctx, xs: &[u32]) -> Ctx {
        Meta::ctx_erase(self, c, xs)
    }
    fn cleanup_lctx_types(&mut self, c: Ctx, base: Ctx) -> Ctx {
        Meta::cleanup_lctx_types(self, c, base)
    }
    fn undeclared_fvar(&mut self, name: Name) -> Expr {
        Meta::undeclared_fvar(self, name)
    }
    fn declare_fvar(&mut self, x: u32, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: crate::meta::LocalKind) {
        Meta::declare_fvar(self, x, name, ty, val, bi, nondep, kind)
    }
    fn undeclared_mvar(&mut self, name: Name) -> Expr {
        Meta::undeclared_mvar(self, name)
    }
    fn undeclared_lmvar(&mut self, order: crate::meta::LMVarOrder) -> Level {
        Meta::undeclared_lmvar(self, order)
    }
    fn ctx_push(&mut self, c: Ctx, x: u32, name: Name) -> Ctx {
        Meta::push_named(self, c, x, name)
    }
    fn ctx_named(&self, c: Ctx) -> Vec<(u32, Name)> {
        Meta::ctx_named(self, c)
    }
    fn ctx_push_bi(&mut self, c: Ctx, x: u32, name: Name, bi: crate::expr::BI) -> Ctx {
        Meta::push_named_bi(self, c, x, name, bi)
    }
    fn local_bi(&self, c: Ctx, x: u32) -> crate::expr::BI {
        Meta::local_bi(self, c, x)
    }
    fn local_name(&self, c: Ctx, x: u32) -> Name {
        Meta::local_name(self, c, x)
    }

    fn new_mvar(&mut self, ty: Expr, kind: MKind) -> Expr {
        Meta::new_mvar(self, ty, kind)
    }
    fn new_mvar_named(&mut self, ty: Expr, kind: MKind, name: Name) -> Expr {
        let lctx = self.lctx;
        Meta::new_mvar_in(self, ty, lctx, kind, name)
    }
    fn set_mvar_kind(&mut self, m: u32, kind: MKind) { self.set_kind(m, kind); }
    fn set_mvar_user_name(&mut self, m: u32, name: Name) {
        Meta::set_mvar_user_name(self, m, name)
    }
    fn set_mvar_lctx(&mut self, m: u32, c: Ctx) {
        let d = self.mdecl(m).clone();
        self.redeclare_mvar(m, d.ty, c, d.kind, d.depth, d.user_name);
    }
    fn same_head(&mut self, e: Expr, p: Expr) -> bool {
        Meta::same_head_index(self, e, p)
    }
    fn find_user_mvar(&self, name: Name) -> Option<u32> {
        Meta::find_user_mvar(self, name)
    }
    fn synthetic_hole(&mut self, name: Name, expected: Option<Expr>) -> R<Expr> {
        Meta::synthetic_hole(self, name, expected)
    }
    fn new_type_mvar(&mut self) -> Expr {
        Meta::new_type_mvar(self)
    }
    fn new_lmvar(&mut self) -> Level {
        Meta::new_lmvar(self)
    }
    fn new_lean_lmvar(&mut self, order: crate::meta::LMVarOrder) -> Level {
        Meta::new_lean_lmvar(self, order)
    }
    fn has_assignable_mvar(&self, e: Expr) -> bool {
        Meta::has_assignable_mvar(self, e)
    }
    fn mdecl(&self, m: u32) -> &MVarDecl {
        Meta::mdecl(self, m)
    }
    fn instantiate_mvar_decl_mvars(&mut self, m: u32) {
        Meta::instantiate_mvar_decl_mvars(self, m)
    }
    fn redeclare_mvar(&mut self, m: u32, ty: Expr, lctx: Ctx, kind: MKind, depth: u32, user_name: Name) {
        Meta::redeclare_mvar(self, m, ty, lctx, kind, depth, user_name)
    }
    fn set_num_scope_args(&mut self, m: u32, n: u32) {
        Meta::set_num_scope_args(self, m, n)
    }
    fn redeclare_lmvar(&mut self, m: u32, depth: u32) {
        Meta::redeclare_lmvar(self, m, depth)
    }
    fn lmvar_depth(&self, m: u32) -> u32 {
        self.lmvars[m as usize].depth
    }
    fn num_mvars(&self) -> usize {
        self.mvars.len()
    }
    fn num_lmvars(&self) -> usize {
        self.lmvars.len()
    }
    fn assignment_revision(&self) -> u64 {
        Meta::assignment_revision(self)
    }
    fn assigned_since(&self, s: &Saved, limit: usize) -> Option<Vec<u32>> {
        Meta::assigned_since(self, s, limit)
    }
    fn lassigned_since(&self, s: &Saved, limit: usize) -> Option<Vec<u32>> {
        Meta::lassigned_since(self, s, limit)
    }
    fn assignment(&self, m: u32) -> Option<Expr> {
        self.massign.get(m as usize).copied().flatten()
    }
    fn is_assigned(&self, m: u32) -> bool {
        Meta::is_assigned(self, m)
    }
    fn is_assignable(&self, m: u32) -> bool {
        Meta::is_assignable(self, m)
    }
    fn delayed(&self, m: u32) -> Option<&Delayed> {
        self.dassign.get(&m)
    }
    fn assign_delayed(&mut self, m: u32, fvars: Vec<u32>, pending: u32) {
        Meta::assign_delayed(self, m, fvars, pending)
    }
    fn checked_assign(&mut self, m: u32, value: Expr) -> R<bool> {
        let Some(value) = self.check_assignment(m, &[], value)? else { return Ok(false) };
        self.assign(m, value);
        Ok(true)
    }
    fn assign(&mut self, m: u32, v: Expr) {
        Meta::assign(self, m, v)
    }
    fn set_assignment(&mut self, m: u32, v: Expr) {
        Meta::set_assignment(self, m, v)
    }
    fn lassignment(&self, m: u32) -> Option<Level> {
        Meta::lassignment(self, m)
    }
    fn is_lassignable(&self, m: u32) -> bool {
        Meta::is_lassignable(self, m)
    }
    fn set_level_assignment(&mut self, m: u32, value: Option<Level>) {
        Meta::set_level_assignment(self, m, value)
    }
    fn occurs_mvar(&mut self, m: u32, e: Expr) -> bool {
        Meta::occurs_mvar(self, m, e)
    }
    fn get_mvars(&mut self, e: Expr) -> Vec<u32> {
        Meta::get_mvars(self, e)
    }
    fn collect_mvars(&mut self, e: Expr) -> Vec<u32> {
        Meta::collect_mvars(self, e)
    }
    fn new_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        Meta::new_depth(self, f)
    }
    fn set_mctx_depth(&mut self, depth: u32) {
        self.depth = depth;
    }
    fn enter_depth_scope(&mut self) -> crate::meta::DepthScope {
        Meta::enter_depth_scope(self)
    }
    fn exit_depth_scope(&mut self, scope: crate::meta::DepthScope) {
        Meta::exit_depth_scope(self, scope)
    }
    fn set_level_floor(&mut self, depth: u32) {
        self.level_assign_depth = depth;
    }
    fn level_floor(&self) -> u32 { self.level_assign_depth }
    fn mctx_depth(&self) -> u32 {
        self.depth
    }
    fn native_mctx_scope(&self) -> Option<u64> {
        self.native_mctx_scopes.last().copied()
    }
    fn has_native_mctx_scope(&self, scope: u64) -> bool {
        self.native_mctx_scopes.contains(&scope)
    }
    fn inc_rec_depth(&mut self) -> crate::meta::R<()> {
        self.recursion_depth.enter(self.opts.max_rec_depth)
    }
    fn dec_rec_depth(&mut self) {
        self.recursion_depth.current -= 1;
    }
    fn recursion_depth(&self) -> RecursionDepth {
        self.recursion_depth
    }
    fn replace_recursion_depth(&mut self, depth: RecursionDepth) -> RecursionDepth {
        std::mem::replace(&mut self.recursion_depth, depth)
    }
    fn replace_core_budget(&mut self, budget: (u64, u64)) -> (u64, u64) {
        let outer = (self.hb.core_init, self.opts.max_heartbeats.saturating_mul(1000));
        self.hb.core_init = budget.0;
        self.opts.max_heartbeats = budget.1 / 1000;
        outer
    }
    fn save(&self) -> Saved {
        Meta::save(self)
    }
    fn restore(&mut self, s: Saved) {
        Meta::restore(self, s)
    }
    fn restore_point(&mut self, p: std::sync::Arc<crate::meta::Point>) {
        Meta::restore_point(self, p)
    }
    fn restore_point_preserving_zeta(&mut self, p: std::sync::Arc<crate::meta::Point>) {
        Meta::restore_point_preserving_zeta(self, p)
    }
    fn point(&mut self) -> std::sync::Arc<crate::meta::Point> {
        Meta::point(self)
    }
    fn at_point(&self, p: &std::sync::Arc<crate::meta::Point>) -> bool {
        Meta::at_point(self, p)
    }
    fn goto_point(&mut self, p: &std::sync::Arc<crate::meta::Point>) -> bool {
        Meta::goto_point(self, p)
    }
    fn point_saved(p: &std::sync::Arc<crate::meta::Point>) -> &Saved {
        p.saved()
    }
    fn undone_mvar(&self, id: u32) -> bool {
        self.undone.0.contains(id)
    }
    fn undone_lmvar(&self, id: u32) -> bool {
        self.undone.1.contains(id)
    }
    fn undone_ids(&self) -> (&crate::meta::Undone, &crate::meta::Undone) {
        (&self.undone.0, &self.undone.1)
    }
    fn undone_below(&self, s: &Saved) -> crate::meta::UndoneBelow {
        Meta::undone_below(self, s)
    }
    fn grew_since(&self, s: &Saved, undone: &crate::meta::UndoneBelow) -> bool {
        Meta::grew_since(self, s, undone)
    }
    fn snapshot(&self, base: &Saved) -> Snap {
        Meta::snapshot(self, base)
    }
    fn goto(&mut self, base: &Saved, snap: &Snap) {
        Meta::goto(self, base, snap)
    }
    fn origin(&self) -> Saved {
        Meta::origin(self)
    }
    fn adopt_snapshot(&mut self, base: &Saved, snap: &Snap) {
        Meta::adopt_snapshot(self, base, snap)
    }
    fn new_task_registers(&self) -> crate::meta::TaskRegisters {
        Meta::new_task_registers(self)
    }
    fn swap_task_registers(&mut self, r: &mut crate::meta::TaskRegisters) {
        Meta::swap_task_registers(self, r)
    }
    fn switch_task_caches(&mut self, out: &mut crate::meta::TaskRegisters, finished: bool) {
        Meta::switch_task_caches(self, out, finished)
    }
    fn retry_postponed_levels(&mut self, may_postpone: bool) -> R<Result<(), crate::meta::levels::PostponedFailure>> {
        self.retry_postponed_cfg(may_postpone)
    }
    fn postponed_levels(&self) -> &[crate::meta::Postponed] {
        self.postponed.as_slice()
    }
    fn replace_postponed_levels(&mut self, levels: Vec<crate::meta::Postponed>) -> Vec<crate::meta::Postponed> {
        let old = self.postponed.take_vec();
        self.postponed = crate::meta::PostponedList::from_vec(levels);
        old
    }

    fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T {
        Meta::with_transparency(self, t, f)
    }
    fn with_eta_struct<T>(&mut self, on: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        Meta::with_eta_struct(self, on, f)
    }
    fn enter_eta_struct(&mut self, on: bool) -> Option<crate::meta::EtaSaved> {
        (self.eta_struct != on).then(|| Meta::enter_eta_struct(self, on))
    }
    fn exit_eta_struct(&mut self, saved: Option<crate::meta::EtaSaved>) {
        if let Some(saved) = saved {
            Meta::exit_eta_struct(self, saved);
        }
    }
    fn with_smart_unfolding<T>(&mut self, on: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        Meta::with_smart_unfolding(self, on, f)
    }
    fn with_zeta_delta<T>(&mut self, on: bool, set: rustc_hash::FxHashSet<u32>, f: impl FnOnce(&mut Self) -> T) -> T {
        Meta::with_zeta_delta(self, on, set, f)
    }
    fn zeta_delta_config(&self) -> (bool, rustc_hash::FxHashSet<u32>) {
        (self.zeta_delta, self.zeta_delta_set.clone())
    }
    fn enter_zeta_delta(&mut self, on: bool, set: rustc_hash::FxHashSet<u32>) -> Option<crate::meta::ZetaSaved> {
        (self.zeta_delta != on || self.zeta_delta_set != set).then(|| Meta::enter_zeta_delta(self, on, set))
    }
    fn with_zeta_delta_tracking<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (T, rustc_hash::FxHashSet<u32>) {
        Meta::with_zeta_delta_tracking(self, f)
    }
    fn enter_zeta_tracking(&mut self) -> crate::meta::ZetaTrackSaved {
        Meta::enter_zeta_tracking(self)
    }
    fn exit_zeta_tracking(&mut self, saved: crate::meta::ZetaTrackSaved) -> rustc_hash::FxHashSet<u32> {
        Meta::exit_zeta_tracking(self, saved)
    }
    fn zeta_tracked_contains(&self, x: u32) -> bool {
        Meta::zeta_tracked_contains(self, x)
    }
    fn check(&mut self, e: Expr) -> R<()> {
        Meta::check(self, e)
    }
    fn kernel_query(&mut self, terms: &[Expr], op: crate::kernel::Op) -> R<crate::kernel::Answer> {
        Meta::kernel_query(self, terms, op)
    }
    fn check_with_kernel(&mut self, e: Expr) -> R<Expr> {
        Meta::check_with_kernel(self, e)
    }
    fn exit_zeta_delta(&mut self, saved: Option<crate::meta::ZetaSaved>) {
        if let Some(saved) = saved {
            Meta::exit_zeta_delta(self, saved)
        }
    }
    fn has_exposed_body(&self, n: Name) -> bool {
        Meta::has_exposed_body(self, n)
    }
    fn default_instances(&self, class: Name) -> Vec<(Name, u32)> {
        Meta::default_instances(self, class)
    }
    fn contains_public(&self, n: Name) -> bool {
        Meta::contains_public(self, n)
    }
    fn transparency(&self) -> Transparency {
        self.transparency
    }
    fn set_transparency(&mut self, t: Transparency) {
        self.transparency = t;
    }
    fn meta_config_key(&self) -> u64 {
        let t = self.transparency.lean_code() as u64;
        let c = &self.cfg;
        let b = |x: bool, i: u32| (x as u64) << i;
        let eta = if !self.eta_struct { 2 } else if c.eta_not_classes { 1 } else { 0 };
        let proj = if c.proj_none { 0 } else if c.proj_yes { 1 } else if c.proj_i { 3 } else { 2 };
        // `univApprox` (whether approximations are allowed) is on: the engine's `univ_approx` is
        // Lean's `Meta.Context.univApprox`, the approximation running.
        t | b(c.fo_approx, 3) | b(c.ctx_approx, 4) | b(c.quasi_pattern_approx, 5) | b(c.const_approx, 6) | b(c.stuck_ex, 7)
            | b(!c.no_unification_hints, 8) | b(!c.no_proof_irrel, 9) | b(c.assign_synthetic_opaque, 10) | b(!c.no_offset, 11) | b(!c.no_iota, 12)
            | b(!c.no_beta, 13) | b(!c.no_zeta, 14) | b(self.zeta_delta, 15) | b(true, 16) | eta << 17 | proj << 19
            | b(!c.no_zeta_have, 21) | b(!c.no_zeta_unused, 22) | b(self.at_matcher, 23)
    }
    fn enter_meta_config(&mut self, key: u64, zeta_set: rustc_hash::FxHashSet<u32>, univ_approx: bool, in_tc: bool, track_zeta: bool, can_unfold: Option<crate::meta::CanUnfold>) -> MetaConfigSaved {
        let b = |i: u32| key >> i & 1 == 1;
        let transparency = match key & 7 {
            0 => Transparency::All,
            1 => Transparency::Default,
            2 => Transparency::Reducible,
            3 => Transparency::Instances,
            4 => Transparency::None,
            5 => Transparency::Implicit,
            t => panic!("transparency mode {t}, which Lean does not have"),
        };
        let proj = key >> 19 & 3;
        let eta = key >> 17 & 3;
        let cfg = crate::meta::defeq::Cfg {
            fo_approx: b(3), ctx_approx: b(4), quasi_pattern_approx: b(5), const_approx: b(6), stuck_ex: b(7),
            univ_approx, assign_synthetic_opaque: b(10), in_tc, proj_i: proj == 3, proj_none: proj == 0, no_iota: !b(12),
            no_beta: !b(13), no_zeta: !b(14), no_zeta_have: !b(21), no_zeta_unused: !b(22), no_proof_irrel: !b(9),
            no_offset: !b(11), proj_yes: proj == 1, eta_not_classes: eta == 1, no_unification_hints: !b(8),
        };
        let eta_on = eta != 2;
        let zeta_on = b(15);
        MetaConfigSaved {
            transparency: std::mem::replace(&mut self.transparency, transparency),
            cfg: std::mem::replace(&mut self.cfg, cfg),
            eta: (self.eta_struct != eta_on).then(|| self.enter_eta_struct(eta_on)),
            zeta: (self.zeta_delta != zeta_on || !zeta_set.is_empty() || !self.zeta_delta_set.is_empty())
                .then(|| self.enter_zeta_delta(zeta_on, zeta_set)),
            at_matcher: std::mem::replace(&mut self.at_matcher, b(23)),
            // The Lean context's predicate, or none: a context without one unfolds by the transparency alone.
            can_unfold: match can_unfold {
                Some(p) => Some(self.enter_can_unfold(p)),
                None => self.suspend_can_unfold(),
            },
            track: track_zeta.then(|| self.enter_zeta_tracking()),
        }
    }
    fn exit_meta_config(&mut self, saved: MetaConfigSaved) -> rustc_hash::FxHashSet<u32> {
        let tracked = saved.track.map(|t| self.exit_zeta_tracking(t)).unwrap_or_default();
        // The frame continues its Lean caller's tracking rather than opening a scope of its own: what it recorded
        // stays recorded in an enclosing native tracking too.
        for &x in &tracked {
            self.note_zeta(x);
        }
        if let Some(c) = saved.can_unfold {
            self.exit_can_unfold(c);
        }
        self.at_matcher = saved.at_matcher;
        if let Some(z) = saved.zeta {
            self.exit_zeta_delta(z);
        }
        if let Some(e) = saved.eta {
            self.exit_eta_struct(e);
        }
        self.cfg = saved.cfg;
        self.transparency = saved.transparency;
        tracked
    }
    fn is_level_def_eq(&mut self, lhs: crate::level::Level, rhs: crate::level::Level) -> R<bool> {
        self.is_level_defeq(lhs, rhs)
    }

    fn is_def_eq(&mut self, t: Expr, s: Expr) -> R<bool> {
        Meta::is_def_eq(self, t, s)
    }
    fn with_exported_lookup<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        Meta::with_exported_lookup(self, run)
    }
    fn enter_view(&mut self, exported: bool) -> Option<crate::meta::ViewSaved> {
        Meta::enter_view(self, exported)
    }
    fn enter_public_view(&mut self) -> Option<crate::meta::ViewSaved> {
        Meta::enter_public_view(self)
    }
    fn leave_view(&mut self, saved: Option<crate::meta::ViewSaved>) {
        Meta::leave_view(self, saved)
    }
    fn is_def_eq_exported(&mut self, t: Expr, s: Expr) -> R<bool> {
        self.with_exported_lookup(|m| m.is_def_eq(t, s))
    }
    fn full_approx_def_eq(&mut self, t: Expr, s: Expr) -> R<bool> {
        Meta::full_approx_def_eq(self, t, s)
    }
    fn whnf(&mut self, e: Expr) -> R<Expr> {
        Meta::whnf(self, e)
    }
    fn whnf_r(&mut self, e: Expr) -> R<Expr> {
        Meta::whnf_r(self, e)
    }
    fn dt_reduce(&mut self, e: Expr, root: bool) -> R<Expr> {
        Meta::dt_reduce(self, e, root)
    }
    fn whnf_core(&mut self, e: Expr) -> R<Expr> {
        Meta::whnf_core(self, e)
    }
    fn whnf_forall(&mut self, e: Expr) -> R<Expr> {
        Meta::whnf_forall(self, e)
    }
    fn unfold_definition(&mut self, e: Expr) -> R<Option<Expr>> {
        Meta::unfold_definition(self, e)
    }
    fn unfold_definition_any(&mut self, e: Expr) -> R<Option<Expr>> {
        Meta::unfold_definition_any(self, e)
    }
    fn abstract_mvars_expr(&mut self, e: Expr) -> R<Expr> {
        Ok(Meta::abstract_mvars(self, e)?.expr)
    }
    fn reduce_matcher(&mut self, e: Expr) -> R<crate::meta::whnf::Matcher> {
        Meta::reduce_matcher(self, e)
    }
    fn reduce_rec_matcher(&mut self, e: Expr) -> R<Option<Expr>> {
        Meta::reduce_rec_matcher(self, e)
    }
    fn infer(&mut self, e: Expr) -> R<Expr> {
        Meta::infer(self, e)
    }
    fn get_level(&mut self, ty: Expr) -> R<Level> {
        Meta::get_level(self, ty)
    }
    fn is_type(&mut self, e: Expr) -> R<bool> {
        Meta::is_type(self, e)
    }
    fn is_type_correct(&mut self, e: Expr) -> bool {
        Meta::is_type_correct(self, e)
    }
    fn let_to_have(&mut self, e: Expr) -> R<Expr> {
        Meta::let_to_have(self, e)
    }
    fn is_class(&mut self, ty: Expr) -> R<Option<Name>> {
        Meta::is_class(self, ty)
    }
    fn fun_info(&mut self, f: Expr, nargs: usize) -> R<FunInfo> {
        Meta::fun_info(self, f, nargs)
    }
    fn instantiate_mvars(&mut self, e: Expr) -> Expr {
        Meta::instantiate_mvars(self, e)
    }
    fn instantiate_level(&mut self, l: Level) -> Level {
        Meta::instantiate_level(self, l)
    }
    fn normalize_level(&mut self, l: Level) -> Level {
        Meta::normalize_level(self, l)
    }
    fn level_norm_lt(&self, u: Level, v: Level) -> bool {
        Meta::level_norm_lt(self, u, v)
    }
    fn dec_level(&mut self, l: Level) -> Option<Level> {
        Meta::dec_level(self, l)
    }
    fn instantiate_value(&mut self, n: Name, us: Levels) -> Option<Expr> {
        Meta::instantiate_value(self, n, us)
    }
    fn suspend_can_unfold(&mut self) -> Option<crate::meta::CanUnfoldSaved> {
        Meta::suspend_can_unfold(self)
    }
    fn resume_can_unfold(&mut self, saved: Option<crate::meta::CanUnfoldSaved>) {
        if let Some(saved) = saved {
            Meta::exit_can_unfold(self, saved);
        }
    }
    fn take_meta_traces(&mut self) -> Vec<crate::meta::trace::Event> {
        self.trace_journal.take()
    }
    fn check_exponent(&mut self, n: &BigUint, warning: bool) -> bool {
        Meta::check_exponent(self, n, warning)
    }
    fn take_refused_exponents(&mut self) -> Vec<BigUint> {
        Meta::take_refused_exponents(self)
    }
    fn take_rec_depth_exceeded(&mut self) -> bool {
        let exceeded = self.hb.timeout == Some(crate::meta::Timeout::RecDepth);
        if exceeded { self.hb.timeout = None; }
        exceeded
    }
    fn synth_instance(&mut self, ty: Expr) -> R<Option<Expr>> {
        Meta::synth_instance(self, ty)
    }
    fn synth_pending(&mut self, m: u32, depth: u32) -> R<bool> {
        let outer = std::mem::replace(&mut self.synth.pending_depth, depth);
        let r = Meta::synth_pending(self, m);
        self.synth.pending_depth = outer;
        r
    }
    fn instance_candidates(&mut self, ty: Expr) -> R<Vec<(Expr, smallvec::SmallVec<[u32; 6]>)>> {
        let cands = self.get_instances(ty)?;
        let mut out = Vec::with_capacity(cands.len());
        for c in cands {
            let v = match c.val {
                crate::meta::synth::CandVal::Const(n, nl) => {
                    let us: Vec<Level> = (0..nl).map(|_| Meta::new_lmvar(self)).collect();
                    self.st.cnst(n, &us)
                }
                crate::meta::synth::CandVal::FVar(x) => self.st.fvar(x),
            };
            out.push((v, c.synth_order));
        }
        Ok(out)
    }

    fn mk_lambda(&mut self, xs: &[Expr], e: Expr) -> R<Expr> {
        Meta::mk_lambda(self, xs, e)
    }
    fn mk_forall(&mut self, xs: &[Expr], e: Expr) -> R<Expr> {
        Meta::mk_forall(self, xs, e)
    }
    fn mk_binding_vars(&mut self, xs: &[crate::meta::binding::Bound], e: Expr, o: crate::meta::binding::BindingOpts, fresh: &[Name]) -> R<Expr> {
        Meta::mk_binding_vars(self, xs, e, o, fresh)
    }
    fn mk_binding(&mut self, lambda: bool, xs: &[u32], e: Expr, used_only: bool) -> R<Expr> {
        Meta::mk_binding(self, lambda, xs, e, used_only)
    }
    fn mk_let_fvars(&mut self, xs: &[u32], e: Expr, used_let_only: bool) -> R<Expr> {
        Meta::mk_binding_ext(self, false, xs, e, false, used_let_only, false)
    }
    fn elim_mvar_deps(&mut self, xs: &[u32], e: Expr) -> R<Expr> {
        Meta::elim_mvar_deps(self, xs, e)
    }
    fn forall_telescope(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        Meta::forall_telescope(self, t)
    }
    fn forall_telescope_reducing(&mut self, t: Expr) -> R<(Vec<Expr>, Expr)> {
        Meta::forall_telescope_reducing(self, t)
    }
    fn instantiate_beta_rev(&mut self, e: Expr, args: &[Expr]) -> Expr {
        Meta::instantiate_beta_rev(self, e, args)
    }
    fn consume_type_annotations(&mut self, e: Expr) -> Expr {
        Meta::consume_type_annotations(self, e)
    }
    fn kabstract(&mut self, e: Expr, p: Expr, occs: &crate::meta::kabstract::Occurrences) -> R<Expr> {
        Meta::kabstract(self, e, p, occs)
    }
    fn same_head_index(&mut self, e: Expr, p: Expr) -> bool {
        Meta::same_head_index(self, e, p)
    }
    fn mk_nat_big(&mut self, n: BigUint) -> Expr {
        Meta::mk_nat_big(self, n)
    }

    fn eval_nat(&mut self, e: Expr) -> Option<num_bigint::BigUint> {
        Meta::eval_nat(self, e)
    }
    fn is_nat_offset(&mut self, e: Expr) -> R<Option<(Expr, u64)>> {
        Meta::is_nat_offset(self, e)
    }
    fn set_at_matcher(&mut self, on: bool) -> bool {
        std::mem::replace(&mut self.at_matcher, on)
    }
    fn is_prop(&mut self, e: Expr) -> R<bool> {
        Meta::is_prop(self, e)
    }
    fn is_proof(&mut self, e: Expr) -> R<bool> {
        Meta::is_proof(self, e)
    }
    fn project_core(&mut self, e: Expr, i: u32) -> R<Option<Expr>> {
        Meta::project_core(self, e, i)
    }
    fn project(&mut self, e: Expr, i: u32) -> R<Option<Expr>> {
        Meta::project(self, e, i)
    }
    fn is_constructor_app(&mut self, e: Expr) -> Option<Name> {
        Meta::is_constructor_app(self, e)
    }
    fn dt_get_unify(&mut self, trie: &crate::meta::discr::Trie, e: Expr) -> R<Vec<u32>> {
        Meta::dt_get_unify(self, trie, e)
    }
    fn dt_get_match<T: crate::meta::discr::TrieRead + ?Sized>(&mut self, trie: &T, e: Expr) -> R<Vec<u32>> {
        Meta::dt_get_match(self, trie, e)
    }
    fn dt_get_match_with_extra<T: crate::meta::discr::MatchTree + ?Sized>(&mut self, trie: &T, e: Expr) -> R<Vec<(T::Value, u32)>> {
        Meta::dt_get_match_with_extra(self, trie, e)
    }
    fn dt_get_match_liberal<T: crate::meta::discr::MatchTree + ?Sized>(&mut self, trie: &T, e: Expr) -> R<Vec<(T::Value, u32)>> {
        Meta::dt_get_match_liberal(self, trie, e)
    }
    fn visible_module(&self, m: u32) -> bool {
        Meta::visible_module(self, m)
    }
    fn visible_module_named(&self, module: Name) -> bool {
        self.modules.as_ref().is_none_or(|ms| ms.index(module).is_some_and(|m| self.visible_module(m)))
    }
    fn import_all_modules(&self) -> &[Name] {
        &self.import_all_modules
    }
    fn exporting(&self) -> bool {
        self.exporting
    }
    fn set_exporting(&mut self, exporting: bool) {
        Meta::set_exporting(self, exporting)
    }
    fn visible_entry(&self, m: u32, n: Name) -> bool {
        Meta::visible_entry(self, m, n)
    }
    fn module_part_constant_names(&self, module: Name, private: bool) -> Vec<Name> {
        let Some(modules) = self.modules.as_ref() else { return Vec::new() };
        let Some(m) = modules.index(module) else { return Vec::new() };
        let limit = self.env.len().min(self.environment_limit);
        modules.held_constants(m)
            .filter(|&i| i < limit && modules.part_form(m, i, private).is_some())
            .map(|i| self.env.name_at(i))
            .collect()
    }
    fn module_part_forms(&self, module: Name, private: bool) -> Vec<(usize, bool)> {
        let Some(modules) = self.modules.as_ref() else { return Vec::new() };
        let Some(m) = modules.index(module) else { return Vec::new() };
        let limit = self.env.len().min(self.environment_limit);
        modules.held_constants(m)
            .filter(|&i| i < limit)
            .filter_map(|i| Some((i, modules.part_form(m, i, private)?)))
            .collect()
    }
    fn module_is_module(&self, module: Name) -> Option<bool> {
        let modules = self.modules.as_ref()?;
        Some(modules.is_module(modules.index(module)?))
    }
    fn module_constants(&self, module: Name, private: bool) -> Vec<Name> {
        let Some(modules) = self.modules.as_ref() else { return Vec::new() };
        let Some(m) = modules.index(module) else { return Vec::new() };
        let limit = self.env.len().min(self.environment_limit);
        modules.held_constants(m)
            .filter(|&i| i < limit)
            .filter(|&i| private || modules.exported_form(m, i) != Some(crate::modules::Exported::Absent))
            .map(|i| self.env.name_at(i))
            .collect()
    }
    fn module_imports(&self, module: Name) -> Option<(bool, Vec<(Name, bool, bool, bool)>)> {
        let modules = self.modules.as_ref()?;
        Some(modules.direct_imports(modules.index(module)?))
    }
    fn namespace_exported(&mut self, n: Name) -> bool {
        let (Some(modules), Some(current)) = (&self.modules, self.modules.as_ref().and_then(|m| m.current)) else {
            // Without module records every import is a public one.
            return self.info.namespaces.contains(&n);
        };
        let exported = modules.visible(current);
        self.info.namespace_modules(n).any(|m| m == crate::info::ALWAYS
            || (modules.is_module(current) && m != current && exported.exports(m)))
    }
    fn module_header(&self, module: Name) -> Option<crate::modules::ModuleHeader> {
        let modules = self.modules.as_ref()?;
        Some(modules.header(modules.index(module)?))
    }
    fn loads_module(&self, module: Name) -> bool {
        match (&self.modules, &self.loaded) {
            (Some(ms), Some(loaded)) => ms.index(module).is_some_and(|m| loaded.contains(m)),
            _ => true,
        }
    }
    fn set_server_level(&mut self, module: Name, server: bool) {
        let modules = self.modules.as_mut().expect("the build's modules");
        let m = modules.index(module).expect("a module of the build");
        modules.set_server_level(m, server);
    }
    fn server_level(&self, module: Name) -> bool {
        self.modules.as_ref().is_some_and(|modules| modules.index(module).is_some_and(|m| modules.server_level(m)))
    }
    fn module_of(&self, n: Name) -> Option<Name> {
        let modules = self.modules.as_ref()?;
        let i = self.env.index_of(n)?;
        let m = modules.of_const(i);
        (Some(m) != modules.current).then(|| modules.name(m))
    }
    fn module_holders(&self, n: Name) -> Vec<Name> {
        let Some(modules) = self.modules.as_ref() else { return Vec::new() };
        let Some(i) = self.env.index_of(n) else { return Vec::new() };
        // Every copy of the name, held by a module whose data the module loads: modules that realized it independently,
        // neither importing the other, each installed their own or adopted an identical one, and import merges them. A
        // module adopting the copy of a module the module does not load holds it all the same.
        let copies = std::iter::once(i).chain(self.env.copies(n).into_iter().flatten().map(|&j| j as usize));
        let mut holders: Vec<Name> = Vec::new();
        for j in copies {
            for m in modules.holders(self.visible_constants.as_ref(), j).filter(|&m| Some(m) != modules.current && self.loads_module_data(m)).map(|m| modules.name(m)) {
                if !holders.contains(&m) { holders.push(m); }
            }
        }
        holders
    }
    fn module_holder_pos(&self, n: Name, current: Name, positions: &rustc_hash::FxHashMap<Name, usize>) -> Option<Option<usize>> {
        let modules = self.modules.as_ref()?;
        let i = self.env.index_of(n)?;
        let owner_id = modules.of_const(i);
        if Some(owner_id) == modules.current {
            return None;
        }
        let owner = modules.name(owner_id);
        let mut min_pos: Option<usize> = None;
        let mut all_current = true;
        let copies = std::iter::once(i).chain(self.env.copies(n).into_iter().flatten().map(|&j| j as usize));
        for j in copies {
            for m in modules.holders(self.visible_constants.as_ref(), j) {
                if Some(m) == modules.current || !self.loads_module_data(m) {
                    continue;
                }
                let name = modules.name(m);
                if name != current {
                    all_current = false;
                }
                if let Some(&p) = positions.get(&name) {
                    min_pos = Some(match min_pos {
                        Some(cur) => cur.min(p),
                        None => p,
                    });
                }
            }
        }
        if min_pos.is_some() {
            return Some(min_pos);
        }
        if owner == current && all_current {
            return Some(None);
        }
        None
    }
    fn dt_path(&mut self, e: Expr, no_index_at_args: bool) -> R<Vec<crate::meta::discr::Key>> {
        Meta::dt_path(self, e, no_index_at_args)
    }
}
