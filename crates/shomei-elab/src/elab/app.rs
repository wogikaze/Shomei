//! Function applications, identifiers and field notation (Lean's `Elab/App.lean`).
use crate::core::Core;
use super::{CompileErrors, Elab, Postpone, SynthKind};
use crate::expr::{E, Expr, BI};
use crate::level::Level;
use crate::meta::{Ex, LeanThrow, Msg, MKind, R, Transparency as T, err};
use crate::name::Name;
use rustc_hash::FxHashSet;
use crate::syntax::Syntax;

#[derive(Clone, Debug)]
pub enum Arg {
    Stx(Syntax),
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub struct NamedArg {
    /// The `(name := val)` syntax (missing for an argument the elaborator makes).
    pub reference: Syntax,
    pub name: Name,
    pub val: Arg,
    pub num_implicit: u32,
}

#[derive(Clone, Debug)]
pub(super) enum LVal {
    /// A field index, its explicit universe levels.
    Idx(u32, Vec<Level>, Syntax),
    /// A field, its explicit universe levels, and for an identifier's first field the identifier's fields from it
    /// (`suffix?`).
    Field(Name, Vec<Level>, Option<Name>, Syntax, Option<IdentComponent>),
}

/// A component of a dotted identifier. `fields` keeps the remaining prefix as one identifier.
#[derive(Clone, Copy, Debug)]
pub(super) struct IdentComponent {
    pub index: usize,
    pub fields: Option<usize>,
}

enum DottedResolution {
    Constant(Name),
    Local(Expr),
}

enum LRes {
    ProjIdx(Name, u32),
    ProjFn(Name, Name, Name, Vec<Level>),
    Const(Name, Name, Name, Vec<Level>),
    /// A recursive call through the auxiliary local of a definition being defined, with the type's name.
    LocalRec(Name, Expr),
}

/// Full cross-command elaborator state checkpoint used by the LSP incremental file worker
/// to roll back cleanly to any prior command boundary.
pub(crate) struct CommandElabSnapshot {
    env: EnvSaved,
    scope: super::Scope,
    scopes: Vec<super::command::OuterScope>,
    scope_generation: u64,
    parser_scopes: usize,
    command_aux_name_idx: usize,
    module_records_len: usize,
    file_namespaces: super::PersistentSet<Name>,
    new_namespaces: Vec<Name>,
    decl_refs: rustc_hash::FxHashMap<Name, Syntax>,
    suppressed_decls: rustc_hash::FxHashSet<Name>,
    refused_consts: Vec<Name>,
    declaration_options: super::PersistentMap<Name, (crate::meta::Opts, super::lean_meta::ScopeOptions)>,
    extern_decls: super::PersistentSet<Name>,
    marked_meta: super::MarkedMeta,
    module_macros: super::local_entries::LocalEntries<(u64, Option<Name>, std::sync::Arc<super::syntax_cmds::native_macro::NativeMacro>)>,
    macro_seq: u64,
    rec_eqn_infos: rustc_hash::FxHashMap<Name, std::sync::Arc<super::predef::fun_ind::RecEqnInfo>>,
    pf_eqn_infos: rustc_hash::FxHashMap<Name, std::sync::Arc<super::predef::partial_fixpoint::EqnInfo>>,
    fun_ind_infos: rustc_hash::FxHashMap<Name, super::predef::fun_ind::FunIndInfo>,
    height_overrides: rustc_hash::FxHashMap<Name, u32>,
    equation_views: super::predef::EquationViews,
    realized_by: super::PersistentMap<Name, super::Realization>,
    realized_consts: super::PersistentSet<Name>,
    realizations_enabled: super::PersistentMap<Name, usize>,
    realization_env_len: super::PersistentMap<Name, usize>,
    held_realizations: rustc_hash::FxHashMap<Name, super::HeldRealization>,
    realized_for: rustc_hash::FxHashMap<Name, Vec<(Option<usize>, super::RealizationOwner)>>,
    realization_owners_generation: u64,
    realizations_of: rustc_hash::FxHashMap<Name, Vec<Name>>,
    async_realized: super::PersistentSet<Name>,
    branch_only_realized: super::PersistentSet<Name>,
    private_realizations: super::PersistentSet<Name>,
    unsafe_cliques: rustc_hash::FxHashSet<Name>,
    proof_branches: super::PersistentMap<Name, std::sync::Arc<[Name]>>,
    dropped_realized: super::PersistentSet<Name>,
    method_specs: rustc_hash::FxHashMap<Name, super::method_specs::MethodSpecsAttr>,
}

/// The elaboration state saved for overloaded alternatives.
pub struct ElabSaved<C: Core> {
    meta: C::Saved,
    messages: super::log::MessageLog,
    pub(super) env: EnvSaved,
    pending: super::Pending,
    level_errors: super::level_errors::LevelErrors,
    synth: super::Synth,
    synth_refs: super::SynthRefs,
    mvar_errors: super::mvar_errors::MVarErrors,
    level_names: usize,
    next_param_idx: u32,
    let_recs: usize,
    info_assignment: super::info_tree::InfoAssignment,
}

/// Lean's environment in the elaboration state: the constants, Lean code's environment, the auxiliary declarations,
/// the aux lemma cache and the info they changed, the matchers, the records and the realizations' marks (the
/// declaration name generator stays advanced).
pub(super) struct EnvSaved {
    environment: crate::meta::realize::Checkpoint,
    lean_environment: super::lean_meta::EnvironmentCheckpoint,
    hint_scope: super::local_entries::LocalEntries<crate::info::UnificationHintScope>,
    outer_hint_scopes: smallvec::SmallVec<[super::local_entries::LocalEntries<crate::info::UnificationHintScope>; 4]>,
    aux_decls: usize,
    command_aux_commits: usize,
    aux_lemmas: usize,
    aux_restore: usize,
    matchers: usize,
    entries: usize,
    layers: (crate::record::RecordLayerMask, crate::record::RecordLayerMask),
    compiled_groups: usize,
    inline_marks: usize,
    implemented_by: usize,
    marked_meta: usize,
    effects: (usize, usize, usize, usize),
    realized: usize,
    eqn_thm_owner: im::HashMap<crate::name::Name, crate::name::Name>,
}

/// An overloaded alternative's state (Lean's `observing`): its metavariable assignments, pending problems, level
/// names, and what it added to the environment, replayed onto the base state when it is chosen (`applyResult`).
#[derive(Clone)]
pub(super) struct ElabBranch<S> {
    meta: S,
    pending: super::Pending,
    level_errors: super::level_errors::LevelErrors,
    synth: super::Synth,
    synth_refs: super::SynthRefs,
    level_names: Vec<Name>,
    let_recs: Vec<Vec<super::let_rec::LetRecToLift>>,
    next_param_idx: u32,
    messages: super::log::MessageLog,
    mvar_errors: super::mvar_errors::MVarErrors,
    env: std::sync::Arc<EnvForward>,
    info_assignment: super::info_tree::InfoAssignment,
    info_trees: Vec<super::info_tree::Tree>,
}

type AppResults<S> = Vec<(R<Expr>, Option<ElabBranch<S>>, Vec<(Syntax, usize)>)>;

/// The elaboration state of the running Lean task that its native calls keep while Lean code they called runs: its
/// term state, the messages, snapshot tasks, info trees and traces its calls recorded and the settings its frames
/// set. Each task has its own, as a thread of its own has in stock (`Elab::swap_task_term`).
pub(crate) struct TaskTerm {
    reference: Syntax,
    messages: super::log::MessageLog,
    info: super::info_tree::State,
    traces: super::lean_meta::traces::Traces,
    pending: super::Pending,
    level_errors: super::level_errors::LevelErrors,
    synth: super::Synth,
    synth_refs: super::SynthRefs,
    level_names: Vec<Name>,
    let_recs: Vec<Vec<super::let_rec::LetRecToLift>>,
    next_param_idx: u32,
    mvar_errors: super::mvar_errors::MVarErrors,
    may_postpone: bool,
    err_to_sorry: bool,
    check_deprecated: bool,
    tactic_recover: bool,
    heed_elab_as_elim: bool,
    depth: usize,
    discarding_errors: u32,
    term_reader: super::lean_meta::TermReader,
    auto_bound: Option<Vec<Expr>>,
    auto_bound_forbidden: Vec<Name>,
    in_pattern: bool,
    holes_as_synthetic_opaque: bool,
    ignore_tc_failures: bool,
    save_rec_app_syntax: bool,
    suppress_elab_errors: bool,
    pattern_refinement: Option<(usize, Vec<usize>)>,
    /// The command's asynchronous realizations its frontend linters find (`Elab::linter_realized`): a linter's snapshot
    /// task, which runs after the command, keeps the set of the linters' run that forked it.
    linter_realized: rustc_hash::FxHashSet<Name>,
}

/// What an elaboration added to the environment since a saved state: the state after it and the logs' entries since,
/// with the realization marks and branch declarations as it left them.
pub(super) struct EnvForward {
    after: EnvSaved,
    entries_since: crate::meta::realize::BranchEntries,
    aux_decls: Vec<super::decl::AuxDecl>,
    command_aux_commits: Vec<super::CommandAuxCommit>,
    aux_lemmas: Vec<super::AuxLemma>,
    aux_restore: Vec<super::AuxRegistration>,
    matchers: Vec<super::matcher::ModuleMatcher>,
    entries: super::command::TaggedEntries,
    compile_queue: Vec<super::CompileGroup>,
    inline_marks: Vec<(Name, u8, bool)>,
    implemented_by: Vec<(Name, Name)>,
    marked_meta: Vec<Name>,
    effects: (Vec<crate::env::Const>, super::command::TaggedEntries, Vec<super::command::ParserEffect>, Vec<(super::command::HandlerCommand, super::command::HandlerScope)>),
    realized: Vec<super::RealizationUndo>,
    realized_now: Vec<(Name, bool, bool)>,
    branch_decls: Vec<Name>,
    registrations: Vec<super::decl::AuxRestore>,
}

struct AppState {
    f: Expr,
    ftype: Expr,
    fargs: Vec<Expr>,
    args: Vec<Arg>,
    named: Vec<NamedArg>,
    expected: Option<Expr>,
    /// The eta arguments' locals and their parameters' names (`ElabAppArgs.State.etaArgs`).
    eta_args: Vec<(Name, Expr)>,
    inst_mvars: Vec<u32>,
    implicit_errors: Vec<u32>,
    propagate_expected: bool,
    result_out_param: Option<u32>,
    explicit: bool,
    ellipsis: bool,
    num_implicit: u32,
    out_param_support: bool,
    /// The parameter names met so far (`foundNamedArgs`), which an invalid argument name's hint offers.
    found_named: Vec<Name>,
}

impl<C: Core> Elab<C> {
    pub fn save_elab(&self) -> ElabSaved<C> {
        ElabSaved {
            meta: self.m.save(),
            messages: self.messages.clone(),
            env: self.save_env(),
            pending: self.pending.clone(),
            level_errors: self.level_errors.clone(),
            synth: self.synth.clone(),
            synth_refs: self.synth_refs.clone(),
            mvar_errors: self.mvar_errors.clone(),
            level_names: self.level_names.len(),
            next_param_idx: self.next_param_idx,
            let_recs: self.let_recs_to_lift.len(),
            info_assignment: self.info.assignment.clone(),
        }
    }
    pub fn restore_elab(&mut self, s: &ElabSaved<C>) {
        self.m.restore(s.meta.clone());
        self.restore_term_state(s);
        self.restore_env(&s.env);
        super::lean_meta::retain_declared_realizations::<C>(&self.realizations_enabled);
    }

    fn restore_term_state(&mut self, s: &ElabSaved<C>) {
        self.messages = s.messages.clone();
        self.pending = s.pending.clone();
        self.level_errors = s.level_errors.clone();
        self.synth = s.synth.clone();
        self.synth_refs = s.synth_refs.clone();
        self.mvar_errors = s.mvar_errors.clone();
        self.level_names.truncate(s.level_names);
        self.next_param_idx = s.next_param_idx;
        self.let_recs_to_lift.truncate(s.let_recs);
    }

    /// Run a tactic in a saved ancestor and return to the current branch. Keep the info
    /// trees from the replay as Lean's tactic-state restore does.
    pub(super) fn with_saved_tactic_state<T>(&mut self, base: &ElabSaved<C>, f: impl FnOnce(&mut Self) -> T) -> T {
        let current = self.save_elab();
        let meta = self.m.snapshot(&base.meta);
        let lctx = self.m.lctx();
        let env = self.env_forward(&base.env);
        let levels = self.level_names.split_off(base.level_names);
        let recs = self.let_recs_to_lift.split_off(base.let_recs);
        self.restore_elab(base);
        let result = f(self);
        self.restore_elab(base);
        self.m.goto(&base.meta, &meta);
        self.m.set_lctx(lctx);
        self.replay_env(&env);
        self.restore_term_state(&current);
        self.level_names.extend(levels);
        self.let_recs_to_lift.extend(recs);
        result
    }

    pub(super) fn save_env(&self) -> EnvSaved {
        EnvSaved {
            environment: self.m.environment_checkpoint(),
            lean_environment: super::lean_meta::environment_checkpoint::<C>(),
            hint_scope: self.scope.unification_hint_scope.clone(),
            outer_hint_scopes: self.scopes.iter().map(|s| s.saved.unification_hint_scope.clone()).collect(),
            aux_decls: self.aux_decls.len(),
            command_aux_commits: self.command_aux_commits.len(),
            aux_lemmas: self.module_aux_lemmas.len(),
            aux_restore: self.aux_restore.len(),
            matchers: self.module_matchers.len(),
            entries: self.new_entries.len(),
            layers: (self.new_entries.save_visibility(), self.effects.entries.save_visibility()),
            compiled_groups: self.compile_queue.len(),
            inline_marks: self.inline_marks.len(),
            implemented_by: self.implemented_by.len(),
            marked_meta: self.marked_meta.len(),
            effects: (self.effects.consts.len(), self.effects.entries.len(), self.effects.parser.len(), self.effects.commands.len()),
            realized: self.realized_undo.len(),
            eqn_thm_owner: self.eqn_thm_owner.clone(),
        }
    }
    /// What was added to the environment since `base`, to replay with [`Self::replay_env`].
    pub(super) fn env_forward(&self, base: &EnvSaved) -> EnvForward {
        let realized: Vec<super::RealizationUndo> = self.realized_undo[base.realized.min(self.realized_undo.len())..].to_vec();
        let realized_now = realized.iter().map(|&super::RealizationUndo { name: n, .. }| (n, self.branch_realized.contains(&n), self.async_realized.contains(&n))).collect();
        let command_aux_commits: Vec<super::CommandAuxCommit> =
            self.command_aux_commits[base.command_aux_commits.min(self.command_aux_commits.len())..].to_vec();
        let (aux_decls, compile_queue, inline_marks, implemented_by) = if command_aux_commits.is_empty() {
            (
                self.aux_decls[base.aux_decls..].to_vec(),
                self.compile_queue[base.compiled_groups..].to_vec(),
                self.inline_marks[base.inline_marks..].to_vec(),
                self.implemented_by[base.implemented_by..].to_vec(),
            )
        } else {
            (
                self.aux_decls.to_vec(),
                self.compile_queue.clone(),
                self.inline_marks.clone(),
                self.implemented_by.clone(),
            )
        };
        let branch_decls = aux_decls.iter().map(|d| d.name).filter(|n| self.branch_decls.contains(n)).collect();
        EnvForward {
            after: self.save_env(),
            entries_since: self.m.branch_entries(&base.environment),
            aux_decls,
            command_aux_commits,
            aux_lemmas: self.module_aux_lemmas[base.aux_lemmas..].to_vec(),
            aux_restore: self.aux_restore[base.aux_restore..].to_vec(),
            matchers: self.module_matchers[base.matchers..].to_vec(),
            entries: self.new_entries.since(base.entries),
            compile_queue,
            inline_marks,
            implemented_by,
            marked_meta: self.marked_meta.since(base.marked_meta),
            effects: (
                self.effects.consts[base.effects.0..].to_vec(),
                self.effects.entries.since(base.effects.1),
                self.effects.parser[base.effects.2.min(self.effects.parser.len())..].to_vec(),
                self.effects.commands[base.effects.3..].to_vec(),
            ),
            realized,
            realized_now,
            branch_decls,
            registrations: self.aux_registrations(base.aux_restore),
        }
    }
    /// Replay `f` onto the state it was taken from (Lean's `SavedState.restore` of an observed alternative).
    pub(super) fn replay_env(&mut self, f: &EnvForward) {
        self.m.resume_branch_entries(&f.entries_since);
        if f.command_aux_commits.is_empty() {
            self.aux_decls.extend(f.aux_decls.iter().cloned());
            self.compile_queue.extend(f.compile_queue.iter().cloned());
            self.inline_marks.extend(f.inline_marks.iter().copied());
            self.implemented_by.extend(f.implemented_by.iter().copied());
        } else {
            self.command_aux_commits.extend(f.command_aux_commits.iter().cloned());
            self.aux_decls.replace_all(f.aux_decls.clone());
            self.compile_queue.clone_from(&f.compile_queue);
            self.inline_marks.clone_from(&f.inline_marks);
            self.implemented_by.clone_from(&f.implemented_by);
        }
        self.module_aux_lemmas.extend(f.aux_lemmas.iter().copied());
        self.aux_restore.extend(f.aux_restore.iter().cloned());
        self.module_matchers.extend(f.matchers.iter().copied());
        self.new_entries.extend_tagged(&f.entries);
        self.marked_meta.extend(&f.marked_meta);
        self.effects.consts.extend(f.effects.0.iter().cloned());
        self.effects.entries.extend_tagged(&f.effects.1);
        self.effects.parser.extend(f.effects.2.iter().cloned());
        self.effects.commands.extend(f.effects.3.iter().cloned());
        self.realized_undo.extend(f.realized.iter().copied());
        for &(n, branch, asynchronous) in &f.realized_now {
            if branch { self.branch_realized.insert(n); } else { self.branch_realized.remove(&n); }
            if asynchronous { self.async_realized.insert(n); } else { self.async_realized.remove(&n); }
            self.dropped_realized.remove(&n);
        }
        self.branch_decls.extend(f.branch_decls.iter().copied());
        self.eqn_thm_owner = f.after.eqn_thm_owner.clone();
        self.restore_hint_scopes(&f.after);
        self.new_entries.restore_visibility(&f.after.layers.0);
        self.effects.entries.restore_visibility(&f.after.layers.1);
        let aux = self.m.aux_len();
        if self.m.restore_environment(&f.after.environment) {
            self.simp_const_thms.clear();
            self.simp_const_thms_decl.clear();
            self.simp_param_deps.clear();
            self.simp_unify_failed.clear();
        }
        self.restore_aux_registrations(f.registrations.clone());
        super::lean_meta::restore_environment::<C>(&f.after.lean_environment, true);
        debug_assert_eq!(aux, self.m.aux_len(), "the replayed auxiliary declarations are the state's");
    }

    fn restore_hint_scopes(&mut self, saved: &EnvSaved) {
        self.scope.unification_hint_scope.clone_from(&saved.hint_scope);
        for (scope, hints) in self.scopes.iter_mut().zip(&saved.outer_hint_scopes) {
            scope.saved.unification_hint_scope.clone_from(hints);
        }
    }

    fn restore_command_aux_commits(&mut self, saved_commits: usize) {
        while self.command_aux_commits.len() > saved_commits {
            let c = self.command_aux_commits.pop().expect("a command aux commit past the checkpoint");
            self.aux_decls.splice_at(c.mark, c.aux_decls);
            for (idx, registration) in c.aux_registrations {
                let pos = idx.min(self.aux_restore.len());
                self.aux_restore.insert(pos, registration);
            }
            for (idx, group) in c.compile_queue {
                let pos = idx.min(self.compile_queue.len());
                self.compile_queue.insert(pos, group);
            }
            for (idx, mark) in c.inline_marks {
                let pos = idx.min(self.inline_marks.len());
                self.inline_marks.insert(pos, mark);
            }
            for (idx, imp) in c.implemented_by {
                let pos = idx.min(self.implemented_by.len());
                self.implemented_by.insert(pos, imp);
            }
        }
    }

    pub(super) fn restore_env(&mut self, s: &EnvSaved) {
        self.restore_hint_scopes(s);
        self.restore_command_aux_commits(s.command_aux_commits);
        let dropped_aux: Vec<Name> = self.aux_decls[s.aux_decls.min(self.aux_decls.len())..]
            .iter()
            .map(|d| d.name)
            .collect();
        for &name in &dropped_aux {
            self.branch_decls.remove(&name);
        }
        self.truncate_module_lists(s.aux_decls, s.aux_lemmas, s.matchers);
        if !dropped_aux.is_empty() {
            self.m.retract_pending_decide(&dropped_aux);
        }
        while self.aux_restore.len() > s.aux_restore {
            let entry = self.aux_restore.pop().expect("an entry past the saved length");
            if entry.suspended.is_none() { self.undo_aux(entry.restore); }
        }
        self.eqn_thm_owner = s.eqn_thm_owner.clone();
        self.new_entries.truncate(s.entries);
        self.new_entries.restore_visibility(&s.layers.0);
        self.effects.entries.restore_visibility(&s.layers.1);
        self.compile_queue.truncate(s.compiled_groups);
        self.inline_marks.truncate(s.inline_marks);
        self.implemented_by.truncate(s.implemented_by);
        self.marked_meta.truncate(s.marked_meta);
        self.effects.consts.truncate(s.effects.0);
        self.effects.entries.truncate(s.effects.1);
        self.effects.parser.truncate(s.effects.2);
        self.effects.commands.truncate(s.effects.3);
        let mut undone = Vec::new();
        while self.realized_undo.len() > s.realized {
            let super::RealizationUndo { name: n, branch, asynchronous, .. } = self.realized_undo.pop().expect("a realization mark past the checkpoint");
            if branch { self.branch_realized.insert(n); } else { self.branch_realized.remove(&n); }
            if asynchronous { self.async_realized.insert(n); } else { self.async_realized.remove(&n); }
            undone.push(n);
        }
        let aux = self.m.aux_len();
        let native_restored = self.m.restore_environment(&s.environment);
        // A realization the restore took back with its constant is realized again by the next request. One whose
        // constant the engine keeps (an asynchronous proof's, made in its realization context) stays memoized, as
        // Lean's realization context outlives the environment's restore: the next request replays it.
        for n in undone {
            if self.m.find(n).is_none() {
                self.dropped_realized.insert(n);
            }
        }
        if native_restored {
            self.simp_const_thms.clear();
            self.simp_const_thms_decl.clear();
            self.simp_param_deps.clear();
            self.simp_unify_failed.clear();
        }
        // Lean code's constant lookups may have read the auxiliary declarations the restore dropped.
        super::lean_meta::restore_environment::<C>(&s.lean_environment, native_restored || self.m.aux_len() != aux);
    }

    pub(crate) fn save_command_snapshot(&self) -> CommandElabSnapshot {
        CommandElabSnapshot {
            env: self.save_env(),
            scope: self.scope.clone(),
            scopes: self.scopes.clone(),
            scope_generation: self.scope_generation,
            parser_scopes: self.parser_scopes,
            command_aux_name_idx: self.command_aux_name_idx,
            module_records_len: self.module_records.len(),
            file_namespaces: self.file_namespaces.clone(),
            new_namespaces: self.new_namespaces.clone(),
            decl_refs: self.decl_refs.clone(),
            suppressed_decls: self.suppressed_decls.clone(),
            refused_consts: self.refused_consts.clone(),
            declaration_options: self.declaration_options.clone(),
            extern_decls: self.extern_decls.clone(),
            marked_meta: self.marked_meta.clone(),
            module_macros: self.module_macros.clone(),
            macro_seq: self.macro_seq,
            rec_eqn_infos: self.rec_eqn_infos.clone(),
            pf_eqn_infos: self.pf_eqn_infos.clone(),
            fun_ind_infos: self.fun_ind_infos.clone(),
            height_overrides: self.height_overrides.clone(),
            equation_views: self.equation_views.clone(),
            realized_by: self.realized_by.clone(),
            realized_consts: self.realized_consts.clone(),
            realizations_enabled: self.realizations_enabled.clone(),
            realization_env_len: self.realization_env_len.clone(),
            held_realizations: self.held_realizations.clone(),
            realized_for: self.realized_for.clone(),
            realization_owners_generation: self.realization_owners_generation,
            realizations_of: self.realizations_of.clone(),
            async_realized: self.async_realized.clone(),
            branch_only_realized: self.branch_only_realized.clone(),
            private_realizations: self.private_realizations.clone(),
            unsafe_cliques: self.unsafe_cliques.clone(),
            proof_branches: self.proof_branches.clone(),
            dropped_realized: self.dropped_realized.clone(),
            method_specs: self.method_specs.clone(),
        }
    }

    pub(crate) fn restore_command_snapshot(&mut self, s: &CommandElabSnapshot) {
        self.scope = s.scope.clone();
        self.scopes = s.scopes.clone();
        self.scope_generation = s.scope_generation.max(self.scope_generation + 1);
        self.parser_scopes = s.parser_scopes;
        self.command_aux_name_idx = s.command_aux_name_idx;
        self.module_records.truncate(s.module_records_len);
        self.file_namespaces = s.file_namespaces.clone();
        self.new_namespaces = s.new_namespaces.clone();
        self.decl_refs = s.decl_refs.clone();
        self.decl_kernel.clear();
        self.decl_kernel_seq = 0;
        self.sorry_marker_decls.clear();
        self.task_had_err_or_sorry = false;
        self.suppressed_decls = s.suppressed_decls.clone();
        self.refused_consts = s.refused_consts.clone();
        self.declaration_options = s.declaration_options.clone();
        self.extern_decls = s.extern_decls.clone();
        self.marked_meta = s.marked_meta.clone();
        self.module_macros = s.module_macros.clone();
        self.macro_seq = s.macro_seq;
        self.rec_eqn_infos = s.rec_eqn_infos.clone();
        self.pf_eqn_infos = s.pf_eqn_infos.clone();
        self.fun_ind_infos = s.fun_ind_infos.clone();
        self.height_overrides = s.height_overrides.clone();
        self.equation_views = s.equation_views.clone();
        self.realized_by = s.realized_by.clone();
        self.realized_consts = s.realized_consts.clone();
        self.realizations_enabled = s.realizations_enabled.clone();
        self.realization_env_len = s.realization_env_len.clone();
        self.held_realizations = s.held_realizations.clone();
        self.realized_for = s.realized_for.clone();
        self.realization_owners_generation = s.realization_owners_generation.max(self.realization_owners_generation + 1);
        self.realizations_of = s.realizations_of.clone();
        self.async_realized = s.async_realized.clone();
        self.branch_only_realized = s.branch_only_realized.clone();
        self.private_realizations = s.private_realizations.clone();
        self.unsafe_cliques = s.unsafe_cliques.clone();
        self.proof_branches = s.proof_branches.clone();
        self.dropped_realized = s.dropped_realized.clone();
        self.method_specs = s.method_specs.clone();

        self.restore_env(&s.env);
        self.scope.sync(&mut self.m);

        // Re-apply active scope options over project options.
        let mut opts = self.m.project_opts();
        for (k, v) in self.scope.options.iter() {
            opts.set(k, v);
        }
        *self.m.opts_mut() = opts;

        // Clear caches that depend on command-local declarations or macros.
        self.deprecated_syntax = None;
        self.lean_handlers.clear();
        self.macro_candidates_of.clear();
        self.extra_mod_uses_of.clear();
        self.simp_const_thms.clear();
        self.simp_const_thms_decl.clear();
        self.simp_param_deps.clear();
        self.simp_unify_failed.clear();
        self.simp_local_blocks.clear();
        self.omega_heads.clear();
        self.messages = Default::default();
        // The task logs and proof trees a rolled-back command left for its end are gone with it.
        self.task_logs.clear();
        self.task_had_err_or_sorry = false;
        self.sorry_marker_decls.clear();
        self.info.lazy.clear();
        self.suppress_elab_errors = false;
    }

    /// Lean's `withoutModifyingEnv'`: `f`, then the environment as it was before, and the definitions and theorems
    /// `f` added (its auxiliary declarations and realizations among them), in the order it added them, as
    /// `(name, level parameters, value)` for `unfoldDeclsFrom`.
    pub(super) fn without_modifying_env<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> (R<T>, Vec<(Name, Vec<Name>, Expr)>) {
        let s = self.save_env();
        let consts0 = self.m.env().len();
        let r = f(self);
        let mut added: Vec<(Name, Vec<Name>, Expr)> = Vec::new();
        for c in self.m.env().since(self.m.st_ref(), consts0) {
            if let crate::env::Kind::Def { value, .. } = c.kind {
                added.push((c.name, c.lparams.clone(), value));
            } else if let crate::env::Kind::Thm { ref value, .. } = c.kind {
                added.push((c.name, c.lparams.clone(), self.m.thm_value(value)));
            }
        }
        self.restore_command_aux_commits(s.command_aux_commits);
        for d in &self.aux_decls[s.aux_decls.min(self.aux_decls.len())..] {
            if !added.iter().any(|a| a.0 == d.name) {
                added.push((d.name, d.lparams.clone(), d.value));
            }
        }
        self.restore_env(&s);
        (r, added)
    }

    // Entry points.

    /// Lean's `elabApp`, under `universeConstraintsCheckpoint`.
    pub fn elab_app_stx(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.universe_constraints_checkpoint(|me| {
            let f = stx.arg(0);
            let (named, args, ellipsis) = me.expand_app_args(stx.arg(1).args());
            let value = me.elab_app_aux(&f, named, args, ellipsis, expected)?;
            Ok(me.annotate_rec_app(stx, value))
        })
    }

    /// Lean's `expandArgs`: named arguments, positional arguments, and the ellipsis flag.
    fn expand_app_args(&mut self, stxs: &[Syntax]) -> (Vec<NamedArg>, Vec<Arg>, bool) {
        let mut named = Vec::new();
        let mut args = Vec::new();
        let mut ellipsis = false;
        for a in stxs {
            if a.kind() == self.k.named_argument {
                let n = a.arg(1).ident_name().unwrap_or(Name::ANON);
                let n = self.m.st().names.erase_macro_scopes(n);
                named.push(NamedArg { reference: a.clone(), name: n, val: Arg::Stx(a.arg(3)), num_implicit: 0 });
            } else if a.kind() == self.k.ellipsis {
                ellipsis = true;
            } else {
                args.push(Arg::Stx(a.clone()));
            }
        }
        (named, args, ellipsis)
    }
    pub fn elab_atom(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let value = self.elab_app_aux(stx, Vec::new(), Vec::new(), false, expected)?;
        Ok(self.annotate_rec_app(stx, value))
    }

    /// `annotateIfRec`: preserve the reference while a recursive call is elaborated,
    /// including distinct occurrences of identical terms.
    fn annotate_rec_app(&mut self, stx: &Syntax, value: Expr) -> Expr {
        if !self.save_rec_app_syntax || self.aux_rec_decls.is_empty() {
            return value;
        }
        let E::FVar(f) = self.m.st_ref().get(self.m.st_ref().app_fn(value)) else { return value };
        if self.aux_rec_name(f).is_none() {
            return value;
        }
        let source = self.source();
        let syntax = crate::expr::syntax_value::SyntaxValue::capture(stx, &self.m.st_ref().names, &source);
        let key = self.m.n("_recApp");
        let mut fields = vec![(key, crate::expr::KVal::Syntax(syntax.into()))];
        if let Some(pos) = stx.head_pos() {
            fields.push((self.m.n("_recAppPos"), crate::expr::KVal::Nat(pos.into())));
        }
        let kv = self.m.st().kv(&fields);
        self.m.st().mdata(kv, value)
    }

    fn elab_app_aux(&mut self, f: &Syntax, named: Vec<NamedArg>, args: Vec<Arg>, ellipsis: bool, expected: Option<Expr>) -> R<Expr> {
        let base = self.save_elab();
        let mut results: AppResults<C::Snap> = Vec::new();
        self.elab_app_fn(f, Vec::new(), &named, &args, expected, false, ellipsis, false, &base, &mut results)?;
        let commit = |me: &mut Self, s: ElabBranch<C::Snap>, choices: Vec<(Syntax, usize)>, ok: bool| {
            me.goto_elab(&base, &s);
            me.info.assignment = s.info_assignment;
            if me.info.enabled {
                me.info.trees.extend(s.info_trees);
            }
            if ok {
                for (stx, chosen_alt_idx) in choices {
                    me.push_info_leaf(super::info_tree::Info::ChoiceResolution { stx, chosen_alt_idx });
                }
            }
        };
        if results.len() == 1 {
            let (r, snap, choices) = results.pop().unwrap();
            let ok = r.is_ok();
            if let Some(s) = snap {
                commit(self, s, choices, ok);
            } else if ok {
                for (stx, chosen_alt_idx) in choices {
                    self.push_info_leaf(super::info_tree::Info::ChoiceResolution { stx, chosen_alt_idx });
                }
            }
            return r;
        }
        let ok: Vec<usize> = (0..results.len()).filter(|&i| results[i].0.is_ok()).collect();
        if ok.len() == 1 {
            let (r, snap, choices) = results.swap_remove(ok[0]);
            commit(self, snap.unwrap(), choices, true);
            return r;
        }
        if ok.len() > 1 {
            // Prefer alternatives whose pending problems can all be solved.
            let mut good = Vec::new();
            for &i in &ok {
                let e = *results[i].0.as_ref().unwrap();
                if !matches!(self.m.st_ref().get(e), E::MVar(_)) {
                    good.push(i);
                    continue;
                }
                let snap = results[i].1.as_ref().unwrap().clone();
                self.goto_elab(&base, &snap);
                let record = self.info.enabled;
                if record { self.push_info_frame(); }
                let fine = self.synthesize(Postpone::Yes).is_ok() && {
                    let e2 = self.m.instantiate_mvars(e);
                    !(matches!(self.m.st().get(e2), E::MVar(m) if matches!(self.synth.get(&m), Some(SynthKind::Coe { .. }))))
                };
                if record { self.pop_info_frame(); }
                if fine {
                    good.push(i);
                }
            }
            self.restore_elab(&base);
            if good.len() == 1 {
                let (r, snap, choices) = results.swap_remove(good[0]);
                commit(self, snap.unwrap(), choices, true);
                return r;
            }
            let mut fully = Vec::new();
            if !good.is_empty() {
                for &i in &ok {
                    let snap = results[i].1.as_ref().unwrap().clone();
                    self.goto_elab(&base, &snap);
                    let record = self.info.enabled;
                    if record { self.push_info_frame(); }
                    let solved = self.synthesize(Postpone::No).is_ok();
                    if record { self.pop_info_frame(); }
                    if solved {
                        fully.push(i);
                    }
                }
            }
            self.restore_elab(&base);
            if fully.len() == 1 {
                let (r, snap, choices) = results.swap_remove(fully[0]);
                commit(self, snap.unwrap(), choices, true);
                return r;
            }
            let interpretations = if fully.is_empty() { &ok } else { &fully };
            let mut messages = Vec::with_capacity(interpretations.len());
            let mut choice_children = Vec::new();
            for &i in interpretations {
                let (result, branch, _) = &results[i];
                let branch = branch.as_ref().unwrap();
                self.goto_elab(&base, branch);
                let expr = *result.as_ref().unwrap();
                let ty = self.m.infer(expr);
                let message = ty.map(|ty| self.msg(crate::md![expr, " : ", ty]));
                if self.info.enabled && !branch.info_trees.is_empty() {
                    let trees: Vec<_> = branch.info_trees.iter().cloned().filter(|t| !matches!(t, super::info_tree::Tree::Node(super::info_tree::Info::ChoiceResolution { .. }, _))).collect();
                    if !trees.is_empty() {
                        let partial = super::info_tree::Tree::Node(
                            super::info_tree::Info::PartialTerm {
                                elaborator: super::info_tree::Elaborator::Anonymous,
                                stx: self.get_ref().clone(),
                                lctx: self.m.lctx(),
                                expected,
                            },
                            trees,
                        );
                        choice_children.push(super::info_tree::Tree::Context(super::info_tree::Context::Command, Box::new(partial)));
                    }
                }
                self.restore_elab(&base);
                messages.push(message?);
            }
            if self.info.enabled {
                let stx = self.get_ref().clone();
                self.push_info_tree(super::info_tree::Tree::Node(
                    super::info_tree::Info::Choice { elaborator: super::info_tree::Elaborator::Anonymous, stx },
                    choice_children,
                ));
            }
            return self.with_ref(f, |me| Err(Ex::error(me.app_ambiguity(&messages))));
        }
        self.restore_elab(&base);
        if self.info.enabled {
            let mut choice_children = Vec::new();
            for (_, branch, _) in &results {
                if let Some(tree) = branch.as_ref().and_then(|b| b.info_trees.first()).cloned() {
                    choice_children.push(super::info_tree::Tree::Context(super::info_tree::Context::Command, Box::new(tree)));
                }
            }
            let stx = f.clone();
            self.push_info_tree(super::info_tree::Tree::Node(
                super::info_tree::Info::Choice { elaborator: super::info_tree::Elaborator::Anonymous, stx },
                choice_children,
            ));
        }
        let errors = results.into_iter().filter_map(|(r, _, _)| r.err());
        self.with_ref(f, |me| me.throw_nested_errors("overloaded", errors))
    }

    /// Lean's `throwErrorWithNestedErrors`: each error includes its position when it differs from the reference.
    pub(super) fn throw_nested_errors<T>(&mut self, prefix: &str, errors: impl IntoIterator<Item = Ex>) -> R<T> {
        use crate::meta::msg_data::MsgData;
        let pos = self.get_ref().head_pos();
        let mut list = Vec::new();
        for (i, e) in errors.into_iter().enumerate() {
            let m = e.into_error()?;
            if i > 0 {
                list.push(MsgData::from("\n\n"));
            }
            if let Some(p) = m.reference().and_then(|r| r.head_pos()) && Some(p) != pos
                && let Some((line, column)) = self.file_position(p)
            {
                list.push(format!("{line}:{column} ").into());
            }
            list.push(MsgData::Captured(m));
        }
        self.throw_msg(crate::md![prefix, ", errors ", MsgData::indent_d(MsgData::Compose(list))])
    }

    /// The term state of a task that starts now: the running task's, without the messages its calls logged.
    pub(crate) fn new_task_term(&self) -> TaskTerm {
        TaskTerm {
            reference: self.reference.clone(),
            messages: Default::default(),
            info: super::info_tree::State { enabled: self.info.enabled, ..Default::default() },
            traces: Default::default(),
            pending: self.pending.clone(),
            level_errors: self.level_errors.clone(),
            synth: self.synth.clone(),
            synth_refs: self.synth_refs.clone(),
            level_names: self.level_names.clone(),
            let_recs: self.let_recs_to_lift.clone(),
            next_param_idx: self.next_param_idx,
            mvar_errors: self.mvar_errors.clone(),
            may_postpone: self.may_postpone,
            err_to_sorry: self.err_to_sorry,
            check_deprecated: self.check_deprecated,
            tactic_recover: self.tactic_recover,
            heed_elab_as_elim: self.heed_elab_as_elim,
            depth: self.depth,
            discarding_errors: self.discarding_errors,
            term_reader: self.term_reader.clone(),
            auto_bound: self.auto_bound.clone(),
            auto_bound_forbidden: self.auto_bound_forbidden.clone(),
            in_pattern: self.in_pattern,
            holes_as_synthetic_opaque: self.holes_as_synthetic_opaque,
            ignore_tc_failures: self.ignore_tc_failures,
            save_rec_app_syntax: self.save_rec_app_syntax,
            suppress_elab_errors: self.suppress_elab_errors,
            pattern_refinement: self.pattern_refinement.clone(),
            linter_realized: self.linter_realized.clone(),
        }
    }

    /// Exchange the running task's term state with `t`.
    pub(crate) fn swap_task_term(&mut self, t: &mut TaskTerm) {
        use std::mem::swap;
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(swap(&mut self.$f, &mut t.$f);)* } }
        fields!(reference, messages, info, traces, pending, level_errors, synth, synth_refs, level_names, next_param_idx, mvar_errors,
            may_postpone, err_to_sorry, check_deprecated, tactic_recover, heed_elab_as_elim, depth, discarding_errors,
            term_reader, auto_bound, auto_bound_forbidden, in_pattern, holes_as_synthetic_opaque, ignore_tc_failures,
            save_rec_app_syntax, suppress_elab_errors, pattern_refinement, linter_realized);
        swap(&mut self.let_recs_to_lift, &mut t.let_recs);
    }

    pub(super) fn elab_branch(&self, base: &ElabSaved<C>) -> ElabBranch<C::Snap> {
        let env = std::sync::Arc::new(self.env_forward(&base.env));
        ElabBranch {
            env,
            meta: self.m.snapshot(&base.meta),
            pending: self.pending.clone(),
            level_errors: self.level_errors.clone(),
            synth: self.synth.clone(),
            synth_refs: self.synth_refs.clone(),
            level_names: self.level_names.clone(),
            let_recs: self.let_recs_to_lift[base.let_recs..].to_vec(),
            next_param_idx: self.next_param_idx,
            messages: self.messages.clone(),
            mvar_errors: self.mvar_errors.clone(),
            info_assignment: self.info.assignment.clone(),
            info_trees: Vec::new(),
        }
    }

    /// [`Self::elab_branch`], from which the state goes on: the next one is told from it.
    pub(super) fn kept_branch(&mut self, base: &ElabSaved<C>) -> ElabBranch<C::Snap> {
        let branch = self.elab_branch(base);
        self.m.adopt_snapshot(&base.meta, &branch.meta);
        branch
    }

    pub(super) fn goto_elab(&mut self, base: &ElabSaved<C>, s: &ElabBranch<C::Snap>) {
        self.restore_env(&base.env);
        self.m.goto(&base.meta, &s.meta);
        self.pending = s.pending.clone();
        self.level_errors = s.level_errors.clone();
        self.synth = s.synth.clone();
        self.synth_refs = s.synth_refs.clone();
        self.level_names = s.level_names.clone();
        self.let_recs_to_lift.truncate(base.let_recs);
        self.let_recs_to_lift.extend_from_slice(&s.let_recs);
        self.next_param_idx = s.next_param_idx;
        self.messages = s.messages.clone();
        self.mvar_errors = s.mvar_errors.clone();
        self.replay_env(&s.env);
    }

    #[allow(clippy::too_many_arguments)]
    fn observe(
        &mut self,
        base: &ElabSaved<C>,
        overloaded: bool,
        results: &mut AppResults<C::Snap>,
        f: impl FnOnce(&mut Self) -> R<Expr>,
    ) -> R<()> {
        if !overloaded {
            let r = f(self);
            results.push((r, None, Vec::new()));
            return Ok(());
        }
        self.restore_elab(base);
        self.info.assignment = base.info_assignment.clone();
        let record_info = self.info.enabled;
        if record_info {
            self.push_info_frame();
        }
        // Lean's `observing` only saves ordinary errors. Internal exceptions are handled by
        // the enclosing elaborator, which retries the whole application for auto-bound locals.
        let raw = self.without_err_to_sorry(f);
        let info_trees = if record_info { self.pop_info_frame() } else { Vec::new() };
        let r = match raw {
            Err(ex) if ex.is_postpone() => {
                self.restore_elab(base);
                self.info.assignment = base.info_assignment.clone();
                return Err(ex);
            }
            Err(ex) if !ex.is_error() => return Err(ex),
            r => r,
        };
        let mut snap = self.elab_branch(base);
        snap.info_trees = info_trees;
        results.push((r, Some(snap), Vec::new()));
        self.restore_elab(base);
        self.info.assignment = base.info_assignment.clone();
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn elab_app_fn(
        &mut self,
        f: &Syntax,
        lvals: Vec<LVal>,
        named: &[NamedArg],
        args: &[Arg],
        expected: Option<Expr>,
        explicit: bool,
        ellipsis: bool,
        overloaded: bool,
        base: &ElabSaved<C>,
        results: &mut AppResults<C::Snap>,
    ) -> R<()> {
        let k = f.kind();
        if k == self.k.choice {
            // Without `errToSorry`: each alternative's failure is its own result.
            return self.without_err_to_sorry(|me| {
                for (chosen_alt_idx, alt) in f.args().iter().enumerate() {
                    let start = results.len();
                    me.elab_app_fn(alt, lvals.clone(), named, args, expected, explicit, ellipsis, true, base, results)?;
                    for (_, _, choices) in &mut results[start..] {
                        choices.push((f.clone(), chosen_alt_idx));
                    }
                }
                Ok(())
            });
        }
        // `elabPipeProj` passes `e |>.f args`'s arguments on only at the top: as the function of further projections or
        // arguments, it is no `elabAppFn` projection form but a term elaborated first.
        let pipe_as_term = k == self.k.pipe_proj && f.arg(4).nargs() > 0 && !(lvals.is_empty() && named.is_empty() && args.is_empty());
        if (k == self.k.proj || k == self.k.pipe_proj) && !pipe_as_term {
            // `e |>.f.{us}? args`: the projection's universes, and the arguments following it.
            let us = if k == self.k.pipe_proj && f.arg(3).nargs() > 0 { self.elab_explicit_univs(&f.arg(3).arg(1))? } else { Vec::new() };
            let all = self.proj_lvals(&f.arg(2), us, lvals)?;
            if k == self.k.pipe_proj {
                let (mut named2, mut args2, ellipsis2) = self.expand_app_args(f.arg(4).args());
                named2.extend_from_slice(named);
                args2.extend_from_slice(args);
                return self.elab_app_fn(&f.arg(0), all, &named2, &args2, expected, explicit, ellipsis || ellipsis2, overloaded, base, results);
            }
            return self.elab_app_fn(&f.arg(0), all, named, args, expected, explicit, ellipsis, overloaded, base, results);
        }
        if k == self.k.explicit_univ {
            let id = f.arg(0);
            let us = self.elab_explicit_univs(&f.arg(2))?;
            if id.kind() == self.k.proj {
                let all = self.proj_lvals(&id.arg(2), us, lvals)?;
                return self.elab_app_fn(&id.arg(0), all, named, args, expected, explicit, ellipsis, overloaded, base, results);
            }
            if id.kind() == self.k.dot_ident {
                return self.elab_dotted_app(f, &id.arg(1), &us, lvals, named, args, expected, explicit, ellipsis, overloaded, base, results);
            }
            return self.elab_app_fn_id(&id, &us, lvals, named, args, expected, explicit, ellipsis, overloaded, base, results);
        }
        if f.is_ident() {
            return self.elab_app_fn_id(f, &[], lvals, named, args, expected, explicit, ellipsis, overloaded, base, results);
        }
        if k == self.k.dot_ident {
            return self.elab_dotted_app(f, &f.arg(1), &[], lvals, named, args, expected, explicit, ellipsis, overloaded, base, results);
        }
        if k == self.k.named_pattern && f.arg(0).is_ident() {
            use crate::meta::msg_data::MsgData;
            return self.throw_msg(crate::md!["Expected a function, but found the named pattern", MsgData::Nest(2, Box::new(crate::md![MsgData::Line, MsgData::Syntax(f.clone())])),
                MsgData::Note(vec!["Named patterns `<identifier>@<term>` can only be used when pattern-matching".into()])]);
        }
        if k == self.k.explicit {
            let Some(head) = self.explicit_app_head(f) else { return Err(Ex::unsupported_syntax()) };
            return self.elab_app_fn(&head, lvals, named, args, expected, true, ellipsis, overloaded, base, results);
        }
        if k == self.k.hole {
            return err("A placeholder `_` cannot be used where a function is expected");
        }
        let (named2, args2) = (named.to_vec(), args.to_vec());
        let fs = f.clone();
        self.observe(base, overloaded, results, move |me| {
            if lvals.is_empty() && named2.is_empty() && args2.is_empty() {
                if overloaded {
                    let e = me.elab_term(&fs, expected, false, true)?;
                    me.ensure_has_type(expected, e)
                } else {
                    match me.elab_dispatch_nonapp(&fs, expected) {
                        Err(ex) if ex.is_unsupported_syntax() => me.elab_term_without_builtin(&fs, expected, None, true, true),
                        r => r,
                    }
                }
            } else {
                let fe = me.elab_term(&fs, None, !overloaded, true)?;
                let e = me.elab_app_lvals(fe, lvals, named2, args2, expected, explicit, ellipsis)?;
                if overloaded { me.ensure_has_type(expected, e) } else { Ok(e) }
            }
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn elab_app_fn_id(
        &mut self,
        id: &Syntax,
        us: &[Level],
        lvals: Vec<LVal>,
        named: &[NamedArg],
        args: &[Arg],
        expected: Option<Expr>,
        explicit: bool,
        ellipsis: bool,
        overloaded: bool,
        base: &ElabSaved<C>,
        results: &mut AppResults<C::Snap>,
    ) -> R<()> {
        let n = id.ident_name().unwrap();
        // `resolveName`'s `CompletionInfo.id`.
        if self.info.enabled {
            self.push_info_leaf(super::info_tree::Info::IdCompletion { stx: id.clone(), id: n, dangling: false, lctx: self.m.lctx(), expected });
        }
        let cands = match self.resolve_name_cands(n, id.pre(), us) {
            Ok(c) if c.is_empty() => {
                let result = self.with_ref(id, |me| me.throw_unknown_app_identifier(n));
                let result = match result {
                    Err(ex) if ex.is_auto_bound() => return Err(ex),
                    result => result,
                };
                results.push((result, None, Vec::new()));
                return Ok(());
            }
            Ok(c) => c,
            Err(e) => {
                results.push((Err(e), None, Vec::new()));
                return Ok(());
            }
        };
        let overloaded = overloaded || cands.len() > 1;
        // `elabAppFnResolutions`: `errToSorry` only for a single resolution.
        self.with_err_to_sorry(cands.len() == 1, |me| {
            for (fe, fields, proj_levels) in cands {
                // `elabAppFnResolutions`'s fields: the first knows the fields from it, for an unknown constant's error;
                // the last takes the projection's universe levels.
                let mut lv: Vec<LVal> = Vec::new();
                let last = fields.len().saturating_sub(1);
                for (i, &f) in fields.iter().enumerate() {
                    let suffix = (i == 0).then(|| fields.iter().fold(Name::ANON, |n, &g| me.m.st().names.append(n, g)));
                    let component = IdentComponent { index: i + 1, fields: Some(fields.len()) };
                    let levels = if i == last { proj_levels.clone() } else { Vec::new() };
                    lv.push(LVal::Field(f, levels, suffix, id.clone(), Some(component)));
                }
                lv.extend(lvals.iter().cloned());
                let (named2, args2) = (named.to_vec(), args.to_vec());
                me.observe(base, overloaded, results, move |me| {
                    // `elabAppFn`'s `addTermInfo` for the function the identifier resolved to.
                    let component = (!fields.is_empty()).then_some(IdentComponent { index: 0, fields: Some(fields.len()) });
                    me.check_term_deprecation(id, fe, component, true)?;
                    let info_stx = me.ident_component_syntax(id, component);
                    me.add_term_info(&info_stx, fe, expected, None, super::info_tree::Elaborator::Anonymous, false);
                    let e = me.elab_app_lvals(fe, lv, named2, args2, expected, explicit, ellipsis)?;
                    if overloaded { me.ensure_has_type(expected, e) } else { Ok(e) }
                })?;
            }
            Ok(())
        })
    }

    /// The atom after `@` that Lean elaborates as a function with explicit arguments.
    pub(super) fn explicit_app_head(&self, stx: &Syntax) -> Option<Syntax> {
        let head = stx.arg(1);
        let atom = if head.kind() == self.k.explicit_univ { head.arg(0) } else { head.clone() };
        (atom.is_ident() || atom.kind() == self.k.dot_ident || atom.kind() == self.k.proj).then_some(head)
    }

    #[allow(clippy::too_many_arguments)]
    fn elab_dotted_app(
        &mut self, reference: &Syntax, ident: &Syntax, levels: &[Level], lvals: Vec<LVal>,
        named: &[NamedArg], args: &[Arg], expected: Option<Expr>, explicit: bool, ellipsis: bool,
        overloaded: bool, base: &ElabSaved<C>, results: &mut AppResults<C::Snap>,
    ) -> R<()> {
        let Some(id) = ident.ident_name() else { return err("expected an identifier after `.`") };
        let id = self.m.st().names.erase_macro_scopes(id);
        let candidates = match self.with_ref(reference, |me| me.resolve_dotted(id, ident, expected, levels)) {
            Ok(candidates) => candidates,
            Err(e) if e.is_postpone() => return Err(e),
            Err(e) => {
                results.push((Err(e), None, Vec::new()));
                return Ok(());
            }
        };
        let overloaded = overloaded || candidates.len() > 1;
        self.with_err_to_sorry(candidates.len() == 1, |me| {
            for candidate in candidates {
                let (lvals, named, args) = (lvals.clone(), named.to_vec(), args.to_vec());
                me.observe(base, overloaded, results, |me| {
                    let f = match candidate {
                        DottedResolution::Constant(c) => me.mk_const(c, levels)?,
                        DottedResolution::Local(x) => x,
                    };
                    me.check_term_deprecation(reference, f, None, true)?;
                    me.add_term_info(reference, f, expected, None, super::info_tree::Elaborator::Anonymous, false);
                    let e = me.elab_app_lvals(f, lvals, named, args, expected, explicit, ellipsis)?;
                    if overloaded { me.ensure_has_type(expected, e) } else { Ok(e) }
                })?;
            }
            Ok(())
        })
    }

    fn dotted_error(&mut self, error: LeanThrow, args: Vec<Expr>) -> Ex {
        Ex::error(self.structured_message("Invalid dotted identifier notation".into(), Msg::Throw { lean: error, args }))
    }

    /// Lean's `resolveDottedIdentFn`: use the result type's namespace, opening
    /// function binders and unfolding only after resolution fails.
    fn resolve_dotted(&mut self, id: Name, ident: &Syntax, expected: Option<Expr>, levels: &[Level]) -> R<Vec<DottedResolution>> {
        if id.is_anon() || !self.m.st_ref().names.prefix(id).is_anon() {
            return Err(self.dotted_error(LeanThrow::DottedAtomic(id), Vec::new()));
        }
        self.try_postpone_if_none_or_mvar(expected)?;
        let Some(expected) = expected else {
            return Err(self.dotted_error(LeanThrow::DottedNoExpectedType(id), Vec::new()));
        };
        self.push_info_leaf(super::info_tree::Info::DotCompletion { stx: ident.clone(), name: id, lctx: self.m.lctx(), expected: Some(expected) });
        let outer = self.m.lctx();
        let result = (|| {
            let mut target = expected;
            let mut errors = Vec::new();
            loop {
                let target_whnf = self.m.whnf_core(target)?;
                target = self.m.consume_type_annotations(target_whnf);
                while let E::Pi(name, bi, domain, body) = self.m.st_ref().get(target) {
                    let local = self.m.push_local_raw(name, domain, None, bi);
                    let body = self.m.st().instantiate1(body, local);
                    let body = self.m.whnf_core(body)?;
                    target = self.m.consume_type_annotations(body);
                }
                target = self.m.instantiate_mvars(target);
                let head = self.m.st_ref().app_fn(target);
                let error = match self.m.st_ref().get(head) {
                    E::Const(decl, _) if self.is_inaccessible_private(decl)? => {
                        self.dotted_error(LeanThrow::DottedPrivate(decl), Vec::new())
                    }
                    E::Const(decl, _) => {
                        let user = self.private_to_user(decl);
                        let full = self.m.st().names.append_scoped(user, id);
                        let matches: Vec<_> = self.resolve_global_in(Name::ANON, full).into_iter()
                            .filter(|(_, fields)| fields.is_empty())
                            .map(|(c, _)| DottedResolution::Constant(c)).collect();
                        if !matches.is_empty() {
                            return Ok(matches);
                        }
                        if let Some((x, fields)) = self.resolve_local(full) && fields.is_empty() {
                            if levels.is_empty() {
                                return Ok(vec![DottedResolution::Local(x)]);
                            }
                            self.dotted_error(LeanThrow::DottedLocalUniverses, vec![x])
                        } else {
                            self.dotted_error(LeanThrow::DottedUnknown { ident: id, full }, vec![expected])
                        }
                    }
                    E::Sort(_) => self.dotted_error(LeanThrow::DottedUniverse, vec![head]),
                    _ => {
                        self.try_postpone_if_mvar(head)?;
                        if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(expected)), E::MVar(_)) {
                            self.dotted_error(LeanThrow::DottedNoExpectedType(id), Vec::new())
                        } else {
                            self.dotted_error(LeanThrow::DottedInvalidType(id), vec![expected])
                        }
                    }
                };
                if let Some(value) = self.m.unfold_definition(target)? {
                    errors.push(error);
                    target = value;
                } else {
                    for previous in errors {
                        self.log_exception(previous)?;
                    }
                    return Err(error);
                }
            }
        })();
        self.m.set_lctx(outer);
        result
    }

    pub fn private_to_user(&mut self, c: Name) -> Name {
        if !self.m.st().names.is_private(c) {
            return c;
        }
        // `_private.<module>.0.<name>`: drop everything up to the numeral.
        let parts = self.m.st().names.parts(c);
        let i = parts.iter().position(|p| matches!(p, crate::name::Part::Num(_))).unwrap_or(0);
        let mut n = Name::ANON;
        for p in &parts[i + 1..] {
            n = self.m.st().names.mk(n, *p);
        }
        n
    }

    // Field notation.

    pub(super) fn elab_app_lvals_pub(&mut self, f: Expr, lvals: Vec<LVal>) -> R<Expr> {
        self.elab_app_lvals(f, lvals, Vec::new(), Vec::new(), None, false, false)
    }

    /// Lean's `elabExplicitUnivs`: the levels of `.{us,*}`, right to left (`foldrM`), as auto-bound universes are
    /// bound in that order.
    fn elab_explicit_univs(&mut self, levels: &Syntax) -> R<Vec<Level>> {
        let mut us = Vec::new();
        for l in levels.args().iter().rev() {
            if l.atom_val().is_some() {
                continue;
            }
            us.push(self.elab_level(l)?);
        }
        us.reverse();
        Ok(us)
    }

    /// `elabAppFn`'s `elabFieldIdx` and `elabFieldName`: the projections of `field` (a field index, or an identifier
    /// whose components are fields, the last one taking the universes `us`), before `lvals`.
    fn proj_lvals(&mut self, field: &Syntax, us: Vec<Level>, lvals: Vec<LVal>) -> R<Vec<LVal>> {
        let mut lv = Vec::new();
        if field.kind() == self.k.field_idx {
            let Some(i) = field.arg(0).atom_val().and_then(|s| s.parse::<u32>().ok()) else {
                return err("Internal error: Unexpected field index syntax");
            };
            lv.push(LVal::Idx(i, us, field.clone()));
        } else if let Some(n) = field.ident_name() {
            let n = self.m.st().names.erase_macro_scopes(n);
            let parts = self.m.st().names.parts(n);
            let last = parts.len().saturating_sub(1);
            let mut us = Some(us);
            for (index, p) in parts.into_iter().enumerate() {
                let c = self.m.st().names.mk(Name::ANON, p);
                let levels = if index == last { us.take().unwrap_or_default() } else { Vec::new() };
                lv.push(LVal::Field(c, levels, None, field.clone(), Some(IdentComponent { index, fields: None })));
            }
        }
        lv.extend(lvals);
        Ok(lv)
    }

    /// Slice a dotted identifier `stx` to the sub-span for `component` (mirrors `Lean.Syntax.identComponents`).
    fn ident_component_syntax(&mut self, stx: &Syntax, component: Option<IdentComponent>) -> Syntax {
        let Some(comp) = component else { return stx.clone() };
        let crate::syntax::Node::Ident(name, _) = &*stx.0 else { return stx.clone() };
        let crate::syntax::Info::Orig { lead, pos, end, trail } = stx.1 else { return stx.clone() };
        let (p, e) = (pos as usize, end as usize);
        let Some(raw) = self.file_text.get(p..e) else { return stx.clone() };
        // Split `raw` on `.` outside guillemets `«...»`, matching `Lean.Syntax.splitNameLit`.
        let mut raw_comps: Vec<(usize, usize)> = Vec::new();
        let mut cur_start = 0usize;
        let mut in_guillemet = false;
        for (idx, ch) in raw.char_indices() {
            match ch {
                '«' => in_guillemet = true,
                '»' => in_guillemet = false,
                '.' if !in_guillemet => {
                    raw_comps.push((cur_start, idx));
                    cur_start = idx + 1;
                }
                _ => {}
            }
        }
        raw_comps.push((cur_start, raw.len()));
        let grouped: Vec<(usize, usize)> = if let Some(n_fields) = comp.fields {
            if n_fields >= raw_comps.len() {
                return stx.clone();
            }
            let n_prefix = raw_comps.len() - n_fields;
            let prefix = (raw_comps[0].0, raw_comps[n_prefix - 1].1);
            std::iter::once(prefix)
                .chain(raw_comps[n_prefix..].iter().copied())
                .collect()
        } else {
            raw_comps
        };
        let Some(&(off_s, off_e)) = grouped.get(comp.index) else { return stx.clone() };
        let erased = self.m.st().names.erase_macro_scopes(*name);
        let parts = self.m.st().names.parts(erased);
        let sub_name = if let Some(n_fields) = comp.fields {
            if n_fields >= parts.len() {
                return stx.clone();
            }
            let n_prefix = parts.len() - n_fields;
            if comp.index == 0 {
                parts[..n_prefix]
                    .iter()
                    .fold(Name::ANON, |acc, &part| self.m.st().names.mk(acc, part))
            } else if let Some(&part) = parts.get(n_prefix + comp.index - 1) {
                self.m.st().names.mk(Name::ANON, part)
            } else {
                return stx.clone();
            }
        } else if let Some(&part) = parts.get(comp.index) {
            self.m.st().names.mk(Name::ANON, part)
        } else {
            return stx.clone();
        };
        let sub_pos = (p + off_s) as u32;
        let sub_end = (p + off_e) as u32;
        let sub_lead = if off_s == 0 { lead } else { sub_pos };
        let sub_trail = if off_e == raw.len() { trail } else { sub_end };
        let info = crate::syntax::Info::Orig { lead: sub_lead, pos: sub_pos, end: sub_end, trail: sub_trail };
        Syntax::with_info(crate::syntax::Node::Ident(sub_name, Vec::new()), info)
    }

    /// `addProjTermInfo`: the projection's field `stx`, as an `identProj` node, elaborated to `e`.
    fn add_proj_term_info(&mut self, stx: &Syntax, e: Expr) {
        let node = Syntax::node(self.k.ident_proj, vec![stx.clone()]);
        self.add_term_info(&node, e, None, None, super::info_tree::Elaborator::Anonymous, false);
    }

    /// `mkProjAndCheck`: no data projected out of a proof.
    fn mk_proj_and_check(&mut self, s: Name, idx: u32, e: Expr) -> R<Expr> {
        let r = self.m.st().proj(s, idx, e);
        let et = self.m.infer(e)?;
        if self.m.is_prop(et)? {
            let rt = self.m.infer(r)?;
            if !self.m.is_prop(rt)? {
                use crate::meta::msg_data::MsgData;
                return self.throw_named("lean.projNonPropFromProp", crate::md!["Invalid projection: Cannot project a value of non-propositional type", MsgData::Indent(rt),
                    "\nfrom the expression", MsgData::Indent(e), "\nwhich has propositional type", MsgData::Indent(et)]);
            }
        }
        Ok(r)
    }

    #[allow(clippy::too_many_arguments)]
    fn elab_app_lvals(
        &mut self,
        mut f: Expr,
        lvals: Vec<LVal>,
        named: Vec<NamedArg>,
        args: Vec<Arg>,
        expected: Option<Expr>,
        explicit: bool,
        ellipsis: bool,
    ) -> R<Expr> {
        let n = lvals.len();
        for (i, lval) in lvals.into_iter().enumerate() {
            let last = i + 1 == n;
            if let LVal::Field(_, _, _, reference, _) = &lval {
                let lctx = self.m.lctx();
                self.push_info_leaf(super::info_tree::Info::DotTermCompletion { stx: reference.clone(), lctx, expr: f, expected });
            }
            let has_args = !named.is_empty() || !args.is_empty();
            let (f2, res) = self.resolve_lval(f, &lval, has_args)?;
            let (reference, component) = match &lval {
                LVal::Idx(_, _, reference) => (reference, None),
                LVal::Field(_, _, _, reference, component) => (reference, *component),
            };
            f = f2;
            match res {
                LRes::ProjIdx(s, idx) => {
                    f = self.mk_proj_and_check(s, idx, f)?;
                    self.add_term_info(reference, f, None, None, super::info_tree::Elaborator::Anonymous, false);
                    if last {
                        return self.elab_app_args(f, named, args, expected, explicit, ellipsis, true);
                    }
                }
                LRes::ProjFn(base_s, s, field, levels) => {
                    let f3 = self.mk_base_projections(base_s, s, f)?;
                    let Some(fi) = self.m.info().structures.get(&base_s).and_then(|si| si.field(field)) else {
                        return err("field not found");
                    };
                    if self.is_inaccessible_private(fi.proj_fn)? {
                        let prefix = format!("Field `{}` from structure `", self.m.st_ref().names.display(field));
                        return Err(Ex::error(self.message_with_const(prefix, s, "` is private")));
                    }
                    let pf = self.with_ref(reference, |me| me.mk_const(fi.proj_fn, &levels))?;
                    self.check_term_deprecation(reference, pf, component, false)?;
                    let proj_stx = self.ident_component_syntax(reference, component);
                    self.add_proj_term_info(&proj_stx, pf);
                    let np = match self.m.const_kind(base_s) {
                        Some(crate::env::Kind::Induct { nparams, .. }) => *nparams,
                        _ => 0,
                    };
                    let self_n = self.n("self");
                    let na = NamedArg { reference: Syntax::missing(), name: self_n, val: Arg::Expr(f3), num_implicit: np };
                    if last {
                        if named.iter().any(|a| a.name == self_n) {
                            return err("Argument `self` was already set");
                        }
                        let mut named2 = named.clone();
                        named2.push(na);
                        return self.elab_app_args(pf, named2, args, expected, explicit, ellipsis, true);
                    }
                    f = self.elab_app_args(pf, vec![na], Vec::new(), None, false, false, true)?;
                }
                LRes::Const(base_s, s, c, levels) => {
                    let f3 = if base_s != s { self.mk_base_projections(base_s, s, f)? } else { f };
                    let pf = self.with_ref(reference, |me| me.mk_const(c, &levels))?;
                    self.check_term_deprecation(reference, pf, component, false)?;
                    let proj_stx = self.ident_component_syntax(reference, component);
                    self.add_proj_term_info(&proj_stx, pf);
                    if last {
                        let (args2, named2) = self.add_lval_arg(base_s, f3, args.clone(), named.clone(), pf, explicit)?;
                        return self.elab_app_args(pf, named2, args2, expected, explicit, ellipsis, true);
                    }
                    let (args2, named2) = self.add_lval_arg(base_s, f3, Vec::new(), Vec::new(), pf, false)?;
                    f = self.elab_app_args(pf, named2, args2, None, false, false, true)?;
                }
                LRes::LocalRec(base, fv) => {
                    self.add_proj_term_info(reference, fv);
                    if last {
                        let (args2, named2) = self.add_lval_arg(base, f, args.clone(), named.clone(), fv, explicit)?;
                        return self.elab_app_args(fv, named2, args2, expected, explicit, ellipsis, true);
                    }
                    let (args2, named2) = self.add_lval_arg(base, f, Vec::new(), Vec::new(), fv, false)?;
                    f = self.elab_app_args(fv, named2, args2, None, false, false, true)?;
                }
            }
        }
        if n == 0 {
            return self.elab_app_args(f, named, args, expected, explicit, ellipsis, true);
        }
        Ok(f)
    }

    fn consume_implicits(&mut self, mut e: Expr, ety: Expr, has_args: bool) -> R<(Expr, Expr)> {
        let mut t = ety;
        let reference = self.get_ref().clone();
        loop {
            t = self.m.whnf_core(t)?;
            let E::Pi(_, bi, d, b) = self.m.st().get(t) else { return Ok((e, t)) };
            if bi == BI::Implicit || (has_args && bi == BI::StrictImplicit) {
                let mv = self.m.new_mvar(d, MKind::Natural);
                self.register_hole_error(mv, &reference);
                e = self.m.st().app(e, mv);
                t = self.m.st().instantiate1(b, mv);
            } else if bi == BI::Inst {
                let mv = self.mk_inst_mvar(d)?;
                e = self.m.st().app(e, mv);
                self.register_implicit_error(self.mvar_id(mv), &reference, e);
                t = self.m.st().instantiate1(b, mv);
            } else if let Some(dv) = self.opt_param_default(d) {
                e = self.m.st().app(e, dv);
                t = self.m.st().instantiate1(b, dv);
            } else {
                return Ok((e, t));
            }
        }
    }
    pub(super) fn opt_param_default(&self, d: Expr) -> Option<Expr> {
        let (f, args) = self.m.st_ref().app_args(d);
        if self.m.st_ref().const_name(f) == Some(self.m.k().opt_param) && args.len() == 2 { Some(args[1]) } else { None }
    }
    fn auto_param(&self, d: Expr) -> bool {
        let (f, args) = self.m.st_ref().app_args(d);
        self.m.st_ref().const_name(f) == Some(self.m.k().auto_param) && args.len() == 2
    }
    /// Lean's `getAutoParamTactic?` when the tactic is a constant: the constant of `autoParam T c`.
    pub(super) fn auto_param_tactic(&self, d: Expr) -> Option<Name> {
        let (f, args) = self.m.st_ref().app_args(d);
        if self.m.st_ref().const_name(f) == Some(self.m.k().auto_param) && args.len() == 2 { self.m.st_ref().const_name(args[1]) } else { None }
    }

    /// `resolveLVal` and `resolveLValLoop`: the implicit arguments consumed, the field resolved on the type, else on
    /// its unfolding, until it does not unfold; the last failure's error is Lean's (`resolveLValAux`'s).
    fn resolve_lval(&mut self, e: Expr, lval: &LVal, has_args: bool) -> R<(Expr, LRes)> {
        let mut e = e;
        let mut et = self.m.infer(e)?;
        loop {
            let (e2, et2) = self.consume_implicits(e, et, has_args)?;
            e = e2;
            self.try_postpone_if_mvar(et2)?;
            let et2 = self.m.instantiate_mvars(et2);
            if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(et2)), E::MVar(_)) {
                self.synthesize_with_defaults()?;
            }
            let et2 = self.m.instantiate_mvars(et2);
            match self.resolve_lval_aux(e, et2, lval) {
                Ok(r) => return Ok((e, r)),
                Err(x) => {
                    let msg = x.into_error()?;
                    match self.m.unfold_definition(et2)? {
                        Some(u) => et = u,
                        None => {
                            let text = self.error_text(&msg).to_owned();
                            return self.throw_resolve_lval_error(text, e, et2, lval);
                        }
                    }
                }
            }
        }
    }

    /// Report the final resolution failure at the field, the full identifier, or the surrounding term.
    fn throw_resolve_lval_error<U>(&mut self, text: String, e: Expr, et: Expr, lval: &LVal) -> R<U> {
        let mut reference = self.get_ref().clone();
        let (field, levels, suffix, field_ref, full_ref) = match lval {
            LVal::Idx(i, levels, stx) => (self.m.st().nat_lit(*i as u64), levels.as_slice(), Name::ANON, stx.clone(), Syntax::missing()),
            LVal::Field(f, levels, suffix, stx, component) => {
                let mut field_ref = Syntax::ident(*f);
                field_ref.1 = stx.1;
                if let (Some(component), Some(id)) = (component, stx.ident_name()) {
                    let names = &self.m.st_ref().names;
                    let count = names.num_parts(names.erase_macro_scopes(id));
                    let index = component.fields.map_or(component.index, |fields| count.saturating_sub(fields) + component.index - 1);
                    let spans = super::lean_meta::with_file_source::<C, _>(|source| stx.identifier_component_spans(source, count));
                    if let Some(&info) = spans.get(index) {
                        field_ref.1 = info;
                    }
                }
                let store = self.m.st_ref();
                let full_ref = if suffix.is_some() { stx.clone() } else { Syntax::missing() };
                match store.get(store.app_fn(et)) {
                    E::Const(..) => reference = field_ref.clone(),
                    E::MVar(_) => {},
                    _ if suffix.is_some() && store.head_const(e).is_some() => reference = full_ref.clone(),
                    E::Pi(..) => reference = field_ref.clone(),
                    _ => {},
                }
                let name = self.m.st().names.display(*f);
                let i = self.m.st().ex.strs.intern(name.as_str().into());
                (self.m.st().mk(E::Str(i)), levels.as_slice(), suffix.unwrap_or(Name::ANON), field_ref, full_ref)
            }
        };
        let levels = self.m.st().cnst(Name::ANON, levels);
        let suffix = self.m.st().cnst(suffix, &[]);
        let msg = crate::meta::Msg::ResolveLVal { args: [e, et, field, levels, suffix], field_ref, full_ref };
        self.with_ref(&reference, |me| Err(Ex::error(me.structured_message(text, msg))))
    }

    fn resolve_lval_aux(&mut self, e: Expr, et: Expr, lval: &LVal) -> R<LRes> {
        let head = self.m.st().app_fn(et);
        match (self.m.st().get(head), lval) {
            (E::Const(s, _), LVal::Idx(i, levels, _)) => {
                let i = *i;
                if i == 0 {
                    return err("invalid projection: index must be greater than 0");
                }
                let Some((_, _, nf)) = self.m.one_ctor_induct(s) else { return err("invalid projection: not a structure") };
                if i - 1 >= nf {
                    return err("invalid projection: index out of range");
                }
                if let Some(si) = self.m.info().structures.get(&s) {
                    let fname = si.field_names[(i - 1) as usize];
                    return Ok(LRes::ProjFn(s, s, fname, levels.clone()));
                }
                if !levels.is_empty() {
                    return err("invalid projection: explicit universe levels on a non-structure");
                }
                Ok(LRes::ProjIdx(s, i - 1))
            }
            (E::Const(s, _), LVal::Field(fname, levels, ..)) => {
                if self.m.info().structures.contains_key(&s)
                    && let Some(b) = self.find_field(s, *fname)
                {
                    return Ok(LRes::ProjFn(b, s, *fname, levels.clone()));
                }
                // The local context first: field notation making a recursive call of a definition being defined.
                let user = self.private_to_user(s);
                let full = self.m.st().names.append(user, *fname);
                for x in self.m.ctx_fvars(self.m.lctx()) {
                    let Some(decl) = self.aux_rec_name(x) else { continue };
                    if self.private_to_user(decl) == full {
                        let fv = self.m.st().fvar(x);
                        if !levels.is_empty() {
                            use crate::meta::msg_data::MsgData;
                            return self.throw_msg(crate::md!["invalid use of explicit universe parameters, `", MsgData::Expr(fv), "` is a local variable"]);
                        }
                        return Ok(LRes::LocalRec(s, fv));
                    }
                }
                if let Some((b, full)) = self.find_method(s, *fname)? {
                    return Ok(LRes::Const(b, s, full, levels.clone()));
                }
                err(format!("invalid field '{}' of {}", self.m.st().names.display(*fname), self.m.st().names.display(s)))
            }
            (E::Pi(..), LVal::Field(fname, levels, ..)) => {
                let fun = self.n("Function");
                let full = self.m.st().names.append(fun, *fname);
                if self.exists(full) {
                    return Ok(LRes::Const(fun, fun, full, levels.clone()));
                }
                err("invalid field on a function")
            }
            (E::MVar(_), _) => {
                let _ = e;
                Err(Ex::postpone()).or_else(|_: Ex| err("invalid field notation: type is not known"))
            }
            _ => {
                if self.trace {
                    eprintln!("field notation on {} : {}", self.show(e), self.show(et));
                }
                err("invalid field notation: type is not of the form C ...")
            }
        }
    }

    /// The structure among `s` and its ancestors (through subobjects) with field `f` (Lean's `findField?`).
    pub(super) fn find_field(&self, s: Name, f: Name) -> Option<Name> {
        let si = self.m.info().structures.get(&s)?;
        if si.field_names.contains(&f) {
            return Some(s);
        }
        si.field_names.iter()
            .filter_map(|&name| si.field(name)?.subobject)
            .find_map(|parent| self.find_field(parent, f))
    }

    fn find_method(&mut self, s: Name, f: Name) -> R<Option<(Name, Name)>> {
        let mut order = vec![s];
        if let Some(si) = self.m.info().structures.get(&s) {
            for &p in si.resolution_order.iter().skip(1) {
                order.push(p);
            }
        }
        for sn in order {
            let u = self.private_to_user(sn);
            let full = self.m.st().names.append_scoped(u, f);
            let cands: Vec<Name> = self.resolve_global_logged(Name::ANON, full)?.into_iter().filter(|(_, fs)| fs.is_empty()).map(|(n, _)| n).collect();
            match cands.len() {
                0 => continue,
                1 => return Ok(Some((sn, cands[0]))),
                _ => return err("ambiguous field notation"),
            }
        }
        Ok(None)
    }

    /// The path of parent projections from structure `s` to its ancestor `base` (Lean's
    /// `getPathToBaseStructure?`): subobject parents first, then the other parents.
    pub(super) fn path_to_base_pub(&self, base: Name, s: Name) -> Option<Vec<Name>> {
        self.path_to_base(base, s)
    }

    fn path_to_base(&self, base: Name, s: Name) -> Option<Vec<Name>> {
        let mut path = Vec::new();
        self.path_to_base_go(base, s, &mut FxHashSet::default(), &mut path).then_some(path)
    }

    fn path_to_base_go(&self, base: Name, s: Name, seen: &mut FxHashSet<Name>, path: &mut Vec<Name>) -> bool {
        if s == base { return true; }
        if !seen.insert(s) { return false; }
        let Some(si) = self.m.info().structures.get(&s) else { return false };
        // StructureInfo.fieldInfo is ordered by Name.quickLt. Field names are atomic,
        // so its hash tiebreaker is the ordering on one name component.
        let names = &self.m.st_ref().names;
        let mut embedded: smallvec::SmallVec<[_; 4]> = si.fields_iter()
            .filter_map(|f| Some((f.name, f.proj_fn, f.subobject?))).collect();
        embedded.sort_unstable_by(|a, b| names.lean_hash(a.0).cmp(&names.lean_hash(b.0))
            .then_with(|| crate::level::name_cmp(names, a.0, b.0)));
        let parents = embedded.into_iter().map(|(_, proj, parent)| (proj, parent))
            .chain(si.parents_iter().map(|p| (p.proj_fn, p.struct_name)));
        for (proj, parent) in parents {
            path.push(proj);
            if self.path_to_base_go(base, parent, seen, path) { return true; }
            path.pop();
        }
        false
    }

    fn mk_base_projections(&mut self, base: Name, s: Name, mut e: Expr) -> R<Expr> {
        let Some(path) = self.path_to_base(base, s) else { return err("no path to parent structure") };
        for pf in path {
            let t = self.m.infer(e)?;
            let t = self.m.whnf(t)?;
            let (h, params) = self.m.st().app_args(t);
            let E::Const(_, us) = self.m.st().get(h) else { return err("structure expected") };
            let c = self.m.st().cnst_l(pf, us);
            let c = self.m.st().apps(c, &params);
            e = self.m.st().app(c, e);
        }
        Ok(e)
    }

    fn type_matches_base(&mut self, t: Expr, base: Name) -> R<bool> {
        self.m.with_transparency(T::Instances, |m| {
            let fun = m.k().function;
            if base == fun {
                let w = m.whnf(t)?;
                return Ok(matches!(m.st().get(w), E::Pi(..)));
            }
            let mut t = m.consume_type_annotations(t);
            for _ in 0..64 {
                if m.st().head_const(t) == Some(base) {
                    return Ok(true);
                }
                t = m.whnf_core(t)?;
                if m.st().head_const(t) == Some(base) {
                    return Ok(true);
                }
                match m.unfold_definition(t)? {
                    Some(u) => t = u,
                    None => return Ok(false),
                }
            }
            Ok(false)
        })
    }

    fn add_lval_arg(&mut self, base: Name, e: Expr, args: Vec<Arg>, named: Vec<NamedArg>, f: Expr, explicit: bool) -> R<(Vec<Arg>, Vec<NamedArg>)> {
        let s = self.save_elab();
        let r = (|| {
            let ft = self.m.infer(f)?;
            let names: Vec<Name> = named.iter().map(|n| n.name).collect();
            self.add_lval_arg_go(base, e, &args, None, f, ft, 0, names.clone(), names, true, explicit)
        })();
        self.restore_elab(&s);
        let (pos, by_name) = r?;
        let mut args = args;
        let mut named = named;
        match by_name {
            None => args.insert(pos, Arg::Expr(e)),
            Some(n) => named.push(NamedArg { reference: Syntax::missing(), name: n, val: Arg::Expr(e), num_implicit: 0 }),
        }
        Ok((args, named))
    }
    /// `addLValArg`'s `go`: where `e` goes among the arguments of `f` (of type `ft`, `pre` the function before a
    /// coercion to a function), positionally at an index, else by name.
    #[allow(clippy::too_many_arguments)]
    fn add_lval_arg_go(&mut self, base: Name, e: Expr, args: &[Arg], pre: Option<Expr>, f: Expr, ft: Expr, mut arg_idx: usize,
        mut remaining: Vec<Name>, mut unusable: Vec<Name>, allow_named: bool, explicit: bool,
    ) -> R<(usize, Option<Name>)> {
        self.m.inc_rec_depth()?;
        let r = (|| {
            // `forallMetaTelescope`.
            let mut ft = ft;
            let mut fcur = f;
            loop {
                let E::Pi(x, bi, d, b) = self.m.st().get(ft) else { break };
                let mv = self.m.new_mvar(d, MKind::Natural);
                if let Some(i) = remaining.iter().position(|&n| n == x) {
                    remaining.remove(i);
                } else {
                    if self.type_matches_base(d, base)? {
                        if arg_idx <= args.len() && (explicit || bi.is_explicit()) {
                            return Ok((arg_idx, None));
                        }
                        if !allow_named || unusable.contains(&x) {
                            let lean = crate::meta::LeanThrow::LValUnusableParameter { user_name: x, allow_named, coerced: pre.is_some() };
                            let msg = crate::meta::Msg::Throw { lean, args: vec![f, pre.unwrap_or(f), d] };
                            return Err(Ex::error(self.structured_message("Invalid field notation: unusable parameter".into(), msg)));
                        }
                        return Ok((0, Some(x)));
                    }
                    if explicit || bi.is_explicit() {
                        arg_idx += 1;
                    }
                    unusable.push(x);
                }
                fcur = self.m.st().app(fcur, mv);
                ft = self.m.st().instantiate1(b, mv);
            }
            if allow_named || arg_idx <= args.len() {
                let w = self.m.whnf(ft)?;
                if matches!(self.m.st().get(w), E::Pi(..)) {
                    return self.add_lval_arg_go(base, e, args, pre, fcur, w, arg_idx, remaining, unusable, allow_named, explicit);
                }
                if let Some(f2) = self.coerce_to_function(fcur)? {
                    let ft2 = self.m.infer(f2)?;
                    return self.add_lval_arg_go(base, e, args, Some(pre.unwrap_or(f)), f2, ft2, arg_idx, remaining, unusable, false, explicit);
                }
            }
            let lean = crate::meta::LeanThrow::LValNoParameter { base, coerced: pre.is_some() };
            let msg = crate::meta::Msg::Throw { lean, args: vec![f, pre.unwrap_or(f), e] };
            let text = format!("Invalid field notation: Function does not have a usable parameter of type `{}`", self.m.st().names.display(base));
            Err(Ex::error(self.structured_message(text, msg)))
        })();
        self.m.dec_rec_depth();
        r
    }

    // Arguments (Lean's `ElabAppArgs`).

    /// `elabAppArgs`; `result_out_param_support` is Lean's `resultIsOutParamSupport`.
    pub fn elab_app_args(
        &mut self,
        f: Expr,
        named: Vec<NamedArg>,
        args: Vec<Arg>,
        expected: Option<Expr>,
        explicit: bool,
        ellipsis: bool,
        result_out_param_support: bool,
    ) -> R<Expr> {
        let ft = self.m.infer(f)?;
        let ft = self.m.instantiate_mvars(ft);
        if !named.is_empty() || !args.is_empty() {
            self.try_postpone_if_mvar(ft)?;
        }
        if let Some(info) = self.elab_as_elim_info(f, &named, &args, explicit, ellipsis)? {
            return self.elab_as_elim(f, named, args, expected, info);
        }
        let num_implicit = named.iter().map(|n| n.num_implicit).max().unwrap_or(0);
        let propagate = match self.m.st().head_const(f) {
            Some(c) => !self.m.info().elab_without_expected_type.contains(&c),
            None => true,
        };
        let mut s = AppState {
            f,
            ftype: ft,
            fargs: Vec::new(),
            args,
            named,
            expected,
            eta_args: Vec::new(),
            inst_mvars: Vec::new(),
            implicit_errors: Vec::new(),
            propagate_expected: propagate,
            result_out_param: None,
            explicit,
            ellipsis,
            num_implicit,
            out_param_support: result_out_param_support && !explicit,
            found_named: Vec::new(),
        };
        let saved = self.m.lctx();
        let r = self.app_main(&mut s);
        self.m.set_lctx(saved);
        r
    }

    fn ftype_is_forall(&mut self, s: &mut AppState) -> R<bool> {
        if let E::Pi(..) = self.m.st().get(s.ftype) {
            return Ok(true);
        }
        let t = self.m.instantiate_beta_rev(s.ftype, &s.fargs);
        let t = self.m.whnf(t)?;
        s.ftype = t;
        Ok(matches!(self.m.st().get(s.ftype), E::Pi(..)))
    }

    fn arg_expected_type(&mut self, s: &AppState) -> Expr {
        let E::Pi(_, _, d, _) = self.m.st().get(s.ftype) else { unreachable!() };
        let d = self.m.instantiate_beta_rev(d, &s.fargs);
        self.m.consume_type_annotations(d)
    }
    fn param_type(&mut self, s: &AppState) -> Expr {
        let E::Pi(_, _, d, _) = self.m.st().get(s.ftype) else { unreachable!() };
        self.m.instantiate_beta_rev(d, &s.fargs)
    }

    fn add_new_arg(&mut self, s: &mut AppState, a: Expr) {
        s.f = self.m.st().app(s.f, a);
        s.fargs.push(a);
        let E::Pi(name, _, _, b) = self.m.st().get(s.ftype) else { unreachable!() };
        s.ftype = b;
        self.register_arg_name(a, name);
    }

    fn elab_and_add_arg(&mut self, s: &mut AppState, a: Arg) -> R<()> {
        let et = self.arg_expected_type(s);
        let (v, reference) = match a {
            Arg::Expr(v) => (v, Syntax::missing()),
            Arg::Stx(stx) => (self.elab(&stx, Some(et))?, stx),
        };
        // `ensureArgType`: under `errToSorry`, a mismatch is logged and the argument is a `sorry`.
        let v = self.with_ref(&reference, |me| match me.ensure_has_type_of(Some(et), v, Some(s.f)) {
            Err(ex) if ex.is_error() && me.err_to_sorry => me.exception_to_sorry(ex, Some(et)),
            r => r,
        })?;
        self.add_new_arg(s, v);
        Ok(())
    }

    fn should_propagate_for(&self, a: &Arg) -> bool {
        match a {
            Arg::Expr(_) => false,
            Arg::Stx(stx) => {
                let k = stx.kind();
                k != self.k.hole && k != self.k.synthetic_hole && k != self.k.by_tactic
            }
        }
    }

    /// The type of the application once all remaining explicit arguments are given
    /// (Lean's `getResultingType?`), if it does not depend on them. The function type, its arguments and
    /// metavariables instantiated, becomes the state's (`getFType'`): the later parameters' types see assigned
    /// metavariables substituted as their values, beta redexes kept.
    fn resulting_type(&mut self, s: &mut AppState) -> R<Option<Expr>> {
        let t = self.m.instantiate_beta_rev(s.ftype, &s.fargs);
        let t = self.m.instantiate_mvars(t);
        s.ftype = t;
        let mut named: Vec<Name> = s.named.iter().map(|n| n.name).collect();
        let mut nargs = s.args.len();
        let mut idx = s.fargs.len() as u32;
        let mut ft = t;
        let finalize = |me: &Self, ft: Expr| if me.m.st_ref().ex.lbr(ft) > 0 { None } else { Some(ft) };
        loop {
            // `whnfForall`: reduce only to expose a binder.
            let ft2 = if matches!(self.m.st().get(ft), E::Pi(..)) || self.m.st().ex.lbr(ft) > 0 {
                ft
            } else {
                let w = self.m.whnf(ft)?;
                if matches!(self.m.st().get(w), E::Pi(..)) { w } else { ft }
            };
            let E::Pi(x, bi, d, b) = self.m.st().get(ft2) else {
                if nargs > 0 || !named.is_empty() {
                    return Ok(None);
                }
                return Ok(finalize(self, ft));
            };
            if let Some(i) = named.iter().position(|&n| n == x) {
                named.remove(i);
                idx += 1;
                ft = b;
                continue;
            }
            if !s.explicit && bi == BI::StrictImplicit && nargs == 0 && named.is_empty() {
                return Ok(finalize(self, ft));
            }
            if (!s.explicit && bi != BI::Default) || idx < s.num_implicit {
                idx += 1;
                ft = b;
                continue;
            }
            if nargs > 0 {
                nargs -= 1;
                idx += 1;
                ft = b;
                continue;
            }
            if s.ellipsis || (!s.explicit && (self.auto_param(d) || self.opt_param_default(d).is_some())) {
                idx += 1;
                ft = b;
                continue;
            }
            if self.m.st().ex.lbr(ft2) > 0 {
                return Ok(None);
            }
            if !named.is_empty() {
                return Ok(None);
            }
            if !s.explicit && self.has_opt_auto_params(ft2)? {
                return Ok(None);
            }
            return Ok(finalize(self, ft));
        }
    }

    fn propagate_expected(&mut self, s: &mut AppState, a: &Arg) -> R<()> {
        if !self.should_propagate_for(a) || !s.eta_args.is_empty() || !s.propagate_expected {
            return Ok(());
        }
        let Some(et) = s.expected else { return Ok(()) };
        let et = self.m.instantiate_mvars(et);
        if self.m.st().get(et) == E::Sort(Level(0)) {
            s.propagate_expected = false;
            return Ok(());
        }
        if let Some(rt) = self.resulting_type(s)? {
            self.try_synth_app_inst_mvars(s)?;
            if self.m.is_def_eq(et, rt).unwrap_or(false) {
                s.propagate_expected = false;
            }
        }
        Ok(())
    }

    fn try_synth_app_inst_mvars(&mut self, s: &mut AppState) -> R<()> {
        let ms = std::mem::take(&mut s.inst_mvars);
        let mut keep = Vec::new();
        for m in ms {
            let t = self.m.mdecl(m).ty;
            let t = self.m.instantiate_mvars(t);
            if !matches!(self.m.st().get(t), E::MVar(_)) {
                match self.synth_inst_core(m) {
                    Ok(true) => continue,
                    _ => {}
                }
            }
            keep.push(m);
        }
        s.inst_mvars = keep;
        Ok(())
    }
    /// Lean's `Term.synthesizeAppInstMVars` registers the application as the error context
    /// for each instance left for synthesis.
    pub(super) fn synth_app_inst_mvars(&mut self, mvars: &[u32], app: Expr) -> R<()> {
        for &id in mvars {
            if !self.synth_inst_core(id)? {
                self.register_instance_mvar(id, None);
                let reference = self.get_ref().clone();
                self.register_implicit_error(id, &reference, app);
            }
        }
        Ok(())
    }

    fn finalize(&mut self, s: &mut AppState) -> R<Expr> {
        let mut e = s.f;
        let reference = self.get_ref().clone();
        for &id in &s.implicit_errors {
            self.register_implicit_error(id, &reference, e);
        }
        if !s.eta_args.is_empty() {
            // `mkLambdaFVars` over the locals, then `updateBinderNames` to the parameters' names.
            let xs: Vec<Expr> = s.eta_args.iter().map(|&(_, x)| x).collect();
            e = self.m.mk_lambda(&xs, e)?;
            e = self.update_binder_names(e, &s.eta_args.iter().map(|&(n, _)| n).collect::<Vec<_>>());
        }
        let et = self.m.infer(e)?;
        if let Some(om) = s.result_out_param {
            self.synth_app_inst_mvars(&std::mem::take(&mut s.inst_mvars), s.f)?;
            let et2 = self.m.instantiate_mvars(et);
            if !self.m.is_assigned(om) && self.m.st().get(et2) == E::MVar(om) {
                self.synthesize_with_defaults()?;
            }
            return Ok(e);
        }
        if let Some(ex) = s.expected {
            self.try_synth_app_inst_mvars(s)?;
            // Every argument is elaborated here; ordinary type matching can resolve constructor
            // metavariables such as `?m Bool = MetaM Bool` before synthesizing `Pure ?m`.
            crate::meta::catch(self.m.is_def_eq(ex, et), |_| Ok(false))?;
        }
        self.synth_app_inst_mvars(&std::mem::take(&mut s.inst_mvars), s.f)?;
        Ok(e)
    }

    fn next_is_out_param_of_local_instance_and_result(&mut self, s: &AppState) -> bool {
        if !s.out_param_support || s.result_out_param.is_some() {
            return false;
        }
        let E::Pi(_, _, _, body) = self.m.st().get(s.ftype) else { return false };
        // The rest of the type is `... → #i` where `#i` is this parameter.
        let mut t = body;
        let mut i = 0u32;
        loop {
            match self.m.st().get(t) {
                E::Pi(_, _, _, b) => {
                    t = b;
                    i += 1;
                }
                E::BVar(j) => {
                    if j != i {
                        return false;
                    }
                    break;
                }
                _ => return false,
            }
        }
        // Some later inst-implicit binder `[C ...]` has this parameter as an out-param.
        let mut t = body;
        let mut depth = 0u32;
        while let E::Pi(_, bi, d, b) = self.m.st().get(t) {
            if bi == BI::Inst {
                let (h, args) = self.m.st().app_args(d);
                if let E::Const(c, _) = self.m.st().get(h)
                    && let Some(ci) = self.m.info().classes.get(&c)
                {
                    for &op in ci.out_params {
                        if let Some(&a) = args.get(op as usize)
                            && self.m.st_ref().get(a) == E::BVar(depth)
                        {
                            return true;
                        }
                    }
                }
            }
            t = b;
            depth += 1;
        }
        false
    }

    fn add_implicit_arg(&mut self, s: &mut AppState) -> R<()> {
        let at = self.arg_expected_type(s);
        let mv = if self.next_is_out_param_of_local_instance_and_result(s) {
            let mv = self.m.new_mvar(at, MKind::Natural);
            s.result_out_param = Some(self.mvar_id(mv));
            s.propagate_expected = false;
            mv
        } else {
            self.m.new_mvar(at, MKind::Natural)
        };
        s.implicit_errors.push(self.mvar_id(mv));
        self.add_new_arg(s, mv);
        Ok(())
    }

    /// Lean's `addEtaArg`: the local is named by `mkFreshUserName`, so that the remaining arguments cannot capture the
    /// parameter's name.
    fn add_eta_arg(&mut self, s: &mut AppState, x: Name) -> R<()> {
        let at = self.arg_expected_type(s);
        let name = self.inaccessible(x);
        let h = self.m.push_local(name, at, None, BI::Default, false);
        s.eta_args.push((x, h));
        self.add_new_arg(s, h);
        Ok(())
    }

    /// Lean's `Expr.updateBinderNames`: the leading binders of `e` renamed to `names`, in order.
    fn update_binder_names(&mut self, e: Expr, names: &[Name]) -> Expr {
        let Some((&n, rest)) = names.split_first() else { return e };
        match self.m.st_ref().get(e) {
            E::Lam(_, bi, t, b) => {
                let b = self.update_binder_names(b, rest);
                self.m.st().lam(n, bi, t, b)
            }
            E::Pi(_, bi, t, b) => {
                let b = self.update_binder_names(b, rest);
                self.m.st().pi(n, bi, t, b)
            }
            _ => e,
        }
    }

    /// Lean's `findNamedArgDependsOnCurrent?`, including binders exposed by reduction.
    fn named_depends_on_current(&mut self, s: &AppState) -> R<bool> {
        let E::Pi(_, _, _, body) = self.m.st_ref().get(s.ftype) else { return Ok(false) };
        if s.named.is_empty() || !self.m.st_ref().has_loose_bvar(body, 0) {
            return Ok(false);
        }
        let saved = self.m.lctx();
        let ty = self.m.instantiate_beta_rev(s.ftype, &s.fargs);
        let (params, _) = self.m.forall_telescope_reducing(ty)?;
        let current = self.m.fvar_id(params[0]);
        let mut names: Vec<_> = s.named.iter().map(|arg| arg.name).collect();
        let mut depends = false;
        for x in params.into_iter().skip(1) {
            let decl = self.m.fdecl(self.m.fvar_id(x));
            if let Some(i) = names.iter().position(|&n| n == decl.name) {
                let ty = self.cleanup_annotations(decl.ty);
                if self.depends_on(ty, current) {
                    depends = true;
                    break;
                }
                names.remove(i);
            }
        }
        self.m.set_lctx(saved);
        Ok(depends)
    }

    pub(super) fn has_opt_auto_params(&mut self, t: Expr) -> R<bool> {
        let saved = self.m.lctx();
        let result = self.m.forall_telescope_reducing(t).map(|(xs, _)| xs.iter().any(|&x| {
            let d = self.m.fdecl(self.m.fvar_id(x)).ty;
            self.opt_param_default(d).is_some() || self.auto_param(d)
        }));
        self.m.set_lctx(saved);
        result
    }

    fn process_explicit(&mut self, s: &mut AppState, x: Name) -> R<bool> {
        if (s.fargs.len() as u32) < s.num_implicit {
            self.add_implicit_arg(s)?;
            return Ok(true);
        }
        if !s.args.is_empty() {
            let a = s.args[0].clone();
            self.propagate_expected(s, &a)?;
            s.args.remove(0);
            self.elab_and_add_arg(s, a)?;
            return Ok(true);
        }
        // Omitted arguments in a pattern are inferred even when the constructor gives them defaults.
        if s.ellipsis && self.in_pattern {
            self.add_implicit_arg(s)?;
            return Ok(true);
        }
        let pt = self.param_type(s);
        if !s.explicit {
            if let Some(dv) = self.opt_param_default(pt) {
                self.add_new_arg(s, dv);
                return Ok(true);
            }
            if self.auto_param(pt) {
                // Lean's `by $(evalSyntaxConstant tacticDecl)`, a tactic metavariable of the annotation-free type.
                let tac = self.m.st_ref().app_args(pt).1[1];
                let Some(c) = self.m.st_ref().const_name(tac) else {
                    return err(format!("Internal error when elaborating function application: autoParam `{}` is not a constant", self.m.st_ref().names.display(x)));
                };
                let code = self.eval_syntax_constant(c)?;
                let et = self.m.consume_type_annotations(pt);
                let reference = self.get_ref().clone();
                let mv = self.auto_param_hole(code, &reference, et, super::tactic::TacticKind::AutoParam(x))?;
                self.add_new_arg(s, mv);
                return Ok(true);
            }
        }
        if s.ellipsis {
            self.add_implicit_arg(s)?;
            return Ok(true);
        }
        if !s.named.is_empty() {
            if self.named_depends_on_current(s)? {
                self.add_implicit_arg(s)?;
            } else {
                self.add_eta_arg(s, x)?;
            }
            return Ok(true);
        }
        if !s.explicit {
            let ft = self.m.instantiate_beta_rev(s.ftype, &s.fargs);
            if self.has_opt_auto_params(ft)? {
                self.add_eta_arg(s, x)?;
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn app_main(&mut self, s: &mut AppState) -> R<Expr> {
        loop {
            if !self.m.tick() {
                return Err(self.m.limit_error("elaborator"));
            }
            if self.ftype_is_forall(s)? {
                let E::Pi(x, bi, _, _) = self.m.st().get(s.ftype) else { unreachable!() };
                if self.trace {
                    eprintln!("{:w$}app binder {} {:?} args {} named {}", "", self.m.st().names.display(x), bi, s.args.len(), s.named.len(), w = self.depth * 2);
                }
                let named = match s.named.iter().position(|n| n.name == x) {
                    Some(i) => Some(i),
                    None => self.find_deprecated_binder_name(s, x)?,
                };
                if let Some(i) = named {
                    // `eraseNamedArg namedArg.name`: by the name it was given.
                    let val = s.named[i].val.clone();
                    self.propagate_expected(s, &val)?;
                    s.named.remove(i);
                    self.elab_and_add_arg(s, val)?;
                    continue;
                }
                if !self.m.st_ref().names.has_macro_scopes(x) {
                    s.found_named.push(x);
                }
                let cont = match bi {
                    BI::Implicit => {
                        if s.explicit {
                            self.process_explicit(s, x)?
                        } else {
                            self.add_implicit_arg(s)?;
                            true
                        }
                    }
                    BI::StrictImplicit => {
                        if s.explicit {
                            self.process_explicit(s, x)?
                        } else if !s.args.is_empty() || !s.named.is_empty() {
                            self.add_implicit_arg(s)?;
                            true
                        } else {
                            false
                        }
                    }
                    BI::Inst => {
                        if s.explicit {
                            if let Some(Arg::Stx(a)) = s.args.first()
                                && a.kind() == self.k.hole
                            {
                                s.args.remove(0);
                                let at = self.arg_expected_type(s);
                                let mv = self.m.new_mvar(at, MKind::Synthetic);
                                s.inst_mvars.push(self.mvar_id(mv));
                                self.add_new_arg(s, mv);
                                true
                            } else {
                                self.process_explicit(s, x)?
                            }
                        } else {
                            let at = self.arg_expected_type(s);
                            let mv = self.m.new_mvar(at, MKind::Synthetic);
                            s.inst_mvars.push(self.mvar_id(mv));
                            self.add_new_arg(s, mv);
                            true
                        }
                    }
                    BI::Default => self.process_explicit(s, x)?,
                };
                if !cont {
                    return self.finalize(s);
                }
            } else if !s.args.is_empty() || !s.named.is_empty() {
                self.try_synth_app_inst_mvars(s)?;
                self.synthesize(Postpone::Yes)?;
                if !self.ftype_is_forall(s)? {
                    match self.coerce_to_function(s.f)? {
                        Some(f2) => {
                            s.f = f2;
                            s.ftype = self.m.infer(f2)?;
                        }
                        None => {
                            if let Some(na) = s.named.first() {
                                return self.throw_invalid_named_arg(s, na.clone());
                            }
                            return self.throw_application_function_expected(s);
                        }
                    }
                }
            } else {
                return self.finalize(s);
            }
        }
    }

    /// `findDeprecatedBinderName?`: among the named arguments, the one whose name the `[deprecated_arg]` attribute of the
    /// function (a constant) renamed to `x`, after its deprecation warning (`linter.deprecated.arg`).
    fn find_deprecated_binder_name(&mut self, s: &AppState, x: Name) -> R<Option<usize>> {
        if s.named.is_empty() || self.scope_option("linter.deprecated.arg").as_deref() == Some("false") {
            return Ok(None);
        }
        let Some(decl) = self.m.st().head_const(s.f) else { return Ok(None) };
        for (i, na) in s.named.iter().enumerate() {
            if self.deprecated_arg_of(decl, na.name)? == Some(Some(x)) {
                let reference = na.reference.clone();
                let msg = crate::meta::Msg::DeprecatedArg { reference: reference.clone(), decl, old: na.name, rename: true };
                let text = format!("parameter `{}` has been deprecated", self.m.st_ref().names.display(na.name));
                let msg = self.with_ref(&reference, |me| Ok(me.structured_message(text, msg)))?;
                self.log_at(&reference, super::log::Severity::Warning, msg)?;
                return Ok(Some(i));
            }
        }
        Ok(None)
    }

    /// The function takes no more arguments, the named one `na` among them: its parameter removed by
    /// `[deprecated_arg]` (`linter.deprecated.arg`), else Lean's `throwInvalidNamedArg`.
    fn throw_invalid_named_arg<T>(&mut self, s: &AppState, na: NamedArg) -> R<T> {
        let decl = self.m.st().head_const(s.f);
        if let Some(decl) = decl
            && self.scope_option("linter.deprecated.arg").as_deref() != Some("false")
            && self.deprecated_arg_of(decl, na.name)? == Some(None)
        {
            let msg = crate::meta::Msg::DeprecatedArg { reference: na.reference.clone(), decl, old: na.name, rename: false };
            let text = format!("parameter `{}` has been deprecated", self.m.st_ref().names.display(na.name));
            return self.with_ref(&na.reference, |me| Err(Ex::error(me.structured_message(text, msg))));
        }
        let function = decl.unwrap_or(Name::ANON);
        let text = format!("Invalid argument name `{}`", self.m.st_ref().names.display(na.name));
        let msg = crate::meta::Msg::InvalidNamedArg { reference: na.reference.clone(), name: na.name, function, valid: s.found_named.clone() };
        self.with_ref(&na.reference, |me| Err(Ex::error(me.structured_message(text, msg))))
    }

    fn throw_unknown_app_identifier(&mut self, ident: Name) -> R<Expr> {
        let hidden = if self.module_file && self.exporting() {
            self.with_exporting(false, |me| Ok(me.resolve_global(ident)))?
        } else {
            Vec::new()
        };
        let hidden_hint = match hidden.as_slice() {
            [(name, _)] => Some(*name),
            _ => None,
        };
        let auto_bound = hidden_hint.is_none() && self.auto_bound.is_some() && !self.auto_bound_forbidden.contains(&ident);
        if auto_bound && self.auto_bound_name_ok(ident) {
            return Err(Ex::auto_bound(ident));
        }
        let names = &self.m.st_ref().names;
        let text = format!("Unknown identifier `{}`", names.display(names.erase_macro_scopes(ident)));
        let hint = hidden_hint.unwrap_or(ident);
        let message = Msg::Throw { lean: LeanThrow::UnknownIdentifier { ident, hint, auto_bound }, args: Vec::new() };
        Err(Ex::error(self.structured_message(text, message)))
    }

    /// The function type is still not a forall after synthesis and coercion.
    fn throw_application_function_expected(&mut self, state: &AppState) -> R<Expr> {
        use crate::meta::msg_data::MsgData;

        let ty = self.m.infer(state.f)?;
        let ty = self.m.instantiate_mvars(ty);
        let mut parts = vec![
            "Function expected at".into(),
            MsgData::indent_expr(state.f),
            "\nbut this term has type".into(),
            MsgData::indent_expr(ty),
        ];
        if let Some(arg) = state.args.first() {
            let arg = match arg {
                Arg::Expr(e) => MsgData::Expr(*e),
                Arg::Stx(stx) => MsgData::Syntax(stx.clone()),
            };
            parts.push(MsgData::note(crate::md![
                "Expected a function because this term is being applied to the argument",
                MsgData::indent_d(arg),
            ]));
        }
        parts.extend(self.auto_implicit_failure_hint(state.f, "a function"));
        self.throw_msg(MsgData::Compose(parts))
    }

    pub(super) fn auto_implicit_failure_hint(&self, e: Expr, expected: &'static str) -> Option<crate::meta::msg_data::MsgData> {
        let E::FVar(id) = self.m.st_ref().get(e) else { return None };
        self.auto_bound.as_ref()?.contains(&e).then(|| crate::meta::msg_data::MsgData::AutoImplicitFailure {
            name: self.m.local_name(self.m.lctx(), id),
            expected,
        })
    }
}

#[cfg(test)]
mod replay_tests {
    use super::*;
    use crate::{
        elab::{decl::{AuxDecl, AuxKind}, log::Severity}, env::{Env, Store}, info::Red,
        meta::{MKind, Meta}, modules::Exported,
    };

    #[test]
    fn validating_a_tactic_restores_proofs_auxiliaries_and_messages_on_both_exits() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let hole = el.m.new_mvar(prop, MKind::SyntheticOpaque);
        let goal = el.mvar_id(hole);
        let kept = el.m.n("kept");
        let discarded = el.m.n("discarded");
        let permanent = el.m.n("permanent");
        let temporary = el.m.n("temporary");
        let declare = |el: &mut Elab<Meta>, name| {
            el.m.add_const(crate::env::Const { name, lparams: vec![], ty: prop,
                kind: crate::env::Kind::Axiom, unsafe_: false }, Exported::AsIs);
        };
        let add = |el: &mut Elab<Meta>, name| {
            el.push_aux_decl(AuxDecl { name, lparams: vec![], ty: prop, value: prop, kind: AuxKind::Axiom,
                exported: Exported::AsIs, unsafe_: false, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone }, None, Some(Red::Reducible));
        };
        let stx = Syntax::missing();
        let pending = el.m.n("checkBeforeTactic");
        el.m.kernel_pending.push(pending);
        let initial = el.save_elab();
        el.m.kernel_pending.clear();
        el.m.kernel_pending.push(permanent);
        add(&mut el, kept);
        declare(&mut el, permanent);
        let queue = el.m.kernel_pending.clone();
        let proof = el.m.st.cnst(kept, &[]);
        el.m.assign(goal, proof);
        el.log_at(&stx, Severity::Information, "current".into()).unwrap();
        for success in [false, true] {
            let result = el.with_saved_tactic_state(&initial, |el| {
                assert!(el.m.aux_const(kept).is_none());
                assert!(!el.m.is_assigned(goal));
                assert_eq!(el.messages.len(), 0);
                assert!(el.m.env_get(permanent).is_none());
                assert_eq!(el.m.kernel_pending.as_slice(), &[pending]);
                declare(el, temporary);
                add(el, discarded);
                el.m.kernel_pending.clear();
                let temporary = el.m.st.cnst(discarded, &[]);
                el.m.assign(goal, temporary);
                el.log_at(&stx, Severity::Error, "replay".into())?;
                if success { Ok(()) } else { err("replay failed") }
            });
            assert_eq!(result.is_ok(), success);
            assert_eq!(el.m.instantiate_mvars(hole), proof);
            assert!(el.m.aux_const(kept).is_some());
            assert!(el.m.aux_const(discarded).is_none());
            assert_eq!(el.aux_decls.len(), 1);
            assert_eq!(el.aux_decls[0].name, kept);
            assert!(!el.branch_decls.contains(&kept));
            assert_eq!(el.m.info().red.get(&kept), Some(&Red::Reducible));
            assert!(el.m.info().red.get(&discarded).is_none());
            assert!(el.m.env_get(permanent).is_some());
            assert!(el.m.env_get(temporary).is_none());
            assert_eq!(el.m.kernel_pending, queue);
            assert_eq!(el.messages.iter().map(|m| m.text()).collect::<Vec<_>>(), ["current"]);
        }
    }

    #[test]
    fn marked_meta_rolls_back_and_replays_with_env() {
        use crate::{env::{Env, Store}, meta::Meta, record::{Record, Tag}};

        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let mark = |el: &mut Elab<Meta>, n: Name| {
            if el.marked_meta.insert(n) {
                el.effects.entries.push(Record::Tag(Tag::Meta, n));
            }
        };
        let before = el.m.n("before_meta");
        let rolled = el.m.n("rolled_meta");
        let replayed = el.m.n("replayed_meta");
        mark(&mut el, before);
        let saved = el.save_elab();

        // Rollback removes `rolled` from both `effects.entries` and `marked_meta` so re-marking emits its record.
        mark(&mut el, rolled);
        assert!(el.marked_meta.contains(&rolled));
        el.restore_elab(&saved);
        assert!(el.marked_meta.contains(&before));
        assert!(!el.marked_meta.contains(&rolled));
        let entries_before = el.effects.entries.len();
        mark(&mut el, rolled);
        assert_eq!(el.effects.entries.len(), entries_before + 1);
        assert!(el.marked_meta.contains(&rolled));

        // Forward/replay across `with_saved_tactic_state` preserves `rolled` and discards `replayed`.
        el.with_saved_tactic_state(&saved, |el| {
            assert!(!el.marked_meta.contains(&rolled));
            mark(el, replayed);
            assert!(el.marked_meta.contains(&replayed));
        });
        assert!(el.marked_meta.contains(&rolled));
        assert!(!el.marked_meta.contains(&replayed));
    }

    #[test]
    fn command_aux_commit_rolls_back_and_replays_with_env() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let kept = el.m.n("kept_aux");
        let transient = el.m.n("transient_aux");
        let after = el.m.n("after_aux");
        let add = |el: &mut Elab<Meta>, name| {
            el.push_aux_decl(AuxDecl {
                name, lparams: vec![], ty: prop, value: prop, kind: AuxKind::Axiom,
                exported: Exported::AsIs, unsafe_: false, partial: false,
                check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone,
            }, None, None);
            el.compile_queue.push(super::super::CompileGroup {
                names: vec![name], errors: super::super::CompileErrors::Ignore, reference: Syntax::missing(), realized_for: None,
            });
            el.inline_marks.push((name, 1, false));
        };
        let simulate_commit = |el: &mut Elab<Meta>, mark: usize| {
            let made: Vec<_> = el.aux_decls.drain_from(mark).collect();
            let names: Vec<_> = made.iter().map(|d| d.name).collect();
            let mut compile_queue = Vec::new();
            let mut idx = 0;
            el.compile_queue = std::mem::take(&mut el.compile_queue).into_iter().filter_map(|g| {
                let i = idx;
                idx += 1;
                if g.names.iter().all(|n| names.contains(n)) { compile_queue.push((i, g)); None } else { Some(g) }
            }).collect();
            let mut inline_marks = Vec::new();
            let mut idx = 0;
            el.inline_marks = std::mem::take(&mut el.inline_marks).into_iter().filter_map(|m| {
                let i = idx;
                idx += 1;
                if names.contains(&m.0) { inline_marks.push((i, m)); None } else { Some(m) }
            }).collect();
            el.command_aux_commits.push(super::super::CommandAuxCommit {
                mark, aux_decls: made, aux_registrations: Vec::new(), compile_queue, inline_marks, implemented_by: Vec::new(),
            });
        };

        add(&mut el, kept);
        let saved = el.save_elab();

        // A speculative branch commits `kept` and `transient`, adds `after`, then rolls back.
        add(&mut el, transient);
        simulate_commit(&mut el, 0);
        add(&mut el, after);
        assert_eq!(el.aux_decls.iter().map(|d| d.name).collect::<Vec<_>>(), vec![after]);
        el.restore_elab(&saved);
        assert_eq!(el.aux_decls.iter().map(|d| d.name).collect::<Vec<_>>(), vec![kept]);
        assert_eq!(el.compile_queue.iter().map(|g| g.names[0]).collect::<Vec<_>>(), vec![kept]);
        assert_eq!(el.inline_marks, vec![(kept, 1, false)]);
        assert!(el.command_aux_commits.is_empty());

        // Forward/replay across `with_saved_tactic_state` survives an intermediate commit without panicking.
        add(&mut el, transient);
        simulate_commit(&mut el, 0);
        add(&mut el, after);
        el.with_saved_tactic_state(&saved, |el| {
            assert_eq!(el.aux_decls.iter().map(|d| d.name).collect::<Vec<_>>(), vec![kept]);
        });
        assert_eq!(el.aux_decls.iter().map(|d| d.name).collect::<Vec<_>>(), vec![after]);
        assert_eq!(el.compile_queue.iter().map(|g| g.names[0]).collect::<Vec<_>>(), vec![after]);
        assert_eq!(el.command_aux_commits.len(), 1);
    }
}
