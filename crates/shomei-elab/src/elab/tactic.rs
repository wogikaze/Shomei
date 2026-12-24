//! Tactic blocks (Lean's `Elab/Tactic`): `by` inside terms, the goal list, and the basic tactics.
//!
//! A `by` block is a synthetic opaque metavariable whose tactic code runs when the synthesis loop
//! has nothing else left to do, as in Lean's `synthesizeSyntheticMVars`. Running it is Lean's
//! `Tactic.run`: the goal list starts as that metavariable, the tactics assign goals and replace
//! them with new ones, and goals left unsolved are an error.
use crate::meta::kabstract::Occurrences;
use super::{Elab, Postpone, SynthKind};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use crate::meta::msg_data::MsgData;

/// The goals of a tactic block, the main goal first.
pub type Goals = Vec<u32>;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum ApplyNewGoals {
    #[default]
    NonDependentFirst,
    NonDependentOnly,
    All,
}

#[derive(Clone, Copy)]
pub(super) struct ApplyConfig {
    pub new_goals: ApplyNewGoals,
    pub synth_assigned_instances: bool,
    pub allow_synth_failures: bool,
    pub approx: bool,
}

impl Default for ApplyConfig {
    fn default() -> Self {
        Self { new_goals: ApplyNewGoals::NonDependentFirst, synth_assigned_instances: true, allow_synth_failures: false, approx: true }
    }
}

/// Lean's `TacticMVarKind`: what a `by` block's metavariable stands for.
#[derive(Clone, Copy, Debug)]
pub enum TacticKind {
    Term,
    /// The default of the application argument named so.
    AutoParam(Name),
    /// The default of a structure instance's field: the field and the structure.
    FieldAutoParam(Name, Name),
}

pub(super) struct RewriteConfig {
    pub transparency: T,
    pub offset_constraints: bool,
    pub occurrences: Occurrences,
}

impl Default for RewriteConfig {
    fn default() -> Self {
        Self { transparency: T::Reducible, offset_constraints: true, occurrences: Occurrences::All }
    }
}

impl<C: Core> Elab<C> {
    /// `by tac` (`elabByTactic`): a metavariable of the expected type, solved by the tactic block later.
    pub fn elab_by(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let Some(et) = expected else {
            self.try_postpone()?;
            return err("invalid 'by' tactic, expected type has not been provided");
        };
        // A proof leaving the exporting context waits for a goal without metavariables, which could otherwise carry
        // private data back into it.
        let delay_on_mvars = self.module_file && self.exporting() && !self.m.opts().proofs_in_public;
        self.mk_tactic_mvar(stx, et, TacticKind::Term, delay_on_mvars)
    }

    /// Lean's `mkTacticMVar`: a metavariable of type `ty` solved by the `by` block `stx` later.
    pub(super) fn mk_tactic_mvar(&mut self, stx: &Syntax, ty: Expr, kind: TacticKind, delay_on_mvars: bool) -> R<Expr> {
        if self.scope_option("debug.byAsSorry").as_deref() == Some("true") && self.m.is_prop(ty)? {
            return self.with_ref(stx, |me| me.mk_labeled_sorry(ty, false, true));
        }
        let mv = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        let id = self.mvar_id(mv);
        self.register(id, SynthKind::Tactic { stx: stx.clone(), context: std::sync::Arc::new(self.save_term_context()), kind, delay_on_mvars });
        Ok(mv)
    }

    pub(super) fn auto_param_hole(&mut self, code: Syntax, reference: &Syntax, ty: Expr, kind: TacticKind) -> R<Expr> {
        use crate::syntax::Info;
        let info = match reference.head_info() {
            Some(Info::Orig { pos, end, .. } | Info::Synth { pos, end, .. }) => Info::Synth { pos, end, canonical: false },
            _ => Info::None,
        };
        let by = Syntax::node(self.k.by_tactic, vec![Syntax::atom("by"), code]).with_source_info_recursive(info);
        let value = self.mk_tactic_mvar(&by, ty, kind, false)?;
        self.add_term_info(&by, value, None, None, super::info_tree::Elaborator::Anonymous, false);
        Ok(value)
    }

    /// Lean's `runTactic`: run the `by` block on the goal `mvar`. With `report`, report and admit remaining
    /// goals and recover from errors under `errToSorry`. Otherwise propagate failure to the caller.
    /// A proof leaves a module's exporting context: the tactics run on a fresh goal, whose proof becomes an
    /// auxiliary theorem made back in the exporting context, so that the exported term mentions no private
    /// declaration.
    pub(super) fn run_tactic(&mut self, mvar: u32, by: &Syntax, kind: TacticKind, report: bool) -> R<()> {
        let auto_bound = self.auto_bound.take();
        let incremental = self.incremental_by.as_ref().is_some_and(|b| std::sync::Arc::ptr_eq(&b.0, &by.0));
        let saved = std::mem::replace(&mut self.tac_incremental, incremental);
        let core = |me: &mut Self, g: u32| me.run_tactic_core(g, by, kind, report);
        // Where a failure is logged and stood in for by `sorry`, the block can be a part of the proof on its own.
        let apart = report && self.err_to_sorry && matches!(kind, TacticKind::Term);
        let r = match if apart { self.sub_proof(&by.arg(1), mvar, core) } else { Err(core) } {
            Ok(r) => r,
            Err(core) => core(self, mvar),
        };
        self.tac_incremental = saved;
        self.auto_bound = auto_bound;
        r
    }

    fn run_tactic_core(&mut self, mvar: u32, by: &Syntax, kind: TacticKind, report: bool) -> R<()> {
        let d = self.m.mdecl(mvar).clone();
        let saved_lctx = self.m.lctx();
        self.m.set_lctx(d.lctx);
        let leaving = self.module_file && self.exporting() && !self.m.opts().proofs_in_public && self.m.is_prop(d.ty)?;
        self.m.set_lctx(saved_lctx);
        self.m.instantiate_mvar_decl_mvars(mvar);
        let d = self.m.mdecl(mvar).clone();
        let goal = if leaving {
            let saved_lctx = self.m.lctx();
            self.m.set_lctx(d.lctx);
            let fresh = self.m.new_mvar(d.ty, d.kind);
            self.m.set_lctx(saved_lctx);
            self.mvar_id(fresh)
        } else {
            mvar
        };
        // `withExporting (isExporting := wasExporting && !isNoLongerExporting)` around the run, its report and its
        // error handler; the proof's auxiliary theorem is made back in the exporting context.
        if leaving {
            self.set_exporting(false);
        }
        let r: R<()> = (|| {
            let remaining = self.tactic_run(goal, by, kind)?;
            if !remaining.is_empty() {
                if !report {
                    return err("unsolved goals");
                }
                self.log_tactic_kind_error(by, kind)?;
                self.report_unsolved_goals(&remaining)?;
            }
            if leaving {
                let fresh = self.m.st().mvar(goal);
                let e = self.m.instantiate_mvars(fresh);
                let e = if matches!(self.m.st_ref().get(e), E::FVar(_)) {
                    e
                } else {
                    let saved_lctx = self.m.lctx();
                    self.m.set_lctx(d.lctx);
                    let ty = self.m.instantiate_mvars(d.ty);
                    let cache = !self.has_sorry(e);
                    let base = self.aux_name_base;
                    self.set_exporting(true);
                    let r = self.mk_aux_theorem(ty, e, base, cache);
                    self.set_exporting(false);
                    self.m.set_lctx(saved_lctx);
                    r?
                };
                self.m.set_assignment(mvar, e);
            }
            Ok(())
        })();
        let r = match r {
            // `tryCatchRuntimeEx`; the native stack guard's failure is not Lean's.
            Err(ex) if report && !crate::stack::exceeded() => (|| {
                let handled = ex.catch_runtime()?;
                self.log_tactic_kind_error(by, kind)?;
                if !self.err_to_sorry {
                    return Err(handled.rethrow());
                }
                self.log_caught(handled.report())?;
                let g = self.m.st().mvar(goal);
                let g = self.m.instantiate_mvars(g);
                for m in self.m.get_mvars(g) {
                    self.admit_goal(m, true)?;
                }
                Ok(())
            })(),
            r => r,
        };
        if leaving {
            self.set_exporting(true);
        }
        r
    }

    /// Lean's `Tactic.run`: the `by` block on the goal `g` in a fresh tactic context (recovering, except an auto-param's block:
    /// `maybeWithoutRecovery`), then the synthetic metavariables it left synthesized; the goals it leaves (also after
    /// `throwAbortTactic`).
    fn tactic_run(&mut self, g: u32, by: &Syntax, kind: TacticKind) -> R<Goals> {
        let saved_lctx = self.m.lctx();
        let saved_pending = std::mem::take(&mut self.pending);
        // The enclosing synthesis step's permission to run tactic blocks is not the tactic's: its
        // own elaborations synthesize as their callers ask (Lean's `runTactics` argument).
        let saved_run = std::mem::replace(&mut self.run_tactics, false);
        let recover = !matches!(kind, TacticKind::AutoParam(_) | TacticKind::FieldAutoParam(..));
        let saved_recover = std::mem::replace(&mut self.tactic_recover, recover);
        let mut goals: Goals = vec![g];
        let code = by.arg(1);
        let by_token = by.arg(0);
        let lctx = self.m.mdecl(g).lctx;
        self.arm_steps(&code, self.tac_incremental);
        let r = self.with_tactic_context(lctx, |me| me.with_err_to_sorry(recover, |me| {
            // The block and its keyword each show the tactic state, including a canonical synthetic `by`.
            me.with_tactic_info(by, Name::ANON, &mut goals, |me, gs| {
                me.with_tactic_info(&by_token, Name::ANON, gs, |me, gs| {
                    me.with_reuse_context(&code, |me| me.eval_tactic(&code, gs))
                })
            })?;
            me.synthesize(Postpone::No)
        }));
        self.tactic_recover = saved_recover;
        self.run_tactics = saved_run;
        self.pending = saved_pending;
        self.m.set_lctx(saved_lctx);
        match r {
            Err(ex) if !ex.is_abort_tactic() => Err(ex),
            _ => {
                self.prune(&mut goals);
                Ok(goals)
            }
        }
    }

    pub(super) fn with_tactic_context<T>(&mut self, lctx: crate::meta::Ctx, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.tactic_lctx.replace(lctx);
        let result = f(self);
        self.tactic_lctx = outer;
        result
    }

    /// `TacticMVarKind.logError`: an auto-param's block that fails says whose default it is.
    fn log_tactic_kind_error(&mut self, by: &Syntax, kind: TacticKind) -> R<()> {
        let names = &self.m.st_ref().names;
        let msg = match kind {
            TacticKind::Term => return Ok(()),
            TacticKind::AutoParam(a) => format!("could not synthesize default value for parameter '{}' using tactics", names.display(a)),
            TacticKind::FieldAutoParam(f, s) => {
                format!("could not synthesize default value for field '{}' of '{}' using tactics", names.display(f), names.display(s))
            }
        };
        self.log_at(by, super::log::Severity::Error, msg.into())
    }

    /// Drop solved goals.
    pub(super) fn prune(&mut self, goals: &mut Goals) {
        goals.retain(|&g| !self.m.is_assigned(g));
    }

    pub(super) fn main_goal_pub(&mut self, goals: &mut Goals) -> R<u32> {
        self.main_goal(goals)
    }
    pub(super) fn tac_assumption_pub(&mut self, goals: &mut Goals) -> R<()> {
        self.tac_assumption(goals)
    }

    /// The main goal (Lean's `getMainGoal`, which drops solved goals in front).
    pub(super) fn main_goal(&mut self, goals: &mut Goals) -> R<u32> {
        while let Some(&g) = goals.first() {
            if !self.m.is_assigned(g) {
                return Ok(g);
            }
            goals.remove(0);
        }
        err("No goals to be solved")
    }

    /// The instantiated target of goal `g`, with the local context set to the goal's.
    pub(super) fn enter_goal(&mut self, g: u32) -> Expr {
        let d = self.m.mdecl(g);
        let (ty, lctx) = (d.ty, d.lctx);
        self.m.set_lctx(lctx);
        self.m.instantiate_mvars(ty)
    }

    /// Lean's `evalTactic` on a tactic or a tactic sequence.
    /// The equation lemmas of the recursive definitions among `grind`'s parameters, realized as the native elaborator
    /// makes them before Lean's `grind` asks for them (`getEqnsFor?`), as for the `grind` attribute.
    fn realize_grind_param_eqns(&mut self, params: &Syntax) -> R<()> {
        let mut ids = Vec::new();
        let mut stack = vec![params.clone()];
        while let Some(s) = stack.pop() {
            if s.is_ident() {
                ids.push(s);
            } else {
                stack.extend(s.args().iter().cloned());
            }
        }
        for id in ids {
            let Some(n) = id.ident_name() else { continue };
            let Ok(cs) = self.resolve_name(n, id.pre(), &[]) else { continue };
            for (f, fs) in cs {
                if let (true, Some(c)) = (fs.is_empty(), self.m.st_ref().const_name(f))
                    && matches!(self.m.find(c).map(|k| &k.kind), Some(crate::env::Kind::Def { .. }))
                    && self.is_recursive_definition(c)
                {
                    self.eqns_for(c)?;
                }
            }
        }
        Ok(())
    }

    /// `evalTactic`: the tactic `stx` on `goals`, under its info node (`withTacticInfoContext`) with the unsolved
    /// goals before and after it.
    pub(super) fn eval_tactic(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        // `checkSystem "tactic execution"`: the heartbeats a tactic's Lean code allocated count against the next one.
        if !self.m.check_system() {
            // Lean's `throwMaxHeartbeat` names the site `.mkSimple "tactic execution"`, shown escaped.
            return Err(self.m.limit_error("«tactic execution»").into());
        }
        // `withoutTacticIncrementality` for a tactic not marked `incremental`.
        let incremental = self.tac_incremental;
        if incremental && !self.is_incremental_tactic(stx) {
            self.tac_incremental = false;
        }
        let r = self.with_ref(stx, |me| me.with_inc_rec_depth(|me| {
            let scope = me.fresh_macro_scope();
            me.with_macro_scope(scope, |me| me.eval_tactic_step(stx, goals))
        }));
        self.tac_incremental = incremental;
        r
    }

    /// Whether a tactic macro's expansion leaves nodes to observe: info trees, or `Elab.step` traces. A native tactic that
    /// takes the place of a Lean macro expands it then.
    fn macro_nodes_observed(&self) -> bool {
        self.info.enabled || self.m.trace_enabled(crate::meta::trace::Class::ElabStep)
    }

    /// `evalTactic`'s `withTraceNode `Elab.step` with the tactic as its message, for a tactic other than a macro's
    /// sequence (`nullKind`).
    fn eval_tactic_step(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        crate::units::unit(crate::units::Path::Traverse);
        let _clock = (crate::clock::is_on() && crate::clock::is_decision_procedure(&self.m.st_ref().names.display(stx.kind()).to_string())).then(|| crate::clock::enter(crate::clock::Work::Decision));
        let run = |me: &mut Self, goals: &mut Goals| me.with_tactic_info(stx, stx.kind(), goals, |me, gs| me.eval_tactic_core(stx, gs));
        if stx.kind() == self.k.null || stx.is_missing() {
            return run(self, goals);
        }
        let Some(from) = self.m.trace_open(crate::meta::trace::Class::ElabStep) else { return run(self, goals) };
        let r = run(self, goals);
        self.m.trace_close(crate::meta::trace::Class::ElabStep, from, MsgData::Syntax(stx.clone()), r.is_ok());
        r
    }

    /// The tactics marked `builtin_incremental`, the null node of a macro's tactic sequence, and `next` (a macro for
    /// `case`); `case` with a single tag.
    fn is_incremental_tactic(&self, stx: &Syntax) -> bool {
        let (k, kk) = (stx.kind(), &self.k);
        if k == kk.tactic_case {
            return stx.arg(1).args().iter().filter(|a| a.atom_val().is_none()).count() == 1;
        }
        [kk.null, kk.tactic_seq, kk.tactic_seq1, kk.tactic_seq_bracketed, kk.tactic_paren, kk.tactic_cdot, kk.tactic_focus, kk.tactic_next, kk.tactic_classical, kk.tactic_induction, kk.tactic_cases].contains(&k)
    }

    /// Lean's `withTacticInfoContext`: its `getUnsolvedGoals` drops the solved goals from the list before the tactic
    /// runs, and with info trees on, `mkTacticInfo`'s does after it, whether or not it succeeded.
    pub(super) fn with_tactic_info<T>(
        &mut self, stx: &Syntax, kind: Name, goals: &mut Goals, f: impl FnOnce(&mut Self, &mut Goals) -> R<T>,
    ) -> R<T> {
        if stx.is_missing() {
            return f(self, goals);
        }
        self.prune(goals);
        if !self.info.enabled {
            return f(self, goals);
        }
        let before = super::info_tree::TacticState::capture(&mut self.m, goals.clone());
        let dump_before = crate::tactic_dump::selected(stx).then(|| crate::tactic_dump::goals(self, &before.goals));
        let outer = self.info.tactic_elaborator.take();
        let shown = self.goals_shown(stx, &before.goals);
        self.push_info_frame();
        let r = f(self, goals);
        self.prune(goals);
        let after = super::info_tree::TacticState::capture(&mut self.m, goals.clone());
        let children = self.pop_info_frame();
        let elaborator = match std::mem::replace(&mut self.info.tactic_elaborator, outer) {
            Some(decl) => super::info_tree::Elaborator::Decl(decl),
            None if kind.is_anon() => super::info_tree::Elaborator::Anonymous,
            None => super::info_tree::Elaborator::TacticKind(kind),
        };
        let dump = dump_before.map(|before| (before, crate::tactic_dump::goals(self, &after.goals)));
        // For the comparison with Lean's goals: the node's goals, kept with the node.
        let step = crate::tactic_dump::step(self, stx, &after.goals, r.is_err()).or_else(|| self.record_goals(stx, shown, &after.goals));
        let info = super::info_tree::Info::Tactic { elaborator, stx: stx.clone(), before, after, step };
        if let Some((before, after)) = dump {
            let error = r.as_ref().err().map(|e| format!("{e:?}"));
            crate::tactic_dump::record(self, &info, before, after, error);
        }
        self.info.trees.push(super::info_tree::Tree::Node(info, children));
        r
    }

    /// Lean's `mkInitialTacticInfo token` before a tactic focuses on the main goal, and its `withInfoContext (pure ())`
    /// once it did (`evalFocus`, `evalTacticCDot`, `evalTacticSeqBracketed`): a node for the token whose goals are the
    /// unsolved goals before and the main goal after. None without a main goal, where focusing fails.
    fn focus_token_info(&mut self, token: &Syntax, kind: Name, goals: &mut Goals) -> R<()> {
        self.prune(goals);
        let Some(&g) = goals.first() else { return Ok(()) };
        let mut shown = goals.clone();
        self.with_tactic_info(token, kind, &mut shown, |_, gs| {
            *gs = vec![g];
            Ok(())
        })
    }

    /// Lean's `saveTacticInfoForToken`: a node for a token that has a position, the goals unchanged.
    pub(super) fn token_info(&mut self, token: &Syntax, kind: Name, goals: &mut Goals) -> R<()> {
        if token.head_pos().is_none() {
            return Ok(());
        }
        let mut shown = goals.clone();
        self.with_tactic_info(token, kind, &mut shown, |_, _| Ok(()))
    }

    fn eval_tactic_core(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        // Native handlers can work directly in the main goal's context. Lean handlers start in the
        // tactic runner's ambient context and enter a goal's context when requested.
        if let Some(&g) = goals.iter().find(|&&g| !self.m.is_assigned(g)) {
            self.enter_goal(g);
        }
        let k = stx.kind();
        let deprecated_tactic = if k != self.k.null && !stx.is_missing() {
            let dep = self.deprecated_syntax_of(k)?.is_some();
            if dep && self.check_deprecated {
                self.check_deprecated_syntax(stx)?;
            }
            dep
        } else {
            false
        };
        if deprecated_tactic {
            return self.with_deprecation_context(true, |me| me.eval_tactic_body(stx, k, goals));
        }
        self.eval_tactic_body(stx, k, goals)
    }

    fn eval_tactic_body(&mut self, stx: &Syntax, k: Name, goals: &mut Goals) -> R<()> {
        let kk = &self.k;
        if k == kk.null {
            // Lean's `evalTactic` runs the tactic sequences built by macros with `mkNullNode`.
            for t in stx.args() {
                self.eval_tactic(t, goals)?;
            }
            return Ok(());
        }
        // `withNarrowedArgTacticReuse` on the sequences' contents.
        if k == kk.tactic_seq {
            return self.with_reuse_context(&stx.arg(0), |me| me.eval_tactic(&stx.arg(0), goals));
        }
        if k == kk.tactic_seq1 {
            return self.with_reuse_context(&stx.arg(0), |me| me.eval_seq_items(&stx.arg(0), k, goals));
        }
        if k == kk.tactic_seq_bracketed {
            // Lean's `evalTacticSeqBracketed`: `closeUsingOrAdmit` at the closing brace, the focus shown on `{`.
            self.focus_token_info(&stx.arg(0), k, goals)?;
            return self.with_ref(&stx.arg(2), |me| me.close_using_or_admit(&stx.arg(1), goals, |me, gs| me.with_reuse_context(&stx.arg(1), |me| me.eval_seq_items(&stx.arg(1), k, gs))));
        }
        if stx.is_missing() {
            return Ok(());
        }
        // The macros of the kind come before the elaborator's own tactic of it (Lean's `expandEval`): for `rfl`,
        // which is macros only, and for a kind a library outside Lean's own has a macro for.  When they all fail,
        // the elaborator's own tactic is the last to try, and the failure is the last one's.
        let mut macros_failed = None;
        if k == self.k.tactic_rfl || !self.module_macros_for(k).is_empty() || self.tactic_macros_first(k) {
            match self.tactic_macros(stx, goals)? {
                super::lean_meta::TacticMacros::Done => return Ok(()),
                super::lean_meta::TacticMacros::Failed(failure) => macros_failed = Some(failure),
                super::lean_meta::TacticMacros::None => {}
            }
        }
        // The handler Lean's `expandEval` runs for the kind records its declaration: a macro once it expanded, a
        // tactic elaborator that is not builtin once it succeeded.
        // A macro's record comes before its expansion runs; when the native elaborator does not take the kind, the
        // handler search below records the macro that applies instead.
        let handler = self.lean_tactic_handler(k)?;
        let mut before_record = None;
        if let Some((decl, true)) = handler
            && self.adds_extra_mod_uses(decl, true)?
        {
            before_record = Some(self.save_elab());
            self.record_extra_mod_use_from_decl(decl, true)?;
        }
        self.native_tactic_unhandled = false;
        let r = self.eval_native_tactic(stx, goals);
        if std::mem::take(&mut self.native_tactic_unhandled) {
            if let Some(s) = before_record {
                self.restore_elab(&s);
            }
            if let Some(failure) = macros_failed {
                return Err(self.raise_macro_failure(*failure, goals));
            }
            if let Some(r) = self.lean_meta_tactic(stx, goals) {
                return r;
            }
            let msg = format!("Tactic `{}` has not been implemented", self.m.st_ref().names.display(k));
            return self.with_ref(stx, |_| err(msg));
        }
        if let (Some((decl, false)), Ok(())) = (handler, &r) {
            self.record_extra_mod_use_from_decl(decl, true)?;
        }
        r
    }

    /// The tactic `stx` of a kind the native elaborator takes, else Lean's handlers of its kind.
    fn eval_native_tactic(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let k = stx.kind();
        let kk = &self.k;
        if k == kk.tactic_exact {
            return self.tac_exact(&stx.arg(1), goals);
        }
        if self.attr_erased {
            return Err(crate::elab::lean_meta::unsupported("a tactic after an attribute of Lean code was erased"));
        }
        if k == kk.tactic_open {
            return self.with_open(&stx.arg(1), |me| me.eval_tactic(&stx.arg(3), goals));
        }
        if k == kk.tactic_congr {
            return self.tac_congr(stx, goals);
        }
        if k == kk.tactic_ext {
            return self.tac_ext(stx, goals);
        }
        if k == kk.tactic_if || k == kk.tactic_dep_if {
            return self.tac_if(stx, k == kk.tactic_dep_if, goals);
        }
        if k == kk.tactic_calc {
            let steps = stx.arg(1);
            return self.with_ref(&stx.arg(0), |me| me.eval_calc(&steps, goals));
        }
        if k == kk.tactic_refine || k == kk.tactic_refine_prime {
            return self.refine_core(&stx.arg(1), goals, k == kk.tactic_refine_prime);
        }
        if k == kk.tactic_apply {
            return self.tac_apply(&stx.arg(1), goals);
        }
        if k == kk.tactic_intro {
            return self.tac_intro(stx, goals);
        }
        if k == kk.tactic_intro_match {
            return self.tac_intro_match(stx, goals);
        }
        // `with_annotate_state stx t` (Lean's `evalWithAnnotateState`): `t`, its states recorded at `stx`.
        if self.m.st_ref().names.display(k) == "Lean.Parser.Tactic.withAnnotateState" {
            return self.with_tactic_info(&stx.arg(1), k, goals, |me, gs| me.eval_tactic(&stx.arg(2), gs));
        }
        if self.m.st_ref().names.display(k) == "Lean.Parser.Tactic.specialize" {
            return self.tac_specialize(&stx.arg(1), goals);
        }
        if k == kk.tactic_eq_refl {
            return self.tac_eq_refl(goals);
        }
        if k == kk.tactic_apply_rfl {
            return self.tac_apply_rfl(goals);
        }
        if k == kk.tactic_constructor {
            return self.tac_constructor(stx, goals);
        }
        if k == kk.tactic_assumption {
            return self.tac_assumption(goals);
        }
        if k == kk.tactic_cdot {
            // Lean's `evalTacticCDot`: `closeUsingOrAdmit` under `withCaseRef`, the focus shown on `·`.
            self.focus_token_info(&stx.arg(0), k, goals)?;
            let r = Syntax::node(self.k.null, vec![stx.arg(0), stx.arg(1)]);
            return self.with_ref(&r, |me| me.tac_focus(&stx.arg(1), goals));
        }
        if k == kk.tactic_rw || k == kk.tactic_rewrite || k == kk.tactic_erw {
            let erw = k == kk.tactic_erw;
            let mut cfg = self.rw_config(&stx.arg(1), goals)?;
            if erw { cfg.transparency = T::Default; }
            self.tac_rewrite(stx, &stx.arg(2), &stx.arg(3), &cfg, goals)?;
            if k != self.k.tactic_rewrite {
                // `rw` is `rewrite` followed by `with_annotate_state rbrak (try (with_reducible rfl))`: the state
                // after it is recorded at the closing bracket.
                self.annotated_rfl(&stx.arg(2).arg(2), goals)?;
            }
            return Ok(());
        }
        if k == kk.tactic_norm_cast {
            return self.tac_norm_cast(stx, goals);
        }
        if k == kk.tactic_push_cast {
            return self.tac_push_cast(stx, goals);
        }
        if k == kk.tactic_simp_all {
            return self.tac_simp_all(stx, goals);
        }
        if k == kk.tactic_classical {
            return self.tac_classical(stx, goals);
        }
        if k == kk.tactic_suffices {
            // `suffices d` is `refine_lift suffices d; ?_`, and `suffices x : t rhs; b` is
            // `have x : t := b; rhs` (Lean's `expandSuffices`).
            let d = stx.arg(1);
            // Without a name, `this` with the hygiene of the declaration (`HygieneInfo.mkIdent`).
            let name = match d.arg(0).arg(0).ident_name() {
                Some(n) if d.arg(0).kind() == self.k.hygiene_info => {
                    let (_, scopes) = self.split_macro_scopes(n);
                    let this = self.m.n("this");
                    Some(self.review(this, scopes))
                }
                n => n,
            };
            // Quoted under the tactic's syntax.
            let info = stx.synth_info();
            let node = |k, args| Syntax::node(k, args).quoted_at(info);
            let atom = |a| Syntax::atom(a).quoted_at(info);
            let id = node(self.k.null, vec![name.map(|n| Syntax::ident(n).quoted_at(info)).unwrap_or_else(|| node(self.k.null, vec![]))]);
            let ty = node(self.k.null, vec![node(self.k.null, vec![atom(":"), d.arg(1)])]);
            let hole = node(self.k.synthetic_hole, vec![atom("?"), self.hole_stx_at(info)]);
            let decl = node(self.k.null, vec![node(self.k.let_id_decl, vec![id, node(self.k.null, vec![]), ty, atom(":="), hole])]);
            let rhs = d.arg(2);
            let body = if rhs.atom_val().is_none() && rhs.arg(0).atom_val() == Some("by") {
                Syntax::node(self.k.by_tactic, rhs.args().to_vec())
            } else {
                rhs.arg(1)
            };
            let t = node(self.k.have_, vec![atom("have"), self.empty_let_config().quoted_at(info), decl, node(self.k.null, vec![]), body]);
            return self.refine_lift(t, goals);
        }
        if k == kk.tactic_injection {
            return self.tac_injection(stx, goals);
        }
        if k == kk.tactic_replace {
            // Lean's `evalReplace`: `have d`, then the hypotheses of the old context named like
            // the variables `d` binds are cleared where possible.
            let g = self.main_goal(goals)?;
            self.enter_goal(g);
            let mut olds = Vec::new();
            for n in self.have_decl_vars(&stx.arg(1)) {
                if let Some((x, fs)) = self.resolve_local(n)
                    && fs.is_empty()
                {
                    olds.push(self.m.fvar_id(x));
                }
            }
            let have = Syntax::node(self.k.tactic_have, vec![Syntax::atom("have"), self.empty_let_config(), stx.arg(1)]);
            self.eval_tactic(&have, goals)?;
            for x in olds {
                let g = self.main_goal(goals)?;
                if let Some(g2) = crate::meta::catch(self.clear(g, x).map(Some), |_| Ok(None))? {
                    goals[0] = g2;
                }
            }
            return Ok(());
        }
        if k == kk.tactic_exists {
            // `exists xs,*` is `refine ⟨xs,*, ?_⟩; try trivial`.
            let mut items = stx.arg(1).args().to_vec();
            items.push(Syntax::atom(","));
            items.push(Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), self.hole_stx()]));
            let t = Syntax::node(self.k.anonymous_ctor, vec![Syntax::atom("⟨"), Syntax::node(self.k.null, items), Syntax::atom("⟩")]);
            self.tac_refine(&t, goals)?;
            let _ = self.backtracking(goals, |me, gs| me.tac_trivial(gs))?;
            return Ok(());
        }
        if k == kk.tactic_generalize {
            return self.tac_generalize(stx, goals);
        }
        if k == kk.tactic_contradiction {
            return self.tac_contradiction(goals);
        }
        if k == kk.tactic_trivial {
            // `trivial` is a macro of alternatives, run as Lean's `expandEval` runs them where its nodes show
            // (`macro_nodes_observed`); else natively, the same alternatives in order.
            if self.macro_nodes_observed() && let Some(r) = self.lean_meta_tactic(stx, goals) {
                return r;
            }
            return self.tac_trivial(goals);
        }
        if k == kk.tactic_conv {
            return self.tac_conv(stx, goals);
        }
        if k == kk.tactic_rwa || k == kk.tactic_rwa_at {
            return self.tac_rwa(stx, k == kk.tactic_rwa_at, goals);
        }
        if k == kk.tactic_simp {
            return self.tac_simp(stx, goals);
        }
        if k == kk.tactic_simpa || k == kk.tactic_simpa_using_bang {
            return self.tac_simpa(stx, goals);
        }
        if k == kk.tactic_omega {
            // Lean's `evalOmega`: `assumption` first, at reducible and instance transparency, to avoid constructing
            // an unneeded proof.
            if self.backtracking(goals, |me, gs| me.with_transparency(T::Instances, |me| me.tac_assumption(gs)))?.is_ok() {
                return Ok(());
            }
            let config = self.omega_config(&stx.arg(1), goals)?;
            // `omegaTactic`: all of `Init.Omega` is a dependency.
            let init_omega = self.m.n("Init.Omega");
            self.record_extra_mod_use(init_omega, false)?;
            return self.tac_omega(goals, config);
        }
        if k == kk.tactic_rcases {
            return self.tac_rcases(stx, goals);
        }
        if k == kk.tactic_obtain {
            return self.tac_obtain(stx, goals);
        }
        if k == kk.tactic_rintro {
            return self.tac_rintro(stx, goals);
        }
        if k == kk.tactic_intros {
            return self.tac_intros(stx, goals);
        }
        if k == kk.tactic_expose_names {
            let g = self.main_goal_pub(goals)?;
            goals[0] = self.expose_names(g)?;
            return Ok(());
        }
        if k == kk.tactic_rename_i {
            return self.tac_rename_i(stx, goals);
        }
        if k == kk.tactic_rename {
            return self.tac_rename(stx, goals);
        }
        if k == kk.tactic_case || k == kk.tactic_case_prime {
            return self.tac_case(stx, goals, k == kk.tactic_case);
        }
        if k == kk.tactic_fail {
            return self.tac_fail(stx, goals);
        }
        if k == kk.tactic_with_reducible {
            let old = self.m.transparency();
            self.m.set_transparency(crate::meta::Transparency::Reducible);
            let r = self.eval_tactic(&stx.arg(1), goals);
            self.m.set_transparency(old);
            return r;
        }
        if k == kk.tactic_seq1_sep {
            return self.eval_seq_items(&stx.arg(0), k, goals);
        }
        if k == kk.tactic_subst_vars {
            let g = self.main_goal_pub(goals)?;
            goals[0] = self.subst_vars(g)?;
            return Ok(());
        }
        if k == kk.tactic_delta {
            return self.tac_delta(stx, goals);
        }
        if k == kk.tactic_cbv {
            return self.tac_cbv(stx, goals);
        }
        if k == kk.tactic_decide_cbv {
            return self.tac_decide_cbv(stx, goals);
        }
        if k == kk.tactic_rotate_left || k == kk.tactic_rotate_right {
            return self.tac_rotate(stx, goals, k == kk.tactic_rotate_left);
        }
        if k == kk.tactic_guard_target {
            return self.tac_guard_target(stx, goals);
        }
        if k == kk.tactic_guard_hyp {
            return self.tac_guard_hyp(stx, goals);
        }
        if k == kk.tactic_repeat_prime {
            return self.tac_repeat_prime(stx, goals);
        }
        if k == kk.tactic_match {
            return self.tac_match(stx, goals);
        }
        if k == kk.tactic_subst_eqs {
            let g = self.main_goal_pub(goals)?;
            match self.subst_eqs(g)? {
                Some(g) => goals[0] = g,
                None => {
                    goals.remove(0);
                }
            }
            return Ok(());
        }
        if k == kk.tactic_revert {
            return self.tac_revert(stx, goals);
        }
        if k == kk.tactic_clear {
            return self.tac_clear(stx, goals);
        }
        if k == kk.tactic_exfalso {
            return self.tac_exfalso(goals);
        }
        if k == kk.tactic_change {
            return self.tac_change(&stx.arg(1), &stx.arg(2), goals);
        }
        if k == kk.tactic_show {
            return self.tac_show(&stx.arg(1), goals);
        }
        if k == kk.tactic_decide || k == kk.tactic_native_decide {
            return self.tac_decide(stx, goals);
        }
        if k == kk.tactic_get_elem {
            return self.tac_get_elem(goals);
        }
        if k == kk.tactic_split {
            return self.tac_split(stx, goals);
        }
        if k == kk.tactic_funext {
            return self.tac_funext(&stx.arg(1), goals);
        }
        if k == kk.tactic_by_cases {
            return self.tac_by_cases(stx, goals);
        }
        if k == kk.tactic_left || k == kk.tactic_right {
            return self.tac_left_right(k == kk.tactic_right, goals);
        }
        if k == kk.tactic_induction {
            return self.tac_induction(stx, goals);
        }
        if k == kk.tactic_cases {
            return self.tac_cases(stx, goals);
        }
        if k == kk.tactic_subst {
            for h in stx.arg(1).args() {
                let g = self.main_goal(goals)?;
                self.enter_goal(g);
                let x = self.location_fvar(h)?;
                let d = self.m.fdecl(x);
                goals[0] = if d.val.is_some() && !d.nondep { self.subst_let(g, x)? } else { self.subst(g, x)? };
            }
            return Ok(());
        }
        if k == kk.tactic_unfold {
            return self.tac_unfold(stx, goals);
        }
        if k == kk.tactic_dsimp {
            return self.tac_dsimp(stx, goals);
        }
        if k == kk.tactic_then_all {
            // `t <;> u` is the macro `focus (t; with_annotate_state "<;>" skip; all_goals u)`, expanded where its nodes
            // show (`macro_nodes_observed`).
            if self.macro_nodes_observed() && let Some(r) = self.lean_meta_tactic(stx, goals) {
                return r;
            }
            let g = self.main_goal(goals)?;
            let mut inner = vec![g];
            self.eval_tactic(&stx.arg(0), &mut inner)?;
            self.all_goals(&stx.arg(2), &mut inner)?;
            goals.splice(0..1, inner);
            return Ok(());
        }
        if k == kk.tactic_first {
            let alts = stx.arg(1);
            let Some((last, earlier)) = alts.args().split_last() else { return Err(Ex::unsupported_syntax()) };
            for alt in earlier {
                if self.eval_tactic_alternative(&alt.arg(1), goals)? {
                    return Ok(());
                }
            }
            return self.eval_tactic(&last.arg(1), goals);
        }
        if k == kk.tactic_try {
            // `first | tac | skip`.
            self.eval_tactic_alternative(&stx.arg(1), goals)?;
            return Ok(());
        }
        if k == kk.tactic_all_goals {
            return self.all_goals(&stx.arg(1), goals);
        }
        if k == kk.tactic_any_goals {
            let mut out = Vec::new();
            let mut any = false;
            for g in goals.clone() {
                if self.m.is_assigned(g) {
                    continue;
                }
                let mut gs = vec![g];
                if self.discarding(|me| me.backtracking(&mut gs, |me, gs| me.eval_tactic(&stx.arg(1), gs)))?.is_ok() {
                    any = true;
                }
                out.extend(gs);
            }
            if !any {
                return err("any_goals: the tactic failed on all goals");
            }
            *goals = out;
            return Ok(());
        }
        if k == kk.tactic_ac_rfl {
            return self.tac_ac_rfl(goals);
        }
        if k == kk.tactic_repeat {
            // `evalRepeat` attempts the body even on an empty goal list. Linters see that final attempt.
            return self.without_recover(|me| {
                for _ in 0..100_000 {
                    if me.backtracking(goals, |me, gs| me.eval_tactic(&stx.arg(1), gs))?.is_err() {
                        break;
                    }
                }
                Ok(())
            });
        }
        if k == kk.tactic_skip {
            return Ok(());
        }
        if k == kk.tactic_paren {
            return self.eval_tactic(&stx.arg(1), goals);
        }
        if k == kk.tactic_next || k == kk.tactic_focus {
            let seq = if k == kk.tactic_next { stx.arg(3) } else { stx.arg(1) };
            if k == kk.tactic_focus {
                // Lean's `evalFocus`: the focus shown on `focus`.
                self.focus_token_info(&stx.arg(0), k, goals)?;
                let g = self.main_goal(goals)?;
                let mut inner = vec![g];
                self.eval_tactic(&seq, &mut inner)?;
                goals.splice(0..1, inner);
                return Ok(());
            }
            // `next xs => tac` is `case _ xs => tac`: the last inaccessible hypotheses named `xs`.
            if stx.arg(1).nargs() > 0 {
                self.tac_rename_i(stx, goals)?;
            }
            let goal = self.main_goal(goals)?;
            self.m.set_mvar_user_name(goal, Name::ANON);
            let r = Syntax::node(self.k.null, vec![stx.arg(2), seq.clone()]);
            return self.with_ref(&r, |me| me.tac_focus(&seq, goals));
        }
        if k == kk.tactic_done {
            return self.tactic_done(goals);
        }
        if k == kk.tactic_let {
            // `let d` is `refine_lift let d; ?_`, quoted under the tactic's syntax.
            let info = stx.synth_info();
            let body = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?").quoted_at(info), self.hole_stx_at(info)]).quoted_at(info);
            let t = Syntax::node(self.k.let_, vec![Syntax::atom("let").quoted_at(info), stx.arg(1), stx.arg(2), Syntax::node(self.k.null, vec![]).quoted_at(info), body])
                .quoted_at(info);
            return self.refine_lift(t, goals);
        }
        if k == kk.tactic_have {
            let decl = stx.arg(2).arg(0);
            if stx.arg(1).arg(0).nargs() == 0
                && decl.kind() == self.k.let_id_decl
                && decl.arg(2).nargs() > 0
                && decl.arg(4).kind() == self.k.by_tactic
                && decl.arg(4).arg(1).arg(0).kind() == self.k.tactic_seq1
            {
                // `have id bs* : type := by tacs` is `focus (refine no_implicit_lambda% (have id bs* : type := ?body; ?_);
                // case body => tacs)`: the tactics run on the goal `?body` itself, not as a term-level `by` (which
                // would leave the exporting context for a proof).
                // The macro's `body` is hygienic: each expansion's hole is its own.
                let body_id = self.m.n("body");
                let k = self.m.num_mvars() as u64;
                let body_id = self.m.st().names.num(body_id, k);
                // Quoted under `withRef haveTk`.
                let info = stx.arg(0).synth_info();
                let node = |k, args| Syntax::node(k, args).quoted_at(info);
                let atom = |a| Syntax::atom(a).quoted_at(info);
                let body = node(self.k.synthetic_hole, vec![atom("?"), Syntax::ident(body_id).quoted_at(info)]);
                let mut dargs = decl.args().to_vec();
                dargs[4] = body;
                let decl2 = node(self.k.let_id_decl, dargs);
                let mut largs = stx.arg(2).args().to_vec();
                largs[0] = decl2;
                let let_decl = node(stx.arg(2).kind(), largs);
                let rest = node(self.k.synthetic_hole, vec![atom("?"), self.hole_stx_at(info)]);
                let t = node(self.k.have_, vec![atom("have"), stx.arg(1), let_decl, node(self.k.null, vec![]), rest]);
                let t = node(self.k.no_implicit_lambda, vec![atom("no_implicit_lambda%"), t]);
                let mut main = vec![self.main_goal(goals)?];
                self.tac_refine(&t, &mut main)?;
                // `case body =>%byTk with_annotate_state byTk (tacs)`, the `case` syntax at `by` (`withRef byTk`): the
                // goal tagged `body`, untagged, closed by the tactics or admitted with their unsolved goals reported
                // from `by` to the end of the tactics (`withCaseRef arr tac <| closeUsingOrAdmit`).
                let i = self.find_tag(&main, body_id).ok_or_else(|| crate::meta::Ex::error("Case tag `body` not found."))?;
                let g = main.remove(i);
                self.m.set_mvar_user_name(g, Name::ANON);
                let (by_tk, tacs) = (decl.arg(4).arg(0), decl.arg(4).arg(1));
                // `($tacs*)`: the tactics in a sequence the macro makes, whose nodes have the place of `by` and
                // none of their own (quoted under `withRef byTk`).
                let tacs = if tacs.arg(0).kind() == self.k.tactic_seq1 {
                    let inner = Syntax::node(tacs.arg(0).kind(), tacs.arg(0).args().to_vec()).quoted_at(by_tk.synth_info());
                    Syntax::node(tacs.kind(), vec![inner]).quoted_at(by_tk.synth_info())
                } else {
                    tacs
                };
                let at_by = Syntax(by_tk.0.clone(), by_tk.synth_info());
                let case_tokens = Syntax::node(self.k.null, vec![at_by.clone(), at_by.clone()]);
                let case_ref = Syntax::node(self.k.null, vec![at_by, by_tk.clone(), tacs.clone()]);
                let annotate = self.m.n("Lean.Parser.Tactic.withAnnotateState");
                let case = self.k.tactic_case;
                let mut gs = vec![g];
                self.with_ref(&case_ref, |me| me.close_using_or_admit(&tacs, &mut gs, |me, gs| {
                    me.with_tactic_info(&case_tokens, case, gs, |me, gs| me.with_tactic_info(&by_tk, annotate, gs, |me, gs| me.eval_tactic(&tacs, gs)))
                }))?;
                goals.splice(0..1, main);
                return Ok(());
            }
            // `have d` is `refine_lift have d; ?_`, quoted under the tactic's syntax.
            let info = stx.synth_info();
            let body = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?").quoted_at(info), self.hole_stx_at(info)]).quoted_at(info);
            let t = Syntax::node(self.k.have_, vec![Syntax::atom("have").quoted_at(info), stx.arg(1), stx.arg(2), Syntax::node(self.k.null, vec![]).quoted_at(info), body])
                .quoted_at(info);
            return self.refine_lift(t, goals);
        }
        if (k == self.k.tactic_grind && !self.m.opts().terminal_tactics_as_sorry) || k == self.k.tactic_grind_trace {
            self.realize_grind_param_eqns(&stx.arg(3))?;
        }
        if [self.k.tactic_grind, self.k.tactic_lia, self.k.tactic_grobner, self.k.tactic_grind_linarith, self.k.tactic_grind_order].contains(&k) {
            return self.tac_grind(stx, goals);
        }
        // No native handler: Lean's handlers of the kind (`eval_tactic_core`).
        self.native_tactic_unhandled = true;
        Ok(())
    }

    /// Lean's `Tactic.orElse`: restore the state on a catchable failure. Resource errors and interrupts
    /// carry the messages logged by the tactic to the enclosing handler.
    fn eval_tactic_alternative(&mut self, stx: &Syntax, goals: &mut Goals) -> R<bool> {
        Ok(self.backtracking(goals, |me, gs| {
            me.without_recover(|me| me.discarding(|me| me.eval_tactic(stx, gs)))
        })?.is_ok())
    }

    /// Run `f`, whose failure's message the caller drops (`discarding_errors`).
    pub(super) fn discarding<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.discarding_errors += 1;
        let r = f(self);
        self.discarding_errors -= 1;
        r
    }

    /// Run `f` on `goals`. On a catchable failure, restore the state, goals, and local context and return
    /// `Ok(Err(caught))` (Lean's `try ... catch` with `saveState`/`restore`). Runtime exceptions (resource limits
    /// and interrupts) propagate as `Err(ex)` without restoring state so logged diagnostics remain intact.
    pub(super) fn backtracking<T>(
        &mut self,
        goals: &mut Goals,
        f: impl FnOnce(&mut Self, &mut Goals) -> R<T>,
    ) -> R<Result<T, crate::meta::Caught>> {
        let s = self.save_elab();
        let saved_goals = goals.clone();
        let lctx = self.m.lctx();
        match f(self, goals) {
            Ok(v) => Ok(Ok(v)),
            Err(ex) => {
                let caught = ex.into_caught().map_err(crate::meta::Runtime::raise)?;
                // A gap in native coverage would otherwise surface only as a later, different failure.
                if self.trace
                    && let crate::meta::Caught::Error(msg) = &caught
                    && let msg = self.error_text(msg)
                    && msg.contains("not supported")
                {
                    eprintln!("{:w$}backtracked over: {msg}", "", w = self.depth * 2);
                }
                self.restore_elab(&s);
                *goals = saved_goals;
                self.m.set_lctx(lctx);
                Ok(Err(caught))
            }
        }
    }

    /// Lean's `evalAllGoals`: `t` on each goal, the new goals in order. Under `recover`, a goal `t` fails on is
    /// admitted (the state restored, the messages kept) and the tactic aborts after the last goal.
    fn all_goals(&mut self, t: &Syntax, goals: &mut Goals) -> R<()> {
        let mut out = Vec::new();
        let mut abort = false;
        for g in goals.clone() {
            if self.m.is_assigned(g) {
                continue;
            }
            let mut gs = vec![g];
            let saved = self.save_elab();
            let lctx = self.m.lctx();
            match self.eval_tactic(t, &mut gs) {
                Ok(()) => out.extend(gs),
                Err(ex) if self.tactic_recover && !ex.is_runtime() => {
                    self.log_exception(ex)?;
                    let messages = self.messages.clone();
                    self.restore_elab(&saved);
                    self.messages = messages;
                    self.m.set_lctx(lctx);
                    self.admit_goal(g, true)?;
                    abort = true;
                }
                Err(ex) => return Err(ex),
            }
        }
        if abort {
            return Err(Ex::abort_tactic());
        }
        *goals = out;
        Ok(())
    }

    fn hole_stx(&self) -> Syntax {
        Syntax::node(self.k.hole, vec![Syntax::atom("_")])
    }
    /// `_` quoted with the information `info`.
    fn hole_stx_at(&self, info: crate::parse::stx::Info) -> Syntax {
        Syntax::node(self.k.hole, vec![Syntax::atom("_").quoted_at(info)]).quoted_at(info)
    }

    /// Lean's `evalSepTactics`: each tactic under `withNarrowedTacticReuse` on the items after it, and incrementally
    /// under `withReuseContext` on itself.
    /// Lean's `evalSepTactics` on the items of a sequence of kind `kind`: the tactics, and a node for each separator
    /// with a position (`saveTacticInfoForToken`).
    fn eval_seq_items(&mut self, items: &Syntax, kind: Name, goals: &mut Goals) -> R<()> {
        if self.keeps_steps_of(items) {
            return self.eval_kept_items(items, kind, goals);
        }
        let outer = self.suppress_elab_errors;
        // Whether the items from `i` on have `missing` syntax, when errors are suppressed.
        let missing_from: Vec<bool> = if outer {
            let mut v = vec![false; items.nargs() + 1];
            for (i, t) in items.args().iter().enumerate().rev() {
                v[i] = v[i + 1] || t.has_missing();
            }
            v
        } else {
            Vec::new()
        };
        let r = (|| {
            for (i, t) in items.args().iter().enumerate() {
                if i % 2 == 1 {
                    self.token_info(t, kind, goals)?;
                    continue;
                }
                if outer {
                    self.suppress_elab_errors = missing_from[i + 1] && (!self.tac_incremental || t.has_missing());
                }
                self.eval_tactic(t, goals)?;
            }
            Ok(())
        })();
        self.suppress_elab_errors = outer;
        r
    }

    /// Lean's `Tactic.runTermElab` shares the tactic's pending synthetic metavariables.
    /// A tactic alternative elaborates terms with error recovery disabled.
    pub(super) fn run_term_elab<T>(&mut self, postpone: Postpone, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = self.err_to_sorry;
        self.err_to_sorry &= self.tactic_recover;
        let result = f(self).and_then(|value| {
            self.synthesize(postpone)?;
            Ok(value)
        });
        self.err_to_sorry = saved;
        result
    }

    /// `Tactic.elabTerm`: the expected type guides elaboration, and synthesis runs at the term's source ref.
    pub(super) fn elab_tactic_term(&mut self, stx: &Syntax, target: Option<Expr>, postpone: Postpone) -> R<Expr> {
        self.with_ref(stx, |me| {
            let value = me.run_term_elab(postpone, |me| me.elab_term(stx, target, true, true))?;
            Ok(me.m.instantiate_mvars(value))
        })
    }

    /// Lean's `Tactic.elabTermEnsuringType` (without postponing): the term, and its type unified
    /// with the target, synthetic opaque metavariables assignable.
    fn tac_elab_ensuring(&mut self, stx: &Syntax, target: Option<Expr>) -> R<Expr> {
        let e = self.elab_tactic_term(stx, target, Postpone::No)?;
        if let Some(t) = target {
            let et = self.m.infer(e)?;
            let old = self.m.cfg_mut().assign_synthetic_opaque;
            self.m.cfg_mut().assign_synthetic_opaque = true;
            let ok = self.m.is_def_eq(et, t);
            self.m.cfg_mut().assign_synthetic_opaque = old;
            if !ok? {
                return self.throw_type_mismatch("", t, et, e);
            }
        }
        Ok(e)
    }

    /// The unassigned metavariables of `e` that are not delayed-assigned (`getMVarsNoDelayed`).
    pub(super) fn mvars_no_delayed_pub(&mut self, e: Expr) -> Vec<u32> {
        self.mvars_no_delayed(e)
    }
    /// Lean's `getMVarsNoDelayed`.
    pub(super) fn mvars_no_delayed(&mut self, e: Expr) -> Vec<u32> {
        self.m.get_mvars(e).into_iter().filter(|&m| self.m.delayed(m).is_none()).collect()
    }

    fn tac_exact(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        // `closeMainGoalUsing`: the goal's type as it is (`mvarId.getType`), its metavariables uninstantiated.
        self.enter_goal(g);
        let target = self.m.mdecl(g).ty;
        let mark = self.m.num_mvars() as u32;
        let r = self.tac_elab_ensuring(stx, Some(target))?;
        let pending = self.fresh_term_mvars(r, mark);
        self.log_unassigned_and_abort(&pending)?;
        if !self.m.checked_assign(g, r)? {
            let m = crate::md!["attempting to close the goal using", MsgData::indent_expr(r), "\nthis is often due to an occurs-check failure"];
            return self.throw_tactic_ex("exact", g, m);
        }
        goals.remove(0);
        Ok(())
    }

    /// Lean's `evalOpen`: `f` in a scope with the declarations of the `open` `decl`, the scoped entries of the
    /// namespaces it opens active in the environment's scoped extensions (`pushScope`, `activateScoped`,
    /// `popScope`), which Lean code reads.
    pub(super) fn with_open<T>(&mut self, decl: &Syntax, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        use super::lean_meta::ScopeOp;
        let saved = self.scope.clone();
        let before = self.scope.active.len();
        self.lean_meta_scope(ScopeOp::Push);
        let r = self.process_open(decl).and_then(|()| {
            for i in before..self.scope.active.len() {
                self.lean_meta_scope(ScopeOp::Activate(self.scope.active[i]));
            }
            self.scope.sync(&mut self.m);
            f(self)
        });
        self.lean_meta_scope(ScopeOp::Pop);
        self.scope = saved;
        self.scope.sync(&mut self.m);
        r
    }

    /// `refine_lift e`: `focus (refine no_implicit_lambda% e; rotate_right)`, the last new goal (the body's `?_`)
    /// first. The macro's quotation has the position of `e`, the quoted syntax of the tactic that expands to it.
    pub(super) fn refine_lift(&mut self, e: Syntax, goals: &mut Goals) -> R<()> {
        let info = e.1;
        let t = Syntax::node(self.k.no_implicit_lambda, vec![Syntax::atom("no_implicit_lambda%").quoted_at(info), e]).quoted_at(info);
        let mut main = vec![self.main_goal(goals)?];
        self.tac_refine(&t, &mut main)?;
        if !main.is_empty() { main.rotate_right(1); }
        goals.splice(0..1, main);
        Ok(())
    }

    /// `filterOldMVars (← getMVars e) mvarCounterSaved`.
    pub(super) fn fresh_term_mvars(&mut self, e: Expr, mark: u32) -> Vec<u32> {
        self.m.get_mvars(e).into_iter().filter(|&m| m >= mark).collect()
    }

    pub(super) fn tac_refine(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.refine_core(stx, goals, false)
    }

    /// Lean's `evalSpecialize`: `specialize h a₁ … aₙ` puts `h a₁ … aₙ` in the place of the hypothesis `h`.  The
    /// term is elaborated with its holes as new goals (natural ones too); it is asserted under the name of `h`,
    /// introduced, and `h` is cleared when nothing depends on it.  The new goals come before the main one.
    fn tac_specialize(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let mark = self.m.num_mvars() as u32;
        let holes = std::mem::replace(&mut self.holes_as_synthetic_opaque, true);
        let assign = std::mem::replace(&mut self.m.cfg_mut().assign_synthetic_opaque, true);
        let result = self.tac_elab_ensuring(stx, None);
        self.m.cfg_mut().assign_synthetic_opaque = assign;
        self.holes_as_synthetic_opaque = holes;
        let e = result?;
        let parent = self.m.mdecl(g).user_name;
        let suffix = self.m.n("specialize");
        let new = self.collect_goal_holes(e, mark, parent, suffix, true)?;
        let e = self.m.instantiate_mvars(e);
        let mut body = e;
        while let E::Lam(_, _, b, _) = self.m.st_ref().get(body) {
            body = b;
        }
        let (head, _) = self.m.st_ref().app_args(body);
        let E::FVar(x) = self.m.st_ref().get(head) else {
            return err("`specialize` requires a term of the form `h x_1 .. x_n` where `h` appears in the local context");
        };
        let name = self.m.local_name(self.m.lctx(), x);
        let ty = self.m.infer(e)?;
        let ty = self.m.st().head_beta(ty);
        // `MVarId.replace`: the hypothesis stays where it was (or where its new type can stand).
        let (_, replaced) = self.replace_hyp(g, x, name, ty, e)?;
        let mut after = new;
        after.push(replaced);
        goals.splice(0..1, after);
        Ok(())
    }

    fn refine_core(&mut self, stx: &Syntax, goals: &mut Goals, allow_natural: bool) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let mark = self.m.num_mvars() as u32;
        let elab = if allow_natural {
            let holes = std::mem::replace(&mut self.holes_as_synthetic_opaque, true);
            let assign = std::mem::replace(&mut self.m.cfg_mut().assign_synthetic_opaque, true);
            let result = self.tac_elab_ensuring(stx, Some(target));
            self.m.cfg_mut().assign_synthetic_opaque = assign;
            self.holes_as_synthetic_opaque = holes;
            result
        } else {
            self.tac_elab_ensuring(stx, Some(target))
        };
        let val = elab?;
        let parent = self.m.mdecl(g).user_name;
        let suffix = self.m.n(if allow_natural { "refine'" } else { "refine" });
        let new = self.collect_goal_holes(val, mark, parent, suffix, allow_natural)?;
        let val = self.m.instantiate_mvars(val);
        if val == self.m.st().mvar(g) {
            goals.splice(1..1, new);
        } else {
            if self.mentions_mvar_raw(val, g) {
                let goal = self.m.st().mvar(g);
                return self.throw_msg(crate::md!["`refine` tactic failed, value", MsgData::indent_expr(val), "\ndepends on the main goal metavariable `", goal, "`"]);
            }
            self.m.assign(g, val);
            goals.splice(0..1, new);
        }
        Ok(())
    }

    pub(super) fn collect_goal_holes(&mut self, val: Expr, mark: u32, parent: Name, suffix: Name, allow_natural: bool) -> R<Goals> {
        let mut new = self.mvars_no_delayed(val);
        new.retain(|&m| m >= mark && !self.is_let_rec_aux_mvar(m));
        new.sort_unstable();
        if !allow_natural {
            let natural: Vec<_> = new.iter().copied().filter(|&m| self.m.mdecl(m).kind == MKind::Natural).collect();
            self.log_unassigned_and_abort(&natural)?;
        }
        self.tag_untagged_goals(parent, suffix, &new);
        Ok(new)
    }

    fn eval_calc(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let mut target = self.enter_goal(g);
        while let E::MData(_, body) = self.m.st_ref().get(target) { target = body; }
        let tag = self.m.mdecl(g).user_name;
        let suffix = self.n("calc");
        let mark = self.m.num_mvars() as u32;
        goals.remove(0);
        let res = self.with_tactic_info(stx, self.k.tactic_calc, goals, |me, goals| {
            let steps = me.calc_steps(stx)?;
            let val = me.run_term_elab(Postpone::No, |me| me.calc_tactic_value(&steps, target, tag))?;
            let holes = me.collect_goal_holes(val, mark, tag, suffix, false)?;
            goals.splice(0..0, holes);
            Ok(val)
        }).and_then(|val| {
            if self.m.checked_assign(g, val)? { return Ok(()); }
            let msg = crate::md!["attempting to close the goal using", MsgData::indent_expr(val),
                "\nthis is often due to an occurs-check failure"];
            self.throw_tactic_ex("calc", g, msg)
        });
        if res.is_err() { goals.insert(0, g); }
        res
    }

    /// Lean's `tagUntaggedGoals` numbers only the anonymous children of a multi-goal refinement.
    fn tag_untagged_goals(&mut self, parent: Name, suffix: Name, goals: &[u32]) {
        let anonymous = goals.iter().filter(|&&g| self.m.mdecl(g).user_name.is_anon()).count();
        let mut idx = 1;
        for &g in goals {
            if self.m.mdecl(g).user_name.is_anon() {
                let tag = if anonymous == 1 { parent } else {
                    let stem = self.append_index_after(suffix, idx);
                    super::hygiene::append_tag(&mut self.m.st().names, parent, stem)
                };
                self.m.set_mvar_user_name(g, tag);
                idx += 1;
            }
        }
    }

    /// Lean's `isLetRecAuxMVar`: `m`'s delayed-assignment root (`getDelayedMVarRoot`) is a pending let-rec's variable.
    fn is_let_rec_aux_mvar(&self, m: u32) -> bool {
        let mut m = m;
        while let Some(d) = self.m.delayed(m) {
            m = d.pending;
        }
        self.let_recs_to_lift.iter().flatten().any(|l| l.mvar == m)
    }

    /// Lean's `declValToWhereFinally` + `mkWhereFinallyView`: the tactic sequence of a `where ... finally` clause.
    fn decl_val_where_finally(&self, val: &Syntax) -> R<Option<Syntax>> {
        let wd_opt = if val.kind() == self.k.decl_val_simple {
            val.arg(3)
        } else if val.kind() == self.k.decl_val_eqns {
            val.arg(0).arg(2)
        } else if val.kind() == self.k.where_struct_inst {
            val.arg(2)
        } else {
            return Ok(None);
        };
        if wd_opt.nargs() == 0 {
            return Ok(None);
        }
        let wd = wd_opt.arg(0);
        if wd.nargs() <= 2 || wd.arg(2).nargs() == 0 {
            return Ok(None);
        }
        let wf = wd.arg(2).arg(0);
        if wf.nargs() > 2 && wf.arg(2).nargs() > 0 {
            return err("`where ... finally` does not currently support any named sub-sections `| sectionName => ...`");
        }
        Ok(Some(wf.arg(1)))
    }

    /// Lean's `fillHolesFromWhereFinally`: solve synthetic opaque holes in this definition and its local declarations using `where ... finally`.
    pub(super) fn fill_holes_from_where_finally(&mut self, name: Name, value: Expr, val: &Syntax) -> R<Expr> {
        let value = self.m.instantiate_mvars(value);
        let Some(tactic) = self.decl_val_where_finally(val)? else {
            return Ok(value);
        };
        let locals: Vec<_> = self.let_recs_to_lift.iter().rev().flatten()
            .filter(|l| l.parent_name == name).map(|l| l.val).collect();
        let mut goals = Vec::new();
        for e in locals.into_iter().chain([value]) {
            let e = self.m.instantiate_mvars(e);
            let mut hs: Vec<u32> = self.mvars_no_delayed(e).into_iter()
                .filter(|&m| self.m.mdecl(m).kind == MKind::SyntheticOpaque && !self.is_let_rec_aux_mvar(m))
                .collect();
            hs.sort_unstable();
            hs.dedup();
            for h in hs {
                if !goals.contains(&h) {
                    goals.push(h);
                }
            }
        }
        if goals.is_empty() {
            return Ok(value);
        }
        let was_exporting = self.module_file && self.exporting();
        let mut private_proofs = was_exporting;
        if was_exporting {
            for &g in &goals {
                let d = self.m.mdecl(g).clone();
                let saved = self.m.lctx();
                self.m.set_lctx(d.lctx);
                let ty = self.m.instantiate_mvars(d.ty);
                let p = self.m.is_prop(ty);
                self.m.set_lctx(saved);
                if !p? {
                    private_proofs = false;
                    break;
                }
            }
        }
        let goals_run: Vec<u32> = if private_proofs {
            let saved = self.m.lctx();
            let gs = goals.iter().map(|&g| {
                let d = self.m.mdecl(g).clone();
                self.m.set_lctx(d.lctx);
                let fresh = self.m.new_mvar_named(d.ty, d.kind, d.user_name);
                self.mvar_id(fresh)
            }).collect();
            self.m.set_lctx(saved);
            gs
        } else {
            goals.clone()
        };
        let outer_decl = std::mem::replace(&mut self.decl_name, name);
        let r = self.with_aux_name_base(name, |me| {
            if private_proofs {
                me.set_exporting(false);
            }
            let r = me.run_tactics_reporting(goals_run.clone(), &[&tactic]);
            if private_proofs {
                me.set_exporting(true);
            }
            r?;
            if private_proofs {
                for (&g, &g_run) in goals.iter().zip(&goals_run) {
                    let d = me.m.mdecl(g_run).clone();
                    let mve = me.m.st().mvar(g_run);
                    let e = me.m.instantiate_mvars(mve);
                    let e = if matches!(me.m.st_ref().get(e), E::FVar(_)) {
                        e
                    } else {
                        let saved = me.m.lctx();
                        me.m.set_lctx(d.lctx);
                        let r = me.abstract_proof_plain(e, name, true);
                        me.m.set_lctx(saved);
                        r?
                    };
                    me.m.assign(g, e);
                }
            }
            Ok(())
        });
        self.decl_name = outer_decl;
        r?;
        Ok(self.m.instantiate_mvars(value))
    }

    /// The number of arguments `ty` expects (binders after `whnf`), and whether its result has a
    /// metavariable head (`getExpectedNumArgsAux`).
    pub(super) fn expected_num_args(&mut self, ty: Expr) -> R<(usize, bool)> {
        if let Some(n) = self.binders_over_inductive(ty) {
            return Ok((n, false));
        }
        let saved = self.m.lctx();
        let old = self.m.transparency();
        self.m.set_transparency(T::Default);
        let r = self.m.forall_telescope_reducing(ty);
        self.m.set_transparency(old);
        self.m.set_lctx(saved);
        let (xs, body) = r?;
        let h = self.m.st_ref().app_fn(body);
        let mvar_head = matches!(self.m.st_ref().get(h), E::MVar(_));
        Ok((xs.len(), mvar_head))
    }

    /// The number of binders of `ty` when they end in an application of an inductive type: the telescope
    /// ends there, as such a term is its own weak head normal form.
    pub(super) fn binders_over_inductive(&mut self, ty: Expr) -> Option<usize> {
        let mut body = ty;
        let mut n = 0;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(body) {
            body = b;
            n += 1;
        }
        let h = self.m.st_ref().app_fn(body);
        let c = self.m.st_ref().const_name(h)?;
        matches!(self.m.const_kind(c), Some(crate::env::Kind::Induct { .. })).then_some(n)
    }

    /// `meta_telescope` of `ty` with its universe parameters `ps` replaced by `us` (`n` at most its binders),
    /// substituting both in one pass per domain.
    pub(super) fn meta_telescope_lparams(&mut self, ty: Expr, n: usize, ps: &[Name], us: &[crate::level::Level]) -> (Vec<Expr>, Vec<BI>, Expr) {
        let mut t = ty;
        let mut ms = Vec::new();
        let mut bis = Vec::new();
        let mut lists = Vec::new();
        while ms.len() < n {
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { break };
            let d = self.m.st().instantiate_rev_lparams_with(d, &ms, ps, us, &mut lists);
            let kind = if bi == BI::Inst { MKind::Synthetic } else { MKind::Natural };
            let mv = self.m.new_mvar_named(d, kind, x);
            ms.push(mv);
            bis.push(bi);
            t = b;
        }
        let t = self.m.st().instantiate_rev_lparams_with(t, &ms, ps, us, &mut lists);
        (ms, bis, t)
    }

    /// `forallMetaTelescopeReducing ty n`: natural metavariables for the first `n` binders.
    pub(super) fn meta_telescope(&mut self, ty: Expr, n: usize) -> R<(Vec<Expr>, Vec<BI>, Expr)> {
        let mut t = ty;
        let mut ms = Vec::new();
        let mut bis = Vec::new();
        // The binders of `t` refer to `ms[start..]`, substituted into each domain and, when reducing, the body.
        let mut start = 0;
        while ms.len() < n {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                t = self.m.st().instantiate_rev(t, &ms[start..]);
                start = ms.len();
                let reduced = self.m.whnf(t)?;
                if !matches!(self.m.st_ref().get(reduced), E::Pi(..)) { break; }
                t = reduced;
            }
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { unreachable!() };
            let d = self.m.st().instantiate_rev(d, &ms[start..]);
            let kind = if bi == BI::Inst { MKind::Synthetic } else { MKind::Natural };
            let mv = self.m.new_mvar_named(d, kind, x);
            ms.push(mv);
            bis.push(bi);
            t = b;
        }
        let t = self.m.st().instantiate_rev(t, &ms[start..]);
        Ok((ms, bis, t))
    }

    /// Lean's `MVarId.apply`: the goal is `e` applied to new metavariables, as many as make its
    /// type unify with the target; the unassigned ones are the new goals, non-dependent first.
    pub(super) fn apply_core(&mut self, g: u32, e: Expr) -> R<Goals> {
        self.apply_core_cfg(g, e, ApplyConfig::default(), crate::meta::ApplySubject::Term)
    }

    /// `approxDefEq`: `isDefEq` with the first-order, context and quasi-pattern approximations.
    pub(in crate::elab) fn approx_def_eq(&mut self, a: Expr, b: Expr) -> R<bool> {
        let old = *self.m.cfg_mut();
        let cfg = self.m.cfg_mut();
        (cfg.fo_approx, cfg.ctx_approx, cfg.quasi_pattern_approx) = (true, true, true);
        let r = self.m.is_def_eq(a, b);
        *self.m.cfg_mut() = old;
        r
    }

    /// `MVarId.applyN`: `e` applied to exactly `n` new metavariables, its type then unified with the goal `g`'s target
    /// under the requested approximation policy. Return every argument metavariable, including assigned ones.
    pub(in crate::elab) fn apply_n(&mut self, g: u32, e: Expr, n: usize, approx: bool) -> R<Goals> {
        self.with_apply_goal(g, |me, target| {
            let ety = me.m.infer(e)?;
            let (ms, _, t) = me.meta_telescope(ety, n)?;
            if ms.len() != n {
                let text = format!("Applied type takes fewer than {n} arguments");
                return Err(me.tactic_error(crate::meta::LeanThrow::ApplyArity(n), vec![t], text));
            }
            if !me.is_def_eq_apply(t, target, approx) {
                let text = format!("Type mismatch after applying {n} arguments");
                return Err(me.tactic_error(crate::meta::LeanThrow::ApplyNMismatch(n), vec![target, t], text));
            }
            let v = me.m.st().beta(e, &ms);
            me.m.assign(g, v);
            Ok(ms.iter().map(|&m| me.mvar_id(m)).collect())
        })
    }

    fn is_def_eq_apply(&mut self, a: Expr, b: Expr, approx: bool) -> bool {
        if approx { self.approx_def_eq(a, b) } else { self.m.is_def_eq(a, b) }.unwrap_or(false)
    }

    fn with_apply_goal(&mut self, g: u32, f: impl FnOnce(&mut Self, Expr) -> R<Goals>) -> R<Goals> {
        let outer = self.m.lctx();
        let decl = self.m.mdecl(g);
        let (ctx, target) = (decl.lctx, decl.ty);
        self.m.set_lctx(ctx);
        let result = if self.m.is_assigned(g) {
            let goal = self.m.st().mvar(g);
            Err(self.tactic_error(crate::meta::LeanThrow::ApplyAssigned, vec![goal], "the goal has already been assigned".into()))
        } else {
            f(self, target)
        };
        self.m.set_lctx(outer);
        result
    }

    pub(super) fn apply_core_cfg(&mut self, g: u32, e: Expr, cfg: ApplyConfig, subject: crate::meta::ApplySubject) -> R<Goals> {
        self.with_apply_goal(g, |me, target| me.apply_in_context(g, e, target, cfg, subject))
    }

    fn apply_in_context(&mut self, g: u32, e: Expr, target: Expr, cfg: ApplyConfig, subject: crate::meta::ApplySubject) -> R<Goals> {
        let ety = self.m.infer(e)?;
        let (num, mvar_head) = self.expected_num_args(ety)?;
        let start = if mvar_head {
            num
        } else {
            let (tnum, _) = self.expected_num_args(target)?;
            num.saturating_sub(tnum)
        };
        let mut found = None;
        for i in start..=num {
            let s = self.m.save();
            let (ms, bis, t) = self.meta_telescope(ety, i)?;
            if self.is_def_eq_apply(t, target, cfg.approx) {
                found = Some((ms, bis));
                break;
            }
            self.m.restore(s);
        }
        let Some((ms, bis)) = found else {
            let conclusion = if start == 0 { ety } else { self.meta_telescope(ety, start)?.2 };
            let goal = self.m.st().mvar(g);
            let diagnostic = crate::meta::LeanThrow::ApplyUnification { subject, conclusion: start != 0 };
            let text = "apply: could not unify the conclusion with the target".into();
            return Err(self.tactic_error(diagnostic, vec![goal, e, ety, conclusion, target], text));
        };
        self.synth_app_instances(&ms, &bis, cfg.synth_assigned_instances, cfg.allow_synth_failures, |me| {
            let goal = me.m.st().mvar(g);
            me.tactic_error(crate::meta::LeanThrow::ApplyAssignInstance, vec![goal], "apply: failed to assign synthesized instance".into())
        })?;
        let e = self.m.instantiate_mvars(e);
        let v = self.m.st().apps(e, &ms);
        self.m.assign(g, v);
        let unassigned: Vec<_> = ms.into_iter().filter(|&m| !self.m.is_assigned(self.mvar_id(m))).collect();
        self.append_parent_tag(g, &unassigned, &bis);
        let mut goals = self.reorder_apply_goals(&unassigned, cfg.new_goals);
        for other in self.mvars_no_delayed(e) {
            if !goals.contains(&other) { goals.push(other); }
        }
        for &goal in &goals {
            let d = self.m.mdecl(goal).clone();
            let ty = self.m.st().head_beta(d.ty);
            if d.ty != ty {
                self.m.redeclare_mvar(goal, ty, d.lctx, d.kind, d.depth, d.user_name);
            }
        }
        Ok(goals)
    }

    fn tactic_error(&mut self, lean: crate::meta::LeanThrow, args: Vec<Expr>, text: String) -> Ex {
        Ex::error(self.structured_message(text, crate::meta::Msg::Throw { lean, args }))
    }

    /// Classify direct occurrences in the declared types. Each partition retains telescope order.
    fn reorder_apply_goals(&self, ms: &[Expr], order: ApplyNewGoals) -> Goals {
        let mut goals: Goals = ms.iter().map(|&m| self.mvar_id(m)).collect();
        if order == ApplyNewGoals::All || goals.len() < 2 { return goals; }
        let mut deps = rustc_hash::FxHashSet::default();
        for &g in &goals {
            let ty = self.m.mdecl(g).ty;
            deps.extend(self.m.st_ref().expr_mvars([ty]).into_iter().filter(|&m| m != g));
        }
        let dependent: Goals = if order == ApplyNewGoals::NonDependentFirst {
            goals.iter().copied().filter(|g| deps.contains(g)).collect()
        } else { Vec::new() };
        goals.retain(|g| !deps.contains(g));
        goals.extend(dependent);
        goals
    }

    /// Lean's `findMVar?`: whether `e` itself, not what its metavariables are assigned, mentions `m`.
    fn mentions_mvar_raw(&self, e: Expr, m: u32) -> bool {
        let st = self.m.st_ref();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !st.has_mvar(e) || !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::MVar(x) if x == m => return true,
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, a) | E::MData(_, a) => todo.push(a),
                _ => {}
            }
        }
        false
    }

    /// Lean's `appendParentTag`: a single new goal takes the goal's tag; with several, each unassigned one that is
    /// not an instance has its own tag appended to the goal's, unless that is anonymous.
    pub(super) fn append_parent_tag(&mut self, g: u32, ms: &[Expr], bis: &[BI]) {
        let parent = self.m.mdecl(g).user_name;
        if ms.len() == 1 {
            let m = self.mvar_id(ms[0]);
            self.m.set_mvar_user_name(m, parent);
            return;
        }
        if parent == Name::ANON {
            return;
        }
        for (&mv, &bi) in ms.iter().zip(bis) {
            let m = self.mvar_id(mv);
            if self.m.is_assigned(m) || bi == BI::Inst {
                continue;
            }
            let cur = self.m.mdecl(m).user_name;
            let tag = super::hygiene::append_tag(&mut self.m.st().names, parent, cur);
            self.m.set_mvar_user_name(m, tag);
        }
    }

    /// `synthAppInstances`: retry failures when a later instance can determine their inputs
    /// through its output parameters.
    pub(super) fn synth_app_instances(&mut self, ms: &[Expr], bis: &[BI], synth_assigned: bool, allow_failures: bool, assignment_error: impl Fn(&mut Self) -> Ex) -> R<()> {
        let mut todo: Vec<Expr> = ms.iter().zip(bis).filter_map(|(&mv, &bi)| {
            (bi == BI::Inst && (synth_assigned || !self.m.is_assigned(self.mvar_id(mv)))).then_some(mv)
        }).collect();
        while !todo.is_empty() {
            let mut failure = None;
            let mut progress_after_failure = false;
            let mut postponed = Vec::new();
            for mv in todo {
                let ty = self.m.infer(mv)?;
                let result = match self.m.synth_instance(ty).or_else(|ex| if ex.is_stuck() { Ok(None) } else { Err(ex) }) {
                    Ok(Some(value)) => Ok(value),
                    Ok(None) => Err(self.tactic_error(crate::meta::LeanThrow::FailedToSynthesize,
                        vec![ty], "failed to synthesize an instance".into())),
                    Err(ex) => Err(ex),
                };
                match result {
                    Ok(v) => {
                        if !postponed.is_empty() {
                            progress_after_failure = true;
                        }
                        if !self.m.is_def_eq(mv, v)? && !allow_failures {
                            return Err(assignment_error(self));
                        }
                    }
                    Err(ex) => {
                        failure = Some(ex);
                        postponed.push(mv);
                    }
                }
            }
            if let Some(ex) = failure {
                if !progress_after_failure {
                    return if allow_failures { Ok(()) } else { Err(ex) };
                }
            }
            todo = postponed;
        }
        Ok(())
    }

    /// `elabTermForApply`: an identifier as it resolves (`resolveId?`), otherwise the term without
    /// expected type, its instances free to wait for a later unification (`mayPostpone`).
    pub(super) fn elab_term_for_apply(&mut self, stx: &Syntax, postpone: Postpone) -> R<Expr> {
        let resolved = match stx.ident_name() {
            Some(n) => match self.resolve_name(n, stx.pre(), &[]) {
                Ok(mut cs) if cs.len() == 1 && cs[0].1.is_empty() => Some(cs.remove(0).0),
                _ => None,
            },
            None => None,
        };
        let e = match resolved {
            Some(e) => {
                self.add_term_info(stx, e, None, None, super::info_tree::Elaborator::Anonymous, false);
                self.check_term_deprecation(stx, e, None, true)?;
                e
            }
            None => return self.elab_tactic_term(stx, None, postpone),
        };
        Ok(self.m.instantiate_mvars(e))
    }

    fn tac_apply(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let mut e = self.elab_term_for_apply(stx, Postpone::Yes)?;
        if matches!(self.m.st_ref().get(e), E::MVar(_)) {
            self.synthesize(Postpone::No)?;
            e = self.m.instantiate_mvars(e);
        }
        let new = self.apply_core_cfg(g, e, ApplyConfig::default(), crate::meta::ApplySubject::Expression)?;
        self.synthesize(Postpone::No)?;
        goals.splice(0..1, new);
        Ok(())
    }

    /// `apply c` for a constant `c`.
    pub(super) fn apply_const_pub(&mut self, c: Name, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let e = self.mk_const(c, &[])?;
        let new = self.apply_core_cfg(g, e, ApplyConfig::default(), crate::meta::ApplySubject::Constant)?;
        self.synthesize(Postpone::No)?;
        goals.splice(0..1, new);
        Ok(())
    }

    /// `intro x y …`: one binder per name (none or `_` makes an inaccessible name).
    /// Lean's `evalIntro`: `intro` alone introduces one anonymous binder, else each argument in turn.
    pub(super) fn tac_intro(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let args = stx.arg(1);
        if args.args().is_empty() {
            let underscore = self.m.n("_");
            return self.intro_step(stx, underscore, None, goals);
        }
        for (index, arg) in args.args().iter().enumerate() {
            let span = if index == 0 { Syntax::node(self.k.null, vec![stx.arg(0), arg.clone()]) } else { arg.clone() };
            self.with_tactic_info(&span, self.k.tactic_intro, goals, |me, gs| me.with_ref(arg, |me| me.intro_arg(arg, gs)))?;
        }
        Ok(())
    }

    /// Lean's `evalIntro.evalArg`/`introStep`: an identifier or `_`, optionally type-ascribed as
    /// `(h : T)`, the type definitionally equal to the binder's, which the hypothesis then takes;
    /// `rfl` substitutes the introduced equation; any other term a pattern.
    fn intro_arg(&mut self, t: &Syntax, goals: &mut Goals) -> R<()> {
        let (h, ty) = if t.kind() == self.k.type_ascription { (t.arg(1), t.arg(3).args().first().cloned()) } else { (t.clone(), None) };
        let underscore = self.m.n("_");
        let name = match h.ident_name() {
            Some(n) => n,
            None if h.kind() == self.k.hole => underscore,
            None => return self.intro_pattern(t, goals),
        };
        self.intro_step(&h, name, ty.as_ref(), goals)
    }

    fn intro_step(&mut self, reference: &Syntax, name: Name, ty: Option<&Syntax>, goals: &mut Goals) -> R<()> {
        let underscore = self.m.n("_");
        let subst = name == self.m.n("rfl");
        let g = self.main_goal(goals)?;
        let (xs, mut ng) = self.intro_n(g, 1, &[if subst { underscore } else { name }], false, false)?;
        goals[0] = ng;
        let mut x = xs[0];
        self.enter_goal(ng);
        if let Some(ty) = ty {
            let first_mvar = self.m.num_mvars() as u32;
            let original = self.m.fdecl(x).ty;
            let annotated = self.run_term_elab(Postpone::No, |me| {
                me.enter_goal(g);
                let annotated = me.elab_type(ty);
                me.enter_goal(ng);
                let annotated = annotated?;
                me.synthesize(Postpone::Yes)?;
                me.is_def_eq_guarded(annotated, original);
                Ok(annotated)
            })?;
            if !self.is_def_eq_guarded(annotated, original) {
                let fvar = self.m.st().fvar(x);
                let text = "Type mismatch in the hypothesis annotation".into();
                let msg = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::IntroAnnotation, args: vec![fvar, original, annotated] };
                return Err(Ex::error(self.structured_message(text, msg)));
            }
            let annotated = self.m.instantiate_mvars(annotated);
            let mut holes = self.m.get_mvars(annotated);
            holes.retain(|&m| m >= first_mvar);
            self.log_unassigned_and_abort(&holes)?;
            let (mapping, replaced) = self.replace_local_defeq(ng, x, annotated)?;
            if let Some(&var) = mapping.get(&x) {
                x = self.m.fvar_id(var);
            }
            ng = replaced;
            goals[0] = ng;
            self.enter_goal(ng);
        }
        let fvar = self.m.st().fvar(x);
        if subst {
            let empty = self.m.st().kv(&[]);
            let wrapped = self.m.st().mdata(empty, fvar);
            self.add_term_info(reference, wrapped, None, None, super::info_tree::Elaborator::Anonymous, false);
            ng = self.subst_eq(ng, x, Default::default())?.1;
        } else {
            self.add_local_var_info(reference, fvar);
        }
        goals[0] = ng;
        Ok(())
    }

    /// `evalArg`'s pattern case: `intro h; match @h with | t => ?_; try clear h`, `h` a fresh hygienic name, the
    /// tactic `match` as `refine no_implicit_lambda% (match …)` (`evalMatch`).
    fn intro_pattern(&mut self, t: &Syntax, goals: &mut Goals) -> R<()> {
        let name = self.macro_scoped("h");
        let h = Syntax::with_info(crate::syntax::Node::Ident(name, vec![]), t.synth_info());
        let intro = self.ds_tac_intro(h.clone());
        let discr = Syntax::node(self.k.explicit, vec![Syntax::atom("@"), h.clone()]);
        let hole = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), Syntax::node(self.k.hole, vec![Syntax::atom("_")])]);
        let m = self.mk_match_one(discr, t.clone(), hole);
        let m = Syntax::node(self.k.tactic_match, m.args().to_vec());
        let clear = Syntax::node(self.k.tactic_clear, vec![Syntax::atom("clear"), Syntax::node(self.k.null, vec![h])]);
        let clear = Syntax::node(self.k.tactic_try, vec![Syntax::atom("try"), clear]);
        let tactic = self.ds_tactic_seq(vec![intro, m, clear]);
        self.eval_tactic(&tactic, goals)
    }

    /// `expandMatchAltsIntoMatchTactic` introduces each discriminant before matching all of them.
    fn tac_intro_match(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let alts = stx.arg(1);
        let patterns = alts.arg(0).arg(0).arg(1).arg(0);
        let mut intros = Vec::new();
        let mut discrs = Vec::new();
        for _ in patterns.args().iter().step_by(2) {
            let x = Syntax::ident(self.macro_scoped("x"));
            intros.push(self.ds_tac_intro(x.clone()));
            let d = Syntax::node(self.k.explicit, vec![Syntax::atom("@"), x]);
            if !discrs.is_empty() { discrs.push(Syntax::atom(",")); }
            discrs.push(Syntax::node(self.k.match_discr, vec![Syntax::node(self.k.null, vec![]), d]));
        }
        let empty = Syntax::node(self.k.null, vec![]);
        intros.push(Syntax::node(self.k.tactic_match, vec![Syntax::atom("match"), empty.clone(), empty,
            Syntax::node(self.k.null, discrs), Syntax::atom("with"), alts]));
        let expanded = self.ds_tactic_seq(intros);
        self.with_macro_expansion_info(stx, &expanded, |me| me.eval_tactic(&expanded, goals))
    }

    /// Lean's `MVarId.intro`: the goal becomes `fun x => ?g'` (or `let`).
    pub(super) fn intro1(&mut self, g: u32, name: Option<Name>) -> R<u32> {
        Ok(self.intro_n(g, 1, name.as_slice(), false, false)?.1)
    }

    /// Lean's `getDoHaveVars` for a `have` declaration: its name (`this` without one), or the
    /// variables of its pattern.
    fn have_decl_vars(&mut self, decl: &Syntax) -> Vec<Name> {
        let d = decl.arg(0);
        let pat = self.m.n("Lean.Parser.Term.letPatDecl");
        let hpat = self.m.n("Lean.Parser.Term.havePatDecl");
        if d.kind() == pat || d.kind() == hpat {
            let mut out = Vec::new();
            let mut stack = vec![d.arg(0)];
            while let Some(s) = stack.pop() {
                match s.ident_name() {
                    Some(n) => out.push(n),
                    None => stack.extend(s.args().iter().cloned()),
                }
            }
            return out;
        }
        // `getLetIdVars` of the declaration's `letId`: its identifier, none for `_`, `this` for a hygiene-info one.
        let id = d.arg(0);
        let id = if id.kind() == self.k.let_id { id.arg(0) } else { id };
        if id.kind() == self.k.hygiene_info {
            // `HygieneInfo.mkIdent`: `this` with the hygiene info's macro scopes.
            let this = self.m.n("this");
            let Some(n) = id.arg(0).ident_name() else { return vec![this] };
            let (_, scopes) = self.split_macro_scopes(n);
            return vec![self.review(this, scopes)];
        }
        id.ident_name().into_iter().collect()
    }

    /// The given name, or an inaccessible one for none or `_` (Lean's `mkAuxNameImp`).
    pub(super) fn intro_name(&mut self, given: Option<Name>, binder: Name) -> Name {
        let underscore = self.m.n("_");
        match given {
            Some(n) if n != underscore => n,
            _ => self.inaccessible(binder),
        }
    }

    /// Run the `rfl` syntax with the macro alternatives registered in the current environment.
    pub(super) fn tac_rfl(&mut self, goals: &mut Goals) -> R<()> {
        let stx = Syntax::node(self.k.tactic_rfl, vec![Syntax::atom("rfl")]);
        self.eval_tactic(&stx, goals)
    }

    /// Lean's `MVarId.refl`, in the goal's local context.
    pub(in crate::elab) fn mvar_refl(&mut self, g: u32) -> R<()> {
        use crate::meta::LeanThrow;
        let outer = self.m.lctx();
        let decl = self.m.mdecl(g);
        let (ctx, target) = (decl.lctx, decl.ty);
        self.m.set_lctx(ctx);
        let result = (|| {
            let goal = self.m.st().mvar(g);
            if self.m.is_assigned(g) {
                return Err(self.tactic_error(LeanThrow::ReflAssigned, vec![goal], "rfl: goal already assigned".into()));
            }
            let target = self.m.whnf(target)?;
            let target = self.m.instantiate_mvars(target);
            let (head, args) = self.m.st_ref().app_args(target);
            if let E::Const(name, levels) = self.m.st_ref().get(head)
                && name == self.m.k().eq && let [ty, lhs, rhs] = args[..]
            {
                let lhs = self.m.instantiate_mvars(lhs);
                let rhs = self.m.instantiate_mvars(rhs);
                if !self.m.is_def_eq(lhs, rhs)? {
                    return Err(self.tactic_error(LeanThrow::ReflEqualityMismatch, vec![goal, lhs, rhs],
                        "rfl: the sides are not definitionally equal".into()));
                }
                let refl = self.m.n("Eq.refl");
                let proof = self.m.st().cnst_l(refl, levels);
                let proof = self.m.st().apps(proof, &[ty, lhs]);
                self.m.assign(g, proof);
                return Ok(());
            }
            Err(self.tactic_error(LeanThrow::ReflExpectedEquality, vec![goal, target], "rfl: equality expected".into()))
        })();
        self.m.set_lctx(outer);
        result
    }

    pub(super) fn tac_eq_refl(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let old = self.m.cfg_mut().assign_synthetic_opaque;
        self.m.cfg_mut().assign_synthetic_opaque = true;
        let result = self.mvar_refl(g);
        self.m.cfg_mut().assign_synthetic_opaque = old;
        result?;
        goals.remove(0);
        Ok(())
    }

    /// Apply a reflexivity lemma and require it to discharge all of its premises.
    fn finish_refl_lemma(&mut self, g: u32, lemma: Name, heq: bool) -> R<()> {
        let proof = self.const_fresh(lemma);
        let remaining = self.apply_core_cfg(g, proof, ApplyConfig::default(), crate::meta::ApplySubject::Constant)?;
        if remaining.is_empty() { return Ok(()); }
        let mut args = vec![self.m.st().mvar(g)];
        args.extend(remaining.into_iter().map(|m| self.m.st().mvar(m)));
        Err(self.tactic_error(crate::meta::LeanThrow::RflUnsolved { heq }, args, "unsolved goals".into()))
    }

    /// Lean's `MVarId.applyRfl` searches the scoped extension in its discrimination-tree order.
    pub(super) fn tac_apply_rfl(&mut self, goals: &mut Goals) -> R<()> {
        use crate::meta::LeanThrow;
        let g = self.main_goal(goals)?;
        let outer = self.m.lctx();
        let target = self.enter_goal(g);
        let result = (|| {
            let t = self.m.whnf_r(target)?;
            let goal = self.m.st().mvar(g);
            let binary = match self.m.st_ref().get(t) {
                E::App(f, rhs) => match self.m.st_ref().get(f) {
                    E::App(rel, lhs) => Some((f, rel, lhs, rhs)),
                    _ => None,
                },
                _ => None,
            };
            let Some((f, rel, lhs, rhs)) = binary else {
                return Err(self.tactic_error(LeanThrow::RflExpectedRelation, vec![goal], "rfl: expected a binary relation".into()));
            };
            let heq = self.m.n("HEq");
            if self.match_app(t, heq, 4).is_some() {
                let lemma = self.m.n("HEq.refl");
                return self.finish_refl_lemma(g, lemma, true);
            }
            if !self.approx_def_eq(lhs, rhs).unwrap_or(false) {
                return Err(self.tactic_error(LeanThrow::RflMismatch, vec![goal, lhs, rhs],
                    "rfl: the two sides are not definitionally equal".into()));
            }
            if let E::App(head, ty) = self.m.st_ref().get(rel)
                && let E::Const(name, levels) = self.m.st_ref().get(head)
                && name == self.m.k().eq
            {
                let refl = self.m.n("Eq.refl");
                let proof = self.m.st().cnst_l(refl, levels);
                let proof = self.m.st().apps(proof, &[ty, lhs]);
                self.m.assign(g, proof);
                return Ok(());
            }
            let ty = self.m.st().app(f, lhs);
            let d = self.m.mdecl(g).clone();
            self.m.redeclare_mvar(g, ty, d.lctx, d.kind, d.depth, d.user_name);
            let base = self.save_elab();
            let mut first = None;
            for lemma in self.matching_refl_lemmas(rel)? {
                match self.finish_refl_lemma(g, lemma, false) {
                    Ok(()) => return Ok(()),
                    Err(ex) if ex.is_runtime() => return Err(ex),
                    Err(ex) if first.is_none() => first = Some((self.elab_branch(&base), ex)),
                    Err(_) => {}
                }
                self.restore_elab(&base);
            }
            if let Some((state, ex)) = first {
                self.goto_elab(&base, &state);
                return Err(ex);
            }
            Err(self.tactic_error(LeanThrow::RflNoLemma, vec![goal, rel], "rfl: no reflexivity lemma for relation".into()))
        })();
        self.m.set_lctx(outer);
        result?;
        goals.remove(0);
        Ok(())
    }

    /// Lean's `evalConstructorCore`: report ambiguity unless the user requests the first match.
    fn tac_constructor(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let first = self.constructor_first(&stx.arg(1), goals)?;
        let g = self.main_goal(goals)?;
        let decl = self.m.mdecl(g);
        let (lctx, t) = (decl.lctx, decl.ty);
        self.m.set_lctx(lctx);
        let t = self.m.whnf(t)?;
        let t = self.m.instantiate_mvars(t);
        let f = self.m.st_ref().app_fn(t);
        let not_inductive = "target is not an inductive datatype";
        let E::Const(ind, us) = self.m.st_ref().get(f) else {
            return self.throw_tactic_ex("constructor", g, not_inductive.into());
        };
        let Some(crate::env::Kind::Induct { ctors, .. }) = self.m.const_kind(ind).cloned() else {
            return self.throw_tactic_ex("constructor", g, not_inductive.into());
        };

        // `constructorCore` probes each application without retaining its assignments, then applies the first match.
        let initial = self.save_elab();
        let mut matching = Vec::new();
        for c in ctors {
            let e = self.m.st().cnst_l(c, us);
            let applies = match self.discarding(|me| me.apply_core(g, e)) {
                Ok(_) => true,
                Err(ex) if ex.is_runtime() => return Err(ex),
                Err(_) => false,
            };
            self.restore_elab(&initial);
            if applies {
                matching.push(c);
                if first {
                    break;
                }
            }
        }
        let Some((&selected, others)) = matching.split_first() else {
            return self.throw_tactic_ex("constructor", g, "no applicable constructor found".into());
        };
        let e = self.m.st().cnst_l(selected, us);
        let new = self.apply_core(g, e)?;
        if !others.is_empty() {
            let alternatives = MsgData::and_list(others.iter().map(|&c| crate::md!["`", MsgData::ConstName(c), "`"]).collect());
            let matches = if others.len() == 1 { "matches" } else { "match" };
            let message = self.msg(crate::md![
                "Tactic `constructor` applied constructor `", MsgData::ConstName(selected), "`, but ",
                alternatives, " also ", matches, " the goal.",
            ]);
            let suggestion = crate::meta::HintSuggestion::at_reference("constructor!").without_diff();
            let message = self.with_message_hint(message, stx.arg(0),
                "Use `constructor!` to apply the first matching constructor without this warning:".into(), vec![suggestion]);
            self.log_at(stx, super::log::Severity::Warning, message)?;
        }
        self.synthesize(Postpone::No)?;
        goals.splice(0..1, new);
        Ok(())
    }

    /// Validate the replacement in the focused initial state, then log the warning in the current state.
    /// Lean's `TryThis.isValidTactic` retains elaboration info even from an unsuccessful replay.
    pub(super) fn log_unnecessary_tactic(&mut self, initial: &super::app::ElabSaved<C>, g: u32, stx: &Syntax,
        replacement: Syntax, option: &str, original: &str, shorter: &str) -> R<()> {
        let valid = self.with_saved_tactic_state(initial, |el| {
            let sorry = std::mem::replace(&mut el.err_to_sorry, false);
            let result = el.without_recover(|el| el.eval_tactic(&replacement, &mut vec![g]));
            el.err_to_sorry = sorry;
            result.is_ok()
        });
        let mut msg = crate::meta::ErrMsg::from(format!("`{shorter}` already closes the goal"));
        if valid {
            let suggestion = crate::meta::HintSuggestion::syntax(self.m.n("tactic"), replacement).without_diff();
            msg = self.with_message_hint(msg, stx.clone(), format!("Use `{shorter}` instead of `{original}`:").into(), vec![suggestion]);
        }
        let option = self.m.n(option);
        self.log_lint(option, stx, msg)
    }

    /// `Tactic.focus`: run on the first unsolved goal, keeping its remaining goals before the siblings.
    fn focus_goal<A>(&mut self, goals: &mut Goals, f: impl FnOnce(&mut Self, &mut Goals) -> R<A>) -> R<A> {
        self.prune(goals);
        if goals.is_empty() { return err("No goals to be solved"); }
        let rest = goals.split_off(1);
        let result = f(self, goals)?;
        self.prune(goals);
        goals.extend(rest);
        Ok(result)
    }

    fn tac_rwa(&mut self, stx: &Syntax, at: bool, goals: &mut Goals) -> R<()> {
        self.focus_goal(goals, |me, gs| me.eval_rwa_core(stx, at, gs))
    }

    /// `Lean.Elab.Tactic.evalRwaCore`: rewrite, close the rewritten goal, then try reflexivity and
    /// assumption on each remaining side goal. Only a reflexivity proof without side goals triggers a hint.
    fn eval_rwa_core(&mut self, stx: &Syntax, at: bool, goals: &mut Goals) -> R<()> {
        let initial = self.save_elab();
        let g = goals[0];
        let empty = Syntax::node(self.k.null, vec![]);
        let cfg = Syntax::node(self.k.opt_config, vec![empty.clone()]);
        let rules = stx.arg(1);
        let hypothesis = if at {
            self.enter_goal(g);
            let mut hyp = self.location_fvar(&stx.arg(3))?;
            self.with_rw_rules(stx, &rules, goals, |me, rule, symm, gs| {
                hyp = me.rewrite_hyp(rule, symm, hyp, &RewriteConfig::default(), gs)?;
                Ok(())
            })?;
            Some(hyp)
        } else {
            let rewrite = Syntax::node(self.k.tactic_rewrite, vec![Syntax::atom("rewrite"), cfg.clone(), rules.clone(), empty.clone()]);
            self.eval_tactic(&rewrite, goals)?;
            None
        };
        let rfl = Syntax::node(self.k.tactic_rfl, vec![Syntax::atom("rfl")]);
        let rfl = Syntax::node(self.k.tactic_with_reducible, vec![Syntax::atom("with_reducible"), rfl]);
        let assumption = Syntax::node(self.k.tactic_assumption, vec![Syntax::atom("assumption")]);
        let try_tactic = |me: &mut Self, stx: &Syntax, gs: &mut Goals| {
            me.backtracking(gs, |me, gs| me.without_recover(|me| me.eval_tactic(stx, gs)))
        };
        let closed_by_rfl = self.focus_goal(goals, |me, gs| {
            if try_tactic(me, &rfl, gs)?.is_ok() { return Ok(true); }
            if let Some(hyp) = hypothesis {
                let g = me.main_goal(gs)?;
                let target = me.enter_goal(g);
                let x = me.m.st().fvar(hyp);
                let xt = me.m.infer(x)?;
                let old = std::mem::replace(&mut me.m.cfg_mut().assign_synthetic_opaque, true);
                let compatible = me.m.is_def_eq(xt, target);
                me.m.cfg_mut().assign_synthetic_opaque = old;
                if !compatible? {
                    return Err(me.rewrite_error(crate::meta::LeanThrow::RwaTypeMismatch, vec![x, xt, target],
                        "Type mismatch in the rewritten hypothesis".into()));
                }
                if !me.m.checked_assign(g, x)? {
                    return me.throw_tactic_ex("rwa", g, crate::md![
                        "attempting to close the goal using", MsgData::indent_expr(x),
                        "\nthis is often due to an occurs-check failure",
                    ]);
                }
                gs.remove(0);
            } else {
                me.eval_tactic(&assumption, gs)?;
            }
            Ok(false)
        })?;
        self.prune(goals);
        let option = "linter.unnecessaryRwa";
        if closed_by_rfl && goals.is_empty() && self.default_on_linter_enabled(option)? {
            let loc = if at {
                let terms = Syntax::node(self.k.null, vec![stx.arg(3)]);
                let hyp = Syntax::node(self.m.n("Lean.Parser.Tactic.locationHyp"), vec![terms]);
                let loc = Syntax::node(self.m.n("Lean.Parser.Tactic.location"), vec![stx.arg(2), hyp]);
                Syntax::node(self.k.null, vec![loc])
            } else { empty };
            let rw = Syntax::node(self.k.tactic_rw, vec![Syntax::atom("rw"), cfg, rules, loc]);
            self.log_unnecessary_tactic(&initial, g, stx, rw, option, "rwa", "rw")?;
        }
        let mut remaining = Vec::new();
        for g in std::mem::take(goals) {
            if self.m.is_assigned(g) { continue; }
            let mut one = vec![g];
            if try_tactic(self, &rfl, &mut one)?.is_err() {
                let _ = try_tactic(self, &assumption, &mut one)?;
            }
            remaining.extend(one);
        }
        *goals = remaining;
        Ok(())
    }

    /// `get_elem_tactic`: `first | done | assumption | get_elem_tactic_extensible | fail`.
    fn tac_get_elem(&mut self, goals: &mut Goals) -> R<()> {
        self.prune(goals);
        if goals.is_empty() || self.backtracking(goals, |me, gs| me.tac_assumption(gs))?.is_ok() {
            return Ok(());
        }
        if self.backtracking(goals, |me, gs| me.get_elem_extensible(gs))?.is_ok() {
            return Ok(());
        }
        self.throw_msg(crate::md![
            "failed to prove index is valid, possible solutions:\n  - Use `have`-expressions to prove the index is valid\n  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid\n  - Use `a[i]?` notation instead, result is an `Option` type\n  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid\n",
            MsgData::goals(goals),
        ])
    }

    /// `get_elem_tactic_extensible`: the polymorphic range extension when imported, then the Fin rule,
    /// `trivial`, `simp +arith; done`, and `omega`; the file's own `macro_rules` for it first, as its newest
    /// alternatives (the syntax evaluated with all of them).
    fn get_elem_extensible(&mut self, goals: &mut Goals) -> R<()> {
        let ext = self.k.tactic_get_elem_extensible;
        if !self.module_macros_for(ext).is_empty() {
            let stx = Syntax::node(ext, vec![Syntax::atom("get_elem_tactic_extensible")]);
            return self.eval_tactic(&stx, goals);
        }
        let range = self.m.n("Init.Data.Range.Polymorphic.GetElemTactic");
        // Each alternative records the macro it is, declared in the module named, as it starts (`expandEval`).
        if self.m.visible_module_named(range) && self.backtracking(goals, |me, gs| {
            me.record_macro_alternative(ext, "Init.Data.Range.Polymorphic.GetElemTactic")?;
            me.get_elem_range(gs)
        })?.is_ok() {
            return Ok(());
        }
        // `apply lemma ‹_› (by second)` (`apply lemma; assumption; second`): the membership helpers of
        // `Init.Data.Range.Polymorphic.Basic` (`trivial`) and `Init.Data.Range.Basic` (`rfl`).
        let helper = |me: &mut Self, gs: &mut Goals, lemma: &str, rfl: bool| {
            let g = me.main_goal(gs)?;
            let mut main = vec![g];
            let lemma = me.m.n(lemma);
            me.apply_const_pub(lemma, &mut main)?;
            me.tac_assumption(&mut main)?;
            if rfl { me.tac_rfl(&mut main)? } else { me.tac_trivial(&mut main)? }
            me.prune(&mut main);
            if !main.is_empty() {
                return err("get_elem_tactic: goals left");
            }
            gs.remove(0);
            Ok(())
        };
        let poly = self.m.n("Init.Data.Range.Polymorphic.Basic");
        if self.m.visible_module_named(poly) {
            for lemma in ["Std.Rco.Internal.get_elem_helper_upper_open", "Std.Roo.Internal.get_elem_helper_upper_open", "Std.Rio.Internal.get_elem_helper_upper_open"] {
                if self.backtracking(goals, |me, gs| {
                    me.record_macro_alternative(ext, "Init.Data.Range.Polymorphic.Basic")?;
                    helper(me, gs, lemma, false)
                })?.is_ok() {
                    return Ok(());
                }
            }
        }
        let legacy = self.m.n("Init.Data.Range.Basic");
        if self.m.visible_module_named(legacy) && self.backtracking(goals, |me, gs| {
            me.record_macro_alternative(ext, "Init.Data.Range.Basic")?;
            helper(me, gs, "Membership.get_elem_helper", true)
        })?.is_ok() {
            return Ok(());
        }
        let fin_rule = |me: &mut Self, gs: &mut Goals| {
            me.record_macro_alternative(ext, "Init.GetElem")?;
            let g = me.main_goal(gs)?;
            let mut main = vec![g];
            let lemma = me.m.n("Fin.val_lt_of_le");
            let old = me.m.transparency();
            me.m.set_transparency(T::Reducible);
            let r = me.apply_const_pub(lemma, &mut main);
            me.m.set_transparency(old);
            r?;
            me.get_elem_extensible(&mut main)?;
            me.prune(&mut main);
            if !main.is_empty() {
                return err("get_elem_tactic: goals left");
            }
            gs.remove(0);
            Ok(())
        };
        if self.backtracking(goals, fin_rule)?.is_ok() {
            return Ok(());
        }
        if self.backtracking(goals, |me, gs| {
            me.record_macro_alternative(ext, "Init.Tactics")?;
            me.tac_trivial(gs)
        })?.is_ok() {
            return Ok(());
        }
        let simp_arith = |me: &mut Self, gs: &mut Goals| {
            me.record_macro_alternative(ext, "Init.Tactics")?;
            let g = me.main_goal(gs)?;
            let none = Syntax::node(me.k.null, vec![]);
            let mut ctx = me.simp_ctx(false, &none, &none, super::simp_args::SimpKind::Simp, gs)?;
            ctx.cfg.arith = true;
            let mut main = vec![g];
            me.simp_location(&mut ctx, &none, &mut main)?;
            me.prune(&mut main);
            if !main.is_empty() {
                return err("simp +arith left a goal");
            }
            gs.remove(0);
            Ok(())
        };
        if self.backtracking(goals, simp_arith)?.is_ok() {
            return Ok(());
        }
        self.backtracking(goals, |me, gs| {
            me.record_macro_alternative(ext, "Init.Tactics")?;
            // `omegaTactic`: all of `Init.Omega` is a dependency.
            let init_omega = me.m.n("Init.Omega");
            me.record_extra_mod_use(init_omega, false)?;
            me.tac_omega(gs, Default::default())
        })?.map_err(crate::meta::Caught::raise)
    }

    /// `Init.Data.Range.Polymorphic.GetElemTactic`'s extension: range membership rewrites, `Vector.size`
    /// and slice sizes, followed by `omega`.
    fn get_elem_range(&mut self, goals: &mut Goals) -> R<()> {
        let mut main = vec![self.main_goal(goals)?];
        let none = Syntax::node(self.k.null, vec![]);
        let wildcard = Syntax::node(self.k.tactic_location_wildcard, vec![Syntax::atom("*")]);
        let loc = Syntax::node(self.k.null, vec![Syntax::node(self.k.null, vec![Syntax::atom("at"), wildcard])]);
        for range in ["Rcc", "Rco", "Rci", "Roc", "Roo", "Roi", "Ric", "Rio", "Rii"] {
            let id = self.quoted_global(&format!("Std.{range}.mem_iff"));
            let rule = Syntax::node(self.k.null, vec![none.clone(), id]);
            let rules = Syntax::node(self.k.null, vec![Syntax::atom("["), Syntax::node(self.k.null, vec![rule]), Syntax::atom("]")]);
            let rw = Syntax::node(self.k.tactic_rw, vec![Syntax::atom("rw"), none.clone(), rules, loc.clone()]);
            let _ = self.backtracking(&mut main, |me, gs| me.eval_tactic(&rw, gs))?;
        }
        let lemma_args = |me: &mut Self, names: &[&str]| {
            let lemmas = names.iter().map(|name| {
                let id = me.quoted_global(name);
                Syntax::node(me.k.simp_lemma, vec![none.clone(), none.clone(), id])
            }).collect();
            Syntax::node(me.k.null, vec![Syntax::atom("["), Syntax::node(me.k.null, lemmas), Syntax::atom("]")])
        };
        let dsimp_args = lemma_args(self, &["Vector.size"]);
        let field = Syntax::ident(self.m.n("zetaDelta"));
        let config = Syntax::node(self.k.pos_config_item, vec![Syntax::atom("+"), field]);
        let config = Syntax::node(self.k.opt_config, vec![Syntax::node(self.k.null, vec![config])]);
        let only = Syntax::node(self.k.null, vec![Syntax::atom("only")]);
        let dsimp = Syntax::node(self.k.tactic_dsimp, vec![Syntax::atom("dsimp"), config, none.clone(), only.clone(), dsimp_args, loc.clone()]);
        let _ = self.backtracking(&mut main, |me, gs| me.tac_dsimp(&dsimp, gs))?;
        let simp_args = lemma_args(self, &[
            "Array.size_mkSlice_rco", "Array.size_mkSlice_rcc", "Array.size_mkSlice_rci",
            "Array.size_mkSlice_roo", "Array.size_mkSlice_roc", "Array.size_mkSlice_roi",
            "Array.size_mkSlice_rio", "Array.size_mkSlice_ric", "Array.size_mkSlice_rii",
        ]);
        let simp = Syntax::node(self.k.tactic_simp, vec![Syntax::atom("simp"), none.clone(), none.clone(), only, simp_args, none]);
        let _ = self.backtracking(&mut main, |me, gs| me.tac_simp(&simp, gs))?;
        let omega = Syntax::node(self.k.tactic_omega, vec![Syntax::atom("omega")]);
        self.eval_tactic(&omega, &mut main)?;
        goals.splice(0..1, main);
        Ok(())
    }

    fn tac_assumption(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        // `evalAssumption` allows solving synthetic opaque goals introduced by a preceding tactic.
        let old = std::mem::replace(&mut self.m.cfg_mut().assign_synthetic_opaque, true);
        let result = self.assumption(g);
        self.m.cfg_mut().assign_synthetic_opaque = old;
        result?;
        goals.remove(0);
        Ok(())
    }

    /// `MVarId.assumption` uses the caller's unification configuration.
    pub(super) fn assumption(&mut self, g: u32) -> R<()> {
        let saved_ctx = self.m.lctx();
        let decl = self.m.mdecl(g);
        let (lctx, ty) = (decl.lctx, decl.ty);
        self.m.set_lctx(lctx);
        let result = (|| {
            if !self.m.is_assigned(g) && let Some(hyp) = self.local_of_type(ty)? {
                self.m.assign(g, hyp);
                return Ok(());
            }
            let goal = self.m.st().mvar(g);
            let msg = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::AssumptionFailed, args: vec![goal] };
            Err(Ex::error(self.structured_message("Tactic `assumption` failed".into(), msg)))
        })();
        self.m.set_lctx(saved_ctx);
        result
    }

    /// `· tacs`: run on the main goal alone, which must be solved.
    /// `closeUsingOrAdmit (evalTactic seq)`.
    fn tac_focus(&mut self, seq: &Syntax, goals: &mut Goals) -> R<()> {
        self.close_using_or_admit(seq, goals, |me, gs| me.eval_tactic(seq, gs))
    }

    /// `with_annotate_state token (try (with_reducible rfl))`.
    pub(super) fn annotated_rfl(&mut self, token: &Syntax, goals: &mut Goals) -> R<()> {
        let annotate = self.m.n("Lean.Parser.Tactic.withAnnotateState");
        self.with_tactic_info(token, annotate, goals, |me, gs| {
            let _ = me.backtracking(gs, |me, gs| me.with_transparency(T::Reducible, |me| me.tac_rfl(gs)))?;
            Ok(())
        })
    }

    /// `rewrite [rules] (at loc)?`: each rule in turn, at each location (Lean's `withRWRulesSeq`
    /// and `withLocation`).
    fn tac_rewrite(&mut self, stx: &Syntax, rules: &Syntax, loc: &Syntax, cfg: &RewriteConfig, goals: &mut Goals) -> R<()> {
        self.with_rw_rules(stx, rules, goals, |me, rule, symm, gs| me.rewrite_at(rule, symm, loc, cfg, gs))
    }

    /// Mathlib's `simp_rw cfg [rules] (at loc)?` (`Mathlib/Tactic/SimpRw.lean`): on the main goal alone, `simp cfg
    /// (failIfUnchanged := false) only loc`, then for each rule `simp cfg only [rule] loc`.  The syntax of each
    /// `simp` is the one the elaborator's quotations make: the token at the place of `simp_rw`, then of the rule.
    pub(in crate::elab) fn tac_simp_rw(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let mut main = vec![g];
        let (token, cfg, rules, loc) = (stx.arg(0), stx.arg(1), stx.arg(2), stx.arg(3));
        let null = self.k.null;
        let simp_kind = self.k.tactic_simp;
        let none = || Syntax::node(null, vec![]);
        // `tk%$ref`: the token at the place of `ref`, which counts as its own (`canonical := true`).
        let token_at = |text: &str, of: &Syntax| match (of.head_pos(), of.tail_end()) {
            (Some(pos), Some(end)) => Syntax(Syntax::atom(text).0, crate::syntax::Info::Synth { pos, end, canonical: true }),
            _ => Syntax::atom(text),
        };
        let quoted = stx.synth_info();
        let only = Syntax::node(null, vec![Syntax::atom("only").quoted_at(quoted)]);
        // `simp%$s $[$(getConfigItems cfg)]* (failIfUnchanged := false) only $(g)?`
        let first = {
            let mut items: Vec<Syntax> = if cfg.kind() == self.k.opt_config { cfg.arg(0).args().to_vec() } else { Vec::new() };
            let field = Syntax::ident(self.m.n("failIfUnchanged")).quoted_at(quoted);
            items.push(Syntax::node(self.k.neg_config_item, vec![Syntax::atom("-").quoted_at(quoted), field]).quoted_at(quoted));
            let cfg = Syntax::node(self.k.opt_config, vec![Syntax::node(null, items)]).quoted_at(quoted);
            Syntax::node(simp_kind, vec![token_at("simp", &token), cfg, none(), only.clone(), none(), loc.clone()]).quoted_at(quoted)
        };
        self.eval_tactic(&first, &mut main)?;
        // `withSimpRWRulesSeq`: the state at `[`, then each rule with its separator.
        let kind = stx.kind();
        self.with_tactic_info(&rules.arg(0), kind, &mut main, |_, _| Ok(()))?;
        for pair in rules.arg(1).args().chunks(2) {
            let rule = &pair[0];
            let sep = pair.get(1).cloned().unwrap_or_else(Syntax::missing);
            let span = Syntax::node(null, vec![rule.clone(), sep]);
            self.with_tactic_info(&span, kind, &mut main, |me, gs| {
                me.with_ref(rule, |me| {
                    let term = rule.arg(1);
                    // Quoted under `withRef rule`.
                    let quoted = rule.synth_info();
                    let only = Syntax::node(null, vec![Syntax::atom("only").quoted_at(quoted)]);
                    let backwards = if rule.arg(0).nargs() > 0 { Syntax::node(null, vec![Syntax::atom("←").quoted_at(quoted)]) } else { Syntax::node(null, vec![]) };
                    let lemma = Syntax::node(me.k.simp_lemma, vec![Syntax::node(null, vec![]), backwards, term.clone()]).quoted_at(quoted);
                    let args = Syntax::node(null, vec![Syntax::atom("[").quoted_at(quoted), Syntax::node(null, vec![lemma]), Syntax::atom("]").quoted_at(quoted)]);
                    let simp = Syntax::node(simp_kind, vec![token_at("simp", &term), cfg.clone(), Syntax::node(null, vec![]), only.clone(), args, loc.clone()]).quoted_at(quoted);
                    me.eval_tactic(&simp, gs)
                })
            })?;
        }
        goals.splice(0..1, main);
        Ok(())
    }

    /// Lean's `withRWRulesSeq`: `one` on each rule of `rules` in turn, a definition's name by the
    /// first of its equation lemmas that succeeds.
    pub(super) fn with_rw_rules(&mut self, tactic: &Syntax, rules: &Syntax, goals: &mut Goals, mut one: impl FnMut(&mut Self, &Syntax, bool, &mut Goals) -> R<()>) -> R<()> {
        // The token is `rewrite`'s: written in the source, or made by the macro of `rw` (and of what expands to
        // `rw`) with the place of the whole tactic, which is not a place of its own (`SourceInfo.fromRef`).
        let expanded = tactic.kind() != self.k.tactic_rewrite && matches!(tactic.arg(0).atom_val(), Some("rw" | "erw"));
        let token = if expanded { Syntax::atom("rewrite").quoted_at(tactic.synth_info()) } else { tactic.arg(0) };
        let initial = Syntax::node(self.k.null, vec![token, rules.arg(0)]);
        self.with_tactic_info(&initial, tactic.kind(), goals, |_, _| Ok(()))?;
        let rs = rules.arg(1);
        for pair in rs.args().chunks(2) {
            let rule = &pair[0];
            let sep = pair.get(1).cloned().unwrap_or_else(Syntax::missing);
            let span = Syntax::node(self.k.null, vec![rule.clone(), sep]);
            self.with_tactic_info(&span, tactic.kind(), goals, |me, gs| me.with_ref(rule, |me| {
                let symm = rule.arg(0).nargs() > 0;
                let term = rule.arg(1);
                let id = if term.kind() == me.k.explicit { term.arg(1) } else { term.clone() };
                let g = me.main_goal(gs)?;
                me.enter_goal(g);
                let Some((decl, eqns)) = me.rw_equations(&id)? else { return one(me, &term, symm, gs) };
                let c = me.mk_const(decl, &[])?;
                me.add_term_info(&id, c, None, Some(me.m.lctx()), super::info_tree::Elaborator::Anonymous, false);
                for &eqn in &eqns {
                    let mut eq = me.ds_cident(eqn);
                    eq.1 = id.synth_info();
                    if me.backtracking(gs, |me, gs| me.without_recover(|me| one(me, &eq, symm, gs)))?.is_ok() {
                        return Ok(());
                    }
                }
                let msg = format!("Failed to rewrite using equation theorems for `{}`", me.m.st_ref().names.display(decl));
                Err(me.rewrite_error(crate::meta::LeanThrow::RewriteEquations(decl, eqns.len() != 1), vec![], msg))
            }))?;
        }
        Ok(())
    }

    fn rw_equations(&mut self, id: &Syntax) -> R<Option<(Name, Vec<Name>)>> {
        let Some(n) = id.ident_name() else { return Ok(None) };
        if self.resolve_local(n).is_some() { return Ok(None); }
        let Ok(cs) = self.resolve_name(n, id.pre(), &[]) else { return Ok(None) };
        let [(f, fields)] = cs.as_slice() else { return Ok(None) };
        if !fields.is_empty() { return Ok(None); }
        let E::Const(c, _) = self.m.st_ref().get(*f) else { return Ok(None) };
        Ok(self.eqns_for(c)?.map(|eqns| (c, eqns)))
    }

    /// One rule at `loc` (the target if empty).
    fn rewrite_at(&mut self, rule: &Syntax, symm: bool, loc: &Syntax, cfg: &RewriteConfig, goals: &mut Goals) -> R<()> {
        self.with_location(&self.expand_location(loc), goals, |el, hyp, gs| match hyp {
            Some(x) => el.rewrite_hyp(rule, symm, x, cfg, gs).map(|_| ()),
            None => el.rewrite_target(rule, symm, cfg, gs),
        }, |el, g| {
            let goal = el.m.st().mvar(g);
            Err(el.rewrite_error(crate::meta::LeanThrow::RewriteNoLocation, vec![goal],
                "Did not find an occurrence of the pattern in the current goal".into()))
        })
    }

    pub(super) fn rewrite_error(&mut self, lean: crate::meta::LeanThrow, args: Vec<Expr>, text: String) -> Ex {
        Ex::error(self.structured_message(text, crate::meta::Msg::Throw { lean, args }))
    }

    /// Elaborate the rule in the target's context. Only holes created while elaborating this rule become goals.
    pub(super) fn elab_rewrite(&mut self, g: u32, e: Expr, rule: &Syntax, symm: bool, cfg: &RewriteConfig) -> R<(Expr, Expr, Goals)> {
        let mark = self.m.num_mvars() as u32;
        let term = self.elab_tactic_term(rule, None, Postpone::Yes)?;
        if self.has_synthetic_sorry(term) { return Err(Ex::abort_tactic()); }
        if self.m.occurs_mvar(g, term) {
            return self.with_ref(rule, |me| {
                let goal = me.m.st().mvar(g);
                let text = "Occurs check failed: Expression contains the goal".into();
                Err(me.rewrite_error(crate::meta::LeanThrow::TacticOccurs, vec![term, goal], text))
            });
        }
        let (next, proof, mut goals) = self.rewrite_core(g, e, term, symm, cfg).map_err(|ex| match ex.into_error() {
            Ok(msg) => Ex::error(self.with_rewrite_diagnostic(msg, "Leap.withInstancesNote", &[e])),
            Err(other) => other,
        })?;
        goals.retain(|&m| m >= mark);
        Ok((next, proof, goals))
    }

    /// Lean's `MVarId.rewrite`: rewrite an expression under a goal and leave the goal unassigned.
    pub(super) fn rewrite_core(&mut self, g: u32, e: Expr, heq_in: Expr, symm: bool, cfg: &RewriteConfig) -> R<(Expr, Expr, Goals)> {
        self.enter_goal(g);
        let goal = self.m.st().mvar(g);
        use crate::meta::LeanThrow;
        if self.m.is_assigned(g) {
            return Err(self.rewrite_error(LeanThrow::RewriteAssigned, vec![goal], "Tactic `rewrite` failed: goal is already assigned".into()));
        }
        let ht = self.m.infer(heq_in)?;
        let ht = self.m.instantiate_mvars(ht);
        let (ms, bis, ht) = self.meta_telescope(ht, usize::MAX)?;
        let mut heq = self.m.st().apps(heq_in, &ms);
        let mut ht = ht;
        // `Iff` rewrites through `propext`.
        let (f, args) = self.m.st_ref().app_args(ht);
        let iff = self.m.n("Iff");
        if self.m.st_ref().is_const_of(f, iff) && args.len() == 2 {
            let (a, b) = (args[0], args[1]);
            let pe = self.m.n("propext");
            let pe = self.m.st().cnst(pe, &[]);
            heq = self.m.st().apps(pe, &[a, b, heq]);
            ht = self.mk_eq(a, b)?;
        }
        let Some((alpha, mut lhs, mut rhs)) = self.match_eq(ht)? else {
            return Err(self.rewrite_error(LeanThrow::RewriteInvalid, vec![heq, ht], "Invalid rewrite argument: equality or iff proof expected".into()));
        };
        if symm {
            // `mkEqSymm` on the equation as matched (its type may be one whose `whnf` is the equation).
            let u = self.m.get_level(alpha)?;
            heq = self.mk_const_app("Eq.symm", &[u], &[alpha, lhs, rhs, heq]);
            std::mem::swap(&mut lhs, &mut rhs);
            ht = self.mk_eq(lhs, rhs)?;
        }
        let lf = self.m.st_ref().app_fn(lhs);
        if matches!(self.m.st_ref().get(lf), E::MVar(_)) {
            return Err(self.rewrite_error(LeanThrow::RewriteMVar, vec![lhs, ht], "Invalid rewrite argument: the pattern is a metavariable".into()));
        }
        let e = self.m.instantiate_mvars(e);
        let abst = self.m.with_transparency(cfg.transparency, |m| {
            let old = std::mem::replace(&mut m.cfg_mut().no_offset, !cfg.offset_constraints);
            let r = m.kabstract(e, lhs, &cfg.occurrences);
            m.cfg_mut().no_offset = old;
            r
        })?;
        if self.m.st_ref().ex.lbr(abst) == 0 {
            let old_t = self.m.transparency();
            let old_no_offset = std::mem::replace(&mut self.m.cfg_mut().no_offset, !cfg.offset_constraints);
            self.m.set_transparency(cfg.transparency);
            let ex = self.rewrite_error(LeanThrow::RewriteNoOccurrence, vec![goal, e, lhs], "Did not find an occurrence of the rewrite pattern".into());
            self.m.set_transparency(old_t);
            self.m.cfg_mut().no_offset = old_no_offset;
            return Err(ex);
        }
        let e_new = self.m.st().instantiate1(abst, rhs);
        let e_new = self.m.instantiate_mvars(e_new);
        let hint = self.m.n("binderNameHint");
        let e_new = if self.mentions_any(rhs, &[hint]) { self.resolve_binder_name_hint(e_new) } else { e_new };
        let ety = self.m.infer(e)?;
        let a_name = self.m.n("_a");
        let motive = self.m.st().lam(a_name, BI::Default, alpha, abst);
        self.m.with_transparency(T::All, |m| m.check(motive)).map_err(|ex| match ex.into_error() {
            Ok(msg) => Ex::error(self.with_rewrite_diagnostic(msg, "Leap.throwRewriteMotive", &[goal, motive])),
            Err(other) => other,
        })?;
        let saved = self.m.lctx();
        let a = self.m.push_local(a_name, alpha, None, BI::Default, false);
        let body = self.m.st().instantiate1(abst, a);
        let bt = self.m.infer(body);
        let dep_ok = bt.and_then(|bt| self.m.is_def_eq(bt, ety));
        self.m.set_lctx(saved);
        if !dep_ok? {
            return Err(self.rewrite_error(LeanThrow::RewriteDependent, vec![goal, motive, e, lhs], "Tactic `rewrite` failed: Motive is dependent".into()));
        }
        let u1 = self.m.get_level(alpha)?;
        let u2 = self.m.get_level(ety)?;
        let ca = self.m.n("congrArg");
        let ca = self.m.st().cnst(ca, &[u1, u2]);
        let prf = self.m.st().apps(ca, &[alpha, ety, lhs, rhs, motive, heq]);
        // `postprocessAppMVars`: instance arguments unification left unassigned are synthesized
        // (`tactic.skipAssignedInstances`).
        self.synth_app_instances(&ms, &bis, !self.m.opts().skip_assigned_instances, false, |me|
            me.rewrite_error(LeanThrow::RewriteAssignInstance, vec![goal], "Tactic `rewrite` failed: failed to assign synthesized instance".into()))?;
        let mut new: Goals = ms.iter().map(|&m| self.mvar_id(m)).filter(|&m| !self.m.is_assigned(m)).collect();
        self.append_parent_tag(g, &ms, &bis);
        for m in self.mvars_no_delayed(heq_in) {
            if !new.contains(&m) {
                new.push(m);
            }
        }
        Ok((e_new, prf, new))
    }

    /// Proof side goals become synthetic opaque in place after term synthesis.
    pub(super) fn finish_rewrite_goals(&mut self, mut goals: Goals) -> R<Goals> {
        goals.retain(|&m| !self.m.is_assigned(m));
        let saved = self.m.lctx();
        let r = (|| {
            for &m in &goals {
                let d = self.m.mdecl(m);
                let (ty, ctx) = (d.ty, d.lctx);
                self.m.set_lctx(ctx);
                if self.m.is_prop(ty)? { self.m.set_mvar_kind(m, MKind::SyntheticOpaque); }
            }
            Ok(())
        })();
        self.m.set_lctx(saved);
        r.map(|()| goals)
    }

    pub(super) fn rewrite_target(&mut self, rule: &Syntax, symm: bool, cfg: &RewriteConfig, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let (t_new, prf, new) = self.with_synthesize(|el| el.elab_rewrite(g, target, rule, symm, cfg))?;
        let new = self.finish_rewrite_goals(new)?;
        self.replace_target_eq(g, t_new, prf, new, goals)
    }

    /// Lean's `replaceTargetEq`'s value: `Eq.mpr target t_new (id (target = t_new) prf) ng`, the proof under
    /// `mkExpectedTypeHint`.
    pub(super) fn eq_mpr_hinted(&mut self, target: Expr, t_new: Expr, prf: Expr, ng: Expr) -> R<Expr> {
        let u = self.m.get_level(target)?;
        let eq = self.mk_eq(target, t_new)?;
        let prf = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[eq, prf]);
        Ok(self.mk_const_app("Eq.mpr", &[u], &[target, t_new, prf, ng]))
    }

    /// Lean's `replaceTargetEq` on the main goal `g`: `Eq.mpr prf ?g'` with `prf : target = t_new`,
    /// then the goals `new`. The target is the goal's type as stored (`getType`), its assigned metavariables
    /// uninstantiated, and so are its level and the equation's.
    pub(super) fn replace_target_eq(&mut self, g: u32, t_new: Expr, prf: Expr, new: Goals, goals: &mut Goals) -> R<()> {
        let target = self.m.mdecl(g).ty;
        let ng = self.new_goal_of(g, t_new);
        let v = self.eq_mpr_hinted(target, t_new, prf, ng)?;
        self.m.assign(g, v);
        let mut gs = vec![self.mvar_id(ng)];
        gs.extend(new);
        goals.splice(0..1, gs);
        Ok(())
    }

    /// Rewrite hypothesis `x`: the goal continues with `x` replaced by a hypothesis of the new type,
    /// `Eq.mp prf x`.
    pub(super) fn rewrite_hyp(&mut self, rule: &Syntax, symm: bool, x: u32, cfg: &RewriteConfig, goals: &mut Goals) -> R<u32> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let xty = self.m.fdecl(x).ty;
        let (t_new, prf, new) = self.with_synthesize(|el| el.elab_rewrite(g, xty, rule, symm, cfg))?;
        let new = self.finish_rewrite_goals(new)?;
        self.replace_hyp_eq(g, x, t_new, prf, new, goals)
    }

    /// Lean's `replaceLocalDecl` on the main goal `g`: hypothesis `x` replaced by `Eq.mp prf x` with
    /// `prf : type of x = t_new`, then the goals `new`.
    pub(super) fn replace_hyp_eq(&mut self, g: u32, x: u32, t_new: Expr, prf: Expr, new: Goals, goals: &mut Goals) -> R<u32> {
        let t_new = self.m.instantiate_mvars(t_new);
        let xname = self.m.local_name(self.m.mdecl(g).lctx, x);
        let xty = self.m.fdecl(x).ty;
        let u = self.m.get_level(xty)?;
        let mp = self.m.n("Eq.mp");
        let mp = self.m.st().cnst(mp, &[u]);
        let xe = self.m.st().fvar(x);
        let hv = self.m.st().apps(mp, &[xty, t_new, prf, xe]);
        let (inserted, ng) = self.replace_hyp(g, x, xname, t_new, hv)?;
        let mut gs = vec![ng];
        gs.extend(new);
        goals.splice(0..1, gs);
        Ok(inserted)
    }

    /// Lean's `MVarId.replace` in the context of the goal `g`: `val : ty` asserted under `name` in the place of the
    /// hypothesis `x`, or after the last hypothesis `ty` needs (`assertAfter'`), and `x` cleared when nothing depends
    /// on it.  The new hypothesis and the new goal, which is entered.
    pub(super) fn replace_hyp(&mut self, g: u32, x: u32, name: Name, ty: Expr, val: Expr) -> R<(u32, u32)> {
        let ty = self.m.instantiate_mvars(ty);
        let lctx = self.m.lctx();
        // `assertAfter'`: insert after the last local the type or its metavariables' contexts mention.
        let all = self.m.ctx_fvars(lctx);
        let mut at = all.iter().position(|&y| y == x).expect("the hypothesis is in the goal's context");
        let mvars = self.m.collect_mvars(ty);
        let mut deps = self.fvars_of(ty);
        for mv in mvars {
            deps.extend(self.m.ctx_fvars(self.m.mdecl(mv).lctx));
        }
        for (i, &y) in all.iter().enumerate().skip(at + 1) {
            if deps.contains(&y) {
                at = i;
            }
        }
        // `assertAfter` reverts the suffix, retaining ordinary lets even when unused, then introduces it again.
        let (reverted, ng) = self.revert_clearing_aux(g, &all[at + 1..], true)?;
        let ng = self.assert_hyp(ng, name, ty, val)?;
        let (inserted, ng) = self.intro_n(ng, 1, &[], false, true)?;
        let (reintroduced, ng) = self.intro_n(ng, reverted.len(), &[], false, true)?;
        let ng_lctx = self.m.mdecl(ng).lctx;
        for (&base, &id) in reverted.iter().zip(&reintroduced) {
            let user_name = self.m.local_name(ng_lctx, id);
            self.push_info_leaf(super::info_tree::Info::FVarAlias { user_name, id, base });
        }
        self.enter_goal(ng);
        let ng = self.try_clear(ng, x);
        Ok((inserted[0], ng))
    }

    pub(in crate::elab) fn mk_eq(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let t = self.m.infer(a)?;
        let u = self.m.get_level(t)?;
        let eq = self.m.n("Eq");
        let eq = self.m.st().cnst(eq, &[u]);
        Ok(self.m.st().apps(eq, &[t, a, b]))
    }
}

#[cfg(test)]
mod apply_tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::{ApplySubject, Meta}};

    #[test]
    fn tactic_entry_instantiates_local_declarations_without_changing_other_goals() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let one = el.m.st.lv.one();
        let sort = el.m.st.sort(one);
        let missing = el.m.new_mvar(sort, MKind::Natural);
        let a = el.m.n("A");
        let aux_name = el.m.n("example.helper");
        let local = el.m.push_local_raw(a, missing, None, BI::Default);
        let original = el.m.fvar_id(local);
        el.register_aux_decl(original, aux_name);
        let value = el.m.new_mvar(missing, MKind::Natural);
        let h = el.m.push_local(Name::ANON, missing, Some(value), BI::Implicit, true);
        let original_ctx = el.m.lctx();
        let selected = el.m.new_mvar(local, MKind::SyntheticOpaque);
        let sibling = el.m.new_mvar(local, MKind::SyntheticOpaque);
        let g = el.mvar_id(selected);
        el.m.assign(el.mvar_id(missing), prop);
        el.m.assign(el.mvar_id(value), local);
        let saved = el.m.save();
        el.m.instantiate_mvar_decl_mvars(g);
        let d = el.m.mdecl(g);
        let (ctx, target) = (d.lctx, d.ty);
        let locals = el.m.ctx_fvars(ctx);
        assert_eq!(locals.len(), 2);
        assert_eq!(el.m.fdecl(locals[0]).ty, prop);
        assert_eq!(el.aux_rec_name(locals[0]), Some(aux_name));
        assert_eq!(el.m.st.fvar_root(locals[0]), original);
        assert_eq!(el.m.fvar_id(target), locals[0]);
        assert_eq!(el.m.fdecl(locals[1]).ty, prop);
        assert_eq!(el.m.fdecl(locals[1]).val, Some(target));
        assert!(el.m.fdecl(locals[1]).nondep);
        assert_eq!(el.m.fdecl(locals[1]).bi, BI::Implicit);
        assert_eq!(el.m.mdecl(el.mvar_id(sibling)).lctx, original_ctx);
        assert_eq!(el.m.fdecl(el.m.fvar_id(h)).val, Some(value));

        // A tactic's result returns to the declaration that closes its section parameters.
        el.m.set_lctx(original_ctx);
        let old_h = el.m.fvar_id(h);
        let refined_h = el.m.st.fvar(locals[1]);
        let uses = el.used_vars(&[original, old_h], &[refined_h, target]);
        assert_eq!(uses, vec![old_h, original]);
        let ordered: Vec<_> = [original, old_h].into_iter().filter(|x| uses.contains(x)).collect();
        let closed = el.m.mk_binding(true, &ordered, refined_h, false).unwrap();
        assert!(!el.m.st.has_fvar(closed));
        el.m.restore(saved);
        assert_eq!(el.m.mdecl(g).lctx, original_ctx);
        assert_eq!(el.m.mdecl(g).ty, local);
    }

    #[test]
    fn checked_assignment_translates_local_declarations_between_goal_contexts() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(vec![]), Default::default());
        let sort = m.st.prop();
        let ty = m.new_type_mvar();
        let local = m.push_local_raw(Name::ANON, ty, None, BI::Default);
        let outer = m.new_mvar(sort, MKind::SyntheticOpaque);
        let inner = m.new_mvar(sort, MKind::SyntheticOpaque);
        let (E::MVar(ty_id), E::MVar(outer), E::MVar(inner)) = (m.st.get(ty), m.st.get(outer), m.st.get(inner)) else { unreachable!() };
        m.assign(ty_id, sort);
        m.instantiate_mvar_decl_mvars(inner);
        let inner_ctx = m.mdecl(inner).lctx;
        let id = m.ctx_fvars(inner_ctx)[0];
        let version = m.st.fvar(id);
        assert_ne!(local, version);
        let pending_outer = m.st.mvar(outer);
        let pending_inner = m.st.mvar(inner);
        assert_eq!(m.check_assignment(inner, &[], pending_outer).unwrap(), Some(pending_outer));
        assert_eq!(m.check_assignment(outer, &[], pending_inner).unwrap(), Some(pending_inner));
        assert!(m.is_def_eq(local, version).unwrap());
        assert!(m.st.contains_fvar(local, id));
        let original = m.fvar_id(local);
        assert!(m.st.contains_fvar(version, original));
        let unrelated = m.push_local_raw(Name::ANON, sort, None, BI::Default);
        assert!(!m.checked_assign(inner, unrelated).unwrap());
        assert!(m.checked_assign(inner, local).unwrap());
        assert_eq!(m.assignment(inner), Some(version));
        assert!(m.checked_assign(outer, version).unwrap());
        assert_eq!(m.assignment(outer), Some(local));
        assert_eq!(m.instantiate_mvars(pending_inner), local);
        m.set_lctx(inner_ctx);
        assert_eq!(m.instantiate_mvars(pending_inner), version);
        assert_eq!(m.instantiate_mvars(pending_outer), version);
    }

    #[test]
    fn apply_n_restores_the_caller_context_and_checks_existing_assignments() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let outer = el.m.lctx();
        let prop = el.m.st.prop();
        let ty = el.m.push_local(Name::ANON, prop, None, BI::Default, false);
        let proof = el.m.push_local(Name::ANON, ty, None, BI::Default, false);
        let goal = el.m.new_mvar(ty, MKind::SyntheticOpaque);
        let g = el.mvar_id(goal);
        el.m.set_lctx(outer);
        assert!(el.apply_n(g, proof, 1, false).is_err());
        assert_eq!(el.m.lctx(), outer);
        assert!(el.m.assignment(g).is_none());
        assert!(el.apply_n(g, proof, 0, false).unwrap().is_empty());
        assert_eq!(el.m.lctx(), outer);
        assert!(el.apply_n(g, ty, 0, true).is_err());
        assert_eq!(el.m.assignment(g), Some(proof));
        assert_eq!(el.m.lctx(), outer);
    }

    #[test]
    fn apply_preserves_telescope_order_within_each_dependency_partition() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let target = el.m.push_local(Name::ANON, prop, None, BI::Default, false);
        let a = el.m.n("A");
        let h = el.m.n("h");
        let k = el.m.n("k");
        let previous = el.m.st.bvar(0);
        let tail = el.m.st.pi(k, BI::Default, prop, target);
        let tail = el.m.st.pi(h, BI::Default, previous, tail);
        let ty = el.m.st.pi(a, BI::Implicit, prop, tail);
        let f = el.m.push_local(Name::ANON, ty, None, BI::Default, false);
        for (new_goals, expected) in [
            (ApplyNewGoals::NonDependentFirst, vec![h, k, a]),
            (ApplyNewGoals::NonDependentOnly, vec![h, k]),
            (ApplyNewGoals::All, vec![a, h, k]),
        ] {
            let goal = el.m.new_mvar(target, MKind::SyntheticOpaque);
            let g = el.mvar_id(goal);
            let cfg = ApplyConfig { new_goals, ..Default::default() };
            let result = el.apply_core_cfg(g, f, cfg, ApplySubject::Term).unwrap();
            assert_eq!(result.iter().map(|&id| el.m.mdecl(id).user_name).collect::<Vec<_>>(), expected);
            assert!(el.m.is_assigned(g));
        }
    }

    #[test]
    fn apply_can_return_unsynthesized_instances_and_skip_assigned_ones() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let target = el.m.push_local(Name::ANON, prop, None, BI::Default, false);
        let binder = el.m.n("inst");
        let ty = el.m.st.pi(binder, BI::Inst, prop, target);
        let f = el.m.push_local(Name::ANON, ty, None, BI::Default, false);
        let goal = el.m.new_mvar(target, MKind::SyntheticOpaque);
        let g = el.mvar_id(goal);
        assert!(el.apply_core(g, f).is_err());
        let cfg = ApplyConfig { allow_synth_failures: true, ..Default::default() };
        let goals = el.apply_core_cfg(g, f, cfg, ApplySubject::Term).unwrap();
        assert_eq!(goals.len(), 1);
        assert_eq!(el.m.mdecl(goals[0]).kind, MKind::Synthetic);
        let dependent = el.m.st.bvar(0);
        let ty = el.m.st.pi(binder, BI::Inst, prop, dependent);
        let f = el.m.push_local(Name::ANON, ty, None, BI::Default, false);
        let goal = el.m.new_mvar(target, MKind::SyntheticOpaque);
        let g = el.mvar_id(goal);
        let cfg = ApplyConfig { synth_assigned_instances: false, ..Default::default() };
        assert!(el.apply_core_cfg(g, f, cfg, ApplySubject::Term).unwrap().is_empty());
    }
}

#[cfg(test)]
mod tactic_term_tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::Meta};

    #[test]
    fn tactic_terms_synthesize_ambient_problems_and_restore_recovery() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let p = el.m.push_local(Name::ANON, prop, None, BI::Default, false);
        let hole = el.m.new_mvar(prop, MKind::Synthetic);
        let id = el.mvar_id(hole);
        el.register(id, SynthKind::Coe { e: p, expected: prop, header: String::new(), f: None, calc: None });

        // Recovery off with `errToSorry` on, as Lean code's tactic callback sets them from its contexts.
        el.tactic_recover = false;
        el.run_term_elab(Postpone::No, |el| {
            assert!(!el.err_to_sorry);
            assert!(el.pending.contains(&id));
            Ok(())
        }).unwrap();
        assert!(el.pending.is_empty());
        assert!(!el.synth.contains_key(&id));
        assert_eq!(el.m.assignment(id), Some(p));
        assert!(el.err_to_sorry);
        let result: R<()> = el.run_term_elab(Postpone::No, |el| {
            assert!(!el.err_to_sorry);
            Err(Ex::abort())
        });
        assert!(result.is_err_and(|ex| ex.is_abort()));
        assert!(el.err_to_sorry);
        el.tactic_recover = true;

        // The native `withoutRecover` also turns off `errToSorry` for the terms its tactics elaborate.
        let result: R<()> = el.without_recover(|el| {
            assert!(!el.tactic_recover && !el.err_to_sorry);
            el.run_term_elab(Postpone::No, |el| {
                assert!(!el.err_to_sorry);
                Ok(())
            })?;
            assert!(!el.err_to_sorry);
            Err(Ex::abort())
        });
        assert!(result.is_err_and(|ex| ex.is_abort()));
        assert!(el.tactic_recover && el.err_to_sorry);

        el.err_to_sorry = false;
        el.run_term_elab(Postpone::Yes, |el| {
            assert!(!el.err_to_sorry);
            Ok(())
        }).unwrap();
        assert!(!el.err_to_sorry);
    }

    #[test]
    fn backtracking_propagates_runtime_limits_and_preserves_diagnostics() {
        use crate::meta::{Caught, Runtime, RuntimeLimit};
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let m1 = el.m.new_mvar(prop, MKind::SyntheticOpaque);
        let g1 = el.mvar_id(m1);
        let m2 = el.m.new_mvar(prop, MKind::SyntheticOpaque);
        let g2 = el.mvar_id(m2);
        let r = Syntax::missing();

        // Ordinary catchable failure restores goals and discards logged messages.
        let mut goals = vec![g1];
        let caught: Result<(), Caught> = el.backtracking(&mut goals, |el, gs| {
            el.log_at(&r, super::super::log::Severity::Information, "ordinary-attempt".into())?;
            gs.push(g2);
            err("ordinary failure")
        }).unwrap();
        assert!(matches!(caught, Err(Caught::Error(_))));
        assert_eq!(goals, vec![g1]);
        assert!(el.take_module_messages().is_empty());

        // Heartbeat and recursion-depth limits propagate as Err without restoring messages or goals.
        for (limit, tag, note) in [
            (RuntimeLimit::Heartbeats, "(deterministic) timeout", "before-heartbeat"),
            (RuntimeLimit::RecDepth, "maximum recursion depth has been reached", "before-rec-depth"),
        ] {
            let _ = crate::meta::take_swallowed();
            let mut goals = vec![g1];
            let res: R<Result<(), Caught>> = el.backtracking(&mut goals, |el, gs| {
                el.log_at(&r, super::super::log::Severity::Information, note.into())?;
                gs.push(g2);
                Err(Runtime::limit(limit, tag).raise())
            });
            let err_ex = res.expect_err("runtime limit must propagate");
            assert_eq!(err_ex.runtime_kind(), Some(limit));
            assert_eq!(goals, vec![g1, g2], "runtime limit must not restore goals");
            assert_eq!(el.take_module_messages(), [format!("1:0: info: {note}")]);
            // Disarm the returned Runtime so Drop does not panic in test builds.
            let _ = err_ex.into_caught().unwrap_err().report();
            assert_eq!(crate::meta::take_swallowed(), 0);
        }
    }
}
