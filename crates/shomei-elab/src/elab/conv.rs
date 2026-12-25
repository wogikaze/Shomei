//! The `conv` tactics (Lean's `Lean.Elab.Tactic.Conv`): a conversion goal `lhs = ?rhs` whose `lhs`
//! the conv tactics rewrite, its `?rhs` the converted expression. The LHS annotation marks
//! these equations for the goal printer and interpreted conv tactics.
use super::Elab;
use super::simp::SRes;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{Expr, E};
use crate::md;
use crate::meta::msg_data::MsgData;
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use std::cell::RefCell;
use std::sync::Arc;

/// The search of the conv tactic `pattern` (`PatternMatchState`).
pub(super) struct PatternSearch {
    pattern: super::search::Pattern,
    /// The occurrences wanted, in order, each with its place among the goals; all without them.
    occs: Option<Vec<(usize, usize)>>,
    seen: usize,
    /// The goals of the occurrences taken.
    found: Vec<(usize, u32)>,
}

impl<C: Core> Elab<C> {
    /// Lean's `evalConv`: an `in` clause focuses the conversion with `pattern` before running its sequence.
    pub(super) fn tac_conv(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let in_clause = stx.arg(2);
        let seq = stx.arg(4);
        let run = |me: &mut Self, gs: &mut Goals| -> R<()> {
            if in_clause.nargs() > 0 {
                let kind = me.m.n("Lean.Parser.Tactic.Conv.pattern");
                let pattern = Syntax::node(kind, vec![Syntax::atom("pattern"), in_clause.arg(1), in_clause.arg(2)]);
                me.eval_conv(&pattern, gs)?;
            }
            me.eval_conv(&seq, gs)
        };
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let lctx = self.m.lctx();
        if stx.arg(1).nargs() > 0 {
            let Some(n) = stx.arg(1).arg(1).ident_name() else { return err("conv at: hypothesis expected") };
            let Some((x, _)) = self.resolve_local(n) else { return err("conv at: unknown hypothesis") };
            let x = self.m.fvar_id(x);
            let xty = self.m.fdecl(x).ty;
            let xty = self.m.instantiate_mvars(xty);
            let (t_new, prf) = self.with_tactic_context(lctx, |me| me.conv_convert(xty, run))?;
            return self.replace_hyp_eq(g, x, t_new, prf, Vec::new(), goals).map(|_| ());
        }
        let (t_new, prf) = self.with_tactic_context(lctx, |me| me.conv_convert(target, run))?;
        self.replace_target_eq(g, t_new, prf, Vec::new(), goals)?;
        // `try with_reducible rfl`.
        let _ = self.backtracking(goals, |me, gs| me.with_transparency(T::Reducible, |me| me.tac_rfl(gs)))?;
        Ok(())
    }

    pub(super) fn with_transparency<A>(&mut self, t: T, f: impl FnOnce(&mut Self) -> R<A>) -> R<A> {
        let old = self.m.transparency();
        self.m.set_transparency(t);
        let r = f(self);
        self.m.set_transparency(old);
        r
    }

    /// Lean's `mkLHSGoalRaw`: mark the equality as a conversion goal.
    fn conv_eq(&mut self, lhs: Expr, rhs: Expr) -> R<Expr> {
        let eq = self.mk_eq(lhs, rhs)?;
        let kind = self.m.n("_lhsGoal");
        Ok(self.mk_annotation(kind, eq))
    }

    /// Lean's `mkConvGoalFor`: `?rhs` and the goal `?g : lhs = ?rhs`.
    fn conv_goal_for(&mut self, lhs: Expr) -> R<(Expr, Expr)> {
        let ty = self.m.infer(lhs)?;
        let rhs = self.m.new_mvar(ty, MKind::Natural);
        let eq = self.conv_eq(lhs, rhs)?;
        let g = self.m.new_mvar(eq, MKind::SyntheticOpaque);
        Ok((rhs, g))
    }

    /// The sides of the conversion goal `g`, in its context.
    pub(super) fn conv_sides(&mut self, g: u32) -> R<(Expr, Expr)> {
        let t = self.goal_type(g);
        let t = self.cleanup_annotations(t);
        let Some((_, lhs, rhs)) = self.match_eq(t)? else { return err("conv: invalid conv goal") };
        Ok((self.m.instantiate_mvars(lhs), rhs))
    }

    /// Lean's `Conv.convert`: `run` on the goal `lhs = ?rhs`, whose remaining goals must close by
    /// reflexivity; the instantiated `?rhs` and proof.
    fn conv_convert(&mut self, lhs: Expr, run: impl FnOnce(&mut Self, &mut Goals) -> R<()>) -> R<(Expr, Expr)> {
        let lctx = self.m.lctx();
        let (rhs, g) = self.conv_goal_for(lhs)?;
        let mut gs = vec![self.mvar_id(g)];
        run(self, &mut gs)?;
        // `mvarId.refl <|> mvarId.inferInstance <|> pure ()` on each goal left.
        for h in gs.clone() {
            if !self.m.is_assigned(h) {
                let mut one = vec![h];
                let _ = self.backtracking(&mut one, |me, gs| me.tac_rfl(gs))?;
            }
            if !self.m.is_assigned(h) {
                let mut one = vec![h];
                let _ = self.backtracking(&mut one, |me, gs| {
                    let ty = me.enter_goal(gs[0]);
                    let Some(v) = me.m.synth_instance(ty)? else { return err("conv: failed to synthesize") };
                    let mv = me.m.st().mvar(gs[0]);
                    if !me.m.is_def_eq(mv, v)? {
                        return err("conv: failed to synthesize");
                    }
                    Ok(())
                })?;
            }
        }
        self.prune(&mut gs);
        self.m.set_lctx(lctx);
        if !gs.is_empty() {
            return self.throw_msg(md!["Tactic `conv` failed: There are unsolved goals\n", MsgData::goals(&gs)]);
        }
        Ok((self.m.instantiate_mvars(rhs), self.m.instantiate_mvars(g)))
    }

    /// Lean's `updateLhs`: `⊢ lhs = rhs` becomes `⊢ lhs' = rhs` by `h : lhs = lhs'`.
    pub(super) fn conv_update_lhs(&mut self, lhs2: Expr, h: Expr, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (_, rhs) = self.conv_sides(g)?;
        let eq = self.conv_eq(lhs2, rhs)?;
        let ng = self.new_goal_of(g, eq);
        let v = self.mk_eq_trans(h, ng)?;
        self.m.assign(g, v);
        goals[0] = self.mvar_id(ng);
        Ok(())
    }

    /// Lean's `changeLhs`: `lhs` replaced by the definitionally equal `lhs'`.
    pub(super) fn conv_change_lhs(&mut self, lhs2: Expr, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (_, rhs) = self.conv_sides(g)?;
        let eq = self.conv_eq(lhs2, rhs)?;
        goals[0] = self.replace_target_def_eq(g, eq)?;
        Ok(())
    }

    /// Lean's `applySimpResult`.
    pub(super) fn conv_apply_simp(&mut self, r: SRes, goals: &mut Goals) -> R<()> {
        match r.proof {
            None => self.conv_change_lhs(r.expr, goals),
            Some(h) => self.conv_update_lhs(r.expr, h, goals),
        }
    }

    /// The main goal closed by `conv` items `items` (every other one a separator), then
    /// `all_goals (try with_reducible rfl)` (Lean's `evalConvSeqBracketed` with `closeUsingOrAdmit`).
    fn conv_close(&mut self, items: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let mut inner = vec![g];
        for (i, c) in items.args().iter().enumerate() {
            if i % 2 == 0 {
                self.eval_conv(c, &mut inner)?;
            }
        }
        for h in inner.clone() {
            if !self.m.is_assigned(h) {
                let mut one = vec![h];
                let _ = self.backtracking(&mut one, |me, gs| me.with_transparency(T::Reducible, |me| me.tac_rfl(gs)))?;
            }
        }
        self.prune(&mut inner);
        if !inner.is_empty() {
            return err("conv: unsolved goals");
        }
        goals.remove(0);
        Ok(())
    }

    /// `evalTactic` on a conv tactic or sequence: under its reference and info node.
    pub(super) fn eval_conv(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.with_ref(stx, |me| me.with_inc_rec_depth(|me| {
            let scope = me.fresh_macro_scope();
            me.with_macro_scope(scope, |me| me.with_tactic_info(stx, stx.kind(), goals, |me, gs| me.eval_conv_recorded(stx, gs)))
        }))
    }

    /// `expandEval`'s records for a conv tactic: the handler Lean runs for its kind, a macro before its expansion
    /// runs, a tactic elaborator that is not builtin once it succeeded.
    fn eval_conv_recorded(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let handler = self.lean_tactic_handler(stx.kind())?;
        if let Some((decl, true)) = handler {
            self.record_extra_mod_use_from_decl(decl, true)?;
        }
        let r = self.eval_conv_core(stx, goals);
        if let (Some((decl, false)), Ok(())) = (handler, &r) {
            self.record_extra_mod_use_from_decl(decl, true)?;
        }
        r
    }

    /// Whether the conv tactic of this kind is one `eval_conv_core` runs itself.
    pub(super) fn conv_native(&self, kind: &str) -> bool {
        const OWN: [&str; 20] = [
            "convSeq", "convSeq1Indented", "convSeqBracketed", "nestedConv", "paren", "skip", "lhs", "rhs", "arg", "enter", "ext", "fun", "congr", "rewrite",
            "convRw__", "convErw__", "unfold", "simp", "change", "whnf",
        ];
        const MORE: [&str; 11] =
            ["nestedTactic", "nestedTacticCore", "convConvSeq", "pattern", "first", "reduce", "zeta", "delta", "dsimp", "clear", "normCast"];
        kind.strip_prefix("Lean.Parser.Tactic.Conv.").is_some_and(|k| OWN.contains(&k) || MORE.contains(&k))
    }

    /// A conv tactic or sequence.
    pub(super) fn eval_conv_core(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if let Some(&g) = goals.iter().find(|&&g| !self.m.is_assigned(g)) {
            self.enter_goal(g);
        }
        let k = stx.kind();
        let kk = &self.k;
        if k == kk.conv_seq {
            return self.eval_conv(&stx.arg(0), goals);
        }
        if k == kk.conv_seq1_indented {
            for (i, c) in stx.arg(0).args().iter().enumerate() {
                if i % 2 == 0 {
                    self.eval_conv(c, goals)?;
                }
            }
            return Ok(());
        }
        if k == kk.conv_seq_bracketed {
            return self.conv_close(&stx.arg(1), goals);
        }
        if k == kk.conv_nested {
            return self.conv_close(&stx.arg(0).arg(1), goals);
        }
        if k == kk.conv_paren {
            return self.eval_conv(&stx.arg(1), goals);
        }
        if k == kk.conv_skip {
            return Ok(());
        }
        if k == kk.conv_lhs {
            return self.conv_arg("lhs", -2, false, goals);
        }
        if k == kk.conv_rhs {
            return self.conv_arg("rhs", -1, false, goals);
        }
        if k == kk.conv_arg {
            return self.conv_arg_stx(&stx.arg(1), goals);
        }
        if k == kk.conv_enter {
            // Lean's `evalEnter`: the state up to `[`, then each step as `arg` or `ext` with the state up to
            // the next `,`.
            let null = kk.null;
            let head = Syntax::node(null, vec![stx.arg(0), stx.arg(1)]);
            self.with_tactic_info(&head, k, goals, |_, _| Ok(()))?;
            let items = stx.arg(2).args().to_vec();
            for i in 0..items.len().div_ceil(2) {
                let enter_arg = &items[2 * i];
                let sep = items.get(2 * i + 1).cloned().unwrap_or_else(Syntax::missing);
                let a = enter_arg.arg(0);
                let step = if a.kind() == self.k.conv_arg_arg {
                    Some(Syntax::node(self.k.conv_arg, vec![Syntax::atom("arg"), a]))
                } else if a.kind() == self.k.binder_ident {
                    Some(Syntax::node(self.k.conv_ext, vec![Syntax::atom("ext"), Syntax::node(null, vec![a])]))
                } else {
                    None
                };
                let node = Syntax::node(null, vec![enter_arg.clone(), sep]);
                self.with_tactic_info(&node, k, goals, |me, gs| {
                    me.with_ref(enter_arg, |me| match &step {
                        Some(step) => me.eval_conv(step, gs),
                        None => Ok(()),
                    })
                })?;
            }
            return Ok(());
        }
        if k == kk.conv_ext {
            if stx.arg(1).nargs() == 0 {
                return self.conv_ext(None, goals);
            }
            for id in stx.arg(1).args() {
                self.conv_ext(id.arg(0).ident_name(), goals)?;
            }
            return Ok(());
        }
        if k == kk.conv_fun {
            return self.conv_fun(goals);
        }
        if k == kk.conv_congr {
            return self.conv_congr_tac(goals);
        }
        if k == kk.conv_rewrite || k == kk.conv_rw || k == kk.conv_erw {
            let erw = k == kk.conv_erw;
            let mut cfg = self.rw_config(&stx.arg(1), goals)?;
            if erw { cfg.transparency = T::Default; }
            return self.with_rw_rules(stx, &stx.arg(2), goals, |me, rule, symm, gs| {
                let g = me.main_goal(gs)?;
                let (lhs, _) = me.conv_sides(g)?;
                let (lhs2, prf, new) = me.with_synthesize(|el| el.elab_rewrite(g, lhs, rule, symm, &cfg))?;
                let new = me.finish_rewrite_goals(new)?;
                me.conv_update_lhs(lhs2, prf, gs)?;
                gs.splice(1..1, new);
                Ok(())
            });
        }
        if k == kk.conv_unfold {
            for id in stx.arg(1).args() {
                self.with_ref(id, |el| {
                    let goal = el.main_goal(goals)?;
                    let (lhs, _) = el.conv_sides(goal)?;
                    let (_, mut ctx) = el.unfold_subject(id, None)?;
                    let result = el.simp_main(&mut ctx, lhs)?;
                    el.conv_apply_simp(result, goals)
                })?;
            }
            return Ok(());
        }
        if k == kk.conv_simp {
            let g = self.main_goal(goals)?;
            let only = stx.arg(3).nargs() > 0;
            let mut ctx = self.simp_ctx(only, &stx.arg(1), &stx.arg(4), super::simp_args::SimpKind::Simp, goals)?;
            ctx.disch = self.discharger(&stx.arg(2));
            let (lhs, _) = self.conv_sides(g)?;
            let r = self.simp_main(&mut ctx, lhs)?;
            return self.conv_apply_simp(r, goals);
        }
        if k == kk.conv_change {
            return self.with_ref(stx, |me| {
                let g = me.main_goal(goals)?;
                let (lhs, _) = me.conv_sides(g)?;
                let mark = me.m.num_mvars() as u32;
                let lhs = me.elab_change(&stx.arg(1), lhs, super::tactic_basic::ChangeError::Change)?;
                let pending = me.fresh_term_mvars(lhs, mark);
                me.log_unassigned_and_abort(&pending)?;
                me.conv_change_lhs(lhs, goals)
            });
        }
        if k == kk.conv_whnf {
            let g = self.main_goal(goals)?;
            let (lhs, _) = self.conv_sides(g)?;
            let lhs2 = self.m.whnf(lhs)?;
            return self.conv_change_lhs(lhs2, goals);
        }
        if k == kk.conv_nested_tactic {
            // Lean's `evalNestedTactic`: the main goal without its conversion annotation, focused.
            let g = self.main_goal(goals)?;
            let t = self.goal_type(g);
            let kind = self.m.n("_lhsGoal");
            let g = match self.annotation(kind, t) {
                Some(eq) => self.replace_target_def_eq(g, eq)?,
                None => g,
            };
            let mut inner = vec![g];
            self.eval_tactic(&stx.arg(2), &mut inner)?;
            self.conv_remark(&mut inner)?;
            goals.splice(0..1, inner);
            return Ok(());
        }
        if k == kk.conv_nested_tactic_core {
            self.eval_tactic(&stx.arg(2), goals)?;
            return self.conv_remark(goals);
        }
        if k == kk.conv_conv_seq {
            let g = self.main_goal(goals)?;
            let (lhs, _) = self.conv_sides(g)?;
            let seq = stx.arg(2);
            let (lhs2, prf) = self.conv_convert(lhs, |me, gs| me.eval_conv(&seq, gs))?;
            return self.conv_update_lhs(lhs2, prf, goals);
        }
        let known = self.m.st_ref().names.builtin_in_force(k);
        match self.m.st_ref().names.display(k).to_string().as_str() {
            _ if !known => {}
            "Lean.Parser.Tactic.Conv.first" => {
                let alternatives = stx.arg(1).args().to_vec();
                for (i, alternative) in alternatives.iter().enumerate() {
                    let seq = alternative.arg(1);
                    if i + 1 == alternatives.len() {
                        return self.eval_conv(&seq, goals);
                    }
                    if self.without_recover(|me| me.backtracking(goals, |me, gs| me.eval_conv(&seq, gs)))?.is_ok() {
                        return Ok(());
                    }
                }
                return err("no alternative of `first`");
            }
            "Lean.Parser.Tactic.Conv.pattern" => return self.conv_pattern(&stx.arg(1), &stx.arg(2), goals),
            "Mathlib.Tactic.Conv.dischargeConv" => return self.conv_discharge(stx, goals),
            // The suggestion it logs is no part of the proof.
            "Mathlib.Tactic.convTry_this__" => return self.eval_conv(&stx.arg(1), goals),
            "Mathlib.Tactic.Abel.abelNFConv" => return self.conv_abel_nf(stx, goals),
            "Mathlib.Tactic.RingNF.ringNFConv" => return self.conv_ring_nf(stx, goals),
            "Mathlib.Tactic.normNumConv" => {
                // `elabNormNumConv`: `"norm_num" cfg only? args?`.
                let g = self.main_goal(goals)?;
                let args = stx.arg(3);
                let args = if args.nargs() > 0 { args.arg(0) } else { args };
                let mut ctx = self.simp_ctx(stx.arg(2).nargs() > 0, &stx.arg(1), &args, super::simp_args::SimpKind::Simp, goals)?;
                ctx.set_norm_num(true);
                let (lhs, _) = self.conv_sides(g)?;
                let r = self.simp_main(&mut ctx, lhs)?;
                return self.conv_apply_simp(r, goals);
            }
            "Mathlib.Tactic.convBeta_reduce" => {
                let g = self.main_goal(goals)?;
                let (lhs, _) = self.conv_sides(g)?;
                let lhs = self.beta_reduce_all(lhs);
                return self.conv_change_lhs(lhs, goals);
            }
            kind => {
                if let Some(kind) = kind.strip_prefix("Lean.Parser.Tactic.Conv.").map(str::to_string)
                    && let Some(r) = self.conv_more(&kind, stx, goals)
                {
                    return r;
                }
            }
        }
        // `expandEval`: the module's own tactic macros are the latest of their kinds.
        let scope = self.command_scope;
        if let Some(x) = self.module_macros_for(k).into_iter().find_map(|m| self.expand_module_macro_at(&m, stx, scope)) {
            return self.eval_tactic(&x, goals);
        }
        if let Some(r) = self.lean_meta_tactic(stx, goals) {
            return r;
        }
        let msg = format!("Tactic `{}` has not been implemented", self.m.st_ref().names.display(k));
        self.with_ref(stx, |_| err(msg))
    }

    /// Mathlib's `discharge (=> tac)?`: the left side, a proposition, becomes `True` by a proof of it.
    fn conv_discharge(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (lhs, rhs) = self.conv_sides(g)?;
        if !self.m.is_prop(lhs)? {
            return err("target is not a proposition");
        }
        let E::MVar(rhs) = self.m.st_ref().get(rhs) else { return err("conv: invalid conv goal") };
        let truth = self.mk_const_app("True", &[], &[]);
        self.m.assign(rhs, truth);
        let proof = self.m.new_mvar(lhs, MKind::Natural);
        let whole = self.mk_const_app("eq_true", &[], &[lhs, proof]);
        self.m.assign(g, whole);
        let proof = self.mvar_id(proof);
        let tac = stx.arg(1);
        if tac.nargs() == 0 {
            goals[0] = proof;
            return Ok(());
        }
        let mut inner = vec![proof];
        self.eval_tactic(&tac.arg(1), &mut inner)?;
        self.prune(&mut inner);
        if !inner.is_empty() {
            return err("unsolved goals");
        }
        goals.remove(0);
        Ok(())
    }

    /// `pattern (occs := …)? p`: the parts of the left side that `p` matches as the goals.
    fn conv_pattern(&mut self, occs: &Syntax, p: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let pattern = self.elab_pattern(p)?;
        let (lhs, rhs) = self.conv_sides(g)?;
        let occs = if occs.nargs() == 0 {
            Some(vec![(0, 0)])
        } else {
            let (all, some) = (self.m.n("Lean.Parser.Tactic.Conv.occsWildcard"), self.m.n("Lean.Parser.Tactic.Conv.occsIndexed"));
            let list = occs.arg(0).args().iter().find(|a| a.kind() == all || a.kind() == some).cloned();
            let Some(list) = list else { return Err(super::lean_meta::unsupported("the occurrences of `pattern`")) };
            if list.kind() == all {
                None
            } else {
                let mut ids = Vec::new();
                for (i, id) in list.arg(0).args().iter().enumerate() {
                    match self.syntax_nat_lit(id) {
                        Some(n) => match usize::try_from(n).unwrap_or(usize::MAX) {
                            0 => return err("positive integer expected"),
                            n => ids.push((n - 1, i)),
                        },
                        None => return Err(super::lean_meta::unsupported("the occurrences of `pattern`")),
                    }
                }
                ids.sort();
                if ids.windows(2).any(|w| w[0].0 == w[1].0) {
                    return err("occurrence list is not distinct");
                }
                Some(ids)
            }
        };
        let cfg = super::simp::SimpCfg { memoize: occs.is_none(), fail_if_unchanged: false, ..super::simp::SimpCfg::neutral() };
        let mut ctx = super::simp::SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        let search = Arc::new(RefCell::new(PatternSearch { pattern, occs, seen: 0, found: Vec::new() }));
        ctx.set_tool(super::simp::ToolStep::Pattern(search.clone()));
        let r = self.simp_main(&mut ctx, lhs)?;
        let mut search = search.borrow_mut();
        let missing = search.occs.as_ref().map_or(search.found.is_empty(), |o| search.found.len() < o.len());
        if missing {
            return err("`pattern` conv tactic failed, pattern was not found");
        }
        search.found.sort();
        let new = search.found.iter().map(|f| f.1).collect::<Vec<_>>();
        let proof = match r.proof {
            Some(p) => p,
            None => self.mk_eq_refl(r.expr)?,
        };
        let rhs = self.mvar_id(rhs);
        self.m.assign(rhs, r.expr);
        self.m.assign(g, proof);
        goals.splice(0..1, new);
        Ok(())
    }

    /// `pre` of the conv tactic `pattern`.
    pub(super) fn conv_pattern_step(&mut self, search: &RefCell<PatternSearch>, e: Expr) -> R<super::simp::Step> {
        use super::simp::Step;
        let (pattern, done) = {
            let s = search.borrow();
            (s.pattern, s.occs.as_ref().is_some_and(|o| s.found.len() == o.len()))
        };
        if done {
            return Ok(Step::Done(SRes::same(e)));
        }
        // `matchPattern?`.
        let found = self.with_new_mctx_depth(|me| {
            me.with_transparency(T::Reducible, |me| {
                let p = me.open_pattern(pattern);
                let head = me.conv_head(p);
                let (mut f, mut extra) = (e, Vec::new());
                loop {
                    if me.conv_head(f) != head {
                        return Ok(None);
                    }
                    if me.m.is_def_eq(p, f).unwrap_or(false) {
                        extra.reverse();
                        return Ok(Some((f, extra)));
                    }
                    let E::App(g, a) = me.m.st_ref().get(f) else { return Ok(None) };
                    extra.push(a);
                    f = g;
                }
            })
        })?;
        let Some((f, extra)) = found else { return Ok(Step::Continue(None)) };
        let at = {
            let mut s = search.borrow_mut();
            let i = s.seen;
            s.seen += 1;
            match &s.occs {
                None => Some(i),
                Some(o) => o.get(s.found.len()).filter(|o| o.0 == i).map(|o| o.1),
            }
        };
        let Some(at) = at else { return Ok(Step::Continue(None)) };
        let (rhs, mut proof) = self.conv_goal_for(f)?;
        let goal = self.mvar_id(proof);
        search.borrow_mut().found.push((at, goal));
        let mut lhs = (f, rhs);
        for a in extra {
            proof = self.mk_congr_fun(proof, a)?;
            lhs = (self.m.st().app(lhs.0, a), self.m.st().app(lhs.1, a));
        }
        Ok(Step::Done(SRes::new(lhs.1, Some(proof))))
    }

    /// `Expr.toHeadIndex`.
    fn conv_head(&mut self, e: Expr) -> (u8, u32, u32) {
        let mut e = e;
        loop {
            let f = self.m.st_ref().app_fn(e);
            return match self.m.st_ref().get(f) {
                E::MData(_, b) => {
                    e = b;
                    continue;
                }
                E::Const(c, _) => (0, c.0, 0),
                E::FVar(x) => (1, x, 0),
                E::MVar(x) => (2, x, 0),
                E::Proj(n, crate::expr::ProjIndex::Small(i) | crate::expr::ProjIndex::Big(i), _) => (3, n.0, i),
                E::Sort(_) => (4, 0, 0),
                E::Lam(..) => (5, 0, 0),
                E::Pi(..) => (6, 0, 0),
                E::Let(_, _, v, b, _) => {
                    e = self.m.st().instantiate1(b, v);
                    continue;
                }
                _ => (7, f.0, 0),
            };
        }
    }

    /// Lean's `extCore`: enter a function, forall, or let body.
    fn conv_ext(&mut self, name: Option<Name>, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (lhs, rhs) = self.conv_sides(g)?;
        let lhs = self.cleanup_annotations(lhs);
        if let E::Pi(n, bi, d, b) = self.m.st_ref().get(lhs) {
            let saved = self.m.lctx();
            let r = (|| {
                let p = self.m.st().lam(n, bi, d, b);
                let n = self.intro_name(name, n);
                let a = self.m.push_local(n, d, None, bi, false);
                let pa = self.m.st().instantiate1(b, a);
                let (qa, ng) = self.conv_goal_for(pa)?;
                let q = self.m.mk_lambda(&[a], qa)?;
                let h = self.m.mk_lambda(&[a], ng)?;
                let rhs2 = self.m.mk_forall(&[a], qa)?;
                self.conv_resolve_rhs("ext", rhs, rhs2)?;
                let u = self.m.get_level(d)?;
                let proof = self.mk_const_app("forall_congr", &[u], &[d, p, q, h]);
                self.m.assign(g, proof);
                goals[0] = self.mvar_id(ng);
                Ok(())
            })();
            self.m.set_lctx(saved);
            return r;
        }
        if let E::Let(n, d, v, b, _) = self.m.st_ref().get(lhs) {
            let saved = self.m.lctx();
            let r = (|| {
                let bi = crate::expr::BI::Default;
                let f = self.m.st().lam(n, bi, d, b);
                if !self.m.is_type_correct(f) {
                    return err("failed to abstract let-expression, result is not type correct");
                }
                let a = self.m.push_local(n, d, None, bi, false);
                let body = self.m.st().instantiate1(b, a);
                let ty = self.m.infer(body)?;
                let beta = self.m.mk_lambda(&[a], ty)?;
                let rb = self.m.new_mvar(ty, MKind::Natural);
                let f2 = self.m.mk_lambda(&[a], rb)?;
                let E::Lam(_, _, _, rb) = self.m.st_ref().get(f2) else { unreachable!() };
                let rhs2 = self.m.st().mk(E::Let(n, d, v, rb, false));
                if !self.m.is_def_eq(rhs, rhs2)? {
                    return err("failed to go inside let-declaration, type error");
                }
                self.m.set_lctx(saved.clone());
                let a = self.m.push_local(n, d, None, bi, false);
                let lb = self.m.st().instantiate1(b, a);
                let rb = self.m.st().instantiate1(rb, a);
                let eq = self.conv_eq(lb, rb)?;
                let ng = self.new_goal_of(g, eq);
                let h = self.m.mk_lambda(&[a], ng)?;
                let u = self.m.get_level(d)?;
                let ty = self.m.infer(lb)?;
                let w = self.m.get_level(ty)?;
                let proof = self.mk_const_app("let_body_congr", &[u, w], &[d, beta, f, f2, v, h]);
                self.m.assign(g, proof);
                goals[0] = self.mvar_id(ng);
                Ok(())
            })();
            self.m.set_lctx(saved);
            return r;
        }
        let ty = self.m.infer(lhs)?;
        let ty = self.whnf_d(ty)?;
        if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
            return self.throw_msg(md!["invalid `ext` conv tactic, function or arrow expected", MsgData::indent_d(md![MsgData::Expr(lhs), " : ", MsgData::Expr(ty)])]);
        }
        let funext = self.m.n("funext");
        let mut inner = vec![g];
        self.apply_const_pub(funext, &mut inner)?;
        if inner.len() != 1 {
            return err("'apply funext' unexpected result");
        }
        let h = self.intro1(inner[0], name)?;
        inner[0] = self.conv_mark(h)?;
        goals.splice(0..1, inner);
        Ok(())
    }

    /// Lean's `elabArg`: `arg @? -? i`, with `arg 0` the function (`congrFunN`).
    fn conv_arg_stx(&mut self, a: &Syntax, goals: &mut Goals) -> R<()> {
        let explicit = a.arg(0).nargs() > 0;
        let neg = a.arg(1).nargs() > 0;
        let Some(i) = a.arg(2).arg(0).atom_val().and_then(|n| n.parse::<i64>().ok()) else { return err("conv arg: index expected") };
        let i = if neg { -i } else { i };
        if i == 0 {
            return self.conv_fun_n(goals);
        }
        self.conv_arg("arg", i, explicit, goals)
    }

    /// Lean's `congrFunN`: `arg 0` selects the function of an application.
    fn conv_fun_n(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (lhs, rhs) = self.conv_sides(g)?;
        let lhs = self.cleanup_annotations(lhs);
        if !matches!(self.m.st_ref().get(lhs), E::App(..)) {
            return self.throw_msg(md!["invalid `arg 0` conv tactic, application expected", MsgData::indent_expr(lhs)]);
        }
        let (f, xs) = self.m.st_ref().app_args(lhs);
        let (f2, next) = self.conv_goal_for(f)?;
        let mut proof = next;
        for &x in &xs {
            proof = self.mk_congr_fun(proof, x)?;
        }
        self.m.assign(g, proof);
        let rhs2 = self.m.st().apps(f2, &xs);
        self.conv_resolve_rhs("arg 0", rhs, rhs2)?;
        goals[0] = self.mvar_id(next);
        Ok(())
    }

    /// Lean's conv `fun`: select the function of an application `f a`.
    fn conv_fun(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (lhs, rhs) = self.conv_sides(g)?;
        let lhs = self.cleanup_annotations(lhs);
        let E::App(f, a) = self.m.st_ref().get(lhs) else {
            return self.throw_msg(md!["invalid `fun` conv tactic, application expected", MsgData::indent_expr(lhs)]);
        };
        let (f2, next) = self.conv_goal_for(f)?;
        let proof = self.mk_congr_fun(next, a)?;
        self.m.assign(g, proof);
        let rhs2 = self.m.st().app(f2, a);
        self.conv_resolve_rhs("fun", rhs, rhs2)?;
        goals[0] = self.mvar_id(next);
        Ok(())
    }

    /// Lean's `congrArgN`: select a forall's domain or codomain, or an application's
    /// `i`-th argument (explicit ones unless `explicit`), counted from the end when negative.
    fn conv_arg(&mut self, tactic: &str, i: i64, explicit: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (lhs, rhs) = self.conv_sides(g)?;
        let lhs = self.cleanup_annotations(lhs);
        if let E::Pi(n, bi, d, b) = self.m.st_ref().get(lhs) {
            if !(1..=2).contains(&i.abs()) {
                return self.throw_msg(md![format!("invalid `{tactic}` conv tactic, index is out of bounds for pi type")]);
            }
            let binder = crate::expr::BI::Default;
            let (proof, next) = if i == 1 || i == -2 {
                let (d2, next) = self.conv_goal_for(d)?;
                if !self.m.st_ref().has_loose_bvar(b, 0) {
                    let refl = self.mk_eq_refl(b)?;
                    let proof = self.mk_app_m("implies_congr", &[next, refl])?;
                    self.m.assign(g, proof);
                    let rhs2 = self.m.st().pi(n, bi, d2, b);
                    self.conv_resolve_rhs(tactic, rhs, rhs2)?;
                    goals[0] = self.mvar_id(next);
                    return Ok(());
                }
                if !self.m.is_prop(b)? || !self.m.is_prop(lhs)? {
                    return self.throw_msg(md![format!("`{tactic}` conv tactic failed, cannot select domain")]);
                }
                let pred = self.m.st().lam(n, binder, d, b);
                (self.mk_app_m("forall_prop_congr_dom", &[next, pred])?, next)
            } else {
                let saved = self.m.lctx();
                let r: R<_> = (|| {
                    let name = self.intro_name(None, n);
                    let a = self.m.push_local(name, d, None, binder, false);
                    let qa = self.m.st().instantiate1(b, a);
                    let (qb, next) = self.conv_goal_for(qa)?;
                    let p = self.m.st().lam(n, binder, d, b);
                    let q = self.m.mk_lambda(&[a], qb)?;
                    let h = self.m.mk_lambda(&[a], next)?;
                    let u = self.m.get_level(d)?;
                    let v = self.m.get_level(qa)?;
                    Ok((self.mk_const_app("pi_congr", &[u, v], &[d, p, q, h]), next))
                })();
                self.m.set_lctx(saved);
                r?
            };
            self.conv_resolve_from_proof(tactic, rhs, proof)?;
            self.m.assign(g, proof);
            goals[0] = self.mvar_id(next);
            return Ok(());
        }
        if !matches!(self.m.st_ref().get(lhs), E::App(..)) {
            return self.throw_msg(md![format!("invalid `{tactic}` conv tactic, application or implication expected"), MsgData::indent_expr(lhs)]);
        }
        let (f, xs) = self.m.st_ref().app_args(lhs);
        let idxs: Vec<usize> = if explicit {
            (0..xs.len()).collect()
        } else {
            let mut ft = self.m.infer(f)?;
            let mut out = Vec::new();
            for (k, &x) in xs.iter().enumerate() {
                if !matches!(self.m.st_ref().get(ft), E::Pi(..)) {
                    ft = self.with_transparency(T::All, |me| Ok(me.m.whnf(ft)?))?;
                }
                let E::Pi(_, bi, _, b) = self.m.st_ref().get(ft) else { return err("conv arg: function expected") };
                if bi == crate::expr::BI::Default {
                    out.push(k);
                }
                ft = self.m.st().instantiate1(b, x);
            }
            out
        };
        let n = idxs.len() as i64;
        let j = if i > 0 { i - 1 } else { i + n };
        if j < 0 || j >= n {
            let what = if explicit { "argument(s)" } else { "explicit argument(s)" };
            return self.throw_msg(md![format!("invalid `{tactic}` tactic, application has {n} {what} but the index is out of bounds")]);
        }
        let idx = idxs[j as usize];
        let f2 = self.m.st().apps(f, &xs[..idx]);
        let tag = self.m.mdecl(g).user_name;
        let (proof, new) = self.conv_congr(tactic, f2, &xs[idx..], true, tag)?;
        self.conv_resolve_from_proof(tactic, rhs, proof)?;
        self.m.assign(g, proof);
        let new: Vec<u32> = new.into_iter().map(|h| self.mvar_id(h)).collect();
        goals.splice(0..1, new);
        Ok(())
    }

    /// Lean's conv `congr`: `implies_congr` on an implication, else a conversion goal for each
    /// explicit argument of an application.
    fn conv_congr_tac(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (lhs, rhs) = self.conv_sides(g)?;
        let lhs = self.cleanup_annotations(lhs);
        if let E::Pi(_, _, d, b) = self.m.st_ref().get(lhs)
            && !self.m.st_ref().has_loose_bvar(b, 0)
            && self.m.is_prop(d)?
            && self.m.is_prop(b)?
        {
            let implies_congr = self.m.n("implies_congr");
            let mut inner = vec![g];
            self.apply_const_pub(implies_congr, &mut inner)?;
            let &[g1, g2, _, _] = inner.as_slice() else { return err("'apply implies_congr' unexpected result") };
            let g1 = self.conv_mark(g1)?;
            let g2 = self.conv_mark(g2)?;
            goals.splice(0..1, [g1, g2]);
            return Ok(());
        }
        if !matches!(self.m.st_ref().get(lhs), E::App(..)) {
            return self.throw_msg(md!["invalid `congr` conv tactic, application or implication expected", MsgData::indent_expr(lhs)]);
        }
        let (f, xs) = self.m.st_ref().app_args(lhs);
        let tag = self.m.mdecl(g).user_name;
        let (proof, new) = self.conv_congr("congr", f, &xs, false, tag)?;
        self.conv_resolve_from_proof("congr", rhs, proof)?;
        self.m.assign(g, proof);
        let new: Vec<u32> = new.into_iter().map(|h| self.mvar_id(h)).collect();
        goals.splice(0..1, new);
        Ok(())
    }

    /// Lean's `markAsConvGoal`: `g` with its target annotated as a conversion goal.
    fn conv_mark(&mut self, g: u32) -> R<u32> {
        let t = self.goal_type(g);
        let kind = self.m.n("_lhsGoal");
        if self.annotation(kind, t).is_some() {
            return Ok(g);
        }
        let t = self.mk_lhs_goal(t)?;
        self.replace_target_def_eq(g, t)
    }

    /// Lean's `mkLHSGoal`: the equality `t` (in weak head normal form unless it is one) annotated as a
    /// conversion goal.
    fn mk_lhs_goal(&mut self, t: Expr) -> R<Expr> {
        let t = if self.eq_args(t).is_some() { t } else { self.m.whnf(t)? };
        let kind = self.m.n("_lhsGoal");
        Ok(self.mk_annotation(kind, t))
    }

    /// Lean's `remarkAsConvGoal`: each unsolved goal `⊢ a = ?m …` marked as a conversion goal.
    fn conv_remark(&mut self, goals: &mut Goals) -> R<()> {
        self.prune(goals);
        for i in 0..goals.len() {
            let g = goals[i];
            let t = self.goal_type(g);
            let Some((_, _, rhs)) = self.match_eq(t)? else { continue };
            let head = self.m.st_ref().app_fn(rhs);
            if matches!(self.m.st_ref().get(head), E::MVar(_)) {
                let t = self.mk_lhs_goal(t)?;
                goals[i] = self.replace_target_def_eq(g, t)?;
            }
        }
        Ok(())
    }

    /// Lean's `resolveRhs`: the conversion goal's `?rhs` unified with the selected right-hand side.
    fn conv_resolve_rhs(&mut self, tactic: &str, rhs: Expr, rhs2: Expr) -> R<()> {
        if !self.is_def_eq_guarded(rhs, rhs2) {
            return self.throw_msg(md![
                format!("invalid `{tactic}` conv tactic, failed to resolve"),
                MsgData::indent_expr(rhs),
                "\n=?=",
                MsgData::indent_expr(rhs2)
            ]);
        }
        Ok(())
    }

    /// Lean's `resolveRhsFromProof`: `resolveRhs` with the right-hand side of `proof`'s equality.
    pub(super) fn conv_resolve_from_proof(&mut self, tactic: &str, rhs: Expr, proof: Expr) -> R<()> {
        let ty = self.m.infer(proof)?;
        let ty = self.m.whnf(ty)?;
        let Some((_, _, rhs2)) = self.eq_args(ty) else {
            return self.throw_msg(md![format!("`{tactic}` conv tactic failed, equality expected")]);
        };
        self.conv_resolve_rhs(tactic, rhs, rhs2)
    }
}
