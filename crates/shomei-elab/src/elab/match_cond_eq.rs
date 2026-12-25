//! Conditional and generalized equations for a match alternative (Lean's `Match.proveCondEqThm`).
use super::Elab;
use super::tactic::Goals;
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::meta::{Ctx, MKind, R, err, msg_data::MsgData};
use crate::name::Name;

impl<C: Core> Elab<C> {
    pub(super) fn prove_cond_eq_thm(&mut self, matcher: Name, ty: Expr, heq_pos: usize, heq_num: usize) -> R<Expr> {
        let saved = self.m.lctx();
        self.m.set_lctx(Ctx::default());
        let result = (|| {
            let ty = self.m.instantiate_mvars(ty);
            let root = self.m.new_mvar(ty, MKind::SyntheticOpaque);
            let mut goal = self.mvar_id(root);
            if heq_num > 0 {
                goal = self.intro_n(goal, heq_pos, &[], false, false)?.1;
                for _ in 0..heq_num {
                    goal = self.intro_subst_eq(goal, false)?.1;
                }
            }
            let goal = self.intros(goal)?;
            let mut gs = vec![goal];
            if self.backtracking(&mut gs, |me, gs| me.tac_eq_refl(gs))?.is_err() {
                let label = self.m.st_ref().names.display(matcher).to_string();
                self.delta_target(&[matcher], &label, &mut gs)?;
                let g = self.heq_of_eq(gs[0])?;
                // An explicit stack visits subgoals in the same order as subgoals.forM.
                let mut pending = vec![(g, 0u32)];
                while let Some((g, depth)) = pending.pop() {
                    let limit = self.m.opts().max_rec_depth;
                    if limit != 0 && depth >= limit { return err("maximum recursion depth has been reached"); }
                    if !self.m.tick() { return Err(self.m.limit_error("proveCondEqThm")); }
                    let next = self.conditional_equation_step(g, matcher)?;
                    pending.extend(next.into_iter().rev().map(|g| (g, depth + 1)));
                }
            }
            Ok(self.m.instantiate_mvars(root))
        })();
        self.m.set_lctx(saved);
        result
    }

    fn conditional_equation_step(&mut self, g: u32, matcher: Name) -> R<Goals> {
        let target = self.goal_type(g);
        let Some((_, original_lhs, rhs)) = self.match_eq(target)? else {
            return self.throw_tactic_ex("modifyTargetEqLHS", g, crate::md!["equality expected", crate::meta::msg_data::MsgData::Indent(target)]);
        };
        let lhs = self.m.whnf_core(original_lhs)?;
        let g = if lhs == original_lhs { g } else {
            let normalized = self.mk_eq(lhs, rhs)?;
            let ng = self.new_goal_of(g, normalized);
            self.m.assign(g, ng);
            self.mvar_id(ng)
        };
        let mut gs = vec![g];
        if self.backtracking(&mut gs, |me, gs| me.tac_eq_refl(gs))?.is_ok() { return Ok(gs); }
        if self.backtracking(&mut gs, |me, gs| {
            if !me.contradiction_with_gen_diseq(g, true)? { return err("contradiction failed"); }
            gs.clear();
            Ok(())
        })?.is_ok() { return Ok(gs); }
        let offset = self.m.n("Nat.Internal.elimOffset");
        let target = self.goal_type(g);
        if self.mentions_any(target, &[offset]) {
            self.delta_target(&[offset], "Nat.Internal.elimOffset", &mut gs)?;
            return Ok(gs);
        }
        if let Some(x) = self.stuck_rec_major(lhs)
            && self.backtracking(&mut gs, |me, gs| {
                *gs = me.meta_cases(g, x, &[], false, None)?.into_iter().map(|s| s.g).collect();
                Ok(())
            })?.is_ok()
        { return Ok(gs); }
        if let Some(info) = self.m.st_ref().head_const(lhs).and_then(|n| self.m.info().sparse_cases_on.get(&n)).map(|s| s.to_owned())
            && self.backtracking(&mut gs, |me, gs| { *gs = me.sparse_equation_goals(g, lhs, &info)?; Ok(()) })?.is_ok()
        { return Ok(gs); }
        let ite = self.m.k().ite;
        let dite = self.m.k().dite;
        if self.mentions_any(target, &[ite, dite]) {
            if self.backtracking(&mut gs, |me, gs| me.simplify_or_split_if(g, gs))?.is_ok() {
                return Ok(gs);
            }
        } else {
            // `simpIfTarget` without a conditional rewrites nothing, but its simp pass realizes the congruence
            // theorems it visits.
            self.realize_simp_congrs(target, super::congr_simp::MatcherStop::None)?;
        }
        self.goal_type(g);
        for h in self.m.ctx_fvars(self.m.lctx()) {
            let ty = self.m.fdecl(h).ty;
            if let Some((_, x, rhs)) = self.match_eq(ty)?
                && let E::FVar(x) = self.m.st_ref().get(x)
                && !self.depends_on(rhs, x)
                && self.backtracking(&mut gs, |me, gs| { gs[0] = me.subst(g, x)?; Ok(()) })?.is_ok()
            { return Ok(gs); }
        }
        self.throw_msg(crate::md![
            "failed to generate equality theorems for `match` expression `", MsgData::Name(matcher), "`\n", MsgData::Goal(g),
        ])
    }

    /// `simpIfTarget`, or when it changes nothing `splitIfTarget?` with the hypothesis of the first goal substituted
    /// when it can be (`trySubst`).
    fn simplify_or_split_if(&mut self, g: u32, goals: &mut Goals) -> R<()> {
        let next = self.simp_if_goal(g, None, true, true)?;
        if next != g {
            *goals = vec![next];
            return Ok(());
        }
        let Some(split) = self.split_if_target(g, true)? else { return err("splitIf failed") };
        let &[pos, neg] = &split[..] else { return err("splitIf failed") };
        self.goal_type(pos);
        let mut first = vec![pos];
        if let Some(&h) = self.m.ctx_fvars(self.m.lctx()).last() {
            let _ = self.backtracking(&mut first, |me, gs| {
                gs[0] = me.subst(pos, h)?;
                Ok(())
            })?;
        }
        *goals = vec![first[0], neg];
        Ok(())
    }

    /// `casesOnStuckLHS.findFVar?` follows projections to the major premise of the head recursor.
    pub(super) fn stuck_rec_major(&mut self, mut lhs: Expr) -> Option<u32> {
        loop {
            let (f, args) = self.m.st_ref().app_args(lhs);
            match self.m.st_ref().get(f) {
                E::Proj(_, _, e) => lhs = e,
                E::Const(n, _) => {
                    if let Some(proj) = self.m.info().projections.get(&n) {
                        lhs = *args.get(proj.nparams as usize)?;
                    } else {
                        let Kind::Rec { nparams, nindices, nmotives, nminors, .. } = self.m.const_kind(n)? else { return None };
                        let mut major = *args.get((nparams + nindices + nmotives + nminors) as usize)?;
                        while let E::MData(_, body) = self.m.st_ref().get(major) { major = body; }
                        return match self.m.st_ref().get(major) { E::FVar(x) => Some(x), _ => None };
                    }
                }
                _ => return None,
            }
        }
    }

    fn sparse_equation_goals(&mut self, g: u32, lhs: Expr, info: &crate::info::SparseCasesOnInfo) -> R<Goals> {
        let (_, args) = self.m.st_ref().app_args(lhs);
        if args.len() < info.arity as usize { return err("not enough arguments for sparse casesOn"); }
        let major = args[info.major_pos as usize];
        if let Some(ctor) = self.m.is_constructor_app(major) {
            if info.ctors.contains(&ctor) { return self.unfold_sparse_lhs(g); }
            let Some(Kind::Ctor { cidx, .. }) = self.m.const_kind(ctor) else { return err("constructor expected") };
            let cidx = *cidx as u64;
            let i = self.m.st().nat_lit(cidx);
            let indices: Vec<usize> = info.ctors.iter().map(|&n| match self.m.const_kind(n) {
                Some(Kind::Ctor { cidx, .. }) => Ok(*cidx as usize),
                _ => err("constructor expected"),
            }).collect::<R<_>>()?;
            let h = self.mk_has_not_bit_proof(i, &indices)?;
            return self.rewrite_sparse_else(g, info, h);
        }
        let E::FVar(x) = self.m.st_ref().get(major) else { return err("sparse casesOn major is not a free variable") };
        let mut goals = Vec::new();
        for s in self.meta_cases(g, x, &[], false, Some(&info.ctors))? {
            if s.ctor.is_some() {
                goals.extend(self.unfold_sparse_lhs(s.g)?);
            } else {
                let [h] = s.fields[..] else { return err("expected one field in catch-all branch") };
                goals.extend(self.rewrite_sparse_else(s.g, info, h)?);
            }
        }
        Ok(goals)
    }

    fn unfold_sparse_lhs(&mut self, g: u32) -> R<Goals> {
        let target = self.goal_type(g);
        let Some((_, lhs, rhs)) = self.match_eq(target)? else { return err("equality expected") };
        let Some(lhs) = self.m.unfold_definition(lhs)? else { return err("could not unfold sparse casesOn") };
        let target = self.mk_eq(lhs, rhs)?;
        let ng = self.new_goal_of(g, target);
        self.m.assign(g, ng);
        Ok(vec![self.mvar_id(ng)])
    }

    fn rewrite_sparse_else(&mut self, g: u32, info: &crate::info::SparseCasesOnInfo, h: Expr) -> R<Goals> {
        let target = self.goal_type(g);
        let Some((_, lhs, _)) = self.match_eq(target)? else { return err("equality expected") };
        let (f, args) = self.m.st_ref().app_args(lhs);
        if args.len() < info.arity as usize { return err("not enough arguments for sparse casesOn"); }
        let E::Const(n, us) = self.m.st_ref().get(f) else { return err("expected a sparse casesOn") };
        let else_eq = self.m.st().names.str(n, "else_eq");
        self.realize_reserved(else_eq)?;
        let c = self.m.st().cnst_l(else_eq, us);
        let h_eq = self.m.st().apps(c, &args[..info.arity as usize]);
        let h_eq = self.m.st().app(h_eq, h);
        let mut gs = vec![g];
        let (next, proof, holes) = self.rewrite_core(g, target, h_eq, false, &Default::default())?;
        let holes = self.finish_rewrite_goals(holes)?;
        self.replace_target_eq(g, next, proof, holes, &mut gs)?;
        Ok(gs)
    }
}
