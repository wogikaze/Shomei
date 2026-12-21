//! Lean's `Meta/Match/SolveOverlap`: the proofs of a splitter's overlap hypotheses, that an earlier alternative
//! does not match.
use super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use rustc_hash::{FxHashMap, FxHashSet};

impl<C: Core> Elab<C> {
    /// Lean's `solveOverlap`: the binders introduced, then `contradictionQuick`, `injectionAny` and `substVars` until
    /// the goal closes.
    pub(super) fn solve_overlap(&mut self, g: u32) -> R<()> {
        let g = self.intros(g)?;
        let mut g = g;
        let mut forbidden = FxHashSet::default();
        loop {
            if self.contradiction_quick(g)? {
                return Ok(());
            }
            match self.injection_any(g, &forbidden)? {
                InjectionAny::Solved => return Ok(()),
                InjectionAny::Subgoal(h, g2) => {
                    forbidden.insert(h);
                    g = g2;
                }
                InjectionAny::Failed => {
                    let g2 = self.subst_vars(g)?;
                    if g2 == g {
                        if self.contradiction_core(g)? {
                            return Ok(());
                        }
                        self.goal_type(g);
                        return self.throw_msg(crate::md!["failed to solve overlap assumption, unsolved subgoal", crate::meta::msg_data::MsgData::indent_d(crate::meta::msg_data::MsgData::Goal(g))]);
                    }
                    g = g2;
                }
            }
        }
    }

    /// Lean's `contradictionQuick`: a hypothesis `p` and one `¬p` with `p` structurally equal.
    fn contradiction_quick(&mut self, g: u32) -> R<bool> {
        let target = self.goal_type(g);
        let mut pos: FxHashMap<Expr, u32> = FxHashMap::default();
        let mut neg: FxHashMap<Expr, u32> = FxHashMap::default();
        for x in self.m.ctx_fvars(self.m.lctx()) {
            let t = self.m.fdecl(x).ty;
            let t = self.m.instantiate_mvars(t);
            if let Some(p) = self.match_not(t)? {
                if let Some(&y) = pos.get(&p) {
                    self.close_absurd(g, target, y, x)?;
                    return Ok(true);
                }
                neg.insert(p, x);
            }
            if self.m.is_prop(t)? {
                if let Some(&y) = neg.get(&t) {
                    self.close_absurd(g, target, x, y)?;
                    return Ok(true);
                }
                pos.insert(t, x);
            }
        }
        Ok(false)
    }

    /// `g := absurd hp hnp` (Lean's `mkAbsurd`).
    fn close_absurd(&mut self, g: u32, target: Expr, hp: u32, hnp: u32) -> R<()> {
        let (hp, hnp) = (self.m.st().fvar(hp), self.m.st().fvar(hnp));
        let p = self.m.infer(hp)?;
        let u = self.m.get_level(target)?;
        let v = self.mk_const_app("absurd", &[u], &[p, target, hp, hnp]);
        self.m.assign(g, v);
        Ok(())
    }

    /// Lean's `injectionAny`: `injection` on the first equation (an `HEq` within one type included) outside
    /// `forbidden` whose sides differ and are not both literals.
    fn injection_any(&mut self, g: u32, forbidden: &FxHashSet<u32>) -> R<InjectionAny> {
        self.goal_type(g);
        for x in self.m.ctx_fvars(self.m.lctx()) {
            if forbidden.contains(&x) {
                continue;
            }
            let t = self.m.fdecl(x).ty;
            let Some((lhs, rhs)) = self.injection_any_candidate(t)? else { continue };
            if self.m.is_def_eq(lhs, rhs)? {
                continue;
            }
            let (l, r) = (self.m.whnf(lhs)?, self.m.whnf(rhs)?);
            let raw_nat = |e: E| matches!(e, E::Nat(_) | E::BigNat(_));
            if raw_nat(self.m.st_ref().get(l)) && raw_nat(self.m.st_ref().get(r)) {
                continue;
            }
            let s = self.save_elab();
            let lctx = self.m.lctx();
            match self.injection(g, x) {
                Ok(None) => return Ok(InjectionAny::Solved),
                Ok(Some(g2)) => return Ok(InjectionAny::Subgoal(x, g2)),
                Err(_) => {
                    self.restore_elab(&s);
                    self.m.set_lctx(lctx);
                    self.goal_type(g);
                }
            }
        }
        Ok(InjectionAny::Failed)
    }

    /// Lean's `injectionAnyCandidate?`.
    fn injection_any_candidate(&mut self, t: Expr) -> R<Option<(Expr, Expr)>> {
        if let Some((_, l, r)) = self.match_eq(t)? {
            return Ok(Some((l, r)));
        }
        if let Some((a, l, b, r)) = self.match_heq(t)?
            && self.m.is_def_eq(a, b)?
        {
            return Ok(Some((l, r)));
        }
        Ok(None)
    }

    /// `(α, a, β, b)` of `HEq a b`.
    pub(super) fn match_heq(&mut self, t: Expr) -> R<Option<(Expr, Expr, Expr, Expr)>> {
        let t = self.m.whnf_r(t)?;
        let (f, args) = self.m.st_ref().app_args(t);
        Ok((self.m.st_ref().const_name(f) == Some(self.m.n("HEq")) && args.len() == 4).then(|| (args[0], args[1], args[2], args[3])))
    }

    /// Lean's `MVarId.injection`: `injectionCore` on `h`, the field equations introduced (an `HEq` within one type as
    /// an `Eq`) and `h` cleared if possible; `None` when the constructors differ.
    fn injection(&mut self, g: u32, h: u32) -> R<Option<u32>> {
        let Some((mut g, k)) = self.injection_core(g, h)? else { return Ok(None) };
        for _ in 0..k {
            let (xs, g2) = self.intro_n(g, 1, &[], false, false)?;
            g = g2;
            let x = xs[0];
            let (xn, xt) = {
                let d = self.m.fdecl(x);
                (d.name, d.ty)
            };
            if let Some((a, l, b, r)) = self.match_heq(xt)?
                && self.m.is_def_eq(a, b)?
            {
                let xe = self.m.st().fvar(x);
                let u = self.m.get_level(a)?;
                let pf = self.mk_const_app("eq_of_heq", &[u], &[a, l, r, xe]);
                let eq = self.mk_eq(l, r)?;
                let g2 = self.assert_hyp(g, xn, eq, pf)?;
                let (_, g3) = self.intro_n(g2, 1, &[xn], false, true)?;
                g = self.clear(g3, x).unwrap_or(g3);
            }
        }
        Ok(Some(self.clear(g, h).unwrap_or(g)))
    }

    /// Lean's `substVars`: `subst` on the first hypothesis it applies to, until none does.
    pub(super) fn subst_vars(&mut self, g: u32) -> R<u32> {
        let mut g = g;
        'outer: loop {
            self.goal_type(g);
            for x in self.m.ctx_fvars(self.m.lctx()) {
                let s = self.save_elab();
                let lctx = self.m.lctx();
                match self.subst(g, x) {
                    Ok(g2) => {
                        g = g2;
                        continue 'outer;
                    }
                    Err(_) => {
                        self.restore_elab(&s);
                        self.m.set_lctx(lctx);
                    }
                }
            }
            return Ok(g);
        }
    }

    /// Lean's `MVarId.substEqs`: `casesRec` on the hypotheses whose type is an `Eq` or `HEq` (each `cases` tried
    /// under `observing?`, the first that succeeds taken, saturated over its subgoals), then `ensureAtMostOne`.
    pub(super) fn subst_eqs(&mut self, g: u32) -> R<Option<u32>> {
        let mut out = Vec::new();
        self.cases_rec_eqs(g, &mut out)?;
        match out[..] {
            [] => Ok(None),
            [g] => Ok(Some(g)),
            _ => err("unexpected number of goals"),
        }
    }

    /// `saturate` with `casesRec`'s step for `substEqs`.
    fn cases_rec_eqs(&mut self, g: u32, out: &mut Vec<u32>) -> R<()> {
        self.goal_type(g);
        let (eq, heq) = (self.m.k().eq, self.m.k().heq);
        for x in self.m.ctx_fvars(self.m.lctx()) {
            let ty = self.m.fdecl(x).ty;
            let ty = self.m.instantiate_mvars(ty);
            if !(self.m.st_ref().is_app_of(ty, eq, 3) || self.m.st_ref().is_app_of(ty, heq, 4)) {
                continue;
            }
            let s = self.save_elab();
            let lctx = self.m.lctx();
            match self.meta_cases(g, x, &[], false, None) {
                Ok(subs) => {
                    for sub in subs {
                        self.cases_rec_eqs(sub.g, out)?;
                    }
                    return Ok(());
                }
                Err(_) => {
                    self.restore_elab(&s);
                    self.m.set_lctx(lctx);
                    self.goal_type(g);
                }
            }
        }
        out.push(g);
        Ok(())
    }
}

/// Lean's `InjectionAnyResult`.
enum InjectionAny {
    Solved,
    Failed,
    Subgoal(u32, u32),
}
