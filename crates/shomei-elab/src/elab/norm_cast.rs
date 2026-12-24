//! The `norm_cast` family (Lean's `Lean.Elab.Tactic.NormCast`): `derive` moves casts toward the
//! root and eliminates them in three simp passes over `norm_cast`'s simp sets; `exact_mod_cast`
//! and `norm_cast` are built on it, `push_cast` is simp with the `push_cast` set.
use super::{Elab, Postpone};
use super::simp::{NormCastStep, SRes, SimpCfg, SimpCtx, Step};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    fn norm_cast_set(&mut self, s: &str) -> Name {
        self.m.n(&format!("Lean.Meta.NormCast.normCastExt.{s}"))
    }

    /// The simp configuration of the default `NormCastConfig`: no beta, eta, projection, iota or zeta reduction.
    pub(super) fn norm_cast_default_cfg() -> SimpCfg {
        SimpCfg { zeta_unused: true, let_to_have: true, ..SimpCfg::neutral() }
    }

    /// Lean's `NormCast.derive` with the simp configuration `cfg` (its `NormCastConfig`'s): numerals to casts of `ℕ`
    /// numerals, then casts moved up and eliminated, then squashed.
    pub(super) fn norm_cast_derive(&mut self, e: Expr, cfg: SimpCfg) -> R<SRes> {
        let e = self.m.instantiate_mvars(e);
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.norm_cast = Some(NormCastStep::Numerals);
        let r = self.simp_main(&mut ctx, e)?;
        let up = self.norm_cast_set("up");
        let mut ctx = SimpCtx::new(vec![up], cfg);
        ctx.simprocs = false;
        ctx.norm_cast = Some(NormCastStep::Up);
        let r2 = self.simp_main(&mut ctx, r.expr)?;
        let r = self.trans(r, r2)?;
        let squash = self.norm_cast_set("squash");
        let mut ctx = SimpCtx::new(vec![squash], cfg);
        // `({} : SimprocsArray).add `reduceCtorEq false`: the one simproc, as a `pre` one.
        ctx.simproc_only = Some("reduceCtorEq");
        let reduce_ctor_eq = self.m.n("reduceCtorEq");
        ctx.native_phases.insert((reduce_ctor_eq, false));
        let r3 = self.simp_main(&mut ctx, r.expr)?;
        self.trans(r, r3)
    }

    /// The `post` methods of `derive`'s first two passes.
    pub(super) fn norm_cast_post(&mut self, ctx: &mut SimpCtx, step: NormCastStep, e: Expr) -> R<Step> {
        match step {
            NormCastStep::Numerals => {
                let r = self.attempt(|me| me.numeral_to_coe(e));
                Ok(Step::Done(r.unwrap_or(SRes::same(e))))
            }
            // `upwardAndElim`.
            NormCastStep::Up => {
                let r = self.rewrite(ctx, e, true, false)?.unwrap_or(SRes::same(e));
                let s = self.splitting_procedure(r.expr)?;
                let r = self.trans(r, s)?;
                Ok(if r.expr == e { Step::Done(SRes::same(e)) } else { Step::Visit(r) })
            }
        }
    }

    /// `f` with the state restored when it fails (Lean's `try … catch`).
    fn attempt<A>(&mut self, f: impl FnOnce(&mut Self) -> R<Option<A>>) -> Option<A> {
        let s = self.m.save();
        match f(self) {
            Ok(Some(a)) => Some(a),
            _ => {
                self.m.restore(s);
                None
            }
        }
    }

    /// Lean's `findLocalDeclWithType?`: the last hypothesis, implementation details aside, whose type is `ty`.
    pub(super) fn local_of_type(&mut self, ty: Expr) -> R<Option<Expr>> {
        for x in self.local_hyps().into_iter().rev() {
            let xt = self.m.fdecl(x).ty;
            let s = self.m.save();
            if self.m.is_def_eq(ty, xt)? {
                return Ok(Some(self.m.st().fvar(x)));
            }
            self.m.restore(s);
        }
        Ok(None)
    }

    /// Lean's `isNumeral?`: the type and raw `Nat` literal of `Nat.zero` or `OfNat.ofNat α n _`.
    fn nc_numeral(&mut self, mut e: Expr) -> Option<(Expr, Expr)> {
        if self.m.st_ref().is_const_of(e, self.m.k().nat_zero) {
            let nat = self.m.k().nat;
            let ty = self.m.st().cnst(nat, &[]);
            let zero = self.m.st().nat_lit(0);
            return Some((ty, zero));
        }
        while let E::MData(_, inner) = self.m.st_ref().get(e) {
            e = inner;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if !self.m.st_ref().is_const_of(f, self.m.k().of_nat) || args.len() != 3 {
            return None;
        }
        if !matches!(self.m.st_ref().get(args[1]), E::Nat(_) | E::BigNat(_)) {
            return None;
        }
        Some((args[0], args[1]))
    }

    /// Lean's `isCoeOf?`: the coerced argument of an application of a coercion function.
    fn nc_coe_of(&mut self, e: Expr) -> Option<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        let info = self.m.info().coes.get(&c)?;
        (args.len() == info.num_args as usize).then(|| args[info.coercee as usize])
    }

    /// `(e : ty)` by a coercion.
    fn nc_coe(&mut self, e: Expr, ty: Expr) -> R<Option<Expr>> {
        match self.coerce(e, ty) {
            Ok(r) => Ok(r),
            Err(ex) if ex.is_stuck() => Ok(None),
            Err(x) => Err(x),
        }
    }

    /// Lean's `mkAppOptM c args`: `c` applied to its parameters in order, `None` a new
    /// metavariable (synthesized when an instance).
    fn app_opt(&mut self, c: &str, args: &[Option<Expr>]) -> R<Option<Expr>> {
        let n = self.m.n(c);
        let Some(ci) = self.m.find(n) else { return Ok(None) };
        let k = ci.lparams.len();
        let us: Vec<Level> = self.fresh_levels(k);
        let mut f = self.m.st().cnst(n, &us);
        let mut t = self.m.infer(f)?;
        let mut insts = Vec::new();
        for &a in args {
            t = self.m.whnf(t)?;
            let E::Pi(_, bi, d, b) = self.m.st_ref().get(t) else { return Ok(None) };
            let a = match a {
                Some(a) => {
                    let at = self.m.infer(a)?;
                    if !self.m.is_def_eq(d, at)? {
                        return Ok(None);
                    }
                    a
                }
                None => {
                    let mv = self.m.new_mvar(d, MKind::Natural);
                    if bi == BI::Inst {
                        insts.push(mv);
                    }
                    mv
                }
            };
            f = self.m.st().app(f, a);
            t = self.m.st().instantiate1(b, a);
        }
        for mv in insts {
            let mt = self.m.infer(mv)?;
            let mt = self.m.instantiate_mvars(mt);
            let Some(v) = self.m.synth_instance(mt)? else { return Ok(None) };
            if !self.m.is_def_eq(mv, v)? {
                return Ok(None);
            }
        }
        Ok(Some(self.m.instantiate_mvars(f)))
    }

    /// Lean's `mkNumeral α n`.
    fn nc_mk_numeral(&mut self, ty: Expr, raw_lit: Expr) -> R<Option<Expr>> {
        self.app_opt("OfNat.ofNat", &[Some(ty), Some(raw_lit), None])
    }

    /// Lean's `numeralToCoe`: `(n : α)` as `((n : ℕ) : α)` for `α` other than `ℕ`.
    fn numeral_to_coe(&mut self, e: Expr) -> R<Option<SRes>> {
        let Some((ty, raw_lit)) = self.nc_numeral(e) else { return Ok(None) };
        let w = self.m.whnf(ty)?;
        if self.m.st_ref().is_const_of(w, self.m.k().nat) {
            return Ok(None);
        }
        let lit = self.mk_nat_of_raw_lit(raw_lit);
        let Some(new) = self.app_opt("Nat.cast", &[Some(ty), None, Some(lit)])? else { return Ok(None) };
        self.prove_eq_using_down(e, new)
    }

    /// Lean's `proveEqUsingDown`: `a = b` by simplifying both with the `down` set at reducible
    /// transparency, in one `Simp.simp` run (`proveEqUsing`): not `Simp.main`, so the lemmas used are not recorded.
    fn prove_eq_using_down(&mut self, a: Expr, b: Expr) -> R<Option<SRes>> {
        let down = self.norm_cast_set("down");
        let old = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let r = (|| {
            let mut ctx = SimpCtx::new(vec![down], SimpCfg::default());
            let ra = self.simp(&mut ctx, a)?;
            let rb = self.simp(&mut ctx, b)?;
            if !self.m.is_def_eq(ra.expr, rb.expr)? {
                return Ok(None);
            }
            let rb_symm = SRes {
                expr: b,
                proof: rb.proof.map(|p| self.mk_eq_symm(p)).transpose()?,
                ..rb
            };
            Ok(Some(self.trans(ra, rb_symm)?))
        })();
        self.m.set_transparency(old);
        r
    }

    /// Lean's `splittingProcedure`: `op (↑x : γ) (↑y : γ)` with `↑↑x = ↑x` provable by the `down`
    /// set becomes `op (↑↑x) (↑y)` (or symmetrically), and likewise with a numeral for `y` or `x`.
    fn splitting_procedure(&mut self, e: Expr) -> R<SRes> {
        let E::App(f, y) = self.m.st_ref().get(e) else { return Ok(SRes::same(e)) };
        let E::App(op, x) = self.m.st_ref().get(f) else { return Ok(SRes::same(e)) };
        let Ok(opt) = self.m.infer(op) else { return Ok(SRes::same(e)) };
        let E::Pi(_, _, g1, b1) = self.m.st_ref().get(opt) else { return Ok(SRes::same(e)) };
        let E::Pi(_, _, g2, ty) = self.m.st_ref().get(b1) else { return Ok(SRes::same(e)) };
        if self.m.st_ref().ex.lbr(g2) > 0 || self.m.st_ref().ex.lbr(ty) > 0 || !self.m.is_def_eq(g1, g2)? {
            return Ok(SRes::same(e));
        }
        let gamma = g1;
        // Both arguments coercions: a coercion added to one of them.
        let coes = (self.nc_coe_of(x), self.nc_coe_of(y));
        if let (Some(x1), Some(y1)) = coes {
            let r = self.attempt(|me| {
                let beta = me.m.infer(y1)?;
                let Some(c) = me.nc_coe(x1, beta)? else { return Ok(None) };
                let Some(x2) = me.nc_coe(c, gamma)? else { return Ok(None) };
                let Some(h) = me.prove_eq_using_down(x, x2)? else { return Ok(None) };
                let r = me.congr_app(SRes::same(op), h)?;
                Ok(Some(me.congr_fun_res(r, y)?))
            });
            if let Some(r) = r {
                return Ok(r);
            }
            let r = self.attempt(|me| {
                let alpha = me.m.infer(x1)?;
                let Some(c) = me.nc_coe(y1, alpha)? else { return Ok(None) };
                let Some(y2) = me.nc_coe(c, gamma)? else { return Ok(None) };
                let Some(h) = me.prove_eq_using_down(y, y2)? else { return Ok(None) };
                Ok(Some(me.congr_app(SRes::same(f), h)?))
            });
            if let Some(r) = r {
                return Ok(r);
            }
        }
        // A coercion and a numeral: the numeral as a coercion from the other type.
        if let (Some((_, n)), Some(x1)) = (self.nc_numeral(y), coes.0) {
            let r = self.attempt(|me| {
                let alpha = me.m.infer(x1)?;
                let Some(num) = me.nc_mk_numeral(alpha, n)? else { return Ok(None) };
                let Some(y2) = me.nc_coe(num, gamma)? else { return Ok(None) };
                let Some(h) = me.prove_eq_using_down(y, y2)? else { return Ok(None) };
                Ok(Some(me.congr_app(SRes::same(f), h)?))
            });
            if let Some(r) = r {
                return Ok(r);
            }
        }
        if let (Some((_, n)), Some(y1)) = (self.nc_numeral(x), coes.1) {
            let r = self.attempt(|me| {
                let beta = me.m.infer(y1)?;
                let Some(num) = me.nc_mk_numeral(beta, n)? else { return Ok(None) };
                let Some(x2) = me.nc_coe(num, gamma)? else { return Ok(None) };
                let Some(h) = me.prove_eq_using_down(x, x2)? else { return Ok(None) };
                let r = me.congr_app(SRes::same(op), h)?;
                Ok(Some(me.congr_fun_res(r, y)?))
            });
            if let Some(r) = r {
                return Ok(r);
            }
        }
        Ok(SRes::same(e))
    }

    /// Lean's `elabModCast`: `mod_cast e` against the expected type, both normalized by `derive`; `e` elaborated
    /// against the normalized type and cast along the two proofs, between the sides of their composite. Postponed while
    /// either type has metavariables.
    pub(super) fn elab_mod_cast_term(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        let Some(expected) = expected else { return err("expected type must be known") };
        let expected = self.m.instantiate_mvars(expected);
        if self.m.st_ref().ex.has_mvar(expected) {
            self.try_postpone()?;
        }
        let re = self.norm_cast_derive(expected, Self::norm_cast_default_cfg())?;
        let term = stx.arg(1);
        let e = self.elab_term(&term, Some(re.expr), true, true)?;
        self.synthesize(Postpone::Yes)?;
        let et = self.m.infer(e)?;
        let et = self.m.instantiate_mvars(et);
        if self.m.st_ref().ex.has_mvar(et) {
            self.try_postpone()?;
        }
        let rt = self.norm_cast_derive(et, Self::norm_cast_default_cfg())?;
        if !self.m.is_def_eq(rt.expr, re.expr)? {
            return self.with_ref(&term, |me| me.throw_type_mismatch("mod_cast", re.expr, rt.expr, e));
        }
        let re_symm = SRes {
            expr: expected,
            proof: re.proof.map(|p| self.mk_eq_symm(p)).transpose()?,
            ..re
        };
        let r = self.trans(rt, re_symm)?;
        match r.proof {
            None => Ok(e),
            // `Simp.Result.mkCast`'s `mkAppM cast #[p, e]`: the cast's types are the sides of the proof.
            Some(p) => {
                let pt = self.m.infer(p)?;
                let pt = self.m.instantiate_mvars(pt);
                let Some((_, a, b, _)) = self.eq_parts(pt)? else { return err("mod_cast: an equality proof expected") };
                let u = self.m.get_level(a)?;
                Ok(self.mk_const_app("cast", &[u], &[a, b, p, e]))
            }
        }
    }

    /// `norm_cast (at loc)?`: `norm_cast0 (at loc)? <;> try trivial`, `norm_cast0` replacing the
    /// target and each hypothesis by what `derive` makes of it.
    pub(super) fn tac_norm_cast(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.norm_cast_with(stx, true, goals)
    }

    /// `norm_cast0`, and `try trivial` on what is left when `finish`.
    pub(super) fn norm_cast_with(&mut self, stx: &Syntax, finish: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        // Its configuration as Lean's `elabNormCastConfig` makes it, when it has one.
        let config = stx.arg(1);
        let cfg = if config.arg(0).nargs() == 0 { Self::norm_cast_default_cfg() } else { self.elab_norm_cast_config(&config, &[g])? };
        let loc = self.expand_location(&stx.arg(2));
        let target = !matches!(loc, super::location::Location::Targets(_, false));
        let mut inner = vec![g];
        if target {
            let g = self.main_goal(&mut inner)?;
            let t = self.enter_goal(g);
            let r = self.norm_cast_derive(t, cfg)?;
            self.nc_apply_target(g, t, r, &mut inner)?;
        }
        let g = self.main_goal(&mut inner)?;
        let (hyps, _) = self.simp_location_targets(&loc, g)?;
        // `sub` maps the hypotheses of the goal before to those of the current one, which an in-place replacement
        // gives new variables.
        let mut sub = super::goal::FVarSubst::default();
        for x in hyps {
            let g = self.main_goal(&mut inner)?;
            self.enter_goal(g);
            let xe = self.m.st().fvar(x);
            let xe = self.fsub_apply(&sub, xe);
            let x = self.m.fvar_id(xe);
            let xt = self.m.fdecl(x).ty;
            let xt = self.m.instantiate_mvars(xt);
            let r = self.norm_cast_derive(xt, cfg)?;
            // `applySimpResultToLocalDecl`: a definitionally equal result replaces the type in place
            // (`replaceLocalDeclDefEq`), one with a proof is asserted anew and the old hypothesis cleared.
            match r.proof {
                None => {
                    let t = self.m.instantiate_mvars(r.expr);
                    if t != xt {
                        let (s2, ng) = self.replace_local_defeq(g, x, t)?;
                        for v in sub.values_mut() {
                            *v = self.fsub_apply(&s2, *v);
                        }
                        for (k, v) in s2 {
                            sub.entry(k).or_insert(v);
                        }
                        inner[0] = ng;
                    }
                }
                Some(p) => {
                    let u = self.m.get_level(xt)?;
                    let hv = self.mk_const_app("Eq.mp", &[u], &[xt, r.expr, p, xe]);
                    let ng = self.replace_hyp_simp_result(g, x, r.expr, hv)?;
                    inner[0] = ng;
                }
            }
        }
        let mut out = Vec::new();
        for h in inner {
            let mut one = vec![h];
            if finish {
                let _ = self.backtracking(&mut one, |me, gs| me.tac_trivial(gs))?;
            }
            out.extend(one);
        }
        goals.splice(0..1, out);
        Ok(())
    }

    /// Lean's `applySimpResultToTarget`.
    fn nc_apply_target(&mut self, g: u32, t: Expr, r: SRes, goals: &mut Goals) -> R<()> {
        match r.proof {
            Some(p) => self.replace_target_eq(g, r.expr, p, Vec::new(), goals),
            None if r.expr == t => Ok(()),
            None => {
                let ng = self.new_goal_of(g, r.expr);
                self.m.assign(g, ng);
                goals[0] = self.mvar_id(ng);
                Ok(())
            }
        }
    }

    /// `push_cast [args] (at loc)?`: simp with the `push_cast` set as the base one (its arguments erase from it),
    /// without failing when nothing changes.
    pub(super) fn tac_push_cast(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.main_goal(goals)?;
        let only = stx.arg(3).nargs() > 0;
        let push = self.m.n("push_cast");
        let mut ctx = self.mk_simp_context(&stx.arg(1), only, &stx.arg(4), super::simp_args::SimpKind::Simp, push, goals)?.ctx;
        ctx.disch = self.discharger(&stx.arg(2));
        ctx.cfg.fail_if_unchanged = false;
        self.simp_location(&mut ctx, &stx.arg(5), goals)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, expr::KV, level::LevelStore, meta::Meta};
    use num_bigint::BigUint;

    #[test]
    fn nc_numeral_accepts_zero_small_big_and_mdata() {
        let m = Meta::new(Store::empty(), Env::from_consts(vec![]), Default::default());
        let mut el = Elab::new(m);

        let nat_zero_name = el.m.k().nat_zero;
        let nat_name = el.m.k().nat;
        let of_nat_name = el.m.k().of_nat;

        let nat_ty = el.m.st().cnst(nat_name, &[]);
        let zero_const = el.m.st().cnst(nat_zero_name, &[]);
        let zero_lit = el.m.st().nat_lit(0);
        assert_eq!(el.nc_numeral(zero_const), Some((nat_ty, zero_lit)));

        let ty_name = el.m.n("FakeReal");
        let ty = el.m.st().cnst(ty_name, &[]);
        let inst_name = el.m.n("FakeInst");
        let inst = el.m.st().cnst(inst_name, &[]);
        let of_nat = el.m.st().cnst(of_nat_name, &[LevelStore::ZERO]);

        let small_lit = el.m.st().nat_lit(u64::MAX);
        let small_expr = el.m.st().apps(of_nat, &[ty, small_lit, inst]);
        assert_eq!(el.nc_numeral(small_expr), Some((ty, small_lit)));

        let big_val = BigUint::from(u64::MAX) + 1u32;
        let big_lit = el.m.mk_nat_big(big_val);
        assert!(matches!(el.m.st_ref().get(big_lit), E::BigNat(_)));
        let big_expr = el.m.st().apps(of_nat, &[ty, big_lit, inst]);
        assert_eq!(el.nc_numeral(big_expr), Some((ty, big_lit)));

        let wrapped = el.m.st().mdata(KV(0), big_expr);
        assert_eq!(el.nc_numeral(wrapped), Some((ty, big_lit)));
    }
}
