//! `congr` (Lean's `Meta/Tactic/Congr.lean`): congruence applied to a depth, the new goals closed
//! by reflexivity or an assumption where they can be.
use super::Elab;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{R, Transparency as T, err};
use crate::syntax::Syntax;
use crate::info::CongrArgKind;

/// `mkHCongrWithArity`'s theorem: its statement, proof and argument kinds (`eq`, or `heq` where the types differ).
pub(super) struct HCongr {
    pub ty: Expr,
    pub proof: Expr,
    pub kinds: Vec<CongrArgKind>,
}

impl<C: Core> Elab<C> {
    /// `congr n?` (`MVarId.congrN`, unbounded depth without `n`).
    pub(super) fn tac_congr(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let depth = if stx.arg(1).nargs() > 0 {
            stx.arg(1).arg(0).arg(0).atom_val().and_then(|n| n.parse().ok()).ok_or_else(|| crate::meta::Ex::error("congr: depth expected"))?
        } else {
            1_000_000
        };
        let g = self.main_goal_pub(goals)?;
        let mut out = Vec::new();
        self.congr_go(depth, g, &mut out)?;
        goals.splice(0..1, out);
        Ok(())
    }

    /// `congrN.go`: `congrPre` at reducible transparency, then a congruence step on what is left.
    fn congr_go(&mut self, n: u32, g: u32, out: &mut Goals) -> R<()> {
        let old = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let pre = self.congr_pre(g);
        self.m.set_transparency(old);
        let Some(g) = pre? else { return Ok(()) };
        if n == 0 {
            return self.congr_post(g, out);
        }
        let s = self.save_elab();
        match self.congr_core(g) {
            Ok(gs) => {
                for g in gs {
                    self.congr_go(n - 1, g, out)?;
                }
                Ok(())
            }
            Err(ex) if ex.is_runtime() => Err(ex),
            Err(_) => {
                self.restore_elab(&s);
                self.congr_post(g, out)
            }
        }
    }

    /// `congrN.post`: `congrPre` again at the ambient transparency unless that is reducible.
    fn congr_post(&mut self, g: u32, out: &mut Goals) -> R<()> {
        if !matches!(self.m.transparency(), T::Reducible | T::None) {
            if let Some(g) = self.congr_pre(g)? {
                out.push(g);
            }
        } else {
            out.push(g);
        }
        Ok(())
    }

    /// Lean's `MVarId.getType'`.
    fn congr_target(&mut self, goal: u32) -> R<Expr> {
        let target = self.goal_type(goal);
        let target = self.m.whnf(target)?;
        Ok(self.m.instantiate_mvars(target))
    }

    /// `congrPre`: convert homogeneous `HEq`, then try `refl`, `hrefl`, and assumption.
    fn congr_pre(&mut self, goal: u32) -> R<Option<u32>> {
        let goal = self.heq_of_eq(goal)?;
        let target = self.congr_target(goal)?;
        let (head, args) = self.m.st_ref().app_args(target);
        if self.m.st_ref().is_const_of(head, self.m.k().eq)
            && let [ty, lhs, rhs] = args.as_slice()
            && crate::meta::catch(self.m.is_def_eq(*lhs, *rhs), |_| Ok(false))?
        {
            let level = match self.m.st_ref().get(head) {
                E::Const(_, levels) => self.m.st_ref().lv.list_get(levels)[0],
                _ => unreachable!("the head is Eq"),
            };
            let proof = self.mk_const_app("Eq.refl", &[level], &[*ty, *lhs]);
            self.m.assign(goal, proof);
            return Ok(None);
        }
        if self.try_congr_const(goal, "HEq.refl", |goals| goals.is_empty())?.is_some() {
            return Ok(None);
        }
        let mut goals = vec![goal];
        if self.backtracking(&mut goals, |el, goals| el.tac_assumption_pub(goals))?.is_ok() {
            return Ok(None);
        }
        Ok(Some(goal))
    }

    /// Apply a constant for a congruence step, committing only when it leaves
    /// the expected number of subgoals.
    pub(super) fn try_congr_const(&mut self, goal: u32, name: &str, accept: impl FnOnce(&Goals) -> bool) -> R<Option<Goals>> {
        let saved = self.save_elab();
        let ctx = self.m.lctx();
        let constant = self.m.n(name);
        let term = self.const_fresh(constant);
        match self.discarding(|el| el.apply_core(goal, term)) {
            Ok(goals) if accept(&goals) => return Ok(Some(goals)),
            Err(ex) if ex.is_runtime() => return Err(ex),
            Ok(_) | Err(_) => {}
        }
        self.restore_elab(&saved);
        self.m.set_lctx(ctx);
        Ok(None)
    }

    /// Lean's `MVarId.eqOfHEq`: attempt `apply eq_of_heq`.
    pub(super) fn eq_of_heq(&mut self, goal: u32) -> R<u32> {
        Ok(self.try_congr_const(goal, "eq_of_heq", |goals| goals.len() == 1)?
            .map_or(goal, |goals| goals[0]))
    }

    /// Lean's `MVarId.heqOfEq`: attempt `apply heq_of_eq`.
    pub(super) fn heq_of_eq(&mut self, goal: u32) -> R<u32> {
        Ok(self.try_congr_const(goal, "heq_of_eq", |goals| goals.len() == 1)?
            .map_or(goal, |goals| goals[0]))
    }

    /// `congrCore`: try `congr?`, `hcongr?`, then `implies_congr`.
    fn congr_core(&mut self, g: u32) -> R<Goals> {
        let saved = self.save_elab();
        let ctx = self.m.lctx();
        match self.discarding(|el| el.congr_simp_goals(g)) {
            Ok(Some(goals)) => return Ok(goals),
            Err(ex) if ex.is_runtime() => return Err(ex),
            Ok(None) | Err(_) => {
                self.restore_elab(&saved);
                self.m.set_lctx(ctx);
            }
        }
        match self.discarding(|el| el.hcongr_goals(g)) {
            Ok(Some(goals)) => return Ok(goals),
            Err(ex) if ex.is_runtime() => return Err(ex),
            Ok(None) | Err(_) => {
                self.restore_elab(&saved);
                self.m.set_lctx(ctx);
            }
        }
        if let Some(mut goals) = self.try_congr_const(g, "implies_congr", |goals| goals.len() >= 2)? {
            goals.truncate(2);
            return Ok(goals);
        }
        err("congr: failed to apply congruence")
    }

    /// Lean's `MVarId.congr?`: apply the simplifier's congruence theorem at the arity of the left-hand side.
    fn congr_simp_goals(&mut self, g: u32) -> R<Option<Goals>> {
        let target = self.congr_target(g)?;
        let (head, args) = self.m.st_ref().app_args(target);
        let [_, lhs, _] = args.as_slice() else { return Ok(None) };
        if !self.m.st_ref().is_const_of(head, self.m.k().eq) {
            return Ok(None);
        }
        let lhs = self.cleanup_annotations(*lhs);
        let (f, args) = self.m.st_ref().app_args(lhs);
        if args.is_empty() {
            return Ok(None);
        }
        let info = self.param_deps(f, args.len())?;
        let kinds = Self::congr_kinds(&info);
        let backs: Vec<_> = info.iter().map(|p| p.back.clone()).collect();
        let saved = self.m.lctx();
        let theorem = self.mk_congr_simp(f, &backs, &kinds, BI::Implicit);
        self.m.set_lctx(saved);
        let Some((ty, proof)) = theorem? else { return Ok(None) };
        self.apply_congr_thm(g, ty, proof).map(Some)
    }

    /// Assert the theorem before applying it, so unification uses its statement without reducing its proof.
    pub(super) fn apply_congr_thm(&mut self, g: u32, ty: Expr, proof: Expr) -> R<Goals> {
        let name = self.macro_scoped("h_congr_thm");
        let g = self.assert_hyp(g, name, ty, proof)?;
        let (xs, g) = self.intro_n(g, 1, &[], false, true)?;
        let h = xs[0];
        let local = self.m.st().fvar(h);
        let cfg = crate::elab::tactic::ApplyConfig { synth_assigned_instances: false, ..Default::default() };
        let goals = self.apply_core_cfg(g, local, cfg, crate::meta::ApplySubject::Term)?;
        Ok(goals.into_iter().map(|g| self.try_clear(g, h)).collect())
    }

    /// Lean's `MVarId.hcongr?`: on `HEq (f xs) rhs`, the `hcongr` theorem of `f` at `xs`'s arity
    /// applied, its equations of the arguments the new goals. `None` when it does not apply.
    fn hcongr_goals(&mut self, g: u32) -> R<Option<Goals>> {
        let g = self.eq_of_heq(g)?;
        let t = self.congr_target(g)?;
        let (h, args) = self.m.st_ref().app_args(t);
        if !self.m.st_ref().is_const_of(h, self.m.k().heq) || args.len() != 4 {
            return Ok(None);
        }
        let lhs = self.cleanup_annotations(args[1]);
        let (f, xs) = self.m.st_ref().app_args(lhs);
        if xs.is_empty() {
            return Ok(None);
        }
        let thm = self.mk_hcongr(f, xs.len())?;
        self.apply_congr_thm(g, thm.ty, thm.proof).map(Some)
    }

    /// `HEq a b`.
    fn mk_heq(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let (at, bt) = (self.m.infer(a)?, self.m.infer(b)?);
        let u = self.m.get_level(at)?;
        Ok(self.mk_const_app("HEq", &[u], &[at, a, bt, b]))
    }

    /// Lean's `mkHCongrWithArity`: a proof of `∀ x₁ y₁ (e₁ : x₁ = y₁) …, HEq (f xs) (f ys)`, an
    /// equation `HEq x y` where the two types differ, by `Eq.ndrec` on each equation in turn.
    pub(super) fn mk_hcongr(&mut self, f: Expr, n: usize) -> R<HCongr> {
        let saved = self.m.lctx();
        let r = (|| {
            let ft = self.m.infer(f)?;
            let mut xs = Vec::new();
            let mut ys = Vec::new();
            let (mut tx, mut ty) = (ft, ft);
            // Two `forallBoundedTelescope`s with `cleanupAnnotations`: binders exposed by `whnf`, their domains
            // without annotations.
            for _ in 0..n {
                for t in [&mut tx, &mut ty] {
                    if !matches!(self.m.st_ref().get(*t), E::Pi(..)) {
                        *t = self.m.whnf(*t)?;
                    }
                }
                let (E::Pi(xn, _, xd, xb), E::Pi(_, _, yd, yb)) = (self.m.st_ref().get(tx), self.m.st_ref().get(ty)) else {
                    return err("hcongr: not enough arguments");
                };
                let (xd, yd) = (self.cleanup_annotations(xd), self.cleanup_annotations(yd));
                let x = self.m.push_local(xn, xd, None, BI::Default, false);
                let yn = self.m.st().names.append_after(xn, "'");
                let y = self.m.push_local(yn, yd, None, BI::Default, false);
                tx = self.m.st().instantiate1(xb, x);
                ty = self.m.st().instantiate1(yb, y);
                xs.push(x);
                ys.push(y);
            }
            let mut hs = Vec::new();
            let mut kinds = Vec::with_capacity(n);
            for i in 0..n {
                let (xt, yt) = (self.m.infer(xs[i])?, self.m.infer(ys[i])?);
                kinds.push(if xt == yt { CongrArgKind::Eq } else { CongrArgKind::HEq });
                let eq = if xt == yt { self.mk_eq(xs[i], ys[i])? } else { self.mk_heq(xs[i], ys[i])? };
                let en = self.m.n(&format!("e_{}", i + 1));
                let e = self.m.push_local(en, eq, None, BI::Default, false);
                hs.extend([xs[i], ys[i], e]);
            }
            let lhs = self.m.st().apps(f, &xs);
            let rhs = self.m.st().apps(f, &ys);
            let heq = self.mk_heq(lhs, rhs)?;
            let ty = self.m.mk_forall(&hs, heq)?;
            let proof = self.hcongr_proof(ty)?;
            Ok(HCongr { ty, proof, kinds })
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `mkHCongrWithArity.mkProof`: `Eq.refl`/`HEq.refl` at the end, else `fun a b e =>
    /// Eq.ndrec (motive := fun b => R a b) (proof of R a a) e'` with `e'` from `eq_of_heq` for an `HEq`.
    fn hcongr_proof(&mut self, ty: Expr) -> R<Expr> {
        let (h, args) = self.m.st_ref().app_args(ty);
        let (eq, heq) = (self.m.k().eq, self.m.k().heq);
        if self.m.st_ref().is_const_of(h, eq) && args.len() == 3 {
            return self.mk_eq_refl(args[1]);
        }
        if self.m.st_ref().is_const_of(h, heq) && args.len() == 4 {
            let u = self.m.get_level(args[0])?;
            return Ok(self.mk_const_app("HEq.refl", &[u], &[args[0], args[1]]));
        }
        let E::Pi(an, _, ad, b1) = self.m.st_ref().get(ty) else { return err("hcongr: unexpected theorem type") };
        let saved = self.m.lctx();
        let r = (|| {
            let a = self.m.push_local(an, ad, None, BI::Default, false);
            let b1a = self.m.st().instantiate1(b1, a);
            let E::Pi(bn, _, bd, b2) = self.m.st_ref().get(b1a) else { return err("hcongr: unexpected theorem type") };
            let b = self.m.push_local(bn, bd, None, BI::Default, false);
            let motive_all = self.m.st().instantiate1(b2, b);
            let E::Pi(en, _, ed, rb) = self.m.st_ref().get(motive_all) else { return err("hcongr: unexpected theorem type") };
            let e = self.m.push_local(en, ed, None, BI::Default, false);
            let aa = self.m.st().instantiate1(b2, a);
            let E::Pi(_, _, _, raa) = self.m.st_ref().get(aa) else { return err("hcongr: unexpected theorem type") };
            let raa = self.m.st().instantiate1(raa, e);
            let minor = self.hcongr_proof(raa)?;
            let rab = self.m.st().instantiate1(rb, e);
            let mut major = e;
            let edt = self.m.whnf(ed)?;
            if self.m.st_ref().is_const_of(self.m.st_ref().app_fn(edt), heq) {
                let alpha = self.m.infer(a)?;
                let u = self.m.get_level(alpha)?;
                major = self.mk_const_app("eq_of_heq", &[u], &[alpha, a, b, e]);
            }
            let motive = self.m.mk_lambda(&[b], rab)?;
            let alpha = self.m.infer(a)?;
            let u2 = self.m.get_level(alpha)?;
            let u1 = self.m.get_level(rab)?;
            let rec = self.mk_const_app("Eq.ndrec", &[u1, u2], &[alpha, a, motive, minor, b, major]);
            self.m.mk_lambda(&[a, b, e], rec)
        })();
        self.m.set_lctx(saved);
        r
    }
}
