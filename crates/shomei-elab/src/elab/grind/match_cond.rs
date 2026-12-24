//! The conditions of matcher equations, `Lean.Grind.MatchCond` (Lean's `Grind/MatchCond.lean`).
#![forbid(unsafe_code)]
use super::{Grind, Prf, Todo};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{BI, E, Expr};
use crate::meta::R;

impl<C: Core> Elab<C> {
    /// `isEqHEq?`: the type of the left side for a heterogeneous equality, and the sides.
    fn mc_eq(&self, g: &Grind, e: Expr) -> Option<(Option<Expr>, Expr, Expr)> {
        if let Some(a) = self.gr_args(e, self.m.k().eq, 3) {
            return Some((None, a[1], a[2]));
        }
        let a = self.gr_args(e, g.n.heq, 4)?;
        Some((Some(a[0]), a[1], a[3]))
    }

    /// `collectMatchCondLhssAndAbstract`: the closed left sides of the equations of `e` (with their types when these
    /// are heterogeneous), and `e` as a function of them applied to them.
    pub(super) fn gr_match_cond_lhss(&mut self, g: &mut Grind, match_cond: Expr) -> R<(Vec<Expr>, Expr)> {
        let Some(a) = self.gr_args(match_cond, g.n.match_cond, 1) else { return Ok((Vec::new(), match_cond)) };
        let mut lhss = Vec::new();
        let mut e = a[0];
        while let E::Pi(_, _, d, b) = self.m.st_ref().get(e) {
            if let Some((t, l, _)) = self.mc_eq(g, d)
                && !self.has_loose(l)
            {
                lhss.push((l, t));
            }
            e = b;
        }
        let saved = self.m.lctx();
        let r = (|| {
            let (mut xs, mut tys, mut all, mut args) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
            for (i, &(l, t)) in lhss.iter().enumerate() {
                let ty = match t {
                    Some(t) => {
                        let s = self.m.infer(t)?;
                        let n = self.m.n(&format!("ty_{}", i + 1));
                        let ty = self.m.push_local(n, s, None, BI::Default, false);
                        tys.push(Some(ty));
                        all.push(ty);
                        args.push(t);
                        ty
                    }
                    None => {
                        tys.push(None);
                        self.m.infer(l)?
                    }
                };
                let n = self.m.n(&format!("x_{}", i + 1));
                let x = self.m.push_local(n, ty, None, BI::Default, false);
                xs.push(x);
                all.push(x);
                args.push(l);
            }
            let body = self.mc_replace(g, a[0], &xs, &tys, 0);
            let lam = self.m.mk_lambda(&all, body)?;
            let e = self.m.st().apps(lam, &args);
            Ok((args, self.gr_share(g, e)?))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `replaceLhss`.
    fn mc_replace(&mut self, g: &Grind, e: Expr, xs: &[Expr], tys: &[Option<Expr>], i: usize) -> Expr {
        if i >= xs.len() {
            return e;
        }
        let E::Pi(n, bi, d, b) = self.m.st_ref().get(e) else { return e };
        let new = {
            let (f, a) = self.m.st_ref().app_args(d);
            if self.m.st_ref().is_const_of(f, self.m.k().eq) && a.len() == 3 && !self.has_loose(a[1]) {
                Some(self.m.st().apps(f, &[a[0], xs[i], a[2]]))
            } else if self.m.st_ref().is_const_of(f, g.n.heq) && a.len() == 4 && !self.has_loose(a[1]) {
                tys[i].map(|t| self.m.st().apps(f, &[t, xs[i], a[2], a[3]]))
            } else {
                None
            }
        };
        let b = self.mc_replace(g, b, xs, tys, i + new.is_some() as usize);
        self.m.st().pi(n, bi, new.unwrap_or(d), b)
    }

    /// `internalizeMatchCond`.
    pub(super) fn gr_internalize_match_cond(&mut self, g: &mut Grind, mc: Expr, gen_: u32) -> R<()> {
        self.gr_mk_node(g, mc, gen_, false)?;
        let (lhss, e2) = self.gr_match_cond_lhss(g, mc)?;
        for l in lhss {
            self.gr_internalize(g, l, gen_, None)?;
            self.gr_register_parent(g, mc, l);
        }
        g.g.todo.push(Todo::PropagateUp(mc));
        self.gr_internalize(g, e2, gen_, None)?;
        let refl = self.mk_eq_refl(mc)?;
        self.gr_push_eq(g, mc, e2, refl);
        // `internalizeSimpleMatchCondImp`.
        let Some(a) = self.gr_args(mc, g.n.match_cond, 1) else { return Ok(()) };
        let E::Pi(_, _, d, b) = self.m.st_ref().get(a[0]) else { return Ok(()) };
        if self.has_loose(b) {
            return Ok(());
        }
        if self.m.is_prop(d)? {
            self.gr_internalize(g, a[0], gen_, None)?;
        }
        self.gr_push_eq_core(g, mc, a[0], Prf::Term(refl, false), false);
        Ok(())
    }

    /// `isMatchCondFalseHyp`.
    fn mc_false_hyp(&mut self, g: &Grind, e: Expr) -> R<bool> {
        match self.mc_eq(g, e) {
            Some((_, l, r)) => self.mc_false(g, l, r),
            None => Ok(false),
        }
    }

    fn mc_false(&mut self, g: &Grind, l: Expr, r: Expr) -> R<bool> {
        if self.has_loose(l) || !g.g.has(l) {
            return Ok(false);
        }
        let root = g.g.root_node(l);
        if root.ctor {
            let Some((c, a)) = self.constructor_app(root.this)? else { return Ok(false) };
            let Some((d, b)) = self.constructor_app(r)? else { return Ok(false) };
            if c != d {
                return Ok(true);
            }
            let Some(&crate::env::Kind::Ctor { nparams, .. }) = self.m.const_kind(c) else { return Ok(false) };
            // Lean reads the arguments of the terms themselves; a literal has none of the constructor's.
            let (la, ra) = (self.m.st_ref().app_args(root.this).1, self.m.st_ref().app_args(r).1);
            if la.len() != a.len() || ra.len() != b.len() {
                return Ok(false);
            }
            for i in nparams as usize..a.len() {
                if self.mc_false(g, la[i], ra[i])? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        if root.interpreted {
            if self.has_loose(r) || !self.is_match_value(r)? {
                return Ok(false);
            }
            return Ok(self.norm_lit_value(root.this)? != self.norm_lit_value(r)?);
        }
        Ok(false)
    }

    /// `isSatisfied`.
    fn mc_satisfied(&mut self, g: &Grind, e: Expr) -> R<bool> {
        let Some(a) = self.gr_args(e, g.n.match_cond, 1) else { return Ok(false) };
        let mut e = a[0];
        while let E::Pi(_, _, d, b) = self.m.st_ref().get(e) {
            if self.mc_false_hyp(g, d)? {
                return Ok(true);
            }
            e = b;
        }
        Ok(false)
    }

    /// `mkMatchCondProof?`.
    fn mc_proof(&mut self, g: &mut Grind, e: Expr) -> R<Option<Expr>> {
        let Some(a) = self.gr_args(e, g.n.match_cond, 1) else { return Ok(None) };
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(a[0])?;
            for &x in &xs {
                let t = self.m.infer(x)?;
                if self.mc_false_hyp(g, t)?
                    && let Some(h) = self.mc_proof_go(g, x)?
                {
                    return Ok(Some(self.m.mk_lambda(&xs, h)?));
                }
            }
            Ok(None)
        })();
        self.m.set_lctx(saved);
        r
    }

    fn mc_proof_go(&mut self, g: &mut Grind, h: Expr) -> R<Option<Expr>> {
        let t = self.m.infer(h)?;
        let Some((alpha, l, r)) = self.mc_eq(g, t) else { return Ok(None) };
        let l = self.gr_share(g, l)?;
        if !g.g.has(l) {
            return Ok(None);
        }
        let root = g.g.root_node(l);
        let (t, s) = (self.m.infer(root.this)?, self.m.infer(r)?);
        if !self.is_def_eq_d(t, s)? {
            return Ok(None);
        }
        let h = if alpha.is_some() {
            let k = self.gr_heq_proof(g, root.this, l)?;
            let k = self.mk_app_m("HEq.trans", &[k, h])?;
            self.mk_app_m("eq_of_heq", &[k])?
        } else {
            let k = self.gr_eq_proof(g, root.this, l)?;
            self.mk_eq_trans(k, h)?
        };
        if root.ctor {
            let Some((c, _)) = self.constructor_app(root.this)? else { return Ok(None) };
            let Some((d, _)) = self.constructor_app(r)? else { return Ok(None) };
            let f = g.sym.shared.false_;
            let h = self.mk_no_confusion(f, h)?;
            if c != d {
                return Ok(Some(h));
            }
            let t = self.m.infer(h)?;
            let t = self.whnf_d(t)?;
            let E::Pi(_, _, k, _) = self.m.st_ref().get(t) else { return Ok(None) };
            let saved = self.m.lctx();
            let r = (|| {
                let (xs, _) = self.m.forall_telescope_reducing(k)?;
                for &x in &xs {
                    if let Some(p) = self.mc_proof_go(g, x)? {
                        let l = self.m.mk_lambda(&xs, p)?;
                        return Ok(Some(self.m.st().app(h, l)));
                    }
                }
                Ok(None)
            })();
            self.m.set_lctx(saved);
            return r;
        }
        if root.interpreted && self.norm_lit_value(root.this)? != self.norm_lit_value(r)? {
            let eq = self.mk_app_m("Eq", &[root.this, r])?;
            let ne = self.mk_const_app("Not", &[], &[eq]);
            let p = self.decide_proof(ne)?;
            return Ok(Some(self.m.st().app(p, h)));
        }
        Ok(None)
    }

    /// `tryToProveFalse`: the hypothesis `e` is true and none of its equations is impossible; whether they hold.
    fn mc_refute(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        let Some(a) = self.gr_args(e, g.n.match_cond, 1) else { return Ok(()) };
        let depth = self.m.enter_depth();
        let r = self.mc_refute_core(g, e, a[0]);
        self.m.exit_depth(depth);
        if let Some(p) = r? {
            self.gr_close(g, p)?;
        }
        Ok(())
    }

    fn mc_refute_core(&mut self, g: &mut Grind, e: Expr, body: Expr) -> R<Option<Expr>> {
        let (args, _, _) = self.meta_telescope(body, usize::MAX)?;
        // `mkGenDiseqMask`.
        let mut mask = Vec::new();
        let mut t = body;
        while let E::Pi(_, _, d, b) = self.m.st_ref().get(t) {
            mask.push(!self.m.st_ref().has_loose_bvar(b, 0) && self.mc_eq(g, d).is_some());
            t = b;
        }
        for (&arg, &target) in args.iter().zip(&mask) {
            if !target {
                continue;
            }
            let t = self.m.infer(arg)?;
            let Some((alpha, l, r)) = self.mc_eq(g, t) else { return Ok(None) };
            let r = self.m.instantiate_mvars(r);
            let l2 = if !self.m.st_ref().has_mvar(r) && g.g.eqv(l, r) {
                r
            } else {
                let l2 = self.mc_expose(g, l)?;
                if !self.mc_pattern_like(r)? || !self.is_def_eq_d(l2, r)? {
                    return Ok(None);
                }
                l2
            };
            let h = if alpha.is_some() { self.gr_prove_heq(g, l, l2)? } else { self.gr_prove_eq(g, l, l2, false)? };
            let Some(h) = h else { return Ok(None) };
            if !self.m.is_def_eq(arg, h)? {
                return Ok(None);
            }
        }
        let h = self.gr_of_true(g, e)?;
        let h = self.m.st().apps(h, &args);
        let h = self.m.instantiate_mvars(h);
        Ok((!self.m.has_assignable_mvar(h)).then_some(h))
    }

    /// `isPatternLike`.
    fn mc_pattern_like(&mut self, e: Expr) -> R<bool> {
        let f = self.m.st_ref().app_fn(e);
        Ok(matches!(self.m.st_ref().get(f), E::MVar(_)) || self.constructor_app(e)?.is_some() || self.is_match_value(e)?)
    }

    /// `tryToProveFalse.go`: `e` with the constructors its class has, in depth.
    fn mc_expose(&mut self, g: &mut Grind, e: Expr) -> R<Expr> {
        if !g.g.has(e) {
            return crate::meta::err("internal `grind` error, term has not been internalized");
        }
        let root = g.g.root_node(e);
        if root.ctor {
            let Some((c, all)) = self.constructor_app(root.this)? else { return Ok(root.this) };
            let Some(&crate::env::Kind::Ctor { nparams, .. }) = self.m.const_kind(c) else { return Ok(root.this) };
            let (f, args) = self.m.st_ref().app_args(root.this);
            if args.len() != all.len() {
                return Ok(root.this);
            }
            let mut args = args.to_vec();
            let mut modified = false;
            for a in args.iter_mut().skip(nparams as usize) {
                let b = self.mc_expose(g, *a)?;
                modified |= b != *a;
                *a = b;
            }
            if !modified {
                return Ok(root.this);
            }
            let e = self.m.st().apps(f, &args);
            return self.gr_share(g, e);
        }
        Ok(if root.interpreted { root.this } else { e })
    }

    /// `propagateMatchCondUp`.
    pub(super) fn gr_match_cond_up(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        if self.gr_is_true(g, e) {
            return self.gr_match_cond_down(g, e);
        }
        if !self.mc_satisfied(g, e)? {
            return Ok(());
        }
        let Some(h) = self.mc_proof(g, e)? else { return Ok(()) };
        let h = self.mk_const_app("eq_true", &[], &[e, h]);
        self.gr_push_true(g, e, h);
        Ok(())
    }

    /// `propagateMatchCondDown`.
    pub(super) fn gr_match_cond_down(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        if self.gr_is_true(g, e) && !self.mc_satisfied(g, e)? {
            self.mc_refute(g, e)?;
        }
        Ok(())
    }
}
