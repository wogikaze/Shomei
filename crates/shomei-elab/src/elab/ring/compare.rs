//! `Mathlib.Tactic.Ring.proveLE` and `proveLT` (`Mathlib/Tactic/Ring/Compare.lean`): comparisons whose sides differ
//! by a constant in normal form.

use super::{Coeff, ProdKind, Ring, Sum, SumKind};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::norm_num::{NRes, Ty};
use crate::expr::Expr;
use crate::meta::{R, Transparency, err};
use std::sync::Arc;

/// The constant a polynomial starts with, its term, and the rest.
fn constant(s: &Sum) -> Option<(Expr, &Coeff, &Sum)> {
    let SumKind::Add(m, rest) = &*s.k else { return None };
    match &*m.k {
        ProdKind::Const(c) => Some((m.e, c, rest)),
        ProdKind::Mul(..) => None,
    }
}

impl<C: Core> Elab<C> {
    /// `proveLE` or, with `strict`, `proveLT`, of the goal `g`.
    pub(in crate::elab) fn ring_prove_order(&mut self, g: u32, strict: bool) -> R<()> {
        let ty = self.m.mdecl(g).ty;
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.m.whnf_r(ty)?;
        let (head, args) = self.head_name_args(ty);
        let (want, class) = if strict { ("LT.lt", "IsStrictOrderedRing") } else { ("LE.le", "IsOrderedRing") };
        let &[alpha, _, a, b] = &args[..] else { return err("ring failed: not a comparison") };
        if head != want {
            return err("ring failed: not a comparison");
        }
        let t = Ty { u: self.infer_ty(a)?.u, ty: alpha };
        let cs = self.nn_synth("CommSemiring", t)?;
        let po = self.nn_synth("PartialOrder", t)?;
        let semiring = self.inst_path(t, "CommSemiring", cs, "Semiring")?;
        let goal = self.mk_const_app(class, &[t.u], &[t.ty, semiring, po]);
        let Some(ordered) = self.nn_synth_ty(goal)? else { return self.nn_fail() };
        let mut s = self.atoms(Transparency::Instances)?;
        let nat = s.nat.clone();
        let r = Arc::new(self.mk_ring(t, cs, Some(nat))?);
        let (va, pa) = self.ring_eval(&mut s, &r, a)?;
        let (vb, pb) = self.ring_eval(&mut s, &r, b)?;
        let p = self.ring_order(&r, [po, ordered], strict, &va, &vb)?;
        let (op, inst) = if strict { ("lt", "ltOfPartialOrder") } else { ("le", "leOfPartialOrder") };
        let inst = self.mk_const_app(&format!("Mathlib.Tactic.Ring.{inst}"), &[t.u], &[t.ty, po]);
        let p = self.mk_const_app(&format!("Mathlib.Tactic.Ring.{op}_congr"), &[t.u], &[t.ty, inst, a, va.e, vb.e, b, pa, p, pb]);
        self.m.assign(g, p);
        Ok(())
    }

    /// `evalLE` and `evalLT`.
    fn ring_order(&mut self, r: &Ring, order: [Expr; 2], strict: bool, va: &Sum, vb: &Sum) -> R<Expr> {
        const NOT: &str = "ring failed, ring expressions not equal up to an additive constant";
        const SMALL: &str = "comparison failed, LHS is larger";
        let t = r.t;
        let same = |a: &Sum, b: &Sum| if a.same(b) { Ok(()) } else { err(NOT) };
        let lemma = |me: &mut Self, name: &str, args: &[Expr]| {
            let mut all = vec![t.ty, r.cs, order[0], order[1]];
            all.extend(args);
            me.mk_const_app(&format!("Mathlib.Tactic.Ring.{name}"), &[t.u], &all)
        };
        let below = |me: &mut Self, (a, ra): (Expr, &NRes), (b, rb): (Expr, &NRes)| match me.nn_order_core(t, strict, (a, ra), (b, rb))? {
            NRes::Bool(true, p) => Ok(p),
            _ => err(SMALL),
        };
        if let (SumKind::Zero, SumKind::Zero) = (&*va.k, &*vb.k)
            && strict
        {
            return err(SMALL);
        }
        match (constant(va), constant(vb)) {
            (Some((a, ca, ra)), Some((b, cb, rb))) => {
                same(ra, rb)?;
                let (na, nb) = (self.coeff_result(r, a, ca)?, self.coeff_result(r, b, cb)?);
                let p = below(self, (a, &na), (b, &nb))?;
                Ok(lemma(self, if strict { "add_lt_add_left" } else { "add_le_add_left" }, &[a, b, p, ra.e]))
            }
            (Some((a, ca, ra)), None) => {
                same(ra, vb)?;
                let (na, zero) = (self.coeff_result(r, a, ca)?, self.ring_zero_result(r)?);
                let p = below(self, (a, &na), (r.zero, &zero))?;
                Ok(lemma(self, if strict { "add_lt_of_neg_left" } else { "add_le_of_nonpos_left" }, &[vb.e, a, p]))
            }
            (None, Some((b, cb, rb))) => {
                same(va, rb)?;
                let (nb, zero) = (self.coeff_result(r, b, cb)?, self.ring_zero_result(r)?);
                let p = below(self, (r.zero, &zero), (b, &nb))?;
                Ok(lemma(self, if strict { "lt_add_of_pos_left" } else { "le_add_of_nonneg_left" }, &[va.e, b, p]))
            }
            (None, None) => {
                if strict {
                    return err(NOT);
                }
                same(va, vb)?;
                self.mk_app_m("le_refl", &[va.e])
            }
        }
    }

    /// That the zero of `r` is `0`.
    fn ring_zero_result(&mut self, r: &Ring) -> R<NRes> {
        let inst = self.inst_path(r.t, "CommSemiring", r.cs, "AddMonoidWithOne")?;
        let lit = self.m.st().nat_lit(0);
        let p = self.nn("isNat_zero", &[r.t.u], &[r.t.ty, inst]);
        Ok(NRes::Nat { inst, lit, p })
    }
}
