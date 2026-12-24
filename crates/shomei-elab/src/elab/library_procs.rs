//! Simprocs of the default set that are not about the literals of one type: Lean's `normPowRatInt`
//! (`Meta/Tactic/Grind/Arith/Simproc.lean`) and those that Mathlib declares (`Complex.I_pow_eq_pow_mod'`,
//! `cancelIso`, `Nat.primeFactorsList_ofNat`).

use super::Elab;
use super::lean_meta::unsupported;
use super::norm_num::Rat;
use super::simp::{SRes, SimpCtx, Step};
use crate::core::Core;
use crate::expr::Expr;
use crate::level::LevelStore;
use crate::meta::{R, Transparency};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive, Zero};

impl<C: Core> Elab<C> {
    /// The simproc `proc` (as displayed) on `e`, when it is one of these.
    pub(super) fn library_proc(&mut self, proc: &str, ctx: &SimpCtx, e: Expr) -> R<Option<Step>> {
        Ok(Some(match proc {
            "Lean.Meta.Grind.Arith.normPowRatInt" => match self.pow_rat_int(ctx, e)? {
                Some(v) => Step::Done(SRes::same(v)),
                None => Step::Continue(None),
            },
            "Complex.I_pow_eq_pow_mod'" => self.complex_i_pow(e)?,
            "cancelIso" => self.cancel_iso(e)?,
            "Nat.primeFactorsList_ofNat" => {
                let (head, a) = self.head_name_args(e);
                if head != "Nat.primeFactorsList" || a.len() != 1 {
                    return Ok(Some(Step::Continue(None)));
                }
                let n = self.m.whnf_r(a[0])?;
                if self.head_name_args(n).0 == "OfNat.ofNat" {
                    return Err(unsupported("the simproc `Nat.primeFactorsList_ofNat`"));
                }
                Step::Continue(None)
            }
            _ => return Ok(None),
        }))
    }

    /// Whether `dsimp` leaves the library's simproc `proc` out, as it proves its result.
    pub(super) fn library_proc_proves(&self, proc: &str) -> bool {
        matches!(proc, "Complex.I_pow_eq_pow_mod'" | "cancelIso" | "Nat.primeFactorsList_ofNat")
    }

    /// `normPowRatInt`: a rational literal to the power of an integer literal that is not negative.
    pub(in crate::elab) fn pow_rat_int(&mut self, ctx: &SimpCtx, e: Expr) -> R<Option<Expr>> {
        let _ = ctx;
        let (head, a) = self.head_name_args(e);
        if head != "HPow.hPow" || a.len() != 6 {
            return Ok(None);
        }
        let Some(base) = self.rat_value(a[4])? else { return Ok(None) };
        let exponent = self.m.st().strip_mdata(a[5]);
        let Some(k) = self.lit_int(exponent) else { return Ok(None) };
        if !self.m.check_exponent(k.magnitude(), true) || k.is_negative() {
            return Ok(None);
        }
        let Some(k) = k.to_u32() else { return Err(unsupported("a power this large")) };
        Ok(Some(self.rat_lit_expr(&Rat { num: base.num.pow(k), den: base.den.pow(k) })))
    }

    /// `getRatValue?`.
    fn rat_value(&mut self, e: Expr) -> R<Option<Rat>> {
        let (head, a) = self.head_name_args(e);
        if head != "HDiv.hDiv" || a.len() != 6 {
            return Ok(self.rat_value_num(e)?.map(Rat::int));
        }
        let Some(n) = self.rat_value_num(a[4])? else { return Ok(None) };
        let Some(d) = self.rat_numeral(a[5])? else { return Ok(None) };
        // Division by zero is zero.
        Ok(Some(if d.is_zero() { Rat::int(BigInt::zero()) } else { Rat::new(n, d) }))
    }

    fn rat_value_num(&mut self, e: Expr) -> R<Option<BigInt>> {
        if let Some(n) = self.rat_numeral(e)? {
            return Ok(Some(BigInt::from(n)));
        }
        let e = self.m.st().strip_mdata(e);
        let (head, a) = self.head_name_args(e);
        if head != "Neg.neg" || a.len() != 3 {
            return Ok(None);
        }
        Ok(self.rat_numeral(a[2])?.map(|n| -BigInt::from(n)))
    }

    /// `getOfNatValue? e ``Rat`.
    fn rat_numeral(&mut self, e: Expr) -> R<Option<BigUint>> {
        let e = self.m.st().strip_mdata(e);
        let (head, a) = self.head_name_args(e);
        if head != "OfNat.ofNat" || a.len() != 3 {
            return Ok(None);
        }
        let ty = self.m.with_transparency(Transparency::Default, |m| m.whnf(a[0]))?;
        if self.head_name_args(ty).0 != "Rat" {
            return Ok(None);
        }
        let raw = self.m.st().strip_mdata(a[1]);
        Ok(self.raw_nat_lit(raw))
    }

    /// `toExpr` on a rational number.
    fn rat_lit_expr(&mut self, q: &Rat) -> Expr {
        let zero = LevelStore::ZERO;
        let rat = self.mk_const_app("Rat", &[], &[]);
        let n = self.rat_int_expr(&q.num);
        if q.den.is_one() {
            return n;
        }
        let d = self.rat_int_expr(&BigInt::from(q.den.clone()));
        let inst = self.mk_const_app("Rat.instDiv", &[], &[]);
        let inst = self.mk_const_app("instHDiv", &[zero], &[rat, inst]);
        self.mk_const_app("HDiv.hDiv", &[zero, zero, zero], &[rat, rat, rat, inst, n, d])
    }

    fn rat_int_expr(&mut self, i: &BigInt) -> Expr {
        let zero = LevelStore::ZERO;
        let rat = self.mk_const_app("Rat", &[], &[]);
        let raw = self.m.mk_nat_big(i.magnitude().clone());
        let inst = self.mk_const_app("Rat.instOfNat", &[], &[raw]);
        let n = self.mk_const_app("OfNat.ofNat", &[zero], &[rat, raw, inst]);
        if !i.is_negative() {
            return n;
        }
        let neg = self.mk_const_app("Rat.instNeg", &[], &[]);
        self.mk_const_app("Neg.neg", &[zero], &[rat, neg, n])
    }

    /// `Complex.I_pow_eq_pow_mod'`: `I ^ n` is `I ^ (n % 4)` for a literal `n` of 4 or more.
    fn complex_i_pow(&mut self, e: Expr) -> R<Step> {
        let pass = Ok(Step::Continue(None));
        let (head, a) = self.head_name_args(e);
        if head != "HPow.hPow" || a.len() != 6 {
            return pass;
        }
        let (Some(k), nat) = (self.head_name_args(a[5]).1.get(1).copied(), self.m.k().nat) else { return pass };
        if self.head_name_args(a[5]).0 != "OfNat.ofNat" || !self.m.st_ref().is_const_of(a[1], nat) {
            return pass;
        }
        let base = self.m.whnf_r(a[4])?;
        let four = BigUint::from(4u32);
        if self.head_name_args(base).0 != "Complex.I" || self.raw_nat_lit(k).is_none_or(|k| k < four) {
            return pass;
        }
        let proof = self.mk_const_app("Complex.I_pow_eq_pow_mod", &[], &[a[5]]);
        let ty = self.m.infer(proof)?;
        let (_, sides) = self.head_name_args(ty);
        let &[_, _, r] = &sides[..] else { return pass };
        Ok(Step::Visit(SRes::new(r, Some(proof))))
    }

    /// `cancelIso` on `f ≫ g`.  Shomei only runs it as far as the objects and the instance `IsIso f`: what comes then
    /// is `push`.
    fn cancel_iso(&mut self, e: Expr) -> R<Step> {
        let pass = Ok(Step::Continue(None));
        let (head, a) = self.head_name_args(e);
        let &[c, _, x, y, t, f, g] = &a[..] else { return pass };
        if head != "CategoryTheory.CategoryStruct.comp" {
            return pass;
        }
        let (head, b) = self.head_name_args(g);
        // Of `f ≫ g ≫ h` the inverse of `f` is looked for in `g : y ⟶ z`.
        let z = if head == "CategoryTheory.CategoryStruct.comp" && b.len() == 7 { b[3] } else { t };
        if !self.with_new_mctx_depth(|me| me.m.is_def_eq(z, x))? {
            return pass;
        }
        let inv = self.m.n("CategoryTheory.inv");
        let inverse = self.observing(|me| me.mk_app_opt_m(inv, &[Some(c), None, Some(x), Some(y), Some(f), None]))?;
        if inverse.is_none() {
            return pass;
        }
        Err(unsupported("the simproc `cancelIso` on an isomorphism"))
    }
}
