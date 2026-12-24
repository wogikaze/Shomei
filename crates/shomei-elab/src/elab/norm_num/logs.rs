//! Mathlib's `@[norm_num]` extensions for logarithms of natural numbers (`NormNum/NatLog.lean`), the Fibonacci
//! numbers (`NormNum/NatFib.lean`), and squares of rational numbers (`NormNum/IsSquare.lean`).

use super::result::{NRes, Ty};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::Expr;
use crate::meta::R;
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};

impl<C: Core> Elab<C> {
    /// The extension `short`, when it is one of these.
    pub(super) fn nn_log_extension(&mut self, short: &str, _t: Ty, e: Expr) -> Option<R<NRes>> {
        Some(match short {
            "evalNatLog" => self.nn_nat_log(e, false),
            "evalNatClog" => self.nn_nat_log(e, true),
            "evalNatFib" => self.nn_nat_fib(e),
            "evalIsSquareRat" => self.nn_square_rat(e),
            _ => return None,
        })
    }

    fn nn_nat_log(&mut self, e: Expr, clog: bool) -> R<NRes> {
        let (_, [b, n]) = self.nn_op_args(e)?;
        let ((eb, pb), (en, pn)) = (self.derive_nat(b)?, self.derive_nat(n)?);
        let (ek, pf) = if clog { self.prove_nat_clog(eb, en) } else { self.prove_nat_log(eb, en) };
        let p = self.nn(if clog { "isNat_clog" } else { "isNat_log" }, &[], &[b, eb, n, en, ek, pb, pn, pf]);
        Ok(NRes::Nat { inst: self.nat_amo(), lit: ek, p })
    }

    /// `proveNatLog`.
    fn prove_nat_log(&mut self, eb: Expr, en: Expr) -> (Expr, Expr) {
        let (b, n) = (self.lit_of(eb), self.lit_of(en));
        let zero = self.m.st().nat_lit(0);
        if b.is_zero() || b.is_one() {
            return (zero, self.nn(if b.is_zero() { "nat_log_zero" } else { "nat_log_one" }, &[], &[en]));
        }
        let yes = self.refl_bool(true);
        if n < b {
            return (zero, self.nn("nat_log_helper0", &[], &[eb, en, yes]));
        }
        // The greatest `k` with `b ^ k ≤ n`.
        let (mut k, mut power) = (0, b.clone());
        while power <= n {
            power *= &b;
            k += 1;
        }
        let ek = self.m.st().nat_lit(k);
        (ek, self.nn("nat_log_helper", &[], &[eb, en, ek, yes, yes]))
    }

    /// `proveNatClog`.
    fn prove_nat_clog(&mut self, eb: Expr, en: Expr) -> (Expr, Expr) {
        let (b, n) = (self.lit_of(eb), self.lit_of(en));
        let (zero, yes, one) = (self.m.st().nat_lit(0), self.refl_bool(true), BigUint::one());
        if b <= one || n <= one {
            let lemma = if b <= one { "nat_clog_zero_left" } else { "nat_clog_zero_right" };
            return (zero, self.nn(lemma, &[], &[eb, en, yes]));
        }
        // The greatest `k` with `b ^ k < n`.
        let (mut k, mut power) = (0, b.clone());
        while power < n {
            power *= &b;
            k += 1;
        }
        let (ek, next) = (self.m.st().nat_lit(k), self.m.st().nat_lit(k + 1));
        (next, self.nn("nat_clog_helper", &[], &[eb, ek, en, yes, yes]))
    }

    fn nn_nat_fib(&mut self, e: Expr) -> R<NRes> {
        let (_, [x]) = self.nn_op_args(e)?;
        let (ex, p) = self.derive_nat(x)?;
        let n = self.lit_of(ex);
        let (ey, pf) = match n.to_u8().filter(|&n| n <= 2) {
            Some(n) => {
                let value = self.m.st().nat_lit(u64::from(n.min(1)));
                (value, self.mk_const_app(["Nat.fib_zero", "Nat.fib_one", "Nat.fib_two"][usize::from(n)], &[], &[]))
            }
            None => {
                let (en, ea, eb, h) = self.prove_nat_fib_aux(&n / 2u32);
                let (a, b) = (self.lit_of(ea), self.lit_of(eb));
                let (lemma, value) = if n.is_even() {
                    ("isFibAux_two_mul_done", &a * (&b * 2u32 - &a))
                } else {
                    ("isFibAux_two_mul_add_one_done", &a * &a + &b * &b)
                };
                let value = self.m.mk_nat_big(value);
                let (hn, h1) = (self.refl_nat(ex), self.refl_nat(value));
                (value, self.nn(lemma, &[], &[en, ea, eb, ex, value, h, hn, h1]))
            }
        };
        let p = self.nn("isNat_fib", &[], &[x, ex, ey, p, pf]);
        Ok(NRes::Nat { inst: self.nat_amo(), lit: ey, p })
    }

    /// `proveNatFibAux`: the literal of `n`, the Fibonacci numbers of `n` and `n + 1`, and the proof.
    fn prove_nat_fib_aux(&mut self, n: BigUint) -> (Expr, Expr, Expr, Expr) {
        let en = self.m.mk_nat_big(n.clone());
        let one = self.m.st().nat_lit(1);
        if n.is_zero() || n.is_one() {
            let lemma = if n.is_zero() { "isFibAux_zero" } else { "isFibAux_one" };
            return (en, if n.is_zero() { en } else { one }, one, self.nn(lemma, &[], &[]));
        }
        let (half, ea, eb, h) = self.prove_nat_fib_aux(&n / 2u32);
        let (a, b) = (self.lit_of(ea), self.lit_of(eb));
        let squares = &a * &a + &b * &b;
        let (lemma, a, b) = if n.is_even() {
            ("isFibAux_two_mul", &a * (&b * 2u32 - &a), squares)
        } else {
            ("isFibAux_two_mul_add_one", squares, &b * (&a * 2u32 + &b))
        };
        let (a, b) = (self.m.mk_nat_big(a), self.m.mk_nat_big(b));
        let (hn, h1, h2) = (self.refl_nat(en), self.refl_nat(a), self.refl_nat(b));
        (en, a, b, self.nn(lemma, &[], &[half, ea, eb, en, a, b, h, hn, h1, h2]))
    }

    fn nn_square_rat(&mut self, e: Expr) -> R<NRes> {
        let [_, _, a] = self.nn_const_args(e, "IsSquare")?;
        let rat = self.ty_named("Rat");
        match self.nn_derive(rat, a)? {
            NRes::Nat { lit, p, .. } => self.nn_square_by("iff_isSquare_of_isNat_rat", e, &[a, lit, p]),
            NRes::NegNat { lit, p, .. } => self.nn_square_by("iff_isSquare_of_isInt_rat", e, &[a, lit, p]),
            NRes::NNRat { n, d, p, .. } => {
                let (square, pn) = self.nn_nat_is_square(n)?;
                if !square {
                    let (_, he) = self.prove_nat_gcd(n, d);
                    return Ok(NRes::Bool(false, self.nn("not_isSquare_of_isNNRat_rat_of_num", &[], &[a, n, d, pn, he, p])));
                }
                let (square, pd) = self.nn_nat_is_square(d)?;
                if square {
                    return Ok(NRes::Bool(true, self.nn("isSquare_of_isNNRat_rat", &[], &[a, n, d, pn, pd, p])));
                }
                let (_, he) = self.prove_nat_gcd(n, d);
                Ok(NRes::Bool(false, self.nn("not_isSquare_of_isNNRat_rat_of_den", &[], &[a, n, d, pd, he, p])))
            }
            NRes::NegNNRat { n, d, p, .. } => {
                let (pn, pd) = (self.nn_nat_nonzero(n)?, self.nn_nat_nonzero(d)?);
                Ok(NRes::Bool(false, self.nn("not_isSquare_of_isRat_neg", &[], &[a, n, d, pn, pd, p])))
            }
            NRes::Bool(..) => self.nn_fail(),
        }
    }

    /// `deriveBoolOfIff` by a lemma that states `p ↔ IsSquare a`.
    pub(super) fn nn_square_by(&mut self, lemma: &str, e: Expr, args: &[Expr]) -> R<NRes> {
        let iff = self.nn(lemma, &[], args);
        let ty = self.m.infer(iff)?;
        let (_, sides) = self.m.st_ref().app_args(ty);
        let &[l, r] = &sides[..] else { return self.nn_fail() };
        let iff = self.mk_const_app("Iff.symm", &[], &[l, r, iff]);
        self.nn_by_iff(e, iff)
    }

    /// `deriveBool q(IsSquare $n)`.
    fn nn_nat_is_square(&mut self, n: Expr) -> R<(bool, Expr)> {
        let nat = self.ty_named("Nat");
        let mul = self.mk_const_app("instMulNat", &[], &[]);
        let goal = self.mk_const_app("IsSquare", &[nat.u], &[nat.ty, mul, n]);
        let prop = self.ty_prop();
        match self.nn_derive(prop, goal)? {
            NRes::Bool(b, p) => Ok((b, p)),
            _ => self.nn_fail(),
        }
    }

    /// `deriveBool q($n = 0)`, when it is false.
    fn nn_nat_nonzero(&mut self, n: Expr) -> R<Expr> {
        let zero = self.nat_expr(BigUint::zero());
        let goal = self.mk_app_m("Eq", &[n, zero])?;
        let prop = self.ty_prop();
        match self.nn_derive(prop, goal)? {
            NRes::Bool(false, p) => Ok(p),
            _ => self.nn_fail(),
        }
    }
}
