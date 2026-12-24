//! More of Mathlib's `@[norm_num]` extensions: greatest common divisors (`NormNum/GCD.lean`), the floors
//! (`Algebra/Order/Floor`, `Data/Rat/Floor.lean`), congruences, parity, squares and their roots, and powers of real
//! numbers (`Analysis/SpecialFunctions/Pow/Real.lean`).

use super::result::{NRes, Rat, Ty};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::Expr;
use crate::meta::R;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

impl<C: Core> Elab<C> {
    /// The extension `short`, when it is one of these.
    pub(super) fn nn_number_extension(&mut self, short: &str, t: Ty, e: Expr) -> Option<R<NRes>> {
        Some(match short {
            "evalNatGCD" | "evalNatLCM" => self.nn_nat_gcd(e, short == "evalNatLCM"),
            "evalIntGCD" | "evalIntLCM" => self.nn_int_gcd(e, short == "evalIntLCM"),
            "evalRatNum" | "evalRatDen" => self.nn_rat_part(e, short == "evalRatNum"),
            "evalNatModEq" => self.nn_mod_eq(e, "Nat.ModEq", "Nat.modEq_iff_dvd"),
            "evalIntModEq" => self.nn_mod_eq(e, "Int.ModEq", "Int.modEq_iff_dvd"),
            "evalEven" => self.nn_parity(e, "Even", ["Nat.even_iff", "Int.even_iff"]),
            "evalOdd" => self.nn_parity(e, "Odd", ["Nat.odd_iff", "Int.odd_iff"]),
            "evalNatSqrt" => self.nn_nat_sqrt(e),
            "evalIsSquareNat" => self.nn_square_nat(e),
            "evalIsSquareInt" => self.nn_square_int(e),
            "evalIntFloor" => self.nn_floor(e, "Int.floor"),
            "evalIntCeil" => self.nn_floor(e, "Int.ceil"),
            "evalIntFract" => self.nn_floor(e, "Int.fract"),
            "evalNatFloor" => self.nn_nat_floor(e, false),
            "evalNatCeil" => self.nn_nat_floor(e, true),
            "evalRound" => self.nn_round(e),
            "evalIntIsCoprime" => self.nn_int_coprime(e),
            "evalRPow" => self.nn_rpow(t, e, false),
            "evalNNRealRPow" => self.nn_rpow(t, e, true),
            "evalRealSqrt" => self.nn_real_sqrt(t, e, false),
            "evalNNRealSqrt" => self.nn_real_sqrt(t, e, true),
            _ => return None,
        })
    }

    /// A lemma applied as `mkAppOptM` applies it.
    fn nn_lemma(&mut self, name: &str, xs: &[Option<Expr>]) -> R<Expr> {
        let c = self.m.n(name);
        self.mk_app_opt_m(c, xs)
    }

    fn big_lit(&mut self, n: BigUint) -> Expr {
        self.m.mk_nat_big(n)
    }

    // Greatest common divisors.

    /// `proveNatGCD`: the divisor and the proof, for raw literals.
    pub(in crate::elab) fn prove_nat_gcd(&mut self, ex: Expr, ey: Expr) -> (Expr, Expr) {
        let (x, y) = (self.lit_of(ex), self.lit_of(ey));
        let one = self.m.st().nat_lit(1);
        if x.is_zero() {
            return (ey, self.mk_const_app("Nat.gcd_zero_left", &[], &[ey]));
        }
        if y.is_zero() {
            return (ex, self.mk_const_app("Nat.gcd_zero_right", &[], &[ex]));
        }
        if x.is_one() {
            return (one, self.mk_const_app("Nat.gcd_one_left", &[], &[ey]));
        }
        if y.is_one() {
            return (one, self.mk_const_app("Nat.gcd_one_right", &[], &[ex]));
        }
        // `Nat.xgcdAux x 1 0 y 0 1`.
        let (mut r, mut s, mut t) = (BigInt::from(x.clone()), BigInt::one(), BigInt::zero());
        let (mut r2, mut s2, mut t2) = (BigInt::from(y.clone()), BigInt::zero(), BigInt::one());
        while !r.is_zero() {
            let q = &r2 / &r;
            let next = (&r2 - &q * &r, &s2 - &q * &s, &t2 - &q * &t);
            (r2, s2, t2) = (r, s, t);
            (r, s, t) = next;
        }
        let (d, a, b) = (r2.magnitude().clone(), s2, t2);
        let zero = self.m.st().nat_lit(0);
        if d == x {
            let h = self.refl_nat(zero);
            return (ex, self.nn("nat_gcd_helper_dvd_left", &[], &[ex, ey, h]));
        }
        if d == y {
            let h = self.refl_nat(zero);
            return (ey, self.nn("nat_gcd_helper_dvd_right", &[], &[ex, ey, h]));
        }
        let (ea, eb) = (self.big_lit(a.magnitude().clone()), self.big_lit(b.magnitude().clone()));
        // The side without the remainder.
        let (left, value) = if a.is_negative() { (false, &y * b.magnitude()) } else { (true, &x * a.magnitude()) };
        let value = self.big_lit(value);
        let h = self.refl_nat(value);
        if d.is_one() {
            let lemma = if left { "nat_gcd_helper_2'" } else { "nat_gcd_helper_1'" };
            return (one, self.nn(lemma, &[], &[ex, ey, ea, eb, h]));
        }
        let ed = self.big_lit(d);
        let h0 = self.refl_nat(zero);
        let lemma = if left { "nat_gcd_helper_2" } else { "nat_gcd_helper_1" };
        (ed, self.nn(lemma, &[], &[ed, ex, ey, ea, eb, h0, h0, h]))
    }

    /// `proveNatLCM`.
    fn prove_nat_lcm(&mut self, ex: Expr, ey: Expr) -> (Expr, Expr) {
        let (x, y) = (self.lit_of(ex), self.lit_of(ey));
        let zero = self.m.st().nat_lit(0);
        if x.is_zero() {
            return (zero, self.mk_const_app("Nat.lcm_zero_left", &[], &[ey]));
        }
        if y.is_zero() {
            return (zero, self.mk_const_app("Nat.lcm_zero_right", &[], &[ex]));
        }
        if x.is_one() {
            return (ey, self.mk_const_app("Nat.lcm_one_left", &[], &[ey]));
        }
        if y.is_one() {
            return (ex, self.mk_const_app("Nat.lcm_one_right", &[], &[ex]));
        }
        let (ed, pd) = self.prove_nat_gcd(ex, ey);
        let product = &x * &y;
        let em = &product / self.lit_of(ed);
        let (em, product) = (self.big_lit(em), self.big_lit(product));
        let (h0, h) = (self.refl_bool(false), self.refl_nat(product));
        (em, self.nn("nat_lcm_helper", &[], &[ex, ey, ed, em, pd, h0, h]))
    }

    fn nn_nat_gcd(&mut self, e: Expr, lcm: bool) -> R<NRes> {
        let (_, [x, y]) = self.nn_op_args(e)?;
        let ((ex, p), (ey, q)) = (self.derive_nat(x)?, self.derive_nat(y)?);
        let (ed, pf) = if lcm { self.prove_nat_lcm(ex, ey) } else { self.prove_nat_gcd(ex, ey) };
        let p = self.nn(if lcm { "isNat_lcm" } else { "isNat_gcd" }, &[], &[x, y, ex, ey, ed, p, q, pf]);
        Ok(NRes::Nat { inst: self.nat_amo(), lit: ed, p })
    }

    /// `rawIntLitNatAbs`: the absolute value of a raw integer literal; the proof is by computation.
    fn nat_abs_lit(&mut self, value: &BigInt) -> (Expr, Expr) {
        let lit = self.big_lit(value.magnitude().clone());
        (lit, self.refl_nat(lit))
    }

    fn nn_int_gcd(&mut self, e: Expr, lcm: bool) -> R<NRes> {
        let (_, [x, y]) = self.nn_op_args(e)?;
        let int = self.ty_named("Int");
        let ring = self.mk_const_app("Int.instRing", &[], &[]);
        let rx = self.nn_derive(int, x)?;
        let (vx, ex, p) = self.to_int(int, x, ring, &rx)?;
        let ry = self.nn_derive(int, y)?;
        let (vy, ey, q) = self.to_int(int, y, ring, &ry)?;
        let ((ax, hx), (ay, hy)) = (self.nat_abs_lit(&vx), self.nat_abs_lit(&vy));
        let (ed, pf) = if lcm { self.prove_nat_lcm(ax, ay) } else { self.prove_nat_gcd(ax, ay) };
        let pf = self.nn(if lcm { "int_lcm_helper" } else { "int_gcd_helper" }, &[], &[ex, ey, ax, ay, ed, hx, hy, pf]);
        let p = self.nn(if lcm { "isInt_lcm" } else { "isInt_gcd" }, &[], &[x, y, ex, ey, ed, p, q, pf]);
        Ok(NRes::Nat { inst: self.nat_amo(), lit: ed, p })
    }

    /// `evalIntIsCoprime`.
    fn nn_int_coprime(&mut self, e: Expr) -> R<NRes> {
        let (_, [x, y]) = self.nn_op_args(e)?;
        let int = self.ty_named("Int");
        let ring = self.mk_const_app("Int.instRing", &[], &[]);
        let rx = self.nn_derive(int, x)?;
        let (vx, ex, p) = self.to_int(int, x, ring, &rx)?;
        let ry = self.nn_derive(int, y)?;
        let (vy, ey, q) = self.to_int(int, y, ring, &ry)?;
        let ((ax, hx), (ay, hy)) = (self.nat_abs_lit(&vx), self.nat_abs_lit(&vy));
        let (ed, pf) = self.prove_nat_gcd(ax, ay);
        let pf = self.nn("int_gcd_helper", &[], &[ex, ey, ax, ay, ed, hx, hy, pf]);
        if self.lit_of(ed).is_one() {
            let iff = self.mk_const_app("Int.isCoprime_iff_gcd_eq_one", &[], &[ex, ey]);
            let ty = self.m.infer(iff)?;
            let (_, sides) = self.m.st_ref().app_args(ty);
            let &[l, r] = &sides[..] else { return self.nn_fail() };
            let h = self.mk_const_app("Iff.mpr", &[], &[l, r, iff, pf]);
            return Ok(NRes::Bool(true, self.nn("isInt_isCoprime", &[], &[x, y, ex, ey, p, q, h])));
        }
        let no = self.refl_bool(false);
        let h = self.nn("int_not_isCoprime_helper", &[], &[ex, ey, ed, pf, no]);
        Ok(NRes::Bool(false, self.nn("isInt_not_isCoprime", &[], &[x, y, ex, ey, p, q, h])))
    }

    /// `evalRatNum`, `evalRatDen`.
    fn nn_rat_part(&mut self, e: Expr, num: bool) -> R<NRes> {
        let whole = self.m.whnf_r(e)?;
        let crate::expr::E::Proj(_, _, q) = self.m.st_ref().get(whole) else { return self.nn_fail() };
        let rat = self.ty_named("Rat");
        let dr = self.nn_synth("DivisionRing", rat)?;
        let r = self.nn_derive(rat, q)?;
        let (value, n, d, p) = self.to_rat(rat, q, dr, &r)?;
        let (abs, hn) = self.nat_abs_lit(&value.num);
        let (_, pf) = self.prove_nat_gcd(abs, d);
        let lemma = if num { "isInt_ratNum" } else { "isNat_ratDen" };
        let p = self.nn(lemma, &[], &[q, n, abs, d, p, hn, pf]);
        if num {
            let int = self.ty_named("Int");
            let ring = self.mk_const_app("Int.instRing", &[], &[]);
            return Ok(self.res_int(int, e, ring, n, &value.num, p));
        }
        Ok(NRes::Nat { inst: self.nat_amo(), lit: d, p })
    }

    // Propositions decided by another.

    /// `deriveBoolOfIff`: `iff : e ↔ p`, and `p` decided.
    fn nn_by_iff(&mut self, e: Expr, iff: Expr) -> R<NRes> {
        let ty = self.m.infer(iff)?;
        let ty = self.m.instantiate_mvars(ty);
        let (_, args) = self.m.st_ref().app_args(ty);
        let &[a, p] = &args[..] else { return self.nn_fail() };
        if !self.m.is_def_eq(a, e)? {
            return self.nn_fail();
        }
        let prop = self.ty_prop();
        match self.nn_derive(prop, p)? {
            NRes::Bool(true, h) => Ok(NRes::Bool(true, self.mk_const_app("Iff.mpr", &[], &[a, p, iff, h]))),
            NRes::Bool(false, h) => {
                let mp = self.mk_const_app("Iff.mp", &[], &[a, p, iff]);
                Ok(NRes::Bool(false, self.mk_const_app("mt", &[], &[a, p, mp, h])))
            }
            _ => self.nn_fail(),
        }
    }

    fn nn_mod_eq(&mut self, e: Expr, c: &str, lemma: &str) -> R<NRes> {
        let [n, a, b] = self.nn_const_args(e, c)?;
        let iff = self.mk_const_app(lemma, &[], &[n, a, b]);
        self.nn_by_iff(e, iff)
    }

    fn nn_parity(&mut self, e: Expr, c: &str, lemmas: [&str; 2]) -> R<NRes> {
        let [ty, _, a] = self.nn_const_args(e, c)?;
        let ty = self.m.whnf_r(ty)?;
        let nat = self.ty_named("Nat").ty;
        let int = self.ty_named("Int").ty;
        let lemma = if ty == nat { lemmas[0] } else if ty == int { lemmas[1] } else { return self.nn_fail() };
        let iff = self.mk_const_app(lemma, &[], &[a]);
        self.nn_by_iff(e, iff)
    }

    // Squares.

    fn nn_nat_sqrt(&mut self, e: Expr) -> R<NRes> {
        let (_, [x]) = self.nn_op_args(e)?;
        let (ex, p) = self.derive_nat(x)?;
        let v = self.lit_of(ex);
        let (ey, pf) = if v.is_zero() || v.is_one() {
            (ex, self.mk_const_app(if v.is_zero() { "Nat.sqrt_zero" } else { "Nat.sqrt_one" }, &[], &[]))
        } else {
            let y = v.sqrt();
            let r = &v - &y * &y;
            let (ey, er) = (self.big_lit(y), self.big_lit(r));
            let (h, le) = (self.refl_nat(ex), self.refl_bool(true));
            (ey, self.nn("nat_sqrt_helper", &[], &[ex, ey, er, h, le]))
        };
        let p = self.nn("isNat_sqrt", &[], &[x, ex, ey, p, pf]);
        Ok(NRes::Nat { inst: self.nat_amo(), lit: ey, p })
    }

    fn nn_square_nat(&mut self, e: Expr) -> R<NRes> {
        let [_, _, a] = self.nn_const_args(e, "IsSquare")?;
        let (n, pa) = self.derive_nat(a)?;
        let v = self.lit_of(n);
        let m = v.sqrt();
        let square = &m * &m;
        let em = self.big_lit(m);
        if square == v {
            let h = self.refl_nat(n);
            return Ok(NRes::Bool(true, self.nn("isSquare_nat_of_isNat", &[], &[a, n, pa, em, h])));
        }
        let ek = self.big_lit(square);
        let (h, yes) = (self.refl_nat(ek), self.refl_bool(true));
        Ok(NRes::Bool(false, self.nn("not_isSquare_nat_of_isNat", &[], &[a, n, pa, em, ek, h, yes, yes])))
    }

    fn nn_square_int(&mut self, e: Expr) -> R<NRes> {
        let [_, _, a] = self.nn_const_args(e, "IsSquare")?;
        let int = self.ty_named("Int");
        let (lemma, n, p) = match self.nn_derive(int, a)? {
            NRes::Nat { lit, p, .. } => ("iff_isSquare_int_of_isNat", lit, p),
            NRes::NegNat { lit, p, .. } => ("iff_isSquare_of_isInt_int", lit, p),
            _ => return self.nn_fail(),
        };
        let iff = self.nn(lemma, &[], &[a, n, p]);
        let ty = self.m.infer(iff)?;
        let (_, args) = self.m.st_ref().app_args(ty);
        let &[l, r] = &args[..] else { return self.nn_fail() };
        let iff = self.mk_const_app("Iff.symm", &[], &[l, r, iff]);
        self.nn_by_iff(e, iff)
    }

    // Floors.

    /// `Int.floor`, `Int.ceil` and `Int.fract`.
    fn nn_floor(&mut self, e: Expr, c: &str) -> R<NRes> {
        let [ty, ring, order, floor, x] = self.nn_const_args(e, c)?;
        let u = self.m.get_level(ty)?;
        let Some(u) = self.m.dec_level(u) else { return self.nn_fail() };
        let t = Ty { u, ty };
        let r = self.nn_derive(t, x)?;
        let int_ring = self.mk_const_app("Int.instRing", &[], &[]);
        let zero = self.m.st().nat_lit(0);
        let fract = c == "Int.fract";
        let [whole, whole_neg, part, part_neg] = match c {
            "Int.floor" => ["Rat.isNat_intFloor", "Rat.isInt_intFloor", "Rat.isNat_intFloor_ofIsNNRat", "Rat.isInt_intFloor_ofIsRat_neg"],
            "Int.ceil" => ["Rat.isNat_intCeil", "Rat.isInt_intCeil", "Rat.isNat_intCeil_ofIsNNRat", "Rat.isInt_intCeil_ofIsRat_neg"],
            _ => ["Rat.isNat_intFract_of_isNat", "Rat.isNat_intFract_of_isInt", "Rat.isNNRat_intFract_of_isNNRat", "Rat.isRat_intFract_of_isRat_negOfNat"],
        };
        let some = Some;
        match r {
            NRes::Bool(..) => self.nn_fail(),
            NRes::Nat { lit, p, .. } => {
                let p = self.nn_lemma(whole, &[some(ty), some(ring), some(order), some(floor), some(x), some(lit), some(p)])?;
                if fract {
                    let inst = self.nn("instAddMonoidWithOne", &[t.u], &[t.ty, ring]);
                    return Ok(NRes::Nat { inst, lit: zero, p });
                }
                Ok(NRes::Nat { inst: self.int_amo(), lit, p })
            }
            NRes::NegNat { lit, p, .. } => {
                let z = self.raw_int_of(true, lit);
                let p = self.nn_lemma(whole_neg, &[some(ty), some(ring), some(order), some(floor), some(x), some(z), some(p)])?;
                if fract {
                    let inst = self.nn("instAddMonoidWithOne", &[t.u], &[t.ty, ring]);
                    return Ok(NRes::Nat { inst, lit: zero, p });
                }
                Ok(NRes::NegNat { inst: int_ring, lit, p })
            }
            NRes::NNRat { q, n, d, p, .. } | NRes::NegNNRat { q, n, d, p, .. } => {
                let negative = q.num.is_negative();
                let field = self.nn_synth("Field", t)?;
                let p = self.nn_lemma(
                    if negative { part_neg } else { part },
                    &[some(ty), some(field), some(order), None, some(floor), some(x), some(n), some(d), some(p)],
                )?;
                let den = BigInt::from(q.den.clone());
                let (down, rest) = q.num.div_mod_floor(&den);
                if fract {
                    let value = Rat::new(rest.clone(), q.den.clone());
                    if negative {
                        let dr = self.nn_synth("DivisionRing", t)?;
                        let z = self.raw_int(&rest);
                        return self.res_rat(t, e, dr, value, z, d, p);
                    }
                    let ds = self.nn_synth("DivisionSemiring", t)?;
                    let n = self.big_lit(rest.magnitude().clone());
                    return self.res_nnrat(t, e, ds, value, n, d, p);
                }
                let z = if c == "Int.floor" { down } else { down + 1 };
                let lit = self.big_lit(z.magnitude().clone());
                Ok(if negative { NRes::NegNat { inst: int_ring, lit, p } } else { NRes::Nat { inst: self.int_amo(), lit, p } })
            }
        }
    }

    /// `Nat.floor`, or `Nat.ceil`.
    fn nn_nat_floor(&mut self, e: Expr, ceil: bool) -> R<NRes> {
        let [ty, semiring, _, floor, x] = self.nn_const_args(e, if ceil { "Nat.ceil" } else { "Nat.floor" })?;
        let u = self.m.get_level(ty)?;
        let Some(u) = self.m.dec_level(u) else { return self.nn_fail() };
        let t = Ty { u, ty };
        let lemma = |form: &str| format!("Mathlib.Meta.NormNum.{form}.nat{}", if ceil { "Ceil" } else { "Floor" });
        let r = self.nn_derive(t, x)?;
        let order = self.nn_synth("LinearOrder", t)?;
        let inst = self.nat_amo();
        match r {
            NRes::Bool(..) => self.nn_fail(),
            NRes::Nat { lit, p, .. } => {
                let p = self.nn_lemma(&lemma("IsNat"), &[Some(ty), Some(semiring), Some(order), Some(floor), Some(x), Some(lit), Some(p)])?;
                Ok(NRes::Nat { inst, lit, p })
            }
            NRes::NNRat { q, n, d, p, .. } => {
                let field = self.nn_synth("Semifield", t)?;
                let num = q.num.magnitude();
                let z = if ceil { num.div_ceil(&q.den) } else { num / &q.den };
                let z = self.big_lit(z);
                // That the value is this one the kernel computes.
                let f = self.nn_lemma(&lemma("IsNNRat"), &[Some(ty), Some(field), Some(order), None, Some(floor), Some(x), Some(n), Some(d), Some(p), Some(z)])?;
                let h = self.refl_nat(z);
                Ok(NRes::Nat { inst, lit: z, p: self.m.st().app(f, h) })
            }
            NRes::NegNat { lit, p, .. } => {
                let ring = self.nn_synth("Ring", t)?;
                let p = self.nn_lemma(&lemma("IsInt"), &[Some(ty), Some(ring), Some(order), None, Some(floor), Some(x), Some(lit), Some(p)])?;
                let lit = self.m.st().nat_lit(0);
                Ok(NRes::Nat { inst, lit, p })
            }
            NRes::NegNNRat { n, d, p, .. } => {
                let field = self.nn_synth("Field", t)?;
                let n = self.app_last(n);
                let p = self.nn_lemma(&lemma("IsRat"), &[Some(ty), Some(field), Some(order), None, Some(floor), Some(x), Some(n), Some(d), Some(p)])?;
                let lit = self.m.st().nat_lit(0);
                Ok(NRes::Nat { inst, lit, p })
            }
        }
    }

    /// `evalRound`.
    fn nn_round(&mut self, e: Expr) -> R<NRes> {
        let [ty, ring, order, floor, x] = self.nn_const_args(e, "round")?;
        let u = self.m.get_level(ty)?;
        let Some(u) = self.m.dec_level(u) else { return self.nn_fail() };
        let t = Ty { u, ty };
        let int = self.ty_named("Int");
        let int_ring = self.mk_const_app("Int.instRing", &[], &[]);
        match self.nn_derive(t, x)? {
            NRes::Bool(..) => self.nn_fail(),
            NRes::Nat { lit, p, .. } => {
                let p = self.nn_lemma("Rat.isNat_round", &[Some(ty), Some(ring), Some(order), Some(floor), Some(x), Some(lit), Some(p)])?;
                Ok(NRes::Nat { inst: self.int_amo(), lit, p })
            }
            NRes::NegNat { lit, p, .. } => {
                let z = self.raw_int_of(true, lit);
                let p = self.nn_lemma("Rat.isInt_round", &[Some(ty), Some(ring), Some(order), Some(floor), Some(x), Some(z), Some(p)])?;
                Ok(NRes::NegNat { inst: int_ring, lit, p })
            }
            r @ (NRes::NNRat { .. } | NRes::NegNNRat { .. }) => {
                let field = self.nn_synth("Field", t)?;
                let dr = self.nn_synth("DivisionRing", t)?;
                let (q, n, d, p) = self.to_rat(t, x, dr, &r)?;
                let den = BigInt::from(q.den.clone());
                let value = Integer::div_floor(&(&q.num * 2 + &den), &(&den * 2));
                let z = self.raw_int(&value);
                let f = self.nn_lemma("Rat.IsRat.isInt_round", &[Some(ty), Some(field), Some(order), None, Some(floor), Some(x), Some(n), Some(d), Some(z)])?;
                let h = self.refl_int(z);
                let p = self.m.st().apps(f, &[h, p]);
                Ok(self.res_int(int, e, int_ring, z, &value, p))
            }
        }
    }

    // Powers of real numbers.

    /// What `lemma : e = b` says of `e` when `b` is a number.
    fn nn_by_eq(&mut self, t: Ty, e: Expr, eq: Expr) -> R<NRes> {
        let ty = self.m.infer(eq)?;
        let Some((_, l, b)) = self.eq_args(ty) else { return self.nn_fail() };
        if !self.m.is_def_eq(l, e)? {
            return self.nn_fail();
        }
        let r = self.nn_derive(t, b)?;
        self.nn_transport(t, l, b, eq, r)
    }

    /// `evalRPow`, `evalNNRealRPow`.
    fn nn_rpow(&mut self, t: Ty, e: Expr, nn: bool) -> R<NRes> {
        let real = self.ty_named("Real");
        let [t1, t2, t3, _, a, b] = self.nn_const_args(e, "HPow.hPow")?;
        if t2 != real.ty || t1 != t.ty || t3 != t.ty {
            return self.nn_fail();
        }
        match self.nn_derive(real, b)? {
            NRes::Bool(..) => self.nn_fail(),
            NRes::Nat { lit, p, .. } => {
                let eq = self.nn(if nn { "IsNat.nnreal_rpow_eq_nnreal_pow" } else { "IsNat.rpow_eq_pow" }, &[], &[b, lit, p, a]);
                self.nn_by_eq(t, e, eq)
            }
            NRes::NegNat { lit, p, .. } => {
                let eq = self.nn(if nn { "IsInt.nnreal_rpow_eq_inv_nnreal_pow" } else { "IsInt.rpow_eq_inv_pow" }, &[], &[b, lit, p, a]);
                self.nn_by_eq(t, e, eq)
            }
            NRes::NNRat { n: nb, d: db, p: pb, .. } => match self.nn_derive(t, a)? {
                NRes::Nat { inst, lit, p } => {
                    let (r, p) = self.nn_rpow_nat(nn, (a, lit, p), (b, nb, db, pb))?;
                    Ok(NRes::Nat { inst, lit: r, p })
                }
                NRes::NNRat { n: na, d: da, p: pa, .. } => {
                    let amo = self.nn_synth("AddMonoidWithOne", t)?;
                    let mut part = |me: &mut Self, lit: Expr| {
                        let x = me.mk_const_app("Nat.rawCast", &[t.u], &[t.ty, amo, lit]);
                        let p = me.nn("IsNat.of_raw", &[t.u], &[t.ty, amo, lit]);
                        me.nn_rpow_nat(nn, (x, lit, p), (b, nb, db, pb))
                    };
                    let (n, pn) = part(self, na)?;
                    let (d, pd) = part(self, da)?;
                    let p = self.nn(if nn { "IsNNRat.nnreal_rpow_isNNRat" } else { "IsNNRat.rpow_isNNRat" }, &[], &[a, b, na, da, pa, n, d, pn, pd]);
                    let ds = self.nn_synth("DivisionSemiring", t)?;
                    let q = Rat::new(BigInt::from(self.lit_of(n)), self.lit_of(d));
                    Ok(NRes::NNRat { inst: ds, q, n, d, p })
                }
                _ => self.nn_fail(),
            },
            NRes::NegNNRat { n, d, p, .. } => {
                let eq = self.nn(if nn { "nnreal_rpow_isRat_eq_inv_nnreal_rpow" } else { "rpow_isRat_eq_inv_rpow" }, &[], &[a, b, n, d, p]);
                self.nn_by_eq(t, e, eq)
            }
        }
    }

    /// `proveIsNatRPowIsNNRat`.
    fn nn_rpow_nat(&mut self, nn: bool, (a, na, pa): (Expr, Expr, Expr), (b, nb, db, pb): (Expr, Expr, Expr, Expr)) -> R<(Expr, Expr)> {
        let (Some(root), Some(power)) = (self.lit_of(db).to_u32(), self.lit_of(nb).to_u32()) else { return self.nn_fail() };
        if root == 0 {
            return self.nn_fail();
        }
        let r = self.lit_of(na).nth_root(root).pow(power);
        let r = self.big_lit(r);
        let (k, pk) = self.eval_nat_pow(r, db)?;
        let (l, pl) = self.eval_nat_pow(na, nb)?;
        if self.lit_of(k) != self.lit_of(l) {
            return self.nn_fail();
        }
        let h = self.refl_nat(k);
        let p = self.nn(if nn { "IsNat.nnreal_rpow_isNNRat" } else { "IsNat.rpow_isNNRat" }, &[], &[a, b, na, nb, db, r, pa, pb, k, pk, l, pl, h]);
        Ok((r, p))
    }

    /// `evalRealSqrt`, `evalNNRealSqrt`.
    fn nn_real_sqrt(&mut self, t: Ty, e: Expr, nn: bool) -> R<NRes> {
        let x = if nn {
            let whole = self.m.whnf_r(e)?;
            let (f, args) = self.m.st_ref().app_args(whole);
            // `NNReal.sqrt` is an order isomorphism applied to `x`.
            let _ = f;
            let Some(&x) = args.last() else { return self.nn_fail() };
            x
        } else {
            let [x] = self.nn_const_args(e, "Real.sqrt")?;
            x
        };
        let root = |me: &mut Self, lit: Expr| -> R<(Expr, Expr)> {
            let v = me.lit_of(lit);
            let y = v.sqrt();
            if &y * &y != v {
                return me.nn_fail();
            }
            Ok((me.big_lit(y), me.refl_nat(lit)))
        };
        let zero = self.m.st().nat_lit(0);
        match self.nn_derive(t, x)? {
            NRes::Nat { inst, lit, p } => {
                let (y, h) = root(self, lit)?;
                let p = self.nn(if nn { "isNat_nnrealSqrt" } else { "isNat_realSqrt" }, &[], &[x, lit, y, p, h]);
                Ok(NRes::Nat { inst, lit: y, p })
            }
            NRes::NNRat { inst, n, d, p, .. } => {
                let ((sn, hn), (sd, hd)) = (root(self, n)?, root(self, d)?);
                let p = self.nn(if nn { "isNNRat_nnrealSqrt_of_isNNRat" } else { "isNNRat_realSqrt_of_isNNRat" }, &[], &[x, n, sn, d, sd, hn, hd, p]);
                let q = Rat::new(BigInt::from(self.lit_of(sn)), self.lit_of(sd));
                Ok(NRes::NNRat { inst, q, n: sn, d: sd, p })
            }
            NRes::NegNat { lit, p, .. } if !nn => {
                let inst = self.nn_synth("AddMonoidWithOne", t)?;
                Ok(NRes::Nat { inst, lit: zero, p: self.nn("isNat_realSqrt_neg", &[], &[x, lit, p]) })
            }
            NRes::NegNNRat { n, d, p, .. } if !nn => {
                let inst = self.nn_synth("AddMonoidWithOne", t)?;
                let n = self.app_last(n);
                Ok(NRes::Nat { inst, lit: zero, p: self.nn("isNat_realSqrt_of_isRat_negOfNat", &[], &[x, n, d, p]) })
            }
            _ => self.nn_fail(),
        }
    }
}
