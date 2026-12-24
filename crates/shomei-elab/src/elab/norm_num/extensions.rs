//! The `@[norm_num]` extensions of Mathlib that Shomei has its own version of (`Mathlib/Tactic/NormNum/Basic.lean`,
//! `Inv`, `Eq`, `Ineq`, `Pow`, `DivMod`, `OfScientific`, `Abs`, `Prime`), and what is known of the others.

use super::result::{NRes, Rat, Ty};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::Expr;
use crate::level::LevelStore;
use crate::meta::{R, Transparency};
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// The binary operations on numbers.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::elab) enum Op {
    Add,
    Sub,
    Mul,
}

impl Op {
    /// The operation, the instance of its homogeneous form, and the class of that.
    fn names(self) -> (&'static str, &'static str, &'static str) {
        match self {
            Op::Add => ("HAdd.hAdd", "instHAdd", "Add"),
            Op::Sub => ("HSub.hSub", "instHSub", "Sub"),
            Op::Mul => ("HMul.hMul", "instHMul", "Mul"),
        }
    }
}

/// Which handler two results need.
enum Arm {
    Nat,
    Int(Expr),
    NNRat(Expr),
    Rat(Option<Expr>),
}

impl<C: Core> Elab<C> {
    /// The extension `name` on `e : t`.
    pub(super) fn nn_extension(&mut self, name: &str, t: Ty, e: Expr) -> R<NRes> {
        let short = name.rsplit('.').next().unwrap_or(name);
        if !name.starts_with("Mathlib.") && !name.starts_with("Rat.eval") {
            return self.nn_other(name, short, t, e);
        }
        match short {
            "evalZero" | "evalOne" => {
                let amo = self.nn_synth("AddMonoidWithOne", t)?;
                let zero = short == "evalZero";
                let lit = self.m.st().nat_lit(u64::from(!zero));
                let p = self.nn(if zero { "isNat_zero" } else { "isNat_one" }, &[t.u], &[t.ty, amo]);
                Ok(NRes::Nat { inst: amo, lit, p })
            }
            "evalOfNat" => self.nn_of_nat(t, e),
            "evalIntOfNat" => {
                let [n] = self.nn_const_args(e, "Int.ofNat")?;
                let (lit, p) = self.derive_nat(n)?;
                let inst = self.int_amo();
                let p = self.nn("isNat_intOfNat", &[], &[n, lit, p]);
                Ok(NRes::Nat { inst, lit, p })
            }
            "evalNegOfNat" => {
                let [n] = self.nn_const_args(e, "Int.negOfNat")?;
                let (lit, p) = self.derive_nat(n)?;
                let inst = self.mk_const_app("Int.instRing", &[], &[]);
                let p = self.nn("isInt_negOfNat", &[], &[n, lit, p]);
                Ok(NRes::NegNat { inst, lit, p })
            }
            "evalIntNatAbs" => {
                let [x] = self.nn_const_args(e, "Int.natAbs")?;
                let int = self.ty_named("Int");
                let r = self.nn_derive(int, x)?;
                let (lit, p, lemma) = match r {
                    NRes::Nat { lit, p, .. } => (lit, p, "isNat_natAbs_pos"),
                    NRes::NegNat { lit, p, .. } => (lit, p, "isNat_natAbs_neg"),
                    _ => return self.nn_fail(),
                };
                let inst = self.nat_amo();
                let p = self.nn(lemma, &[], &[x, lit, p]);
                Ok(NRes::Nat { inst, lit, p })
            }
            "evalNatCast" => {
                let amo = self.nn_synth("AddMonoidWithOne", t)?;
                let (f, [a]) = self.nn_op_args(e)?;
                let cast = self.inst_path(t, "AddMonoidWithOne", amo, "NatCast")?;
                let want = self.mk_const_app("Nat.cast", &[t.u], &[t.ty, cast]);
                self.nn_guard(f, want)?;
                let (lit, p) = self.derive_nat(a)?;
                let p = self.nn("isNat_natCast", &[t.u], &[t.ty, amo, a, lit, p]);
                Ok(NRes::Nat { inst: amo, lit, p })
            }
            "evalIntCast" => {
                let ring = self.nn_synth("Ring", t)?;
                let (f, [a]) = self.nn_op_args(e)?;
                let cast = self.inst_path(t, "Ring", ring, "IntCast")?;
                let want = self.mk_const_app("Int.cast", &[t.u], &[t.ty, cast]);
                self.nn_guard(f, want)?;
                let int = self.ty_named("Int");
                match self.nn_derive(int, a)? {
                    NRes::Nat { lit, p, .. } => {
                        let inst = self.nn("instAddMonoidWithOne", &[t.u], &[t.ty, ring]);
                        let p = self.nn("isNat_intCast", &[t.u], &[t.ty, ring, a, lit, p]);
                        Ok(NRes::Nat { inst, lit, p })
                    }
                    NRes::NegNat { lit, p, .. } => {
                        let z = self.raw_int_of(true, lit);
                        let p = self.nn("isintCast", &[t.u], &[t.ty, ring, a, z, p]);
                        Ok(NRes::NegNat { inst: ring, lit, p })
                    }
                    _ => self.nn_fail(),
                }
            }
            "evalAdd" => {
                let (f, [a, b]) = self.nn_op_args(e)?;
                let (ra, rb) = (self.nn_derive(t, a)?, self.nn_derive(t, b)?);
                let Some((class, inst)) = ra.class().filter(|_| rb.class().is_some()) else { return self.nn_fail() };
                let want = self.hop(t, "HAdd.hAdd", "instHAdd", "Add", class, inst)?;
                self.nn_guard(f, want)?;
                self.nn_binary(Op::Add, t, f, (a, &ra), (b, &rb), None)
            }
            "evalSub" => {
                let (f, [a, b]) = self.nn_op_args(e)?;
                let ring = self.nn_synth("Ring", t)?;
                let want = self.hop(t, "HSub.hSub", "instHSub", "Sub", "Ring", ring)?;
                self.nn_guard(f, want)?;
                let (ra, rb) = (self.nn_derive(t, a)?, self.nn_derive(t, b)?);
                self.nn_binary(Op::Sub, t, f, (a, &ra), (b, &rb), Some(ring))
            }
            "evalMul" => {
                let (f, [a, b]) = self.nn_op_args(e)?;
                let semiring = self.nn_synth("Semiring", t)?;
                let (ra, rb) = (self.nn_derive(t, a)?, self.nn_derive(t, b)?);
                let want = self.hop(t, "HMul.hMul", "instHMul", "Mul", "Semiring", semiring)?;
                self.nn_guard(f, want)?;
                self.nn_binary(Op::Mul, t, f, (a, &ra), (b, &rb), Some(semiring))
            }
            "evalNeg" => {
                let (f, [a]) = self.nn_op_args(e)?;
                let ra = self.nn_derive(t, a)?;
                let ring = self.nn_synth("Ring", t)?;
                let neg = self.inst_path(t, "Ring", ring, "Neg")?;
                let want = self.mk_const_app("Neg.neg", &[t.u], &[t.ty, neg]);
                self.nn_guard(f, want)?;
                self.nn_neg(t, f, a, &ra, ring)
            }
            "evalDiv" => self.nn_div(t, e),
            "evalInv" => {
                let (f, [a]) = self.nn_op_args(e)?;
                let ra = self.nn_derive(t, a)?;
                let ds = self.nn_synth("DivisionSemiring", t)?;
                let want = self.inv_op(t, ds)?;
                self.nn_guard(f, want)?;
                let cz = self.char_zero(t, "DivisionSemiring", ds)?;
                self.nn_inv(t, f, a, &ra, ds, cz)
            }
            "evalTrue" => Ok(NRes::Bool(true, self.mk_const_app("True.intro", &[], &[]))),
            "evalFalse" => Ok(NRes::Bool(false, self.mk_const_app("not_false", &[], &[]))),
            "evalNot" => {
                let [a] = self.nn_const_args(e, "Not")?;
                let prop = self.ty_prop();
                let r = self.nn_derive(prop, a)?;
                match r {
                    NRes::Bool(true, p) => Ok(NRes::Bool(false, self.mk_const_app("not_not_intro", &[], &[a, p]))),
                    NRes::Bool(false, p) => Ok(NRes::Bool(true, p)),
                    _ => self.nn_fail(),
                }
            }
            "evalEq" => self.nn_eq(e),
            "evalLE" => self.nn_order(e, false),
            "evalLT" => self.nn_order(e, true),
            "evalNatSucc" => {
                let (f, [a]) = self.nn_op_args(e)?;
                let want = self.mk_const_app("Nat.succ", &[], &[]);
                self.nn_guard(f, want)?;
                let (na, pa) = self.derive_nat(a)?;
                let lit = self.lit_of(na) + 1u32;
                let lit = self.m.mk_nat_big(lit);
                let refl = self.refl_nat(lit);
                let p = self.nn("isNat_natSucc", &[], &[a, na, lit, pa, refl]);
                Ok(NRes::Nat { inst: self.nat_amo(), lit, p })
            }
            "evalNatSub" => self.nn_nat_op(e, "HSub.hSub", "instHSub", "instSubNat", "isNat_natSub", |a, b| if a > b { a - b } else { BigUint::zero() }),
            "evalNatMod" => self.nn_nat_op(e, "HMod.hMod", "instHMod", "Nat.instMod", "isNat_natMod", |a, b| if b.is_zero() { a.clone() } else { a % b }),
            "evalNatDiv" => self.nn_nat_op(e, "HDiv.hDiv", "instHDiv", "Nat.instDiv", "isNat_natDiv", |a, b| if b.is_zero() { BigUint::zero() } else { a / b }),
            "evalNatDvd" => {
                let (f, [a, b]) = self.nn_op_args(e)?;
                let want = self.nn_plain_op("Dvd.dvd", None, "Nat", "Nat.instDvd");
                self.nn_guard(f, want)?;
                let ((na, pa), (nb, pb)) = (self.derive_nat(a)?, self.derive_nat(b)?);
                let (va, vb) = (self.lit_of(na), self.lit_of(nb));
                let r = if va.is_zero() { vb } else { vb % va };
                if r.is_zero() {
                    let zero = self.m.st().nat_lit(0);
                    let h = self.refl_nat(zero);
                    return Ok(NRes::Bool(true, self.nn("isNat_dvd_true", &[], &[a, b, na, nb, pa, pb, h])));
                }
                let c = self.m.mk_nat_big(r - 1u32);
                let succ = self.mk_const_app("Nat.succ", &[], &[c]);
                let h = self.refl_nat(succ);
                Ok(NRes::Bool(false, self.nn("isNat_dvd_false", &[], &[a, b, na, nb, c, pa, pb, h])))
            }
            "evalIntDiv" | "evalIntMod" => self.nn_int_div_mod(e, short == "evalIntDiv"),
            "evalIntDvd" => self.nn_int_dvd(e),
            "evalPow" => self.nn_pow(t, e),
            "evalZPow" => self.nn_zpow(t, e),
            "evalMkRat" => self.nn_mk_rat(e),
            "evalNNRatDivNat" => self.nn_div_nat(e),
            "evalRatCast" => self.nn_rat_cast(t, e),
            "evalNNRatCast" => self.nn_nnrat_cast(t, e),
            "evalOfScientific" => self.nn_of_scientific(t, e),
            "evalAbs" => self.nn_abs(t, e),
            "evalMinFac" => {
                let [n] = self.nn_const_args(e, "Nat.minFac")?;
                let (nn, pn) = self.derive_nat(n)?;
                self.nn_min_fac(n, nn, pn)
            }
            "evalNatPrime" => self.nn_prime(e),
            "evalNatFactorial" => {
                let (_, [x]) = self.nn_op_args(e)?;
                let (lit, p) = self.derive_nat(x)?;
                let one = self.m.st().nat_lit(1);
                let (val, asc) = self.prove_asc_factorial(one, lit);
                let p = self.nn("isNat_factorial", &[], &[x, lit, p, val, asc]);
                Ok(NRes::Nat { inst: self.nat_amo(), lit: val, p })
            }
            "evalNatAscFactorial" => {
                let (_, [x, y]) = self.nn_op_args(e)?;
                let ((nx, px), (ny, py)) = (self.derive_nat(x)?, self.derive_nat(y)?);
                let (val, asc) = self.prove_asc_factorial(nx, ny);
                let p = self.nn("isNat_ascFactorial", &[], &[x, nx, y, ny, px, py, val, asc]);
                Ok(NRes::Nat { inst: self.nat_amo(), lit: val, p })
            }
            "evalNatDescFactorial" => {
                let (_, [x, y]) = self.nn_op_args(e)?;
                let ((nx, px), (ny, py)) = (self.derive_nat(x)?, self.derive_nat(y)?);
                let (vx, vy) = (self.lit_of(nx), self.lit_of(ny));
                let (val, p) = if vx >= vy {
                    let z = vx - vy;
                    let (z1, z) = (self.m.mk_nat_big(&z + 1u32), self.m.mk_nat_big(z));
                    let (val, asc) = self.prove_asc_factorial(z1, ny);
                    let h = self.refl_nat(nx);
                    (val, self.nn("isNat_descFactorial", &[], &[x, nx, y, ny, z, px, py, h, val, asc]))
                } else {
                    let z = self.m.mk_nat_big(vy - vx - 1u32);
                    let h = self.refl_nat(ny);
                    let zero = self.m.st().nat_lit(0);
                    (zero, self.nn("isNat_descFactorial_zero", &[], &[x, nx, y, ny, z, px, py, h]))
                };
                Ok(NRes::Nat { inst: self.nat_amo(), lit: val, p })
            }
            "evalFinsetSum" => self.nn_finset_op(t, e, Op::Add),
            "evalFinsetProd" => self.nn_finset_op(t, e, Op::Mul),
            _ => match self.nn_number_extension(short, t, e) {
                Some(r) => r,
                None => self.nn_other(name, short, t, e),
            },
        }
    }

    /// An extension without a version of Shomei's: it fails when what it evaluates first is no number, and is
    /// unsupported otherwise.
    fn nn_other(&mut self, name: &str, short: &str, t: Ty, e: Expr) -> R<NRes> {
        // The arguments, from the last, that must be numbers for the extension to go on.
        let numbers: &[usize] = match short {
            "evalNatCeil" | "evalIntFloor" | "evalIntCeil" | "evalIntFract" | "evalRound" | "evalNatFloor" => &[0],
            "evalNatSqrt" | "evalRealSqrt" | "evalNNRealSqrt" | "evalNatFib" | "evalEven" | "evalOdd" => &[0],
            "evalNatGCD" | "evalNatLCM" | "evalIntGCD" | "evalIntLCM" | "evalNatLog" | "evalNatClog" | "evalIntIsCoprime" => &[0, 1],
            "evalNatModEq" | "evalIntModEq" => &[0, 1, 2],
            "evalIsSquareNat" | "evalIsSquareInt" | "evalIsSquareRat" => &[0],
            "evalRPow" | "evalNNRealRPow" => &[0, 1],
            "evalLucasLehmerTest" => &[0],
            _ => &[],
        };
        let _ = t;
        if name.starts_with("Mathlib.") && !numbers.is_empty() {
            let e = self.m.whnf_r(e)?;
            let args = self.m.st_ref().app_args(e).1.to_vec();
            for &i in numbers {
                if i >= args.len() {
                    return self.nn_unsupported(name);
                }
                let x = args[args.len() - 1 - i];
                let ty = self.infer_ty(x)?;
                self.nn_derive(ty, x)?;
            }
        }
        self.nn_unsupported(name)
    }

    /// `proveAscFactorial`: `n.ascFactorial l` of two raw literals, and that it is that.
    fn prove_asc_factorial(&mut self, en: Expr, el: Expr) -> (Expr, Expr) {
        let (n, l) = (self.lit_of(en), self.lit_of(el));
        if l <= BigUint::from(50u32) {
            let (mut v, mut k) = (BigUint::one(), BigUint::zero());
            while k < l {
                v *= &n + &k;
                k += 1u32;
            }
            let v = self.m.mk_nat_big(v);
            return (v, self.refl_nat(v));
        }
        let m = &l / 2u32;
        let r = &l - &m;
        let (em, er, enm) = (self.m.mk_nat_big(m.clone()), self.m.mk_nat_big(r), self.m.mk_nat_big(n + m));
        let (a, pa) = self.prove_asc_factorial(en, em);
        let (b, pb) = self.prove_asc_factorial(enm, er);
        let ab = self.lit_of(a) * self.lit_of(b);
        let ab = self.m.mk_nat_big(ab);
        (ab, self.nn("asc_factorial_aux", &[], &[en, em, er, a, b, pa, pb]))
    }

    // Small parts of Mathlib's code.

    pub(super) fn ty_named(&mut self, n: &str) -> Ty {
        Ty { u: LevelStore::ZERO, ty: self.mk_const_app(n, &[], &[]) }
    }

    pub(super) fn ty_prop(&mut self) -> Ty {
        Ty { u: LevelStore::ZERO, ty: self.m.st().prop() }
    }

    pub(super) fn nat_amo(&mut self) -> Expr {
        self.mk_const_app("Nat.instAddMonoidWithOne", &[], &[])
    }

    pub(super) fn int_amo(&mut self) -> Expr {
        let int = self.ty_named("Int");
        let ring = self.mk_const_app("Int.instRing", &[], &[]);
        self.nn("instAddMonoidWithOne", &[int.u], &[int.ty, ring])
    }

    /// `let .app (.app f a) b ← whnfR e | failure`: the function and the last `N` arguments.
    pub(super) fn nn_op_args<const N: usize>(&mut self, e: Expr) -> R<(Expr, [Expr; N])> {
        let e = self.m.whnf_r(e)?;
        let (f, args) = {
            let (f, args) = self.m.st_ref().app_args(e);
            (f, args.to_vec())
        };
        let Some(k) = args.len().checked_sub(N) else { return self.nn_fail() };
        let last: [Expr; N] = args[k..].try_into().expect("N arguments");
        Ok((self.m.st().apps(f, &args[..k]), last))
    }

    /// The `N` arguments of an application of the constant `c`.
    pub(super) fn nn_const_args<const N: usize>(&mut self, e: Expr, c: &str) -> R<[Expr; N]> {
        let (f, args) = self.nn_op_args::<N>(e)?;
        let st = self.m.st_ref();
        if st.const_name(f).is_some_and(|n| st.names.display(n) == c) { Ok(args) } else { self.nn_fail() }
    }

    /// `guard <|← withNewMCtxDepth <| isDefEq f want`.
    pub(super) fn nn_guard(&mut self, f: Expr, want: Expr) -> R<()> {
        if self.with_new_mctx_depth(|me| me.m.is_def_eq(f, want))? { Ok(()) } else { self.nn_fail() }
    }

    /// `deriveNat` of a natural number.
    pub(super) fn derive_nat(&mut self, e: Expr) -> R<(Expr, Expr)> {
        let nat = self.ty_named("Nat");
        match self.nn_derive(nat, e)? {
            NRes::Nat { lit, p, .. } => Ok((lit, p)),
            _ => self.nn_fail(),
        }
    }

    /// The operation `op` of a type `ty : Type` by the instance `inst`, wrapped in `wrap` for the heterogeneous ones.
    pub(super) fn nn_plain_op(&mut self, op: &str, wrap: Option<&str>, ty: &str, inst: &str) -> Expr {
        let t = self.ty_named(ty);
        let inst = self.mk_const_app(inst, &[], &[]);
        match wrap {
            None => self.mk_const_app(op, &[t.u], &[t.ty, inst]),
            Some(wrap) => {
                let inst = self.mk_const_app(wrap, &[t.u], &[t.ty, inst]);
                self.mk_const_app(op, &[t.u, t.u, t.u], &[t.ty, t.ty, t.ty, inst])
            }
        }
    }

    fn nn_of_nat(&mut self, t: Ty, e: Expr) -> R<NRes> {
        let amo = self.nn_synth("AddMonoidWithOne", t)?;
        let [_, n, _] = self.nn_const_args(e, "OfNat.ofNat")?;
        let n = self.m.whnf(n)?;
        if self.raw_nat_lit(n).is_none() {
            return self.nn_fail();
        }
        let (a, pa) = self.mk_of_nat(t, amo, n)?;
        if !self.m.is_def_eq(a, e)? {
            return self.nn_fail();
        }
        let p = self.nn("isNat_ofNat", &[t.u], &[t.ty, amo, e, n, pa]);
        Ok(NRes::Nat { inst: amo, lit: n, p })
    }

    /// The handler of `+`, `*`, and the comparisons for two results.
    fn nn_arm(ra: &NRes, rb: &NRes) -> Option<Arm> {
        Some(match (ra, rb) {
            (NRes::Bool(..), _) | (_, NRes::Bool(..)) => return None,
            (NRes::NegNNRat { inst, .. }, _) | (_, NRes::NegNNRat { inst, .. }) => Arm::Rat(Some(*inst)),
            (NRes::NNRat { .. }, NRes::NegNat { .. }) | (NRes::NegNat { .. }, NRes::NNRat { .. }) => Arm::Rat(None),
            (NRes::NNRat { inst, .. }, _) | (_, NRes::NNRat { inst, .. }) => Arm::NNRat(*inst),
            (NRes::NegNat { inst, .. }, _) | (_, NRes::NegNat { inst, .. }) => Arm::Int(*inst),
            _ => Arm::Nat,
        })
    }

    /// `Result.add`, `Result.sub` and `Result.mul`: `f a b`, with `f` the operation as `e` has it.  `given` is the
    /// instance that `sub` (`Ring`) and `mul` (`Semiring`) have at hand.
    pub(in crate::elab) fn nn_binary(&mut self, op: Op, t: Ty, f: Expr, (a, ra): (Expr, &NRes), (b, rb): (Expr, &NRes), given: Option<Expr>) -> R<NRes> {
        let Some(mut arm) = Self::nn_arm(ra, rb) else { return self.nn_fail() };
        if op == Op::Sub {
            arm = match arm {
                Arm::NNRat(_) => Arm::Rat(None),
                Arm::Nat | Arm::Int(_) => Arm::Int(given.expect("the ring of a subtraction")),
                arm => arm,
            };
        }
        // The lemmas for products are about the product by the instance they take.
        let whole = |me: &mut Self, class: &'static str, inst: Expr, exact: bool| -> R<Expr> {
            let g = if exact { f } else {
                let (name, wrap, of) = op.names();
                me.hop(t, name, wrap, of, class, inst)?
            };
            Ok(me.m.st().apps(g, &[a, b]))
        };
        let refl_f = self.refl_op(t, 2, f);
        let (us, lemma) = ([t.u], match op { Op::Add => "add", Op::Sub => "sub", Op::Mul => "mul" });
        match arm {
            Arm::Nat => {
                let (&NRes::Nat { inst: ia, lit: na, p: pa }, &NRes::Nat { inst: ib, lit: nb, p: pb }) = (ra, rb) else { unreachable!("two naturals") };
                let _ = ia;
                let (va, vb) = (self.lit_of(na), self.lit_of(nb));
                let lit = self.m.mk_nat_big(if op == Op::Add { va + vb } else { va * vb });
                let inst = if op == Op::Add { ib } else { given.expect("the semiring of a product") };
                let refl = self.refl_nat(lit);
                let p = self.nn(&format!("isNat_{lemma}"), &us, &[t.ty, inst, f, a, b, na, nb, lit, refl_f, pa, pb, refl]);
                Ok(NRes::Nat { inst: ib, lit, p })
            }
            Arm::Int(ring) => {
                let ((za, na, pa), (zb, nb, pb)) = (self.to_int(t, a, ring, ra)?, self.to_int(t, b, ring, rb)?);
                let zc = match op { Op::Add => za + zb, Op::Sub => za - zb, Op::Mul => za * zb };
                let c = self.raw_int(&zc);
                let refl = self.refl_int(c);
                let e = whole(self, "Ring", ring, op != Op::Mul)?;
                let p = self.nn(&format!("isInt_{lemma}"), &us, &[t.ty, ring, f, a, b, na, nb, c, refl_f, pa, pb, refl]);
                Ok(self.res_int(t, e, ring, c, &zc, p))
            }
            Arm::NNRat(ds) => {
                let (Some((qa, na, da, pa)), Some((qb, nb, db, pb))) = (self.to_nnrat(t, a, ds, ra)?, self.to_nnrat(t, b, ds, rb)?) else { return self.nn_fail() };
                let qc = if op == Op::Add { qa.add(&qb) } else { qa.mul(&qb) };
                let dd = &qa.den * &qb.den;
                let k = &dd / &qc.den;
                let r1 = match op {
                    Op::Mul => self.mk_const_app("Nat.mul", &[], &[na, nb]),
                    _ => self.m.mk_nat_big(&k * qc.num.magnitude()),
                };
                let (r1, r2) = (self.refl_nat(r1), self.m.mk_nat_big(dd));
                let r2 = self.refl_nat(r2);
                let (nc, dc, k) = (self.m.mk_nat_big(qc.num.magnitude().clone()), self.m.mk_nat_big(qc.den.clone()), self.m.mk_nat_big(k));
                let semiring = self.inst_path(t, "DivisionSemiring", ds, "Semiring")?;
                let e = whole(self, "Semiring", semiring, true)?;
                let p = self.nn(&format!("isNNRat_{lemma}"), &us, &[t.ty, semiring, f, a, b, na, nb, nc, da, db, dc, k, refl_f, pa, pb, r1, r2]);
                self.res_nnrat(t, e, ds, qc, nc, dc, p)
            }
            Arm::Rat(dr) => {
                let dr = match dr {
                    Some(dr) => dr,
                    None => self.nn_synth("DivisionRing", t)?,
                };
                let ((qa, na, da, pa), (qb, nb, db, pb)) = (self.to_rat(t, a, dr, ra)?, self.to_rat(t, b, dr, rb)?);
                let qc = match op { Op::Add => qa.add(&qb), Op::Sub => qa.sub(&qb), Op::Mul => qa.mul(&qb) };
                let dd = &qa.den * &qb.den;
                let k = &dd / &qc.den;
                let r1 = match op {
                    Op::Mul => self.mk_const_app("Int.mul", &[], &[na, nb]),
                    _ => self.raw_int(&(BigInt::from(k.clone()) * &qc.num)),
                };
                let (r1, r2) = (self.refl_int(r1), self.m.mk_nat_big(dd));
                let r2 = self.refl_nat(r2);
                let (nc, dc, k) = (self.raw_int(&qc.num), self.m.mk_nat_big(qc.den.clone()), self.m.mk_nat_big(k));
                let ring = self.inst_path(t, "DivisionRing", dr, "Ring")?;
                let e = whole(self, "Ring", ring, true)?;
                let p = self.nn(&format!("isRat_{lemma}"), &us, &[t.ty, ring, f, a, b, na, nb, nc, da, db, dc, k, refl_f, pa, pb, r1, r2]);
                self.res_rat(t, e, dr, qc, nc, dc, p)
            }
        }
    }

    /// `Result.neg`.
    pub(in crate::elab) fn nn_neg(&mut self, t: Ty, f: Expr, a: Expr, ra: &NRes, ring: Expr) -> R<NRes> {
        let refl_f = self.refl_op(t, 1, f);
        let e = self.m.st().app(f, a);
        let dr = match ra {
            NRes::Bool(..) => return self.nn_fail(),
            NRes::Nat { .. } | NRes::NegNat { .. } => {
                let ring = if let NRes::NegNat { inst, .. } = ra { *inst } else { ring };
                let (za, na, pa) = self.to_int(t, a, ring, ra)?;
                let zb = -za;
                let b = self.raw_int(&zb);
                let refl = self.refl_int(b);
                let p = self.nn("isInt_neg", &[t.u], &[t.ty, ring, f, a, na, b, refl_f, pa, refl]);
                return Ok(self.res_int(t, e, ring, b, &zb, p));
            }
            NRes::NNRat { .. } => self.nn_synth("DivisionRing", t)?,
            NRes::NegNNRat { inst, .. } => *inst,
        };
        let (qa, na, da, pa) = self.to_rat(t, a, dr, ra)?;
        let qb = qa.neg();
        let nb = self.raw_int(&qb.num);
        let refl = self.refl_int(nb);
        let ring = self.inst_path(t, "DivisionRing", dr, "Ring")?;
        let p = self.nn("isRat_neg", &[t.u], &[t.ty, ring, f, a, na, nb, da, refl_f, pa, refl]);
        self.res_rat(t, e, dr, qb, nb, da, p)
    }

    /// `Inv.inv` by `ds : DivisionSemiring α`.
    pub(in crate::elab) fn inv_op(&mut self, t: Ty, ds: Expr) -> R<Expr> {
        let inv = self.inst_path(t, "DivisionSemiring", ds, "Inv")?;
        Ok(self.mk_const_app("Inv.inv", &[t.u], &[t.ty, inv]))
    }

    /// `Result.inv`.
    pub(in crate::elab) fn nn_inv(&mut self, t: Ty, f: Expr, a: Expr, ra: &NRes, ds: Expr, cz: Option<Expr>) -> R<NRes> {
        let e = self.m.st().app(f, a);
        if let Some((qa, na, da, pa)) = self.to_nnrat(t, a, ds, ra)? {
            let qb = qa.inv();
            if qa.num.is_positive() {
                if let Some(cz) = cz {
                    let pred = self.lit_of(na) - 1u32;
                    let pred = self.m.mk_nat_big(pred);
                    let p = self.nn("isNNRat_inv_pos", &[t.u], &[t.ty, ds, cz, a, pred, da, pa]);
                    return self.res_nnrat(t, e, ds, qb, da, na, p);
                }
                let &NRes::Nat { inst, lit, p } = ra else { return self.nn_fail() };
                if !self.lit_of(lit).is_one() {
                    return self.nn_fail();
                }
                let p = self.nn("isNat_inv_one", &[t.u], &[t.ty, ds, a, p]);
                return Ok(NRes::Nat { inst, lit, p });
            }
            let &NRes::Nat { inst, lit, p } = ra else { return self.nn_fail() };
            let p = self.nn("isNat_inv_zero", &[t.u], &[t.ty, ds, a, p]);
            return Ok(NRes::Nat { inst, lit, p });
        }
        let dr = self.nn_synth("DivisionRing", t)?;
        let (qa, na, da, pa) = self.to_rat(t, a, dr, ra)?;
        if !qa.num.is_negative() {
            return self.nn_fail();
        }
        let qb = qa.inv();
        let Some(cz) = cz else {
            let &NRes::NegNat { inst, lit, p } = ra else { return self.nn_fail() };
            if !self.lit_of(lit).is_one() {
                return self.nn_fail();
            }
            let p = self.nn("isInt_inv_neg_one", &[t.u], &[t.ty, dr, a, p]);
            return Ok(NRes::NegNat { inst, lit, p });
        };
        let _ = na;
        let lit = self.m.mk_nat_big(qa.num.magnitude().clone());
        let pred = self.m.mk_nat_big(qa.num.magnitude() - 1u32);
        let p = self.nn("isRat_inv_neg", &[t.u], &[t.ty, dr, cz, a, pred, da, pa]);
        let z = self.raw_int_of(true, da);
        self.res_rat(t, e, dr, qb, z, lit, p)
    }

    fn nn_div(&mut self, t: Ty, e: Expr) -> R<NRes> {
        let (f, [a, b]) = self.nn_op_args(e)?;
        let ds = self.nn_synth("DivisionSemiring", t)?;
        let want = self.hop(t, "HDiv.hDiv", "instHDiv", "Div", "DivisionSemiring", ds)?;
        self.nn_guard(f, want)?;
        let (mul, inv) = (self.hop(t, "HMul.hMul", "instHMul", "Mul", "DivisionSemiring", ds)?, self.inv_op(t, ds)?);
        let binv = self.m.st().app(inv, b);
        let ab = self.m.st().apps(mul, &[a, binv]);
        let rab = self.nn_derive(t, ab)?;
        let e = self.m.st().apps(f, &[a, b]);
        if let Some((q, n, d, p)) = self.to_nnrat(t, ab, ds, &rab)? {
            let p = self.nn("isNNRat_div", &[t.u], &[t.ty, ds, a, b, n, d, p]);
            return self.res_nnrat(t, e, ds, q, n, d, p);
        }
        let dr = self.nn_synth("DivisionRing", t)?;
        let (q, n, d, p) = self.to_rat(t, ab, dr, &rab)?;
        let p = self.nn("isRat_div", &[t.u], &[t.ty, dr, a, b, n, d, p]);
        self.res_rat(t, e, dr, q, n, d, p)
    }

    fn nn_eq(&mut self, e: Expr) -> R<NRes> {
        let (f, [a, b]) = self.nn_op_args(e)?;
        let t = self.infer_ty(a)?;
        let one = self.m.st().lv.succ(t.u);
        let want = self.mk_const_app("Eq", &[one], &[t.ty]);
        self.nn_guard(f, want)?;
        let (ra, rb) = (self.nn_derive(t, a)?, self.nn_derive(t, b)?);
        if let (&NRes::Bool(x, p), &NRes::Bool(y, q)) = (&ra, &rb) {
            let lemma = match (x, y) {
                (true, true) => "eq_of_true",
                (false, false) => "eq_of_false",
                (false, true) => "ne_of_false_of_true",
                (true, false) => "ne_of_true_of_false",
            };
            return Ok(NRes::Bool(x == y, self.nn(lemma, &[], &[a, b, p, q])));
        }
        let us = [t.u];
        let decided = self.refl_bool(false);
        match Self::nn_arm(&ra, &rb) {
            None => self.nn_fail(),
            Some(Arm::Nat) => {
                let (&NRes::Nat { lit: na, p: pa, .. }, &NRes::Nat { inst, lit: nb, p: pb }) = (&ra, &rb) else { unreachable!("two naturals") };
                if self.lit_of(na) == self.lit_of(nb) {
                    return Ok(NRes::Bool(true, self.nn("isNat_eq_true", &us, &[t.ty, inst, a, b, na, pa, pb])));
                }
                let Some(cz) = self.char_zero(t, "AddMonoidWithOne", inst)? else { return self.nn_fail() };
                Ok(NRes::Bool(false, self.nn("isNat_eq_false", &us, &[t.ty, inst, cz, a, b, na, nb, pa, pb, decided])))
            }
            Some(Arm::Int(ring)) => {
                let ((za, na, pa), (zb, nb, pb)) = (self.to_int(t, a, ring, &ra)?, self.to_int(t, b, ring, &rb)?);
                if za == zb {
                    return Ok(NRes::Bool(true, self.nn("isInt_eq_true", &us, &[t.ty, ring, a, b, na, pa, pb])));
                }
                let Some(cz) = self.char_zero(t, "Ring", ring)? else { return self.nn_fail() };
                Ok(NRes::Bool(false, self.nn("isInt_eq_false", &us, &[t.ty, ring, cz, a, b, na, nb, pa, pb, decided])))
            }
            Some(Arm::NNRat(ds)) => {
                let (Some((qa, na, da, pa)), Some((qb, nb, db, pb))) = (self.to_nnrat(t, a, ds, &ra)?, self.to_nnrat(t, b, ds, &rb)?) else { return self.nn_fail() };
                let semiring = self.inst_path(t, "DivisionSemiring", ds, "Semiring")?;
                if qa == qb {
                    return Ok(NRes::Bool(true, self.nn("isNNRat_eq_true", &us, &[t.ty, semiring, a, b, na, da, pa, pb])));
                }
                let Some(cz) = self.char_zero(t, "DivisionSemiring", ds)? else { return self.nn_fail() };
                Ok(NRes::Bool(false, self.nn("isNNRat_eq_false", &us, &[t.ty, semiring, cz, a, b, na, nb, da, db, pa, pb, decided])))
            }
            Some(Arm::Rat(dr)) => {
                let dr = match dr {
                    Some(dr) => dr,
                    None => self.nn_synth("DivisionRing", t)?,
                };
                let ((qa, na, da, pa), (qb, nb, db, pb)) = (self.to_rat(t, a, dr, &ra)?, self.to_rat(t, b, dr, &rb)?);
                let ring = self.inst_path(t, "DivisionRing", dr, "Ring")?;
                if qa == qb {
                    return Ok(NRes::Bool(true, self.nn("isRat_eq_true", &us, &[t.ty, ring, a, b, na, da, pa, pb])));
                }
                let Some(cz) = self.char_zero(t, "DivisionRing", dr)? else { return self.nn_fail() };
                Ok(NRes::Bool(false, self.nn("isRat_eq_false", &us, &[t.ty, ring, cz, a, b, na, nb, da, db, pa, pb, decided])))
            }
        }
    }

    /// `evalLE` and `evalLT`.
    fn nn_order(&mut self, e: Expr, strict: bool) -> R<NRes> {
        let (f, [a, b]) = self.nn_op_args(e)?;
        let t = self.infer_ty(a)?;
        let (ra, rb) = (self.nn_derive(t, a)?, self.nn_derive(t, b)?);
        let (class, op) = if strict { ("LT", "LT.lt") } else { ("LE", "LE.le") };
        let inst = self.nn_synth(class, t)?;
        let want = self.mk_const_app(op, &[t.u], &[t.ty, inst]);
        self.nn_guard(f, want)?;
        self.nn_order_core(t, strict, (a, &ra), (b, &rb))
    }

    /// `evalLE.core` and `evalLT.core`.
    pub(in crate::elab) fn nn_order_core(&mut self, t: Ty, strict: bool, (a, ra): (Expr, &NRes), (b, rb): (Expr, &NRes)) -> R<NRes> {
        let us = [t.u];
        let rel = if strict { "lt" } else { "le" };
        let lemma = |form: &str, holds: bool| format!("{form}_{rel}_{holds}");
        let arm = match Self::nn_arm(ra, rb) {
            None => return self.nn_fail(),
            // `evalLE` has no handler of its own for fractions that are not negative.
            Some(Arm::NNRat(_)) if !strict => Arm::Rat(None),
            Some(arm) => arm,
        };
        match arm {
            Arm::Nat => {
                let (&NRes::Nat { lit: na, p: pa, .. }, &NRes::Nat { lit: nb, p: pb, .. }) = (ra, rb) else { unreachable!("two naturals") };
                let semiring = self.nn_synth("Semiring", t)?;
                let (po, ordered) = self.nn_ordered(t, semiring)?;
                let (va, vb) = (self.lit_of(na), self.lit_of(nb));
                let holds = if strict { va < vb } else { va <= vb };
                // `CharZero` is needed for a strict fact.
                let needs = holds == strict;
                let mut args = vec![t.ty, semiring, po, ordered];
                if needs {
                    match self.char_zero(t, "Semiring", semiring)? {
                        Some(cz) => args.push(cz),
                        None => return self.nn_order_int(t, strict, (a, ra), (b, rb)),
                    }
                }
                let h = self.refl_bool(!needs);
                args.extend([a, b, na, nb, pa, pb, h]);
                Ok(NRes::Bool(holds, self.nn(&lemma("isNat", holds), &us, &args)))
            }
            Arm::Int(_) => self.nn_order_int(t, strict, (a, ra), (b, rb)),
            Arm::NNRat(_) => {
                let semifield = self.nn_synth("Semifield", t)?;
                let ds = self.inst_path(t, "Semifield", semifield, "DivisionSemiring")?;
                let semiring = self.inst_path(t, "Semifield", semifield, "Semiring")?;
                let (lo, ordered) = self.nn_strict_ordered(t, semiring)?;
                let (Some((qa, na, da, pa)), Some((qb, nb, db, pb))) = (self.to_nnrat(t, a, ds, ra)?, self.to_nnrat(t, b, ds, rb)?) else { return self.nn_fail() };
                let holds = qa.cmp(&qb).is_lt();
                let h = self.refl_bool(true);
                Ok(NRes::Bool(holds, self.nn(&lemma("isNNRat", holds), &us, &[t.ty, semiring, lo, ordered, a, b, na, nb, da, db, pa, pb, h])))
            }
            Arm::Rat(_) => {
                let field = self.nn_synth("Field", t)?;
                let dr = self.inst_path(t, "Field", field, "DivisionRing")?;
                let semiring = self.inst_path(t, "Field", field, "Semiring")?;
                let (lo, ordered) = self.nn_strict_ordered(t, semiring)?;
                let ((qa, na, da, pa), (qb, nb, db, pb)) = (self.to_rat(t, a, dr, ra)?, self.to_rat(t, b, dr, rb)?);
                let holds = if strict { qa.cmp(&qb).is_lt() } else { qa.cmp(&qb).is_le() };
                let ring = self.inst_path(t, "DivisionRing", dr, "Ring")?;
                let h = self.refl_bool(true);
                Ok(NRes::Bool(holds, self.nn(&lemma("isRat", holds), &us, &[t.ty, ring, lo, ordered, a, b, na, nb, da, db, pa, pb, h])))
            }
        }
    }

    fn nn_order_int(&mut self, t: Ty, strict: bool, (a, ra): (Expr, &NRes), (b, rb): (Expr, &NRes)) -> R<NRes> {
        let ring = self.nn_synth("Ring", t)?;
        let semiring = self.inst_path(t, "Ring", ring, "Semiring")?;
        let (po, ordered) = self.nn_ordered(t, semiring)?;
        let ((za, na, pa), (zb, nb, pb)) = (self.to_int(t, a, ring, ra)?, self.to_int(t, b, ring, rb)?);
        let holds = if strict { za < zb } else { za <= zb };
        let mut args = vec![t.ty, ring, po, ordered];
        if holds == strict {
            let goal = self.mk_const_app("Nontrivial", &[t.u], &[t.ty]);
            match self.nn_synth_ty(goal)? {
                Some(i) => args.push(i),
                None => return self.nn_fail(),
            }
        }
        let h = self.refl_bool(true);
        args.extend([a, b, na, nb, pa, pb, h]);
        let rel = if strict { "lt" } else { "le" };
        Ok(NRes::Bool(holds, self.nn(&format!("isInt_{rel}_{holds}"), &[t.u], &args)))
    }

    /// `PartialOrder α` and `IsOrderedRing α`.
    pub(in crate::elab) fn nn_ordered(&mut self, t: Ty, semiring: Expr) -> R<(Expr, Expr)> {
        let po = self.nn_synth("PartialOrder", t)?;
        let goal = self.mk_const_app("IsOrderedRing", &[t.u], &[t.ty, semiring, po]);
        match self.nn_synth_ty(goal)? {
            Some(i) => Ok((po, i)),
            None => self.nn_fail(),
        }
    }

    /// `LinearOrder α` and `IsStrictOrderedRing α`.
    pub(in crate::elab) fn nn_strict_ordered(&mut self, t: Ty, semiring: Expr) -> R<(Expr, Expr)> {
        let lo = self.nn_synth("LinearOrder", t)?;
        let po = self.inst_path(t, "LinearOrder", lo, "PartialOrder")?;
        let goal = self.mk_const_app("IsStrictOrderedRing", &[t.u], &[t.ty, semiring, po]);
        match self.nn_synth_ty(goal)? {
            Some(i) => Ok((lo, i)),
            None => self.nn_fail(),
        }
    }

    /// `evalNatSub`, `evalNatMod` and `evalNatDiv`.
    fn nn_nat_op(&mut self, e: Expr, op: &str, wrap: &str, inst: &str, lemma: &str, value: impl Fn(&BigUint, &BigUint) -> BigUint) -> R<NRes> {
        let (f, [a, b]) = self.nn_op_args(e)?;
        let want = self.nn_plain_op(op, Some(wrap), "Nat", inst);
        self.nn_guard(f, want)?;
        let ((na, pa), (nb, pb)) = (self.derive_nat(a)?, self.derive_nat(b)?);
        let v = value(&self.lit_of(na), &self.lit_of(nb));
        let lit = self.m.mk_nat_big(v);
        let refl = self.refl_nat(lit);
        let p = self.nn(lemma, &[], &[a, b, na, nb, lit, pa, pb, refl]);
        Ok(NRes::Nat { inst: self.nat_amo(), lit, p })
    }

    /// `evalIntDiv` and `evalIntMod`.
    fn nn_int_div_mod(&mut self, e: Expr, div: bool) -> R<NRes> {
        let (f, [a, b]) = self.nn_op_args(e)?;
        let want = if div { self.nn_plain_op("HDiv.hDiv", Some("instHDiv"), "Int", "Int.instDiv") } else { self.nn_plain_op("HMod.hMod", Some("instHMod"), "Int", "Int.instMod") };
        self.nn_guard(f, want)?;
        let int = self.ty_named("Int");
        let ring = self.mk_const_app("Int.instRing", &[], &[]);
        let ra = self.nn_derive(int, a)?;
        let (za, na, pa) = self.to_int(int, a, ring, &ra)?;
        let rb = self.nn_derive(int, b)?;
        let e = self.m.st().apps(f, &[a, b]);
        self.int_div_mod_by(div, e, a, (za, na, pa), b, rb)
    }

    /// `evalIntDiv` and `evalIntMod.go`: `e`, the quotient or the remainder of `a`, a number, by `b`, of the result `rb`.
    pub(super) fn int_div_mod_by(&mut self, div: bool, e: Expr, a: Expr, (za, na, pa): (BigInt, Expr, Expr), b: Expr, rb: NRes) -> R<NRes> {
        let int = self.ty_named("Int");
        let ring = self.mk_const_app("Int.instRing", &[], &[]);
        // The divisor, positive, as a term with its literal.
        let (d, nb, pb, negative) = match rb {
            NRes::Nat { lit, p, .. } => {
                if self.lit_of(lit).is_zero() {
                    if !div {
                        let p = self.nn("isInt_emod_zero", &[], &[a, b, na, pa, p]);
                        return Ok(self.res_int(int, e, ring, na, &za, p));
                    }
                    let p = self.nn("isInt_ediv_zero", &[], &[a, b, na, pa, p]);
                    return Ok(NRes::Nat { inst: self.int_amo(), lit, p });
                }
                (b, lit, p, false)
            }
            NRes::NegNat { lit, p, .. } => {
                let neg = {
                    let inst = self.mk_const_app("Int.instNegInt", &[], &[]);
                    self.mk_const_app("Neg.neg", &[int.u], &[int.ty, inst, b])
                };
                (neg, lit, self.nn("isNat_neg_of_isNegNat", &[], &[b, lit, p]), true)
            }
            _ => return self.nn_fail(),
        };
        let v = BigInt::from(self.lit_of(nb));
        let (q, r) = za.div_mod_floor(&v);
        let m = &q * &v;
        let (nq, nr, nm) = (self.raw_int(&q), self.m.mk_nat_big(r.magnitude().clone()), self.raw_int(&m));
        let (h1, h2, h3) = (self.refl_int(nm), self.refl_int(na), self.refl_bool(true));
        let args = [a, d, nq, nm, na, nb, nr, pa, pb, h1, h2, h3];
        if !div {
            let mut p = self.nn("isInt_emod", &[], &args);
            if negative {
                p = self.nn("isInt_emod_neg", &[], &[a, b, nr, p]);
            }
            return Ok(NRes::Nat { inst: self.int_amo(), lit: nr, p });
        }
        let p = self.nn("isInt_ediv", &[], &args);
        if !negative {
            return Ok(self.res_int(int, e, ring, nq, &q, p));
        }
        let q2 = -q;
        let nq2 = self.raw_int(&q2);
        let h = self.refl_int(nq2);
        let p = self.nn("isInt_ediv_neg", &[], &[a, b, nq, nq2, p, h]);
        Ok(self.res_int(int, e, ring, nq2, &q2, p))
    }

    fn nn_int_dvd(&mut self, e: Expr) -> R<NRes> {
        let (f, [a, b]) = self.nn_op_args(e)?;
        let want = self.nn_plain_op("Dvd.dvd", None, "Int", "Int.instDvd");
        self.nn_guard(f, want)?;
        let int = self.ty_named("Int");
        let ring = self.mk_const_app("Int.instRing", &[], &[]);
        let ra = self.nn_derive(int, a)?;
        let (za, na, pa) = self.to_int(int, a, ring, &ra)?;
        let rb = self.nn_derive(int, b)?;
        let (zb, nb, pb) = self.to_int(int, b, ring, &rb)?;
        let (q, r) = if za.is_zero() { (BigInt::zero(), zb) } else { zb.div_rem(&za) };
        if r.is_zero() {
            let c = self.raw_int(&q);
            let h = self.refl_int(nb);
            return Ok(NRes::Bool(true, self.nn("isInt_dvd_true", &[], &[a, b, na, nb, c, pa, pb, h])));
        }
        let h = self.refl_bool(true);
        Ok(NRes::Bool(false, self.nn("isInt_dvd_false", &[], &[a, b, na, nb, pa, pb, h])))
    }

    // Powers.

    /// `evalNatPow`: `c` and the proof of `Nat.pow a b = c` for raw literals.
    pub(in crate::elab) fn eval_nat_pow(&mut self, a: Expr, b: Expr) -> R<(Expr, Expr)> {
        let (va, vb) = (self.lit_of(a), self.lit_of(b));
        if vb.is_zero() {
            let one = self.m.st().nat_lit(1);
            return Ok((one, self.nn("natPow_zero", &[], &[a])));
        }
        if va.is_zero() {
            let pred = self.m.mk_nat_big(vb - 1u32);
            return Ok((a, self.nn("zero_natPow", &[], &[pred])));
        }
        if va.is_one() {
            return Ok((a, self.nn("one_natPow", &[], &[b])));
        }
        if vb.is_one() {
            return Ok((a, self.nn("natPow_one", &[], &[a])));
        }
        if !self.m.check_exponent(&vb, true) {
            return self.nn_fail();
        }
        let vb = vb.to_u64().expect("an exponent within the threshold");
        let one = self.m.st().nat_lit(1);
        let p = self.nat_pow_eq(a, one, a);
        let (_, c, pf) = self.nat_pow_go(vb.ilog2(), &va, a, one, (va.clone(), a), vb, p);
        Ok((c, self.nn("IsNatPowT.run", &[], &[a, b, c, pf])))
    }

    /// `Nat.pow a b = c`.
    fn nat_pow_eq(&mut self, a: Expr, b: Expr, c: Expr) -> Expr {
        let pow = self.mk_const_app("Nat.pow", &[], &[a, b]);
        let (one, nat) = (self.m.st().lv.one(), self.mk_const_app("Nat", &[], &[]));
        self.mk_const_app("Eq", &[one], &[nat, pow, c])
    }

    /// `evalNatPow.go`: `c = a ^ b` and the proof of `IsNatPowT p a b c`.
    #[allow(clippy::too_many_arguments)]
    fn nat_pow_go(&mut self, depth: u32, va: &BigUint, a: Expr, b0: Expr, (vc, c0): (BigUint, Expr), vb: u64, p: Expr) -> (BigUint, Expr, Expr) {
        if depth <= 1 {
            let odd = vb & 1 == 1;
            let v = if odd { &vc * (&vc * va) } else { &vc * &vc };
            let c = self.m.mk_nat_big(v.clone());
            return (v, c, self.nn(if odd { "IsNatPowT.bit1" } else { "IsNatPowT.bit0" }, &[], &[a, b0, c0]));
        }
        let d = depth >> 1;
        let vhi = vb >> d;
        let hi = self.m.st().nat_lit(vhi);
        let (v1, c1, p1) = self.nat_pow_go(depth - d, va, a, b0, (vc, c0), vhi, p);
        let q = self.nat_pow_eq(a, hi, c1);
        let (v2, c2, p2) = self.nat_pow_go(d, va, a, hi, (v1, c1), vb, q);
        let b = self.m.st().nat_lit(vb);
        (v2, c2, self.nn("IsNatPowT.trans", &[], &[a, hi, c1, p, b, c2, p1, p2]))
    }

    /// `evalIntPow`: `c`, its raw literal, and the proof of `Int.pow a b = c` for `a` the raw literal of a sign and
    /// an absolute value.
    pub(in crate::elab) fn eval_int_pow(&mut self, negative: bool, a: Expr, b: Expr) -> R<(BigInt, Expr, Expr)> {
        if !negative {
            let (c, p) = self.eval_nat_pow(a, b)?;
            let z = self.raw_int_of(false, c);
            return Ok((self.lit_of(c).into(), z, self.nn("intPow_ofNat", &[], &[a, b, c, p])));
        }
        let vb = self.lit_of(b);
        let b0 = self.m.mk_nat_big(&vb >> 1u32);
        let (c0, p) = self.eval_nat_pow(a, b0)?;
        let v0 = self.lit_of(c0);
        let odd = vb.is_odd();
        let v = if odd { &v0 * (&v0 * self.lit_of(a)) } else { &v0 * &v0 };
        let c = self.m.mk_nat_big(v.clone());
        let (pb, pc) = (self.refl_nat(b), self.refl_nat(c));
        let p = self.nn(if odd { "intPow_negOfNat_bit1" } else { "intPow_negOfNat_bit0" }, &[], &[a, b, c, b0, c0, p, pb, pc]);
        let z = self.raw_int_of(odd, c);
        Ok((if odd { -BigInt::from(v) } else { v.into() }, z, p))
    }

    fn nn_pow(&mut self, t: Ty, e: Expr) -> R<NRes> {
        let (f, [a, b]) = self.nn_op_args(e)?;
        let (nb, pb) = self.derive_nat(b)?;
        let semiring = self.nn_synth("Semiring", t)?;
        let ra = self.nn_derive(t, a)?;
        let want = self.pow_op(t, semiring)?;
        let old = self.m.transparency();
        self.m.set_transparency(Transparency::Default);
        let same = self.nn_guard(f, want);
        self.m.set_transparency(old);
        same?;
        self.nn_pow_core(t, f, (a, &ra), (b, nb, pb), semiring)
    }

    /// `HPow.hPow : α → ℕ → α` by `semiring : Semiring α`.
    pub(in crate::elab) fn pow_op(&mut self, t: Ty, semiring: Expr) -> R<Expr> {
        let monoid = self.mk_const_app("Semiring.toMonoid", &[t.u], &[t.ty, semiring]);
        let npow = self.mk_const_app("Monoid.toNPow", &[t.u], &[t.ty, monoid]);
        let pow = self.mk_const_app("NPow.toPow", &[t.u], &[t.ty, npow]);
        let nat = self.ty_named("Nat");
        let inst = self.mk_const_app("instHPow", &[t.u, nat.u], &[t.ty, nat.ty, pow]);
        Ok(self.mk_const_app("HPow.hPow", &[t.u, nat.u, t.u], &[t.ty, nat.ty, t.ty, inst]))
    }

    /// `evalPow.core`.
    pub(in crate::elab) fn nn_pow_core(&mut self, t: Ty, f: Expr, (a, ra): (Expr, &NRes), (b, nb, pb): (Expr, Expr, Expr), semiring: Expr) -> R<NRes> {
        let us = [t.u];
        let e = self.m.st().apps(f, &[a, b]);
        let refl_f = {
            let (nat, one) = (self.ty_named("Nat"), self.m.st().lv.succ(t.u));
            let ty = self.m.st().pi(crate::name::Name::ANON, crate::expr::BI::Default, nat.ty, t.ty);
            let ty = self.m.st().pi(crate::name::Name::ANON, crate::expr::BI::Default, t.ty, ty);
            self.mk_const_app("Eq.refl", &[one], &[ty, f])
        };
        match ra {
            NRes::Bool(..) => self.nn_fail(),
            &NRes::Nat { inst, lit: na, p: pa } => {
                let (c, r) = self.eval_nat_pow(na, nb)?;
                let p = self.nn("isNat_pow", &us, &[t.ty, semiring, f, a, b, na, nb, c, refl_f, pa, pb, r]);
                Ok(NRes::Nat { inst, lit: c, p })
            }
            &NRes::NegNat { inst: ring, lit, p: pa } => {
                let (zc, c, r) = self.eval_int_pow(true, lit, nb)?;
                let na = self.raw_int_of(true, lit);
                let p = self.nn("isInt_pow", &us, &[t.ty, ring, f, a, b, na, nb, c, refl_f, pa, pb, r]);
                Ok(self.res_int(t, e, ring, c, &zc, p))
            }
            &NRes::NNRat { inst: ds, n, d, p: pa, .. } => {
                let ((nc, r1), (dc, r2)) = (self.eval_nat_pow(n, nb)?, self.eval_nat_pow(d, nb)?);
                let q = Rat::new(self.lit_of(nc).into(), self.lit_of(dc));
                let sr = self.inst_path(t, "DivisionSemiring", ds, "Semiring")?;
                let p = self.nn("isNNRat_pow", &us, &[t.ty, sr, f, a, n, nc, d, b, nb, dc, refl_f, pa, pb, r1, r2]);
                Ok(NRes::NNRat { inst: ds, q, n: nc, d: dc, p })
            }
            &NRes::NegNNRat { inst: dr, n, d, p: pa, .. } => {
                let (zc, nc, r1) = self.eval_int_pow(true, n, nb)?;
                let (dc, r2) = self.eval_nat_pow(d, nb)?;
                let q = Rat::new(zc, self.lit_of(dc));
                let ring = self.inst_path(t, "DivisionRing", dr, "Ring")?;
                let na = self.raw_int_of(true, n);
                let p = self.nn("isRat_pow", &us, &[t.ty, ring, f, a, na, nc, d, b, nb, dc, refl_f, pa, pb, r1, r2]);
                self.res_rat(t, e, dr, q, nc, dc, p)
            }
        }
    }

    fn nn_zpow(&mut self, t: Ty, e: Expr) -> R<NRes> {
        let (f, [a, b]) = self.nn_op_args(e)?;
        let ds = self.nn_synth("DivisionSemiring", t)?;
        let int = self.ty_named("Int");
        let (negative, nb, pb) = match self.nn_derive(int, b)? {
            NRes::Nat { lit, p, .. } => (false, lit, p),
            NRes::NegNat { lit, p, .. } => (true, lit, p),
            _ => return self.nn_fail(),
        };
        // `h.check`: the power is the one of the instance.
        let want = {
            let gz = self.mk_const_app("DivisionSemiring.toGroupWithZero", &[t.u], &[t.ty, ds]);
            let dim = self.mk_const_app("GroupWithZero.toDivInvMonoid", &[t.u], &[t.ty, gz]);
            let zpow = self.mk_const_app("DivInvMonoid.toZPow", &[t.u], &[t.ty, dim]);
            let pow = self.mk_const_app("ZPow.toPow", &[t.u], &[t.ty, zpow]);
            let inst = self.mk_const_app("instHPow", &[t.u, int.u], &[t.ty, int.ty, pow]);
            self.mk_const_app("HPow.hPow", &[t.u, int.u, t.u], &[t.ty, int.ty, t.ty, inst])
        };
        let old = self.m.transparency();
        self.m.set_transparency(Transparency::Default);
        let same = self.nn_guard(f, want);
        self.m.set_transparency(old);
        same?;
        let semiring = self.inst_path(t, "DivisionSemiring", ds, "Semiring")?;
        let pow = self.pow_op(t, semiring)?;
        let mut x = self.m.st().apps(pow, &[a, nb]);
        if negative {
            let inv = self.inv_op(t, ds)?;
            x = self.m.st().app(inv, x);
        }
        let side = if negative { "neg" } else { "pos" };
        let us = [t.u];
        Ok(match self.nn_derive(t, x)? {
            NRes::Bool(..) => return self.nn_fail(),
            NRes::Nat { inst, lit, p } => {
                let p = self.nn(&format!("isNat_zpow_{side}"), &us, &[t.ty, ds, a, b, nb, lit, pb, p]);
                NRes::Nat { inst, lit, p }
            }
            NRes::NegNat { inst, lit, p } => {
                let dr = self.nn_synth("DivisionRing", t)?;
                let p = self.nn(&format!("isInt_zpow_{side}"), &us, &[t.ty, dr, a, b, nb, lit, pb, p]);
                NRes::NegNat { inst, lit, p }
            }
            NRes::NNRat { inst, q, n, d, p } => {
                let p = self.nn(&format!("isNNRat_zpow_{side}"), &us, &[t.ty, ds, a, b, nb, n, d, pb, p]);
                NRes::NNRat { inst, q, n, d, p }
            }
            NRes::NegNNRat { inst, q, n, d, p } => {
                let z = self.raw_int_of(true, n);
                let p = self.nn(&format!("isRat_zpow_{side}"), &us, &[t.ty, inst, a, b, nb, z, d, pb, p]);
                NRes::NegNNRat { inst, q, n, d, p }
            }
        })
    }

    // Rational numbers.

    fn nn_mk_rat(&mut self, e: Expr) -> R<NRes> {
        let [a, b] = self.nn_const_args(e, "mkRat")?;
        let (int, rat) = (self.ty_named("Int"), self.ty_named("Rat"));
        let ring = self.mk_const_app("Int.instRing", &[], &[]);
        let ra = self.nn_derive(int, a)?;
        let (_, na, pa) = self.to_int(int, a, ring, &ra)?;
        let (nb, pb) = self.derive_nat(b)?;
        let x = {
            let (ic, nc) = (self.mk_const_app("Rat.instIntCast", &[], &[]), self.mk_const_app("Rat.instNatCast", &[], &[]));
            let n = self.mk_const_app("Int.cast", &[rat.u], &[rat.ty, ic, na]);
            let d = self.mk_const_app("Nat.cast", &[rat.u], &[rat.ty, nc, nb]);
            let div = self.nn_plain_op("HDiv.hDiv", Some("instHDiv"), "Rat", "Rat.instDiv");
            self.m.st().apps(div, &[n, d])
        };
        let r = self.nn_derive(rat, x)?;
        let dr = self.mk_const_app("Rat.instDivisionRing", &[], &[]);
        let (q, n, d, p) = self.to_rat(rat, x, dr, &r)?;
        let p = self.nn("isRat_mkRat", &[], &[a, na, n, b, nb, d, pa, pb, p]);
        self.res_rat(rat, e, dr, q, n, d, p)
    }

    fn nn_div_nat(&mut self, e: Expr) -> R<NRes> {
        let [a, b] = self.nn_const_args(e, "NNRat.divNat")?;
        let ((na, pa), (nb, pb)) = (self.derive_nat(a)?, self.derive_nat(b)?);
        let t = self.ty_named("NNRat");
        let semiring = {
            let cs = self.mk_const_app("instCommSemiringNNRat", &[], &[]);
            self.mk_const_app("CommSemiring.toSemiring", &[t.u], &[t.ty, cs])
        };
        let amo = self.semiring_amo(t, semiring);
        let cast = self.mk_const_app("AddMonoidWithOne.toNatCast", &[t.u], &[t.ty, amo]);
        let (n, d) = (self.mk_const_app("Nat.cast", &[t.u], &[t.ty, cast, na]), self.mk_const_app("Nat.cast", &[t.u], &[t.ty, cast, nb]));
        let div = self.nn_plain_op("HDiv.hDiv", Some("instHDiv"), "NNRat", "NNRat.instDiv");
        let x = self.m.st().apps(div, &[n, d]);
        let r = self.nn_derive(t, x)?;
        let ds = self.nn_synth("DivisionSemiring", t)?;
        let Some((q, n, d, p)) = self.to_nnrat(t, x, ds, &r)? else { return self.nn_fail() };
        let p = self.nn("isNNRat_divNat", &[], &[a, na, n, b, nb, d, pa, pb, p]);
        Ok(NRes::NNRat { inst: ds, q, n, d, p })
    }

    fn nn_rat_cast(&mut self, t: Ty, e: Expr) -> R<NRes> {
        let dr = self.nn_synth("DivisionRing", t)?;
        let (f, [a]) = self.nn_op_args(e)?;
        let cast = self.inst_path(t, "DivisionRing", dr, "RatCast")?;
        let want = self.mk_const_app("Rat.cast", &[t.u], &[t.ty, cast]);
        self.nn_guard(f, want)?;
        let rat = self.ty_named("Rat");
        let r = self.nn_derive(rat, a)?;
        let us = [t.u];
        let ring = self.inst_path(t, "DivisionRing", dr, "Ring")?;
        match r {
            NRes::Bool(..) => self.nn_fail(),
            NRes::Nat { lit, p, .. } => {
                let inst = self.nn("instAddMonoidWithOne", &us, &[t.ty, ring]);
                Ok(NRes::Nat { inst, lit, p: self.nn("isNat_ratCast", &us, &[t.ty, dr, a, lit, p]) })
            }
            NRes::NegNat { lit, p, .. } => {
                let z = self.raw_int_of(true, lit);
                Ok(NRes::NegNat { inst: ring, lit, p: self.nn("isInt_ratCast", &us, &[t.ty, dr, a, z, p]) })
            }
            NRes::NNRat { q, n, d, p, .. } => {
                let Some(cz) = self.char_zero(t, "DivisionRing", dr)? else { return self.nn_fail() };
                let inst = self.inst_path(t, "DivisionRing", dr, "DivisionSemiring")?;
                Ok(NRes::NNRat { inst, q, n, d, p: self.nn("isNNRat_ratCast", &us, &[t.ty, dr, cz, a, n, d, p]) })
            }
            NRes::NegNNRat { q, n, d, p, .. } => {
                let Some(cz) = self.char_zero(t, "DivisionRing", dr)? else { return self.nn_fail() };
                let z = self.raw_int_of(true, n);
                Ok(NRes::NegNNRat { inst: dr, q, n, d, p: self.nn("isRat_ratCast", &us, &[t.ty, dr, cz, a, z, d, p]) })
            }
        }
    }

    fn nn_nnrat_cast(&mut self, t: Ty, e: Expr) -> R<NRes> {
        let ds = self.nn_synth("DivisionSemiring", t)?;
        let (f, [a]) = self.nn_op_args(e)?;
        let cast = self.inst_path(t, "DivisionSemiring", ds, "NNRatCast")?;
        let want = self.mk_const_app("NNRat.cast", &[t.u], &[t.ty, cast]);
        self.nn_guard(f, want)?;
        let nnrat = self.ty_named("NNRat");
        let us = [t.u];
        match self.nn_derive(nnrat, a)? {
            NRes::Nat { lit, p, .. } => {
                let semiring = self.inst_path(t, "DivisionSemiring", ds, "Semiring")?;
                let inst = self.nn("instAddMonoidWithOne'", &us, &[t.ty, semiring]);
                Ok(NRes::Nat { inst, lit, p: self.nn("isNat_nnratCast", &us, &[t.ty, ds, a, lit, p]) })
            }
            NRes::NNRat { q, n, d, p, .. } => {
                let Some(cz) = self.char_zero(t, "DivisionSemiring", ds)? else { return self.nn_fail() };
                Ok(NRes::NNRat { inst: ds, q, n, d, p: self.nn("isNNRat_nnratCast", &us, &[t.ty, ds, cz, a, n, d, p]) })
            }
            _ => self.nn_fail(),
        }
    }

    fn nn_of_scientific(&mut self, t: Ty, e: Expr) -> R<NRes> {
        let (f, [m, sign, exp]) = self.nn_op_args(e)?;
        let ds = self.nn_synth("DivisionSemiring", t)?;
        let of = self.inst_path(t, "DivisionSemiring", ds, "OfScientific")?;
        let want = self.mk_const_app("OfScientific.ofScientific", &[t.u], &[t.ty, of]);
        self.nn_guard(f, want)?;
        let sign = {
            let st = self.m.st_ref();
            st.const_name(sign).map(|c| st.names.display(c).to_string())
        };
        let us = [t.u];
        match sign.as_deref() {
            Some("Bool.true") => {
                let nat = self.ty_named("Nat");
                let pow = {
                    let monoid = self.mk_const_app("Nat.instMonoid", &[], &[]);
                    let npow = self.mk_const_app("Monoid.toNPow", &[nat.u], &[nat.ty, monoid]);
                    let pow = self.mk_const_app("NPow.toPow", &[nat.u], &[nat.ty, npow]);
                    let inst = self.mk_const_app("instHPow", &[nat.u, nat.u], &[nat.ty, nat.ty, pow]);
                    let ten = self.nat_expr(BigUint::from(10u32));
                    self.mk_const_app("HPow.hPow", &[nat.u, nat.u, nat.u], &[nat.ty, nat.ty, nat.ty, inst, ten, exp])
                };
                let x = self.mk_const_app("NNRat.divNat", &[], &[m, pow]);
                let cast = self.inst_path(t, "DivisionSemiring", ds, "NNRatCast")?;
                let x = self.mk_const_app("NNRat.cast", &us, &[t.ty, cast, x]);
                let r = self.nn_derive(t, x)?;
                let Some((q, n, d, p)) = self.to_nnrat(t, x, ds, &r)? else { return self.nn_fail() };
                let p = self.nn("isNNRat_ofScientific_of_true", &us, &[t.ty, ds, m, exp, n, d, p]);
                Ok(NRes::NNRat { inst: ds, q, n, d, p })
            }
            Some("Bool.false") => {
                let ((nm, pm), (ne, pe)) = (self.derive_nat(m)?, self.derive_nat(exp)?);
                let ve = self.lit_of(ne);
                let Some(k) = ve.to_u32().filter(|_| self.m.check_exponent(&ve, false)) else { return self.nn_unsupported("evalOfScientific") };
                let v = self.lit_of(nm) * BigUint::from(10u32).pow(k);
                let n = self.m.mk_nat_big(v);
                let refl = self.refl_nat(n);
                let semiring = self.inst_path(t, "DivisionSemiring", ds, "Semiring")?;
                let inst = self.semiring_amo(t, semiring);
                let p = self.nn("isNat_ofScientific_of_false", &us, &[t.ty, ds, m, exp, nm, ne, n, pm, pe, refl]);
                Ok(NRes::Nat { inst, lit: n, p })
            }
            _ => self.nn_fail(),
        }
    }

    fn nn_abs(&mut self, t: Ty, e: Expr) -> R<NRes> {
        let [_, _, _, a] = self.nn_const_args(e, "abs")?;
        let us = [t.u];
        let r = self.nn_derive(t, a)?;
        match r {
            NRes::Bool(..) => self.nn_fail(),
            NRes::Nat { lit, p, .. } | NRes::NegNat { lit, p, .. } => {
                let ring = self.nn_synth("Ring", t)?;
                let lattice = self.nn_synth("Lattice", t)?;
                let semiring = self.inst_path(t, "Ring", ring, "Semiring")?;
                let po = self.inst_path(t, "Lattice", lattice, "PartialOrder")?;
                let goal = self.mk_const_app("IsOrderedRing", &us, &[t.ty, semiring, po]);
                let Some(ordered) = self.nn_synth_ty(goal)? else { return self.nn_fail() };
                let lemma = if matches!(r, NRes::Nat { .. }) { "isNat_abs_nonneg" } else { "isNat_abs_neg" };
                let inst = match r {
                    NRes::Nat { inst, .. } => inst,
                    _ => self.nn("instAddMonoidWithOne", &us, &[t.ty, ring]),
                };
                Ok(NRes::Nat { inst, lit, p: self.nn(lemma, &us, &[t.ty, ring, lattice, ordered, a, lit, p]) })
            }
            NRes::NNRat { ref q, n, d, p, .. } | NRes::NegNNRat { ref q, n, d, p, .. } => {
                let dr = match r {
                    NRes::NegNNRat { inst, .. } => inst,
                    _ => self.nn_synth("DivisionRing", t)?,
                };
                let semiring = self.inst_path(t, "DivisionRing", dr, "Semiring")?;
                let (lo, ordered) = self.nn_strict_ordered(t, semiring)?;
                let ds = self.inst_path(t, "DivisionRing", dr, "DivisionSemiring")?;
                let lemma = if matches!(r, NRes::NNRat { .. }) { "isNNRat_abs_nonneg" } else { "isNNRat_abs_neg" };
                let q = Rat { num: q.num.abs(), den: q.den.clone() };
                Ok(NRes::NNRat { inst: ds, q, n, d, p: self.nn(lemma, &us, &[t.ty, dr, lo, ordered, a, n, d, p]) })
            }
        }
    }

    // Primes.

    /// `deriveNotPrime n d en`: `¬ Nat.Prime en` by the divisor `d`.
    fn not_prime(&mut self, n: u64, d: u64, en: Expr) -> Expr {
        let (d1, d2) = (self.m.st().nat_lit(d), self.m.st().nat_lit(n / d));
        let (r, r1, r2) = (self.refl_nat(en), self.refl_bool(false), self.refl_bool(false));
        self.nn("not_prime_mul_of_ble", &[], &[d1, d2, en, r, r1, r2])
    }

    /// `evalMinFac.core`.
    fn nn_min_fac(&mut self, n: Expr, nn: Expr, pn: Expr) -> R<NRes> {
        let inst = self.nat_amo();
        let value = self.lit_of(nn);
        if value.is_one() {
            return Ok(NRes::Nat { inst, lit: nn, p: self.nn("isNat_minFac_1", &[], &[n, pn]) });
        }
        let (zero, two) = (self.nat_expr(BigUint::zero()), self.m.st().nat_lit(2));
        if value.is_even() {
            let h = self.refl_nat(zero);
            return Ok(NRes::Nat { inst, lit: two, p: self.nn("isNat_minFac_2", &[], &[n, nn, pn, h]) });
        }
        // A number whose least factor takes more steps than this is not worked on.
        let Some(value) = value.to_u64().filter(|&v| v < 1 << 40) else { return self.nn_unsupported("evalMinFac") };
        let one = self.m.st().nat_lit(1);
        let (pp, pq) = (self.refl_bool(true), self.refl_nat(one));
        let mut prf = self.nn("minFacHelper_0", &[], &[nn, pp, pq]);
        let mut k = 3u64;
        loop {
            let ek = self.m.st().nat_lit(k);
            if value < k * k {
                let r = self.refl_bool(false);
                return Ok(NRes::Nat { inst, lit: nn, p: self.nn("isNat_minFac_4", &[], &[n, nn, ek, pn, prf, r]) });
            }
            if !self.m.tick() {
                return Err(self.m.limit_error("norm_num"));
            }
            let next = self.m.st().nat_lit(k + 2);
            let d = min_fac(k);
            if d < k {
                let (pk, pd) = (self.refl_nat(next), self.not_prime(k, d, ek));
                prf = self.nn("minFacHelper_2", &[], &[nn, ek, next, pk, pd, prf]);
            } else if value % k == 0 {
                let r = self.refl_nat(zero);
                return Ok(NRes::Nat { inst, lit: ek, p: self.nn("isNat_minFac_3", &[], &[n, nn, ek, pn, prf, r]) });
            } else {
                let (pk, r) = (self.refl_nat(next), self.refl_bool(false));
                prf = self.nn("minFacHelper_3", &[], &[nn, ek, next, pk, r, prf]);
            }
            k += 2;
        }
    }

    fn nn_prime(&mut self, e: Expr) -> R<NRes> {
        let [n] = self.nn_const_args(e, "Nat.Prime")?;
        let (nn, pn) = self.derive_nat(n)?;
        let value = self.lit_of(nn);
        if value.is_zero() || value.is_one() {
            return Ok(NRes::Bool(false, self.nn(if value.is_zero() { "isNat_prime_0" } else { "isNat_prime_1" }, &[], &[n, pn])));
        }
        let Some(value) = value.to_u64().filter(|&v| v < 1 << 40) else { return self.nn_unsupported("evalNatPrime") };
        let d = min_fac(value);
        if d < value {
            let h = self.not_prime(value, d, nn);
            return Ok(NRes::Bool(false, self.nn("isNat_not_prime", &[], &[n, nn, pn, h])));
        }
        let r = self.refl_bool(true);
        let refl = self.nn("IsNat.raw_refl", &[], &[nn]);
        let NRes::Nat { p, .. } = self.nn_min_fac(nn, nn, refl)? else { return self.nn_fail() };
        Ok(NRes::Bool(true, self.nn("isNat_prime_2", &[], &[n, nn, pn, r, p])))
    }
}

/// `Nat.minFac` of a number that is at least 2.
fn min_fac(n: u64) -> u64 {
    if n % 2 == 0 {
        return 2;
    }
    let mut k = 3;
    while k * k <= n {
        if n % k == 0 {
            return k;
        }
        k += 2;
    }
    n
}
