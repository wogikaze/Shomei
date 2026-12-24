//! Lean's builtin literal simprocs on `Nat` and `Int` (`Lean.Meta.Simp.BuiltinSimprocs.Nat` and
//! `.Int`): operations on literals evaluate as `dsimp` steps, comparisons of literals become `True`
//! or `False` proved by `decide` (Lean's `evalPropStep`). The `Nat` equalities and inequalities are
//! the literal cases of `reduceEqDiff`, `reduceBeqDiff`, `reduceBneDiff` and `reduceLeDiff`.

use super::Elab;
use super::simp::{SRes, SimpCtx};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::LevelStore;
use crate::meta::R;
use crate::name::Name;
use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

impl<C: Core> Elab<C> {
    pub(super) fn lit_nat_value(&self, e: Expr) -> Option<BigUint> {
        self.lit_nat(e)
    }

    /// Lean's `getNatValue?`: a raw literal or `OfNat.ofNat Nat n _`.
    fn lit_nat(&self, e: Expr) -> Option<BigUint> {
        let st = self.m.st_ref();
        match st.get(e) {
            E::Nat(k) => return Some(BigUint::from(k)),
            E::BigNat(i) => return Some(st.ex.bignats[i as usize].clone()),
            _ => {}
        }
        self.of_nat_lit(e, self.m.k().nat)
    }

    /// Lean's `getOfNatValue? e T`: `n` of `OfNat.ofNat T n _` with `n` a raw literal.
    fn of_nat_lit(&self, e: Expr, ty: Name) -> Option<BigUint> {
        let st = self.m.st_ref();
        let (f, a) = st.app_args(e);
        if st.const_name(f) != Some(self.m.k().of_nat) || a.len() != 3 || !st.is_const_of(a[0], ty) {
            return None;
        }
        match st.get(a[1]) {
            E::Nat(k) => Some(BigUint::from(k)),
            E::BigNat(i) => Some(st.ex.bignats[i as usize].clone()),
            _ => None,
        }
    }

    /// Lean's `getIntValue?`: `OfNat.ofNat Int n _` or its `Neg.neg`.
    pub(super) fn lit_int(&self, e: Expr) -> Option<BigInt> {
        let k = self.m.k();
        if let Some(n) = self.of_nat_lit(e, k.int) {
            return Some(BigInt::from(n));
        }
        let st = self.m.st_ref();
        let (f, a) = st.app_args(e);
        if st.const_name(f) != Some(k.neg_neg) || a.len() != 3 {
            return None;
        }
        self.of_nat_lit(a[2], k.int).map(|n| -BigInt::from(n))
    }

    /// Lean's `mkNatLit` (`toExpr` on `Nat`).
    pub(super) fn nat_expr(&mut self, n: BigUint) -> Expr {
        let raw = self.m.mk_nat_big(n);
        let n = self.m.k().nat;
        let nat = self.m.st().cnst(n, &[]);
        let inst = self.mk_const_app("instOfNatNat", &[], &[raw]);
        self.mk_const_app("OfNat.ofNat", &[LevelStore::ZERO], &[nat, raw, inst])
    }

    /// Lean's `toExpr` on `Int`: `OfNat.ofNat Int n (instOfNat n)`, negated by `Int.instNegInt`.
    pub(super) fn int_lit_expr(&mut self, i: BigInt) -> Expr {
        let i_ty = self.m.k().int;
        let int = self.m.st().cnst(i_ty, &[]);
        let raw = self.m.mk_nat_big(i.magnitude().clone());
        let inst = self.mk_const_app("instOfNat", &[], &[raw]);
        let n = self.mk_const_app("OfNat.ofNat", &[LevelStore::ZERO], &[int, raw, inst]);
        if i.sign() == Sign::Minus {
            let neg = self.mk_const_app("Int.instNegInt", &[], &[]);
            self.mk_const_app("Neg.neg", &[LevelStore::ZERO], &[int, neg, n])
        } else {
            n
        }
    }

    pub(super) fn bool_expr(&mut self, b: bool) -> Expr {
        self.mk_const_app(if b { "Bool.true" } else { "Bool.false" }, &[], &[])
    }

    /// Whether every argument in `idx` is the type `ty`, as the simproc's discrimination tree keys
    /// require (`(_ + _ : Nat)` fixes the three types of `HAdd.hAdd`).
    fn typed(&self, a: &[Expr], idx: &[usize], ty: Name) -> bool {
        idx.iter().all(|&i| self.m.st_ref().is_const_of(a[i], ty))
    }

    /// The literal `dsimprocs` on `e`, in Lean's names: the value, a `done` step.
    pub(super) fn lit_dsimproc(&mut self, ctx: &SimpCtx, e: Expr) -> Option<Expr> {
        let (f, a) = {
            let (f, a) = self.m.st_ref().app_args(e);
            (f, a.to_vec())
        };
        let c = self.m.st_ref().const_name(f)?;
        if let Some(v) = self.uint_dsimproc(ctx, c, &a) {
            return Some(v);
        }
        let k = self.m.k().clone();
        let (nat, int) = (k.nat, k.int);
        let n = a.len();
        // `Nat`: unary, binary arithmetic and `Bool` comparisons.
        if c == k.nat_succ && n == 1 && self.simproc_on(ctx, "Nat.reduceSucc") {
            let v = self.lit_nat(a[0])?;
            return Some(self.nat_expr(v + 1u32));
        }
        if c == k.nat_log2 && n == 1 && self.simproc_on(ctx, "Nat.reduceLog2") {
            let v = self.lit_nat(a[0])?;
            let l = if v.is_zero() { 0 } else { v.bits() - 1 };
            return Some(self.nat_expr(BigUint::from(l)));
        }
        if c == k.nat_gcd && n == 2 && self.simproc_on(ctx, "Nat.reduceGcd") {
            let (x, y) = (self.lit_nat(a[0])?, self.lit_nat(a[1])?);
            return Some(self.nat_expr(x.gcd(&y)));
        }
        if n == 3 && self.m.st_ref().names.display(c) == "Nat.powMod" && self.simproc_on(ctx, "Nat.reducePowMod") {
            let (b, e, m) = (self.lit_nat(a[0])?, self.lit_nat(a[1])?, self.lit_nat(a[2])?);
            // `powMod b e 0` is `b ^ e`: the exponent is checked as `reducePow` checks it.
            if m.is_zero() {
                if !self.m.check_exponent(&e, ctx.cfg.warn_exponents) { return None; }
                return Some(self.nat_expr(num_traits::pow(b, e.to_usize()?)));
            }
            return Some(self.nat_expr(b.modpow(&e, &m)));
        }
        let bin_ops = [
            (k.hadd, "Add"),
            (k.hmul, "Mul"),
            (k.hsub, "Sub"),
            (k.hdiv, "Div"),
            (k.hmod, "Mod"),
            (k.hpow, "Pow"),
            (k.hand, "And"),
            (k.hor, "Or"),
            (k.hxor, "Xor"),
            (k.hshl, "ShiftLeft"),
            (k.hshr, "ShiftRight"),
        ];
        if n == 6 && let Some(&(_, op)) = bin_ops.iter().find(|(h, _)| *h == c) {
            if self.typed(&a, &[0, 1, 2], nat) && self.simproc_on(ctx, &format!("Nat.reduce{op}")) {
                let (x, y) = (self.lit_nat(a[4])?, self.lit_nat(a[5])?);
                let r = match op {
                    "Add" => x + y,
                    "Mul" => x * y,
                    "Sub" => if x >= y { x - y } else { BigUint::zero() },
                    "Div" => if y.is_zero() { y } else { x / y },
                    "Mod" => if y.is_zero() { x } else { x % y },
                    "Pow" => {
                        if !self.m.check_exponent(&y, ctx.cfg.warn_exponents) { return None; }
                        num_traits::pow(x, y.to_usize()?)
                    }
                    "And" => x & y,
                    "Or" => x | y,
                    "Xor" => x ^ y,
                    "ShiftLeft" => x << y.to_usize()?,
                    _ => x >> y.to_usize()?,
                };
                return Some(self.nat_expr(r));
            }
            // `Int`: arithmetic, and `Int ^ Nat`.
            if op == "Pow" {
                if self.typed(&a, &[0, 2], int) && self.typed(&a, &[1], nat) && self.simproc_on(ctx, "Int.reducePow") {
                    let x = self.lit_int(a[4])?;
                    let m = self.lit_nat(a[5])?;
                    if !self.m.check_exponent(&m, ctx.cfg.warn_exponents) { return None; }
                    return Some(self.int_lit_expr(num_traits::pow(x, m.to_usize()?)));
                }
                return None;
            }
            if ["Add", "Mul", "Sub", "Div", "Mod"].contains(&op) && self.typed(&a, &[0, 1, 2], int) && self.simproc_on(ctx, &format!("Int.reduce{op}")) {
                let (x, y) = (self.lit_int(a[4])?, self.lit_int(a[5])?);
                let r = match op {
                    "Add" => x + y,
                    "Mul" => x * y,
                    "Sub" => x - y,
                    "Div" => int_ediv(&x, &y),
                    _ => int_emod(&x, &y),
                };
                return Some(self.int_lit_expr(r));
            }
            return None;
        }
        // `BEq.beq` and `bne` on literals.
        if (c == k.beq_beq || c == k.bne) && n == 4 {
            let ne = c == k.bne;
            let name = if ne { "BNe" } else { "BEq" };
            if self.typed(&a, &[0], nat) && (self.simproc_on(ctx, &format!("Nat.reduce{name}")) || self.simproc_on(ctx, &format!("Nat.reduce{}Diff", if ne { "Bne" } else { "Beq" }))) {
                let (x, y) = (self.lit_nat(a[2])?, self.lit_nat(a[3])?);
                return Some(self.bool_expr((x == y) != ne));
            }
            if self.typed(&a, &[0], int) && self.simproc_on(ctx, &format!("Int.reduce{name}")) {
                let (x, y) = (self.lit_int(a[2])?, self.lit_int(a[3])?);
                return Some(self.bool_expr((x == y) != ne));
            }
            return None;
        }
        // `Int`: negation, the other divisions, conversions.
        if c == k.neg_neg && n == 3 && self.typed(&a, &[0], int) && self.simproc_on(ctx, "Int.reduceNeg") {
            let (of_f, of_args) = self.m.st_ref().app_args(a[2]);
            if self.m.st_ref().const_name(of_f) == Some(k.of_nat) && of_args.len() == 3 {
                // Lean 4.36: `-0` is not a normal form and reduces to `0`; non-zero negated literals are done.
                if matches!(self.m.st_ref().get(of_args[1]), E::Nat(0)) {
                    return Some(a[2]);
                }
                return Some(e);
            }
            let v = self.lit_int(a[2])?;
            return Some(self.int_lit_expr(-v));
        }
        let int_bin = [(k.int_tdiv, "TDiv"), (k.int_tmod, "TMod"), (k.int_fdiv, "FDiv"), (k.int_fmod, "FMod")];
        if n == 2 && let Some(&(_, op)) = int_bin.iter().find(|(h, _)| *h == c) {
            if !self.simproc_on(ctx, &format!("Int.reduce{op}")) {
                return None;
            }
            let (x, y) = (self.lit_int(a[0])?, self.lit_int(a[1])?);
            let r = match op {
                "TDiv" => if y.is_zero() { y } else { &x / &y },
                "TMod" => if y.is_zero() { x } else { &x % &y },
                "FDiv" => if y.is_zero() { y } else { x.div_floor(&y) },
                _ => if y.is_zero() { x } else { x.mod_floor(&y) },
            };
            return Some(self.int_lit_expr(r));
        }
        if (c == k.int_bmod || c == k.int_bdiv) && n == 2 {
            let div = c == k.int_bdiv;
            if !self.simproc_on(ctx, if div { "Int.reduceBdiv" } else { "Int.reduceBmod" }) {
                return None;
            }
            let x = self.lit_int(a[0])?;
            let m = BigInt::from(self.lit_nat(a[1])?);
            let r = if div { int_bdiv(&x, &m) } else { int_bmod(&x, &m) };
            return Some(self.int_lit_expr(r));
        }
        if (c == k.int_nat_abs || c == k.int_to_nat) && n == 1 {
            let abs = c == k.int_nat_abs;
            if !self.simproc_on(ctx, if abs { "Int.reduceAbs" } else { "Int.reduceToNat" }) {
                return None;
            }
            let v = self.lit_int(a[0])?;
            let r = if abs { v.magnitude().clone() } else if v.is_negative() { BigUint::zero() } else { v.magnitude().clone() };
            return Some(self.nat_expr(r));
        }
        if c == k.int_neg_succ && n == 1 && self.simproc_on(ctx, "Int.reduceNegSucc") {
            let v = self.lit_nat(a[0])?;
            return Some(self.int_lit_expr(-(BigInt::from(v) + BigInt::one())));
        }
        if c == k.int_of_nat && n == 1 && self.simproc_on(ctx, "Int.reduceOfNat") {
            let v = self.lit_nat(a[0])?;
            return Some(self.int_lit_expr(BigInt::from(v)));
        }
        if (c == k.natcast_natcast || c == k.nat_cast) && n == 3 && self.typed(&a, &[0], int) {
            let name = if c == k.nat_cast { "Int.reduceNatCast'" } else { "Int.reduceNatCast" };
            if !self.simproc_on(ctx, name) || !self.m.st_ref().is_const_of(a[1], k.inst_natcast_int) {
                return None;
            }
            let v = self.lit_nat(a[2])?;
            return Some(self.int_lit_expr(BigInt::from(v)));
        }
        None
    }

    /// The literal comparison `simprocs` on `e`: `True` or `False` with a `decide` proof.
    pub(super) fn lit_simproc(&mut self, ctx: &SimpCtx, e: Expr) -> R<Option<SRes>> {
        let (f, a) = {
            let (f, a) = self.m.st_ref().app_args(e);
            (f, a.to_vec())
        };
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let k = self.m.k().clone();
        let (nat, int) = (k.nat, k.int);
        let preds = [(k.lt_lt, "LT", 4), (k.le_le, "LE", 4), (k.gt_gt, "GT", 4), (k.ge_ge, "GE", 4), (k.eq, "Eq", 3), (k.ne, "Ne", 3)];
        let Some(&(_, op, arity)) = preds.iter().find(|(h, _, n)| *h == c && a.len() == *n) else { return Ok(None) };
        let (x, y) = (a[arity - 2], a[arity - 1]);
        let result = if self.typed(&a, &[0], nat) {
            // `Nat.reduceLT`, `reduceGT`, and the literal cases of `reduceEqDiff`/`reduceLeDiff`.
            let name = match op {
                "LT" => "Nat.reduceLT",
                "GT" => "Nat.reduceGT",
                "LE" => "Nat.reduceLeDiff",
                "Eq" => "Nat.reduceEqDiff",
                _ => return Ok(None),
            };
            if !self.simproc_on(ctx, name) {
                return Ok(None);
            }
            let (Some(x), Some(y)) = (self.lit_nat(x), self.lit_nat(y)) else { return Ok(None) };
            match op {
                "LT" => x < y,
                "GT" => x > y,
                "LE" => x <= y,
                _ => x == y,
            }
        } else if let Some(&(t, bits)) = UINTS.iter().find(|(t, _)| self.m.st_ref().const_name(a[0]).is_some_and(|c| self.m.st_ref().names.display(c) == *t)) {
            // `UIntN.reduceLT`, …, `reduceEq`, `reduceNe`: on the values (`fromExpr`, the literal modulo the size).
            if !self.simproc_on(ctx, &format!("{t}.reduce{op}")) {
                return Ok(None);
            }
            let ty = self.m.n(t);
            let (Some(x), Some(y)) = (self.of_nat_lit(x, ty), self.of_nat_lit(y, ty)) else { return Ok(None) };
            let (x, y) = (uint_wrap(x, bits), uint_wrap(y, bits));
            match op {
                "LT" => x < y,
                "LE" => x <= y,
                "GT" => x > y,
                "GE" => x >= y,
                "Eq" => x == y,
                _ => x != y,
            }
        } else if self.typed(&a, &[0], int) {
            if !self.simproc_on(ctx, &format!("Int.reduce{op}")) {
                return Ok(None);
            }
            let (Some(x), Some(y)) = (self.lit_int(x), self.lit_int(y)) else { return Ok(None) };
            match op {
                "LT" => x < y,
                "LE" => x <= y,
                "GT" => x > y,
                "GE" => x >= y,
                "Eq" => x == y,
                _ => x != y,
            }
        } else {
            return Ok(None);
        };
        self.eval_prop(e, result)
    }

    /// Lean's `evalPropStep`: `eq_true_of_decide p inst rfl` or `eq_false_of_decide p inst rfl`.
    pub(super) fn eval_prop(&mut self, e: Expr, result: bool) -> R<Option<SRes>> {
        let dec = self.mk_const_app("Decidable", &[], &[e]);
        let Some(inst) = self.m.synth_instance(dec)? else { return Ok(None) };
        let b = self.bool_expr(result);
        let bool_ty = self.mk_const_app("Bool", &[], &[]);
        let one = self.m.st().lv.succ(LevelStore::ZERO);
        let refl = self.mk_const_app("Eq.refl", &[one], &[bool_ty, b]);
        let (lemma, res) = if result { ("eq_true_of_decide", "True") } else { ("eq_false_of_decide", "False") };
        let proof = self.mk_const_app(lemma, &[], &[e, inst, refl]);
        let expr = self.mk_const_app(res, &[], &[]);
        Ok(Some(SRes::new(expr, Some(proof))))
    }
}

/// The fixed-width unsigned types with their simprocs (`declare_uint_simprocs`) and their widths.
const UINTS: [(&str, u32); 4] = [("UInt8", 8), ("UInt16", 16), ("UInt32", 32), ("UInt64", 64)];

/// `UIntN.ofNat n`'s value: `n` modulo `2 ^ bits`.
fn uint_wrap(n: BigUint, bits: u32) -> BigUint {
    n % (BigUint::one() << bits)
}

impl<C: Core> Elab<C> {
    /// `toExpr` on a `UIntN` value: `OfNat.ofNat UIntN n (UIntN.instOfNat n)`.
    fn uint_expr(&mut self, t: &str, v: BigUint) -> Expr {
        let raw = self.m.mk_nat_big(v);
        let ty = self.mk_const_app(t, &[], &[]);
        let inst = self.mk_const_app(&format!("{t}.instOfNat"), &[], &[raw]);
        self.mk_const_app("OfNat.ofNat", &[LevelStore::ZERO], &[ty, raw, inst])
    }

    /// `declare_uint_simprocs`' dsimprocs on the application of `c` to `a`: arithmetic, `==`, `!=`, `ofNat`,
    /// `ofNatLT` and `toNat` on literals.
    fn uint_dsimproc(&mut self, ctx: &SimpCtx, c: Name, a: &[Expr]) -> Option<Expr> {
        let cname = self.m.st_ref().names.display(c);
        // `UIntN.ofNat n`, `UIntN.ofNatLT n h`, `UIntN.toNat x`.
        for &(t, bits) in &UINTS {
            let Some(op) = cname.strip_prefix(t).and_then(|s| s.strip_prefix('.')) else { continue };
            let ty = self.m.n(t);
            return match (op, a.len()) {
                ("ofNat", 1) if self.simproc_on(ctx, &format!("{t}.reduceOfNat")) => {
                    let n = self.lit_nat(a[0])?;
                    Some(self.uint_expr(t, uint_wrap(n, bits)))
                }
                ("ofNatLT", 2) if self.simproc_on(ctx, &format!("{t}.reduceOfNatLT")) => {
                    let n = self.lit_nat(a[0])?;
                    Some(self.uint_expr(t, uint_wrap(n, bits)))
                }
                ("toNat", 1) if self.simproc_on(ctx, &format!("{t}.reduceToNat")) => {
                    let v = uint_wrap(self.of_nat_lit(a[0], ty)?, bits);
                    Some(self.nat_expr(v))
                }
                _ => None,
            };
        }
        let ty_of = |me: &Self, e: Expr| UINTS.iter().copied().find(|(t, _)| me.m.st_ref().const_name(e).is_some_and(|c| me.m.st_ref().names.display(c) == *t));
        let bin = [
            ("HAdd.hAdd", "reduceAdd"),
            ("HMul.hMul", "reduceMul"),
            ("HSub.hSub", "reduceSub"),
            ("HDiv.hDiv", "reduceDiv"),
            ("HMod.hMod", "reduceMod"),
            ("HAnd.hAnd", "reduceAnd"),
            ("HOr.hOr", "reduceOr"),
            ("HXor.hXor", "reduceXor"),
            ("HShiftLeft.hShiftLeft", "reduceShiftLeft"),
            ("HShiftRight.hShiftRight", "reduceShiftRight"),
        ];
        if let Some(&(_, name)) = bin.iter().find(|(h, _)| *h == cname) {
            if a.len() != 6 {
                return None;
            }
            let (t, bits) = ty_of(self, a[0])?;
            if ty_of(self, a[1]).map(|x| x.0) != Some(t) || ty_of(self, a[2]).map(|x| x.0) != Some(t) || !self.simproc_on(ctx, &format!("{t}.{name}")) {
                return None;
            }
            let ty = self.m.n(t);
            let x = uint_wrap(self.of_nat_lit(a[4], ty)?, bits);
            let y = uint_wrap(self.of_nat_lit(a[5], ty)?, bits);
            let size = BigUint::one() << bits;
            let mask = &size - BigUint::one();
            let v = match name {
                "reduceAdd" => (x + y) % &size,
                "reduceMul" => (x * y) % &size,
                "reduceSub" => (x + &size - y) % &size,
                "reduceDiv" => if y.is_zero() { BigUint::zero() } else { x / y },
                "reduceMod" => if y.is_zero() { x } else { x % y },
                "reduceAnd" => x & y,
                "reduceOr" => x | y,
                "reduceXor" => x ^ y,
                "reduceShiftLeft" => {
                    let sh = (&y % BigUint::from(bits)).to_u32_digits().first().copied().unwrap_or(0) as usize;
                    (x << sh) & &mask
                }
                _ => {
                    let sh = (&y % BigUint::from(bits)).to_u32_digits().first().copied().unwrap_or(0) as usize;
                    x >> sh
                }
            };
            return Some(self.uint_expr(t, v));
        }
        if cname == "Complement.complement" && a.len() == 3 {
            let (t, bits) = ty_of(self, a[0])?;
            if !self.simproc_on(ctx, &format!("{t}.reduceNot")) {
                return None;
            }
            let ty = self.m.n(t);
            let x = uint_wrap(self.of_nat_lit(a[2], ty)?, bits);
            let mask = (BigUint::one() << bits) - BigUint::one();
            return Some(self.uint_expr(t, mask ^ x));
        }
        let pred = [("BEq.beq", "reduceBEq"), ("bne", "reduceBNe")];
        if let Some(&(_, name)) = pred.iter().find(|(h, _)| *h == cname) {
            if a.len() != 4 {
                return None;
            }
            let (t, bits) = ty_of(self, a[0])?;
            if !self.simproc_on(ctx, &format!("{t}.{name}")) {
                return None;
            }
            let ty = self.m.n(t);
            let x = uint_wrap(self.of_nat_lit(a[2], ty)?, bits);
            let y = uint_wrap(self.of_nat_lit(a[3], ty)?, bits);
            return Some(self.bool_expr(if name == "reduceBEq" { x == y } else { x != y }));
        }
        None
    }
}

/// `Int.ediv`: the Euclidean quotient, `0` for divisor `0`.
fn int_ediv(x: &BigInt, y: &BigInt) -> BigInt {
    if y.is_zero() {
        return BigInt::zero();
    }
    let r = int_emod(x, y);
    (x - r) / y
}

/// `Int.emod`: the remainder in `[0, |y|)`, `x` for divisor `0`.
fn int_emod(x: &BigInt, y: &BigInt) -> BigInt {
    if y.is_zero() {
        return x.clone();
    }
    let r = x % y;
    if r.is_negative() { r + y.abs() } else { r }
}

/// `Int.bmod x m`: `r = x % m`, then `r` if `r < (m + 1) / 2`, else `r - m`.
fn int_bmod(x: &BigInt, m: &BigInt) -> BigInt {
    let r = int_emod(x, m);
    if r < (m + BigInt::one()) / 2 { r } else { r - m }
}

/// `Int.bdiv x m`: `0` for `m = 0`, else `x / m`, plus one when `bmod` wrapped.
fn int_bdiv(x: &BigInt, m: &BigInt) -> BigInt {
    if m.is_zero() {
        return BigInt::zero();
    }
    let (q, r) = (int_ediv(x, m), int_emod(x, m));
    if r < (m + BigInt::one()) / 2 { q } else { q + 1 }
}

/// Lean's `NatOffset`: a literal, or a base with a literal added to it.
enum NatOffset {
    Const(BigUint),
    /// The base, the offset as a term, and its value.
    Offset(Expr, Expr, BigUint),
}

/// What `reduceNatEqExpr` makes of an equation of natural numbers.
enum NatEq {
    Decide(bool),
    /// A proof that the equation is `False`.
    False(Expr),
    /// The sides of the simpler equation, and a proof that the two equations are equal.
    Eq(Expr, Expr, Expr),
}

// The simprocs of `Nat` on a literal added to a term (`Lean.Meta.Simp.BuiltinSimprocs.Nat`: `reduceEqDiff`,
// `reduceBeqDiff`, `reduceBneDiff`, `reduceLeDiff`, `reduceSubDiff`), `reduceDvd` and `reducePowMod`.
impl<C: Core> Elab<C> {
    fn nat_const(&mut self) -> Expr {
        let n = self.m.k().nat;
        self.m.st().cnst(n, &[])
    }

    fn mk_add_nat(&mut self, x: Expr, y: Expr) -> Expr {
        let nat = self.nat_const();
        let add = self.mk_const_app("instAddNat", &[], &[]);
        let inst = self.mk_const_app("instHAdd", &[LevelStore::ZERO], &[nat, add]);
        self.mk_const_app("HAdd.hAdd", &[LevelStore::ZERO; 3], &[nat, nat, nat, inst, x, y])
    }

    fn mk_sub_nat(&mut self, x: Expr, y: Expr) -> Expr {
        let nat = self.nat_const();
        let sub = self.mk_const_app("instSubNat", &[], &[]);
        let inst = self.mk_const_app("instHSub", &[LevelStore::ZERO], &[nat, sub]);
        self.mk_const_app("HSub.hSub", &[LevelStore::ZERO; 3], &[nat, nat, nat, inst, x, y])
    }

    fn mk_eq_nat(&mut self, x: Expr, y: Expr) -> Expr {
        let nat = self.nat_const();
        let one = self.m.st().lv.succ(LevelStore::ZERO);
        self.mk_const_app("Eq", &[one], &[nat, x, y])
    }

    fn mk_beq_nat(&mut self, head: &str, x: Expr, y: Expr) -> Expr {
        let nat = self.nat_const();
        let dec = self.mk_const_app("instDecidableEqNat", &[], &[]);
        let inst = self.mk_const_app("instBEqOfDecidableEq", &[LevelStore::ZERO], &[nat, dec]);
        self.mk_const_app(head, &[LevelStore::ZERO], &[nat, inst, x, y])
    }

    fn mk_le_nat(&mut self, x: Expr, y: Expr) -> Expr {
        let nat = self.nat_const();
        let inst = self.mk_const_app("instLENat", &[], &[]);
        self.mk_const_app("LE.le", &[LevelStore::ZERO], &[nat, inst, x, y])
    }

    fn mk_lt_nat(&mut self, x: Expr, y: Expr) -> Expr {
        let nat = self.nat_const();
        let inst = self.mk_const_app("instLTNat", &[], &[]);
        self.mk_const_app("LT.lt", &[LevelStore::ZERO], &[nat, inst, x, y])
    }

    /// Lean's `matchesInstance`: `inst` is `expected` at the transparency of instances, nothing assigned.
    fn matches_instance(&mut self, inst: Expr, expected: Expr) -> R<bool> {
        if inst == expected {
            return Ok(true);
        }
        let scope = self.m.enter_depth_scope();
        let r = self.m.with_transparency(crate::meta::Transparency::Instances, |m| m.is_def_eq(inst, expected));
        self.m.exit_depth_scope(scope);
        r
    }

    /// Lean's `NatOffset.asOffset`: `b + n`, `Add.add b n`, `Nat.add b n` with `n` a literal, or `Nat.succ b`.
    fn nat_as_offset(&mut self, e: Expr) -> R<Option<(Expr, BigUint)>> {
        let (f, a) = {
            let (f, a) = self.m.st_ref().app_args(e);
            (f, a.to_vec())
        };
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let k = self.m.k().clone();
        if c == k.hadd && a.len() == 6 {
            let nat = self.nat_const();
            let add = self.mk_const_app("instAddNat", &[], &[]);
            let expected = self.mk_const_app("instHAdd", &[LevelStore::ZERO], &[nat, add]);
            if !self.matches_instance(a[3], expected)? {
                return Ok(None);
            }
            return Ok(self.lit_nat(a[5]).map(|n| (a[4], n)));
        }
        let name = self.m.st_ref().names.display(c).to_string();
        match (name.as_str(), a.len()) {
            ("Add.add", 4) => {
                let expected = self.mk_const_app("instAddNat", &[], &[]);
                if !self.matches_instance(a[1], expected)? {
                    return Ok(None);
                }
                Ok(self.lit_nat(a[3]).map(|n| (a[2], n)))
            }
            ("Nat.add", 2) => Ok(self.lit_nat(a[1]).map(|n| (a[0], n))),
            ("Nat.succ", 1) => Ok(Some((a[0], BigUint::one()))),
            _ => Ok(None),
        }
    }

    /// Lean's `NatOffset.fromExpr?`.
    fn nat_offset(&mut self, e: Expr, inc: u32) -> R<Option<NatOffset>> {
        if let Some(n) = self.lit_nat(e) {
            return Ok(Some(NatOffset::Const(n + inc)));
        }
        let (mut base, mut total) = (e, BigUint::from(inc));
        loop {
            while let E::MData(_, inner) = self.m.st_ref().get(base) {
                base = inner;
            }
            match self.nat_as_offset(base)? {
                Some((b, o)) => {
                    base = b;
                    total += o;
                }
                None => break,
            }
        }
        if total.is_zero() {
            return Ok(None);
        }
        let offset = self.nat_expr(total.clone());
        Ok(Some(NatOffset::Offset(base, offset, total)))
    }

    /// A lemma of `Nat.Simproc` applied, when the environment has it (`applyEqLemma`, `applySimprocConst`).
    fn nat_simproc_lemma(&mut self, name: &str, args: &[Expr]) -> Option<Expr> {
        let n = self.m.n(name);
        self.m.find(n)?;
        Some(self.mk_const_app(name, &[], args))
    }

    /// Lean's `reduceNatEqExpr` on `x = y`.
    fn nat_eq_expr(&mut self, x: Expr, y: Expr) -> R<Option<NatEq>> {
        let Some(xo) = self.nat_offset(x, 0)? else { return Ok(None) };
        let Some(yo) = self.nat_offset(y, 0)? else { return Ok(None) };
        Ok(match (xo, yo) {
            (NatOffset::Const(xn), NatOffset::Const(yn)) => Some(NatEq::Decide(xn == yn)),
            (NatOffset::Offset(xb, xo, xn), NatOffset::Const(yn)) => {
                if xn <= yn {
                    let le = self.mk_le_nat(xo, y);
                    let h = self.decide_proof(le)?;
                    let rest = self.nat_expr(yn - xn);
                    self.nat_simproc_lemma("Nat.Simproc.add_eq_le", &[xb, xo, y, h]).map(|p| NatEq::Eq(xb, rest, p))
                } else {
                    let gt = self.mk_lt_nat(y, xo);
                    let h = self.decide_proof(gt)?;
                    self.nat_simproc_lemma("Nat.Simproc.add_eq_gt", &[xb, xo, y, h]).map(NatEq::False)
                }
            }
            (NatOffset::Const(xn), NatOffset::Offset(yb, yo, yn)) => {
                if yn <= xn {
                    let le = self.mk_le_nat(yo, x);
                    let h = self.decide_proof(le)?;
                    let rest = self.nat_expr(xn - yn);
                    self.nat_simproc_lemma("Nat.Simproc.eq_add_le", &[x, yb, yo, h]).map(|p| NatEq::Eq(yb, rest, p))
                } else {
                    let gt = self.mk_lt_nat(x, yo);
                    let h = self.decide_proof(gt)?;
                    self.nat_simproc_lemma("Nat.Simproc.eq_add_gt", &[x, yb, yo, h]).map(NatEq::False)
                }
            }
            (NatOffset::Offset(xb, xo, xn), NatOffset::Offset(yb, yo, yn)) => {
                if xn <= yn {
                    let zb = if xn == yn {
                        yb
                    } else {
                        let d = self.nat_expr(&yn - &xn);
                        self.mk_add_nat(yb, d)
                    };
                    let le = self.mk_le_nat(xo, yo);
                    let h = self.decide_proof(le)?;
                    self.nat_simproc_lemma("Nat.Simproc.add_eq_add_le", &[xb, yb, xo, yo, h]).map(|p| NatEq::Eq(xb, zb, p))
                } else {
                    let d = self.nat_expr(&xn - &yn);
                    let zb = self.mk_add_nat(xb, d);
                    let ge = self.mk_le_nat(yo, xo);
                    let h = self.decide_proof(ge)?;
                    self.nat_simproc_lemma("Nat.Simproc.add_eq_add_ge", &[xb, yb, xo, yo, h]).map(|p| NatEq::Eq(zb, yb, p))
                }
            }
        })
    }

    /// The simprocs of `Nat` on terms with a literal added: none of them on two literals, which the literal simprocs
    /// take ([`Self::lit_simproc`], [`Self::lit_dsimproc`]).
    pub(super) fn nat_offset_simproc(&mut self, ctx: &SimpCtx, e: Expr) -> R<Option<super::simp::Step>> {
        use super::simp::Step;
        let (f, a) = {
            let (f, a) = self.m.st_ref().app_args(e);
            (f, a.to_vec())
        };
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let k = self.m.k().clone();
        let nat = k.nat;
        let visit = |expr: Expr, proof: Expr| Ok(Some(Step::Visit(SRes::new(expr, Some(proof)))));
        let done = |expr: Expr, proof: Option<Expr>| Ok(Some(Step::Done(SRes::new(expr, proof))));
        if c == k.eq && a.len() == 3 && self.typed(&a, &[0], nat) && self.simproc_on(ctx, "Nat.reduceEqDiff") {
            return match self.nat_eq_expr(a[1], a[2])? {
                None | Some(NatEq::Decide(_)) => Ok(None),
                Some(NatEq::False(p)) => {
                    let fls = self.mk_const_app("False", &[], &[]);
                    done(fls, Some(p))
                }
                Some(NatEq::Eq(x, y, p)) => {
                    let eq = self.mk_eq_nat(x, y);
                    visit(eq, p)
                }
            };
        }
        if (c == k.beq_beq || c == k.bne) && a.len() == 4 && self.typed(&a, &[0], nat) {
            let ne = c == k.bne;
            if !self.simproc_on(ctx, if ne { "Nat.reduceBneDiff" } else { "Nat.reduceBeqDiff" }) {
                return Ok(None);
            }
            let (x, y) = (a[2], a[3]);
            return match self.nat_eq_expr(x, y)? {
                None | Some(NatEq::Decide(_)) => Ok(None),
                Some(NatEq::False(p)) => {
                    let value = self.bool_expr(ne);
                    let q = self.mk_const_app(if ne { "Nat.Simproc.bneTrueOfEqFalse" } else { "Nat.Simproc.beqFalseOfEqFalse" }, &[], &[x, y, p]);
                    done(value, Some(q))
                }
                Some(NatEq::Eq(u, v, p)) => {
                    let q = self.mk_const_app(if ne { "Nat.Simproc.bneEqOfEqEq" } else { "Nat.Simproc.beqEqOfEqEq" }, &[], &[x, y, u, v, p]);
                    let value = self.mk_beq_nat(if ne { "bne" } else { "BEq.beq" }, u, v);
                    visit(value, q)
                }
            };
        }
        if c == k.le_le && a.len() == 4 && self.typed(&a, &[0], nat) && self.simproc_on(ctx, "Nat.reduceLeDiff") {
            let (x, y) = (a[2], a[3]);
            let Some(xo) = self.nat_offset(x, 0)? else { return Ok(None) };
            let Some(yo) = self.nat_offset(y, 0)? else { return Ok(None) };
            let found = match (xo, yo) {
                (NatOffset::Const(_), NatOffset::Const(_)) => None,
                (NatOffset::Offset(xb, xo, xn), NatOffset::Const(yn)) => {
                    if xn <= yn {
                        let rest = self.nat_expr(yn - xn);
                        let fin = self.mk_le_nat(xb, rest);
                        let le = self.mk_le_nat(xo, y);
                        let h = self.decide_proof(le)?;
                        self.nat_simproc_lemma("Nat.Simproc.add_le_le", &[xb, xo, y, h]).map(|p| (fin, p))
                    } else {
                        let fls = self.mk_const_app("False", &[], &[]);
                        let gt = self.mk_lt_nat(y, xo);
                        let h = self.decide_proof(gt)?;
                        self.nat_simproc_lemma("Nat.Simproc.add_le_gt", &[xb, xo, y, h]).map(|p| (fls, p))
                    }
                }
                (NatOffset::Const(xn), NatOffset::Offset(yb, yo, yn)) => {
                    if xn <= yn {
                        let tru = self.mk_const_app("True", &[], &[]);
                        let le = self.mk_le_nat(x, yo);
                        let h = self.decide_proof(le)?;
                        self.nat_simproc_lemma("Nat.Simproc.le_add_le", &[x, yb, yo, h]).map(|p| (tru, p))
                    } else {
                        let rest = self.nat_expr(xn - yn);
                        let fin = self.mk_le_nat(rest, yb);
                        let ge = self.mk_le_nat(yo, x);
                        let h = self.decide_proof(ge)?;
                        self.nat_simproc_lemma("Nat.Simproc.le_add_ge", &[x, yb, yo, h]).map(|p| (fin, p))
                    }
                }
                (NatOffset::Offset(xb, xo, xn), NatOffset::Offset(yb, yo, yn)) => {
                    if xn <= yn {
                        let rhs = if xn == yn {
                            yb
                        } else {
                            let d = self.nat_expr(&yn - &xn);
                            self.mk_add_nat(yb, d)
                        };
                        let fin = self.mk_le_nat(xb, rhs);
                        let le = self.mk_le_nat(xo, yo);
                        let h = self.decide_proof(le)?;
                        self.nat_simproc_lemma("Nat.Simproc.add_le_add_le", &[xb, yb, xo, yo, h]).map(|p| (fin, p))
                    } else {
                        let d = self.nat_expr(&xn - &yn);
                        let lhs = self.mk_add_nat(xb, d);
                        let fin = self.mk_le_nat(lhs, yb);
                        let ge = self.mk_le_nat(yo, xo);
                        let h = self.decide_proof(ge)?;
                        self.nat_simproc_lemma("Nat.Simproc.add_le_add_ge", &[xb, yb, xo, yo, h]).map(|p| (fin, p))
                    }
                }
            };
            return match found {
                Some((fin, p)) => visit(fin, p),
                None => Ok(None),
            };
        }
        if c == k.hsub && a.len() == 6 && self.typed(&a, &[0, 1, 2], nat) && self.simproc_on(ctx, "Nat.reduceSubDiff") {
            let (p, q) = (a[4], a[5]);
            let Some(po) = self.nat_offset(p, 0)? else { return Ok(None) };
            let Some(qo) = self.nat_offset(q, 0)? else { return Ok(None) };
            let found = match (po, qo) {
                (NatOffset::Const(_), NatOffset::Const(_)) => None,
                (NatOffset::Offset(pb, po, pn), NatOffset::Const(n)) => {
                    if pn <= n {
                        let fin = if pn == n {
                            pb
                        } else {
                            let d = self.nat_expr(&n - &pn);
                            self.mk_sub_nat(pb, d)
                        };
                        let le = self.mk_le_nat(po, q);
                        let h = self.decide_proof(le)?;
                        self.nat_simproc_lemma("Nat.Simproc.add_sub_le", &[pb, po, q, h]).map(|proof| (fin, proof))
                    } else {
                        let d = self.nat_expr(&pn - &n);
                        let fin = self.mk_add_nat(pb, d);
                        let ge = self.mk_le_nat(q, po);
                        let h = self.decide_proof(ge)?;
                        self.nat_simproc_lemma("Nat.add_sub_assoc", &[po, q, h, pb]).map(|proof| (fin, proof))
                    }
                }
                (NatOffset::Const(pn), NatOffset::Offset(nb, no, nn)) => {
                    let d = self.nat_expr(if pn >= nn { pn - nn } else { BigUint::zero() });
                    let fin = self.mk_sub_nat(d, nb);
                    self.nat_simproc_lemma("Nat.Simproc.sub_add_eq_comm", &[p, nb, no]).map(|proof| (fin, proof))
                }
                (NatOffset::Offset(pb, po, pn), NatOffset::Offset(nb, no, nn)) => {
                    if pn <= nn {
                        let rhs = if pn == nn {
                            nb
                        } else {
                            let d = self.nat_expr(&nn - &pn);
                            self.mk_add_nat(nb, d)
                        };
                        let fin = self.mk_sub_nat(pb, rhs);
                        let le = self.mk_le_nat(po, no);
                        let h = self.decide_proof(le)?;
                        self.nat_simproc_lemma("Nat.Simproc.add_sub_add_le", &[pb, nb, po, no, h]).map(|proof| (fin, proof))
                    } else {
                        let d = self.nat_expr(&pn - &nn);
                        let lhs = self.mk_add_nat(pb, d);
                        let fin = self.mk_sub_nat(lhs, nb);
                        let ge = self.mk_le_nat(no, po);
                        let h = self.decide_proof(ge)?;
                        self.nat_simproc_lemma("Nat.Simproc.add_sub_add_ge", &[pb, nb, po, no, h]).map(|proof| (fin, proof))
                    }
                }
            };
            return match found {
                Some((fin, proof)) => visit(fin, proof),
                None => Ok(None),
            };
        }
        // `Nat.reduceDvd`, `Int.reduceDvd`: `a ∣ b` on literals, by `b % a`.
        if self.m.st_ref().names.display(c) == "Dvd.dvd" && a.len() == 4 {
            let int = self.typed(&a, &[0], k.int);
            if !int && !self.typed(&a, &[0], nat) {
                return Ok(None);
            }
            let ty = if int { "Int" } else { "Nat" };
            if !self.simproc_on(ctx, &format!("{ty}.reduceDvd")) {
                return Ok(None);
            }
            let divides = if int {
                let (Some(x), Some(y)) = (self.lit_int(a[2]), self.lit_int(a[3])) else { return Ok(None) };
                int_emod(&y, &x).is_zero()
            } else {
                let (Some(x), Some(y)) = (self.lit_nat(a[2]), self.lit_nat(a[3])) else { return Ok(None) };
                if x.is_zero() { y.is_zero() } else { (y % x).is_zero() }
            };
            // The instance is the type's own.
            let dvd = self.mk_const_app("Dvd", &[LevelStore::ZERO], &[a[0]]);
            let Some(inst) = self.m.synth_instance(dvd)? else { return Ok(None) };
            if !self.matches_instance(a[1], inst)? {
                return Ok(None);
            }
            // `eagerReflBoolTrue`.
            let bool_ty = self.mk_const_app("Bool", &[], &[]);
            let tru = self.bool_expr(true);
            let one = self.m.st().lv.succ(LevelStore::ZERO);
            let eq = self.mk_const_app("Eq", &[one], &[bool_ty, tru, tru]);
            let refl = self.mk_const_app("Eq.refl", &[one], &[bool_ty, tru]);
            let eager = self.mk_const_app("eagerReduce", &[LevelStore::ZERO], &[eq, refl]);
            let (lemma, value) = if divides { ("dvd_eq_true_of_mod_eq_zero", "True") } else { ("dvd_eq_false_of_mod_ne_zero", "False") };
            let proof = self.mk_const_app(&format!("{ty}.{lemma}"), &[], &[a[2], a[3], eager]);
            let value = self.mk_const_app(value, &[], &[]);
            return done(value, Some(proof));
        }
        Ok(None)
    }
}

/// `Char.ofNat n`: `n` when it is a Unicode scalar value, else `0`.
fn char_of_nat(n: &BigUint) -> u32 {
    match n.to_u32() {
        Some(c) if c < 0xd800 || (0xdfff < c && c < 0x11_0000) => c,
        _ => 0,
    }
}

// Lean's builtin simprocs on `Char` and `String` literals (`Lean.Meta.Simp.BuiltinSimprocs.Char`, `.String`).
impl<C: Core> Elab<C> {
    /// Lean's `getCharValue?`: `Char.ofNat n` with `n` a literal.
    pub(super) fn lit_char(&self, e: Expr) -> Option<u32> {
        let st = self.m.st_ref();
        let (f, a) = st.app_args(e);
        let c = st.const_name(f)?;
        if a.len() != 1 || st.names.display(c) != "Char.ofNat" {
            return None;
        }
        Some(char_of_nat(&self.lit_nat(a[0])?))
    }

    /// Lean's `toExpr` on `Char`: `Char.ofNat` of the raw literal.
    fn char_expr(&mut self, c: u32) -> Expr {
        let raw = self.m.mk_nat_big(BigUint::from(c));
        self.mk_const_app("Char.ofNat", &[], &[raw])
    }

    /// Lean's `getStringValue?`: a string literal.
    fn lit_str(&self, e: Expr) -> Option<String> {
        let st = self.m.st_ref();
        match st.get(e) {
            E::Str(i) => Some(st.ex.str_lit(i).to_string()),
            _ => None,
        }
    }

    fn str_expr(&mut self, s: &str) -> Expr {
        let st = self.m.st();
        let i = st.ex.strs.intern(s.into());
        st.mk(E::Str(i))
    }

    /// `toExpr` of a list of characters.
    fn chars_expr(&mut self, chars: &[char]) -> Expr {
        let char_ty = self.mk_const_app("Char", &[], &[]);
        let mut list = self.mk_const_app("List.nil", &[LevelStore::ZERO], &[char_ty]);
        for &c in chars.iter().rev() {
            let c = self.char_expr(c as u32);
            list = self.mk_const_app("List.cons", &[LevelStore::ZERO], &[char_ty, c, list]);
        }
        list
    }

    /// Lean's `mkStringLitNeProof`: `x ≠ y` for two different literals, from the lists of their characters: by the
    /// first place where they differ, or, when one starts with the other, by what is left of the longer one.
    fn string_ne_proof(&mut self, x: &str, y: &str) -> Expr {
        let (x, y): (Vec<char>, Vec<char>) = (x.chars().collect(), y.chars().collect());
        let (lx, ly) = (self.chars_expr(&x), self.chars_expr(&y));
        let zero = LevelStore::ZERO;
        let one = self.m.st().lv.succ(zero);
        let char_ty = self.mk_const_app("Char", &[], &[]);
        let list_ty = self.mk_const_app("List", &[zero], &[char_ty]);
        let shorter = x.len().min(y.len());
        let differ = (0..shorter).find(|&i| x[i] != y[i]);
        let at = self.nat_expr(BigUint::from(differ.unwrap_or(shorter)));
        let of = |me: &mut Self, l: Expr| match differ {
            Some(_) => {
                let inst = me.mk_const_app("Char.instInhabited", &[], &[]);
                let c = me.mk_const_app("List.get!Internal", &[zero], &[char_ty, inst, l, at]);
                me.mk_const_app("Char.toNat", &[], &[c])
            }
            None => me.mk_const_app("List.drop", &[zero], &[char_ty, at, l]),
        };
        let var = self.m.st().bvar(0);
        let body = of(self, var);
        let name = self.m.n("l");
        let f = self.m.st().lam(name, crate::expr::BI::Default, list_ty, body);
        let (px, py) = (of(self, lx), of(self, ly));
        let to = if differ.is_some() { self.mk_const_app("Nat", &[], &[]) } else { list_ty };
        let ne = if differ.is_some() {
            let bool_ty = self.mk_const_app("Bool", &[], &[]);
            let no = self.bool_expr(false);
            let refl = self.mk_const_app("Eq.refl", &[one], &[bool_ty, no]);
            self.mk_const_app("Nat.ne_of_beq_eq_false", &[], &[px, py, refl])
        } else {
            let rest = if x.len() <= y.len() { &y[shorter..] } else { &x[shorter..] };
            let (head, tail) = (self.char_expr(rest[0] as u32), self.chars_expr(&rest[1..]));
            let ne = self.mk_const_app("List.cons_ne_nil", &[zero], &[char_ty, head, tail]);
            if x.len() <= y.len() {
                let cons = self.mk_const_app("List.cons", &[zero], &[char_ty, head, tail]);
                let nil = self.mk_const_app("List.nil", &[zero], &[char_ty]);
                self.mk_const_app("Ne.symm", &[one], &[list_ty, cons, nil, ne])
            } else {
                ne
            }
        };
        let list_eq = self.mk_const_app("Eq", &[one], &[list_ty, lx, ly]);
        let image_eq = self.mk_const_app("Eq", &[one], &[to, px, py]);
        let congr = self.mk_const_app("congrArg", &[one, one], &[list_ty, to, lx, ly, f]);
        let lists = self.mk_const_app("mt", &[], &[list_eq, image_eq, congr, ne]);
        let string = self.mk_const_app("String", &[], &[]);
        let (sx, sy) = (self.mk_const_app("String.ofList", &[], &[lx]), self.mk_const_app("String.ofList", &[], &[ly]));
        let string_eq = self.mk_const_app("Eq", &[one], &[string, sx, sy]);
        let injective = self.mk_const_app("String.ofList_injective", &[], &[lx, ly]);
        self.mk_const_app("mt", &[], &[string_eq, list_eq, injective, lists])
    }

    /// The `dsimproc`s of `Char` and `String` on `e` that run after its parts are simplified.
    pub(super) fn text_dsimproc(&mut self, ctx: &SimpCtx, e: Expr) -> Option<Expr> {
        let (f, a) = {
            let (f, a) = self.m.st_ref().app_args(e);
            (f, a.to_vec())
        };
        let c = self.m.st_ref().const_name(f)?;
        let name = self.m.st_ref().names.display(c).to_string();
        let is_ty = |me: &Self, e: Expr, ty: &str| me.m.st_ref().const_name(e).is_some_and(|c| me.m.st_ref().names.display(c) == ty);
        let in_range = |c: u32, lo: char, hi: char| (lo as u32) <= c && c <= hi as u32;
        match (name.as_str(), a.len()) {
            ("Char.toLower", 1) | ("Char.toUpper", 1) => {
                let lower = name == "Char.toLower";
                if !self.simproc_on(ctx, if lower { "Char.reduceToLower" } else { "Char.reduceToUpper" }) {
                    return None;
                }
                let c = self.lit_char(a[0])?;
                let r = match lower {
                    true if in_range(c, 'A', 'Z') => c + 32,
                    false if in_range(c, 'a', 'z') => c - 32,
                    _ => c,
                };
                Some(self.char_expr(r))
            }
            ("Char.toNat", 1) if self.simproc_on(ctx, "Char.reduceToNat") => {
                let c = self.lit_char(a[0])?;
                Some(self.nat_expr(BigUint::from(c)))
            }
            ("Char.val", 1) if self.simproc_on(ctx, "Char.reduceVal") => {
                let c = self.lit_char(a[0])?;
                Some(self.uint_expr("UInt32", BigUint::from(c)))
            }
            ("Char.isWhitespace" | "Char.isUpper" | "Char.isLower" | "Char.isAlpha" | "Char.isDigit" | "Char.isAlphanum", 1) => {
                let simproc = match name.as_str() {
                    "Char.isWhitespace" => "Char.reduceIsWhitespace",
                    "Char.isUpper" => "Char.reduceIsUpper",
                    "Char.isLower" => "Char.reduceIsLower",
                    "Char.isAlpha" => "Char.reduceIsAlpha",
                    "Char.isDigit" => "Char.reduceIsDigit",
                    _ => "Char.reduceIsAlphaNum",
                };
                if !self.simproc_on(ctx, simproc) {
                    return None;
                }
                let c = self.lit_char(a[0])?;
                let (upper, lower, digit) = (in_range(c, 'A', 'Z'), in_range(c, 'a', 'z'), in_range(c, '0', '9'));
                let r = match name.as_str() {
                    "Char.isWhitespace" => [' ', '\t', '\r', '\n'].iter().any(|&w| w as u32 == c),
                    "Char.isUpper" => upper,
                    "Char.isLower" => lower,
                    "Char.isAlpha" => upper || lower,
                    "Char.isDigit" => digit,
                    _ => upper || lower || digit,
                };
                Some(self.bool_expr(r))
            }
            ("ToString.toString", 3) if is_ty(self, a[0], "Char") && self.simproc_on(ctx, "Char.reduceToString") => {
                let c = char::from_u32(self.lit_char(a[2])?)?;
                Some(self.str_expr(&c.to_string()))
            }
            ("Char.ofNatAux", 2) if self.simproc_on(ctx, "Char.reduceOfNatAux") => {
                let n = self.lit_nat(a[0])?;
                Some(self.char_expr(char_of_nat(&n)))
            }
            ("Inhabited.default", 2) if is_ty(self, a[0], "Char") && self.simproc_on(ctx, "Char.reduceDefault") => Some(self.char_expr('A' as u32)),
            ("BEq.beq" | "bne", 4) if is_ty(self, a[0], "Char") || is_ty(self, a[0], "String") => {
                let ne = name == "bne";
                let ty = if is_ty(self, a[0], "Char") { "Char" } else { "String" };
                if !self.simproc_on(ctx, &format!("{ty}.reduce{}", if ne { "BNe" } else { "BEq" })) {
                    return None;
                }
                let same = if ty == "Char" { self.lit_char(a[2])? == self.lit_char(a[3])? } else { self.lit_str(a[2])? == self.lit_str(a[3])? };
                Some(self.bool_expr(same != ne))
            }
            ("HAppend.hAppend", 6) if self.simproc_on(ctx, "String.reduceAppend") => {
                let (x, y) = (self.lit_str(a[4])?, self.lit_str(a[5])?);
                Some(self.str_expr(&(x + &y)))
            }
            ("String.ofList", 1) if self.simproc_on(ctx, "String.reduceOfList") => {
                // `reduceListChar`: a list of character literals, written out.
                let (mut list, mut s) = (a[0], String::new());
                loop {
                    let (f, items) = {
                        let (f, items) = self.m.st_ref().app_args(list);
                        (f, items.to_vec())
                    };
                    let head = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c).to_string())?;
                    match (head.as_str(), items.len()) {
                        ("List.nil", 1) => break,
                        ("List.cons", 3) => {
                            s.push(char::from_u32(self.lit_char(items[1])?)?);
                            list = items[2];
                        }
                        _ => return None,
                    }
                }
                Some(self.str_expr(&s))
            }
            ("String.toList", 1) if self.simproc_on(ctx, "String.reduceToList") => {
                let s = self.lit_str(a[0])?;
                let chars: Vec<char> = s.chars().collect();
                Some(self.chars_expr(&chars))
            }
            ("String.push", 2) if self.simproc_on(ctx, "String.reducePush") => {
                let mut s = self.lit_str(a[0])?;
                s.push(char::from_u32(self.lit_char(a[1])?)?);
                Some(self.str_expr(&s))
            }
            ("String.singleton", 1) if self.simproc_on(ctx, "String.reduceSingleton") => {
                let c = char::from_u32(self.lit_char(a[0])?)?;
                Some(self.str_expr(&c.to_string()))
            }
            _ => None,
        }
    }

    /// The comparison `simproc`s of `Char` and `String` literals: `True` or `False` (`evalPropStep`, and for an
    /// equation of strings `evalEqPropStep`).
    pub(super) fn text_simproc(&mut self, ctx: &SimpCtx, e: Expr) -> R<Option<SRes>> {
        let (f, a) = {
            let (f, a) = self.m.st_ref().app_args(e);
            (f, a.to_vec())
        };
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let k = self.m.k().clone();
        let preds = [(k.lt_lt, "LT", 4), (k.le_le, "LE", 4), (k.gt_gt, "GT", 4), (k.ge_ge, "GE", 4), (k.eq, "Eq", 3), (k.ne, "Ne", 3)];
        let Some(&(_, op, arity)) = preds.iter().find(|(h, _, n)| *h == c && a.len() == *n) else { return Ok(None) };
        let ty = match self.m.st_ref().const_name(a[0]).map(|c| self.m.st_ref().names.display(c).to_string()).as_deref() {
            Some("Char") => "Char",
            Some("String") => "String",
            _ => return Ok(None),
        };
        if !self.simproc_on(ctx, &format!("{ty}.reduce{op}")) {
            return Ok(None);
        }
        let (x, y) = (a[arity - 2], a[arity - 1]);
        let ordering = if ty == "Char" {
            let (Some(x), Some(y)) = (self.lit_char(x), self.lit_char(y)) else { return Ok(None) };
            x.cmp(&y)
        } else {
            let (Some(x), Some(y)) = (self.lit_str(x), self.lit_str(y)) else { return Ok(None) };
            // The order of strings is that of their characters, which is that of their UTF-8 bytes.
            x.as_bytes().cmp(y.as_bytes())
        };
        use std::cmp::Ordering::{Equal, Greater, Less};
        let result = match op {
            "LT" => ordering == Less,
            "LE" => ordering != Greater,
            "GT" => ordering == Greater,
            "GE" => ordering != Less,
            "Eq" => ordering == Equal,
            _ => ordering != Equal,
        };
        if ty == "String" {
            // `evalEqPropStep` and `evalNePropStep`; the order is `evalPropStep`'s.
            if matches!(op, "Eq" | "Ne") {
                let string = self.mk_const_app("String", &[], &[]);
                let one = self.m.st().lv.succ(LevelStore::ZERO);
                let equal = ordering == Equal;
                let proof = if !equal {
                    let (x, y) = (self.lit_str(x).unwrap_or_default(), self.lit_str(y).unwrap_or_default());
                    self.string_ne_proof(&x, &y)
                } else {
                    let refl = self.mk_const_app("Eq.refl", &[one], &[string, x]);
                    if op == "Eq" {
                        refl
                    } else {
                        let eq = self.mk_const_app("Eq", &[one], &[string, x, x]);
                        self.mk_const_app("not_not_intro", &[], &[eq, refl])
                    }
                };
                let proof = self.mk_const_app(if result { "eq_true" } else { "eq_false" }, &[], &[e, proof]);
                let r = self.mk_const_app(if result { "True" } else { "False" }, &[], &[]);
                return Ok(Some(SRes::new(r, Some(proof))));
            }
        }
        self.eval_prop(e, result)
    }
}
