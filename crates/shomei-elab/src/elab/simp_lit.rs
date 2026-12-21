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
    fn lit_int(&self, e: Expr) -> Option<BigInt> {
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

    fn bool_expr(&mut self, b: bool) -> Expr {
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
        // Lean's `evalPropStep`: `eq_true_of_decide p inst rfl` or `eq_false_of_decide p inst rfl`.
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
