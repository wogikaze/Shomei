//! Lean's `Sym.Simp.evalGround` (`Sym/Simp/EvalGround`): one operation of a builtin type on literal arguments
//! evaluated, with an `Eq.refl` proof (predicates by Sym's `…_eq_true`/`…_eq_false` lemmas, a string disequality by
//! `mkStringLitNeProof`). The literals are read as `Sym.LitValues` reads them and written back as `ToExpr` writes them.
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::sym::simp::{SimpCx, SymRes};
use crate::expr::{BI, Expr};
use crate::level::Level;
use crate::meta::R;
use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::cmp::Ordering;

/// Lean's `EvalStepConfig.maxExponent`.
const MAX_EXPONENT: u64 = 255;

/// A builtin type `evalGround` dispatches on, as `match_expr` on the type sees it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ty {
    Nat,
    Int,
    Rat,
    Fin,
    BitVec,
    UInt(u32),
    SInt(u32),
    Bool,
    Char,
    String,
}

impl Ty {
    fn name(self) -> &'static str {
        match self {
            Ty::Nat => "Nat",
            Ty::Int => "Int",
            Ty::Rat => "Rat",
            Ty::Fin => "Fin",
            Ty::BitVec => "BitVec",
            Ty::UInt(8) => "UInt8",
            Ty::UInt(16) => "UInt16",
            Ty::UInt(32) => "UInt32",
            Ty::UInt(_) => "UInt64",
            Ty::SInt(8) => "Int8",
            Ty::SInt(16) => "Int16",
            Ty::SInt(32) => "Int32",
            Ty::SInt(_) => "Int64",
            Ty::Bool => "Bool",
            Ty::Char => "Char",
            Ty::String => "String",
        }
    }
}

/// A literal value of a builtin type (`Sym.getXValue?`).
#[derive(Clone, PartialEq)]
enum Val {
    Nat(BigUint),
    Int(BigInt),
    /// Numerator and denominator: positive, coprime with the numerator.
    Rat(BigInt, BigUint),
    /// `Fin n`: `n` and the value, below `n`.
    Fin(BigUint, BigUint),
    /// `BitVec w`: the width and the value, below `2^w`.
    BitVec(u32, BigUint),
    /// `UIntN`: `N` and the value, below `2^N`.
    UInt(u32, BigUint),
    /// `IntN`: `N` and the value, in `[-2^(N-1), 2^(N-1))`.
    SInt(u32, BigInt),
    Bool(bool),
    Char(u32),
    Str(String),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    And,
    Or,
    Xor,
}

fn pow2(w: u32) -> BigUint {
    BigUint::one() << w
}

/// `v` modulo `2^w`, as a value of `BitVec w`.
fn wrap(v: &BigInt, w: u32) -> BigUint {
    v.mod_floor(&BigInt::from(pow2(w))).to_biguint().expect("a nonnegative remainder")
}

/// `BitVec.toInt`.
fn to_int(w: u32, v: &BigUint) -> BigInt {
    if v * 2u32 < pow2(w) { BigInt::from(v.clone()) } else { BigInt::from(v.clone()) - BigInt::from(pow2(w)) }
}

/// `IntN.ofInt`: `v` wrapped to `N` bits.
fn sint(bits: u32, v: &BigInt) -> BigInt {
    to_int(bits, &wrap(v, bits))
}

fn msb(w: u32, v: &BigUint) -> bool {
    w > 0 && v.bit(u64::from(w - 1))
}

fn bv_neg(w: u32, v: &BigUint) -> BigUint {
    wrap(&-BigInt::from(v.clone()), w)
}

fn bv_udiv(a: &BigUint, b: &BigUint) -> BigUint {
    if b.is_zero() { BigUint::zero() } else { a / b }
}

fn bv_umod(a: &BigUint, b: &BigUint) -> BigUint {
    if b.is_zero() { a.clone() } else { a % b }
}

/// `BitVec.sdiv`.
fn bv_sdiv(w: u32, a: &BigUint, b: &BigUint) -> BigUint {
    match (msb(w, a), msb(w, b)) {
        (false, false) => bv_udiv(a, b),
        (false, true) => bv_neg(w, &bv_udiv(a, &bv_neg(w, b))),
        (true, false) => bv_neg(w, &bv_udiv(&bv_neg(w, a), b)),
        (true, true) => bv_udiv(&bv_neg(w, a), &bv_neg(w, b)),
    }
}

/// `BitVec.srem`.
fn bv_srem(w: u32, a: &BigUint, b: &BigUint) -> BigUint {
    match (msb(w, a), msb(w, b)) {
        (false, false) => bv_umod(a, b),
        (false, true) => bv_umod(a, &bv_neg(w, b)),
        (true, false) => bv_neg(w, &bv_umod(&bv_neg(w, a), b)),
        (true, true) => bv_neg(w, &bv_umod(&bv_neg(w, a), &bv_neg(w, b))),
    }
}

/// `BitVec.smod`.
fn bv_smod(w: u32, a: &BigUint, b: &BigUint) -> BigUint {
    let m = pow2(w);
    match (msb(w, a), msb(w, b)) {
        (false, false) => bv_umod(a, b),
        (false, true) => {
            let u = bv_umod(a, &bv_neg(w, b));
            if u.is_zero() { u } else { (u + b) % &m }
        }
        (true, false) => {
            let u = bv_umod(&bv_neg(w, a), b);
            if u.is_zero() { u } else { wrap(&(BigInt::from(b.clone()) - BigInt::from(u)), w) }
        }
        (true, true) => bv_neg(w, &bv_umod(&bv_neg(w, a), &bv_neg(w, b))),
    }
}

/// `BitVec.smtUDiv`.
fn bv_smt_udiv(w: u32, a: &BigUint, b: &BigUint) -> BigUint {
    if b.is_zero() { pow2(w) - 1u32 } else { a / b }
}

/// `BitVec.smtSDiv`.
fn bv_smt_sdiv(w: u32, a: &BigUint, b: &BigUint) -> BigUint {
    match (msb(w, a), msb(w, b)) {
        (false, false) => bv_smt_udiv(w, a, b),
        (false, true) => bv_neg(w, &bv_smt_udiv(w, a, &bv_neg(w, b))),
        (true, false) => bv_neg(w, &bv_smt_udiv(w, &bv_neg(w, a), b)),
        (true, true) => bv_smt_udiv(w, &bv_neg(w, a), &bv_neg(w, b)),
    }
}

/// `x <<< k` in `BitVec w`.
fn bv_shl(w: u32, a: &BigUint, k: &BigUint) -> BigUint {
    match k.to_u32() {
        Some(k) if k < w => (a << k) % pow2(w),
        _ => BigUint::zero(),
    }
}

/// `x >>> k` (logical).
fn bv_lshr(a: &BigUint, k: &BigUint) -> BigUint {
    match k.to_u64() {
        Some(k) => a >> k,
        None => BigUint::zero(),
    }
}

/// `BitVec.sshiftRight` (arithmetic).
fn bv_ashr(w: u32, a: &BigUint, k: &BigUint) -> BigUint {
    let k = k.to_u32().unwrap_or(u32::MAX).min(w);
    wrap(&(to_int(w, a) >> k), w)
}

/// `BitVec.rotateLeft` (`left`) or `BitVec.rotateRight` by `n`.
fn bv_rotate(w: u32, left: bool, a: &BigUint, n: &BigUint) -> BigUint {
    if w == 0 {
        return a.clone();
    }
    let r = (n % w).to_u32().expect("a remainder below the width");
    let r = if left { r } else { (w - r) % w };
    ((a << r) | (a >> (w - r))) % pow2(w)
}

/// `BitVec.clz`.
fn bv_clz(w: u32, a: &BigUint) -> BigUint {
    if a.is_zero() {
        return BigUint::from(w) % pow2(w);
    }
    let top = a.bits() - 1;
    BigUint::from(u64::from(w) - 1 - top) % pow2(w)
}

/// The `Nat` value of `BitVec.getLsbD a i`.
fn bv_bit(a: &BigUint, i: &BigUint) -> bool {
    i.to_u64().is_some_and(|i| a.bit(i))
}

/// `Rat` normalized: `n / d` with `d = 0` giving `0`.
fn rat(n: BigInt, d: BigUint) -> Val {
    if d.is_zero() {
        return Val::Rat(BigInt::zero(), BigUint::one());
    }
    let g = n.magnitude().gcd(&d);
    let (n, d) = if g.is_zero() { (n, d) } else { (n / BigInt::from(g.clone()), d / g) };
    Val::Rat(n, d)
}

/// `Rat.inv`.
fn rat_inv(n: &BigInt, d: &BigUint) -> Val {
    match n.sign() {
        Sign::Minus => Val::Rat(-BigInt::from(d.clone()), n.magnitude().clone()),
        Sign::Plus => Val::Rat(BigInt::from(d.clone()), n.magnitude().clone()),
        Sign::NoSign => Val::Rat(n.clone(), d.clone()),
    }
}

fn rat_cmp(a: (&BigInt, &BigUint), b: (&BigInt, &BigUint)) -> Ordering {
    (a.0 * BigInt::from(b.1.clone())).cmp(&(b.0 * BigInt::from(a.1.clone())))
}

/// Lean's `Int.ediv`: Euclidean division (the remainder is nonnegative), `0` for a zero divisor.
fn int_ediv(x: &BigInt, y: &BigInt) -> BigInt {
    if y.is_zero() {
        return BigInt::zero();
    }
    (x - int_emod(x, y)) / y
}

/// Lean's `Int.emod`: the nonnegative remainder of Euclidean division, `x` for a zero divisor.
fn int_emod(x: &BigInt, y: &BigInt) -> BigInt {
    if y.is_zero() {
        return x.clone();
    }
    x.mod_floor(&y.abs())
}

/// The operation `op` on two values of one type (`declare_eval_bin`, `evalDiv`, `evalMod`, the bitwise ones); `None`
/// when the type does not have it or the values' `Fin`/`BitVec` types differ.
fn bin(op: Op, a: &Val, b: &Val) -> Option<Val> {
    Some(match (a, b) {
        (Val::Nat(x), Val::Nat(y)) => Val::Nat(match op {
            Op::Add => x + y,
            Op::Sub => if x >= y { x - y } else { BigUint::zero() },
            Op::Mul => x * y,
            Op::Div => bv_udiv(x, y),
            Op::Mod => bv_umod(x, y),
            Op::And => x & y,
            Op::Or => x | y,
            Op::Xor => x ^ y,
        }),
        (Val::Int(x), Val::Int(y)) => Val::Int(match op {
            Op::Add => x + y,
            Op::Sub => x - y,
            Op::Mul => x * y,
            Op::Div => int_ediv(x, y),
            Op::Mod => int_emod(x, y),
            _ => return None,
        }),
        (Val::Rat(xn, xd), Val::Rat(yn, yd)) => match op {
            Op::Add => rat(xn * BigInt::from(yd.clone()) + yn * BigInt::from(xd.clone()), xd * yd),
            Op::Sub => rat(xn * BigInt::from(yd.clone()) - yn * BigInt::from(xd.clone()), xd * yd),
            Op::Mul => rat(xn * yn, xd * yd),
            Op::Div => {
                let Val::Rat(in_, id) = rat_inv(yn, yd) else { unreachable!() };
                rat(xn * in_, xd * id)
            }
            _ => return None,
        },
        (Val::Fin(n, x), Val::Fin(m, y)) if n == m => Val::Fin(n.clone(), match op {
            Op::Add => (x + y) % n,
            Op::Sub => (x + (n - y)) % n,
            Op::Mul => (x * y) % n,
            Op::Div => bv_udiv(x, y),
            Op::Mod => bv_umod(x, y),
            Op::And => (x & y) % n,
            Op::Or => (x | y) % n,
            Op::Xor => (x ^ y) % n,
        }),
        (Val::BitVec(w, x), Val::BitVec(v, y)) if w == v => Val::BitVec(*w, bv_bin(*w, op, x, y)),
        (Val::UInt(w, x), Val::UInt(v, y)) if w == v => Val::UInt(*w, bv_bin(*w, op, x, y)),
        (Val::SInt(w, x), Val::SInt(v, y)) if w == v => {
            let (bx, by) = (wrap(x, *w), wrap(y, *w));
            let r = match op {
                Op::Div => bv_sdiv(*w, &bx, &by),
                Op::Mod => bv_srem(*w, &bx, &by),
                _ => bv_bin(*w, op, &bx, &by),
            };
            Val::SInt(*w, to_int(*w, &r))
        }
        _ => return None,
    })
}

/// `op` on `BitVec w` values (division and remainder unsigned).
fn bv_bin(w: u32, op: Op, x: &BigUint, y: &BigUint) -> BigUint {
    let m = pow2(w);
    match op {
        Op::Add => (x + y) % m,
        Op::Sub => (x + (&m - y)) % m,
        Op::Mul => (x * y) % m,
        Op::Div => bv_udiv(x, y),
        Op::Mod => bv_umod(x, y),
        Op::And => x & y,
        Op::Or => x | y,
        Op::Xor => x ^ y,
    }
}

/// The order of two values of one type, `None` when they are not comparable (different `Fin`/`BitVec` types).
fn compare(a: &Val, b: &Val) -> Option<Ordering> {
    Some(match (a, b) {
        (Val::Nat(x), Val::Nat(y)) => x.cmp(y),
        (Val::Int(x), Val::Int(y)) => x.cmp(y),
        (Val::Rat(xn, xd), Val::Rat(yn, yd)) => rat_cmp((xn, xd), (yn, yd)),
        (Val::Fin(n, x), Val::Fin(m, y)) if n == m => x.cmp(y),
        (Val::BitVec(w, x), Val::BitVec(v, y)) if w == v => x.cmp(y),
        (Val::UInt(w, x), Val::UInt(v, y)) if w == v => x.cmp(y),
        (Val::SInt(w, x), Val::SInt(v, y)) if w == v => x.cmp(y),
        (Val::Bool(x), Val::Bool(y)) => x.cmp(y),
        (Val::Char(x), Val::Char(y)) => x.cmp(y),
        // `String.lt` is the lexicographic order of the characters, which UTF-8's byte order preserves.
        (Val::Str(x), Val::Str(y)) => x.as_bytes().cmp(y.as_bytes()),
        _ => return None,
    })
}

impl<C: Core> Elab<C> {
    fn cnst0(&mut self, n: &str) -> Expr {
        let c = self.m.n(n);
        self.m.st().cnst(c, &[])
    }

    /// The builtin type `α` names, as `match_expr` on it sees it.
    fn ground_type(&mut self, alpha: Expr) -> Option<Ty> {
        let a = self.sym_cleanup_annotations(alpha);
        let (f, args) = self.m.st_ref().app_args(a);
        let c = self.m.st_ref().const_name(f)?;
        let n = self.m.st_ref().names.display(c);
        let (ty, arity) = match n.as_str() {
            "Nat" => (Ty::Nat, 0),
            "Int" => (Ty::Int, 0),
            "Rat" => (Ty::Rat, 0),
            "Fin" => (Ty::Fin, 1),
            "BitVec" => (Ty::BitVec, 1),
            "UInt8" => (Ty::UInt(8), 0),
            "UInt16" => (Ty::UInt(16), 0),
            "UInt32" => (Ty::UInt(32), 0),
            "UInt64" => (Ty::UInt(64), 0),
            "Int8" => (Ty::SInt(8), 0),
            "Int16" => (Ty::SInt(16), 0),
            "Int32" => (Ty::SInt(32), 0),
            "Int64" => (Ty::SInt(64), 0),
            "Bool" => (Ty::Bool, 0),
            "Char" => (Ty::Char, 0),
            "String" => (Ty::String, 0),
            _ => return None,
        };
        (args.len() == arity).then_some(ty)
    }

    /// The argument of `Fin n` or `BitVec n`.
    fn ground_type_arg(&mut self, alpha: Expr) -> Expr {
        let a = self.sym_cleanup_annotations(alpha);
        self.m.st_ref().app_args(a).1[0]
    }

    /// `getRatValue?`: an integer or `n / d` with `n` an integer and `d` a natural number.
    fn sym_rat_value(&mut self, cx: &SimpCx<'_, C>, e: Expr) -> Option<Val> {
        let hdiv = cx.sym.ns.hdiv;
        if let Some(args) = self.match_app(e, hdiv, 6) {
            let n = self.sym_int_value(cx.sym, args[4])?;
            let d = self.sym_nat_value(cx.sym, args[5])?;
            return Some(rat(n, d));
        }
        let n = self.sym_int_value(cx.sym, e)?;
        Some(Val::Rat(n, BigUint::one()))
    }

    /// The value of the literal `e` of type `ty`.
    fn read(&mut self, cx: &SimpCx<'_, C>, ty: Ty, e: Expr) -> Option<Val> {
        match ty {
            Ty::Nat => self.sym_nat_value(cx.sym, e).map(Val::Nat),
            Ty::Int => self.sym_int_value(cx.sym, e).map(Val::Int),
            Ty::Rat => self.sym_rat_value(cx, e),
            Ty::Fin => self.sym_fin_value(cx.sym, e).map(|(n, v)| Val::Fin(n, v)),
            Ty::BitVec => {
                let (w, v) = self.sym_bitvec_value(cx.sym, e)?;
                Some(Val::BitVec(w.to_u32()?, v))
            }
            Ty::UInt(w) => self.sym_nat_value(cx.sym, e).map(|v| Val::UInt(w, v % pow2(w))),
            Ty::SInt(w) => self.sym_int_value(cx.sym, e).map(|v| Val::SInt(w, sint(w, &v))),
            Ty::Bool => self.sym_bool_value(cx.sym, e).map(Val::Bool),
            Ty::Char => self.sym_char_value(cx.sym, e).map(Val::Char),
            Ty::String => self.sym_string_value(e).map(Val::Str),
        }
    }

    fn read_bitvec(&mut self, cx: &SimpCx<'_, C>, e: Expr) -> Option<(u32, BigUint)> {
        let (w, v) = self.sym_bitvec_value(cx.sym, e)?;
        Some((w.to_u32()?, v))
    }

    /// `OfNat.ofNat.{0} τ r inst`.
    fn of_nat_expr(&mut self, ty: Expr, raw: Expr, inst: Expr) -> Expr {
        let of_nat = self.m.n("OfNat.ofNat");
        let f = self.m.st().cnst(of_nat, &[Level(0)]);
        self.m.st().apps(f, &[ty, raw, inst])
    }

    /// The numeral `x` of the type `ty`, `BitVec w`.
    fn bitvec_numeral(&mut self, ty: Expr, w: Expr, x: BigUint) -> Expr {
        let r = self.mk_raw_nat(x);
        let inst = self.cnst0("BitVec.instOfNat");
        let inst = self.m.st().apps(inst, &[w, r]);
        self.of_nat_expr(ty, r, inst)
    }

    /// `Neg.neg.{0} τ inst e`.
    fn neg_expr(&mut self, ty: Expr, inst: &str, e: Expr) -> Expr {
        let neg = self.m.n("Neg.neg");
        let neg = self.m.st().cnst(neg, &[Level(0)]);
        let inst = self.cnst0(inst);
        self.m.st().apps(neg, &[ty, inst, e])
    }

    /// `toExpr` of an integer of a type whose `ToExpr` writes `n` as `OfNat.ofNat τ n (instOfNat n)` and a negative
    /// value as its negation (`Int`, `Rat`, `IntN`).
    fn signed_expr(&mut self, ty: &str, of_nat: &str, neg: &str, v: &BigInt) -> Expr {
        let t = self.cnst0(ty);
        let mk = |me: &mut Self, n: BigUint| {
            let r = me.mk_raw_nat(n);
            let inst = me.cnst0(of_nat);
            let inst = me.m.st().app(inst, r);
            me.of_nat_expr(t, r, inst)
        };
        if v.sign() != Sign::Minus {
            return mk(self, v.magnitude().clone());
        }
        let n = mk(self, v.magnitude().clone());
        self.neg_expr(t, neg, n)
    }

    /// `toExpr` of an `Int` (Lean's `ToExpr Int`).
    fn int_to_expr(&mut self, v: &BigInt) -> Expr {
        self.signed_expr("Int", "instOfNat", "Int.instNegInt", v)
    }

    /// `toTypeExpr` of `Fin n` or `BitVec w`: the type applied to `toExpr n`.
    fn indexed_type(&mut self, ty: &str, n: BigUint) -> Expr {
        let t = self.cnst0(ty);
        let n = self.sym_mk_nat_lit(n);
        self.m.st().app(t, n)
    }

    /// `toExpr v`.
    fn val_to_expr(&mut self, cx: &SimpCx<'_, C>, v: &Val) -> Expr {
        match v {
            Val::Nat(n) => self.sym_mk_nat_lit(n.clone()),
            Val::Int(i) => self.int_to_expr(i),
            Val::Rat(n, d) => {
                let num = self.signed_expr("Rat", "Rat.instOfNat", "Rat.instNeg", n);
                if d.is_one() {
                    return num;
                }
                let den = self.signed_expr("Rat", "Rat.instOfNat", "Rat.instNeg", &BigInt::from(d.clone()));
                let rat = self.cnst0("Rat");
                let hdiv = self.m.n("HDiv.hDiv");
                let hdiv = self.m.st().cnst(hdiv, &[Level(0), Level(0), Level(0)]);
                let inst_hdiv = self.m.n("instHDiv");
                let inst_hdiv = self.m.st().cnst(inst_hdiv, &[Level(0)]);
                let div = self.cnst0("Rat.instDiv");
                let inst = self.m.st().apps(inst_hdiv, &[rat, div]);
                self.m.st().apps(hdiv, &[rat, rat, rat, inst, num, den])
            }
            Val::Fin(n, x) => {
                let ty = self.indexed_type("Fin", n.clone());
                let r = self.mk_raw_nat(x.clone());
                let nl = self.sym_mk_nat_lit(n.clone());
                let pred = self.sym_mk_nat_lit(n - 1u32);
                let ne_zero = self.cnst0("Nat.instNeZeroSucc");
                let ne_zero = self.m.st().app(ne_zero, pred);
                let inst = self.cnst0("Fin.instOfNat");
                let inst = self.m.st().apps(inst, &[nl, ne_zero, r]);
                self.of_nat_expr(ty, r, inst)
            }
            Val::BitVec(w, x) if !cx.cfg.bit_vec_of_nat => {
                let ty = self.indexed_type("BitVec", BigUint::from(*w));
                let w = self.sym_mk_nat_lit(BigUint::from(*w));
                self.bitvec_numeral(ty, w, x.clone())
            }
            Val::BitVec(w, x) => {
                let of_nat = self.cnst0("BitVec.ofNat");
                let w = self.sym_mk_nat_lit(BigUint::from(*w));
                let x = self.sym_mk_nat_lit(x.clone());
                self.m.st().apps(of_nat, &[w, x])
            }
            Val::UInt(w, x) => {
                let name = Ty::UInt(*w).name();
                let t = self.cnst0(name);
                let r = self.mk_raw_nat(x.clone());
                let inst = self.cnst0(&format!("{name}.instOfNat"));
                let inst = self.m.st().app(inst, r);
                self.of_nat_expr(t, r, inst)
            }
            Val::SInt(w, x) => {
                let name = Ty::SInt(*w).name();
                self.signed_expr(name, &format!("{name}.instOfNat"), &format!("{name}.instNeg"), x)
            }
            Val::Bool(b) => if *b { cx.sym.shared.btrue } else { cx.sym.shared.bfalse },
            Val::Char(c) => {
                let of_nat = self.cnst0("Char.ofNat");
                let r = self.mk_raw_nat(BigUint::from(*c));
                self.m.st().app(of_nat, r)
            }
            Val::Str(text) => self.mk_str_lit(text),
        }
    }

    /// `toTypeExpr` of the type of `v` (a `Fin`'s and a `BitVec`'s with the literal index).
    fn val_type(&mut self, v: &Val) -> Expr {
        match v {
            Val::Fin(n, _) => self.indexed_type("Fin", n.clone()),
            Val::BitVec(w, _) => self.indexed_type("BitVec", BigUint::from(*w)),
            Val::Nat(_) => self.cnst0("Nat"),
            Val::Int(_) => self.cnst0("Int"),
            Val::Rat(..) => self.cnst0("Rat"),
            Val::UInt(w, _) => self.cnst0(Ty::UInt(*w).name()),
            Val::SInt(w, _) => self.cnst0(Ty::SInt(*w).name()),
            Val::Bool(_) => self.cnst0("Bool"),
            Val::Char(_) => self.cnst0("Char"),
            Val::Str(_) => self.cnst0("String"),
        }
    }

    /// `.step e (Eq.refl.{1} τ e) (done := true)` with `e` shared.
    fn ground_step(&mut self, cx: &mut SimpCx<'_, C>, ty: Expr, e: Expr) -> R<SymRes> {
        let e = self.sym_share_inc(cx.sym, e)?;
        let one = self.m.st().lv.one();
        let er = self.m.st().cnst(cx.sym.ns.eq_refl, &[one]);
        let h = self.m.st().apps(er, &[ty, e]);
        Ok(SymRes::Step { e, proof: h, done: true, cd: false })
    }

    /// The value `v` as a step, proved by `Eq.refl` at `ty` (`ToExpr.toTypeExpr` when none is given).
    fn ground_val(&mut self, cx: &mut SimpCx<'_, C>, ty: Option<Expr>, v: &Val) -> R<SymRes> {
        let e = self.val_to_expr(cx, v);
        let ty = match ty {
            Some(t) => t,
            None => self.val_type(v),
        };
        self.ground_step(cx, ty, e)
    }

    /// The `BitVec` value `v` as a step, proved by `mkRflBitVec` (the width as a literal).
    fn ground_bitvec(&mut self, cx: &mut SimpCx<'_, C>, w: u32, v: BigUint) -> R<SymRes> {
        self.ground_val(cx, None, &Val::BitVec(w, v))
    }

    /// Lean's `eagerReflBoolTrue`/`eagerReflBoolFalse`.
    fn eager_refl_bool(&mut self, cx: &SimpCx<'_, C>, b: bool) -> Expr {
        let bv = if b { cx.sym.shared.btrue } else { cx.sym.shared.bfalse };
        let bool_t = self.cnst0("Bool");
        let one = self.m.st().lv.one();
        let eq = self.m.st().cnst(cx.sym.ns.eq, &[one]);
        let eq = self.m.st().apps(eq, &[bool_t, bv, bv]);
        let er = self.m.st().cnst(cx.sym.ns.eq_refl, &[one]);
        let refl = self.m.st().apps(er, &[bool_t, bv]);
        let ea = self.m.n("eagerReduce");
        let ea = self.m.st().cnst(ea, &[Level(0)]);
        self.m.st().apps(ea, &[eq, refl])
    }

    /// A `Bool` result, proved by `eagerReflBool…`.
    fn ground_bool(&mut self, cx: &mut SimpCx<'_, C>, r: bool) -> R<SymRes> {
        let e = if r { cx.sym.shared.btrue } else { cx.sym.shared.bfalse };
        let e = self.sym_share_inc(cx.sym, e)?;
        let h = self.eager_refl_bool(cx, r);
        Ok(SymRes::Step { e, proof: h, done: true, cd: false })
    }

    /// A unary operation on a literal of `α` (`evalUnary…`), the proof at `α`.
    fn ground_unary(&mut self, cx: &mut SimpCx<'_, C>, alpha: Expr, a: Expr, f: impl FnOnce(&Val) -> Option<Val>) -> R<SymRes> {
        let Some(ty) = self.ground_type(alpha) else { return Ok(SymRes::RFL) };
        let Some(x) = self.read(cx, ty, a) else { return Ok(SymRes::RFL) };
        let Some(r) = f(&x) else { return Ok(SymRes::RFL) };
        let t = match ty {
            Ty::Fin | Ty::BitVec => Some(alpha),
            _ => None,
        };
        self.ground_val(cx, t, &r)
    }

    /// A binary operation of `α` on literals.
    fn ground_bin(&mut self, cx: &mut SimpCx<'_, C>, op: Op, alpha: Expr, a: Expr, b: Expr) -> R<SymRes> {
        let Some(ty) = self.ground_type(alpha) else { return Ok(SymRes::RFL) };
        let allowed = match op {
            Op::Add | Op::Sub | Op::Mul | Op::Div => !matches!(ty, Ty::Bool | Ty::Char | Ty::String),
            Op::Mod => !matches!(ty, Ty::Rat | Ty::Bool | Ty::Char | Ty::String),
            Op::And | Op::Or | Op::Xor => matches!(ty, Ty::Nat | Ty::Fin | Ty::BitVec | Ty::UInt(_) | Ty::SInt(_)),
        };
        if !allowed {
            return Ok(SymRes::RFL);
        }
        let (Some(x), Some(y)) = (self.read(cx, ty, a), self.read(cx, ty, b)) else { return Ok(SymRes::RFL) };
        let Some(r) = bin(op, &x, &y) else { return Ok(SymRes::RFL) };
        let t = match ty {
            Ty::Fin | Ty::BitVec => Some(alpha),
            _ => None,
        };
        self.ground_val(cx, t, &r)
    }

    /// Lean's `evalPow`.
    fn ground_pow(&mut self, cx: &mut SimpCx<'_, C>, alpha: Expr, beta: Expr, a: Expr, b: Expr) -> R<SymRes> {
        let (Some(ta), Some(tb)) = (self.ground_type(alpha), self.ground_type(beta)) else { return Ok(SymRes::RFL) };
        let k = match tb {
            Ty::Nat if matches!(ta, Ty::Nat | Ty::Int | Ty::Rat | Ty::UInt(_) | Ty::SInt(_)) => {
                let Some(k) = self.sym_nat_value(cx.sym, b) else { return Ok(SymRes::RFL) };
                BigInt::from(k)
            }
            Ty::Int if ta == Ty::Rat => {
                let Some(k) = self.sym_int_value(cx.sym, b) else { return Ok(SymRes::RFL) };
                k
            }
            _ => return Ok(SymRes::RFL),
        };
        let Some(x) = self.read(cx, ta, a) else { return Ok(SymRes::RFL) };
        if k.magnitude() > &BigUint::from(MAX_EXPONENT) {
            return Ok(SymRes::RFL);
        }
        let n = k.magnitude().to_usize().expect("an exponent at most 255");
        let r = match &x {
            Val::Nat(x) => Val::Nat(num_traits::pow(x.clone(), n)),
            Val::Int(x) => Val::Int(num_traits::pow(x.clone(), n)),
            Val::Rat(xn, xd) => {
                let p = Val::Rat(num_traits::pow(xn.clone(), n), num_traits::pow(xd.clone(), n));
                match (k.sign(), &p) {
                    (Sign::Minus, Val::Rat(pn, pd)) => rat_inv(pn, pd),
                    _ => p,
                }
            }
            Val::UInt(w, x) => Val::UInt(*w, x.modpow(&BigUint::from(n), &pow2(*w))),
            Val::SInt(w, x) => Val::SInt(*w, sint(*w, &num_traits::pow(x.clone(), n))),
            _ => return Ok(SymRes::RFL),
        };
        self.ground_val(cx, None, &r)
    }

    /// Lean's `evalShift`.
    fn ground_shift(&mut self, cx: &mut SimpCx<'_, C>, left: bool, alpha: Expr, beta: Expr, a: Expr, b: Expr) -> R<SymRes> {
        let (Some(ta), Some(tb)) = (self.ground_type(alpha), self.ground_type(beta)) else { return Ok(SymRes::RFL) };
        if alpha == beta {
            let (Some(x), Some(y)) = (self.read(cx, ta, a), self.read(cx, ta, b)) else { return Ok(SymRes::RFL) };
            let r = match (&x, &y) {
                (Val::Nat(x), Val::Nat(y)) => {
                    let Some(k) = y.to_usize() else { return Ok(SymRes::RFL) };
                    Val::Nat(if left { x << k } else { x >> k })
                }
                (Val::Fin(n, x), Val::Fin(m, y)) if n == m => {
                    let Some(k) = y.to_usize() else { return Ok(SymRes::RFL) };
                    Val::Fin(n.clone(), if left { (x << k) % n } else { (x >> k) % n })
                }
                (Val::BitVec(w, x), Val::BitVec(v, y)) if w == v => {
                    Val::BitVec(*w, if left { bv_shl(*w, x, y) } else { bv_lshr(x, y) })
                }
                (Val::UInt(w, x), Val::UInt(v, y)) if w == v => {
                    let k = y % *w;
                    Val::UInt(*w, if left { bv_shl(*w, x, &k) } else { bv_lshr(x, &k) })
                }
                (Val::SInt(w, x), Val::SInt(v, y)) if w == v => {
                    // `b.toBitVec.smod N`: the amount modulo `N`, nonnegative.
                    let k = y.mod_floor(&BigInt::from(*w)).to_biguint().expect("a nonnegative remainder");
                    let bx = wrap(x, *w);
                    let r = if left { bv_shl(*w, &bx, &k) } else { bv_ashr(*w, &bx, &k) };
                    Val::SInt(*w, to_int(*w, &r))
                }
                _ => return Ok(SymRes::RFL),
            };
            let t = match ta {
                Ty::Fin | Ty::BitVec => Some(alpha),
                _ => None,
            };
            return self.ground_val(cx, t, &r);
        }
        match (tb, ta) {
            (Ty::Nat, Ty::Int) => {
                let (Some(x), Some(y)) = (self.sym_int_value(cx.sym, a), self.sym_nat_value(cx.sym, b)) else { return Ok(SymRes::RFL) };
                let Some(k) = y.to_usize() else { return Ok(SymRes::RFL) };
                let r = Val::Int(if left { x << k } else { x >> k });
                self.ground_val(cx, Some(alpha), &r)
            }
            (Ty::Nat, Ty::BitVec) => {
                let (Some((w, x)), Some(y)) = (self.read_bitvec(cx, a), self.sym_nat_value(cx.sym, b)) else { return Ok(SymRes::RFL) };
                let r = Val::BitVec(w, if left { bv_shl(w, &x, &y) } else { bv_lshr(&x, &y) });
                self.ground_val(cx, Some(alpha), &r)
            }
            (Ty::BitVec, Ty::BitVec) => {
                let (Some((w, x)), Some((_, y))) = (self.read_bitvec(cx, a), self.read_bitvec(cx, b)) else { return Ok(SymRes::RFL) };
                let r = Val::BitVec(w, if left { bv_shl(w, &x, &y) } else { bv_lshr(&x, &y) });
                self.ground_val(cx, Some(alpha), &r)
            }
            _ => Ok(SymRes::RFL),
        }
    }

    /// The result of a predicate by Sym's lemma `Lean.Sym.τ.name_eq_true`/`…_eq_false` (applied to the type index
    /// `n` first for `Fin` and `BitVec`).
    fn ground_pred_result(&mut self, cx: &mut SimpCx<'_, C>, ty: Ty, lemma: &str, n: Option<Expr>, a: Expr, b: Expr, r: bool) -> R<SymRes> {
        let thm = format!("Lean.Sym.{}.{lemma}_eq_{}", ty.name(), if r { "true" } else { "false" });
        let thm = self.cnst0(&thm);
        let refl = self.eager_refl_bool(cx, r);
        let h = match n {
            Some(n) => self.m.st().apps(thm, &[n, a, b, refl]),
            None => self.m.st().apps(thm, &[a, b, refl]),
        };
        let e = if r { cx.sym.shared.true_ } else { cx.sym.shared.false_ };
        Ok(SymRes::Step { e, proof: h, done: true, cd: false })
    }

    /// Lean's `evalLT`, `evalLE`, `evalEq` (other than for the same term) and `evalDvd`.
    fn ground_pred(&mut self, cx: &mut SimpCx<'_, C>, lemma: &str, alpha: Expr, a: Expr, b: Expr) -> R<SymRes> {
        let Some(ty) = self.ground_type(alpha) else { return Ok(SymRes::RFL) };
        let supported = match lemma {
            "lt" | "le" => !matches!(ty, Ty::Bool),
            "eq" => true,
            _ => matches!(ty, Ty::Nat | Ty::Int),
        };
        if !supported {
            return Ok(SymRes::RFL);
        }
        if ty == Ty::String && lemma == "eq" {
            return self.ground_string_eq(cx, a, b);
        }
        let (Some(x), Some(y)) = (self.read(cx, ty, a), self.read(cx, ty, b)) else { return Ok(SymRes::RFL) };
        let r = if lemma == "dvd" {
            match (&x, &y) {
                (Val::Nat(x), Val::Nat(y)) => if x.is_zero() { y.is_zero() } else { (y % x).is_zero() },
                (Val::Int(x), Val::Int(y)) => if x.is_zero() { y.is_zero() } else { (y % x).is_zero() },
                _ => return Ok(SymRes::RFL),
            }
        } else {
            let Some(o) = compare(&x, &y) else { return Ok(SymRes::RFL) };
            match lemma {
                "lt" => o == Ordering::Less,
                "le" => o != Ordering::Greater,
                _ => o == Ordering::Equal,
            }
        };
        let n = matches!(ty, Ty::Fin | Ty::BitVec).then(|| self.ground_type_arg(alpha));
        self.ground_pred_result(cx, ty, lemma, n, a, b, r)
    }

    /// Lean's `evalStringEq`.
    fn ground_string_eq(&mut self, cx: &mut SimpCx<'_, C>, a: Expr, b: Expr) -> R<SymRes> {
        let (Some(x), Some(y)) = (self.sym_string_value(a), self.sym_string_value(b)) else { return Ok(SymRes::RFL) };
        let st = self.cnst0("String");
        let one = self.m.st().lv.one();
        if x == y {
            let es = self.m.n("eq_self");
            let es = self.m.st().cnst(es, &[one]);
            let h = self.m.st().apps(es, &[st, a]);
            return Ok(SymRes::Step { e: cx.sym.shared.true_, proof: h, done: true, cd: false });
        }
        let ne = self.string_lit_ne_proof(cx, &x, &y);
        let eq = self.m.st().cnst(cx.sym.ns.eq, &[one]);
        let eq = self.m.st().apps(eq, &[st, a, b]);
        let eq_false = self.cnst0("eq_false");
        let h = self.m.st().apps(eq_false, &[eq, ne]);
        Ok(SymRes::Step { e: cx.sym.shared.false_, proof: h, done: true, cd: false })
    }

    /// `toExpr` of a `List Char`.
    fn char_list_expr(&mut self, cx: &SimpCx<'_, C>, cs: &[char]) -> Expr {
        let ch = self.cnst0("Char");
        let nil = self.m.n("List.nil");
        let nil = self.m.st().cnst(nil, &[Level(0)]);
        let cons = self.m.n("List.cons");
        let cons = self.m.st().cnst(cons, &[Level(0)]);
        let mut l = self.m.st().app(nil, ch);
        for &c in cs.iter().rev() {
            let c = self.val_to_expr(cx, &Val::Char(c as u32));
            l = self.m.st().apps(cons, &[ch, c, l]);
        }
        l
    }

    /// Lean's `mkStringLitNeProof s₁ s₂`: a proof of `String.ofList l₁ ≠ String.ofList l₂` for distinct strings.
    fn string_lit_ne_proof(&mut self, cx: &SimpCx<'_, C>, s1: &str, s2: &str) -> Expr {
        let l1: Vec<char> = s1.chars().collect();
        let l2: Vec<char> = s2.chars().collect();
        let l1e = self.char_list_expr(cx, &l1);
        let l2e = self.char_list_expr(cx, &l2);
        let ch = self.cnst0("Char");
        let list = self.m.n("List");
        let list = self.m.st().cnst(list, &[Level(0)]);
        let list_char = self.m.st().app(list, ch);
        let min_len = l1.len().min(l2.len());
        let diff = (0..min_len).find(|&i| l1[i] != l2[i]).unwrap_or(min_len);
        let one = self.m.st().lv.one();
        let eq = self.m.st().cnst(cx.sym.ns.eq, &[one]);
        let list_eq = self.m.st().apps(eq, &[list_char, l1e, l2e]);
        let congr_arg = self.m.n("congrArg");
        let congr_arg = self.m.st().cnst(congr_arg, &[one, one]);
        let mt = self.cnst0("mt");
        let l_name = self.m.n("l");
        let list_ne = if diff < min_len {
            let inhab = self.cnst0("Char.instInhabited");
            let nat = self.cnst0("Nat");
            let i = self.sym_mk_nat_lit(BigUint::from(diff));
            let to_nat = self.cnst0("Char.toNat");
            let get = self.m.n("List.get!Internal");
            let get = self.m.st().cnst(get, &[Level(0)]);
            let bv = self.m.st().bvar(0);
            let body = self.m.st().apps(get, &[ch, inhab, bv, i]);
            let body = self.m.st().app(to_nat, body);
            let proj = self.m.st().lam(l_name, BI::Default, list_char, body);
            let get_to_nat = |me: &mut Self, l: Expr| {
                let g = me.m.st().apps(get, &[ch, inhab, l, i]);
                me.m.st().app(to_nat, g)
            };
            let p1 = get_to_nat(self, l1e);
            let p2 = get_to_nat(self, l2e);
            let proj_eq = self.m.st().apps(eq, &[nat, p1, p2]);
            let congr = self.m.st().apps(congr_arg, &[list_char, nat, l1e, l2e, proj]);
            let bool_t = self.cnst0("Bool");
            let ff = cx.sym.shared.bfalse;
            let er = self.m.st().cnst(cx.sym.ns.eq_refl, &[one]);
            let refl = self.m.st().apps(er, &[bool_t, ff]);
            let ne_of_beq = self.cnst0("Nat.ne_of_beq_eq_false");
            let proj_ne = self.m.st().apps(ne_of_beq, &[p1, p2, refl]);
            self.m.st().apps(mt, &[list_eq, proj_eq, congr, proj_ne])
        } else {
            let n = self.sym_mk_nat_lit(BigUint::from(min_len));
            let drop = self.m.n("List.drop");
            let drop = self.m.st().cnst(drop, &[Level(0)]);
            let bv = self.m.st().bvar(0);
            let body = self.m.st().apps(drop, &[ch, n, bv]);
            let drop_fn = self.m.st().lam(l_name, BI::Default, list_char, body);
            let d1 = self.m.st().apps(drop, &[ch, n, l1e]);
            let d2 = self.m.st().apps(drop, &[ch, n, l2e]);
            let drop_eq = self.m.st().apps(eq, &[list_char, d1, d2]);
            let congr = self.m.st().apps(congr_arg, &[list_char, list_char, l1e, l2e, drop_fn]);
            let longer = if l1.len() <= l2.len() { &l2 } else { &l1 };
            let dropped = &longer[min_len..];
            let hd = self.val_to_expr(cx, &Val::Char(dropped[0] as u32));
            let tl = self.char_list_expr(cx, &dropped[1..]);
            let cons_ne_nil = self.m.n("List.cons_ne_nil");
            let cons_ne_nil = self.m.st().cnst(cons_ne_nil, &[Level(0)]);
            let cons_ne_nil = self.m.st().apps(cons_ne_nil, &[ch, hd, tl]);
            let drop_ne = if l1.len() <= l2.len() {
                let cons = self.m.n("List.cons");
                let cons = self.m.st().cnst(cons, &[Level(0)]);
                let cons = self.m.st().apps(cons, &[ch, hd, tl]);
                let nil = self.m.n("List.nil");
                let nil = self.m.st().cnst(nil, &[Level(0)]);
                let nil = self.m.st().app(nil, ch);
                let symm = self.m.n("Ne.symm");
                let symm = self.m.st().cnst(symm, &[one]);
                self.m.st().apps(symm, &[list_char, cons, nil, cons_ne_nil])
            } else {
                cons_ne_nil
            };
            self.m.st().apps(mt, &[list_eq, drop_eq, congr, drop_ne])
        };
        let st = self.cnst0("String");
        let of_list = self.cnst0("String.ofList");
        let s1e = self.m.st().app(of_list, l1e);
        let s2e = self.m.st().app(of_list, l2e);
        let str_eq = self.m.st().apps(eq, &[st, s1e, s2e]);
        let inj = self.cnst0("String.ofList_injective");
        let inj = self.m.st().apps(inj, &[l1e, l2e]);
        self.m.st().apps(mt, &[str_eq, list_eq, inj, list_ne])
    }

    /// Lean's `evalBinBoolPred` (`==`, `!=`).
    fn ground_bool_pred(&mut self, cx: &mut SimpCx<'_, C>, ne: bool, alpha: Expr, a: Expr, b: Expr) -> R<SymRes> {
        let Some(ty) = self.ground_type(alpha) else { return Ok(SymRes::RFL) };
        if ty == Ty::String {
            return Ok(SymRes::RFL);
        }
        let (Some(x), Some(y)) = (self.read(cx, ty, a), self.read(cx, ty, b)) else { return Ok(SymRes::RFL) };
        let Some(o) = compare(&x, &y) else { return Ok(SymRes::RFL) };
        self.ground_bool(cx, (o == Ordering::Equal) != ne)
    }

    /// A function of `Nat`s or `Int`s to a `Nat` or `Int` result.
    fn ground_fn(&mut self, cx: &mut SimpCx<'_, C>, name: &str, args: &[Expr]) -> R<SymRes> {
        let nat = |me: &mut Self, cx: &SimpCx<'_, C>, e: Expr| me.sym_nat_value(cx.sym, e);
        let int = |me: &mut Self, cx: &SimpCx<'_, C>, e: Expr| me.sym_int_value(cx.sym, e);
        let r = match name {
            "Nat.gcd" => {
                let (Some(x), Some(y)) = (nat(self, cx, args[0]), nat(self, cx, args[1])) else { return Ok(SymRes::RFL) };
                Val::Nat(x.gcd(&y))
            }
            "Nat.succ" => {
                let Some(x) = nat(self, cx, args[0]) else { return Ok(SymRes::RFL) };
                Val::Nat(x + 1u32)
            }
            "Nat.log2" => {
                let Some(x) = nat(self, cx, args[0]) else { return Ok(SymRes::RFL) };
                if x > BigUint::one() << (MAX_EXPONENT as usize) {
                    return Ok(SymRes::RFL);
                }
                let l = if x.is_zero() { 0 } else { x.bits() - 1 };
                Val::Nat(BigUint::from(l))
            }
            "Int.gcd" => {
                let (Some(x), Some(y)) = (int(self, cx, args[0]), int(self, cx, args[1])) else { return Ok(SymRes::RFL) };
                Val::Nat(x.magnitude().gcd(y.magnitude()))
            }
            "Int.bmod" | "Int.bdiv" => {
                let (Some(x), Some(m)) = (int(self, cx, args[0]), nat(self, cx, args[1])) else { return Ok(SymRes::RFL) };
                let mi = BigInt::from(m.clone());
                let r = int_emod(&x, &mi);
                let half = (mi.clone() + 1) / 2;
                Val::Int(if name == "Int.bmod" {
                    if r < half { r } else { r - mi }
                } else if m.is_zero() {
                    BigInt::zero()
                } else {
                    let q = int_ediv(&x, &mi);
                    if r < half { q } else { q + 1 }
                })
            }
            _ => {
                let (Some(x), Some(y)) = (int(self, cx, args[0]), int(self, cx, args[1])) else { return Ok(SymRes::RFL) };
                Val::Int(match name {
                    "Int.tdiv" => if y.is_zero() { BigInt::zero() } else { &x / &y },
                    "Int.tmod" => if y.is_zero() { x.clone() } else { &x % &y },
                    "Int.fdiv" => if y.is_zero() { BigInt::zero() } else { x.div_floor(&y) },
                    _ => if y.is_zero() { x.clone() } else { x.mod_floor(&y) },
                })
            }
        };
        self.ground_val(cx, None, &r)
    }

    /// Lean's `evalNat`: the value of a `Nat` expression of literals and arithmetic.
    fn ground_eval_nat(&mut self, e: Expr) -> Option<u32> {
        self.m.eval_nat(e)?.to_u32()
    }

    /// The `BitVec` functions `evalGround` evaluates, `None` for another constant.
    fn ground_bitvec_fn(&mut self, cx: &mut SimpCx<'_, C>, name: &str, args: &[Expr]) -> Option<R<SymRes>> {
        let n = args.len();
        let bv_type = |me: &mut Self, w: Expr| {
            let t = me.cnst0("BitVec");
            me.m.st().app(t, w)
        };
        let rfl = || Some(Ok(SymRes::RFL));
        macro_rules! bv {
            ($e:expr) => {
                match self.read_bitvec(cx, $e) {
                    Some(v) => v,
                    None => return rfl(),
                }
            };
        }
        macro_rules! nat {
            ($e:expr) => {
                match self.sym_nat_value(cx.sym, $e) {
                    Some(v) => v,
                    None => return rfl(),
                }
            };
        }
        macro_rules! eval_nat {
            ($e:expr) => {
                match self.ground_eval_nat($e) {
                    Some(v) => v,
                    None => return rfl(),
                }
            };
        }
        Some(match (name, n) {
            ("BitVec.append", 4) => {
                let ((wa, a), (wb, b)) = (bv!(args[2]), bv!(args[3]));
                self.ground_bitvec(cx, wa + wb, (a << wb) | b)
            }
            ("BitVec.shiftLeft" | "BitVec.ushiftRight" | "BitVec.sshiftRight" | "BitVec.rotateLeft" | "BitVec.rotateRight", 3) => {
                let ((w, a), i) = (bv!(args[1]), nat!(args[2]));
                let r = match name {
                    "BitVec.shiftLeft" => bv_shl(w, &a, &i),
                    "BitVec.ushiftRight" => bv_lshr(&a, &i),
                    "BitVec.sshiftRight" => bv_ashr(w, &a, &i),
                    "BitVec.rotateLeft" => bv_rotate(w, true, &a, &i),
                    _ => bv_rotate(w, false, &a, &i),
                };
                let t = bv_type(self, args[0]);
                self.ground_val(cx, Some(t), &Val::BitVec(w, r))
            }
            ("BitVec.sshiftRight'", 4) => {
                let ((w, a), (v, b)) = (bv!(args[2]), bv!(args[3]));
                if w != v {
                    return rfl();
                }
                let t = bv_type(self, args[0]);
                self.ground_val(cx, Some(t), &Val::BitVec(w, bv_ashr(w, &a, &b)))
            }
            ("BitVec.udiv" | "BitVec.umod" | "BitVec.sdiv" | "BitVec.smod" | "BitVec.srem" | "BitVec.smtUDiv" | "BitVec.smtSDiv", 3) => {
                let ((w, a), (v, b)) = (bv!(args[1]), bv!(args[2]));
                if w != v {
                    return rfl();
                }
                let r = match name {
                    "BitVec.udiv" => bv_udiv(&a, &b),
                    "BitVec.umod" => bv_umod(&a, &b),
                    "BitVec.sdiv" => bv_sdiv(w, &a, &b),
                    "BitVec.smod" => bv_smod(w, &a, &b),
                    "BitVec.srem" => bv_srem(w, &a, &b),
                    "BitVec.smtUDiv" => bv_smt_udiv(w, &a, &b),
                    _ => bv_smt_sdiv(w, &a, &b),
                };
                let t = bv_type(self, args[0]);
                self.ground_val(cx, Some(t), &Val::BitVec(w, r))
            }
            ("BitVec.abs" | "BitVec.clz" | "BitVec.cpop", 2) => {
                let (w, a) = bv!(args[1]);
                let r = match name {
                    "BitVec.abs" => if msb(w, &a) { bv_neg(w, &a) } else { a },
                    "BitVec.clz" => bv_clz(w, &a),
                    _ => BigUint::from(a.count_ones()) % pow2(w),
                };
                let t = bv_type(self, args[0]);
                self.ground_val(cx, Some(t), &Val::BitVec(w, r))
            }
            ("BitVec.ult" | "BitVec.ule" | "BitVec.slt" | "BitVec.sle", 3) => {
                let ((w, a), (v, b)) = (bv!(args[1]), bv!(args[2]));
                if w != v {
                    return rfl();
                }
                let r = match name {
                    "BitVec.ult" => a < b,
                    "BitVec.ule" => a <= b,
                    "BitVec.slt" => to_int(w, &a) < to_int(w, &b),
                    _ => to_int(w, &a) <= to_int(w, &b),
                };
                self.ground_bool(cx, r)
            }
            ("BitVec.getLsbD" | "BitVec.getMsbD", 3) => {
                let ((w, a), i) = (bv!(args[1]), nat!(args[2]));
                let r = if name == "BitVec.getLsbD" {
                    bv_bit(&a, &i)
                } else {
                    i < BigUint::from(w) && bv_bit(&a, &(BigUint::from(w - 1) - &i))
                };
                self.ground_bool(cx, r)
            }
            ("BitVec.setWidth" | "BitVec.zeroExtend" | "BitVec.signExtend", 3) => {
                let (w, a) = bv!(args[2]);
                let v = eval_nat!(args[1]);
                let r = if name == "BitVec.signExtend" { wrap(&to_int(w, &a), v) } else { a % pow2(v) };
                self.ground_bitvec(cx, v, r)
            }
            ("BitVec.setWidth'", 4) => {
                let (_, a) = bv!(args[3]);
                let v = eval_nat!(args[1]);
                self.ground_bitvec(cx, v, a % pow2(v))
            }
            ("BitVec.cast", 4) => {
                let (_, a) = bv!(args[3]);
                let m = eval_nat!(args[1]);
                self.ground_bitvec(cx, m, a % pow2(m))
            }
            ("BitVec.shiftLeftZeroExtend", 3) => {
                let (w, a) = bv!(args[1]);
                let m = eval_nat!(args[2]);
                self.ground_bitvec(cx, w + m, a << m)
            }
            ("BitVec.extractLsb'", 4) => {
                let (_, a) = bv!(args[3]);
                let (start, len) = (eval_nat!(args[1]), eval_nat!(args[2]));
                self.ground_bitvec(cx, len, (a >> start) % pow2(len))
            }
            ("BitVec.replicate", 3) => {
                let (w, a) = bv!(args[2]);
                let i = eval_nat!(args[1]);
                let mut r = BigUint::zero();
                for _ in 0..i {
                    r = (r << w) | &a;
                }
                self.ground_bitvec(cx, w * i, r)
            }
            ("BitVec.allOnes", 1) => {
                let w = eval_nat!(args[0]);
                self.ground_bitvec(cx, w, pow2(w) - 1u32)
            }
            ("BitVec.toNat", 2) => {
                let (_, a) = bv!(args[1]);
                self.ground_val(cx, None, &Val::Nat(a))
            }
            ("BitVec.ofNat", 2) => {
                let a = nat!(args[1]);
                if cx.cfg.bit_vec_of_nat && self.sym_nat_value(cx.sym, args[0]).is_some() {
                    // Already in normal form.
                    return rfl();
                }
                match self.ground_eval_nat(args[0]) {
                    Some(w) => self.ground_bitvec(cx, w, a % pow2(w)),
                    None if cx.cfg.bit_vec_of_nat => return rfl(),
                    None => {
                        let ty = bv_type(self, args[0]);
                        let e = self.bitvec_numeral(ty, args[0], a);
                        self.ground_step(cx, ty, e)
                    }
                }
            }
            ("BitVec.ofNatClamp", 2) => {
                let (w, a) = (nat!(args[0]), nat!(args[1]));
                let Some(w) = w.to_u32() else { return rfl() };
                let max = pow2(w) - 1u32;
                self.ground_bitvec(cx, w, a.min(max))
            }
            ("BitVec.toInt", 2) => {
                let (w, a) = bv!(args[1]);
                self.ground_val(cx, None, &Val::Int(to_int(w, &a)))
            }
            ("BitVec.ofInt", 2) => {
                let w = eval_nat!(args[0]);
                let Some(i) = self.sym_int_value(cx.sym, args[1]) else { return rfl() };
                self.ground_bitvec(cx, w, wrap(&i, w))
            }
            ("BitVec.toFin", 2) => {
                let (w, a) = bv!(args[1]);
                let v = Val::Fin(pow2(w), a);
                let t = self.indexed_type("Fin", pow2(w));
                self.ground_val(cx, Some(t), &v)
            }
            ("BitVec.ofFin", 2) => {
                let w = eval_nat!(args[0]);
                let Some((_, a)) = self.sym_fin_value(cx.sym, args[1]) else { return rfl() };
                self.ground_bitvec(cx, w, a % pow2(w))
            }
            ("Int8.toBitVec" | "Int16.toBitVec" | "Int32.toBitVec" | "Int64.toBitVec", 1) => {
                let w: u32 = name[3..name.find('.').expect("a dot")].parse().expect("a width");
                let Some(v) = self.sym_int_value(cx.sym, args[0]) else { return rfl() };
                self.ground_bitvec(cx, w, wrap(&v, w))
            }
            ("UInt8.toBitVec" | "UInt16.toBitVec" | "UInt32.toBitVec" | "UInt64.toBitVec", 1) => {
                let w: u32 = name[4..name.find('.').expect("a dot")].parse().expect("a width");
                let v = nat!(args[0]);
                self.ground_bitvec(cx, w, v % pow2(w))
            }
            _ => return None,
        })
    }

    /// One ground operation on a finite index. A bound supplied as an argument is read
    /// at the same position as in the declaration, including erased proof arguments.
    fn ground_fin_operation(&mut self, cx: &mut SimpCx<'_, C>, name: &str, args: &[Expr]) -> Option<Val> {
        let nat = |me: &mut Self, e| me.sym_nat_value(cx.sym, e);
        let fin = |me: &mut Self, e| me.sym_fin_value(cx.sym, e);
        let (bound, value) = match (name, args) {
            ("Fin.mk", [n, v, _]) | ("Fin.ofNat", [n, _, v]) => {
                let n = nat(self, *n)?;
                if n.is_zero() { return None; }
                let v = nat(self, *v)? % &n;
                (n, v)
            }
            ("Fin.last", [n]) => {
                let n = nat(self, *n)?;
                (&n + 1u32, n)
            }
            ("Fin.val", [_, a]) => return Some(Val::Nat(fin(self, *a)?.1)),
            ("Fin.succ", [_, a]) => {
                let (n, v) = fin(self, *a)?;
                (n + 1u32, v + 1u32)
            }
            ("Fin.castSucc", [_, a]) => {
                let (n, v) = fin(self, *a)?;
                (n + 1u32, v)
            }
            ("Fin.rev", [_, a]) => {
                let (n, v) = fin(self, *a)?;
                let rev = &n - 1u32 - v;
                (n, rev)
            }
            ("Fin.pred", [_, a, _]) => {
                let (n, v) = fin(self, *a)?;
                if v.is_zero() { return None; }
                (n - 1u32, v - 1u32)
            }
            ("Fin.castAdd", [_, m, a]) => {
                let (n, v) = fin(self, *a)?;
                (n + nat(self, *m)?, v)
            }
            ("Fin.addNat", [_, a, m]) | ("Fin.natAdd", [_, m, a]) => {
                let (n, v) = fin(self, *a)?;
                let m = nat(self, *m)?;
                (n + &m, v + m)
            }
            ("Fin.castLT", [n, _, a, _]) => {
                let (_, v) = fin(self, *a)?;
                let n = nat(self, *n)?;
                if v >= n { return None; }
                (n, v)
            }
            ("Fin.castLE", [_, m, _, a]) => {
                let (n, v) = fin(self, *a)?;
                let m = nat(self, *m)?;
                if n > m { return None; }
                (m, v)
            }
            ("Fin.subNat", [_, m, a, _]) => {
                let (n, v) = fin(self, *a)?;
                let m = nat(self, *m)?;
                if m > v { return None; }
                (n - &m, v - m)
            }
            _ => return None,
        };
        Some(Val::Fin(bound, value))
    }

    /// Lean's `evalGround`.
    pub(in crate::elab) fn cbv_eval_ground(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let e0 = self.sym_cleanup_annotations(e);
        let (f, args) = self.m.st_ref().app_args(e0);
        let Some(c) = self.m.st_ref().const_name(f) else {
            return Ok(SymRes::RFL);
        };
        let name = self.m.st_ref().names.display(c);
        let n = args.len();
        match (name.as_str(), n) {
            ("OfNat.ofNat", 3) => {
                let Some(ty) = self.match_app(args[0], cx.sym.ns.fin, 1) else { return Ok(SymRes::RFL) };
                let raw = self.sym_raw_nat(args[1]);
                let canonical = raw.is_some() && self.sym_nat_value(cx.sym, ty[0]).is_some();
                let Some(v) = raw.or_else(|| self.sym_nat_value(cx.sym, args[1])) else { return Ok(SymRes::RFL) };
                let Some(n) = self.m.eval_nat(ty[0]) else { return Ok(SymRes::RFL) };
                if n.is_zero() || (canonical && v < n) { return Ok(SymRes::RFL); }
                let v = v % &n;
                let r = self.ground_val(cx, None, &Val::Fin(n, v))?;
                Ok(match r { SymRes::Step { e: result, .. } if result == e => SymRes::RFL, _ => r })
            }
            ("Fin.last" | "Fin.val" | "Fin.succ" | "Fin.castSucc" | "Fin.rev" | "Fin.pred"
                | "Fin.castAdd" | "Fin.addNat" | "Fin.natAdd" | "Fin.castLT" | "Fin.castLE"
                | "Fin.subNat" | "Fin.mk" | "Fin.ofNat", _) => {
                let Some(v) = self.ground_fin_operation(cx, &name, &args) else { return Ok(SymRes::RFL) };
                self.ground_val(cx, None, &v)
            }
            ("Char.ofNat", 1) => {
                let Some(n) = self.sym_nat_value(cx.sym, args[0]) else { return Ok(SymRes::RFL) };
                let c = n.to_u32().and_then(char::from_u32).unwrap_or('\0');
                self.ground_val(cx, None, &Val::Char(c as u32))
            }
            ("Char.toNat" | "Char.val" | "Char.toLower" | "Char.toUpper" | "Char.isWhitespace"
                | "Char.isUpper" | "Char.isLower" | "Char.isAlpha" | "Char.isDigit" | "Char.isAlphanum"
                | "String.singleton", 1) => {
                let Some(c) = self.sym_char_value(cx.sym, args[0]).and_then(char::from_u32) else { return Ok(SymRes::RFL) };
                let v = match name.as_str() {
                    "Char.toNat" => Val::Nat(BigUint::from(c as u32)),
                    "Char.val" => Val::UInt(32, BigUint::from(c as u32)),
                    "Char.toLower" => Val::Char(c.to_ascii_lowercase() as u32),
                    "Char.toUpper" => Val::Char(c.to_ascii_uppercase() as u32),
                    "Char.isWhitespace" => Val::Bool(matches!(c, ' ' | '\t' | '\r' | '\n')),
                    "Char.isUpper" => Val::Bool(c.is_ascii_uppercase()),
                    "Char.isLower" => Val::Bool(c.is_ascii_lowercase()),
                    "Char.isAlpha" => Val::Bool(c.is_ascii_alphabetic()),
                    "Char.isDigit" => Val::Bool(c.is_ascii_digit()),
                    "Char.isAlphanum" => Val::Bool(c.is_ascii_alphanumeric()),
                    _ => Val::Str(c.to_string()),
                };
                match v {
                    Val::Bool(b) => self.ground_bool(cx, b),
                    _ => self.ground_val(cx, None, &v),
                }
            }
            ("ToString.toString", 3) if self.ground_type(args[0]) == Some(Ty::Char) => {
                let Some(c) = self.sym_char_value(cx.sym, args[2]).and_then(char::from_u32) else { return Ok(SymRes::RFL) };
                self.ground_val(cx, None, &Val::Str(c.to_string()))
            }
            ("String.push", 2) => {
                let Some(mut text) = self.sym_string_value(args[0]) else { return Ok(SymRes::RFL) };
                let Some(c) = self.sym_char_value(cx.sym, args[1]).and_then(char::from_u32) else { return Ok(SymRes::RFL) };
                text.push(c);
                self.ground_val(cx, None, &Val::Str(text))
            }
            ("Int.toNat" | "Int.natAbs", 1) => {
                let Some(a) = self.sym_int_value(cx.sym, args[0]) else { return Ok(SymRes::RFL) };
                let n = if name == "Int.natAbs" { a.magnitude().clone() } else { a.to_biguint().unwrap_or_default() };
                self.ground_val(cx, None, &Val::Nat(n))
            }
            ("UInt8.toNat" | "UInt16.toNat" | "UInt32.toNat" | "UInt64.toNat", 1) => {
                let width = match name.as_str() { "UInt8.toNat" => 8, "UInt16.toNat" => 16, "UInt32.toNat" => 32, _ => 64 };
                let Some(a) = self.sym_nat_value(cx.sym, args[0]) else { return Ok(SymRes::RFL) };
                self.ground_val(cx, None, &Val::Nat(a % pow2(width)))
            }
            ("HAdd.hAdd", 6) => self.ground_bin(cx, Op::Add, args[0], args[4], args[5]),
            ("HSub.hSub", 6) => self.ground_bin(cx, Op::Sub, args[0], args[4], args[5]),
            ("HMul.hMul", 6) => self.ground_bin(cx, Op::Mul, args[0], args[4], args[5]),
            ("HDiv.hDiv", 6) => {
                let r = self.ground_bin(cx, Op::Div, args[0], args[4], args[5])?;
                // `skipIfUnchanged` for `Rat`, whose literals are divisions.
                Ok(match r {
                    SymRes::Step { e: e2, .. } if e2 == e && self.ground_type(args[0]) == Some(Ty::Rat) => SymRes::RFL,
                    r => r,
                })
            }
            ("HMod.hMod", 6) => self.ground_bin(cx, Op::Mod, args[0], args[4], args[5]),
            ("HPow.hPow", 6) => self.ground_pow(cx, args[0], args[1], args[4], args[5]),
            ("HAnd.hAnd", 6) => self.ground_bin(cx, Op::And, args[0], args[4], args[5]),
            ("HXor.hXor", 6) => self.ground_bin(cx, Op::Xor, args[0], args[4], args[5]),
            ("HOr.hOr", 6) => self.ground_bin(cx, Op::Or, args[0], args[4], args[5]),
            ("HShiftLeft.hShiftLeft", 6) => self.ground_shift(cx, true, args[0], args[1], args[4], args[5]),
            ("HShiftRight.hShiftRight", 6) => self.ground_shift(cx, false, args[0], args[1], args[4], args[5]),
            ("Inv.inv", 3) => self.ground_unary(cx, args[0], args[2], |x| match x {
                Val::Rat(n, d) => Some(rat_inv(n, d)),
                _ => None,
            }),
            ("Neg.neg", 3) => {
                let r = self.ground_unary(cx, args[0], args[2], |x| match x {
                    Val::Int(x) => Some(Val::Int(-x)),
                    Val::Rat(n, d) => Some(Val::Rat(-n, d.clone())),
                    Val::Fin(n, x) => Some(Val::Fin(n.clone(), (n - x) % n)),
                    Val::BitVec(w, x) => Some(Val::BitVec(*w, bv_neg(*w, x))),
                    Val::UInt(w, x) => Some(Val::UInt(*w, bv_neg(*w, x))),
                    Val::SInt(w, x) => Some(Val::SInt(*w, sint(*w, &-x))),
                    _ => None,
                })?;
                // `skipIfUnchanged`.
                Ok(match r {
                    SymRes::Step { e: e2, .. } if e2 == e => SymRes::RFL,
                    r => r,
                })
            }
            ("Complement.complement", 3) => self.ground_unary(cx, args[0], args[2], |x| match x {
                Val::Int(x) => Some(Val::Int(-x - 1)),
                Val::BitVec(w, x) => Some(Val::BitVec(*w, pow2(*w) - 1u32 - x)),
                Val::UInt(w, x) => Some(Val::UInt(*w, pow2(*w) - 1u32 - x)),
                Val::SInt(w, x) => Some(Val::SInt(*w, -x - 1)),
                _ => None,
            }),
            ("Nat.gcd", 2) | ("Int.gcd", 2) | ("Int.tdiv", 2) | ("Int.fdiv", 2) | ("Int.bdiv", 2) | ("Int.tmod", 2) | ("Int.fmod", 2) | ("Int.bmod", 2) => {
                self.ground_fn(cx, &name, &args)
            }
            ("Nat.succ", 1) | ("Nat.log2", 1) => self.ground_fn(cx, &name, &args),
            ("LE.le", 4) => self.ground_pred(cx, "le", args[0], args[2], args[3]),
            ("LT.lt", 4) => self.ground_pred(cx, "lt", args[0], args[2], args[3]),
            ("Dvd.dvd", 4) => self.ground_pred(cx, "dvd", args[0], args[2], args[3]),
            ("Eq", 3) => {
                if args[1] == args[2] {
                    let u = self.sym_level(cx.sym, args[0])?;
                    let es = self.m.n("eq_self");
                    let es = self.m.st().cnst(es, &[u]);
                    let h = self.m.st().apps(es, &[args[0], args[1]]);
                    return Ok(SymRes::Step { e: cx.sym.shared.true_, proof: h, done: true, cd: false });
                }
                self.ground_pred(cx, "eq", args[0], args[1], args[2])
            }
            ("BEq.beq", 4) => self.ground_bool_pred(cx, false, args[0], args[2], args[3]),
            ("bne", 4) => self.ground_bool_pred(cx, true, args[0], args[2], args[3]),
            ("Not", 1) => {
                let a = self.sym_cleanup_annotations(args[0]);
                let ns = cx.sym.ns.clone();
                if self.m.st_ref().is_const_of(a, ns.true_) {
                    let h = self.cnst0("Lean.Sym.not_true_eq");
                    Ok(SymRes::Step { e: cx.sym.shared.false_, proof: h, done: true, cd: false })
                } else if self.m.st_ref().is_const_of(a, ns.false_) {
                    let h = self.cnst0("Lean.Sym.not_false_eq");
                    Ok(SymRes::Step { e: cx.sym.shared.true_, proof: h, done: true, cd: false })
                } else {
                    Ok(SymRes::RFL)
                }
            }
            ("Bool.and", 2) | ("Bool.or", 2) => {
                let (Some(x), Some(y)) = (self.sym_bool_value(cx.sym, args[0]), self.sym_bool_value(cx.sym, args[1])) else { return Ok(SymRes::RFL) };
                let r = if name == "Bool.and" { x && y } else { x || y };
                self.ground_val(cx, None, &Val::Bool(r))
            }
            ("Bool.not", 1) => {
                let Some(x) = self.sym_bool_value(cx.sym, args[0]) else { return Ok(SymRes::RFL) };
                self.ground_val(cx, None, &Val::Bool(!x))
            }
            ("HAppend.hAppend", 6) => {
                if self.ground_type(args[0]) != Some(Ty::BitVec) {
                    return Ok(SymRes::RFL);
                }
                let (Some((wa, a)), Some((wb, b))) = (self.read_bitvec(cx, args[4]), self.read_bitvec(cx, args[5])) else { return Ok(SymRes::RFL) };
                self.ground_bitvec(cx, wa + wb, (a << wb) | b)
            }
            ("GetElem.getElem", 8) => {
                if self.ground_type(args[0]) != Some(Ty::BitVec) {
                    return Ok(SymRes::RFL);
                }
                let (Some((_, a)), Some(i)) = (self.read_bitvec(cx, args[5]), self.sym_nat_value(cx.sym, args[6])) else { return Ok(SymRes::RFL) };
                self.ground_bool(cx, bv_bit(&a, &i))
            }
            (other, _) => match self.ground_bitvec_fn(cx, other, &args) {
                Some(r) => r,
                None => Ok(SymRes::RFL),
            },
        }
    }
}
