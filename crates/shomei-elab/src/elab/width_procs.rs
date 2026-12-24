//! Lean's own simprocs on the literals of `Fin` and `BitVec` (`BuiltinSimprocs/Fin.lean`, `BitVec.lean`) and
//! `List.reduceReplicate`: the operations evaluated, the comparisons decided.
//!
//! The width of a `BitVec` is a number as large as a statement writes it, and Lean would compute with `2 ^ w`: over
//! [`WIDEST`] bits Shomei leaves the proof to the host.

use super::Elab;
use super::lean_meta::unsupported;
use super::simp::{SRes, SimpCtx, Step};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::LevelStore;
use crate::meta::{R, Transparency};
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

const WIDEST: usize = 1 << 16;

/// A literal of `BitVec w`: the width and the value below `2 ^ w`.
type Bits = (usize, BigUint);

fn full(w: usize) -> BigUint {
    BigUint::one() << w
}

fn msb((w, x): &Bits) -> bool {
    *w > 0 && x.bit(*w as u64 - 1)
}

fn to_int((w, x): &Bits) -> BigInt {
    if x << 1u32 < full(*w) { BigInt::from(x.clone()) } else { BigInt::from(x.clone()) - BigInt::from(full(*w)) }
}

fn of_int(w: usize, i: &BigInt) -> BigUint {
    i.mod_floor(&BigInt::from(full(w))).magnitude().clone()
}

fn neg((w, x): &Bits) -> Bits {
    (*w, (full(*w) - x) % full(*w))
}

/// The operations on two literals of one width.
fn binary(op: &str, x: &Bits, y: &Bits) -> Option<BigUint> {
    let w = x.0;
    let udiv = |x: &Bits, y: &Bits| -> Bits { (w, if y.1.is_zero() { BigUint::zero() } else { &x.1 / &y.1 }) };
    let umod = |x: &Bits, y: &Bits| -> Bits { (w, if y.1.is_zero() { x.1.clone() } else { &x.1 % &y.1 }) };
    let smt_udiv = |x: &Bits, y: &Bits| -> Bits { if y.1.is_zero() { (w, full(w) - 1u32) } else { udiv(x, y) } };
    let signed_div = |div: &dyn Fn(&Bits, &Bits) -> Bits| match (msb(x), msb(y)) {
        (false, false) => div(x, y),
        (false, true) => neg(&div(x, &neg(y))),
        (true, false) => neg(&div(&neg(x), y)),
        (true, true) => div(&neg(x), &neg(y)),
    };
    Some(match op {
        "reduceAnd" => &x.1 & &y.1,
        "reduceOr" => &x.1 | &y.1,
        "reduceXOr" => &x.1 ^ &y.1,
        "reduceAdd" => (&x.1 + &y.1) % full(w),
        "reduceMul" => (&x.1 * &y.1) % full(w),
        "reduceSub" => (&x.1 + full(w) - &y.1) % full(w),
        "reduceDiv" | "reduceUDiv" => udiv(x, y).1,
        "reduceMod" | "reduceUMod" => umod(x, y).1,
        "reduceSMTUDiv" => smt_udiv(x, y).1,
        "reduceSDiv" => signed_div(&udiv).1,
        "reduceSMTSDiv" => signed_div(&smt_udiv).1,
        "reduceSRem" => match (msb(x), msb(y)) {
            (false, false) => umod(x, y).1,
            (false, true) => umod(x, &neg(y)).1,
            (true, false) => neg(&umod(&neg(x), y)).1,
            (true, true) => neg(&umod(&neg(x), &neg(y))).1,
        },
        "reduceSMod" => match (msb(x), msb(y)) {
            (false, false) => umod(x, y).1,
            (false, true) => {
                let u = umod(x, &neg(y)).1;
                if u.is_zero() { u } else { (u + &y.1) % full(w) }
            }
            (true, false) => {
                let u = umod(&neg(x), y).1;
                if u.is_zero() { u } else { (&y.1 + full(w) - u) % full(w) }
            }
            (true, true) => neg(&umod(&neg(x), &neg(y))).1,
        },
        _ => return None,
    })
}

fn compare<T: Ord>(op: &str, x: &T, y: &T) -> Option<bool> {
    Some(match op {
        "reduceLT" | "reduceULT" | "reduceSLT" => x < y,
        "reduceLE" | "reduceULE" | "reduceSLE" => x <= y,
        "reduceGT" => x > y,
        "reduceGE" => x >= y,
        "reduceEq" | "reduceBEq" => x == y,
        "reduceNe" | "reduceBNe" => x != y,
        _ => return None,
    })
}

/// The function a simproc is of, with its number of arguments (`declName`, `arity`).
fn subject(proc: &str) -> Option<(&'static str, usize)> {
    let (family, op) = proc.split_once('.')?;
    let shared = match op {
        "reduceAdd" => ("HAdd.hAdd", 6),
        "reduceMul" => ("HMul.hMul", 6),
        "reduceSub" => ("HSub.hSub", 6),
        "reduceDiv" => ("HDiv.hDiv", 6),
        "reduceMod" => ("HMod.hMod", 6),
        "reduceAnd" => ("HAnd.hAnd", 6),
        "reduceOr" => ("HOr.hOr", 6),
        "reduceXor" | "reduceXOr" => ("HXor.hXor", 6),
        "reduceLT" => ("LT.lt", 4),
        "reduceLE" => ("LE.le", 4),
        "reduceGT" => ("GT.gt", 4),
        "reduceGE" => ("GE.ge", 4),
        "reduceEq" => ("Eq", 3),
        "reduceNe" => ("Ne", 3),
        "reduceBEq" => ("BEq.beq", 4),
        "reduceBNe" => ("bne", 4),
        _ => ("", 0),
    };
    if shared.1 > 0 && matches!(family, "Fin" | "BitVec") {
        return Some(shared);
    }
    Some(match proc {
        "Fin.reduceSucc" => ("Fin.succ", 2),
        "Fin.reduceRev" => ("Fin.rev", 2),
        "Fin.reduceLast" => ("Fin.last", 1),
        "Fin.reducePow" => ("HPow.hPow", 6),
        "Fin.reduceShiftLeft" => ("HShiftLeft.hShiftLeft", 6),
        "Fin.reduceShiftRight" => ("HShiftRight.hShiftRight", 6),
        "Fin.reduceFinMk" => ("Fin.mk", 3),
        "Fin.reduceOfNat" => ("Fin.ofNat", 3),
        "Fin.reduceCastSucc" => ("Fin.castSucc", 2),
        "Fin.reduceCastAdd" => ("Fin.castAdd", 3),
        "Fin.reduceAddNat" => ("Fin.addNat", 3),
        "Fin.reduceNatAdd" => ("Fin.natAdd", 3),
        "Fin.reduceCastLT" => ("Fin.castLT", 4),
        "Fin.reduceCastLE" => ("Fin.castLE", 4),
        "Fin.reduceSubNat" => ("Fin.subNat", 4),
        "Fin.reducePred" => ("Fin.pred", 3),
        "BitVec.reduceNeg" => ("Neg.neg", 3),
        "BitVec.reduceNot" => ("Complement.complement", 3),
        "BitVec.reduceAbs" => ("BitVec.abs", 2),
        "BitVec.reduceClz" => ("BitVec.clz", 2),
        "BitVec.reduceCpop" => ("BitVec.cpop", 2),
        "BitVec.reduceUMod" => ("BitVec.umod", 3),
        "BitVec.reduceUDiv" => ("BitVec.udiv", 3),
        "BitVec.reduceSMTUDiv" => ("BitVec.smtUDiv", 3),
        "BitVec.reduceSMod" => ("BitVec.smod", 3),
        "BitVec.reduceSRem" => ("BitVec.srem", 3),
        "BitVec.reduceSDiv" => ("BitVec.sdiv", 3),
        "BitVec.reduceSMTSDiv" => ("BitVec.smtSDiv", 3),
        "BitVec.reduceGetLsb" => ("BitVec.getLsbD", 3),
        "BitVec.reduceGetMsb" => ("BitVec.getMsbD", 3),
        "BitVec.reduceGetElem" => ("GetElem.getElem", 8),
        "BitVec.reduceShiftLeft" => ("BitVec.shiftLeft", 3),
        "BitVec.reduceUShiftRight" => ("BitVec.ushiftRight", 3),
        "BitVec.reduceSShiftRight" => ("BitVec.sshiftRight", 3),
        "BitVec.reduceHShiftLeft" | "BitVec.reduceHShiftLeft'" => ("HShiftLeft.hShiftLeft", 6),
        "BitVec.reduceHShiftRight" | "BitVec.reduceHShiftRight'" => ("HShiftRight.hShiftRight", 6),
        "BitVec.reduceRotateLeft" => ("BitVec.rotateLeft", 3),
        "BitVec.reduceRotateRight" => ("BitVec.rotateRight", 3),
        "BitVec.reduceAppend" => ("HAppend.hAppend", 6),
        "BitVec.reduceCast" => ("BitVec.cast", 4),
        "BitVec.reduceToNat" => ("BitVec.toNat", 2),
        "BitVec.reduceToInt" => ("BitVec.toInt", 2),
        "BitVec.reduceOfInt" => ("BitVec.ofInt", 2),
        "BitVec.reduceOfNatClamp" => ("BitVec.ofNatClamp", 2),
        "BitVec.reduceULT" => ("BitVec.ult", 3),
        "BitVec.reduceULE" => ("BitVec.ule", 3),
        "BitVec.reduceSLT" => ("BitVec.slt", 3),
        "BitVec.reduceSLE" => ("BitVec.sle", 3),
        "BitVec.reduceSetWidth'" => ("BitVec.setWidth'", 4),
        "BitVec.reduceShiftLeftZeroExtend" => ("BitVec.shiftLeftZeroExtend", 3),
        "BitVec.reduceExtractLsb'" => ("BitVec.extractLsb'", 4),
        "BitVec.reduceExtractLsb" => ("BitVec.extractLsb", 4),
        "BitVec.reduceReplicate" => ("BitVec.replicate", 3),
        "BitVec.reduceSetWidth" => ("BitVec.setWidth", 3),
        "BitVec.reduceZeroExtend" => ("BitVec.zeroExtend", 3),
        "BitVec.reduceSignExtend" => ("BitVec.signExtend", 3),
        "BitVec.reduceAllOnes" => ("BitVec.allOnes", 1),
        "BitVec.reduceBitVecOfFin" => ("BitVec.ofFin", 2),
        "BitVec.reduceBitVecToFin" => ("BitVec.toFin", 2),
        "List.reduceReplicate" => ("List.replicate", 3),
        _ => return None,
    })
}

/// Whether the simproc is one of this file.
pub(super) fn is_width_proc(proc: &str) -> bool {
    subject(proc).is_some()
}

impl<C: Core> Elab<C> {
    /// Lean's simproc `proc` (of those of [`subject`]) on `e`.
    pub(super) fn width_proc(&mut self, proc: &str, ctx: &SimpCtx, e: Expr) -> R<Step> {
        let pass = Step::Continue(None);
        let (head, a) = self.head_name_args(e);
        if subject(proc).is_none_or(|(f, n)| f != head || a.len() != n) {
            return Ok(pass);
        }
        let done = |e: Option<Expr>| Ok(e.map_or(Step::Continue(None), |e| Step::Done(SRes::same(e))));
        if proc == "List.reduceReplicate" {
            let Some(n) = self.nat_of(a[1]) else { return Ok(pass) };
            let Some(n) = n.to_usize().filter(|&n| n <= WIDEST) else { return Err(unsupported("a list literal this long")) };
            let u = self.dec_level_of(a[0])?;
            let mut list = self.mk_const_app("List.nil", &[u], &[a[0]]);
            for _ in 0..n {
                list = self.mk_const_app("List.cons", &[u], &[a[0], a[2], list]);
            }
            return done(Some(list));
        }
        let (family, op) = proc.split_once('.').expect("a simproc of a family");
        if family == "Fin" {
            if matches!(op, "reduceLT" | "reduceLE" | "reduceGT" | "reduceGE" | "reduceEq" | "reduceNe" | "reduceBEq" | "reduceBNe") {
                let (Some((_, x)), Some((_, y))) = (self.fin_of(a[a.len() - 2])?, self.fin_of(a[a.len() - 1])?) else { return Ok(pass) };
                let b = compare(op, &x, &y).expect("a comparison");
                return if matches!(op, "reduceBEq" | "reduceBNe") { done(Some(self.bool_expr(b))) } else { self.eval_prop_step(e, b) };
            }
            let v = self.fin_op(op, &a)?;
            let v = v.map(|(n, v)| self.fin_expr(n, v));
            return done(v);
        }
        match op {
            "reduceLT" | "reduceLE" | "reduceGT" | "reduceGE" | "reduceEq" | "reduceNe" | "reduceBEq" | "reduceBNe" | "reduceULT" | "reduceULE" | "reduceSLT" | "reduceSLE" => {
                let (Some(x), Some(y)) = (self.bits_of(a[a.len() - 2])?, self.bits_of(a[a.len() - 1])?) else { return Ok(pass) };
                if x.0 != y.0 {
                    return Ok(pass);
                }
                let b = if matches!(op, "reduceSLT" | "reduceSLE") { compare(op, &to_int(&x), &to_int(&y)) } else { compare(op, &x.1, &y.1) };
                let b = b.expect("a comparison");
                match op {
                    "reduceLT" | "reduceLE" | "reduceGT" | "reduceGE" | "reduceEq" | "reduceNe" => self.eval_prop_step(e, b),
                    _ => done(Some(self.bool_expr(b))),
                }
            }
            "reduceGetLsb" | "reduceGetMsb" | "reduceGetElem" => {
                let (v, i) = if op == "reduceGetElem" { (a[5], a[6]) } else { (a[1], a[2]) };
                let (Some((w, x)), Some(i)) = (self.bits_of(v)?, self.nat_of(i)) else { return Ok(pass) };
                let bit = match i.to_usize() {
                    Some(i) if i < w => x.bit(if op == "reduceGetMsb" { w - 1 - i } else { i } as u64),
                    _ => false,
                };
                done(Some(self.bool_expr(bit)))
            }
            "reduceToNat" => {
                let v = self.bits_of(a[1])?.map(|(_, x)| self.nat_expr(x));
                done(v)
            }
            "reduceToInt" => {
                let v = self.bits_of(a[1])?.map(|x| self.int_lit_expr(to_int(&x)));
                done(v)
            }
            "reduceBitVecToFin" => {
                let v = self.bits_of(a[1])?.map(|(w, x)| self.fin_expr(full(w), x));
                done(v)
            }
            "reduceHShiftLeft'" | "reduceHShiftRight'" => {
                let Some((_, i)) = self.bits_of(a[5])? else { return Ok(pass) };
                let i = self.nat_expr(i);
                Ok(Step::Visit(SRes::same(self.mk_app_m(&head, &[a[4], i])?)))
            }
            _ => {
                let Some((w, x)) = self.bits_op(op, &a)? else { return Ok(pass) };
                if !ctx.cfg.bit_vec_of_nat {
                    let w = self.nat_expr(BigUint::from(w));
                    let raw = self.m.mk_nat_big(x);
                    let ty = self.mk_const_app("BitVec", &[], &[w]);
                    let inst = self.mk_const_app("BitVec.instOfNat", &[], &[w, raw]);
                    return done(Some(self.mk_const_app("OfNat.ofNat", &[LevelStore::ZERO], &[ty, raw, inst])));
                }
                let (w, x) = (self.nat_expr(BigUint::from(w)), self.nat_expr(x));
                done(Some(self.mk_const_app("BitVec.ofNat", &[], &[w, x])))
            }
        }
    }

    /// The operations of `Fin` with a value in a `Fin`: its bound and the value.
    fn fin_op(&mut self, op: &str, a: &[Expr]) -> R<Option<(BigUint, BigUint)>> {
        let last = a[a.len() - 1];
        Ok(match op {
            "reduceSucc" => self.fin_of(last)?.map(|(n, v)| (n + 1u32, v + 1u32)),
            "reduceRev" => self.fin_of(last)?.map(|(n, v)| (n.clone(), n - 1u32 - v)),
            "reduceLast" => self.nat_of(last).map(|n| (&n + 1u32, n)),
            "reduceCastSucc" => self.fin_of(last)?.map(|(n, v)| (n + 1u32, v)),
            "reducePred" => self.fin_of(a[1])?.filter(|(_, v)| !v.is_zero()).map(|(n, v)| (n - 1u32, v - 1u32)),
            "reducePow" => {
                let (Some((n, v)), Some(k)) = (self.fin_of(a[4])?, self.nat_of(a[5])) else { return Ok(None) };
                let r = v.modpow(&k, &n);
                Some((n, r))
            }
            "reduceFinMk" => {
                let (Some(n), Some(v)) = (self.m.eval_nat(a[0]), self.nat_of(a[1])) else { return Ok(None) };
                (!n.is_zero()).then(|| (n.clone(), v % n))
            }
            "reduceOfNat" => {
                let (Some(n), Some(v)) = (self.nat_of(a[0]), self.nat_of(a[2])) else { return Ok(None) };
                (!n.is_zero()).then(|| (n.clone(), v % n))
            }
            "reduceCastAdd" | "reduceNatAdd" => {
                let (Some(m), Some((n, v))) = (self.nat_of(a[1]), self.fin_of(a[2])?) else { return Ok(None) };
                Some((n + &m, if op == "reduceNatAdd" { v + m } else { v }))
            }
            "reduceAddNat" => {
                let (Some((n, v)), Some(m)) = (self.fin_of(a[1])?, self.nat_of(a[2])) else { return Ok(None) };
                Some((n + &m, v + m))
            }
            "reduceCastLT" => {
                let (Some(n), Some((_, v))) = (self.nat_of(a[0]), self.fin_of(a[2])?) else { return Ok(None) };
                (v < n).then_some((n, v))
            }
            "reduceCastLE" => {
                let (Some(m), Some((n, v))) = (self.nat_of(a[1]), self.fin_of(a[3])?) else { return Ok(None) };
                (n <= m).then_some((m, v))
            }
            "reduceSubNat" => {
                let (Some(m), Some((n, v))) = (self.nat_of(a[1]), self.fin_of(a[2])?) else { return Ok(None) };
                (m <= v).then(|| (n - &m, v - &m))
            }
            _ => {
                let (Some((n, x)), Some((k, y))) = (self.fin_of(a[4])?, self.fin_of(a[5])?) else { return Ok(None) };
                if n != k {
                    return Ok(None);
                }
                let v = match op {
                    "reduceAdd" => (x + y) % &n,
                    "reduceMul" => (x * y) % &n,
                    "reduceSub" => (&n - y + x) % &n,
                    "reduceDiv" => if y.is_zero() { y } else { x / y },
                    "reduceMod" => if y.is_zero() { x } else { x % y },
                    "reduceAnd" => (x & y) % &n,
                    "reduceOr" => (x | y) % &n,
                    "reduceXor" => (x ^ y) % &n,
                    "reduceShiftLeft" => x * BigUint::from(2u32).modpow(&y, &n) % &n,
                    "reduceShiftRight" => y.to_u64().map_or_else(BigUint::zero, |y| x >> y),
                    _ => return Err(unsupported(format!("the simproc `Fin.{op}`"))),
                };
                Some((n, v))
            }
        })
    }

    /// The operations of `BitVec` with a value in a `BitVec`: its width and the value.
    fn bits_op(&mut self, op: &str, a: &[Expr]) -> R<Option<Bits>> {
        let wide = || unsupported("a bit vector this wide");
        let width = |n: BigUint| n.to_usize().filter(|&w| w <= WIDEST).ok_or_else(wide);
        let last = a[a.len() - 1];
        Ok(match op {
            "reduceNeg" | "reduceNot" | "reduceAbs" | "reduceClz" | "reduceCpop" => {
                let Some(x) = self.bits_of(last)? else { return Ok(None) };
                let w = x.0;
                Some(match op {
                    "reduceNeg" => neg(&x),
                    "reduceNot" => (w, full(w) - 1u32 - x.1),
                    "reduceAbs" => if msb(&x) { neg(&x) } else { x },
                    "reduceClz" => (w, BigUint::from(w as u64 - x.1.bits()) % full(w)),
                    _ => (w, BigUint::from(x.1.count_ones()) % full(w)),
                })
            }
            "reduceSetWidth" | "reduceZeroExtend" | "reduceSignExtend" => {
                let (Some(x), Some(m)) = (self.bits_of(a[2])?, self.nat_of(a[1])) else { return Ok(None) };
                let m = width(m)?;
                Some((m, if op == "reduceSignExtend" { of_int(m, &to_int(&x)) } else { x.1 % full(m) }))
            }
            "reduceShiftLeft" | "reduceUShiftRight" | "reduceSShiftRight" | "reduceHShiftLeft" | "reduceHShiftRight" | "reduceRotateLeft" | "reduceRotateRight" => {
                let (Some(x), Some(i)) = (self.bits_of(a[a.len() - 2])?, self.nat_of(last)) else { return Ok(None) };
                let w = x.0;
                // A shift by the width or more empties the vector, or fills it with the sign.
                let at = i.to_usize().map_or(w, |i| i.min(w));
                let v = match op {
                    "reduceShiftLeft" | "reduceHShiftLeft" => (x.1 << at) % full(w),
                    "reduceUShiftRight" | "reduceHShiftRight" => x.1 >> at,
                    "reduceSShiftRight" => of_int(w, &to_int(&x).div_floor(&BigInt::from(full(at)))),
                    _ if w == 0 => x.1,
                    _ => {
                        let r = (i % BigUint::from(w)).to_usize().expect("a rotation below the width");
                        let r = if op == "reduceRotateLeft" { r } else { w - r };
                        (&x.1 << r) % full(w) | &x.1 >> (w - r)
                    }
                };
                Some((w, v))
            }
            "reduceAppend" => {
                let (Some(x), Some(y)) = (self.bits_of(a[4])?, self.bits_of(a[5])?) else { return Ok(None) };
                let w = width(BigUint::from(x.0 + y.0))?;
                Some((w, (x.1 << y.0) | y.1))
            }
            "reduceCast" | "reduceSetWidth'" => {
                let (Some(x), Some(m)) = (self.bits_of(a[3])?, self.nat_of(a[1])) else { return Ok(None) };
                let m = width(m)?;
                if op == "reduceSetWidth'" && x.0 > m {
                    return Ok(None);
                }
                Some((m, x.1 % full(m)))
            }
            "reduceOfInt" => {
                let (Some(n), Some(i)) = (self.nat_of(a[0]), self.int_of(a[1])) else { return Ok(None) };
                let n = width(n)?;
                Some((n, of_int(n, &i)))
            }
            "reduceOfNatClamp" => {
                let (Some(w), Some(n)) = (self.nat_of(a[0]), self.nat_of(a[1])) else { return Ok(None) };
                let w = width(w)?;
                Some((w, n.min(full(w) - 1u32)))
            }
            "reduceShiftLeftZeroExtend" => {
                let (Some(x), Some(m)) = (self.bits_of(a[1])?, self.nat_of(a[2])) else { return Ok(None) };
                let m = width(m)?;
                Some((width(BigUint::from(x.0 + m))?, x.1 << m))
            }
            "reduceExtractLsb'" => {
                let (Some(x), Some(start), Some(len)) = (self.bits_of(a[3])?, self.nat_of(a[1]), self.nat_of(a[2])) else { return Ok(None) };
                let len = width(len)?;
                Some((len, (x.1 >> start.to_usize().map_or(x.0, |s| s.min(x.0))) % full(len)))
            }
            "reduceExtractLsb" => {
                let (Some(x), Some(hi), Some(lo)) = (self.bits_of(a[3])?, self.nat_of(a[1]), self.nat_of(a[2])) else { return Ok(None) };
                let len = width(if hi > lo { hi - &lo } else { BigUint::zero() } + 1u32)?;
                Some((len, (x.1 >> lo.to_usize().map_or(x.0, |s| s.min(x.0))) % full(len)))
            }
            "reduceReplicate" => {
                let (Some(x), Some(i)) = (self.bits_of(a[2])?, self.nat_of(a[1])) else { return Ok(None) };
                let w = width(&i * BigUint::from(x.0))?;
                let mut v = BigUint::zero();
                if x.0 > 0 {
                    for _ in 0..w / x.0 {
                        v = (v << x.0) | &x.1;
                    }
                }
                Some((w, v))
            }
            "reduceAllOnes" => {
                let Some(n) = self.nat_of(a[0]) else { return Ok(None) };
                let n = width(n)?;
                Some((n, full(n) - 1u32))
            }
            "reduceBitVecOfFin" => {
                let (Some(w), Some((_, v))) = (self.m.eval_nat(a[0]), self.fin_of(a[1])?) else { return Ok(None) };
                let w = width(w)?;
                Some((w, v % full(w)))
            }
            _ => {
                let (Some(x), Some(y)) = (self.bits_of(a[a.len() - 2])?, self.bits_of(last)?) else { return Ok(None) };
                if x.0 != y.0 {
                    return Ok(None);
                }
                let Some(v) = binary(op, &x, &y) else { return Err(unsupported(format!("the simproc `BitVec.{op}`"))) };
                Some((x.0, v))
            }
        })
    }

    /// `getNatValue?`.
    fn nat_of(&mut self, e: Expr) -> Option<BigUint> {
        let e = self.m.st().strip_mdata(e);
        self.lit_nat_value(e)
    }

    /// `getIntValue?`.
    fn int_of(&mut self, e: Expr) -> Option<BigInt> {
        let e = self.m.st().strip_mdata(e);
        self.lit_int(e)
    }

    /// `getOfNatValue? e family`: the raw literal of a numeral of `family n`, with `n` the literal it reduces to.
    fn sized_literal(&mut self, e: Expr, family: &str) -> R<Option<(BigUint, BigUint)>> {
        let e = self.m.st().strip_mdata(e);
        let (head, a) = self.head_name_args(e);
        if head != "OfNat.ofNat" || a.len() != 3 {
            return Ok(None);
        }
        let ty = self.m.with_transparency(Transparency::Default, |m| m.whnf(a[0]))?;
        let (head, args) = self.head_name_args(ty);
        let raw = self.m.st().strip_mdata(a[1]);
        let (Some(v), true, &[n]) = (self.raw_nat_lit(raw), head == family, &args[..]) else { return Ok(None) };
        let n = self.m.with_transparency(Transparency::Default, |m| m.whnf(n))?;
        Ok(self.nat_of(n).map(|n| (n, v)))
    }

    /// `getFinValue?`: the bound and the value below it.
    fn fin_of(&mut self, e: Expr) -> R<Option<(BigUint, BigUint)>> {
        Ok(self.sized_literal(e, "Fin")?.filter(|(n, _)| !n.is_zero()).map(|(n, v)| {
            let v = v % &n;
            (n, v)
        }))
    }

    /// `getBitVecValue?`.
    fn bits_of(&mut self, e: Expr) -> R<Option<Bits>> {
        let e = self.m.st().strip_mdata(e);
        let (head, a) = self.head_name_args(e);
        let found = match (head.as_str(), a.len()) {
            ("BitVec.ofNat", 2) | ("BitVec.ofNatLT", 3) => self.nat_of(a[0]).zip(self.nat_of(a[1])),
            _ => self.sized_literal(e, "BitVec")?,
        };
        let Some((w, v)) = found else { return Ok(None) };
        match w.to_usize().filter(|&w| w <= WIDEST) {
            Some(w) => Ok(Some((w, v % full(w)))),
            None => Err(unsupported("a bit vector this wide")),
        }
    }

    /// `toExpr` on `Fin n`: `OfNat.ofNat (Fin n) v (Fin.instOfNat n (Nat.instNeZeroSucc (n - 1)) v)`.
    pub(super) fn fin_expr(&mut self, n: BigUint, v: BigUint) -> Expr {
        let raw = self.m.mk_nat_big(v);
        let size = self.nat_expr(n.clone());
        let fin = self.mk_const_app("Fin", &[], &[size]);
        let pred = self.nat_expr(n - 1u32);
        let nonzero = self.mk_const_app("Nat.instNeZeroSucc", &[], &[pred]);
        let inst = self.mk_const_app("Fin.instOfNat", &[], &[size, nonzero, raw]);
        self.mk_const_app("OfNat.ofNat", &[LevelStore::ZERO], &[fin, raw, inst])
    }

    fn eval_prop_step(&mut self, e: Expr, b: bool) -> R<Step> {
        Ok(self.eval_prop(e, b)?.map_or(Step::Continue(None), Step::Done))
    }
}
