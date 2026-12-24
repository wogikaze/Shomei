//! Lean's own simprocs on the literals of the signed integers of a fixed width (`BuiltinSimprocs/SInt.lean`):
//! `Int8` to `Int64` computed, and of `ISize` what holds on every platform; and those on array literals
//! (`BuiltinSimprocs/Array.lean`).

use super::Elab;
use super::lean_meta::unsupported;
use super::simp::{SRes, Step};
use crate::core::Core;
use crate::expr::Expr;
use crate::level::LevelStore;
use crate::meta::{R, Transparency};
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};

/// The width of a family of these simprocs; none for `ISize`.
fn width_of(family: &str) -> Option<Option<u32>> {
    Some(match family {
        "Int8" => Some(8),
        "Int16" => Some(16),
        "Int32" => Some(32),
        "Int64" => Some(64),
        "ISize" => None,
        _ => return None,
    })
}

/// Whether the simproc is one of this file.
pub(super) fn is_sint_proc(proc: &str) -> bool {
    proc.split_once('.').is_some_and(|(family, op)| width_of(family).is_some() && !op.contains('.'))
}

/// The value in `w` bits, with its sign.
fn wrap(w: u32, v: &BigInt) -> i128 {
    let modulus = BigInt::one() << w;
    let r = v.mod_floor(&modulus).to_i128().expect("a value of 64 bits at most");
    if r >> (w - 1) == 0 { r } else { r - (1 << w) }
}

/// The operations on two literals, with the function each is of.
fn binary(w: u32, op: &str, x: i128, y: i128) -> Option<(&'static str, i128)> {
    let shift = y.mod_floor(&i128::from(w));
    let (function, v) = match op {
        "reduceAdd" => ("HAdd.hAdd", x + y),
        "reduceMul" => ("HMul.hMul", x * y),
        "reduceSub" => ("HSub.hSub", x - y),
        "reduceDiv" => ("HDiv.hDiv", if y == 0 { 0 } else { x / y }),
        "reduceMod" => ("HMod.hMod", if y == 0 { x } else { x % y }),
        "reduceAnd" => ("HAnd.hAnd", x & y),
        "reduceOr" => ("HOr.hOr", x | y),
        "reduceXor" => ("HXor.hXor", x ^ y),
        "reduceShiftLeft" => ("HShiftLeft.hShiftLeft", (x & ((1 << w) - 1)) << shift.min(63) & ((1 << w) - 1)),
        "reduceShiftRight" => ("HShiftRight.hShiftRight", x >> shift),
        _ => return None,
    };
    Some((function, wrap(w, &BigInt::from(v))))
}

/// The comparisons, with the function each is of and its number of arguments.
fn compare(op: &str, x: i128, y: i128) -> Option<(&'static str, usize, bool)> {
    Some(match op {
        "reduceLT" => ("LT.lt", 4, x < y),
        "reduceLE" => ("LE.le", 4, x <= y),
        "reduceGT" => ("GT.gt", 4, x > y),
        "reduceGE" => ("GE.ge", 4, x >= y),
        "reduceEq" => ("Eq", 3, x == y),
        "reduceNe" => ("Ne", 3, x != y),
        "reduceBEq" => ("BEq.beq", 4, x == y),
        "reduceBNe" => ("bne", 4, x != y),
        _ => return None,
    })
}

impl<C: Core> Elab<C> {
    /// Lean's simproc `proc` on `e`.
    pub(super) fn sint_proc(&mut self, proc: &str, e: Expr) -> R<Step> {
        let pass = Ok(Step::Continue(None));
        let done = |e: Expr| Ok(Step::Done(SRes::same(e)));
        let (family, op) = proc.split_once('.').expect("a simproc of a family");
        let (head, a) = self.head_name_args(e);
        let Some(w) = width_of(family).expect("a signed integer type") else {
            return self.isize_proc(op, &head, &a);
        };
        // The functions of the type itself.
        let own = head.strip_prefix(family).and_then(|h| h.strip_prefix('.'));
        match (op, a.len()) {
            ("reduceNeg", 3) if head == "Neg.neg" => {
                let (inner, args) = self.head_name_args(a[2]);
                if inner == "OfNat.ofNat" && args.len() == 3 {
                    return done(e);
                }
                match self.sint_of(family, w, a[2])? {
                    Some(v) => done(self.sint_expr(family, wrap(w, &-BigInt::from(v)))),
                    None => pass,
                }
            }
            ("reduceNot", 3) if head == "Complement.complement" => match self.sint_of(family, w, a[2])? {
                Some(v) => done(self.sint_expr(family, !v)),
                None => pass,
            },
            ("reduceOfIntLE", 3) if own == Some("ofIntLE") => self.sint_of_int(family, w, a[0]),
            ("reduceOfInt", 1) if own == Some("ofInt") => self.sint_of_int(family, w, a[0]),
            ("reduceOfNat", 1) if own == Some("ofNat") => {
                let n = self.m.st().strip_mdata(a[0]);
                match self.lit_nat_value(n) {
                    Some(n) => done(self.sint_expr(family, wrap(w, &BigInt::from(n)))),
                    None => pass,
                }
            }
            ("reduceToInt", 1) if own == Some("toInt") => match self.sint_of(family, w, a[0])? {
                Some(v) => done(self.int_lit_expr(BigInt::from(v))),
                None => pass,
            },
            ("reduceToNatClampNeg", 1) if own == Some("toNatClampNeg") => match self.sint_of(family, w, a[0])? {
                Some(v) => {
                    let v = v.max(0).to_u64().expect("a value of 63 bits at most");
                    done(self.nat_expr(BigUint::from(v)))
                }
                None => pass,
            },
            ("isValue", 3) if head == "OfNat.ofNat" => done(e),
            (_, 3 | 4 | 6) => {
                let known = compare(op, 0, 0).map(|(f, n, _)| (f, n)).or_else(|| binary(w, op, 0, 0).map(|(f, _)| (f, 6)));
                if known != Some((head.as_str(), a.len())) {
                    return pass;
                }
                let Some(x) = self.sint_of(family, w, a[a.len() - 2])? else { return pass };
                let Some(y) = self.sint_of(family, w, a[a.len() - 1])? else { return pass };
                if let Some((_, v)) = binary(w, op, x, y) {
                    return done(self.sint_expr(family, v));
                }
                let (.., b) = compare(op, x, y).expect("a comparison");
                if matches!(op, "reduceBEq" | "reduceBNe") {
                    return done(self.bool_expr(b));
                }
                Ok(self.eval_prop(e, b)?.map_or(Step::Continue(None), Step::Done))
            }
            _ => pass,
        }
    }

    /// `Array.reduceGetElem`, `reduceGetElem?` and `reduceGetElem!`: an entry of `#[a, b, …]` at a literal.
    pub(super) fn array_proc(&mut self, proc: &str, e: Expr) -> R<Step> {
        let pass = Ok(Step::Continue(None));
        let (head, a) = self.head_name_args(e);
        let (function, arity, at) = match proc {
            "Array.reduceGetElem" => ("GetElem.getElem", 8, 5),
            "Array.reduceGetElem?" => ("GetElem?.getElem?", 7, 5),
            "Array.reduceGetElem!" => ("GetElem?.getElem!", 8, 6),
            _ => return Err(unsupported(format!("the simproc `{proc}`"))),
        };
        if head != function || a.len() != arity {
            return pass;
        }
        let n = self.m.st().strip_mdata(a[at + 1]);
        let Some(n) = self.lit_nat_value(n) else { return pass };
        let xs = self.m.instantiate_mvars(a[at]);
        let xs = self.m.st().strip_mdata(xs);
        let (head, args) = self.head_name_args(xs);
        if head != "List.toArray" || args.len() != 2 {
            return pass;
        }
        let (mut list, mut items) = (self.m.st().strip_mdata(args[1]), Vec::new());
        loop {
            let (head, args) = self.head_name_args(list);
            match (head.as_str(), &args[..]) {
                ("List.nil", [_]) => break,
                ("List.cons", &[_, x, rest]) => {
                    items.push(x);
                    list = rest;
                }
                _ => return pass,
            }
        }
        let item = n.to_usize().and_then(|n| items.get(n).copied());
        let value = match (proc, item) {
            ("Array.reduceGetElem?", item) => {
                let u = self.dec_level_of(a[2])?;
                match item {
                    Some(x) => self.mk_const_app("Option.some", &[u], &[a[2], x]),
                    None => self.mk_const_app("Option.none", &[u], &[a[2]]),
                }
            }
            (_, Some(x)) => x,
            ("Array.reduceGetElem!", None) => {
                let default = self.m.n("Inhabited.default");
                self.mk_app_opt_m(default, &[Some(a[2]), None])?
            }
            _ => return Err(unsupported("an entry past the end of an array literal")),
        };
        Ok(Step::Done(SRes::same(value)))
    }

    fn sint_of_int(&mut self, family: &str, w: u32, i: Expr) -> R<Step> {
        let i = self.m.st().strip_mdata(i);
        Ok(match self.lit_int(i) {
            Some(i) => Step::Done(SRes::same(self.sint_expr(family, wrap(w, &i)))),
            None => Step::Continue(None),
        })
    }

    /// `getOfNatValue?` for a type without parameters.
    fn numeral_of(&mut self, family: &str, e: Expr) -> R<Option<BigUint>> {
        let e = self.m.st().strip_mdata(e);
        let (head, a) = self.head_name_args(e);
        if head != "OfNat.ofNat" || a.len() != 3 {
            return Ok(None);
        }
        let ty = self.m.with_transparency(Transparency::Default, |m| m.whnf(a[0]))?;
        if self.head_name_args(ty).0 != family {
            return Ok(None);
        }
        let raw = self.m.st().strip_mdata(a[1]);
        Ok(self.raw_nat_lit(raw))
    }

    /// `fromExpr`: a numeral, or the negation of one, and whether it is negated.
    fn signed_numeral(&mut self, family: &str, e: Expr) -> R<Option<(bool, BigUint)>> {
        if let Some(n) = self.numeral_of(family, e)? {
            return Ok(Some((false, n)));
        }
        let e = self.m.st().strip_mdata(e);
        let (head, a) = self.head_name_args(e);
        if head != "Neg.neg" || a.len() != 3 {
            return Ok(None);
        }
        Ok(self.numeral_of(family, a[2])?.map(|n| (true, n)))
    }

    fn sint_of(&mut self, family: &str, w: u32, e: Expr) -> R<Option<i128>> {
        Ok(self.signed_numeral(family, e)?.map(|(negative, n)| {
            let n = BigInt::from(n);
            wrap(w, &if negative { -n } else { n })
        }))
    }

    /// `toExpr` on a signed integer.
    fn sint_expr(&mut self, family: &str, v: i128) -> Expr {
        let ty = self.mk_const_app(family, &[], &[]);
        let raw = self.m.mk_nat_big(BigUint::from(v.unsigned_abs()));
        let inst = self.mk_const_app(&format!("{family}.instOfNat"), &[], &[raw]);
        let n = self.mk_const_app("OfNat.ofNat", &[LevelStore::ZERO], &[ty, raw, inst]);
        if v >= 0 {
            return n;
        }
        let neg = self.mk_const_app(&format!("{family}.instNeg"), &[], &[]);
        self.mk_const_app("Neg.neg", &[LevelStore::ZERO], &[ty, neg, n])
    }

    /// `ISize.reduceToNatClampNeg` and `ISize.reduceToInt`: of a literal that 32 bits hold.
    fn isize_proc(&mut self, op: &str, head: &str, a: &[Expr]) -> R<Step> {
        let clamp = match op {
            "reduceToNatClampNeg" => true,
            "reduceToInt" => false,
            _ => return Err(unsupported(format!("the simproc `ISize.{op}`"))),
        };
        if head != if clamp { "ISize.toNatClampNeg" } else { "ISize.toInt" } || a.len() != 1 {
            return Ok(Step::Continue(None));
        }
        let Some((negative, n)) = self.signed_numeral("ISize", a[0])? else { return Ok(Step::Continue(None)) };
        let bound = BigUint::one() << 31;
        if if negative { n > bound } else { n >= bound } {
            return Ok(Step::Continue(None));
        }
        let (lit, bound) = (self.nat_expr(n.clone()), self.nat_expr(bound));
        let holds = self.mk_app_m(if negative { "LE.le" } else { "LT.lt" }, &[lit, bound])?;
        let holds = self.decide_proof(holds)?;
        let lemma = match (clamp, negative) {
            (true, false) => "ISize.toNatClampNeg_ofNat_of_lt",
            (true, true) => "ISize.toNatClampNeg_neg_ofNat_of_le",
            (false, false) => "ISize.toInt_ofNat_of_lt",
            (false, true) => "ISize.toInt_neg_ofNat_of_le",
        };
        let proof = self.mk_const_app(lemma, &[], &[lit, holds]);
        let value = match (clamp, negative) {
            (true, true) => self.nat_expr(BigUint::zero()),
            (true, false) => lit,
            (false, _) => {
                let n = BigInt::from(n);
                self.int_lit_expr(if negative { -n } else { n })
            }
        };
        Ok(Step::Done(SRes::new(value, Some(proof))))
    }
}
