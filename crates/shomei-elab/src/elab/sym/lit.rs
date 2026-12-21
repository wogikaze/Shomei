//! Lean's `Sym.LitValues` and `Sym.Offset`: literal values read off terms in canonical form (no reduction), and
//! `Nat` terms as a base plus a constant offset.
#![forbid(unsafe_code)]
use super::SymState;
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{E, Expr};
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;

/// Lean's `Offset`: the literal `k`, or `e + k`.
#[derive(Clone, Debug)]
pub enum Offset {
    Num(BigUint),
    Add(Expr, BigUint),
}

impl Offset {
    fn add(self, k: BigUint) -> Offset {
        match self {
            Offset::Num(n) => Offset::Num(n + k),
            Offset::Add(e, n) => Offset::Add(e, n + k),
        }
    }
}

impl<C: Core> Elab<C> {
    /// A raw natural number literal's value.
    pub(in crate::elab) fn sym_raw_nat(&self, e: Expr) -> Option<BigUint> {
        match self.m.st_ref().get(e) {
            E::Nat(k) => Some(BigUint::from(k)),
            E::BigNat(i) => Some(self.m.st_ref().ex.bignats[i as usize].clone()),
            _ => None,
        }
    }

    /// A raw natural number literal.
    pub(in crate::elab) fn mk_raw_nat(&mut self, n: BigUint) -> Expr {
        self.m.mk_nat_big(n)
    }

    /// Lean's `getNatValue?`: `OfNat.ofNat _ n _` with `n` a raw literal.
    pub(in crate::elab) fn sym_nat_value(&mut self, s: &SymState, e: Expr) -> Option<BigUint> {
        let args = self.match_app(e, s.ns.of_nat, 3)?;
        self.sym_raw_nat(args[1])
    }

    /// Lean's `getIntValue?`: `-n` or `n` for a natural number value `n`.
    pub(in crate::elab) fn sym_int_value(&mut self, s: &SymState, e: Expr) -> Option<BigInt> {
        if let Some(args) = self.match_app(e, s.ns.neg, 3) {
            let v = self.sym_nat_value(s, args[2])?;
            return Some(-BigInt::from(v));
        }
        self.sym_nat_value(s, e).map(BigInt::from)
    }

    /// Lean's `getBitVecValue?`: the width and the value modulo `2^width`.
    pub(in crate::elab) fn sym_bitvec_value(&mut self, s: &SymState, e: Expr) -> Option<(BigUint, BigUint)> {
        let modulo = |n: &BigUint, v: BigUint| -> BigUint {
            match u32::try_from(n.clone()) {
                Ok(w) => v % (BigUint::from(1u32) << w),
                Err(_) => v,
            }
        };
        if let Some(args) = self.match_app(e, s.ns.bitvec_of_nat, 2) {
            let n = self.sym_nat_value(s, args[0])?;
            let v = self.sym_nat_value(s, args[1])?;
            let v = modulo(&n, v);
            return Some((n, v));
        }
        if let Some(args) = self.match_app(e, s.ns.bitvec_of_nat_lt, 3) {
            let n = self.sym_nat_value(s, args[0])?;
            let v = self.sym_nat_value(s, args[1])?;
            let v = modulo(&n, v);
            return Some((n, v));
        }
        if let Some(args) = self.match_app(e, s.ns.of_nat, 3) {
            let ty = self.match_app(args[0], s.ns.bitvec, 1)?;
            let n = self.sym_nat_value(s, ty[0])?;
            let v = self.sym_raw_nat(args[1])?;
            let v = modulo(&n, v);
            return Some((n, v));
        }
        None
    }

    /// Lean's `getFinValue?`: `OfNat.ofNat (Fin n) v _` with `n ≠ 0`, as `(n, v % n)`.
    pub(in crate::elab) fn sym_fin_value(&mut self, s: &SymState, e: Expr) -> Option<(BigUint, BigUint)> {
        let args = self.match_app(e, s.ns.of_nat, 3)?;
        let ty = self.match_app(args[0], s.ns.fin, 1)?;
        let n = self.sym_nat_value(s, ty[0])?;
        let v = self.sym_raw_nat(args[1])?;
        if n.is_zero() {
            return None;
        }
        let v = &v % &n;
        Some((n, v))
    }

    /// Lean's `getCharValue?`: `Char.ofNat n` with `n` a raw literal, as the character's code (`Char.ofNat`'s value).
    pub(in crate::elab) fn sym_char_value(&mut self, s: &SymState, e: Expr) -> Option<u32> {
        let args = self.match_app(e, s.ns.char_of_nat, 1)?;
        let n = self.sym_raw_nat(args[0])?;
        let n = u32::try_from(n).unwrap_or(0);
        let valid = n < 0xd800 || (0xdfff < n && n < 0x110000);
        Some(if valid { n } else { 0 })
    }

    /// Lean's `getStringValue?`: a string literal.
    pub(in crate::elab) fn sym_string_value(&self, e: Expr) -> Option<String> {
        match self.m.st_ref().get(e) {
            E::Str(i) => Some(self.m.st_ref().ex.strs[i as usize].to_string()),
            _ => None,
        }
    }

    /// Lean's `getBoolValue?`: `Bool.true` or `Bool.false` (no universe levels).
    pub(in crate::elab) fn sym_bool_value(&self, s: &SymState, e: Expr) -> Option<bool> {
        match self.m.st_ref().get(e) {
            E::Const(c, us) if self.m.st_ref().lv.list_get(us).is_empty() => {
                if c == s.ns.bool_true {
                    Some(true)
                } else if c == s.ns.bool_false {
                    Some(false)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Cbv's `isVal`: a ground literal of a builtin type (`Nat`, `String`, `Int`, `BitVec`, `Fin`, `Char`, the fixed
    /// width integers).
    pub(in crate::elab) fn sym_is_val(&mut self, s: &SymState, e: Expr) -> bool {
        self.sym_nat_value(s, e).is_some()
            || self.sym_string_value(e).is_some()
            || self.sym_int_value(s, e).is_some()
            || self.sym_bitvec_value(s, e).is_some()
            || self.sym_char_value(s, e).is_some()
    }

    // Offsets.

    /// `Sym.Offset`'s `evalNat?`: a closed `Nat` term built from literals and the arithmetic operations.
    fn sym_eval_nat(&mut self, s: &SymState, e: Expr) -> Option<BigUint> {
        match self.m.st_ref().get(e) {
            E::Nat(_) | E::BigNat(_) => self.sym_raw_nat(e),
            E::MData(_, b) => self.sym_eval_nat(s, b),
            E::Const(c, _) if c == s.ns.nat_zero => Some(BigUint::zero()),
            E::App(..) | E::MVar(_) => {
                let ns = &s.ns;
                if let Some(a) = self.match_app(e, ns.of_nat, 3) {
                    return self.sym_eval_nat(s, a[1]);
                }
                if let Some(a) = self.match_app(e, ns.nat_succ, 1) {
                    return Some(self.sym_eval_nat(s, a[0])? + 1u32);
                }
                for (op, k) in [(ns.hadd, 0), (ns.hsub, 1), (ns.hmul, 2), (ns.hdiv, 3), (ns.hmod, 4)] {
                    if let Some(a) = self.match_app(e, op, 6) {
                        let x = self.sym_eval_nat(s, a[4])?;
                        let y = self.sym_eval_nat(s, a[5])?;
                        return Some(match k {
                            0 => x + y,
                            1 => if x >= y { x - y } else { BigUint::zero() },
                            2 => x * y,
                            3 => if y.is_zero() { BigUint::zero() } else { x / y },
                            _ => if y.is_zero() { x } else { x % y },
                        });
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Lean's `isOffset?`: `Nat.succ a` or `a + k` (at `Nat`) for a numeral `k`.
    pub(in crate::elab) fn sym_is_offset(&mut self, s: &SymState, e: Expr) -> Option<Offset> {
        if let Some(a) = self.match_app(e, s.ns.nat_succ, 1) {
            return Some(self.sym_offset_get(s, a[0]).add(BigUint::from(1u32)));
        }
        if let Some(a) = self.match_app(e, s.ns.hadd, 6) {
            if !self.m.st_ref().is_const_of(a[0], s.ns.nat) {
                return None;
            }
            let n = self.sym_eval_nat(s, a[5])?;
            return Some(self.sym_offset_get(s, a[4]).add(n));
        }
        None
    }

    fn sym_offset_get(&mut self, s: &SymState, e: Expr) -> Offset {
        self.sym_is_offset(s, e).unwrap_or_else(|| Offset::Add(e, BigUint::zero()))
    }

    /// Lean's `isOffset?'`: `isOffset?` when the head is `Nat.succ` or `HAdd.hAdd`.
    pub(in crate::elab) fn sym_is_offset_head(&mut self, s: &SymState, c: crate::name::Name, p: Expr) -> Option<Offset> {
        if c != s.ns.nat_succ && c != s.ns.hadd {
            return None;
        }
        self.sym_is_offset(s, p)
    }

    /// Lean's `isOffset`.
    pub(in crate::elab) fn sym_is_offset_bool(&mut self, s: &SymState, e: Expr) -> bool {
        if self.match_app(e, s.ns.nat_succ, 1).is_some() {
            return true;
        }
        if let Some(a) = self.match_app(e, s.ns.hadd, 6) {
            return self.m.st_ref().is_const_of(a[0], s.ns.nat) && self.sym_eval_nat(s, a[5]).is_some();
        }
        false
    }

    /// Lean's `toOffset`.
    pub(in crate::elab) fn sym_to_offset(&mut self, s: &SymState, e: Expr) -> Offset {
        if let Some(a) = self.match_app(e, s.ns.nat_succ, 1) {
            return self.sym_to_offset(s, a[0]).add(BigUint::from(1u32));
        }
        if let Some(a) = self.match_app(e, s.ns.hadd, 6) {
            let Some(n) = self.sym_nat_value(s, a[5]) else { return Offset::Add(e, BigUint::zero()) };
            return self.sym_to_offset(s, a[4]).add(n);
        }
        if let Some(a) = self.match_app(e, s.ns.of_nat, 3) {
            return match self.sym_raw_nat(a[1]) {
                Some(n) => Offset::Num(n),
                None => Offset::Add(e, BigUint::zero()),
            };
        }
        Offset::Add(e, BigUint::zero())
    }

    /// `Sym.Offset`'s `isNatValue?`: the value of a `Nat` numeral or arithmetic term (`isNatExpr`, then `evalNat?`).
    pub(in crate::elab) fn sym_is_nat_value(&mut self, s: &SymState, e: Expr) -> Option<BigUint> {
        let ns = &s.ns;
        let is_nat = |me: &Self, t: Expr| me.m.st_ref().is_const_of(t, ns.nat);
        let nat_expr = if let Some(a) = self.match_app(e, ns.of_nat, 3) {
            is_nat(self, a[0])
        } else if self.match_app(e, ns.nat_succ, 1).is_some() {
            true
        } else {
            let mut r = false;
            for op in [ns.hadd, ns.hsub, ns.hmul, ns.hdiv, ns.hmod] {
                if let Some(a) = self.match_app(e, op, 6) {
                    r = is_nat(self, a[2]);
                    break;
                }
            }
            r
        };
        if nat_expr { self.sym_eval_nat(s, e) } else { None }
    }

    /// `n : Nat` as Lean's `mkNatLit`: `@OfNat.ofNat Nat n (instOfNatNat n)`.
    pub(in crate::elab) fn sym_mk_nat_lit(&mut self, n: BigUint) -> Expr {
        let raw = self.mk_raw_nat(n);
        let nat = self.m.k().nat;
        let nat = self.m.st().cnst(nat, &[]);
        let inst = self.m.n("instOfNatNat");
        let inst = self.m.st().cnst(inst, &[]);
        let inst = self.m.st().app(inst, raw);
        let of_nat = self.m.n("OfNat.ofNat");
        let zero = crate::level::Level(0);
        let f = self.m.st().cnst(of_nat, &[zero]);
        self.m.st().apps(f, &[nat, raw, inst])
    }

    /// Lean's `mkNatAdd a b`: `@HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a b`.
    pub(in crate::elab) fn sym_mk_nat_add(&mut self, a: Expr, b: Expr) -> Expr {
        let nat = self.m.k().nat;
        let nat = self.m.st().cnst(nat, &[]);
        let zero = crate::level::Level(0);
        let add = self.m.n("instAddNat");
        let add = self.m.st().cnst(add, &[]);
        let hadd_i = self.m.n("instHAdd");
        let hadd_i = self.m.st().cnst(hadd_i, &[zero]);
        let inst = self.m.st().apps(hadd_i, &[nat, add]);
        let hadd = self.m.n("HAdd.hAdd");
        let hadd = self.m.st().cnst(hadd, &[zero, zero, zero]);
        self.m.st().apps(hadd, &[nat, nat, nat, inst, a, b])
    }
}
