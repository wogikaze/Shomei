//! `Mathlib/Tactic/NormNum/BigOperators.lean`: sums and products over a finset written out, element by element.
//!
//! The elements and what is left of the set are the terms Mathlib's code takes from its lemmas; the proofs that the
//! set is the element put into the rest are Shomei's own.

use super::extensions::Op;
use super::result::{NRes, Ty};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{E, Expr};
use crate::level::LevelStore;
use crate::meta::{MKind, R};

/// `ProveNilOrConsResult`, `ProveZeroOrConsResult`: a proof that the collection is empty, or its first element, the
/// rest, and the proof that it is the one put into the other.
enum Split {
    Empty(Expr),
    Cons(Expr, Expr, Expr),
}

/// `ProveEmptyOrConsResult`: as [`Split`], with the proof that the element is not in the rest.
enum SetSplit {
    Empty(Expr),
    Cons { a: Expr, rest: Expr, new: Expr, pf: Expr },
}

impl<C: Core> Elab<C> {
    /// `evalFinsetSum` and `evalFinsetProd`.
    pub(super) fn nn_finset_op(&mut self, t: Ty, e: Expr, op: Op) -> R<NRes> {
        let (name, empty, cons) = match op {
            Op::Mul => ("Finset.prod", "Finset.prod_empty", "Finset.prod_cons"),
            _ => ("Finset.sum", "Finset.sum_empty", "Finset.sum_cons"),
        };
        let e = self.m.whnf_r(e)?;
        let (head, args) = self.head_name_args(e);
        let &[alpha, beta, _, s, f] = &args[..] else { return self.nn_fail() };
        if head != name || !self.with_new_mctx_depth(|me| me.m.is_def_eq(t.ty, beta))? {
            return self.nn_fail();
        }
        let sort = self.m.infer(alpha)?;
        let E::Sort(l) = self.m.st_ref().get(sort) else { return self.nn_fail() };
        let Some(v) = self.level_dec(l) else { return self.nn_fail() };
        let elem = Ty { u: v, ty: alpha };
        let comm = self.nn_synth("CommSemiring", t)?;
        let semiring = self.mk_const_app("CommSemiring.toSemiring", &[t.u], &[t.ty, comm]);
        let monoid = if op == Op::Mul {
            self.mk_const_app("CommSemiring.toCommMonoid", &[t.u], &[t.ty, comm])
        } else {
            self.mk_const_app("Semiring.toAddCommMonoid", &[t.u], &[t.ty, semiring])
        };
        let big = self.mk_const_app(name, &[v, t.u], &[alpha, t.ty, monoid]);
        let base = {
            let inst = self.semiring_amo(t, semiring);
            let lit = self.m.st().nat_lit(u64::from(op == Op::Mul));
            NRes::Nat { inst, lit, p: self.nn(empty, &[t.u, v], &[t.ty, alpha, comm, f]) }
        };
        let (cls, wrap, of) = if op == Op::Mul { ("HMul.hMul", "instHMul", "Mul") } else { ("HAdd.hAdd", "instHAdd", "Add") };
        let binary = self.hop(t, cls, wrap, of, "Semiring", semiring)?;
        // The elements in turn, each evaluated before the set is looked at further.
        let mut s = s;
        let mut steps = Vec::new();
        let mut res = loop {
            match self.split_finset(elem, s)? {
                SetSplit::Empty(pf) => break self.nn_over_set(t, elem, big, f, base, pf)?,
                SetSplit::Cons { a, rest, new, pf } => {
                    let fa = self.m.st().beta(f, &[a]);
                    let ra = self.nn_derive(t, fa)?;
                    steps.push((a, rest, new, pf, ra));
                    s = rest;
                }
            }
        };
        for (a, rest, new, pf, ra) in steps.into_iter().rev() {
            let fa = self.m.st().app(f, a);
            let sum = self.m.st().apps(big, &[rest, f]);
            let given = (op == Op::Mul).then_some(semiring);
            let both = self.nn_binary(op, t, binary, (fa, &ra), (sum, &res), given)?;
            let cons = self.mk_const_app(cons, &[v, t.u], &[alpha, t.ty, rest, a, monoid, f, new]);
            let set = self.mk_const_app("Finset.cons", &[v], &[alpha, a, rest, new]);
            let whole = self.m.st().apps(big, &[set, f]);
            let value = self.m.st().apps(binary, &[fa, sum]);
            let both = self.nn_transport(t, whole, value, cons, both)?;
            res = self.nn_over_set(t, elem, big, f, both, pf)?;
        }
        Ok(res)
    }

    /// `Result.eq_trans` along `big s f = big s' f`, by `pf : s = s'`.
    fn nn_over_set(&mut self, t: Ty, elem: Ty, big: Expr, f: Expr, r: NRes, pf: Expr) -> R<NRes> {
        let ty = self.m.infer(pf)?;
        let args = self.head_name_args(ty).1;
        let &[set, s, s2] = &args[..] else { return self.nn_fail() };
        let x = self.m.st().bvar(0);
        let body = self.m.st().apps(big, &[x, f]);
        let name = self.m.n("s");
        let g = self.m.st().lam(name, crate::expr::BI::Default, set, body);
        let one = |me: &mut Self, u| me.m.st().lv.succ(u);
        let (v1, u1) = (one(self, elem.u), one(self, t.u));
        let eq = self.mk_const_app("congrArg", &[v1, u1], &[set, t.ty, s, s2, g, pf]);
        let (a, b) = (self.m.st().apps(big, &[s, f]), self.m.st().apps(big, &[s2, f]));
        self.nn_transport(t, a, b, eq, r)
    }

    /// `Result.eq_trans`: what `r` says of `b` said of `a`, by `eq : a = b`.
    pub(super) fn nn_transport(&mut self, t: Ty, a: Expr, b: Expr, eq: Expr, r: NRes) -> R<NRes> {
        let mut over = |p: Expr| -> R<Expr> {
            let ty = self.m.infer(p)?;
            let (h, mut args) = {
                let (h, args) = self.m.st_ref().app_args(ty);
                (h, args.to_vec())
            };
            if args.len() < 4 {
                return self.nn_fail();
            }
            args[2] = self.m.st().bvar(0);
            let body = self.m.st().apps(h, &args);
            let name = self.m.n("x");
            let motive = self.m.st().lam(name, crate::expr::BI::Default, t.ty, body);
            let u1 = self.m.st().lv.succ(t.u);
            let back = self.mk_const_app("Eq.symm", &[u1], &[t.ty, a, b, eq]);
            Ok(self.mk_const_app("Eq.ndrec", &[LevelStore::ZERO, u1], &[t.ty, b, motive, p, a, back]))
        };
        Ok(match r {
            NRes::Bool(..) => return self.nn_fail(),
            NRes::Nat { inst, lit, p } => NRes::Nat { inst, lit, p: over(p)? },
            NRes::NegNat { inst, lit, p } => NRes::NegNat { inst, lit, p: over(p)? },
            NRes::NNRat { inst, q, n, d, p } => NRes::NNRat { inst, q, n, d, p: over(p)? },
            NRes::NegNNRat { inst, q, n, d, p } => NRes::NegNNRat { inst, q, n, d, p: over(p)? },
        })
    }

    /// The element and the rest that a lemma `… = a :: rest` names.
    fn cons_of_lemma(&mut self, pf: Expr) -> R<Split> {
        let ty = self.m.infer(pf)?;
        let rhs = self.head_name_args(ty).1.last().copied();
        let Some(rhs) = rhs else { return self.nn_fail() };
        let &[_, a, rest] = &self.head_name_args(rhs).1[..] else { return self.nn_fail() };
        Ok(Split::Cons(a, rest, pf))
    }

    /// `n - 1` of a raw literal, unless it is zero.
    fn lit_pred(&mut self, n: Expr) -> Option<Expr> {
        let v = self.lit_of(n);
        (v != num_bigint::BigUint::default()).then(|| self.m.mk_nat_big(v - 1u32))
    }

    /// `List.proveNilOrCons`.
    fn split_list(&mut self, t: Ty, s: Expr) -> R<Split> {
        let (head, a) = self.head_name_args(s);
        Ok(match (head.as_str(), &a[..]) {
            ("EmptyCollection.emptyCollection" | "List.nil", _) => {
                let list = self.mk_const_app("List", &[t.u], &[t.ty]);
                Split::Empty(self.refl_at(Ty { u: t.u, ty: list }, s))
            }
            ("List.cons", &[_, x, rest]) => {
                let list = self.mk_const_app("List", &[t.u], &[t.ty]);
                Split::Cons(x, rest, self.refl_at(Ty { u: t.u, ty: list }, s))
            }
            ("List.range", &[n]) => {
                let (nn, pn) = self.derive_nat(n)?;
                match self.lit_pred(nn) {
                    None => Split::Empty(self.mk_const_app("Mathlib.Meta.List.range_zero'", &[], &[n, pn])),
                    Some(k) => {
                        let h = self.refl_nat(nn);
                        let pf = self.mk_const_app("Mathlib.Meta.List.range_succ_eq_map'", &[], &[n, nn, k, pn, h]);
                        self.cons_of_lemma(pf)?
                    }
                }
            }
            ("List.finRange", &[n]) => {
                // `Nat.unifyZeroOrSucc`: by definitional equality.
                let zero = self.mk_nat_lit_of(0);
                if self.m.is_def_eq(n, zero)? {
                    Split::Empty(self.mk_const_app("List.finRange_zero", &[], &[]))
                } else {
                    let nat = self.mk_const_app("Nat", &[], &[]);
                    let k = self.m.new_mvar(nat, MKind::Natural);
                    let succ = self.mk_const_app("Nat.succ", &[], &[k]);
                    if !self.m.is_def_eq(n, succ)? {
                        return self.nn_fail();
                    }
                    let value = self.m.instantiate_mvars(k);
                    if value == k {
                        return self.nn_fail();
                    }
                    let pf = self.mk_const_app("List.finRange_succ", &[], &[value]);
                    self.cons_of_lemma(pf)?
                }
            }
            ("List.map", &[from, _, f, xs]) => {
                let from = self.nn_type(from)?;
                let split = self.split_list(from, xs)?;
                let map = {
                    let part = self.m.st_ref().app_args(s).0;
                    self.m.st().apps(part, &[from.ty, t.ty, f])
                };
                match split {
                    Split::Empty(pf) => Split::Empty(self.mk_congr_arg(map, pf)?),
                    Split::Cons(x, rest, pf) => {
                        let (x, rest) = (self.m.st().app(f, x), self.m.st().app(map, rest));
                        Split::Cons(x, rest, self.mk_congr_arg(map, pf)?)
                    }
                }
            }
            _ => return self.nn_fail(),
        })
    }

    /// `Multiset.proveZeroOrCons`.
    fn split_multiset(&mut self, t: Ty, s: Expr) -> R<Split> {
        let (head, a) = self.head_name_args(s);
        let refl = |me: &mut Self| {
            let ty = me.mk_const_app("Multiset", &[t.u], &[t.ty]);
            me.refl_at(Ty { u: t.u, ty }, s)
        };
        Ok(match (head.as_str(), &a[..]) {
            ("EmptyCollection.emptyCollection" | "Zero.zero", _) => Split::Empty(refl(self)),
            ("Multiset.cons", &[_, x, rest]) => Split::Cons(x, rest, refl(self)),
            ("Multiset.ofList", &[_, list]) => {
                let of = self.mk_const_app("Multiset.ofList", &[t.u], &[t.ty]);
                match self.split_list(t, list)? {
                    Split::Empty(pf) => Split::Empty(self.mk_congr_arg(of, pf)?),
                    Split::Cons(x, rest, pf) => {
                        let rest = self.m.st().app(of, rest);
                        Split::Cons(x, rest, self.mk_congr_arg(of, pf)?)
                    }
                }
            }
            ("Multiset.range", &[n]) => {
                let (nn, pn) = self.derive_nat(n)?;
                match self.lit_pred(nn) {
                    None => Split::Empty(self.mk_const_app("Mathlib.Meta.Multiset.range_zero'", &[], &[n, pn])),
                    Some(k) => {
                        let h = self.refl_nat(nn);
                        let pf = self.mk_const_app("Mathlib.Meta.Multiset.range_succ'", &[], &[n, nn, k, pn, h]);
                        self.cons_of_lemma(pf)?
                    }
                }
            }
            _ => return self.nn_fail(),
        })
    }

    /// `Finset.proveEmptyOrCons`.
    fn split_finset(&mut self, t: Ty, s: Expr) -> R<SetSplit> {
        let (head, a) = self.head_name_args(s);
        let set = self.mk_const_app("Finset", &[t.u], &[t.ty]);
        let set = Ty { u: t.u, ty: set };
        Ok(match (head.as_str(), &a[..]) {
            ("EmptyCollection.emptyCollection", _) => SetSplit::Empty(self.refl_at(set, s)),
            ("Finset.cons", &[_, a, rest, new]) => SetSplit::Cons { a, rest, new, pf: self.refl_at(set, s) },
            ("Finset.mk", &[_, val, nodup]) => {
                let split = self.split_multiset(t, val)?;
                let u1 = self.m.st().lv.succ(t.u);
                match split {
                    Split::Empty(pf) => {
                        let inst = self.mk_const_app("Finset.instEmptyCollection", &[t.u], &[t.ty]);
                        let empty = self.mk_const_app("EmptyCollection.emptyCollection", &[t.u], &[set.ty, inst]);
                        SetSplit::Empty(self.mk_const_app("Finset.eq_of_veq", &[t.u], &[t.ty, s, empty, pf]))
                    }
                    Split::Cons(a, rest, pf) => {
                        let multiset = self.mk_const_app("Multiset", &[t.u], &[t.ty]);
                        let whole = self.mk_const_app("Multiset.cons", &[t.u], &[t.ty, a, rest]);
                        let nodup_of = self.mk_const_app("Multiset.Nodup", &[t.u], &[t.ty]);
                        let h = self.mk_const_app("Eq.ndrec", &[LevelStore::ZERO, u1], &[multiset, val, nodup_of, nodup, whole, pf]);
                        let iff = self.mk_const_app("Multiset.nodup_cons", &[t.u], &[t.ty, a, rest]);
                        let ty = self.m.infer(iff)?;
                        let &[l, r] = &self.head_name_args(ty).1[..] else { return self.nn_fail() };
                        let both = self.mk_const_app("Iff.mp", &[], &[l, r, iff, h]);
                        let &[p, q] = &self.head_name_args(r).1[..] else { return self.nn_fail() };
                        let new = self.mk_const_app("And.left", &[], &[p, q, both]);
                        let nodup = self.mk_const_app("And.right", &[], &[p, q, both]);
                        let rest = self.mk_const_app("Finset.mk", &[t.u], &[t.ty, rest, nodup]);
                        let cons = self.mk_const_app("Finset.cons", &[t.u], &[t.ty, a, rest, new]);
                        let pf = self.mk_const_app("Finset.eq_of_veq", &[t.u], &[t.ty, s, cons, pf]);
                        SetSplit::Cons { a, rest, new, pf }
                    }
                }
            }
            ("Finset.range", &[n]) => {
                let (nn, pn) = self.derive_nat(n)?;
                match self.lit_pred(nn) {
                    None => SetSplit::Empty(self.mk_const_app("Mathlib.Meta.Finset.range_zero'", &[], &[n, pn])),
                    Some(k) => {
                        let h = self.refl_nat(nn);
                        let rest = self.mk_const_app("Finset.range", &[], &[k]);
                        let new = self.mk_const_app("Finset.notMem_range_self", &[], &[k]);
                        SetSplit::Cons { a: k, rest, new, pf: self.mk_const_app("Mathlib.Meta.Finset.range_succ'", &[], &[n, nn, k, pn, h]) }
                    }
                }
            }
            ("Finset.univ", &[_, inst]) => {
                let inst2 = self.m.with_transparency(crate::meta::Transparency::Instances, |m| m.whnf(inst))?;
                let (head, a) = self.head_name_args(inst2);
                let ("Fintype.mk", &[_, elems, complete]) = (head.as_str(), &a[..]) else { return self.nn_fail() };
                let split = self.split_finset(t, elems)?;
                let eq = self.mk_const_app("Mathlib.Meta.Finset.univ_eq_elems", &[t.u], &[t.ty, inst, elems, complete]);
                match split {
                    SetSplit::Empty(pf) => SetSplit::Empty(self.mk_eq_trans(eq, pf)?),
                    SetSplit::Cons { a, rest, new, pf } => SetSplit::Cons { a, rest, new, pf: self.mk_eq_trans(eq, pf)? },
                }
            }
            _ => return self.nn_fail(),
        })
    }

    /// The type `ty` with its universe.
    fn nn_type(&mut self, ty: Expr) -> R<Ty> {
        let sort = self.m.infer(ty)?;
        let sort = self.m.whnf(sort)?;
        let E::Sort(l) = self.m.st_ref().get(sort) else { return self.nn_fail() };
        let l = self.m.instantiate_level(l);
        match self.level_dec(l) {
            Some(u) => Ok(Ty { u, ty }),
            None => self.nn_fail(),
        }
    }
}
