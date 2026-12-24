//! `CancelDenoms.derive` (`Mathlib/Tactic/CancelDenoms/Core.lean`): a term of a field without the numerals it is
//! divided by, multiplied by a number that takes them away, and what `linarith` does with it (`cancelDenoms`).

use super::Ineq;
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::norm_num::Ty;
use crate::elab::simp::{SimpCfg, SimpCtx};
use crate::expr::{E, Expr};
use crate::meta::R;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use rustc_hash::FxHashSet;

const NS: &str = "Mathlib.Tactic.CancelDenoms";

/// The tree of `findCancelFactor`.
enum Tree {
    Nil,
    Node(BigUint, Box<Tree>, Box<Tree>),
}

impl Tree {
    fn leaf(n: BigUint) -> Tree {
        Tree::Node(n, Box::new(Tree::Nil), Box::new(Tree::Nil))
    }
    fn node(n: BigUint, a: Tree, b: Tree) -> Tree {
        Tree::Node(n, Box::new(a), Box::new(b))
    }
}

/// The field a term is in, and its operations.
struct Field {
    t: Ty,
    inst: Expr,
    comm: Expr,
    ring: Expr,
    amo: Expr,
    mul: Expr,
}

impl<C: Core> Elab<C> {
    /// `cancelDenoms` on the proof `h` of `t R 0`; `h` itself when there is nothing to cancel or it fails.
    pub(super) fn cancel_denoms(&mut self, h: Expr) -> R<Expr> {
        let done = self.observing(|me| {
            let (r, _, lhs) = me.parse_comp(h)?;
            if !me.has_division(lhs) {
                return me.nn_fail();
            }
            me.cancel_left(r, h, lhs)
        })?;
        Ok(done.unwrap_or(h))
    }

    fn has_division(&self, e: Expr) -> bool {
        let st = self.m.st_ref();
        let (mut seen, mut stack) = (FxHashSet::default(), vec![e]);
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::Const(c, _) => {
                    if matches!(st.names.display(c).as_ref(), "HDiv.hDiv" | "Div.div" | "Inv.inv" | "OfScientific.ofScientific") {
                        return true;
                    }
                }
                E::App(f, a) => stack.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::MData(_, e) | E::Proj(_, _, e) => stack.push(e),
                _ => {}
            }
        }
        false
    }

    /// `normalizeDenominatorsLHS`.
    fn cancel_left(&mut self, _r: Ineq, h: Expr, lhs: Expr) -> R<Expr> {
        let (n, new, p) = self.cancel_derive(lhs)?;
        let p = if n.is_one() { self.mk_app_m("Mathlib.Tactic.Linarith.without_one_mul", &[p])? } else { p };
        let (_, h) = self.scale(&BigInt::from(n), h)?;
        self.replace_left(h, new, p)
    }

    /// `derive`: `n`, the term `new` and a proof of `n * e = new`.
    fn cancel_derive(&mut self, e: Expr) -> R<(BigUint, Expr, Expr)> {
        let mut ctx = SimpCtx::new(Vec::new(), SimpCfg::neutral());
        ctx.only_base = true;
        ctx.simprocs = false;
        let lemmas: Vec<_> = ["eq_self", "iff_self", "div_div_eq_mul_div", "div_neg"].iter().map(|n| (self.m.n(n), false, true, 1000)).collect();
        self.add_local_thms(&mut ctx, &lemmas)?;
        let first = self.simp_main(&mut ctx, e)?;
        let mut ctx = SimpCtx::new(Vec::new(), SimpCfg::default());
        ctx.only_base = true;
        ctx.simprocs = false;
        ctx.set_norm_num(false);
        let second = self.simp_main(&mut ctx, first.expr)?;
        let e = second.expr;
        let (n, tree) = self.cancel_factor(e);
        let t = self.infer_ty(e)?;
        let inst = self.nn_synth("Field", t)?;
        let f = Field {
            t,
            inst,
            comm: self.inst_path(t, "Field", inst, "CommRing")?,
            ring: self.inst_path(t, "Field", inst, "Ring")?,
            amo: self.inst_path(t, "Field", inst, "AddMonoidWithOne")?,
            mul: self.hop(t, "HMul.hMul", "instHMul", "Mul", "Field", inst)?,
        };
        let n2 = self.field_numeral(&f, &n)?;
        let (new, p) = self.cancel_proof(&f, &n, n2, &tree, e)?;
        let p = match (first.proof, second.proof) {
            (Some(a), Some(b)) => self.mk_app_m(&format!("{NS}.derive_trans₂"), &[a, b, p])?,
            (Some(a), None) | (None, Some(a)) => self.mk_app_m(&format!("{NS}.derive_trans"), &[a, p])?,
            (None, None) => p,
        };
        Ok((n, new, p))
    }

    /// `Expr.nat?`.
    fn nat_numeral(&self, e: Expr) -> Option<BigUint> {
        let (head, a) = self.head_name_args(e);
        (head == "OfNat.ofNat" && a.len() == 3).then(|| self.raw_nat_lit(a[1])).flatten()
    }

    /// `findCancelFactor`.
    fn cancel_factor(&self, e: Expr) -> (BigUint, Tree) {
        let one = BigUint::one;
        let (head, a) = self.head_name_args(e);
        match (head.as_str(), &a[..]) {
            ("HAdd.hAdd" | "HSub.hSub", &[_, _, _, _, a, b]) => {
                let ((v1, t1), (v2, t2)) = (self.cancel_factor(a), self.cancel_factor(b));
                let lcm = v1.lcm(&v2);
                (lcm.clone(), Tree::node(lcm, t1, t2))
            }
            ("HMul.hMul", &[_, _, _, _, a, b]) => {
                let ((v1, t1), (v2, t2)) = (self.cancel_factor(a), self.cancel_factor(b));
                let both = v1 * v2;
                (both.clone(), Tree::node(both, t1, t2))
            }
            ("HDiv.hDiv", &[_, _, _, _, a, b]) => match self.nat_numeral(b) {
                Some(q) => {
                    let (v, t) = self.cancel_factor(a);
                    let n = v * &q;
                    (n.clone(), Tree::node(n, t, Tree::leaf(q)))
                }
                None => (one(), Tree::leaf(one())),
            },
            ("Neg.neg", &[_, _, a]) => self.cancel_factor(a),
            ("HPow.hPow", &[_, exponent, _, _, a, b]) if self.head_name_args(exponent).0 == "Nat" => match self.nat_numeral(b).and_then(|k| k.to_u32()) {
                Some(k) => {
                    let (v, t) = self.cancel_factor(a);
                    let n = if v.is_one() { v } else { v.pow(k) };
                    (n.clone(), Tree::node(n, t, Tree::leaf(k.into())))
                }
                None => (one(), Tree::leaf(one())),
            },
            ("Inv.inv", &[_, _, a]) => match self.nat_numeral(a) {
                Some(q) => (q.clone(), Tree::node(q.clone(), Tree::Nil, Tree::leaf(q))),
                None => (one(), Tree::leaf(one())),
            },
            _ => (one(), Tree::leaf(one())),
        }
    }

    fn field_numeral(&mut self, f: &Field, n: &BigUint) -> R<Expr> {
        let lit = self.m.mk_nat_big(n.clone());
        Ok(self.mk_of_nat(f.t, f.amo, lit)?.0)
    }

    /// A proof of `a = b` in the field.
    fn field_eq(&mut self, f: &Field, a: Expr, b: Expr) -> R<Expr> {
        let u = self.m.st().lv.succ(f.t.u);
        let p = self.mk_const_app("Eq", &[u], &[f.t.ty, a, b]);
        self.prove_by_norm_num(p)
    }

    /// `mkProdPrf`: `new` and a proof of `v' * e = new`, `v'` the numeral of `v`.
    fn cancel_proof(&mut self, f: &Field, v: &BigUint, v2: Expr, t: &Tree, e: Expr) -> R<(Expr, Expr)> {
        let us = [f.t.u];
        let ty = f.t.ty;
        let (head, a) = self.head_name_args(e);
        let quotient = |a: &BigUint, b: &BigUint| if b.is_zero() { BigUint::zero() } else { a / b };
        match (t, head.as_str(), &a[..]) {
            (Tree::Node(_, l, r), op @ ("HAdd.hAdd" | "HSub.hSub"), &[_, _, _, _, a, b]) => {
                let ((a2, pa), (b2, pb)) = (self.cancel_proof(f, v, v2, l, a)?, self.cancel_proof(f, v, v2, r, b)?);
                let (wrap, class, lemma) = if op == "HAdd.hAdd" { ("instHAdd", "Add", "add_subst") } else { ("instHSub", "Sub", "sub_subst") };
                let op = self.hop(f.t, op, wrap, class, "Field", f.inst)?;
                let new = self.m.st().apps(op, &[a2, b2]);
                Ok((new, self.mk_const_app(&format!("{NS}.{lemma}"), &us, &[ty, f.ring, v2, a, b, a2, b2, pa, pb])))
            }
            (Tree::Node(_, l, r), "HMul.hMul", &[_, _, _, _, a, b]) if matches!(**l, Tree::Node(..)) => {
                let Tree::Node(n1, ..) = &**l else { return self.nn_fail() };
                let n2 = quotient(v, n1);
                let (e1, e2) = (self.field_numeral(f, n1)?, self.field_numeral(f, &n2)?);
                let ((a2, pa), (b2, pb)) = (self.cancel_proof(f, n1, e1, l, a)?, self.cancel_proof(f, &n2, e2, r, b)?);
                let product = self.m.st().apps(f.mul, &[e1, e2]);
                let p = self.field_eq(f, product, v2)?;
                let new = self.m.st().apps(f.mul, &[a2, b2]);
                Ok((new, self.mk_const_app(&format!("{NS}.mul_subst"), &us, &[ty, f.comm, e1, e2, v2, a, b, a2, b2, pa, pb, p])))
            }
            (Tree::Node(_, l, r), "HDiv.hDiv", &[_, _, _, _, a, b]) if matches!(**r, Tree::Node(..)) => {
                let Tree::Node(n, ..) = &**r else { return self.nn_fail() };
                let rest = quotient(v, n);
                let (n2, rest2) = (self.field_numeral(f, n)?, self.field_numeral(f, &rest)?);
                let (a2, pa) = self.cancel_proof(f, &rest, rest2, l, a)?;
                let div = self.hop(f.t, "HDiv.hDiv", "instHDiv", "Div", "Field", f.inst)?;
                let (q, one) = (self.m.st().apps(div, &[n2, b]), self.field_numeral(f, &BigUint::one())?);
                let p = self.field_eq(f, q, one)?;
                let product = self.m.st().apps(f.mul, &[rest2, n2]);
                let p2 = self.field_eq(f, product, v2)?;
                Ok((a2, self.mk_const_app(&format!("{NS}.div_subst"), &us, &[ty, f.inst, rest2, n2, v2, a, b, a2, pa, p, p2])))
            }
            (_, "Neg.neg", &[_, _, a]) => {
                let (a2, pa) = self.cancel_proof(f, v, v2, t, a)?;
                let neg = self.inst_path(f.t, "Field", f.inst, "Neg")?;
                let new = self.mk_const_app("Neg.neg", &us, &[ty, neg, a2]);
                Ok((new, self.mk_const_app(&format!("{NS}.neg_subst"), &us, &[ty, f.ring, v2, a, a2, pa])))
            }
            (Tree::Node(_, l, r), "HPow.hPow", &[_, _, _, _, a, b]) if matches!((&**l, &**r), (Tree::Node(..), Tree::Node(..))) => {
                let (Tree::Node(n1, ..), Tree::Node(k, ..)) = (&**l, &**r) else { return self.nn_fail() };
                let e1 = self.field_numeral(f, n1)?;
                let (a2, pa) = self.cancel_proof(f, n1, e1, l, a)?;
                let k = k.to_u32().unwrap_or(0);
                let power = if n1.is_one() { n1.clone() } else { n1.pow(k) };
                let rest = self.field_numeral(f, &quotient(v, &power))?;
                let semiring = self.inst_path(f.t, "Field", f.inst, "Semiring")?;
                let pow = self.pow_op(f.t, semiring)?;
                let lhs = self.m.st().apps(pow, &[e1, b]);
                let lhs = self.m.st().apps(f.mul, &[rest, lhs]);
                let p = self.field_eq(f, lhs, v2)?;
                let new = self.m.st().apps(pow, &[a2, b]);
                let new = self.m.st().apps(f.mul, &[rest, new]);
                Ok((new, self.mk_const_app(&format!("{NS}.pow_subst"), &us, &[ty, f.comm, e1, a, a2, v2, rest, b, pa, p])))
            }
            (Tree::Node(_, l, r), "Inv.inv", &[_, _, a]) if matches!((&**l, &**r), (Tree::Nil, Tree::Node(..))) => {
                let Tree::Node(n, ..) = &**r else { return self.nn_fail() };
                let (n2, rest) = (self.field_numeral(f, n)?, self.field_numeral(f, &quotient(v, n))?);
                let zero = self.field_numeral(f, &BigUint::zero())?;
                let u = self.m.st().lv.succ(f.t.u);
                let eq = self.mk_const_app("Eq", &[u], &[ty, n2, zero]);
                let not = self.mk_const_app("Not", &[], &[eq]);
                let p = self.prove_by_norm_num(not)?;
                let product = self.m.st().apps(f.mul, &[rest, n2]);
                let p2 = self.field_eq(f, product, v2)?;
                Ok((rest, self.mk_const_app(&format!("{NS}.inv_subst"), &us, &[ty, f.inst, rest, v2, a, p, p2])))
            }
            _ => {
                let new = self.m.st().apps(f.mul, &[v2, e]);
                Ok((new, self.refl_at(f.t, new)))
            }
        }
    }
}
