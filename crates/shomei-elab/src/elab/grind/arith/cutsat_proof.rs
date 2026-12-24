//! The proofs of the integer solver (`Lean/Meta/Tactic/Grind/Arith/Cutsat/Proof.lean`): each step is a theorem whose
//! side condition the kernel computes. The variables a proof does not use are left out of its context, of which there
//! is one for every order the variables had.
#![forbid(unsafe_code)]
use super::cutsat::{CooperH, CooperPred, CooperSplit, DiseqC, DiseqH, DvdC, DvdH, EqC, EqH, INT_MUL, LeC, LeH, Order, Unsat};
use super::cutsat_cnstr::unexpected;
use super::cutsat_poly::Var;
use super::poly::{Poly, RE, gcd_ext};
use super::ring_proof::Ren;
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::grind::Grind;
use crate::elab::simp_arith::{IExpr, IPoly, ediv, emod, int_gcd};
use crate::expr::{BI, Expr};
use crate::level::LevelStore;
use crate::meta::{R, err};
use num_bigint::BigInt;
use num_traits::{One, Pow, Signed, Zero};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// The parts of a derivation.
#[derive(Clone)]
enum Node {
    E(Arc<EqC>),
    D(Arc<DvdC>),
    L(Arc<LeC>),
    N(Arc<DiseqC>),
    S(Arc<CooperSplit>),
}

impl Node {
    fn ptr(&self) -> *const () {
        match self {
            Node::E(c) => Arc::as_ptr(c).cast(),
            Node::D(c) => Arc::as_ptr(c).cast(),
            Node::L(c) => Arc::as_ptr(c).cast(),
            Node::N(c) => Arc::as_ptr(c).cast(),
            Node::S(c) => Arc::as_ptr(c).cast(),
        }
    }
    fn of(h: &Unsat, out: &mut Vec<Node>) {
        match h {
            Unsat::Dvd(c) => out.push(Node::D(c.clone())),
            Unsat::Le(c) => out.push(Node::L(c.clone())),
            Unsat::Eq(c) => out.push(Node::E(c.clone())),
            Unsat::Diseq(c) => out.push(Node::N(c.clone())),
            Unsat::Cooper(a, b, c) => out.extend([Node::L(a.clone()), Node::L(b.clone()), Node::D(c.clone())]),
        }
    }
    fn of_pred(p: &CooperPred, out: &mut Vec<Node>) {
        out.extend([Node::L(p.c1.clone()), Node::L(p.c2.clone())]);
        out.extend(p.c3.clone().map(Node::D));
    }
}

/// The variables a derivation speaks of, in each order.
struct Used {
    vars: Vec<BTreeSet<Var>>,
    ring: BTreeSet<super::poly::Var>,
    seen: FxHashSet<*const ()>,
}

impl Used {
    fn poly(&mut self, ep: usize, p: &IPoly) {
        self.vars[ep].extend(p.mons.iter().map(|m| m.1));
    }
    fn expr(&mut self, ep: usize, e: &IExpr) {
        e.vars(&mut |x| {
            self.vars[ep].insert(x);
        });
    }
    fn ring(&mut self, r: &(RE, Poly)) {
        let mut add = |x| {
            self.ring.insert(x);
        };
        r.0.vars(&mut add);
        r.1.vars(&mut add);
    }
    fn walk(&mut self, orders: &[Order], h: &Unsat, casts: &FxHashMap<Expr, (Expr, Expr)>, pow: &dyn Fn(Expr) -> Option<(Expr, Expr)>) {
        let mut first = vec![];
        Node::of(h, &mut first);
        let top = orders.len() - 1;
        let mut todo: Vec<(Node, usize)> = first.into_iter().map(|n| (n, top)).collect();
        while let Some((n, ep)) = todo.pop() {
            if !self.seen.insert(n.ptr()) {
                continue;
            }
            // What `n` follows from, of the same order.
            let mut next = vec![];
            match &n {
                Node::E(c) => {
                    self.poly(ep, &c.p);
                    match &c.h {
                        EqH::Core(_, _, a, b) => {
                            self.poly(ep, a);
                            self.poly(ep, b);
                        }
                        EqH::CoreToInt(_, _, _, a, b) => {
                            self.expr(ep, a);
                            self.expr(ep, b);
                        }
                        EqH::Defn(_, e) | EqH::DefnNat(_, _, e) => self.expr(ep, e),
                        EqH::Norm(a) | EqH::DivCoeffs(a) => next.push(Node::E(a.clone())),
                        EqH::Subst(_, a, b) => next.extend([Node::E(a.clone()), Node::E(b.clone())]),
                        EqH::OfLeGe(a, b) => next.extend([Node::L(a.clone()), Node::L(b.clone())]),
                        EqH::OfZeroDvd(a) => next.push(Node::D(a.clone())),
                        EqH::Reorder(a) => todo.push((Node::E(a.clone()), ep - 1)),
                        EqH::CommRing(a, r) => {
                            self.ring(r);
                            next.push(Node::E(a.clone()));
                        }
                        EqH::DefnCommRing(_, e, p, r, q) | EqH::DefnNatCommRing(_, _, e, p, r, q) => {
                            self.expr(ep, e);
                            self.poly(ep, p);
                            self.poly(ep, q);
                            self.ring(r);
                        }
                        EqH::Mul(a, cs) => {
                            for e in a.iter().chain(cs.iter().map(|c| &c.0)) {
                                self.vars[ep].extend(orders[ep].1.get(e));
                            }
                            next.extend(cs.iter().map(|c| Node::E(c.2.clone())));
                        }
                        EqH::Div(_, _, a) | EqH::Mod(_, _, a) => next.push(Node::E(a.clone())),
                        EqH::Pow(_, a, _, b) => next.extend(a.iter().chain(b).map(|a| Node::E(a.clone()))),
                    }
                    // The operands of a nonlinear term.
                    if matches!(c.h, EqH::Div(..) | EqH::Mod(..) | EqH::Pow(..))
                        && let Some(&(_, x)) = c.p.mons.first()
                        && let Some((a, b)) = pow(orders[ep].0[x as usize])
                    {
                        for e in [Some(a), Some(b), casts.get(&b).map(|c| c.0)].into_iter().flatten() {
                            self.vars[ep].extend(orders[ep].1.get(&e));
                        }
                    }
                }
                Node::D(c) => {
                    self.poly(ep, &c.p);
                    match &c.h {
                        DvdH::Core(_) => {}
                        DvdH::CoreOfNat(_, _, e) => self.expr(ep, e),
                        DvdH::Norm(a) | DvdH::DivCoeffs(a) | DvdH::Elim(a) => next.push(Node::D(a.clone())),
                        DvdH::SolveCombine(a, b) | DvdH::SolveElim(a, b) => next.extend([Node::D(a.clone()), Node::D(b.clone())]),
                        DvdH::OfEq(_, a) => next.push(Node::E(a.clone())),
                        DvdH::Subst(_, a, b) => next.extend([Node::E(a.clone()), Node::D(b.clone())]),
                        DvdH::Cooper1(s) | DvdH::Cooper2(s) => next.push(Node::S(s.clone())),
                        DvdH::Reorder(a) => todo.push((Node::D(a.clone()), ep - 1)),
                        DvdH::CommRing(a, r) => {
                            self.ring(r);
                            next.push(Node::D(a.clone()));
                        }
                    }
                }
                Node::L(c) => {
                    self.poly(ep, &c.p);
                    match &c.h {
                        LeH::Core(_) | LeH::OfNatNonneg(_) | LeH::Bound(_) | LeH::Dec(_) => {}
                        LeH::CoreNeg(_, p) => self.poly(ep, p),
                        LeH::CoreToInt(_, _, _, a, b) => {
                            self.expr(ep, a);
                            self.expr(ep, b);
                        }
                        LeH::Norm(a) | LeH::DivCoeffs(a) => next.push(Node::L(a.clone())),
                        LeH::Combine(a, b) | LeH::CombineDivCoeffs(a, b, _) => next.extend([Node::L(a.clone()), Node::L(b.clone())]),
                        LeH::Subst(_, a, b) => next.extend([Node::E(a.clone()), Node::L(b.clone())]),
                        LeH::OfLeDiseq(a, b) => next.extend([Node::L(a.clone()), Node::N(b.clone())]),
                        LeH::OfDiseqSplit(a, _, h, _) => {
                            next.push(Node::N(a.clone()));
                            Node::of(h, &mut next);
                        }
                        LeH::Cooper(s) => next.push(Node::S(s.clone())),
                        LeH::DvdTight(a, b) | LeH::NegDvdTight(a, b) => next.extend([Node::D(a.clone()), Node::L(b.clone())]),
                        LeH::Reorder(a) => todo.push((Node::L(a.clone()), ep - 1)),
                        LeH::CommRing(a, r) => {
                            self.ring(r);
                            next.push(Node::L(a.clone()));
                        }
                    }
                }
                Node::N(c) => {
                    self.poly(ep, &c.p);
                    match &c.h {
                        DiseqH::Core0(..) => {}
                        DiseqH::Core(_, _, a, b) => {
                            self.poly(ep, a);
                            self.poly(ep, b);
                        }
                        DiseqH::CoreToInt(_, _, _, a, b) => {
                            self.expr(ep, a);
                            self.expr(ep, b);
                        }
                        DiseqH::Norm(a) | DiseqH::DivCoeffs(a) | DiseqH::Neg(a) => next.push(Node::N(a.clone())),
                        DiseqH::Subst(_, a, b) => next.extend([Node::E(a.clone()), Node::N(b.clone())]),
                        DiseqH::Reorder(a) => todo.push((Node::N(a.clone()), ep - 1)),
                        DiseqH::CommRing(a, r) => {
                            self.ring(r);
                            next.push(Node::N(a.clone()));
                        }
                    }
                }
                Node::S(s) => {
                    Node::of_pred(&s.pred, &mut next);
                    if let CooperH::Last(hs, _) = &s.h {
                        for (_, h) in hs {
                            Node::of(h, &mut next);
                        }
                    }
                }
            }
            todo.extend(next.into_iter().map(|n| (n, ep)));
        }
    }
}

/// `ProofM`.
struct Cx {
    orders: Vec<Order>,
    /// The places of the variables in the contexts, and the contexts.
    ren: Vec<BTreeMap<Var, Var>>,
    ctx: Vec<Expr>,
    rren: Ren,
    rctx: Option<Expr>,
    refl: Expr,
    memo: FxHashMap<*const (), Expr>,
}

/// `MulEqProof`: that a product is a constant, or so many times a term.
enum MulEq {
    Const(BigInt, Expr),
    Var(BigInt, Expr, Expr),
}

/// `CooperSplitPred.numCases`.
pub(super) fn num_cases(p: &CooperPred) -> BigInt {
    let a = if p.left { p.c1.p.lead() } else { p.c2.p.lead() };
    let Some(c3) = &p.c3 else { return a.abs() };
    let ad = &a * &c3.d;
    let q = ediv(&ad, &int_gcd(&ad, &c3.p.lead()));
    let g = int_gcd(&a, &q);
    if g.is_zero() { g } else { (a * q).abs() / g }
}

impl<C: Core> Elab<C> {
    /// `UnsatProof.toExprProof`.
    pub(super) fn cut_unsat_proof(&mut self, g: &mut Grind, h: &Unsat) -> R<Expr> {
        let s = &g.g.cutsat;
        let mut orders = s.history.clone();
        orders.push((s.vars.clone(), s.var_map.clone()));
        let mut used = Used { vars: vec![BTreeSet::new(); orders.len()], ring: BTreeSet::new(), seen: FxHashSet::default() };
        used.walk(&orders, h, &s.nat_to_int, &|e| {
            let a = self.m.st_ref().app_args(e).1;
            (a.len() == 6).then(|| (a[4], a[5]))
        });
        let int = self.lin_int_ty();
        let zero = self.mk_int_lit(&BigInt::zero());
        let (mut ren, mut ctx) = (vec![], vec![]);
        for (o, vs) in orders.iter().zip(&used.vars) {
            let xs: Vec<Expr> = vs.iter().map(|&x| o.0[x as usize]).collect();
            ctx.push(self.ga_rarray(LevelStore::ZERO, int, &xs, zero));
            ren.push(vs.iter().enumerate().map(|(i, &x)| (x, i as Var)).collect());
        }
        let has_ring = !used.ring.is_empty();
        let rren = Ren::new(used.ring);
        let rctx = if has_ring {
            let int = self.gr_share(g, int)?;
            match self.ga_classify(g, int)? {
                Some(alg) => Some(self.ring_context(g, alg, &rren)?),
                None => None,
            }
        } else {
            None
        };
        let refl = self.gr_eager_true();
        let ep = orders.len() - 1;
        let mut cx = Cx { orders, ren, ctx, rren, rctx, refl, memo: FxHashMap::default() };
        self.cp_unsat(g, &mut cx, ep, h)
    }

    // The pieces.

    /// The polynomial `p` as the kernel computes with it.
    fn cp_p(&mut self, cx: &Cx, ep: usize, p: &IPoly) -> Expr {
        let k = self.ga_int(&p.k);
        let mut r = self.cut_thm("Poly.num", &[k]);
        for (k, x) in p.mons.iter().rev() {
            let (k, x) = (self.ga_int(k), self.cp_v(cx, ep, *x));
            r = self.cut_thm("Poly.add", &[k, x, r]);
        }
        r
    }
    fn cp_v(&mut self, cx: &Cx, ep: usize, x: Var) -> Expr {
        let x = cx.ren[ep].get(&x).copied().unwrap_or(x);
        self.m.st().nat_lit(x)
    }
    fn cp_e(&mut self, cx: &Cx, ep: usize, e: &IExpr) -> Expr {
        let (c, args) = match e {
            IExpr::Num(k) => ("num", vec![self.ga_int(k)]),
            IExpr::Var(x) => ("var", vec![self.cp_v(cx, ep, *x)]),
            IExpr::Neg(a) => ("neg", vec![self.cp_e(cx, ep, a)]),
            IExpr::Add(a, b) => ("add", vec![self.cp_e(cx, ep, a), self.cp_e(cx, ep, b)]),
            IExpr::Sub(a, b) => ("sub", vec![self.cp_e(cx, ep, a), self.cp_e(cx, ep, b)]),
            IExpr::MulL(k, a) => ("mulL", vec![self.ga_int(k), self.cp_e(cx, ep, a)]),
            IExpr::MulR(a, k) => ("mulR", vec![self.cp_e(cx, ep, a), self.ga_int(k)]),
        };
        self.cut_thm(&format!("Expr.{c}"), &args)
    }
    fn cp_nat(&mut self, k: &BigInt) -> Expr {
        self.m.mk_nat_big(k.magnitude().clone())
    }
    /// `norm_int`: a ring expression is its normal form.
    fn cp_ring(&mut self, cx: &Cx, r: &(RE, Poly)) -> R<Expr> {
        let Some(ctx) = cx.rctx.or_else(|| cx.ctx.last().copied()) else { return err("internal error: no context") };
        let (e, p) = (cx.rren.re(&r.0), cx.rren.poly(&r.1));
        let (e, p) = (self.ga_re_term(&e), self.ga_poly_term(&p));
        Ok(self.mk_const_app("Lean.Grind.CommRing.norm_int", &[], &[ctx, e, p, cx.refl]))
    }
    fn cp_var_of(&self, cx: &Cx, ep: usize, e: Expr) -> R<Var> {
        match cx.orders[ep].1.get(&e) {
            Some(&x) => Ok(x),
            None => err("`grind` internal error, missing cutsat variable"),
        }
    }
    /// `var_eq`: that the variable of `e` is `k`, by the equation `c`.
    fn cp_var_eq(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, e: Expr, k: &BigInt, c: &Arc<EqC>) -> R<Expr> {
        let h = self.cp_eq(g, cx, ep, c)?;
        let x = self.cp_var_of(cx, ep, e)?;
        let (x, k, p) = (self.cp_v(cx, ep, x), self.mk_int_lit(k), self.cp_p(cx, ep, &c.p));
        Ok(self.cut_thm("var_eq", &[cx.ctx[ep], x, k, p, cx.refl, h]))
    }
    /// `of_var_eq`: the equation `c` from a proof that its variable is `k`.
    fn cp_of_var_eq(&mut self, cx: &Cx, ep: usize, k: &BigInt, c: &EqC, h: Expr) -> Expr {
        let (x, k, p) = (self.cp_v(cx, ep, c.p.mons[0].1), self.mk_int_lit(k), self.cp_p(cx, ep, &c.p));
        self.cut_thm("of_var_eq", &[cx.ctx[ep], x, k, p, cx.refl, h])
    }

    /// `mkMulEqProof`'s `go`.
    fn cp_mul(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, e: Expr, v: Option<Expr>, cs: &[(Expr, BigInt, Arc<EqC>)]) -> R<MulEq> {
        let Some((a, b)) = self.cut_bin(e, g.n.hmul, &INT_MUL) else {
            if v == Some(e) {
                return Ok(MulEq::Var(BigInt::one(), e, self.cut_thm("eq_one_mul", &[e])));
            }
            let Some((_, k, c)) = cs.iter().find(|c| c.0 == e) else {
                return err("`grind` internal error, cutsat failed to construct proof for multiplication equality");
            };
            return Ok(MulEq::Const(k.clone(), self.cp_var_eq(g, cx, ep, e, k, c)?));
        };
        // One factor may be missing from `cs` when the other is zero.
        let zero = BigInt::zero();
        let ha = self.cp_mul(g, cx, ep, a, v, cs);
        if let Ok(MulEq::Const(k, h)) = &ha
            && k.is_zero()
        {
            return Ok(MulEq::Const(zero, self.cut_thm("mul_eq_zero_left", &[a, b, *h])));
        }
        let hb = self.cp_mul(g, cx, ep, b, v, cs);
        if let Ok(MulEq::Const(k, h)) = &hb
            && k.is_zero()
        {
            return Ok(MulEq::Const(zero, self.cut_thm("mul_eq_zero_right", &[a, b, *h])));
        }
        let mut lits = |x: &BigInt, y: &BigInt| {
            let k = x * y;
            let l = [self.mk_int_lit(x), self.mk_int_lit(y), self.mk_int_lit(&k)];
            (k, l)
        };
        let t = cx.refl;
        Ok(match (ha?, hb?) {
            (MulEq::Const(x, h1), MulEq::Const(y, h2)) => {
                let (k, [l1, l2, l]) = lits(&x, &y);
                MulEq::Const(k, self.cut_thm("mul_eq_kk", &[a, b, l1, l2, l, h1, h2, t]))
            }
            (MulEq::Const(x, h1), MulEq::Var(y, c, h2)) => {
                let (k, [l1, l2, l]) = lits(&x, &y);
                MulEq::Var(k, c, self.cut_thm("mul_eq_kkx", &[a, b, l1, l2, c, l, h1, h2, t]))
            }
            (MulEq::Var(x, c, h1), MulEq::Const(y, h2)) => {
                let (k, [l1, l2, l]) = lits(&x, &y);
                MulEq::Var(k, c, self.cut_thm("mul_eq_kxk", &[a, b, l1, c, l2, l, h1, h2, t]))
            }
            (MulEq::Var(..), MulEq::Var(..)) => {
                return err("`grind` internal error, cutsat failed to construct proof for multiplication equality");
            }
        })
    }

    /// The operands of the nonlinear term that is the variable of `c`.
    fn cp_operands(&self, cx: &Cx, ep: usize, c: &EqC) -> R<(Expr, Expr)> {
        let Some(&(_, x)) = c.p.mons.first() else { return Err(unexpected("equality")) };
        let a = self.m.st_ref().app_args(cx.orders[ep].0[x as usize]).1;
        if a.len() != 6 {
            return Err(unexpected("equality"));
        }
        Ok((a[4], a[5]))
    }

    /// `mkDivEqProof` and `mkModEqProof`.
    fn cp_div(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, k: &BigInt, y: Option<Var>, c: &Arc<EqC>, r: &EqC, div: bool) -> R<Expr> {
        let (a, b) = self.cp_operands(cx, ep, r)?;
        let h = self.cp_var_eq(g, cx, ep, b, k, c)?;
        let l = self.mk_int_lit(k);
        if let Some(y) = y {
            let h = self.cut_thm(if div { "div_eq" } else { "mod_eq" }, &[a, b, l, h]);
            let (x, y, p) = (self.cp_v(cx, ep, r.p.mons[0].1), self.cp_v(cx, ep, y), self.cp_p(cx, ep, &r.p));
            return Ok(self.cut_thm("of_var_eq_var", &[cx.ctx[ep], x, y, p, cx.refl, h]));
        }
        let Some(v) = self.cut_int(g, a) else { return Err(unexpected("equality")) };
        let v = if div { ediv(&v, k) } else { emod(&v, k) };
        let q = self.mk_int_lit(&v);
        let h = self.cut_thm(if div { "div_eq'" } else { "mod_eq'" }, &[a, b, l, q, h, cx.refl]);
        Ok(self.cp_of_var_eq(cx, ep, &v, r, h))
    }

    // `toExprProof`.

    fn cp_eq(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, c: &Arc<EqC>) -> R<Expr> {
        let at = Arc::as_ptr(c).cast();
        if let Some(&h) = cx.memo.get(&at) {
            return Ok(h);
        }
        let h = self.cp_eq_go(g, cx, ep, c)?;
        cx.memo.insert(at, h);
        Ok(h)
    }
    fn cp_eq_go(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, r: &Arc<EqC>) -> R<Expr> {
        let (ctx, t) = (cx.ctx[ep], cx.refl);
        Ok(match &r.h {
            EqH::Core(a, b, p1, p2) => {
                let h = self.gr_eq_proof(g, *a, *b)?;
                let (p1, p2, p) = (self.cp_p(cx, ep, p1), self.cp_p(cx, ep, p2), self.cp_p(cx, ep, &r.p));
                self.cut_thm("eq_of_core", &[ctx, p1, p2, p, t, h])
            }
            EqH::CoreToInt(a, b, thm, l, s) => {
                let h = self.gr_eq_proof(g, *a, *b)?;
                let h = self.m.st().apps(*thm, &[h]);
                let (l, s, p) = (self.cp_e(cx, ep, l), self.cp_e(cx, ep, s), self.cp_p(cx, ep, &r.p));
                self.cut_thm("eq_norm_expr", &[ctx, l, s, p, t, h])
            }
            EqH::Defn(e, l) => {
                let x = self.cp_var_of(cx, ep, *e)?;
                let h = self.gr_refl(g, *e, false)?;
                let (x, l, p) = (self.cp_v(cx, ep, x), self.cp_e(cx, ep, l), self.cp_p(cx, ep, &r.p));
                self.cut_thm("eq_def_struct", &[ctx, x, l, p, t, h])
            }
            EqH::DefnNat(h, x, l) => {
                let (x, l, p) = (self.cp_v(cx, ep, *x), self.cp_e(cx, ep, l), self.cp_p(cx, ep, &r.p));
                self.cut_thm("eq_def'", &[ctx, x, l, p, t, *h])
            }
            EqH::Norm(c) => {
                let h = self.cp_eq(g, cx, ep, c)?;
                let (p1, p) = (self.cp_p(cx, ep, &c.p), self.cp_p(cx, ep, &r.p));
                self.cut_thm("eq_norm", &[ctx, p1, p, t, h])
            }
            EqH::DivCoeffs(c) => {
                let h = self.cp_eq(g, cx, ep, c)?;
                let k = self.ga_int(&c.p.gcd_coeffs(&c.p.k));
                let (p1, p) = (self.cp_p(cx, ep, &c.p), self.cp_p(cx, ep, &r.p));
                self.cut_thm("eq_coeff", &[ctx, p1, p, k, t, h])
            }
            EqH::Subst(x, c1, c2) => {
                let (h1, h2) = (self.cp_eq(g, cx, ep, c1)?, self.cp_eq(g, cx, ep, c2)?);
                let (a, b) = (self.ga_int(&c1.p.coeff(*x)), self.ga_int(&c2.p.coeff(*x)));
                let (p1, p2, p) = (self.cp_p(cx, ep, &c1.p), self.cp_p(cx, ep, &c2.p), self.cp_p(cx, ep, &r.p));
                self.cut_thm("eq_eq_subst'", &[ctx, a, b, p1, p2, p, t, h1, h2])
            }
            EqH::OfLeGe(c1, c2) => {
                let (h1, h2) = (self.cp_le(g, cx, ep, c1)?, self.cp_le(g, cx, ep, c2)?);
                let (p1, p2) = (self.cp_p(cx, ep, &c1.p), self.cp_p(cx, ep, &c2.p));
                self.cut_thm("eq_of_le_ge", &[ctx, p1, p2, t, h1, h2])
            }
            EqH::OfZeroDvd(c) => {
                let h = self.cp_dvd(g, cx, ep, c)?;
                let p = self.cp_p(cx, ep, &c.p);
                self.cut_thm("eq_of_zero_dvd", &[ctx, p, h])
            }
            EqH::Reorder(c) => self.cp_eq(g, cx, ep - 1, c)?,
            EqH::CommRing(c, e) => {
                let h = self.cp_eq(g, cx, ep, c)?;
                let hr = self.cp_ring(cx, e)?;
                let (p1, p) = (self.cp_p(cx, ep, &c.p), self.cp_p(cx, ep, &r.p));
                self.cut_thm("eq_norm_poly", &[ctx, p1, p, hr, h])
            }
            EqH::DefnCommRing(e, l, p1, e2, q) => {
                let hr = self.cp_ring(cx, e2)?;
                let x = self.cp_var_of(cx, ep, *e)?;
                let h = self.gr_refl(g, *e, false)?;
                let (x, l) = (self.cp_v(cx, ep, x), self.cp_e(cx, ep, l));
                let (p1, q, p) = (self.cp_p(cx, ep, p1), self.cp_p(cx, ep, q), self.cp_p(cx, ep, &r.p));
                self.cut_thm("eq_def_struct_norm", &[ctx, x, l, p1, q, p, t, h, hr])
            }
            EqH::DefnNatCommRing(h, x, l, p1, e2, q) => {
                let hr = self.cp_ring(cx, e2)?;
                let (x, l) = (self.cp_v(cx, ep, *x), self.cp_e(cx, ep, l));
                let (p1, q, p) = (self.cp_p(cx, ep, p1), self.cp_p(cx, ep, q), self.cp_p(cx, ep, &r.p));
                self.cut_thm("eq_def'_norm", &[ctx, x, l, p1, q, p, t, *h, hr])
            }
            EqH::Mul(v, cs) => {
                let Some(&(_, x)) = r.p.mons.first() else { return Err(unexpected("equality")) };
                let e = cx.orders[ep].0[x as usize];
                match self.cp_mul(g, cx, ep, e, *v, cs)? {
                    MulEq::Const(k, h) => self.cp_of_var_eq(cx, ep, &k, r, h),
                    MulEq::Var(k, a, h) => {
                        let y = self.cp_var_of(cx, ep, a)?;
                        let (x, y) = (self.cp_v(cx, ep, x), self.cp_v(cx, ep, y));
                        let (k, p) = (self.mk_int_lit(&k), self.cp_p(cx, ep, &r.p));
                        self.cut_thm("of_var_eq_mul", &[ctx, x, k, y, p, t, h])
                    }
                }
            }
            EqH::Div(k, y, c) => self.cp_div(g, cx, ep, k, *y, c, r, true)?,
            EqH::Mod(k, y, c) => self.cp_div(g, cx, ep, k, *y, c, r, false)?,
            EqH::Pow(ka, ca, kb, cb) => {
                let (a, b) = self.cp_operands(cx, ep, r)?;
                let nb = BigInt::from(*kb);
                let (la, lb) = (self.mk_int_lit(ka), self.mk_int_lit(&nb));
                let h1 = match ca {
                    Some(c) => self.cp_var_eq(g, cx, ep, a, ka, c)?,
                    None => self.mk_eq_refl(la)?,
                };
                let h2 = match cb {
                    Some(c) => {
                        let (b2, _) = self.cut_nat_var(g, b)?;
                        self.cp_var_eq(g, cx, ep, b2, &nb, c)?
                    }
                    None => self.mk_eq_refl(lb)?,
                };
                let k = Pow::pow(ka, *kb);
                let lk = self.mk_int_lit(&k);
                let h = self.cut_thm("pow_eq", &[a, b, la, lb, lk, h1, h2, t]);
                self.cp_of_var_eq(cx, ep, &k, r, h)
            }
        })
    }

    fn cp_dvd(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, c: &Arc<DvdC>) -> R<Expr> {
        let at = Arc::as_ptr(c).cast();
        if let Some(&h) = cx.memo.get(&at) {
            return Ok(h);
        }
        let h = self.cp_dvd_go(g, cx, ep, c)?;
        cx.memo.insert(at, h);
        Ok(h)
    }
    fn cp_dvd_go(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, r: &Arc<DvdC>) -> R<Expr> {
        let (ctx, t) = (cx.ctx[ep], cx.refl);
        let (d, p) = (self.ga_int(&r.d), self.cp_p(cx, ep, &r.p));
        Ok(match &r.h {
            DvdH::Core(e) => self.ga_fact(g, *e, true)?,
            DvdH::CoreOfNat(e, thm, l) => {
                let h = self.ga_fact(g, *e, true)?;
                let h = self.m.st().apps(*thm, &[h]);
                let l = self.cp_e(cx, ep, l);
                self.cut_thm("dvd_norm_expr", &[ctx, d, l, p, t, h])
            }
            DvdH::Norm(c) => {
                let h = self.cp_dvd(g, cx, ep, c)?;
                let p1 = self.cp_p(cx, ep, &c.p);
                self.cut_thm("dvd_norm", &[ctx, d, p1, p, t, h])
            }
            DvdH::Elim(c) => {
                let h = self.cp_dvd(g, cx, ep, c)?;
                let (d1, p1) = (self.ga_int(&c.d), self.cp_p(cx, ep, &c.p));
                self.cut_thm("dvd_elim", &[ctx, d1, p1, d, p, t, h])
            }
            DvdH::DivCoeffs(c) => {
                let h = self.cp_dvd(g, cx, ep, c)?;
                let k = c.p.gcd_coeffs(&c.d);
                let k = self.ga_int(&if c.d.is_negative() { -k } else { k });
                let (d1, p1) = (self.ga_int(&c.d), self.cp_p(cx, ep, &c.p));
                self.cut_thm("dvd_coeff", &[ctx, d1, p1, d, p, k, t, h])
            }
            DvdH::SolveCombine(c1, c2) | DvdH::SolveElim(c1, c2) => {
                let (h1, h2) = (self.cp_dvd(g, cx, ep, c1)?, self.cp_dvd(g, cx, ep, c2)?);
                let (d1, p1) = (self.ga_int(&c1.d), self.cp_p(cx, ep, &c1.p));
                let (d2, p2) = (self.ga_int(&c2.d), self.cp_p(cx, ep, &c2.p));
                let mut args = vec![ctx, d1, p1, d2, p2, d, p];
                let combine = matches!(r.h, DvdH::SolveCombine(..));
                if combine {
                    let (k, a, b) = gcd_ext(&(c1.p.lead() * &c2.d), &(c2.p.lead() * &c1.d));
                    args.extend([self.ga_int(&k), self.ga_int(&a), self.ga_int(&b)]);
                }
                args.extend([t, h1, h2]);
                self.cut_thm(if combine { "dvd_solve_combine" } else { "dvd_solve_elim" }, &args)
            }
            DvdH::OfEq(x, c) => {
                let h = self.cp_eq(g, cx, ep, c)?;
                let (x, p1) = (self.cp_v(cx, ep, *x), self.cp_p(cx, ep, &c.p));
                self.cut_thm("dvd_of_eq", &[ctx, x, p1, d, p, t, h])
            }
            DvdH::Subst(x, c1, c2) => {
                let (h1, h2) = (self.cp_eq(g, cx, ep, c1)?, self.cp_dvd(g, cx, ep, c2)?);
                let (x, p1) = (self.cp_v(cx, ep, *x), self.cp_p(cx, ep, &c1.p));
                let (d2, p2) = (self.ga_int(&c2.d), self.cp_p(cx, ep, &c2.p));
                self.cut_thm("eq_dvd_subst", &[ctx, x, p1, d2, p2, d, p, t, h1, h2])
            }
            DvdH::Cooper1(s) | DvdH::Cooper2(s) => {
                let h = self.cp_split(g, cx, ep, s)?;
                let first = matches!(r.h, DvdH::Cooper1(_));
                let side = if s.pred.left { "left" } else { "right" };
                let thm = match (&s.pred.c3, first) {
                    (None, true) => format!("cooper_{side}_split_dvd"),
                    (Some(_), true) => format!("cooper_dvd_{side}_split_dvd1"),
                    (Some(_), false) => format!("cooper_dvd_{side}_split_dvd2"),
                    (None, false) => return err("`grind` internal error, unexpected `cooper₂` proof"),
                };
                let mut args = self.cp_pred(cx, ep, &s.pred);
                args.extend([self.cp_nat(&s.k), d, p, h, t]);
                self.cut_thm(&thm, &args)
            }
            DvdH::Reorder(c) => self.cp_dvd(g, cx, ep - 1, c)?,
            DvdH::CommRing(c, e) => {
                let h = self.cp_dvd(g, cx, ep, c)?;
                let hr = self.cp_ring(cx, e)?;
                let p1 = self.cp_p(cx, ep, &c.p);
                self.cut_thm("dvd_norm_poly", &[ctx, d, p1, p, hr, h])
            }
        })
    }

    /// The context, the polynomials and the divisor of a split.
    fn cp_pred(&mut self, cx: &Cx, ep: usize, p: &CooperPred) -> Vec<Expr> {
        let mut args = vec![cx.ctx[ep], self.cp_p(cx, ep, &p.c1.p), self.cp_p(cx, ep, &p.c2.p)];
        if let Some(c) = &p.c3 {
            args.extend([self.cp_p(cx, ep, &c.p), self.ga_int(&c.d)]);
        }
        args
    }

    fn cp_le(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, c: &Arc<LeC>) -> R<Expr> {
        let at = Arc::as_ptr(c).cast();
        if let Some(&h) = cx.memo.get(&at) {
            return Ok(h);
        }
        let h = self.cp_le_go(g, cx, ep, c)?;
        cx.memo.insert(at, h);
        Ok(h)
    }
    fn cp_le_go(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, r: &Arc<LeC>) -> R<Expr> {
        let (ctx, t) = (cx.ctx[ep], cx.refl);
        let p = self.cp_p(cx, ep, &r.p);
        Ok(match &r.h {
            LeH::Core(e) => self.ga_fact(g, *e, true)?,
            LeH::CoreNeg(e, p1) => {
                let h = self.ga_fact(g, *e, false)?;
                let p1 = self.cp_p(cx, ep, p1);
                self.cut_thm("le_neg", &[ctx, p1, p, t, h])
            }
            LeH::CoreToInt(e, pos, thm, l, s) => {
                let h = self.ga_fact(g, *e, *pos)?;
                let h = self.m.st().apps(*thm, &[h]);
                let (l, s) = (self.cp_e(cx, ep, l), self.cp_e(cx, ep, s));
                self.cut_thm("le_norm_expr", &[ctx, l, s, p, t, h])
            }
            LeH::OfNatNonneg(a) => self.mk_const_app("Nat.ToInt.toNat_nonneg", &[], &[*a]),
            LeH::Bound(h) => *h,
            LeH::Dec(x) => self.m.st().fvar(*x),
            LeH::Norm(c) => {
                let h = self.cp_le(g, cx, ep, c)?;
                let p1 = self.cp_p(cx, ep, &c.p);
                self.cut_thm("le_norm", &[ctx, p1, p, t, h])
            }
            LeH::DivCoeffs(c) => {
                let h = self.cp_le(g, cx, ep, c)?;
                let (p1, k) = (self.cp_p(cx, ep, &c.p), self.ga_int(&c.p.gcd_coeffs_nat()));
                self.cut_thm("le_coeff", &[ctx, p1, p, k, t, h])
            }
            LeH::Combine(c1, c2) => {
                let (h1, h2) = (self.cp_le(g, cx, ep, c1)?, self.cp_le(g, cx, ep, c2)?);
                let (p1, p2) = (self.cp_p(cx, ep, &c1.p), self.cp_p(cx, ep, &c2.p));
                self.cut_thm("le_combine", &[ctx, p1, p2, p, t, h1, h2])
            }
            LeH::CombineDivCoeffs(c1, c2, k) => {
                let (h1, h2) = (self.cp_le(g, cx, ep, c1)?, self.cp_le(g, cx, ep, c2)?);
                let (p1, p2, k) = (self.cp_p(cx, ep, &c1.p), self.cp_p(cx, ep, &c2.p), self.ga_int(k));
                self.cut_thm("le_combine_coeff", &[ctx, p1, p2, p, k, t, h1, h2])
            }
            LeH::Subst(x, c1, c2) => {
                let (h1, h2) = (self.cp_eq(g, cx, ep, c1)?, self.cp_le(g, cx, ep, c2)?);
                let thm = if c1.p.coeff(*x).is_negative() { "eq_le_subst_nonpos" } else { "eq_le_subst_nonneg" };
                let (x, p1, p2) = (self.cp_v(cx, ep, *x), self.cp_p(cx, ep, &c1.p), self.cp_p(cx, ep, &c2.p));
                self.cut_thm(thm, &[ctx, x, p1, p2, p, t, h1, h2])
            }
            LeH::OfLeDiseq(c1, c2) => {
                let (h1, h2) = (self.cp_le(g, cx, ep, c1)?, self.cp_diseq(g, cx, ep, c2)?);
                let (p1, p2) = (self.cp_p(cx, ep, &c1.p), self.cp_p(cx, ep, &c2.p));
                self.cut_thm("le_of_le_diseq", &[ctx, p1, p2, p, t, h1, h2])
            }
            LeH::DvdTight(c1, c2) | LeH::NegDvdTight(c1, c2) => {
                let (h1, h2) = (self.cp_dvd(g, cx, ep, c1)?, self.cp_le(g, cx, ep, c2)?);
                let thm = if matches!(r.h, LeH::DvdTight(..)) { "dvd_le_tight" } else { "dvd_neg_le_tight" };
                let (d, p1, p2) = (self.ga_int(&c1.d), self.cp_p(cx, ep, &c1.p), self.cp_p(cx, ep, &c2.p));
                self.cut_thm(thm, &[ctx, d, p1, p2, p, t, h1, h2])
            }
            LeH::OfDiseqSplit(c1, x, h, _) => {
                let p2 = c1.p.add_const(&BigInt::one());
                let h = self.cp_unsat(g, cx, ep, h)?;
                let vars = cx.orders[ep].0.clone();
                let ty = self.ipoly_denote(&vars, &p2);
                let zero = self.mk_int_lit(&BigInt::zero());
                let ty = self.mk_int_le(ty, zero);
                let h = self.cp_lam(*x, ty, h);
                let h1 = self.cp_diseq(g, cx, ep, c1)?;
                let (p1, p2) = (self.cp_p(cx, ep, &c1.p), self.cp_p(cx, ep, &p2));
                self.cut_thm("diseq_split_resolve", &[ctx, p1, p2, p, t, h1, h])
            }
            LeH::Cooper(s) => {
                let h = self.cp_split(g, cx, ep, s)?;
                let q = &s.pred;
                let k = self.ga_int(&if q.left { q.c2.p.lead() } else { q.c1.p.lead() });
                let thm = format!("cooper_{}{}_split_ineq", if q.c3.is_some() { "dvd_" } else { "" }, if q.left { "left" } else { "right" });
                let mut args = self.cp_pred(cx, ep, q);
                args.extend([self.cp_nat(&s.k), k, p, h, t]);
                self.cut_thm(&thm, &args)
            }
            LeH::Reorder(c) => self.cp_le(g, cx, ep - 1, c)?,
            LeH::CommRing(c, e) => {
                let h = self.cp_le(g, cx, ep, c)?;
                let hr = self.cp_ring(cx, e)?;
                let p1 = self.cp_p(cx, ep, &c.p);
                self.cut_thm("le_norm_poly", &[ctx, p1, p, hr, h])
            }
        })
    }

    /// `fun h : ty => body`, the decision `x` being `h`.
    fn cp_lam(&mut self, x: u32, ty: Expr, body: Expr) -> Expr {
        let body = self.m.st().abstract_fvars(body, &[x]);
        let h = self.m.n("h");
        self.m.st().lam(h, BI::Default, ty, body)
    }

    fn cp_diseq(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, c: &Arc<DiseqC>) -> R<Expr> {
        let at = Arc::as_ptr(c).cast();
        if let Some(&h) = cx.memo.get(&at) {
            return Ok(h);
        }
        let h = self.cp_diseq_go(g, cx, ep, c)?;
        cx.memo.insert(at, h);
        Ok(h)
    }
    fn cp_diseq_core(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<Expr> {
        match self.gr_diseq_proof(g, a, b)? {
            Some(h) => Ok(h),
            None => err("internal `grind` error, failed to build disequality proof"),
        }
    }
    fn cp_diseq_go(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, r: &Arc<DiseqC>) -> R<Expr> {
        let (ctx, t) = (cx.ctx[ep], cx.refl);
        let p = self.cp_p(cx, ep, &r.p);
        Ok(match &r.h {
            DiseqH::Core0(a, z) => self.cp_diseq_core(g, *a, *z)?,
            DiseqH::Core(a, b, p1, p2) => {
                let h = self.cp_diseq_core(g, *a, *b)?;
                let (p1, p2) = (self.cp_p(cx, ep, p1), self.cp_p(cx, ep, p2));
                self.cut_thm("diseq_of_core", &[ctx, p1, p2, p, t, h])
            }
            DiseqH::CoreToInt(a, b, thm, l, s) => {
                let h = self.cp_diseq_core(g, *a, *b)?;
                let h = self.m.st().apps(*thm, &[h]);
                let (l, s) = (self.cp_e(cx, ep, l), self.cp_e(cx, ep, s));
                self.cut_thm("not_eq_norm_expr", &[ctx, l, s, p, t, h])
            }
            DiseqH::Norm(c) | DiseqH::Neg(c) => {
                let h = self.cp_diseq(g, cx, ep, c)?;
                let p1 = self.cp_p(cx, ep, &c.p);
                self.cut_thm(if matches!(r.h, DiseqH::Neg(_)) { "diseq_neg" } else { "diseq_norm" }, &[ctx, p1, p, t, h])
            }
            DiseqH::DivCoeffs(c) => {
                let h = self.cp_diseq(g, cx, ep, c)?;
                let (p1, k) = (self.cp_p(cx, ep, &c.p), self.ga_int(&c.p.gcd_coeffs(&c.p.k)));
                self.cut_thm("diseq_coeff", &[ctx, p1, p, k, t, h])
            }
            DiseqH::Subst(x, c1, c2) => {
                let (h1, h2) = (self.cp_eq(g, cx, ep, c1)?, self.cp_diseq(g, cx, ep, c2)?);
                let (x, p1, p2) = (self.cp_v(cx, ep, *x), self.cp_p(cx, ep, &c1.p), self.cp_p(cx, ep, &c2.p));
                self.cut_thm("eq_diseq_subst", &[ctx, x, p1, p2, p, t, h1, h2])
            }
            DiseqH::Reorder(c) => self.cp_diseq(g, cx, ep - 1, c)?,
            DiseqH::CommRing(c, e) => {
                let h = self.cp_diseq(g, cx, ep, c)?;
                let hr = self.cp_ring(cx, e)?;
                let p1 = self.cp_p(cx, ep, &c.p);
                self.cut_thm("diseq_norm_poly", &[ctx, p1, p, hr, h])
            }
        })
    }

    /// `CooperSplit.toExprProof`.
    fn cp_split(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, s: &Arc<CooperSplit>) -> R<Expr> {
        let hs = match &s.h {
            CooperH::Dec(x) => return Ok(self.m.st().fvar(*x)),
            CooperH::Last(hs, _) => hs,
        };
        let at = Arc::as_ptr(s).cast();
        if let Some(&h) = cx.memo.get(&at) {
            return Ok(h);
        }
        let q = &s.pred;
        let n = num_cases(q);
        if BigInt::from(hs.len() + 1) != n {
            return err("`grind` internal error, unexpected number of cases at `CooperSplit`");
        }
        let (h1, h2) = (self.cp_le(g, cx, ep, &q.c1)?, self.cp_le(g, cx, ep, &q.c2)?);
        let name = format!("cooper_{}{}", if q.c3.is_some() { "dvd_" } else { "" }, if q.left { "left" } else { "right" });
        let mut args = self.cp_pred(cx, ep, q);
        let pred = self.cut_thm(&format!("{name}_split"), &args);
        args.extend([self.cp_nat(&n), cx.refl, h1, h2]);
        if let Some(c) = &q.c3 {
            args.push(self.cp_dvd(g, cx, ep, c)?);
        }
        let base = self.cut_thm(&name, &args);
        let mut k = n - 1;
        let l = self.cp_nat(&k);
        let mut r = self.cut_thm("orOver_cases", &[l, pred, base]);
        for (x, h) in hs {
            let l = self.cp_nat(&k);
            let ty = self.m.st().apps(pred, &[l]);
            let h = self.cp_unsat(g, cx, ep, h)?;
            let h = self.cp_lam(*x, ty, h);
            r = self.m.st().apps(r, &[h]);
            k -= 1;
        }
        cx.memo.insert(at, r);
        Ok(r)
    }

    /// `UnsatProof.toExprProofCore`.
    fn cp_unsat(&mut self, g: &mut Grind, cx: &mut Cx, ep: usize, h: &Unsat) -> R<Expr> {
        let (ctx, t) = (cx.ctx[ep], cx.refl);
        Ok(match h {
            Unsat::Le(c) => {
                let h = self.cp_le(g, cx, ep, c)?;
                let p = self.cp_p(cx, ep, &c.p);
                self.cut_thm("le_unsat", &[ctx, p, t, h])
            }
            Unsat::Dvd(c) => {
                let h = self.cp_dvd(g, cx, ep, c)?;
                let (d, p) = (self.ga_int(&c.d), self.cp_p(cx, ep, &c.p));
                self.cut_thm("dvd_unsat", &[ctx, d, p, t, h])
            }
            Unsat::Eq(c) => {
                let h = self.cp_eq(g, cx, ep, c)?;
                let p = self.cp_p(cx, ep, &c.p);
                if c.p.is_unsat_eq() {
                    self.cut_thm("eq_unsat", &[ctx, p, t, h])
                } else {
                    let k = self.ga_int(&c.p.gcd_coeffs_nat());
                    self.cut_thm("eq_unsat_coeff", &[ctx, p, k, t, h])
                }
            }
            Unsat::Diseq(c) => {
                let h = self.cp_diseq(g, cx, ep, c)?;
                let p = self.cp_p(cx, ep, &c.p);
                self.cut_thm("diseq_unsat", &[ctx, p, t, h])
            }
            Unsat::Cooper(c1, c2, c3) => {
                let (h1, h2, h3) = (self.cp_le(g, cx, ep, c1)?, self.cp_le(g, cx, ep, c2)?, self.cp_dvd(g, cx, ep, c3)?);
                let (_, a, b) = gcd_ext(&c3.p.lead(), &c3.d);
                let (p1, p2, p3) = (self.cp_p(cx, ep, &c1.p), self.cp_p(cx, ep, &c2.p), self.cp_p(cx, ep, &c3.p));
                let (d, a, b) = (self.ga_int(&c3.d), self.ga_int(&a), self.ga_int(&b));
                self.cut_thm("cooper_unsat", &[ctx, p1, p2, p3, d, a, b, t, h1, h2, h3])
            }
        })
    }
}

/// `UnsatProof.collectDecVars`: the decisions among `dec` that `h` depends on.
pub(super) fn dec_vars(h: &Unsat, dec: &BTreeSet<u32>) -> BTreeSet<u32> {
    let mut found = BTreeSet::new();
    let mut seen: FxHashSet<*const ()> = FxHashSet::default();
    let mut todo = vec![];
    Node::of(h, &mut todo);
    while let Some(n) = todo.pop() {
        if !seen.insert(n.ptr()) {
            continue;
        }
        match n {
            Node::E(c) => match &c.h {
                EqH::Core(..) | EqH::CoreToInt(..) | EqH::Defn(..) | EqH::DefnNat(..) | EqH::DefnCommRing(..) | EqH::DefnNatCommRing(..) => {}
                EqH::Norm(a) | EqH::DivCoeffs(a) | EqH::Reorder(a) | EqH::CommRing(a, _) | EqH::Div(_, _, a) | EqH::Mod(_, _, a) => todo.push(Node::E(a.clone())),
                EqH::OfZeroDvd(a) => todo.push(Node::D(a.clone())),
                EqH::Subst(_, a, b) => todo.extend([Node::E(a.clone()), Node::E(b.clone())]),
                EqH::OfLeGe(a, b) => todo.extend([Node::L(a.clone()), Node::L(b.clone())]),
                EqH::Mul(_, cs) => todo.extend(cs.iter().map(|c| Node::E(c.2.clone()))),
                EqH::Pow(_, a, _, b) => todo.extend(a.iter().chain(b).map(|a| Node::E(a.clone()))),
            },
            Node::D(c) => match &c.h {
                DvdH::Core(_) | DvdH::CoreOfNat(..) => {}
                DvdH::Cooper1(s) | DvdH::Cooper2(s) => todo.push(Node::S(s.clone())),
                DvdH::Norm(a) | DvdH::DivCoeffs(a) | DvdH::Elim(a) | DvdH::Reorder(a) | DvdH::CommRing(a, _) => todo.push(Node::D(a.clone())),
                DvdH::OfEq(_, a) => todo.push(Node::E(a.clone())),
                DvdH::SolveCombine(a, b) | DvdH::SolveElim(a, b) => todo.extend([Node::D(a.clone()), Node::D(b.clone())]),
                DvdH::Subst(_, a, b) => todo.extend([Node::E(a.clone()), Node::D(b.clone())]),
            },
            Node::L(c) => match &c.h {
                LeH::Core(_) | LeH::CoreNeg(..) | LeH::CoreToInt(..) | LeH::OfNatNonneg(_) | LeH::Bound(_) => {}
                LeH::Dec(x) => {
                    found.insert(*x);
                }
                LeH::Cooper(s) => todo.push(Node::S(s.clone())),
                LeH::Norm(a) | LeH::DivCoeffs(a) | LeH::Reorder(a) | LeH::CommRing(a, _) => todo.push(Node::L(a.clone())),
                LeH::Combine(a, b) | LeH::CombineDivCoeffs(a, b, _) => todo.extend([Node::L(a.clone()), Node::L(b.clone())]),
                LeH::DvdTight(a, b) | LeH::NegDvdTight(a, b) => todo.extend([Node::D(a.clone()), Node::L(b.clone())]),
                LeH::Subst(_, a, b) => todo.extend([Node::E(a.clone()), Node::L(b.clone())]),
                LeH::OfLeDiseq(a, b) => todo.extend([Node::L(a.clone()), Node::N(b.clone())]),
                LeH::OfDiseqSplit(_, _, _, xs) => found.extend(xs.iter().copied()),
            },
            Node::N(c) => match &c.h {
                DiseqH::Core0(..) | DiseqH::Core(..) | DiseqH::CoreToInt(..) => {}
                DiseqH::Norm(a) | DiseqH::DivCoeffs(a) | DiseqH::Neg(a) | DiseqH::Reorder(a) | DiseqH::CommRing(a, _) => todo.push(Node::N(a.clone())),
                DiseqH::Subst(_, a, b) => todo.extend([Node::E(a.clone()), Node::N(b.clone())]),
            },
            Node::S(s) => {
                Node::of_pred(&s.pred, &mut todo);
                match &s.h {
                    CooperH::Dec(x) => {
                        found.insert(*x);
                    }
                    CooperH::Last(_, xs) => found.extend(xs.iter().copied()),
                }
            }
        }
    }
    found.retain(|x| dec.contains(x));
    found
}
