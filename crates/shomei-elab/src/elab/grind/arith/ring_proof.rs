//! The proofs of the ring solver (`Lean/Meta/Tactic/Grind/Arith/CommRing/Proof.lean`): each step is a theorem whose
//! side condition the kernel computes. The variables a proof does not use are left out of its context.
#![forbid(unsafe_code)]
use super::alg::{Alg, Op};
use super::poly::{Mon, Poly, RE, Var};
use super::ring::{Deriv, Diseq, EqC, EqH};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::grind::Grind;
use crate::expr::Expr;
use crate::level::Level;
use crate::meta::{R, err};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// The variables of a proof, by their places in its context.
#[derive(Default)]
pub(in crate::elab) struct Ren(BTreeMap<Var, Var>);

impl Ren {
    pub fn new(used: BTreeSet<Var>) -> Ren {
        Ren(used.into_iter().enumerate().map(|(i, x)| (x, i as Var)).collect())
    }
    pub fn var(&self, x: Var) -> Var {
        self.0.get(&x).copied().unwrap_or(x)
    }
    pub fn vars(&self) -> impl Iterator<Item = Var> + '_ {
        self.0.keys().copied()
    }
    fn mon(&self, m: &Mon) -> Mon {
        Mon(m.0.iter().map(|&(x, k)| (self.var(x), k)).collect())
    }
    pub fn poly(&self, p: &Poly) -> Poly {
        Poly { terms: p.terms.iter().map(|(k, m)| (k.clone(), self.mon(m))).collect(), k: p.k.clone() }
    }
    pub fn re(&self, e: &RE) -> RE {
        let go = |a: &RE| Arc::new(self.re(a));
        match e {
            RE::Var(x) => RE::Var(self.var(*x)),
            RE::Neg(a) => RE::Neg(go(a)),
            RE::Add(a, b) => RE::Add(go(a), go(b)),
            RE::Sub(a, b) => RE::Sub(go(a), go(b)),
            RE::Mul(a, b) => RE::Mul(go(a), go(b)),
            RE::Pow(a, k) => RE::Pow(go(a), *k),
            RE::Num(_) | RE::NatCast(_) | RE::IntCast(_) => e.clone(),
        }
    }
}

/// What a proof is made of.
#[derive(Default)]
struct Used {
    vars: BTreeSet<Var>,
    svars: BTreeSet<Var>,
    seen: FxHashSet<*const EqC>,
}

impl Used {
    fn re(&mut self, e: &RE) {
        e.vars(&mut |x| {
            self.vars.insert(x);
        });
    }
    fn sre(&mut self, e: &RE) {
        e.vars(&mut |x| {
            self.svars.insert(x);
        });
    }
    fn mon(&mut self, m: &Mon) {
        self.vars.extend(m.0.iter().map(|v| v.0));
    }
    fn poly(&mut self, p: &Poly) {
        p.vars(&mut |x| {
            self.vars.insert(x);
        });
    }
    fn eq(&mut self, c: &Arc<EqC>) {
        let mut todo = vec![c.clone()];
        while let Some(c) = todo.pop() {
            if !self.seen.insert(Arc::as_ptr(&c)) {
                continue;
            }
            self.poly(&c.p);
            match &c.h {
                EqH::Core(_, _, a, b) => {
                    self.re(a);
                    self.re(b);
                }
                EqH::CoreS(_, _, sa, sb, a, b) => {
                    self.sre(sa);
                    self.sre(sb);
                    self.re(a);
                    self.re(b);
                }
                EqH::Superpose(_, m1, c1, _, m2, c2) => {
                    self.mon(m1);
                    self.mon(m2);
                    todo.extend([c1.clone(), c2.clone()]);
                }
                EqH::Simp(_, c1, _, m, c2) => {
                    self.mon(m);
                    todo.extend([c1.clone(), c2.clone()]);
                }
                EqH::Mul(_, c1) | EqH::Div(_, c1) => todo.push(c1.clone()),
                EqH::Gcd(_, _, c1, c2) | EqH::NumEq0(_, c1, c2) => todo.extend([c1.clone(), c2.clone()]),
            }
        }
    }
    fn deriv(&mut self, d: &Arc<Deriv>) {
        let mut d = d;
        loop {
            self.poly(d.p());
            match &**d {
                Deriv::Input(_) => return,
                Deriv::Step(_, _, e, _, m, c) => {
                    self.mon(m);
                    self.eq(c);
                    d = e;
                }
                Deriv::NormEq0(_, e, c) => {
                    self.eq(c);
                    d = e;
                }
            }
        }
    }
}

/// `ProofM`.
struct Cx {
    ty: Expr,
    u: Level,
    ring: Expr,
    char_: Option<(Expr, BigInt)>,
    no_zero_div: Option<Expr>,
    ren: Ren,
    ctx: Expr,
    sren: Ren,
    /// The type, the universe, the instance, the context.
    s: Option<(Expr, Level, Expr, Expr)>,
    memo: FxHashMap<*const EqC, Expr>,
}

impl<C: Core> Elab<C> {
    fn rp(&mut self, c: &str, us: &[Level], args: &[Expr]) -> Expr {
        self.mk_const_app(&format!("Lean.Grind.CommRing.{c}"), us, args)
    }

    /// `toContextExpr` of the variables of `ren`.
    pub(in crate::elab) fn ring_context(&mut self, g: &mut Grind, a: Alg, ren: &Ren) -> R<Expr> {
        let k = self.ga_nat_lit(0);
        let zero = self.ga_app(g, a, Op::NatCast, &[k])?;
        let rec = g.arith.rec(a);
        let (ty, u) = (rec.ty, rec.u);
        let xs: Vec<Expr> = if ren.0.is_empty() { vec![] } else { ren.vars().map(|x| g.g.ring.vars(a).vars[x as usize]).collect() };
        Ok(self.ga_rarray(u, ty, &xs, zero))
    }

    /// `withProofContext`.
    fn rp_cx(&mut self, g: &mut Grind, r: usize, used: Used) -> R<Cx> {
        let alg = Alg::CommRing(r);
        let (ren, sren) = (Ren::new(used.vars), Ren::new(used.svars));
        let ctx = self.ring_context(g, alg, &ren)?;
        let rec = &g.arith.rings[r];
        let Some(ring) = rec.comm_ring else { return err("internal error: a ring that is not commutative") };
        let (ty, u, char_, no_zero_div) = (rec.ty, rec.u, rec.nonzero_char().cloned(), rec.no_zero_div);
        let s = match rec.semiring_id {
            Some(s) => {
                let ctx = self.ring_context(g, Alg::CommSemiring(s), &sren)?;
                let rec = &g.arith.semirings[s];
                Some((rec.ty, rec.u, rec.semiring, ctx))
            }
            None => None,
        };
        Ok(Cx { ty, u, ring, char_, no_zero_div, ren, ctx, sren, s, memo: FxHashMap::default() })
    }

    /// `mkStepBasicPrefix`, with the rest of the arguments.
    fn rp_basic(&mut self, cx: &Cx, thm: &str, args: &[Expr]) -> Expr {
        let mut a = vec![cx.ty, cx.ring, cx.ctx];
        a.extend_from_slice(args);
        self.rp(thm, &[cx.u], &a)
    }

    /// `mkStepPrefix`, with the rest of the arguments.
    fn rp_step(&mut self, cx: &Cx, thm: &str, args: &[Expr]) -> Expr {
        let Some((inst, c)) = &cx.char_ else { return self.rp_basic(cx, &format!("Stepwise.{thm}"), args) };
        let c = self.m.mk_nat_big(c.magnitude().clone());
        let mut a = vec![cx.ty, c, cx.ring, *inst, cx.ctx];
        a.extend_from_slice(args);
        self.rp(&format!("Stepwise.{thm}C"), &[cx.u], &a)
    }

    fn rp_poly(&mut self, cx: &Cx, p: &Poly) -> Expr {
        let p = cx.ren.poly(p);
        self.ga_poly_term(&p)
    }
    fn rp_mon(&mut self, cx: &Cx, m: &Mon) -> Expr {
        let m = cx.ren.mon(m);
        self.ga_mon_term(&m)
    }
    fn rp_re(&mut self, cx: &Cx, e: &RE) -> Expr {
        let e = cx.ren.re(e);
        self.ga_re_term(&e)
    }
    fn rp_sre(&mut self, cx: &Cx, e: &RE) -> Expr {
        let e = cx.sren.re(e);
        self.ga_re_term(&e)
    }

    /// `EqCnstr.toExprProof`.
    fn rp_eq(&mut self, g: &mut Grind, cx: &mut Cx, c: &Arc<EqC>) -> R<Expr> {
        if let Some(&h) = cx.memo.get(&Arc::as_ptr(c)) {
            return Ok(h);
        }
        let h = self.with_inc_rec_depth(|me| me.rp_eq_go(g, cx, c))?;
        cx.memo.insert(Arc::as_ptr(c), h);
        Ok(h)
    }

    fn rp_eq_go(&mut self, g: &mut Grind, cx: &mut Cx, c: &Arc<EqC>) -> R<Expr> {
        let rfl = self.gr_eager_true();
        let p = self.rp_poly(cx, &c.p);
        Ok(match &c.h {
            EqH::Core(a, b, ra, rb) => {
                let h = self.gr_eq_proof(g, *a, *b)?;
                let (ra, rb) = (self.rp_re(cx, ra), self.rp_re(cx, rb));
                self.rp_step(cx, "core", &[ra, rb, p, rfl, h])
            }
            EqH::CoreS(a, b, sa, sb, ra, rb) => {
                let h = self.gr_eq_proof(g, *a, *b)?;
                let Some((ty, u, inst, sctx)) = cx.s else { return err("`grind` internal error, semiring context is not available") };
                let (sa, sb) = (self.rp_sre(cx, sa), self.rp_sre(cx, sb));
                let h = self.mk_const_app("Lean.Grind.Ring.OfSemiring.of_eq", &[u], &[ty, inst, sctx, sa, sb, h]);
                let (ra, rb) = (self.rp_re(cx, ra), self.rp_re(cx, rb));
                self.rp_step(cx, "core", &[ra, rb, p, rfl, h])
            }
            EqH::Superpose(k1, m1, c1, k2, m2, c2) => {
                let (h1, h2) = (self.rp_eq(g, cx, c1)?, self.rp_eq(g, cx, c2)?);
                let (k1, k2) = (self.ga_int(k1), self.ga_int(k2));
                let (m1, m2) = (self.rp_mon(cx, m1), self.rp_mon(cx, m2));
                let (p1, p2) = (self.rp_poly(cx, &c1.p), self.rp_poly(cx, &c2.p));
                self.rp_step(cx, "superpose", &[k1, m1, p1, k2, m2, p2, p, rfl, h1, h2])
            }
            EqH::Simp(k1, c1, k2, m2, c2) => {
                let (h1, h2) = (self.rp_eq(g, cx, c1)?, self.rp_eq(g, cx, c2)?);
                let (k1, k2) = (self.ga_int(k1), self.ga_int(k2));
                let m2 = self.rp_mon(cx, m2);
                let (p1, p2) = (self.rp_poly(cx, &c1.p), self.rp_poly(cx, &c2.p));
                self.rp_step(cx, "simp", &[k1, p1, k2, m2, p2, p, rfl, h1, h2])
            }
            EqH::Mul(k, c1) => {
                let h = self.rp_eq(g, cx, c1)?;
                let (p1, k) = (self.rp_poly(cx, &c1.p), self.ga_int(k));
                self.rp_step(cx, "mul", &[p1, k, p, rfl, h])
            }
            EqH::Div(k, c1) => {
                let h = self.rp_eq(g, cx, c1)?;
                let Some(nz) = cx.no_zero_div else { return err("`grind` internal error, `NoNatZeroDivisors` instance is needed") };
                let (p1, k) = (self.rp_poly(cx, &c1.p), self.ga_int(k));
                self.rp_step(cx, "div", &[nz, p1, k, p, rfl, h])
            }
            EqH::Gcd(a, b, c1, c2) => {
                let (h1, h2) = (self.rp_eq(g, cx, c1)?, self.rp_eq(g, cx, c2)?);
                let (a, b) = (self.ga_int(a), self.ga_int(b));
                let (p1, p2) = (self.rp_poly(cx, &c1.p), self.rp_poly(cx, &c2.p));
                self.rp_basic(cx, "eq_gcd", &[a, b, p1, p2, p, rfl, h1, h2])
            }
            EqH::NumEq0(k, c1, c2) => {
                let (h1, h2) = (self.rp_eq(g, cx, c1)?, self.rp_eq(g, cx, c2)?);
                let k = self.m.mk_nat_big(k.magnitude().clone());
                let (p1, p2) = (self.rp_poly(cx, &c1.p), self.rp_poly(cx, &c2.p));
                self.rp_basic(cx, "eq_normEq0", &[k, p1, p2, p, rfl, h1, h2])
            }
        })
    }

    /// `derivToExprProof`: the multiplier, the first polynomial, and that it is so many times the last.
    fn rp_deriv(&mut self, g: &mut Grind, cx: &mut Cx, d: &Arc<Deriv>) -> R<(BigInt, Expr, Expr)> {
        let mut steps = vec![];
        let mut e = d;
        let p0 = loop {
            match &**e {
                Deriv::Input(p) => break self.rp_poly(cx, p),
                Deriv::Step(_, _, f, ..) | Deriv::NormEq0(_, f, _) => {
                    steps.push(e);
                    e = f;
                }
            }
        };
        let mut k = BigInt::one();
        let mut h = self.rp_basic(cx, "Stepwise.d_init", &[p0]);
        let rfl = self.gr_eager_true();
        while let Some(e) = steps.pop() {
            let kx = self.ga_int(&k);
            match &**e {
                Deriv::Step(p, k1, f, k2, m2, c) => {
                    let h2 = self.rp_eq(g, cx, c)?;
                    let (p1, p2, p) = (self.rp_poly(cx, f.p()), self.rp_poly(cx, &c.p), self.rp_poly(cx, p));
                    let (k2, m2) = (self.ga_int(k2), self.rp_mon(cx, m2));
                    h = if k1.is_one() {
                        self.rp_step(cx, "d_step1", &[kx, p0, p1, k2, m2, p2, p, rfl, h, h2])
                    } else {
                        let k1x = self.ga_int(k1);
                        self.rp_step(cx, "d_stepk", &[k1x, kx, p0, p1, k2, m2, p2, p, rfl, h, h2])
                    };
                    k *= k1;
                }
                Deriv::NormEq0(p, f, c) => {
                    let h2 = self.rp_eq(g, cx, c)?;
                    let a = self.m.mk_nat_big(c.p.k.abs().magnitude().clone());
                    let (p1, p2, p) = (self.rp_poly(cx, f.p()), self.rp_poly(cx, &c.p), self.rp_poly(cx, p));
                    h = self.rp_basic(cx, "d_normEq0", &[kx, a, p0, p1, p2, p, rfl, h, h2]);
                }
                Deriv::Input(_) => {}
            }
        }
        Ok((k, p0, h))
    }

    /// `mkImpEqExprProof`.
    fn rp_imp_eq(&mut self, g: &mut Grind, cx: &mut Cx, lhs: &RE, rhs: &RE, d: &Arc<Deriv>) -> R<Expr> {
        let (k, p0, h) = self.rp_deriv(g, cx, d)?;
        let (lhs, rhs) = (self.rp_re(cx, lhs), self.rp_re(cx, rhs));
        let p = self.rp_poly(cx, d.p());
        let rfl = self.gr_eager_true();
        if k.is_one() {
            return Ok(self.rp_step(cx, "imp_1eq", &[lhs, rhs, p0, p, rfl, h]));
        }
        let Some(nz) = cx.no_zero_div else { return err("`grind` internal error, `NoNatZeroDivisors` instance is needed") };
        let k = self.ga_int(&k);
        Ok(self.rp_step(cx, "imp_keq", &[nz, k, lhs, rhs, p0, p, rfl, h]))
    }

    /// `EqCnstr.setUnsat`.
    pub(in crate::elab) fn ring_unsat(&mut self, g: &mut Grind, r: usize, c: &Arc<EqC>) -> R<()> {
        let mut used = Used::default();
        used.eq(c);
        let cx = &mut self.rp_cx(g, r, used)?;
        let h = self.rp_eq(g, cx, c)?;
        let p = self.rp_poly(cx, &c.p);
        let rfl = self.gr_eager_true();
        let rec = &g.arith.rings[r];
        let (char_, field) = (rec.char_.clone(), rec.field);
        let h = if let Some((inst, n)) = char_ {
            let k = self.ga_int(&c.p.k);
            if n.is_zero() {
                self.rp_step(cx, "unsat_eq", &[inst, p, k, rfl, h])
            } else {
                self.rp_step(cx, "unsat_eq", &[p, k, rfl, h])
            }
        } else if let Some(field) = field {
            self.rp("one_eq_zero_unsat", &[cx.u], &[cx.ty, field, cx.ctx, p, rfl, h])
        } else {
            return err("`grind ring` internal error, unexpected unsat eq proof");
        };
        self.gr_close(g, h)
    }

    /// `DiseqCnstr.setUnsat`.
    pub(in crate::elab) fn ring_diseq_unsat(&mut self, g: &mut Grind, r: usize, c: &Diseq) -> R<()> {
        let mut used = Used::default();
        used.re(&c.rl);
        used.re(&c.rr);
        used.deriv(&c.d);
        if let Some((a, b)) = &c.semiring {
            used.sre(a);
            used.sre(b);
        }
        let cx = &mut self.rp_cx(g, r, used)?;
        let h = self.rp_imp_eq(g, cx, &c.rl, &c.rr, &c.d)?;
        let Some(ne) = self.gr_diseq_proof(g, c.lhs, c.rhs)? else { return err("internal `grind` error, failed to build disequality proof") };
        let ne = match &c.semiring {
            Some((sa, sb)) => {
                let cancel = match g.arith.rings[r].semiring_id {
                    Some(s) => self.ga_add_right_cancel(g, s)?,
                    None => None,
                };
                let (Some((ty, u, inst, sctx)), Some(cancel)) = (cx.s, cancel) else {
                    return err("`grind` internal error, `AddRightCancel` instance is not available");
                };
                let (sa, sb) = (self.rp_sre(cx, sa), self.rp_sre(cx, sb));
                self.mk_const_app("Lean.Grind.Ring.OfSemiring.of_diseq", &[u], &[ty, inst, cancel, sctx, sa, sb, ne])
            }
            None => ne,
        };
        let h = self.m.st().app(ne, h);
        self.gr_close(g, h)
    }

    /// `propagateEq`.
    #[expect(clippy::too_many_arguments)]
    pub(in crate::elab) fn ring_propagate_eq(&mut self, g: &mut Grind, r: usize, a: Expr, b: Expr, ra: &RE, rb: &RE, d: &Arc<Deriv>) -> R<()> {
        let mut used = Used::default();
        used.re(ra);
        used.re(rb);
        used.deriv(d);
        let cx = &mut self.rp_cx(g, r, used)?;
        let h = self.rp_imp_eq(g, cx, ra, rb, d)?;
        let want = self.ring_eq(g, Alg::CommRing(r), a, b);
        let h = self.ga_hint(h, want);
        self.gr_push_eq(g, a, b, h);
        Ok(())
    }

    /// `setSemiringDiseqUnsat` and its kin: both sides have one normal form.
    pub(in crate::elab) fn ring_norm_unsat(&mut self, g: &mut Grind, alg: Alg, a: Expr, b: Expr, x: &RE, y: &RE) -> R<()> {
        let Some(ne) = self.gr_diseq_proof(g, a, b)? else { return err("internal `grind` error, failed to build disequality proof") };
        let h = self.ring_norm_eq(g, alg, x, y)?;
        let h = self.m.st().app(ne, h);
        self.gr_close(g, h)
    }

    /// That `x = y`, of one normal form.
    pub(in crate::elab) fn ring_norm_eq(&mut self, g: &mut Grind, alg: Alg, x: &RE, y: &RE) -> R<Expr> {
        let mut used = Used::default();
        used.re(x);
        used.re(y);
        let ren = Ren::new(used.vars);
        let ctx = self.ring_context(g, alg, &ren)?;
        let (x, y) = (self.ga_re_term(&ren.re(x)), self.ga_re_term(&ren.re(y)));
        let rfl = self.gr_eager_true();
        let rec = g.arith.rec(alg);
        let (ty, u, semiring, ring, cs, cr, char_) =
            (rec.ty, rec.u, rec.semiring, rec.ring, rec.comm_semiring, rec.comm_ring, rec.char_.clone());
        let missing = || crate::meta::Ex::error("internal error: an instance of the ring is missing");
        Ok(match alg {
            Alg::CommRing(_) => {
                let i = cr.ok_or_else(missing)?;
                self.rp("Expr.eq_of_toPoly_eq", &[u], &[ty, i, ctx, x, y, rfl])
            }
            Alg::Ring(_) => {
                let i = ring.ok_or_else(missing)?;
                match char_ {
                    Some((ci, c)) => {
                        let c = self.m.mk_nat_big(c.magnitude().clone());
                        self.rp("Expr.eq_of_toPolyC_nc_eq", &[u], &[ty, c, i, ci, ctx, x, y, rfl])
                    }
                    None => self.rp("Expr.eq_of_toPoly_nc_eq", &[u], &[ty, i, ctx, x, y, rfl]),
                }
            }
            Alg::CommSemiring(_) => {
                let i = cs.ok_or_else(missing)?;
                self.rp("eq_normS", &[u], &[ty, i, ctx, x, y, rfl])
            }
            Alg::Semiring(_) => self.rp("eq_normS_nc", &[u], &[ty, semiring, ctx, x, y, rfl]),
        })
    }

    /// `mkLeIffProof`, `mkLtIffProof`, `mkEqIffProof` and those without commutativity: the theorem `thm` (without
    /// `_nc`) at the instances `insts` that follow the ring's, about the sides `[lhs, rhs, lhs', rhs']`.
    pub(in crate::elab) fn ring_iff_proof(&mut self, g: &mut Grind, alg: Alg, thm: &str, insts: &[Expr], sides: [&RE; 4]) -> R<Expr> {
        let mut used = Used::default();
        sides.iter().for_each(|e| used.re(e));
        let ren = Ren::new(used.vars);
        let ctx = self.ring_context(g, alg, &ren)?;
        let rec = g.arith.rec(alg);
        let (ty, u) = (rec.ty, rec.u);
        let (inst, nc) = match alg {
            Alg::CommRing(_) => (rec.comm_ring, ""),
            _ => (rec.ring, "_nc"),
        };
        let Some(inst) = inst else { return err("internal error: an instance of the ring is missing") };
        let mut args = vec![ty, inst];
        args.extend_from_slice(insts);
        args.push(ctx);
        for e in sides {
            args.push(self.ga_re_term(&ren.re(e)));
        }
        args.push(self.gr_eager_true());
        Ok(self.rp(&format!("{thm}{nc}"), &[u], &args))
    }
}
