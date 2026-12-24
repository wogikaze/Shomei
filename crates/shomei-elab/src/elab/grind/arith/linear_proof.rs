//! The proofs of linear arithmetic over modules (`Lean/Meta/Tactic/Grind/Arith/Linear/Proof.lean`).
#![forbid(unsafe_code)]
use super::alg::Alg;
use super::linear::{Diseq, DiseqH, Ineq, IneqH, LE, LEq, LEqH, LPoly, Rel, RingC, RingH, SInfo, Unsat, Var};
use super::ring_proof::Ren;
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::grind::Grind;
use crate::expr::{BI, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{R, err};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::sync::Arc;

/// The parts of a derivation.
#[derive(Clone)]
enum Node {
    I(Arc<Ineq>),
    D(Arc<Diseq>),
    E(Arc<LEq>),
    R(Arc<RingC>),
}

impl Node {
    fn of(h: &Unsat) -> Node {
        match h {
            Unsat::Diseq(c) => Node::D(c.clone()),
            Unsat::Lt(c) => Node::I(c.clone()),
        }
    }
    fn ptr(&self) -> *const () {
        match self {
            Node::I(c) => Arc::as_ptr(c).cast(),
            Node::D(c) => Arc::as_ptr(c).cast(),
            Node::E(c) => Arc::as_ptr(c).cast(),
            Node::R(c) => Arc::as_ptr(c).cast(),
        }
    }
}

/// The variables a derivation speaks of.
#[derive(Default)]
struct Used {
    vars: BTreeSet<Var>,
    ring: BTreeSet<Var>,
    seen: FxHashSet<*const ()>,
}

impl Used {
    fn poly(&mut self, p: &LPoly) {
        self.vars.extend(p.0.iter().map(|t| t.1));
    }
    fn le(&mut self, e: &LE) {
        e.vars(&mut |x| {
            self.vars.insert(x);
        });
    }
    fn walk(&mut self, n: Node) {
        let mut todo = vec![n];
        while let Some(n) = todo.pop() {
            if !self.seen.insert(n.ptr()) {
                continue;
            }
            match n {
                Node::I(c) => {
                    self.poly(&c.p);
                    match &c.h {
                        IneqH::Core(_, a, b) | IneqH::NotCore(_, a, b) | IneqH::OfEq(_, _, a, b) => {
                            self.le(a);
                            self.le(b);
                        }
                        IneqH::CoreOfNat(_, _, a, b) | IneqH::NotCoreOfNat(_, _, a, b) | IneqH::OfEqOfNat(_, _, _, a, b) => {
                            self.le(a);
                            self.le(b);
                        }
                        IneqH::Ring(c, a) | IneqH::RingEq(c, a) => {
                            self.le(a);
                            todo.push(Node::R(c.clone()));
                        }
                        IneqH::Combine(a, b) => todo.extend([Node::I(a.clone()), Node::I(b.clone())]),
                        IneqH::OfDiseqSplit(a, _, h, _) => todo.extend([Node::D(a.clone()), Node::of(h)]),
                        IneqH::Subst(a, b) => todo.extend([Node::E(a.clone()), Node::I(b.clone())]),
                        IneqH::Dec(_) | IneqH::OneGtZero => {}
                    }
                }
                Node::D(c) => {
                    self.poly(&c.p);
                    match &c.h {
                        DiseqH::Core(_, _, a, b) | DiseqH::CoreOfNat(_, _, _, a, b) => {
                            self.le(a);
                            self.le(b);
                        }
                        DiseqH::Ring(c, a) => {
                            self.le(a);
                            todo.push(Node::R(c.clone()));
                        }
                        DiseqH::Neg(a) => todo.push(Node::D(a.clone())),
                        DiseqH::Subst(_, _, a, b) | DiseqH::Subst1(_, a, b) => todo.extend([Node::E(a.clone()), Node::D(b.clone())]),
                        DiseqH::OneNeZero => {}
                    }
                }
                Node::E(c) => {
                    self.poly(&c.p);
                    match &c.h {
                        LEqH::Core(_, _, a, b) | LEqH::CoreOfNat(_, _, _, a, b) => {
                            self.le(a);
                            self.le(b);
                        }
                        LEqH::Neg(a) | LEqH::Coeff(_, a) => todo.push(Node::E(a.clone())),
                        LEqH::Subst(x, a, b) => {
                            self.vars.insert(*x);
                            todo.extend([Node::E(a.clone()), Node::E(b.clone())]);
                        }
                    }
                }
                Node::R(c) => {
                    c.p.vars(&mut |x| {
                        self.ring.insert(x);
                    });
                    match &c.h {
                        RingH::Core(_, _, a, b) | RingH::NotCore(_, a, b) => {
                            for e in [a, b] {
                                e.vars(&mut |x| {
                                    self.ring.insert(x);
                                });
                            }
                        }
                        RingH::Symm(a) => todo.push(Node::R(a.clone())),
                        RingH::CancelDen(a, _, x, _) => {
                            self.ring.insert(*x);
                            todo.push(Node::R(a.clone()));
                        }
                    }
                }
            }
        }
    }
}

struct Cx {
    s: usize,
    i: Arc<SInfo>,
    ren: Ren,
    ctx: Expr,
    rren: Ren,
    rctx: Option<Expr>,
    memo: FxHashMap<*const (), Expr>,
}

/// The instances a lemma asks for between the module (or ring) and its context.
#[derive(Clone, Copy)]
enum Pre {
    None,
    NoNatDiv,
    /// `[LE] [LT] [LawfulOrderLT] [IsPreorder]`
    Lawful,
    /// `[LE] [IsPreorder] [OrderedAdd]`
    Ord,
    /// `[LE] [LT] [LawfulOrderLT] [IsPreorder] [OrderedAdd]`
    LawfulOrd,
    /// `[LE] [LT] [LawfulOrderLT] [IsLinearOrder] [OrderedAdd]`
    Lin,
    /// `[LE]`
    Le,
    /// `[LT]`
    Lt,
    /// `[LE] [LT] [IsPreorder] [OrderedRing]`
    RingOrd,
    /// `[LE] [LT] [LawfulOrderLT] [IsPreorder] [OrderedRing]`
    RingLawful,
    /// `[LE] [LT] [LawfulOrderLT] [IsLinearOrder] [OrderedRing]`
    RingLin,
}

impl Pre {
    fn insts(self, i: &SInfo) -> R<Vec<Expr>> {
        let v: Vec<Option<Expr>> = match self {
            Pre::None => vec![],
            Pre::NoNatDiv => vec![i.no_nat_div],
            Pre::Lawful => vec![i.le, i.lt, i.lawful_lt, i.preorder],
            Pre::Ord => vec![i.le, i.preorder, i.ordered_add],
            Pre::LawfulOrd => vec![i.le, i.lt, i.lawful_lt, i.preorder, i.ordered_add],
            Pre::Lin => vec![i.le, i.lt, i.lawful_lt, i.linear, i.ordered_add],
            Pre::Le => vec![i.le],
            Pre::Lt => vec![i.lt],
            Pre::RingOrd => vec![i.le, i.lt, i.preorder, i.ordered_ring],
            Pre::RingLawful => vec![i.le, i.lt, i.lawful_lt, i.preorder, i.ordered_ring],
            Pre::RingLin => vec![i.le, i.lt, i.lawful_lt, i.linear, i.ordered_ring],
        };
        match v.into_iter().collect::<Option<Vec<_>>>() {
            Some(v) => Ok(v),
            None => err("`grind linarith` internal error, an instance of the structure is missing"),
        }
    }
}

const ZERO: Level = LevelStore::ZERO;

impl<C: Core> Elab<C> {
    /// `withProofContext`.
    fn lp_cx(&mut self, g: &mut Grind, s: usize, used: Used) -> R<Cx> {
        let i = g.g.linear.structs[s].i.clone();
        let (ren, rren) = (Ren::new(used.vars), Ren::new(used.ring));
        let vars: Vec<Expr> = ren.vars().map(|x| g.g.linear.structs[s].vars[x as usize]).collect();
        let ctx = self.ga_rarray(i.u, i.ty, &vars, i.zero);
        let rctx = match i.ring_id {
            Some(r) => Some(self.ring_context(g, Alg::CommRing(r), &rren)?),
            None => None,
        };
        Ok(Cx { s, i, ren, ctx, rren, rctx, memo: FxHashMap::default() })
    }

    /// A lemma of `Lean.Grind.Linarith` over the module, with the arguments after the context.
    fn lp(&mut self, cx: &Cx, thm: &str, pre: Pre, args: &[Expr]) -> R<Expr> {
        let mut a = vec![cx.i.ty, cx.i.module];
        a.extend(pre.insts(&cx.i)?);
        a.push(cx.ctx);
        a.extend_from_slice(args);
        Ok(self.mk_const_app(&format!("Lean.Grind.Linarith.{thm}"), &[cx.i.u], &a))
    }
    /// A lemma of `Lean.Grind.CommRing`.
    fn lp_ring(&mut self, cx: &Cx, thm: &str, pre: Pre, args: &[Expr]) -> R<Expr> {
        let (Some(ring), Some(ctx)) = (cx.i.comm_ring, cx.rctx) else {
            return err("`grind linarith` internal error, structure is not a commutative ring");
        };
        let mut a = vec![cx.i.ty, ring];
        a.extend(pre.insts(&cx.i)?);
        a.push(ctx);
        a.extend_from_slice(args);
        Ok(self.mk_const_app(&format!("Lean.Grind.CommRing.{thm}"), &[cx.i.u], &a))
    }

    fn lp_poly(&mut self, cx: &Cx, p: &LPoly) -> Expr {
        let p = LPoly(p.0.iter().map(|(k, x)| (k.clone(), cx.ren.var(*x))).collect());
        self.lin_poly_term(&p)
    }
    fn lp_le(&mut self, cx: &Cx, e: &LE) -> Expr {
        fn go(r: &Ren, e: &LE) -> LE {
            let f = |a: &LE| Arc::new(go(r, a));
            match e {
                LE::Zero => LE::Zero,
                LE::Var(x) => LE::Var(r.var(*x)),
                LE::Add(a, b) => LE::Add(f(a), f(b)),
                LE::Sub(a, b) => LE::Sub(f(a), f(b)),
                LE::Neg(a) => LE::Neg(f(a)),
                LE::NatMul(k, a) => LE::NatMul(k.clone(), f(a)),
                LE::IntMul(k, a) => LE::IntMul(k.clone(), f(a)),
            }
        }
        let e = go(&cx.ren, e);
        self.lin_le_term(&e)
    }

    /// `mkOfEqTrueCore` and `mkOfEqFalseCore` of what is known of `e`.
    pub(in crate::elab) fn ga_fact(&mut self, g: &mut Grind, e: Expr, value: bool) -> R<Expr> {
        if value {
            let h = self.gr_true_proof(g, e)?;
            Ok(self.mk_const_app("of_eq_true", &[], &[e, h]))
        } else {
            let h = self.gr_false_proof(g, e)?;
            Ok(self.mk_const_app("of_eq_false", &[], &[e, h]))
        }
    }
    fn lp_diseq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<Expr> {
        match self.gr_diseq_proof(g, a, b)? {
            Some(h) => Ok(h),
            None => err("internal `grind` error, failed to build disequality proof"),
        }
    }

    /// `RingIneqCnstr.toExprProof` and its kin.
    fn lp_ring_c(&mut self, g: &mut Grind, cx: &mut Cx, c: &Arc<RingC>) -> R<Expr> {
        let key = Arc::as_ptr(c).cast();
        if let Some(&h) = cx.memo.get(&key) {
            return Ok(h);
        }
        let rfl = self.gr_eager_true();
        let p = self.ga_poly_term(&cx.rren.poly(&c.p));
        let h = match &c.h {
            RingH::Core(a, b, x, y) => {
                let h = match c.rel {
                    Rel::Le | Rel::Lt => self.ga_fact(g, *a, true)?,
                    Rel::Eq => self.gr_eq_proof(g, *a, *b)?,
                    Rel::Ne => self.lp_diseq(g, *a, *b)?,
                };
                let (thm, pre) = match c.rel {
                    Rel::Le => ("le_norm", Pre::RingOrd),
                    Rel::Lt => ("lt_norm", Pre::RingLawful),
                    Rel::Eq => ("eq_norm", Pre::None),
                    Rel::Ne => ("diseq_norm", Pre::None),
                };
                let (x, y) = (self.ga_re_term(&cx.rren.re(x)), self.ga_re_term(&cx.rren.re(y)));
                self.lp_ring(cx, thm, pre, &[x, y, p, rfl, h])?
            }
            RingH::NotCore(e, x, y) => {
                let h = self.ga_fact(g, *e, false)?;
                let thm = if c.rel == Rel::Lt { "not_le_norm" } else { "not_lt_norm" };
                let (x, y) = (self.ga_re_term(&cx.rren.re(x)), self.ga_re_term(&cx.rren.re(y)));
                self.lp_ring(cx, thm, Pre::RingLin, &[x, y, p, rfl, h])?
            }
            RingH::Symm(d) => {
                let h = self.lp_ring_c(g, cx, d)?;
                let q = self.ga_poly_term(&cx.rren.poly(&d.p));
                self.lp_ring(cx, "Stepwise.inv", Pre::None, &[q, p, rfl, h])?
            }
            RingH::CancelDen(d, val, x, n) => {
                let h = self.lp_ring_c(g, cx, d)?;
                let k = val.pow(*n);
                let q = self.ga_poly_term(&cx.rren.poly(&d.p));
                let p1 = self.ga_poly_term(&cx.rren.poly(&d.p.mul_const(&k)));
                let k = self.ga_int(&k);
                let (mul, mul_pre, cancel, cancel_pre) = match c.rel {
                    Rel::Le => ("le_mul", Pre::RingOrd, "le_cancel_var", Pre::Le),
                    Rel::Lt => ("lt_mul", Pre::RingLawful, "lt_cancel_var", Pre::Lt),
                    Rel::Eq => ("Stepwise.eq_mul", Pre::None, "eq_cancel_var", Pre::None),
                    Rel::Ne => ("Stepwise.diseq_mul", Pre::NoNatDiv, "diseq_cancel_var", Pre::None),
                };
                let h = self.lp_ring(cx, mul, mul_pre, &[q, k, p1, rfl, h])?;
                let (Some(field), Some((ci, _))) = (cx.i.field, cx.i.char_.clone()) else {
                    return err("`grind linarith` internal error, structure is not a field");
                };
                let v = self.ga_int(val);
                let one = self.mk_const_app("Lean.Grind.CommRing.inv_int_eq'", &[cx.i.u], &[cx.i.ty, field, ci, v, rfl]);
                let x = self.m.st().nat_lit(cx.rren.var(*x).into());
                self.lp_ring(cx, cancel, cancel_pre, &[v, x, p1, p, rfl, one, h])?
            }
        };
        cx.memo.insert(key, h);
        Ok(h)
    }

    /// The facts of a semimodule in its envelope: `OfNatModule.of_eq` and its kin.
    fn lp_of_nat(&mut self, g: &mut Grind, n: usize, thm: &str, insts: &[Option<Expr>], a: Expr, b: Expr, h: Expr) -> R<Expr> {
        let ns = g.g.linear.nats[n].clone();
        let (x, hx) = self.lin_of_nat(g, n, a)?;
        let (y, hy) = self.lin_of_nat(g, n, b)?;
        let Some(insts) = insts.iter().copied().collect::<Option<Vec<_>>>() else {
            return err("`grind linarith` internal error, an instance of the structure is missing");
        };
        let mut args = vec![ns.ty, ns.module];
        args.extend(insts);
        args.extend([a, b, x, y, hx, hy, h]);
        Ok(self.mk_const_app(&format!("Lean.Grind.IntModule.OfNatModule.{thm}"), &[ns.u], &args))
    }

    /// `IneqCnstr.toExprProof`.
    fn lp_ineq(&mut self, g: &mut Grind, cx: &mut Cx, c: &Arc<Ineq>) -> R<Expr> {
        let key = Arc::as_ptr(c).cast();
        if let Some(&h) = cx.memo.get(&key) {
            return Ok(h);
        }
        let h = self.with_inc_rec_depth(|me| me.lp_ineq_go(g, cx, c))?;
        cx.memo.insert(key, h);
        Ok(h)
    }
    fn lp_ineq_go(&mut self, g: &mut Grind, cx: &mut Cx, c: &Arc<Ineq>) -> R<Expr> {
        let rfl = self.gr_eager_true();
        let p = self.lp_poly(cx, &c.p);
        let norm = if c.strict { ("lt_norm", Pre::LawfulOrd) } else { ("le_norm", Pre::Ord) };
        let not_norm = if c.strict { "not_le_norm" } else { "not_lt_norm" };
        match &c.h {
            IneqH::Core(e, x, y) => {
                let h = self.ga_fact(g, *e, true)?;
                let (x, y) = (self.lp_le(cx, x), self.lp_le(cx, y));
                self.lp(cx, norm.0, norm.1, &[x, y, p, rfl, h])
            }
            IneqH::NotCore(e, x, y) => {
                let h = self.ga_fact(g, *e, false)?;
                let (x, y) = (self.lp_le(cx, x), self.lp_le(cx, y));
                self.lp(cx, not_norm, Pre::Lin, &[x, y, p, rfl, h])
            }
            IneqH::Ring(r, x) => {
                let h = self.lp_ring_c(g, cx, r)?;
                let q = self.ga_poly_term(&cx.rren.poly(&r.p));
                let (thm, pre) = if c.strict { ("lt_int_module", Pre::Lt) } else { ("le_int_module", Pre::Le) };
                let h = self.lp_ring(cx, thm, pre, &[q, h])?;
                let (x, zero) = (self.lp_le(cx, x), self.lp_le(cx, &LE::Zero));
                self.lp(cx, norm.0, norm.1, &[x, zero, p, rfl, h])
            }
            IneqH::CoreOfNat(e, n, x, y) => {
                let h = self.ga_fact(g, *e, true)?;
                let a = self.m.st_ref().app_args(*e).1;
                let ns = g.g.linear.nats[*n].clone();
                let h = if c.strict {
                    self.lp_of_nat(g, *n, "of_lt", &[ns.le, ns.lt, ns.lawful_lt, ns.preorder, ns.ordered_add], a[2], a[3], h)?
                } else {
                    self.lp_of_nat(g, *n, "of_le", &[ns.le, ns.preorder, ns.ordered_add], a[2], a[3], h)?
                };
                let (x, y) = (self.lp_le(cx, x), self.lp_le(cx, y));
                self.lp(cx, norm.0, norm.1, &[x, y, p, rfl, h])
            }
            IneqH::NotCoreOfNat(e, n, x, y) => {
                let h = self.ga_fact(g, *e, false)?;
                let a = self.m.st_ref().app_args(*e).1;
                let ns = g.g.linear.nats[*n].clone();
                let h = if c.strict {
                    self.lp_of_nat(g, *n, "of_not_le", &[ns.le, ns.preorder, ns.ordered_add], a[2], a[3], h)?
                } else {
                    self.lp_of_nat(g, *n, "of_not_lt", &[ns.le, ns.lt, ns.lawful_lt, ns.preorder, ns.ordered_add], a[2], a[3], h)?
                };
                let (x, y) = (self.lp_le(cx, x), self.lp_le(cx, y));
                self.lp(cx, not_norm, Pre::Lin, &[x, y, p, rfl, h])
            }
            IneqH::Combine(a, b) => {
                let (thm, pre, a, b) = match (a.strict, b.strict) {
                    (true, true) => ("lt_lt_combine", Pre::LawfulOrd, a, b),
                    (true, false) => ("le_lt_combine", Pre::LawfulOrd, b, a),
                    (false, true) => ("le_lt_combine", Pre::LawfulOrd, a, b),
                    (false, false) => ("le_le_combine", Pre::Ord, a, b),
                };
                let (ha, hb) = (self.lp_ineq(g, cx, a)?, self.lp_ineq(g, cx, b)?);
                let (pa, pb) = (self.lp_poly(cx, &a.p), self.lp_poly(cx, &b.p));
                self.lp(cx, thm, pre, &[pa, pb, p, rfl, ha, hb])
            }
            IneqH::OneGtZero => {
                let i = cx.i.clone();
                let Some(insts) = [i.ring, i.le, i.lt, i.lawful_lt, i.preorder, i.ordered_ring, i.one].into_iter().collect::<Option<Vec<_>>>() else {
                    return err("`grind linarith` internal error, structure is not an ordered ring");
                };
                let h = self.gr_refl(g, insts[6], false)?;
                let mut args = vec![i.ty];
                args.extend_from_slice(&insts[..6]);
                args.extend([cx.ctx, p, rfl, h]);
                Ok(self.mk_const_app("Lean.Grind.Linarith.zero_lt_one", &[i.u], &args))
            }
            IneqH::OfEq(a, b, x, y) => {
                let h = self.gr_eq_proof(g, *a, *b)?;
                let (x, y) = (self.lp_le(cx, x), self.lp_le(cx, y));
                self.lp(cx, "le_of_eq", Pre::Ord, &[x, y, p, rfl, h])
            }
            IneqH::OfEqOfNat(a, b, n, x, y) => {
                let h = self.gr_eq_proof(g, *a, *b)?;
                let h = self.lp_of_nat(g, *n, "of_eq", &[], *a, *b, h)?;
                let (x, y) = (self.lp_le(cx, x), self.lp_le(cx, y));
                self.lp(cx, "le_of_eq", Pre::Ord, &[x, y, p, rfl, h])
            }
            IneqH::RingEq(r, x) => {
                let h = self.lp_ring_c(g, cx, r)?;
                let q = self.ga_poly_term(&cx.rren.poly(&r.p));
                let h = self.lp_ring(cx, "eq_int_module", Pre::None, &[q, h])?;
                let (x, zero) = (self.lp_le(cx, x), self.lp_le(cx, &LE::Zero));
                self.lp(cx, "le_of_eq", Pre::Ord, &[x, zero, p, rfl, h])
            }
            IneqH::Dec(x) => Ok(self.m.st().fvar(*x)),
            IneqH::OfDiseqSplit(d, x, h, _) => {
                let hf = self.lp_unsat(g, cx, h)?;
                let Some(lt) = cx.i.lt_fn else { return err("`grind linarith` internal error, structure is not an ordered module") };
                let e = self.lin_poly(g, cx.s, &d.p);
                let t = self.m.st().apps(lt, &[e, cx.i.zero]);
                let body = self.m.st().abstract_fvars(hf, &[*x]);
                let name = self.m.n("h");
                let not = self.m.st().lam(name, BI::Default, t, body);
                let hd = self.lp_dis(g, cx, d)?;
                let q = self.lp_poly(cx, &d.p);
                self.lp(cx, "diseq_split_resolve", Pre::Lin, &[q, p, rfl, hd, not])
            }
            IneqH::Subst(..) => err("NIY"),
        }
    }

    /// `DiseqCnstr.toExprProof`.
    fn lp_dis(&mut self, g: &mut Grind, cx: &mut Cx, c: &Arc<Diseq>) -> R<Expr> {
        let key = Arc::as_ptr(c).cast();
        if let Some(&h) = cx.memo.get(&key) {
            return Ok(h);
        }
        let rfl = self.gr_eager_true();
        let p = self.lp_poly(cx, &c.p);
        let h = match &c.h {
            DiseqH::Core(a, b, x, y) => {
                let h = self.lp_diseq(g, *a, *b)?;
                let (x, y) = (self.lp_le(cx, x), self.lp_le(cx, y));
                self.lp(cx, "diseq_norm", Pre::None, &[x, y, p, rfl, h])?
            }
            DiseqH::Ring(r, x) => {
                let h = self.lp_ring_c(g, cx, r)?;
                let q = self.ga_poly_term(&cx.rren.poly(&r.p));
                let h = self.lp_ring(cx, "diseq_int_module", Pre::None, &[q, h])?;
                let (x, zero) = (self.lp_le(cx, x), self.lp_le(cx, &LE::Zero));
                self.lp(cx, "diseq_norm", Pre::None, &[x, zero, p, rfl, h])?
            }
            DiseqH::CoreOfNat(a, b, n, x, y) => {
                let h = self.lp_diseq(g, *a, *b)?;
                let cancel = g.g.linear.nats[*n].add_right_cancel;
                let h = self.lp_of_nat(g, *n, "of_diseq", &[cancel], *a, *b, h)?;
                let (x, y) = (self.lp_le(cx, x), self.lp_le(cx, y));
                self.lp(cx, "diseq_norm", Pre::None, &[x, y, p, rfl, h])?
            }
            DiseqH::Neg(d) => {
                let h = self.lp_dis(g, cx, d)?;
                let q = self.lp_poly(cx, &d.p);
                self.lp(cx, "diseq_neg", Pre::None, &[q, p, rfl, h])?
            }
            DiseqH::Subst(k1, k2, a, b) => {
                let (ha, hb) = (self.lp_eq(g, cx, a)?, self.with_inc_rec_depth(|me| me.lp_dis(g, cx, b))?);
                let (k1, k2) = (self.ga_int(k1), self.ga_int(k2));
                let (pa, pb) = (self.lp_poly(cx, &a.p), self.lp_poly(cx, &b.p));
                self.lp(cx, "eq_diseq_subst", Pre::NoNatDiv, &[k1, k2, pa, pb, p, rfl, ha, hb])?
            }
            DiseqH::Subst1(k, a, b) => {
                let (ha, hb) = (self.lp_eq(g, cx, a)?, self.with_inc_rec_depth(|me| me.lp_dis(g, cx, b))?);
                let k = self.ga_int(k);
                let (pa, pb) = (self.lp_poly(cx, &a.p), self.lp_poly(cx, &b.p));
                self.lp(cx, "eq_diseq_subst1", Pre::None, &[k, pa, pb, p, rfl, ha, hb])?
            }
            DiseqH::OneNeZero => return err("not implemented yet"),
        };
        cx.memo.insert(key, h);
        Ok(h)
    }

    /// `EqCnstr.toExprProof`.
    fn lp_eq(&mut self, g: &mut Grind, cx: &mut Cx, c: &Arc<LEq>) -> R<Expr> {
        let key = Arc::as_ptr(c).cast();
        if let Some(&h) = cx.memo.get(&key) {
            return Ok(h);
        }
        let rfl = self.gr_eager_true();
        let p = self.lp_poly(cx, &c.p);
        let h = match &c.h {
            LEqH::Core(a, b, x, y) => {
                let h = self.gr_eq_proof(g, *a, *b)?;
                let (x, y) = (self.lp_le(cx, x), self.lp_le(cx, y));
                self.lp(cx, "eq_norm", Pre::None, &[x, y, p, rfl, h])?
            }
            LEqH::CoreOfNat(a, b, n, x, y) => {
                let h = self.gr_eq_proof(g, *a, *b)?;
                let h = self.lp_of_nat(g, *n, "of_eq", &[], *a, *b, h)?;
                let (x, y) = (self.lp_le(cx, x), self.lp_le(cx, y));
                self.lp(cx, "eq_norm", Pre::None, &[x, y, p, rfl, h])?
            }
            LEqH::Neg(d) => {
                let h = self.with_inc_rec_depth(|me| me.lp_eq(g, cx, d))?;
                let q = self.lp_poly(cx, &d.p);
                self.lp(cx, "eq_neg", Pre::None, &[q, p, rfl, h])?
            }
            LEqH::Coeff(k, d) => {
                let h = self.with_inc_rec_depth(|me| me.lp_eq(g, cx, d))?;
                let (q, k) = (self.lp_poly(cx, &d.p), self.m.mk_nat_big(k.magnitude().clone()));
                self.lp(cx, "eq_coeff", Pre::NoNatDiv, &[q, p, k, rfl, h])?
            }
            LEqH::Subst(x, a, b) => {
                let ha = self.with_inc_rec_depth(|me| me.lp_eq(g, cx, a))?;
                let hb = self.with_inc_rec_depth(|me| me.lp_eq(g, cx, b))?;
                let x = self.m.st().nat_lit(cx.ren.var(*x).into());
                let (pa, pb) = (self.lp_poly(cx, &a.p), self.lp_poly(cx, &b.p));
                self.lp(cx, "eq_eq_subst", Pre::None, &[x, pa, pb, p, rfl, ha, hb])?
            }
        };
        cx.memo.insert(key, h);
        Ok(h)
    }

    /// `UnsatProof.toExprProofCore`.
    fn lp_unsat(&mut self, g: &mut Grind, cx: &mut Cx, h: &Unsat) -> R<Expr> {
        match h {
            Unsat::Lt(c) => {
                let h = self.lp_ineq(g, cx, c)?;
                self.lp(cx, "lt_unsat", Pre::Lawful, &[h])
            }
            Unsat::Diseq(c) => {
                let h = self.lp_dis(g, cx, c)?;
                self.lp(cx, "diseq_unsat", Pre::None, &[h])
            }
        }
    }

    /// `UnsatProof.toExprProof`.
    pub(in crate::elab) fn lin_unsat_proof(&mut self, g: &mut Grind, s: usize, h: &Unsat) -> R<Expr> {
        let mut used = Used::default();
        used.walk(Node::of(h));
        let mut cx = self.lp_cx(g, s, used)?;
        self.lp_unsat(g, &mut cx, h)
    }

    /// `propagateImpEq`.
    pub(in crate::elab) fn lin_imp_eq(&mut self, g: &mut Grind, s: usize, c: &Arc<LEq>, a: Expr, b: Expr) -> R<()> {
        let mut used = Used::default();
        used.walk(Node::E(c.clone()));
        let mut cx = self.lp_cx(g, s, used)?;
        let h = self.lp_eq(g, &mut cx, c)?;
        let p = self.lp_poly(&cx, &c.p);
        let mut xs = c.p.0.iter().map(|t| cx.ren.var(t.1));
        let (x, y) = (xs.next().unwrap_or(0), xs.next().unwrap_or(0));
        let (x, y, rfl) = (self.m.st().nat_lit(x.into()), self.m.st().nat_lit(y.into()), self.gr_eager_true());
        let h = self.lp(&cx, "imp_eq", Pre::None, &[p, x, y, rfl, h])?;
        let want = self.gr_eq(g, a, b)?;
        let h = self.mk_const_app("id", &[ZERO], &[want, h]);
        self.gr_push_eq(g, a, b, h);
        Ok(())
    }
}
