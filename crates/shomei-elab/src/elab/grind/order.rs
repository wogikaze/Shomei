//! Orders (`Lean/Meta/Tactic/Grind/Order`): the shortest paths between the terms of a preorder, whose edges are the
//! inequalities `u ≤ v + k` and `u < v + k` (`k` is zero unless the order is that of a ring).
#![forbid(unsafe_code)]
use super::arith::alg::{Alg, Op, OrderRec};
use super::arith::poly::{Poly, RE};
use super::{Grind, Solver};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::Expr;
use crate::level::{Level, LevelStore};
use crate::meta::{R, err};
use crate::name::Name;
use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use rustc_hash::FxHashMap;
use std::cmp::Ordering;
use std::sync::Arc;

pub(in crate::elab) type NodeId = usize;

/// `Weight`: `k`, or `k - ε` when strict.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::elab) struct Weight {
    pub k: BigInt,
    pub strict: bool,
}

impl Weight {
    fn new(k: BigInt, strict: bool) -> Weight {
        Weight { k, strict }
    }
    fn zero() -> Weight {
        Weight::new(BigInt::zero(), false)
    }
    /// `Weight.compare`.
    fn cmp(&self, o: &Weight) -> Ordering {
        self.k.cmp(&o.k).then(o.strict.cmp(&self.strict))
    }
    fn add(&self, o: &Weight) -> Weight {
        Weight::new(&self.k + &o.k, self.strict || o.strict)
    }
    fn is_neg(&self) -> bool {
        self.k.is_negative() || self.k.is_zero() && self.strict
    }
    fn is_zero(&self) -> bool {
        self.k.is_zero() && !self.strict
    }
}

/// `Cnstr`: `u ≤ v + k`, or `u < v + k` when the weight is strict.
#[derive(Debug)]
pub(in crate::elab) struct Cnstr {
    u: NodeId,
    v: NodeId,
    w: Weight,
    /// The proposition the constraint is of.
    src: Expr,
    /// What `src` stands for when it is an image made here, and that it is equal to it.
    orig: Option<(Expr, Expr)>,
    /// The constraint itself, and that `src` is equal to it, unless they are the same by definition.
    norm: Option<(Expr, Expr)>,
}

/// `ProofInfo`: the last step of a path.
#[derive(Debug)]
pub(in crate::elab) struct Step {
    w: NodeId,
    k: Weight,
    proof: Expr,
}

/// `ToPropagate`.
#[derive(Clone, Debug)]
enum ToPropagate {
    /// The value of a constraint, by a path from `u` to `v` of the weight `k`.
    Value(bool, Arc<Cnstr>, NodeId, NodeId, Weight),
    Eq(NodeId, NodeId),
}

/// `Struct`. Lean's lists have the newest first, these the newest last.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct OrderStruct {
    nodes: Vec<Expr>,
    node_of: FxHashMap<Expr, NodeId>,
    cnstrs_of: FxHashMap<(NodeId, NodeId), Vec<Arc<Cnstr>>>,
    sources: Vec<Vec<(NodeId, Weight)>>,
    targets: Vec<Vec<(NodeId, Weight)>>,
    proofs: Vec<FxHashMap<NodeId, Arc<Step>>>,
    propagate: Vec<ToPropagate>,
}

/// `TermMapEntry`: the image of a term, that the term is equal to it, and the type.
#[derive(Clone, Copy, Debug)]
struct Image {
    e: Expr,
    h: Expr,
    ty: Expr,
}

/// `Order.State`.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct OrderState {
    structs: Vec<OrderStruct>,
    /// The structure of a term.
    struct_of: FxHashMap<Expr, usize>,
    /// The constraints, by their proposition and whether it is an image: Lean tells an image made here from the same
    /// proposition of the goal, which is another object.
    cnstrs: FxHashMap<(Expr, bool), (usize, Arc<Cnstr>)>,
    images: FxHashMap<Expr, Image>,
    /// `termMapInv`, of the terms.
    originals: FxHashMap<Expr, (Expr, Expr)>,
}

impl OrderState {
    fn at(&mut self, s: usize) -> &mut OrderStruct {
        if self.structs.len() <= s {
            self.structs.resize(s + 1, OrderStruct::default());
        }
        &mut self.structs[s]
    }
}

/// `AssocList.insert`.
fn put(l: &mut Vec<(NodeId, Weight)>, x: NodeId, k: &Weight) {
    match l.iter_mut().find(|t| t.0 == x) {
        Some(t) => t.1 = k.clone(),
        None => l.push((x, k.clone())),
    }
}

impl OrderStruct {
    fn dist(&self, u: NodeId, v: NodeId) -> Option<&Weight> {
        self.targets[u].iter().find(|t| t.0 == v).map(|t| &t.1)
    }
    /// `isShorter`.
    fn is_shorter(&self, u: NodeId, v: NodeId, k: &Weight) -> bool {
        self.dist(u, v).is_none_or(|d| k.cmp(d).is_lt())
    }
    fn set(&mut self, u: NodeId, v: NodeId, k: &Weight, p: Arc<Step>) {
        put(&mut self.targets[u], v, k);
        put(&mut self.sources[v], u, k);
        self.proofs[u].insert(v, p);
    }
}

/// The instances a theorem asks for after the type.
#[derive(Clone, Copy)]
enum Pre {
    /// `[LE] [IsPreorder]`
    Le,
    /// `[LE] [IsPartialOrder]`
    LePartial,
    /// `[LE] [IsLinearPreorder]`
    LeLinear,
    /// `[LE] [LT] [LawfulOrderLT]`
    LeLt,
    /// and `[IsPreorder]`
    LeLtPre,
    /// and `[IsLinearPreorder]`
    LeLtLinear,
    /// and `[IsPreorder] [Ring] [OrderedRing]`
    Ring,
    /// and `[IsLinearPreorder] [Ring] [OrderedRing]`
    LinearRing,
}

const ZERO: Level = LevelStore::ZERO;

/// `split`: what is added, what is subtracted, and the constant on the other side.
fn split(p: &Poly) -> (Poly, Poly, BigInt) {
    let (mut l, mut r) = (Poly::num(0), Poly::num(0));
    for (k, m) in &p.terms {
        if k.is_negative() { r.terms.push((-k, m.clone())) } else { l.terms.push((k.clone(), m.clone())) }
    }
    (l, r, -&p.k)
}

impl OrderRec {
    /// The ring whose order this is (`ringId?`).
    fn ring(&self) -> Option<Alg> {
        self.alg.map(|a| a.0).filter(|a| matches!(a, Alg::CommRing(_) | Alg::Ring(_)))
    }
}

impl<C: Core> Elab<C> {
    // `OrderM`.

    fn ord_ring(&self, g: &Grind, s: usize) -> bool {
        g.arith.orders[s].ring().is_some()
    }

    /// A theorem of `Lean.Grind.Order` about propositions.
    fn ord_lg(&mut self, thm: &str, args: &[Expr]) -> Expr {
        self.mk_const_app(&format!("Lean.Grind.Order.{thm}"), &[], args)
    }

    /// A theorem of `Lean.Grind.Order` at the instances of the structure (`mkLePreorderPrefix` and its kin).
    fn ord_thm(&mut self, g: &Grind, s: usize, thm: &str, pre: Pre, args: &[Expr]) -> R<Expr> {
        let o = &g.arith.orders[s];
        let (le, lt, lawful) = (Some(o.le), o.lt, o.lawful_lt);
        let (preorder, linear) = (Some(o.preorder), o.linear_pre);
        let ring = o.ring().and_then(|a| g.arith.rec(a).ring);
        let ordered = o.alg.map(|a| a.1);
        let insts: &[Option<Expr>] = match pre {
            Pre::Le => &[le, preorder],
            Pre::LePartial => &[le, o.partial],
            Pre::LeLinear => &[le, linear],
            Pre::LeLt => &[le, lt, lawful],
            Pre::LeLtPre => &[le, lt, lawful, preorder],
            Pre::LeLtLinear => &[le, lt, lawful, linear],
            Pre::Ring => &[le, lt, lawful, preorder, ring, ordered],
            Pre::LinearRing => &[le, lt, lawful, linear, ring, ordered],
        };
        let Some(insts) = insts.iter().copied().collect::<Option<Vec<_>>>() else {
            return err("`grind` internal error, an instance of the order is missing");
        };
        let (ty, u) = (o.ty, o.u);
        let a = [&[ty], &insts[..], args].concat();
        Ok(self.mk_const_app(&format!("Lean.Grind.Order.{thm}"), &[u], &a))
    }

    // `Proof`.

    /// The step from `u` to `v` after that from `u` to `w` (`mkTransCoreProof` and `mkTransOffsetProof`).
    #[expect(clippy::too_many_arguments)]
    fn ord_trans(&mut self, g: &Grind, s: usize, [u, w, v]: [Expr; 3], k1: &Weight, k2: &Weight, h1: Expr, h2: Expr) -> R<Expr> {
        let ring = self.ord_ring(g, s);
        let (thm, pre) = match (k1.strict, k2.strict) {
            (false, false) => ("le_trans", if ring { Pre::Ring } else { Pre::Le }),
            (false, true) => ("le_lt_trans", if ring { Pre::Ring } else { Pre::LeLtPre }),
            (true, false) => ("lt_le_trans", if ring { Pre::Ring } else { Pre::LeLtPre }),
            (true, true) => ("lt_trans", if ring { Pre::Ring } else { Pre::LeLtPre }),
        };
        if !ring {
            return self.ord_thm(g, s, thm, pre, &[u, w, v, h1, h2]);
        }
        let k = self.mk_int_lit(&(&k1.k + &k2.k));
        let (k1, k2, rfl) = (self.mk_int_lit(&k1.k), self.mk_int_lit(&k2.k), self.gr_eager_true());
        self.ord_thm(g, s, &format!("{thm}_k"), pre, &[u, w, v, k1, k2, k, h1, h2, rfl])
    }

    fn ord_step(&self, g: &Grind, s: usize, u: NodeId, v: NodeId) -> R<Arc<Step>> {
        match g.g.order.structs[s].proofs[u].get(&v) {
            Some(p) => Ok(p.clone()),
            None => err("internal `grind` error, failed to construct proof for a path of `order`"),
        }
    }

    /// `mkProofForPath`.
    fn ord_path(&mut self, g: &Grind, s: usize, u: NodeId, v: NodeId) -> R<Expr> {
        let mut p = self.ord_step(g, s, u, v)?;
        while u != p.w {
            let q = self.ord_step(g, s, u, p.w)?;
            let ns = &g.g.order.structs[s].nodes;
            let xs = [ns[q.w], ns[p.w], ns[v]];
            let proof = self.ord_trans(g, s, xs, &q.k, &p.k, q.proof, p.proof)?;
            p = Arc::new(Step { w: q.w, k: q.k.add(&p.k), proof });
        }
        Ok(p.proof)
    }

    /// `mkSelfUnsatProof`: from `h`, that `u` is less than itself.
    fn ord_unsat(&mut self, g: &Grind, s: usize, u: Expr, k: &Weight, h: Expr) -> R<Expr> {
        if !self.ord_ring(g, s) {
            return self.ord_thm(g, s, "lt_unsat", Pre::LeLtPre, &[u, h]);
        }
        let (kx, rfl) = (self.mk_int_lit(&k.k), self.gr_eager_true());
        self.ord_thm(g, s, if k.strict { "lt_unsat_k" } else { "le_unsat_k" }, Pre::Ring, &[u, kx, rfl, h])
    }

    /// `mkPropagateEqTrueProof` and `mkPropagateEqFalseProof`: the value of a constraint of the weight `k2` by the path
    /// `h` of the weight `k` between its ends.
    #[expect(clippy::too_many_arguments)]
    fn ord_value(&mut self, g: &Grind, s: usize, value: bool, u: Expr, v: Expr, k: &Weight, h: Expr, k2: &Weight) -> R<Expr> {
        let rel = |strict: bool| if strict { "lt" } else { "le" };
        let thm = format!("{}_eq_{value}_of_{}", rel(k2.strict), rel(k.strict));
        if self.ord_ring(g, s) {
            let (kx, k2x, rfl) = (self.mk_int_lit(&k.k), self.mk_int_lit(&k2.k), self.gr_eager_true());
            return self.ord_thm(g, s, &format!("{thm}_k"), Pre::Ring, &[u, v, kx, k2x, rfl, h]);
        }
        if !value {
            return self.ord_thm(g, s, &thm, Pre::LeLtPre, &[u, v, h]);
        }
        if k.strict == k2.strict {
            let p = self.m.infer(h)?;
            return Ok(self.mk_const_app("eq_true", &[], &[p, h]));
        }
        self.ord_thm(g, s, &thm, Pre::LeLt, &[u, v, h])
    }

    /// `mkPropagateSelfEqTrueProof` and `mkPropagateSelfEqFalseProof`: the value of a constraint of `u` with itself.
    fn ord_self_value(&mut self, g: &Grind, s: usize, value: bool, u: Expr, k: &Weight) -> R<Expr> {
        let thm = format!("{}_eq_{value}", if k.strict { "lt" } else { "le" });
        if self.ord_ring(g, s) {
            let (k, rfl) = (self.mk_int_lit(&k.k), self.gr_eager_true());
            return self.ord_thm(g, s, &format!("{thm}_k"), Pre::Ring, &[u, k, rfl]);
        }
        self.ord_thm(g, s, &thm, if value { Pre::Le } else { Pre::LeLt }, &[u])
    }

    /// `mkEqProofOfLeOfLe`.
    fn ord_antisymm(&mut self, g: &Grind, s: usize, u: NodeId, v: NodeId) -> R<Expr> {
        let (h1, h2) = (self.ord_path(g, s, u, v)?, self.ord_path(g, s, v, u)?);
        let ns = &g.g.order.structs[s].nodes;
        let (u, v) = (ns[u], ns[v]);
        match g.arith.orders[s].ring().and_then(|a| g.arith.rec(a).ring) {
            Some(ring) => self.ord_thm(g, s, "eq_of_le_of_le_0", Pre::LePartial, &[ring, u, v, h1, h2]),
            None => self.ord_thm(g, s, "eq_of_le_of_le", Pre::LePartial, &[u, v, h1, h2]),
        }
    }

    // `Assert`.

    /// The value of the constraint `c`, proved by `h`, told to the core.
    fn ord_push(&mut self, g: &mut Grind, c: &Cnstr, value: bool, mut h: Expr) {
        let trans = if value { "eq_trans_true" } else { "eq_trans_false" };
        let mut e = c.src;
        if let Some((n, he)) = c.norm {
            h = self.ord_lg(trans, &[e, n, he, h]);
        }
        if let Some((o, he)) = c.orig {
            h = self.ord_lg(trans, &[o, e, he, h]);
            e = o;
        }
        if value { self.gr_push_true(g, e, h) } else { self.gr_push_false(g, e, h) }
    }

    /// `propagateEqTrue` and `propagateEqFalse`.
    #[expect(clippy::too_many_arguments)]
    fn ord_propagate_value(&mut self, g: &mut Grind, s: usize, value: bool, c: &Cnstr, u: NodeId, v: NodeId, k: &Weight) -> R<()> {
        let h = self.ord_path(g, s, u, v)?;
        let ns = &g.g.order.structs[s].nodes;
        let (u, v) = (ns[u], ns[v]);
        let h = self.ord_value(g, s, value, u, v, k, h, &c.w)?;
        self.ord_push(g, c, value, h);
        Ok(())
    }

    /// `propagatePending`.
    fn ord_propagate_pending(&mut self, g: &mut Grind, s: usize) -> R<()> {
        for p in std::mem::take(&mut g.g.order.at(s).propagate).into_iter().rev() {
            let (u, v) = match p {
                ToPropagate::Value(value, c, u, v, k) => {
                    self.ord_propagate_value(g, s, value, &c, u, v, &k)?;
                    continue;
                }
                ToPropagate::Eq(u, v) => (u, v),
            };
            let ns = &g.g.order.structs[s].nodes;
            let (ue, ve) = (ns[u], ns[v]);
            if g.g.has(ue) && g.g.has(ve) && !g.g.eqv(ue, ve) {
                let h = self.ord_antisymm(g, s, u, v)?;
                self.gr_push_eq(g, ue, ve, h);
            }
            let st = &g.g.order;
            let (Some(&(a, h1)), Some(&(b, h2))) = (st.originals.get(&ue), st.originals.get(&ve)) else { continue };
            if g.g.has(a) && g.g.has(b) && !g.g.eqv(a, b) {
                let h = self.ord_antisymm(g, s, u, v)?;
                if self.m.st_ref().is_const_of(g.arith.orders[s].ty, g.n.int) {
                    let h = self.ord_lg("nat_eq", &[a, b, ue, ve, h1, h2, h]);
                    self.gr_push_eq(g, a, b, h);
                }
            }
        }
        Ok(())
    }

    /// `isAlreadyTrue` and `isAlreadyFalse`.
    fn ord_already(&self, g: &Grind, c: &Cnstr, value: bool) -> bool {
        let e = c.orig.map_or(c.src, |o| o.0);
        g.g.has(e) && if value { self.gr_is_true(g, e) } else { self.gr_is_false(g, e) }
    }

    /// `checkToPropagate`: what a new shortest path from `u` to `v` says of the constraints and of the terms.
    fn ord_check(&mut self, g: &mut Grind, s: usize, u: NodeId, v: NodeId, k: &Weight) {
        for (value, key) in [(true, (u, v)), (false, (v, u))] {
            let cs = g.g.order.structs[s].cnstrs_of.get(&key).cloned().unwrap_or_default();
            for c in cs.into_iter().rev() {
                let follows = if value { k.cmp(&c.w).is_le() } else { k.add(&c.w).is_neg() };
                if follows && !self.ord_already(g, &c, value) {
                    g.g.order.at(s).propagate.push(ToPropagate::Value(value, c, u, v, k.clone()));
                }
            }
        }
        // `checkEq`.
        let st = &g.g.order.structs[s];
        if u == v || g.arith.orders[s].partial.is_none() || !k.is_zero() || !st.dist(v, u).is_some_and(Weight::is_zero) {
            return;
        }
        let (mut a, mut b) = (st.nodes[u], st.nodes[v]);
        if !(g.g.has(a) && g.g.has(b)) {
            let o = &g.g.order.originals;
            let (Some(x), Some(y)) = (o.get(&a), o.get(&b)) else { return };
            (a, b) = (x.0, y.0);
            if !(g.g.has(a) && g.g.has(b)) {
                return;
            }
        }
        if !g.g.eqv(a, b) {
            g.g.order.at(s).propagate.push(ToPropagate::Eq(u, v));
        }
    }

    /// `updateIfShorter`: the path from `u` to `v` whose last step is that of the path from `w`.
    fn ord_update(&mut self, g: &mut Grind, s: usize, u: NodeId, v: NodeId, k: &Weight, w: NodeId) -> R<()> {
        if g.g.order.structs[s].is_shorter(u, v, k) {
            let p = self.ord_step(g, s, w, v)?;
            g.g.order.at(s).set(u, v, k, p);
            self.ord_check(g, s, u, v, k);
        }
        Ok(())
    }

    /// `addEdge`.
    fn ord_edge(&mut self, g: &mut Grind, s: usize, u: NodeId, v: NodeId, k: Weight, h: Expr) -> R<()> {
        if g.g.inconsistent {
            return Ok(());
        }
        let st = &g.g.order.structs[s];
        let (ue, ve) = (st.nodes[u], st.nodes[v]);
        if u == v {
            if k.is_neg() {
                let h = self.ord_unsat(g, s, ue, &k, h)?;
                self.gr_close(g, h)?;
            }
            return Ok(());
        }
        if let Some(back) = st.dist(v, u).cloned()
            && k.add(&back).is_neg()
        {
            // `setUnsat`.
            let hvu = self.ord_path(g, s, v, u)?;
            let h = self.ord_trans(g, s, [ue, ve, ue], &k, &back, h, hvu)?;
            let h = self.ord_unsat(g, s, ue, &k.add(&back), h)?;
            return self.gr_close(g, h);
        }
        if !st.is_shorter(u, v, &k) {
            return Ok(());
        }
        g.g.order.at(s).set(u, v, &k, Arc::new(Step { w: u, k: k.clone(), proof: h }));
        self.ord_check(g, s, u, v, &k);
        for (j, k2) in g.g.order.structs[s].targets[v].clone().into_iter().rev() {
            self.ord_update(g, s, u, j, &k.add(&k2), v)?;
        }
        for (i, k1) in g.g.order.structs[s].sources[u].clone().into_iter().rev() {
            let k = k1.add(&k);
            self.ord_update(g, s, i, v, &k, u)?;
            for (j, k2) in g.g.order.structs[s].targets[v].clone().into_iter().rev() {
                self.ord_update(g, s, i, j, &k.add(&k2), v)?;
            }
        }
        self.ord_propagate_pending(g, s)
    }

    /// `assertIneqTrue`, with `he` that the constraint's proposition is equal to `True`.
    fn ord_assert_true(&mut self, g: &mut Grind, s: usize, c: &Cnstr, he: Expr) -> R<()> {
        let mut h = self.mk_const_app("of_eq_true", &[], &[c.src, he]);
        if let Some((n, hn)) = c.norm {
            h = self.ord_lg("eq_mp", &[c.src, n, hn, h]);
        }
        self.ord_edge(g, s, c.u, c.v, c.w.clone(), h)
    }

    /// `assertIneqFalse`.
    fn ord_assert_false(&mut self, g: &mut Grind, s: usize, c: &Cnstr, he: Expr) -> R<()> {
        let o = &g.arith.orders[s];
        if o.linear_pre.is_none() {
            return Ok(());
        }
        let (has_lt, is_int) = (o.lawful_lt.is_some(), self.m.st_ref().is_const_of(o.ty, g.n.int));
        let mut h = self.mk_const_app("of_eq_false", &[], &[c.src, he]);
        if let Some((n, hn)) = c.norm {
            h = self.ord_lg("eq_mp_not", &[c.src, n, hn, h]);
        }
        let ns = &g.g.order.structs[s].nodes;
        let (u, v) = (ns[c.u], ns[c.v]);
        let mut w = Weight::new(-&c.w.k, !c.w.strict);
        if self.ord_ring(g, s) {
            let thm = if c.w.strict { "le_of_not_lt_k" } else { "lt_of_not_le_k" };
            let rfl = self.gr_eager_true();
            let (k, k2) = (self.mk_int_lit(&c.w.k), self.mk_int_lit(&w.k));
            h = self.ord_thm(g, s, thm, Pre::LinearRing, &[u, v, k, k2, rfl, h])?;
            if is_int && w.strict {
                w = Weight::new(&w.k - 1, false);
                let k3 = self.mk_int_lit(&w.k);
                h = self.ord_lg("int_lt", &[v, u, k2, k3, rfl, h]);
            }
        } else if c.w.strict {
            h = self.ord_thm(g, s, "le_of_not_lt", Pre::LeLtLinear, &[u, v, h])?;
        } else if has_lt {
            h = self.ord_thm(g, s, "lt_of_not_le", Pre::LeLtLinear, &[u, v, h])?;
        } else {
            w.strict = false;
            h = self.ord_thm(g, s, "le_of_not_le", Pre::LeLinear, &[u, v, h])?;
        }
        self.ord_edge(g, s, c.v, c.u, w, h)
    }

    /// `propagateIneq`.
    pub(super) fn order_propagate(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        let image = g.g.order.images.get(&e).copied();
        let key = image.map_or((e, false), |i| (i.e, true));
        let Some((s, c)) = g.g.order.cnstrs.get(&key).cloned() else { return Ok(()) };
        let value = self.gr_is_true(g, e);
        if !value && !self.gr_is_false(g, e) {
            return Ok(());
        }
        let mut h = if value { self.gr_true_proof(g, e)? } else { self.gr_false_proof(g, e)? };
        if let Some(i) = image {
            h = self.ord_lg(if value { "eq_trans_true'" } else { "eq_trans_false'" }, &[e, i.e, i.h, h]);
        }
        if value { self.ord_assert_true(g, s, &c, h) } else { self.ord_assert_false(g, s, &c, h) }
    }

    /// `Order.processNewEq`.
    pub(super) fn order_new_eq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        if a == b {
            return Ok(());
        }
        let mut h = self.gr_eq_proof(g, a, b)?;
        let (mut x, mut y) = (a, b);
        if let Some(i) = g.g.order.images.get(&a).copied() {
            let Some(j) = g.g.order.images.get(&b).copied() else { return Ok(()) };
            (x, y) = (i.e, j.e);
            h = if self.m.st_ref().is_const_of(i.ty, g.n.int) {
                self.ord_lg("of_nat_eq", &[a, b, x, y, i.h, j.h, h])
            } else {
                let Some(u) = self.ga_dec_level(i.ty)? else { return err("failed to compute a universe level") };
                let c = self.mk_const_app("NatCast", &[u], &[i.ty]);
                let Some(inst) = self.gr_synth(g, c)? else { return err("`grind` failed to find instance") };
                self.mk_const_app("Lean.Grind.Order.of_natCast_eq", &[u], &[i.ty, inst, a, b, x, y, i.h, j.h, h])
            };
        }
        let st = &g.g.order;
        let (Some(&s), Some(&t)) = (st.struct_of.get(&x), st.struct_of.get(&y)) else { return Ok(()) };
        if s != t {
            return Ok(());
        }
        let (Some(&u), Some(&v)) = (st.structs[s].node_of.get(&x), st.structs[s].node_of.get(&y)) else {
            return err("internal `grind` error, term has not been internalized by order module");
        };
        let (suffix, pre) = if self.ord_ring(g, s) { ("_k", Pre::Ring) } else { ("", Pre::Le) };
        let h1 = self.ord_thm(g, s, &format!("le_of_eq_1{suffix}"), pre, &[x, y, h])?;
        let h2 = self.ord_thm(g, s, &format!("le_of_eq_2{suffix}"), pre, &[x, y, h])?;
        self.ord_edge(g, s, u, v, Weight::zero(), h1)?;
        self.ord_edge(g, s, v, u, Weight::zero(), h2)
    }

    // `Internalize`.

    /// `isArithTerm`.
    fn ord_arith_term(&self, g: &Grind, e: Expr) -> bool {
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return false };
        let n = &g.n;
        match a.len() {
            6 => [n.hadd, n.hsub, n.hmul, n.hdiv, n.hmod, n.hpow, n.hsmul].contains(&c),
            3 => [n.neg, n.of_nat, n.nat_cast, n.int_cast].contains(&c),
            _ => false,
        }
    }

    /// `getType?`.
    fn ord_type(&self, g: &Grind, e: Expr) -> Option<Expr> {
        if let Some((ty, a, b)) = self.eq_args(e) {
            return (self.ord_arith_term(g, a) || self.ord_arith_term(g, b)).then_some(ty);
        }
        let (f, a) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        let n = &g.n;
        match a.len() {
            4 if c == n.le || c == n.lt => Some(a[0]),
            6 if c == n.hadd || c == n.hsub => Some(a[0]),
            3 if c == n.of_nat => Some(a[0]),
            _ => None,
        }
    }

    /// `isForbiddenParent`.
    fn ord_forbidden_parent(&self, g: &Grind, p: Option<Expr>) -> bool {
        let Some(p) = p else { return false };
        if self.ga_is_module_parent(g, p) {
            return true;
        }
        if self.eq_args(p).is_some() {
            return false;
        }
        if self.ord_type(g, p).is_some() {
            return true;
        }
        let (f, a) = self.m.st_ref().app_args(p);
        let Some(c) = self.m.st_ref().const_name(f) else { return false };
        let n = &g.n;
        a.len() == 6 && c == n.hsmul || a.len() == 3 && [n.nat_cast2, n.nat_cast, n.to_q].contains(&c)
    }

    /// `mkNode`.
    fn ord_node(&mut self, g: &mut Grind, s: usize, e: Expr) -> R<NodeId> {
        let st = g.g.order.at(s);
        if let Some(&x) = st.node_of.get(&e) {
            return Ok(x);
        }
        let x = st.nodes.len();
        st.nodes.push(e);
        st.node_of.insert(e, x);
        st.sources.push(vec![]);
        st.targets.push(vec![]);
        st.proofs.push(FxHashMap::default());
        g.g.order.struct_of.insert(e, s);
        if g.g.has(e) {
            self.gr_mark_term(g, Solver::Order, e)?;
        }
        let original = match g.g.order.originals.get(&e) {
            Some(o) => Some(o.0),
            None => match self.gr_args(e, g.n.nat_cast, 3) {
                Some(a) if g.g.has(a[2]) => {
                    let h = self.gr_refl(g, e, false)?;
                    g.g.order.images.insert(a[2], Image { e, h, ty: a[0] });
                    g.g.order.originals.insert(e, (a[2], h));
                    Some(a[2])
                }
                _ => None,
            },
        };
        if let Some(o) = original {
            self.gr_mark_term(g, Solver::Order, o)?;
        }
        Ok(x)
    }

    fn ord_rel(&mut self, g: &Grind, s: usize, strict: bool, a: Expr, b: Expr) -> R<Expr> {
        let o = &g.arith.orders[s];
        let Some(f) = (if strict { o.lt_fn } else { Some(o.le_fn) }) else {
            return err("`grind` internal error, an instance of the order is missing");
        };
        Ok(self.m.st().apps(f, &[a, b]))
    }

    /// `toPolyM?` and `toPoly_nc`.
    fn ord_poly(&self, g: &Grind, alg: Alg, e: &RE) -> Option<Poly> {
        let mut cx = self.ga_cx(g, alg);
        if let Alg::Ring(_) = alg {
            cx.char_ = None;
        }
        cx.of_re(e)
    }

    /// `mkCommRingCnstr?` and `mkNonCommRingCnstr?`: the ends of the constraint, the constant, the constraint written
    /// back, and that `e` is equal to it.
    #[expect(clippy::type_complexity)]
    fn ord_ring_cnstr(&mut self, g: &mut Grind, s: usize, alg: Alg, e: Expr, strict: bool, a: Expr, b: Expr) -> R<Option<(Expr, Expr, BigInt, Expr, Expr)>> {
        let o = g.arith.orders[s].clone();
        let missing = || crate::meta::Ex::error("`grind` internal error, an instance of the order is missing");
        let (u, v, k, n, h);
        if !self.ord_arith_term(g, a) && !self.ord_arith_term(g, b) {
            let ring = g.arith.rec(alg).ring.ok_or_else(missing)?;
            (u, v, k) = (a, b, BigInt::zero());
            let zero = self.mk_int_lit(&k);
            let zero = self.ga_app(g, alg, Op::IntCast, &[zero])?;
            let rhs = self.ga_app(g, alg, Op::Add, &[b, zero])?;
            n = self.ord_rel(g, s, strict, a, rhs)?;
            let (thm, inst) = if strict { ("lt_norm0", o.lt.ok_or_else(missing)?) } else { ("le_norm0", o.le) };
            h = self.mk_const_app(&format!("Lean.Grind.CommRing.{thm}"), &[o.u], &[o.ty, ring, inst, a, b]);
        } else {
            let Some(x) = self.ga_reify(g, alg, a, false)? else { return Ok(None) };
            let Some(y) = self.ga_reify(g, alg, b, false)? else { return Ok(None) };
            let Some(p) = self.ord_poly(g, alg, &RE::sub(&x, &y)) else { return Ok(None) };
            let (l, r, c) = split(&p);
            let (l, r) = (l.to_re(), r.to_re());
            let ue = self.ga_denote(g, alg, &l)?;
            u = self.gr_share(g, ue)?;
            let ve = self.ga_denote(g, alg, &r)?;
            v = self.gr_share(g, ve)?;
            let r = RE::add(r, RE::IntCast(c.clone()));
            let ordered = o.alg.ok_or_else(missing)?.1;
            let lt = o.lt.ok_or_else(missing)?;
            let proof = if strict {
                let lawful = o.lawful_lt.ok_or_else(missing)?;
                self.ring_iff_proof(g, alg, "lt_norm_expr", &[o.le, lt, lawful, o.preorder, ordered], [&x, &y, &l, &r])?
            } else {
                self.ring_iff_proof(g, alg, "le_norm_expr", &[o.le, lt, o.preorder, ordered], [&x, &y, &l, &r])?
            };
            let rhs = self.ga_denote(g, alg, &r)?;
            n = self.ord_rel(g, s, strict, u, rhs)?;
            let one = self.m.st().lv.one();
            let prop = self.m.st().sort(ZERO);
            let want = self.mk_const_app("Eq", &[one], &[prop, e, n]);
            h = self.ga_hint(proof, want);
            k = c;
        }
        Ok(Some((u, v, k, n, h)))
    }

    /// `internalizeCnstr`.
    fn ord_internalize_cnstr(&mut self, g: &mut Grind, s: usize, e: Expr, orig: Option<(Expr, Expr)>, strict: bool, a: Expr, b: Expr) -> R<()> {
        let (ue, ve, k, norm) = match g.arith.orders[s].ring() {
            Some(alg) => match self.ord_ring_cnstr(g, s, alg, e, strict, a, b)? {
                Some((u, v, k, n, h)) => (u, v, k, Some((n, h))),
                None => return Ok(()),
            },
            None => (a, b, BigInt::zero(), None),
        };
        let u = self.ord_node(g, s, ue)?;
        let v = self.ord_node(g, s, ve)?;
        let c = Arc::new(Cnstr { u, v, w: Weight::new(k, strict), src: e, orig, norm });
        if u == v {
            // `propagateSelfEqTrue` and `propagateSelfEqFalse`.
            let value = !c.w.is_neg();
            let h = self.ord_self_value(g, s, value, ue, &c.w)?;
            self.ord_push(g, &c, value, h);
            return Ok(());
        }
        let st = &g.g.order.structs[s];
        if let Some(k) = st.dist(u, v).cloned()
            && k.cmp(&c.w).is_le()
        {
            return self.ord_propagate_value(g, s, true, &c, u, v, &k);
        }
        if let Some(k) = st.dist(v, u).cloned()
            && k.add(&c.w).is_neg()
        {
            return self.ord_propagate_value(g, s, false, &c, v, u, &k);
        }
        g.g.order.at(s).cnstrs_of.entry((u, v)).or_default().push(c.clone());
        g.g.order.cnstrs.insert((e, orig.is_some()), (s, c));
        Ok(())
    }

    /// `internalizeTerm`: `e = a + k` for a term with a constant.
    fn ord_internalize_term(&mut self, g: &mut Grind, s: usize, e: Expr) -> R<()> {
        let o = &g.arith.orders[s];
        let (Some(_), Some(alg)) = (o.partial, o.ring()) else { return Ok(()) };
        // `toOffsetTerm?`.
        let Some(x) = self.ga_reify(g, alg, e, false)? else { return Ok(()) };
        let Some(p) = self.ord_poly(g, alg, &x) else { return Ok(()) };
        let k = p.k.clone();
        let p = p.add_const(&-&k).to_re();
        let a = self.ga_denote(g, alg, &p)?;
        let a = self.gr_share(g, a)?;
        let y = RE::add(p, RE::IntCast(k.clone()));
        let h = self.ring_norm_eq(g, alg, &x, &y)?;
        if e == a && k.is_zero() {
            return Ok(());
        }
        let rhs = self.ga_denote(g, alg, &y)?;
        let want = self.ring_eq(g, alg, e, rhs);
        let h = self.ga_hint(h, want);
        let u = self.ord_node(g, s, e)?;
        let v = self.ord_node(g, s, a)?;
        let kx = self.mk_int_lit(&k);
        let h1 = self.ord_thm(g, s, "le_of_offset_eq_1_k", Pre::Ring, &[e, a, kx, h])?;
        self.ord_edge(g, s, u, v, Weight::new(k.clone(), false), h1)?;
        let h2 = self.ord_thm(g, s, "le_of_offset_eq_2_k", Pre::Ring, &[e, a, kx, h])?;
        self.ord_edge(g, s, v, u, Weight::new(-k, false), h2)
    }

    /// `adaptNat`: the image in the integers of a term or a proposition about natural numbers.
    fn ord_adapt_nat(&mut self, g: &mut Grind, e: Expr) -> R<Expr> {
        if let Some(i) = g.g.order.images.get(&e) {
            return Ok(i.e);
        }
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(e) };
        let n = g.n;
        let int = self.mk_const_app("Int", &[], &[]);
        if a.len() == 4 && (c == n.le || c == n.lt) {
            let (x, h1) = self.cutsat_nat_to_int(g, a[2])?;
            let (y, h2) = self.cutsat_nat_to_int(g, a[3])?;
            let (rel, inst, thm) = if c == n.lt { ("LT.lt", "Int.instLTInt", "lt_eq") } else { ("LE.le", "Int.instLEInt", "le_eq") };
            let inst = self.mk_const_app(inst, &[], &[]);
            let new = self.mk_const_app(rel, &[ZERO], &[int, inst, x, y]);
            let h = self.mk_const_app(&format!("Nat.ToInt.{thm}"), &[], &[a[2], a[3], x, y, h1, h2]);
            g.g.order.images.insert(e, Image { e: new, h, ty: int });
            return Ok(new);
        }
        if a.len() == 6 && (c == n.hadd || c == n.hsub) || a.len() == 3 && c == n.of_nat {
            let (new, h) = self.cutsat_nat_to_int(g, e)?;
            g.g.order.images.insert(e, Image { e: new, h, ty: int });
            g.g.order.originals.insert(new, (e, h));
            return Ok(new);
        }
        Ok(e)
    }

    /// `Order.internalize`.
    pub(super) fn order_internalize(&mut self, g: &mut Grind, e: Expr, parent: Option<Expr>) -> R<()> {
        if !g.cfg.order {
            return Ok(());
        }
        let Some(mut ty) = self.ord_type(g, e) else { return Ok(()) };
        let source = e;
        let mut e = e;
        if self.m.st_ref().is_const_of(ty, g.n.nat) {
            e = self.ord_adapt_nat(g, e)?;
            ty = self.mk_const_app("Int", &[], &[]);
        }
        if self.ord_forbidden_parent(g, parent) {
            return Ok(());
        }
        let Some(s) = self.ga_order(g, ty)? else { return Ok(()) };
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(()) };
        let n = &g.n;
        if a.len() == 4 && (c == n.le || c == n.lt) {
            let strict = c == n.lt;
            let orig = g.g.order.images.get(&source).map(|i| (source, i.h));
            if g.g.order.cnstrs.contains_key(&(e, orig.is_some())) || strict && g.arith.orders[s].lawful_lt.is_none() {
                return Ok(());
            }
            return self.ord_internalize_cnstr(g, s, e, orig, strict, a[2], a[3]);
        }
        let term = a.len() == 6 && (c == n.hadd || c == n.hsub) || a.len() == 3 && c == n.of_nat;
        if term && !g.g.order.at(s).node_of.contains_key(&e) {
            return self.ord_internalize_term(g, s, e);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn w(k: i32, strict: bool) -> Weight {
        Weight::new(k.into(), strict)
    }

    #[test]
    fn a_strict_weight_is_less() {
        assert!(w(1, true).cmp(&w(1, false)).is_lt());
        assert!(w(0, false).cmp(&w(1, true)).is_lt());
        assert!(w(0, true).is_neg() && !w(0, false).is_neg() && w(0, false).is_zero());
        assert_eq!(w(1, true).add(&w(-1, false)), w(0, true));
    }
}
