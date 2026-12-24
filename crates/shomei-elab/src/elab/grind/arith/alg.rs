//! What is known of a type's algebra (`Lean/Meta/Sym/Arith`): its class among the (commutative) rings and semirings, its
//! order, the instances, and the operations at those instances; and the terms read as polynomial expressions
//! (`reifyRing?`, `reifySemiring?`) and written back.
#![forbid(unsafe_code)]
use super::poly::{Mon, Poly, PolyCx, RE, Var};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::grind::{Grind, Solver};
use crate::expr::{E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{MKind, R, Transparency, err};
use crate::name::Name;
use num_bigint::{BigInt, Sign};
use num_traits::{One, Signed, Zero};
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// `ClassifyResult`: the class of a type and the index of its record.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(in crate::elab) enum Alg {
    CommRing(usize),
    Ring(usize),
    CommSemiring(usize),
    Semiring(usize),
}

/// The operations of an algebra, by their place in [`AlgRec::fns`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::elab) enum Op {
    Add,
    Mul,
    Sub,
    Neg,
    Pow,
    IntCast,
    NatCast,
    NatSMul,
    IntSMul,
    Inv,
    Div,
    ToQ,
}

/// `Semiring`, `Ring`, `CommRing` and `CommSemiring` of `Sym.Arith`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct AlgRec {
    pub ty: Expr,
    pub u: Level,
    pub semiring: Expr,
    /// Of a ring.
    pub ring: Option<Expr>,
    pub char_: Option<(Expr, BigInt)>,
    /// Of a commutative one.
    pub comm_semiring: Option<Expr>,
    pub comm_ring: Option<Expr>,
    pub no_zero_div: Option<Expr>,
    pub field: Option<Expr>,
    /// The instance, its semiring, and the power.
    pub pow_identity: Option<(Expr, Expr, BigInt)>,
    /// The commutative semiring a ring is the envelope of.
    pub semiring_id: Option<usize>,
    /// The envelope of a commutative semiring.
    pub ring_id: usize,
    pub add_right_cancel: Option<Option<Expr>>,
    pub one: Option<Expr>,
    fns: [Option<Expr>; 12],
}

/// `Sym.Arith.Order`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct OrderRec {
    pub ty: Expr,
    pub u: Level,
    pub preorder: Expr,
    pub le: Expr,
    pub lt: Option<Expr>,
    pub partial: Option<Expr>,
    pub linear_pre: Option<Expr>,
    pub lawful_lt: Option<Expr>,
    /// The ordered algebra, and the instance that says so.
    pub alg: Option<(Alg, Expr)>,
    pub le_fn: Expr,
    pub lt_fn: Option<Expr>,
}

/// `Sym.Arith.State`: shared by all the branches of a run.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct ArithState {
    pub rings: Vec<AlgRec>,
    pub nc_rings: Vec<AlgRec>,
    pub semirings: Vec<AlgRec>,
    pub nc_semirings: Vec<AlgRec>,
    classes: FxHashMap<Expr, Option<Alg>>,
    pub orders: Vec<OrderRec>,
    order_of: FxHashMap<Expr, Option<usize>>,
    /// `instanceOverrides`.
    pub instances: FxHashMap<Expr, Expr>,
}

impl ArithState {
    pub fn rec(&self, a: Alg) -> &AlgRec {
        match a {
            Alg::CommRing(i) => &self.rings[i],
            Alg::Ring(i) => &self.nc_rings[i],
            Alg::CommSemiring(i) => &self.semirings[i],
            Alg::Semiring(i) => &self.nc_semirings[i],
        }
    }
    pub fn rec_mut(&mut self, a: Alg) -> &mut AlgRec {
        match a {
            Alg::CommRing(i) => &mut self.rings[i],
            Alg::Ring(i) => &mut self.nc_rings[i],
            Alg::CommSemiring(i) => &mut self.semirings[i],
            Alg::Semiring(i) => &mut self.nc_semirings[i],
        }
    }
}

impl AlgRec {
    fn new(ty: Expr, u: Level, semiring: Expr) -> AlgRec {
        AlgRec {
            ty,
            u,
            semiring,
            ring: None,
            char_: None,
            comm_semiring: None,
            comm_ring: None,
            no_zero_div: None,
            field: None,
            pow_identity: None,
            semiring_id: None,
            ring_id: 0,
            add_right_cancel: None,
            one: None,
            fns: [None; 12],
        }
    }
    /// `nonzeroChar?`.
    pub fn nonzero_char(&self) -> Option<&(Expr, BigInt)> {
        self.char_.as_ref().filter(|c| !c.1.is_zero())
    }
}

const ZERO: Level = LevelStore::ZERO;

impl<C: Core> Elab<C> {
    fn ga(&mut self, c: &str, us: &[Level], args: &[Expr]) -> Expr {
        self.mk_const_app(&format!("Lean.Grind.{c}"), us, args)
    }

    /// `synthInstance?` of the class `Lean.Grind.c`.
    fn ga_synth(&mut self, g: &mut Grind, c: &str, u: Level, args: &[Expr]) -> R<Option<Expr>> {
        let t = self.mk_const_app(c, &[u], args);
        self.gr_synth(g, t)
    }

    // `Insts`.

    /// `getIsCharInst?`.
    pub(in crate::elab) fn ga_char(&mut self, g: &mut Grind, u: Level, ty: Expr, semiring: Expr) -> R<Option<(Expr, BigInt)>> {
        let depth = self.m.enter_depth();
        let r = (|| {
            let nat = self.mk_const_app("Nat", &[], &[]);
            let n = self.m.new_mvar(nat, MKind::Natural);
            let Some(i) = self.ga_synth(g, "Lean.Grind.IsCharP", u, &[ty, semiring, n])? else { return Ok(None) };
            let n = self.m.instantiate_mvars(n);
            let i = self.m.instantiate_mvars(i);
            Ok(self.gr_eval_nat(g, n).map(|n| (i, BigInt::from(n))))
        })();
        self.m.exit_depth(depth);
        r
    }

    /// `getPowIdentityInst?`.
    fn ga_pow_identity(&mut self, g: &mut Grind, u: Level, ty: Expr) -> R<Option<(Expr, Expr, BigInt)>> {
        let depth = self.m.enter_depth();
        let r = (|| {
            let cs = self.ga("CommSemiring", &[u], &[ty]);
            let cs = self.m.new_mvar(cs, MKind::Natural);
            let nat = self.mk_const_app("Nat", &[], &[]);
            let p = self.m.new_mvar(nat, MKind::Natural);
            let Some(i) = self.ga_synth(g, "Lean.Grind.PowIdentity", u, &[ty, cs, p])? else { return Ok(None) };
            let (cs, p, i) = (self.m.instantiate_mvars(cs), self.m.instantiate_mvars(p), self.m.instantiate_mvars(i));
            Ok(self.gr_eval_nat(g, p).map(|p| (i, cs, BigInt::from(p))))
        })();
        self.m.exit_depth(depth);
        r
    }

    /// `getNoZeroDivInst?`.
    pub(in crate::elab) fn ga_no_zero_div(&mut self, g: &mut Grind, u: Level, ty: Expr) -> R<Option<Expr>> {
        let Some(m) = self.ga_synth(g, "Lean.Grind.NatModule", u, &[ty])? else { return Ok(None) };
        self.ga_synth(g, "Lean.Grind.NoNatZeroDivisors", u, &[ty, m])
    }

    // `Classify`.

    pub(in crate::elab) fn ga_dec_level(&mut self, ty: Expr) -> R<Option<Level>> {
        let l = self.m.get_level(ty)?;
        Ok(self.m.dec_level(l))
    }

    /// `tryCommRingQ?`: the ring of differences of a commutative semiring.
    fn ga_comm_ring_q(&mut self, g: &mut Grind, ty: Expr, base: Expr, semiring: Expr, cs: Expr) -> R<Option<usize>> {
        let Some(u) = self.ga_dec_level(base)? else { return Ok(None) };
        let cr = self.ga("CommRing.OfCommSemiring.ofCommSemiring", &[u], &[base, cs]);
        let ring = self.ga("CommRing.toRing", &[u], &[ty, cr]);
        let sq = self.ga("Ring.toSemiring", &[u], &[ty, ring]);
        let csq = self.ga("CommRing.toCommSemiring", &[u], &[ty, sq]);
        let us3 = [u, u, u];
        let nat = self.mk_const_app("Nat", &[], &[]);
        let mut put = |class: Expr, inst: Expr| {
            g.arith.instances.insert(class, inst);
        };
        for (class, inst) in [("CommRing", cr), ("Ring", ring), ("Semiring", sq), ("CommSemiring", csq)] {
            let c = self.ga(class, &[u], &[ty]);
            put(c, inst);
        }
        let c = self.ga("NatModule", &[u], &[ty]);
        let i = self.ga("Semiring.toNatModule", &[u], &[ty, sq]);
        put(c, i);
        for (op, field, of) in [("Add", "Semiring.toAdd", sq), ("Mul", "Semiring.toMul", sq), ("Sub", "Ring.toSub", ring)] {
            let i = self.ga(field, &[u], &[ty, of]);
            let i = self.mk_const_app(&format!("instH{op}"), &[u], &[ty, i]);
            let c = self.mk_const_app(&format!("H{op}"), &us3, &[ty, ty, ty]);
            put(c, i);
        }
        let c = self.mk_const_app("Neg", &[u], &[ty]);
        let i = self.ga("Ring.toNeg", &[u], &[ty, ring]);
        put(c, i);
        let c = self.mk_const_app("HPow", &[u, ZERO, u], &[ty, nat, ty]);
        let i = self.ga("Semiring.npow", &[u], &[ty, sq]);
        put(c, i);
        let c = self.mk_const_app("NatCast", &[u], &[ty]);
        let i = self.ga("Semiring.natCast", &[u], &[ty, sq]);
        put(c, i);
        let c = self.mk_const_app("IntCast", &[u], &[ty]);
        let i = self.ga("Ring.intCast", &[u], &[ty, ring]);
        put(c, i);
        let cancel = match self.ga_synth(g, "Add", u, &[base])? {
            Some(add) => self.ga_synth(g, "Lean.Grind.AddRightCancel", u, &[base, add])?,
            None => None,
        };
        let mut rec = AlgRec::new(ty, u, sq);
        if let Some(cancel) = cancel {
            if let Some((i, n)) = self.ga_char(g, u, base, semiring)? {
                let lit = self.m.mk_nat_big(n.magnitude().clone());
                let i = self.ga("Ring.OfSemiring.instIsCharPQOfAddRightCancel", &[u], &[base, lit, semiring, cancel, i]);
                rec.char_ = Some((i, n));
            }
            if let Some(i) = self.ga_no_zero_div(g, u, base)? {
                rec.no_zero_div = Some(self.ga("Ring.OfSemiring.instNoNatZeroDivisorsQOfAddRightCancel", &[u], &[base, semiring, cancel, i]));
            }
        }
        rec.ring = Some(ring);
        rec.comm_semiring = Some(csq);
        rec.comm_ring = Some(cr);
        g.arith.rings.push(rec);
        Ok(Some(g.arith.rings.len() - 1))
    }

    /// `tryCommRing?`.
    fn ga_comm_ring(&mut self, g: &mut Grind, ty: Expr) -> R<Option<usize>> {
        let (q, cs_to) = (self.m.n("Lean.Grind.Ring.OfSemiring.Q"), self.m.n("Lean.Grind.CommSemiring.toSemiring"));
        if let Some(a) = self.gr_args(ty, q, 2)
            && let Some(b) = self.gr_args(a[1], cs_to, 2)
        {
            return self.ga_comm_ring_q(g, ty, a[0], a[1], b[1]);
        }
        let Some(u) = self.ga_dec_level(ty)? else { return Ok(None) };
        let Some(cr) = self.ga_synth(g, "Lean.Grind.CommRing", u, &[ty])? else { return Ok(None) };
        let ring = self.ga("CommRing.toRing", &[u], &[ty, cr]);
        let semiring = self.ga("Ring.toSemiring", &[u], &[ty, ring]);
        let cs = self.ga("CommRing.toCommSemiring", &[u], &[ty, semiring]);
        let mut rec = AlgRec::new(ty, u, semiring);
        rec.char_ = self.ga_char(g, u, ty, semiring)?;
        rec.no_zero_div = self.ga_no_zero_div(g, u, ty)?;
        rec.field = self.ga_synth(g, "Lean.Grind.Field", u, &[ty])?;
        rec.pow_identity = self.ga_pow_identity(g, u, ty)?;
        rec.ring = Some(ring);
        rec.comm_ring = Some(cr);
        rec.comm_semiring = Some(cs);
        g.arith.rings.push(rec);
        Ok(Some(g.arith.rings.len() - 1))
    }

    fn ga_ring(&mut self, g: &mut Grind, ty: Expr) -> R<Option<usize>> {
        let Some(u) = self.ga_dec_level(ty)? else { return Ok(None) };
        let Some(ring) = self.ga_synth(g, "Lean.Grind.Ring", u, &[ty])? else { return Ok(None) };
        let semiring = self.ga("Ring.toSemiring", &[u], &[ty, ring]);
        let mut rec = AlgRec::new(ty, u, semiring);
        rec.char_ = self.ga_char(g, u, ty, semiring)?;
        rec.ring = Some(ring);
        g.arith.nc_rings.push(rec);
        Ok(Some(g.arith.nc_rings.len() - 1))
    }

    fn ga_comm_semiring(&mut self, g: &mut Grind, ty: Expr) -> R<Option<usize>> {
        let Some(u) = self.ga_dec_level(ty)? else { return Ok(None) };
        let Some(cs) = self.ga_synth(g, "Lean.Grind.CommSemiring", u, &[ty])? else { return Ok(None) };
        let semiring = self.ga("CommSemiring.toSemiring", &[u], &[ty, cs]);
        let q = self.ga("Ring.OfSemiring.Q", &[u], &[ty, semiring]);
        let q = self.ga_canon(g, q)?;
        // `tryCacheAndCommRing?`.
        let id = match g.arith.classes.get(&q) {
            Some(Some(Alg::CommRing(i))) => Some(*i),
            Some(_) => None,
            None => {
                let id = self.ga_comm_ring(g, q)?;
                g.arith.classes.insert(q, id.map(Alg::CommRing));
                id
            }
        };
        let Some(ring_id) = id else { return Ok(None) };
        let mut rec = AlgRec::new(ty, u, semiring);
        rec.comm_semiring = Some(cs);
        rec.ring_id = ring_id;
        g.arith.semirings.push(rec);
        let id = g.arith.semirings.len() - 1;
        g.arith.rings[ring_id].semiring_id = Some(id);
        Ok(Some(id))
    }

    fn ga_semiring(&mut self, g: &mut Grind, ty: Expr) -> R<Option<usize>> {
        let Some(u) = self.ga_dec_level(ty)? else { return Ok(None) };
        let Some(semiring) = self.ga_synth(g, "Lean.Grind.Semiring", u, &[ty])? else { return Ok(None) };
        g.arith.nc_semirings.push(AlgRec::new(ty, u, semiring));
        Ok(Some(g.arith.nc_semirings.len() - 1))
    }

    /// `classify?`.
    pub(in crate::elab) fn ga_classify(&mut self, g: &mut Grind, ty: Expr) -> R<Option<Alg>> {
        if let Some(&r) = g.arith.classes.get(&ty) {
            return Ok(r);
        }
        let r = if let Some(i) = self.ga_comm_ring(g, ty)? {
            Some(Alg::CommRing(i))
        } else if let Some(i) = self.ga_ring(g, ty)? {
            Some(Alg::Ring(i))
        } else if let Some(i) = self.ga_comm_semiring(g, ty)? {
            Some(Alg::CommSemiring(i))
        } else {
            self.ga_semiring(g, ty)?.map(Alg::Semiring)
        };
        g.arith.classes.insert(ty, r);
        Ok(r)
    }

    /// `classifyOrder?`.
    pub(in crate::elab) fn ga_order(&mut self, g: &mut Grind, ty: Expr) -> R<Option<usize>> {
        if let Some(&r) = g.arith.order_of.get(&ty) {
            return Ok(r);
        }
        let r = match self.ga_try_order(g, ty)? {
            Some(rec) => {
                g.arith.orders.push(rec);
                Some(g.arith.orders.len() - 1)
            }
            None => None,
        };
        g.arith.order_of.insert(ty, r);
        Ok(r)
    }

    fn ga_try_order(&mut self, g: &mut Grind, ty: Expr) -> R<Option<OrderRec>> {
        let Some(u) = self.ga_dec_level(ty)? else { return Ok(None) };
        let Some(le) = self.ga_synth(g, "LE", u, &[ty])? else { return Ok(None) };
        let Some(preorder) = self.ga_synth(g, "Std.IsPreorder", u, &[ty, le])? else { return Ok(None) };
        let partial = self.ga_synth(g, "Std.IsPartialOrder", u, &[ty, le])?;
        let linear_pre = self.ga_synth(g, "Std.IsLinearPreorder", u, &[ty, le])?;
        let lt = self.ga_synth(g, "LT", u, &[ty])?;
        let f = self.mk_const_app("LE.le", &[u], &[ty, le]);
        let le_fn = self.ga_canon(g, f)?;
        let mut r = OrderRec { ty, u, preorder, le, lt, partial, linear_pre, lawful_lt: None, alg: None, le_fn, lt_fn: None };
        let Some(lt) = lt else { return Ok(Some(r)) };
        r.lawful_lt = self.ga_synth(g, "Std.LawfulOrderLT", u, &[ty, lt, le])?;
        if r.lawful_lt.is_none() {
            return Ok(Some(r));
        }
        let f = self.mk_const_app("LT.lt", &[u], &[ty, lt]);
        r.lt_fn = Some(self.ga_canon(g, f)?);
        if let Some(a) = self.ga_classify(g, ty)? {
            let s = g.arith.rec(a).semiring;
            if let Some(i) = self.ga_synth(g, "Lean.Grind.OrderedRing", u, &[ty, s, le, lt, preorder])? {
                r.alg = Some((a, i));
            }
        }
        Ok(Some(r))
    }

    // `Functions`.

    /// `canonExpr`.
    pub(in crate::elab) fn ga_canon(&mut self, g: &mut Grind, e: Expr) -> R<Expr> {
        let e = self.gr_canon(g, e)?;
        self.gr_share(g, e)
    }

    /// `checkInst`.
    pub(in crate::elab) fn ga_check_inst(&mut self, a: Expr, b: Expr) -> R<()> {
        if a != b && !self.at_transparency(Transparency::Instances, |me| me.m.is_def_eq(a, b))? {
            return err("error while initializing arithmetic operators");
        }
        Ok(())
    }

    /// The operation `op` of `a` at its canonical instance (`getAddFn` and its kin).
    pub(in crate::elab) fn ga_fn(&mut self, g: &mut Grind, a: Alg, op: Op) -> R<Expr> {
        // The commutative semirings' ring operations are asked of the envelope.
        let rec = g.arith.rec(a);
        if let Some(f) = rec.fns[op as usize] {
            return Ok(f);
        }
        let (ty, u, s) = (rec.ty, rec.u, rec.semiring);
        let (ring, field) = (rec.ring, rec.field);
        let need = |x: Option<Expr>| x.ok_or_else(|| crate::meta::Ex::error("internal error: an operation the type does not have"));
        let nat = self.mk_const_app("Nat", &[], &[]);
        let bin = |me: &mut Self, g: &mut Grind, name: &str, field: &str, of: Expr| -> R<Expr> {
            let i = me.ga(field, &[u], &[ty, of]);
            let want = me.mk_const_app(&format!("instH{name}"), &[u], &[ty, i]);
            let c = me.mk_const_app(&format!("H{name}"), &[u, u, u], &[ty, ty, ty]);
            let Some(i) = me.gr_synth(g, c)? else { return err("failed to find instance") };
            me.ga_check_inst(i, want)?;
            let lower = name.to_lowercase();
            Ok(me.mk_const_app(&format!("H{name}.h{}{}", &name[..1], &lower[1..]), &[u, u, u], &[ty, ty, ty, i]))
        };
        let un = |me: &mut Self, g: &mut Grind, class: &str, f: &str, want: Expr, needed: bool| -> R<Expr> {
            let c = me.mk_const_app(class, &[u], &[ty]);
            let i = match me.gr_synth(g, c)? {
                Some(i) => {
                    me.ga_check_inst(i, want)?;
                    i
                }
                None if needed => return err("failed to find instance"),
                None => want,
            };
            Ok(me.mk_const_app(f, &[u], &[ty, i]))
        };
        let smul = |me: &mut Self, g: &mut Grind, scalar: Expr, i: Expr| -> R<Expr> {
            let want = me.mk_const_app("instHSMul", &[ZERO, u], &[scalar, ty, i]);
            let c = me.mk_const_app("HSMul", &[ZERO, u, u], &[scalar, ty, ty]);
            let i = match me.gr_synth(g, c)? {
                Some(i) => {
                    me.ga_check_inst(i, want)?;
                    i
                }
                None => want,
            };
            Ok(me.mk_const_app("HSMul.hSMul", &[ZERO, u, u], &[scalar, ty, ty, i]))
        };
        let f = match op {
            Op::Add => bin(self, g, "Add", "Semiring.toAdd", s)?,
            Op::Mul => bin(self, g, "Mul", "Semiring.toMul", s)?,
            Op::Sub => bin(self, g, "Sub", "Ring.toSub", need(ring)?)?,
            Op::Div => bin(self, g, "Div", "Field.toDiv", need(field)?)?,
            Op::Neg => {
                let w = self.ga("Ring.toNeg", &[u], &[ty, need(ring)?]);
                un(self, g, "Neg", "Neg.neg", w, true)?
            }
            Op::Inv => {
                let w = self.ga("Field.toInv", &[u], &[ty, need(field)?]);
                un(self, g, "Inv", "Inv.inv", w, true)?
            }
            Op::NatCast => {
                let w = self.ga("Semiring.natCast", &[u], &[ty, s]);
                un(self, g, "NatCast", "NatCast.natCast", w, false)?
            }
            Op::IntCast => {
                let w = self.ga("Ring.intCast", &[u], &[ty, need(ring)?]);
                un(self, g, "IntCast", "IntCast.intCast", w, false)?
            }
            Op::Pow => {
                let want = self.ga("Semiring.npow", &[u], &[ty, s]);
                let c = self.mk_const_app("HPow", &[u, ZERO, u], &[ty, nat, ty]);
                let Some(i) = self.gr_synth(g, c)? else { return err("failed to find instance") };
                self.ga_check_inst(i, want)?;
                self.mk_const_app("HPow.hPow", &[u, ZERO, u], &[ty, nat, ty, i])
            }
            Op::NatSMul => {
                let i = self.ga("Semiring.nsmul", &[u], &[ty, s]);
                smul(self, g, nat, i)?
            }
            Op::IntSMul => {
                let int = self.mk_const_app("Int", &[], &[]);
                let i = self.ga("Ring.zsmul", &[u], &[ty, need(ring)?]);
                smul(self, g, int, i)?
            }
            Op::ToQ => self.ga("Ring.OfSemiring.toQ", &[u], &[ty, s]),
        };
        let f = self.ga_canon(g, f)?;
        g.arith.rec_mut(a).fns[op as usize] = Some(f);
        Ok(f)
    }

    /// `getAddRightCancelInst?`.
    pub(in crate::elab) fn ga_add_right_cancel(&mut self, g: &mut Grind, id: usize) -> R<Option<Expr>> {
        let rec = &g.arith.semirings[id];
        if let Some(r) = rec.add_right_cancel {
            return Ok(r);
        }
        let (ty, u) = (rec.ty, rec.u);
        let r = match self.ga_synth(g, "Add", u, &[ty])? {
            Some(add) => self.ga_synth(g, "Lean.Grind.AddRightCancel", u, &[ty, add])?,
            None => None,
        };
        g.arith.semirings[id].add_right_cancel = Some(r);
        Ok(r)
    }

    pub(in crate::elab) fn ga_app(&mut self, g: &mut Grind, a: Alg, op: Op, args: &[Expr]) -> R<Expr> {
        let f = self.ga_fn(g, a, op)?;
        Ok(self.m.st().apps(f, args))
    }

    /// Whether `inst` is the instance of `op`.
    fn ga_is_inst(&mut self, g: &mut Grind, a: Alg, op: Op, inst: Expr) -> R<bool> {
        let f = self.ga_fn(g, a, op)?;
        Ok(matches!(self.m.st_ref().get(f), E::App(_, i) if i == inst))
    }

    /// `PolyConfig` of the solver.
    pub(in crate::elab) fn ga_cx(&self, g: &Grind, a: Alg) -> PolyCx {
        PolyCx {
            char_: g.arith.rec(a).nonzero_char().map(|c| c.1.clone()),
            semiring: matches!(a, Alg::CommSemiring(_) | Alg::Semiring(_)),
            commutative: matches!(a, Alg::CommRing(_) | Alg::CommSemiring(_)),
            exp: g.cfg.exp,
        }
    }

    // `Reify`.

    /// The variable of the term `e` (`mkVar`).
    pub(in crate::elab) fn ga_var(&mut self, g: &mut Grind, a: Alg, e: Expr) -> R<Var> {
        if !g.g.has(e) {
            return err("`grind` internal error, ring term has not been internalized");
        }
        let vars = g.g.ring.vars_mut(a);
        if let Some(&x) = vars.var_of.get(&e) {
            return Ok(x);
        }
        let x = vars.vars.len() as Var;
        vars.vars.push(e);
        vars.var_of.insert(e, x);
        g.g.ring.set_alg(e, a);
        self.gr_mark_term(g, Solver::Ring, e)?;
        Ok(x)
    }

    /// The operation at the head of `e`, with its operands not read yet, when its instance is that of `a`.
    fn ga_node(&mut self, g: &mut Grind, a: Alg, e: Expr) -> R<Node> {
        let ring = matches!(a, Alg::CommRing(_) | Alg::Ring(_));
        let (f, k) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(Node::Var) };
        let n = &g.n;
        let op = |c: Name| {
            Some(match c {
                c if c == n.hadd => Op::Add,
                c if c == n.hmul => Op::Mul,
                c if c == n.hsub => Op::Sub,
                c if c == n.hpow => Op::Pow,
                _ => return None,
            })
        };
        if k.len() == 6
            && let Some(op) = op(c)
        {
            if !ring && op == Op::Sub {
                return Ok(Node::Var);
            }
            if op == Op::Pow {
                let Some(v) = self.sym_nat_value(&g.sym, k[5]) else { return Ok(Node::OpenPow) };
                let Ok(v) = u32::try_from(v) else { return Ok(Node::OpenPow) };
                return Ok(if self.ga_is_inst(g, a, op, k[3])? { Node::Pow(k[4], v) } else { Node::Var });
            }
            return Ok(if self.ga_is_inst(g, a, op, k[3])? { Node::Bin(op, k[4], k[5]) } else { Node::Var });
        }
        if k.len() != 3 {
            return Ok(if ring
                && k.len() == 2
                && c == g.n.bitvec_of_nat
                && let Some(v) = self.sym_raw_nat(k[1])
            {
                Node::BitVec(v.into())
            } else {
                Node::Var
            });
        }
        if c == g.n.of_nat {
            return Ok(self.sym_raw_nat(k[1]).map_or(Node::Var, |v| Node::Lit(RE::Num(v.into()))));
        }
        if c == g.n.nat_cast {
            if !self.ga_is_inst(g, a, Op::NatCast, k[1])? {
                return Ok(Node::Var);
            }
            let Some(v) = self.sym_nat_value(&g.sym, k[2]) else { return Ok(Node::Var) };
            return Ok(Node::Lit(if ring { RE::NatCast(v.into()) } else { RE::Num(v.into()) }));
        }
        if ring && c == g.n.neg {
            return Ok(if self.ga_is_inst(g, a, Op::Neg, k[1])? { Node::Neg(k[2]) } else { Node::Var });
        }
        if ring && c == g.n.int_cast {
            if !self.ga_is_inst(g, a, Op::IntCast, k[1])? {
                return Ok(Node::Var);
            }
            return Ok(self.sym_int_value(&g.sym, k[2]).map_or(Node::Var, |v| Node::Lit(RE::IntCast(v))));
        }
        Ok(Node::Var)
    }

    fn ga_reify_go(&mut self, g: &mut Grind, a: Alg, e: Expr) -> R<RE> {
        let n = self.ga_node(g, a, e)?;
        self.with_inc_rec_depth(|me| {
            Ok(match n {
                Node::BitVec(v) => RE::Num(v),
                Node::Var | Node::OpenPow => RE::Var(me.ga_var(g, a, e)?),
                n => me.ga_reify_node(g, a, n)?,
            })
        })
    }

    fn ga_reify_node(&mut self, g: &mut Grind, a: Alg, n: Node) -> R<RE> {
        Ok(match n {
            Node::Lit(r) => r,
            Node::Neg(x) => RE::Neg(Arc::new(self.ga_reify_go(g, a, x)?)),
            Node::Pow(x, k) => RE::Pow(Arc::new(self.ga_reify_go(g, a, x)?), k),
            Node::Bin(op, x, y) => {
                let x = Arc::new(self.ga_reify_go(g, a, x)?);
                let y = Arc::new(self.ga_reify_go(g, a, y)?);
                match op {
                    Op::Add => RE::Add(x, y),
                    Op::Mul => RE::Mul(x, y),
                    _ => RE::Sub(x, y),
                }
            }
            Node::BitVec(_) | Node::Var | Node::OpenPow => return err("internal error: a term without an operation"),
        })
    }

    /// `reifyRing?` and `reifySemiring?`.
    pub(in crate::elab) fn ga_reify(&mut self, g: &mut Grind, a: Alg, e: Expr, skip_var: bool) -> R<Option<RE>> {
        let ring = matches!(a, Alg::CommRing(_) | Alg::Ring(_));
        let n = self.ga_node(g, a, e)?;
        match n {
            Node::OpenPow if !ring => Ok(None),
            Node::BitVec(_) | Node::Var | Node::OpenPow => {
                if ring && skip_var {
                    return Ok(None);
                }
                Ok(Some(RE::Var(self.ga_var(g, a, e)?)))
            }
            n => self.ga_reify_node(g, a, n).map(Some),
        }
    }

    // `DenoteExpr`.

    /// `denoteNum`.
    pub(in crate::elab) fn ga_num(&mut self, g: &mut Grind, a: Alg, k: &BigInt) -> R<Expr> {
        let rec = g.arith.rec(a);
        let (ty, u, s) = (rec.ty, rec.u, rec.semiring);
        let n = self.m.mk_nat_big(k.magnitude().clone());
        let c = self.mk_const_app("OfNat", &[u], &[ty, n]);
        let i = match self.gr_synth(g, c)? {
            Some(i) => i,
            None => self.ga("Semiring.ofNat", &[u], &[ty, s, n]),
        };
        let e = self.mk_const_app("OfNat.ofNat", &[u], &[ty, n, i]);
        if k.sign() == Sign::Minus { self.ga_app(g, a, Op::Neg, &[e]) } else { Ok(e) }
    }

    /// `toExpr` of a natural number: `OfNat.ofNat Nat n (instOfNatNat n)`.
    pub(in crate::elab) fn ga_nat_lit(&mut self, k: u32) -> Expr {
        self.sym_mk_nat_lit(k.into())
    }

    fn ga_mon(&mut self, g: &mut Grind, a: Alg, m: &Mon, vars: &dyn Fn(&Grind, Var) -> Expr) -> R<Expr> {
        let mut acc = None;
        for &(x, k) in &m.0 {
            let v = vars(g, x);
            let p = if k == 1 {
                v
            } else {
                let k = self.ga_nat_lit(k);
                self.ga_app(g, a, Op::Pow, &[v, k])?
            };
            acc = Some(match acc {
                None => p,
                Some(q) => self.ga_app(g, a, Op::Mul, &[q, p])?,
            });
        }
        match acc {
            Some(e) => Ok(e),
            None => self.ga_num(g, a, &BigInt::one()),
        }
    }

    /// `denotePoly`.
    pub(in crate::elab) fn ga_poly(&mut self, g: &mut Grind, a: Alg, p: &Poly) -> R<Expr> {
        let vars = |g: &Grind, x: Var| g.g.ring.vars(a).vars[x as usize];
        let mut acc = None;
        for (k, m) in &p.terms {
            let mut t = self.ga_mon(g, a, m, &vars)?;
            if !k.is_one() {
                let k = self.ga_num(g, a, k)?;
                t = self.ga_app(g, a, Op::Mul, &[k, t])?;
            }
            acc = Some(match acc {
                None => t,
                Some(q) => self.ga_app(g, a, Op::Add, &[q, t])?,
            });
        }
        match acc {
            None => self.ga_num(g, a, &p.k),
            Some(e) if p.k.is_zero() => Ok(e),
            Some(e) => {
                let k = self.ga_num(g, a, &p.k)?;
                self.ga_app(g, a, Op::Add, &[e, k])
            }
        }
    }

    /// `denoteRingExpr`: with the variables of the branch.
    pub(in crate::elab) fn ga_denote(&mut self, g: &mut Grind, a: Alg, e: &RE) -> R<Expr> {
        let mut bin = |me: &mut Self, op: Op, x: &RE, y: &RE| -> R<Expr> {
            let (x, y) = (me.ga_denote(g, a, x)?, me.ga_denote(g, a, y)?);
            me.ga_app(g, a, op, &[x, y])
        };
        match e {
            RE::Add(x, y) => return bin(self, Op::Add, x, y),
            RE::Sub(x, y) => return bin(self, Op::Sub, x, y),
            RE::Mul(x, y) => return bin(self, Op::Mul, x, y),
            _ => {}
        }
        match e {
            RE::Num(k) => self.ga_num(g, a, k),
            RE::NatCast(k) => {
                let k = self.sym_mk_nat_lit(k.magnitude().clone());
                self.ga_app(g, a, Op::NatCast, &[k])
            }
            RE::IntCast(k) => {
                let k = self.mk_int_lit(k);
                self.ga_app(g, a, Op::IntCast, &[k])
            }
            RE::Var(x) => Ok(g.g.ring.vars(a).vars[*x as usize]),
            RE::Pow(x, k) => {
                let x = self.ga_denote(g, a, x)?;
                let k = self.ga_nat_lit(*k);
                self.ga_app(g, a, Op::Pow, &[x, k])
            }
            RE::Neg(x) => {
                let x = self.ga_denote(g, a, x)?;
                self.ga_app(g, a, Op::Neg, &[x])
            }
            RE::Add(..) | RE::Sub(..) | RE::Mul(..) => err("internal error: a binary operation"),
        }
    }

    // `ToExpr`: what the kernel computes with, numbers as plain literals.

    /// An integer as the kernel computes with it.
    pub(in crate::elab) fn ga_int(&mut self, k: &BigInt) -> Expr {
        if k.sign() == Sign::Minus {
            let n = self.m.mk_nat_big((k.abs() - 1u32).magnitude().clone());
            self.mk_const_app("Int.negSucc", &[], &[n])
        } else {
            let n = self.m.mk_nat_big(k.magnitude().clone());
            self.mk_const_app("Int.ofNat", &[], &[n])
        }
    }
    fn ga_raw(&mut self, k: u32) -> Expr {
        self.m.st().nat_lit(k.into())
    }
    pub(in crate::elab) fn ga_mon_term(&mut self, m: &Mon) -> Expr {
        let mut r = self.ga("CommRing.Mon.unit", &[], &[]);
        for &(x, k) in m.0.iter().rev() {
            let (x, k) = (self.ga_raw(x), self.ga_raw(k));
            let p = self.ga("CommRing.Power.mk", &[], &[x, k]);
            r = self.ga("CommRing.Mon.mult", &[], &[p, r]);
        }
        r
    }
    pub(in crate::elab) fn ga_poly_term(&mut self, p: &Poly) -> Expr {
        let k = self.ga_int(&p.k);
        let mut r = self.ga("CommRing.Poly.num", &[], &[k]);
        for (k, m) in p.terms.iter().rev() {
            let (k, m) = (self.ga_int(k), self.ga_mon_term(m));
            r = self.ga("CommRing.Poly.add", &[], &[k, m, r]);
        }
        r
    }
    pub(in crate::elab) fn ga_re_term(&mut self, e: &RE) -> Expr {
        let (c, args) = match e {
            RE::Num(k) => ("num", vec![self.ga_int(k)]),
            RE::IntCast(k) => ("intCast", vec![self.ga_int(k)]),
            RE::NatCast(k) => ("natCast", vec![self.m.mk_nat_big(k.magnitude().clone())]),
            RE::Var(x) => ("var", vec![self.ga_raw(*x)]),
            RE::Neg(a) => ("neg", vec![self.ga_re_term(a)]),
            RE::Add(a, b) => ("add", vec![self.ga_re_term(a), self.ga_re_term(b)]),
            RE::Sub(a, b) => ("sub", vec![self.ga_re_term(a), self.ga_re_term(b)]),
            RE::Mul(a, b) => ("mul", vec![self.ga_re_term(a), self.ga_re_term(b)]),
            RE::Pow(a, k) => ("pow", vec![self.ga_re_term(a), self.ga_raw(*k)]),
        };
        self.ga(&format!("CommRing.Expr.{c}"), &[], &args)
    }

    /// `RArray` of what each variable is, `zero` for those not used.
    pub(in crate::elab) fn ga_rarray(&mut self, u: Level, ty: Expr, xs: &[Expr], zero: Expr) -> Expr {
        match xs {
            [] => self.mk_const_app("Lean.RArray.leaf", &[u], &[ty, zero]),
            _ => self.ga_rarray_go(u, ty, xs, 0),
        }
    }
    fn ga_rarray_go(&mut self, u: Level, ty: Expr, xs: &[Expr], lb: usize) -> Expr {
        if let [x] = xs {
            return self.mk_const_app("Lean.RArray.leaf", &[u], &[ty, *x]);
        }
        let mid = (2 * lb + xs.len()) / 2 - lb;
        let (l, r) = (self.ga_rarray_go(u, ty, &xs[..mid], lb), self.ga_rarray_go(u, ty, &xs[mid..], lb + mid));
        let p = self.m.st().nat_lit((lb + mid) as u64);
        self.mk_const_app("Lean.RArray.branch", &[u], &[ty, p, l, r])
    }
}

/// The head of a term, as the reifier sees it.
enum Node {
    Bin(Op, Expr, Expr),
    Pow(Expr, u32),
    /// A power whose exponent is not a literal.
    OpenPow,
    Neg(Expr),
    Lit(RE),
    BitVec(BigInt),
    Var,
}
