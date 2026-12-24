//! Linear arithmetic over modules (`Lean/Meta/Tactic/Grind/Arith/Linear`): the constraints of an ordered module, or of an
//! ordered ring whose nonlinear monomials are variables, and a search for a model of them.
#![forbid(unsafe_code)]
use super::alg::Alg;
use super::poly::{Mon, Poly, RE};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::grind::canon::{int_div, int_mod};
use crate::elab::grind::solvers::Checked;
use crate::elab::grind::{Grind, Solver};
use crate::elab::norm_num::result::Rat;
use crate::expr::{E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{R, err};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::sync::Arc;

pub(in crate::elab) type Var = u32;

/// `Linarith.Expr`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::elab) enum LE {
    Zero,
    Var(Var),
    Add(Arc<LE>, Arc<LE>),
    Sub(Arc<LE>, Arc<LE>),
    Neg(Arc<LE>),
    NatMul(BigInt, Arc<LE>),
    IntMul(BigInt, Arc<LE>),
}

/// `Linarith.Poly`: the greatest variable first.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub(in crate::elab) struct LPoly(pub Vec<(BigInt, Var)>);

impl LE {
    pub fn vars(&self, f: &mut dyn FnMut(Var)) {
        match self {
            LE::Zero => {}
            LE::Var(x) => f(*x),
            LE::Add(a, b) | LE::Sub(a, b) => {
                a.vars(f);
                b.vars(f);
            }
            LE::Neg(a) | LE::NatMul(_, a) | LE::IntMul(_, a) => a.vars(f),
        }
    }
    fn collect(&self, k: BigInt, out: &mut std::collections::BTreeMap<Var, BigInt>) {
        match self {
            LE::Zero => {}
            LE::Var(x) => *out.entry(*x).or_default() += k,
            LE::Add(a, b) => {
                a.collect(k.clone(), out);
                b.collect(k, out);
            }
            LE::Sub(a, b) => {
                a.collect(k.clone(), out);
                b.collect(-k, out);
            }
            LE::Neg(a) => a.collect(-k, out),
            LE::NatMul(c, a) | LE::IntMul(c, a) => {
                if !c.is_zero() {
                    a.collect(k * c, out);
                }
            }
        }
    }
    /// `Expr.norm`.
    pub fn norm(&self) -> LPoly {
        let mut m = Default::default();
        self.collect(BigInt::one(), &mut m);
        LPoly(m.into_iter().rev().filter(|t| !t.1.is_zero()).map(|(x, k)| (k, x)).collect())
    }
    /// The normal form of `a - b`.
    pub fn diff(a: &LE, b: &LE) -> LPoly {
        LE::Sub(Arc::new(a.clone()), Arc::new(b.clone())).norm()
    }
}

impl LPoly {
    pub fn is_nil(&self) -> bool {
        self.0.is_empty()
    }
    pub fn coeff(&self, x: Var) -> BigInt {
        self.0.iter().find(|t| t.1 == x).map(|t| t.0.clone()).unwrap_or_default()
    }
    pub fn mul(&self, k: &BigInt) -> LPoly {
        if k.is_zero() { LPoly::default() } else { LPoly(self.0.iter().map(|(c, x)| (c * k, *x)).collect()) }
    }
    pub fn neg(&self) -> LPoly {
        self.mul(&-BigInt::one())
    }
    pub fn combine(&self, o: &LPoly) -> LPoly {
        let (a, b) = (&self.0, &o.0);
        let (mut i, mut j) = (0, 0);
        let mut r = Vec::with_capacity(a.len() + b.len());
        while i < a.len() && j < b.len() {
            match a[i].1.cmp(&b[j].1) {
                Ordering::Equal => {
                    let k = &a[i].0 + &b[j].0;
                    if !k.is_zero() {
                        r.push((k, a[i].1));
                    }
                    i += 1;
                    j += 1;
                }
                Ordering::Greater => {
                    r.push(a[i].clone());
                    i += 1;
                }
                Ordering::Less => {
                    r.push(b[j].clone());
                    j += 1;
                }
            }
        }
        r.extend_from_slice(&a[i..]);
        r.extend_from_slice(&b[j..]);
        LPoly(r)
    }
    fn lead(&self) -> BigInt {
        self.0.first().map_or_else(BigInt::one, |t| t.0.clone())
    }
    fn gcd_coeffs(&self) -> BigInt {
        let mut g = BigInt::zero();
        for (k, _) in &self.0 {
            g = g.gcd(k);
        }
        if self.0.is_empty() { BigInt::one() } else { g }
    }
    fn div(&self, k: &BigInt) -> LPoly {
        LPoly(self.0.iter().map(|(c, x)| (int_div(c, k), *x)).collect())
    }
    /// `pickVarToElim?`.
    fn pick(&self) -> Option<(BigInt, Var)> {
        let mut best = self.0.first()?;
        for t in &self.0[1..] {
            if best.0.abs().is_one() {
                break;
            }
            if t.0.abs() < best.0.abs() {
                best = t;
            }
        }
        Some(best.clone())
    }
}

/// What a constraint of a ring says of its polynomial.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::elab) enum Rel {
    Le,
    Lt,
    Eq,
    Ne,
}

/// `RingIneqCnstr`, `RingEqCnstr` and `RingDiseqCnstr`.
#[derive(Debug)]
pub(in crate::elab) struct RingC {
    pub p: Poly,
    pub rel: Rel,
    pub h: RingH,
}

#[derive(Debug)]
pub(in crate::elab) enum RingH {
    /// The (in)equation itself, or the two sides of a (dis)equality.
    Core(Expr, Expr, RE, RE),
    NotCore(Expr, RE, RE),
    Symm(Arc<RingC>),
    CancelDen(Arc<RingC>, BigInt, Var, u32),
}

/// `EqCnstr`.
#[derive(Debug)]
pub(in crate::elab) struct LEq {
    pub p: LPoly,
    pub h: LEqH,
}

#[derive(Debug)]
pub(in crate::elab) enum LEqH {
    Core(Expr, Expr, LE, LE),
    CoreOfNat(Expr, Expr, usize, LE, LE),
    Neg(Arc<LEq>),
    Coeff(BigInt, Arc<LEq>),
    Subst(Var, Arc<LEq>, Arc<LEq>),
}

/// `IneqCnstr`.
#[derive(Debug)]
pub(in crate::elab) struct Ineq {
    pub p: LPoly,
    pub strict: bool,
    pub h: IneqH,
}

#[derive(Debug)]
pub(in crate::elab) enum IneqH {
    Core(Expr, LE, LE),
    NotCore(Expr, LE, LE),
    Ring(Arc<RingC>, LE),
    CoreOfNat(Expr, usize, LE, LE),
    NotCoreOfNat(Expr, usize, LE, LE),
    Combine(Arc<Ineq>, Arc<Ineq>),
    Dec(u32),
    OfDiseqSplit(Arc<Diseq>, u32, Unsat, Vec<u32>),
    OneGtZero,
    OfEq(Expr, Expr, LE, LE),
    OfEqOfNat(Expr, Expr, usize, LE, LE),
    RingEq(Arc<RingC>, LE),
    /// Lean has no proof of it (its `NIY`).
    Subst(Arc<LEq>, Arc<Ineq>),
}

/// `DiseqCnstr`.
#[derive(Debug)]
pub(in crate::elab) struct Diseq {
    pub p: LPoly,
    pub h: DiseqH,
}

#[derive(Debug)]
pub(in crate::elab) enum DiseqH {
    Core(Expr, Expr, LE, LE),
    Ring(Arc<RingC>, LE),
    CoreOfNat(Expr, Expr, usize, LE, LE),
    Neg(Arc<Diseq>),
    Subst(BigInt, BigInt, Arc<LEq>, Arc<Diseq>),
    Subst1(BigInt, Arc<LEq>, Arc<Diseq>),
    OneNeZero,
}

/// `UnsatProof`.
#[derive(Clone, Debug)]
pub(in crate::elab) enum Unsat {
    Diseq(Arc<Diseq>),
    Lt(Arc<Ineq>),
}

/// The part of `Struct` that never changes.
#[derive(Clone, Debug)]
pub(in crate::elab) struct SInfo {
    pub ty: Expr,
    pub u: Level,
    pub ring_id: Option<usize>,
    pub module: Expr,
    pub le: Option<Expr>,
    pub lt: Option<Expr>,
    pub lawful_lt: Option<Expr>,
    pub preorder: Option<Expr>,
    pub ordered_add: Option<Expr>,
    pub linear: Option<Expr>,
    pub no_nat_div: Option<Expr>,
    pub ring: Option<Expr>,
    pub comm_ring: Option<Expr>,
    pub ordered_ring: Option<Expr>,
    pub field: Option<Expr>,
    pub char_: Option<(Expr, BigInt)>,
    pub zero: Expr,
    pub of_nat_zero: Expr,
    pub one: Option<Expr>,
    pub le_fn: Option<Expr>,
    pub lt_fn: Option<Expr>,
    pub add_fn: Expr,
    pub zsmul_fn: Expr,
    pub nsmul_fn: Expr,
    pub sub_fn: Expr,
    pub neg_fn: Expr,
}

/// `Struct`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct Struct {
    pub i: Arc<SInfo>,
    pub vars: Vec<Expr>,
    pub var_of: FxHashMap<Expr, Var>,
    lowers: Vec<Vec<Arc<Ineq>>>,
    uppers: Vec<Vec<Arc<Ineq>>>,
    diseqs: Vec<Vec<Arc<Diseq>>>,
    pub assignment: Vec<Rat>,
    case_splits: bool,
    conflict: Option<Unsat>,
    diseq_splits: FxHashMap<LPoly, u32>,
    elim_eqs: Vec<Option<Arc<LEq>>>,
    /// The newest last.
    elim_stack: Vec<Var>,
    occurs: Vec<BTreeSet<Var>>,
}

/// `NatStruct`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct NatInfo {
    pub struct_id: usize,
    pub ty: Expr,
    pub u: Level,
    pub module: Expr,
    pub le: Option<Expr>,
    pub lt: Option<Expr>,
    pub lawful_lt: Option<Expr>,
    pub preorder: Option<Expr>,
    pub ordered_add: Option<Expr>,
    pub linear: Option<Expr>,
    pub add_right_cancel: Option<Expr>,
    pub rfl_q: Expr,
    pub zero: Expr,
    pub to_q: Expr,
    pub add_fn: Expr,
    pub smul_fn: Expr,
}

/// `Linear.State`.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct LinState {
    pub structs: Vec<Struct>,
    type_id: FxHashMap<Expr, Option<usize>>,
    pub struct_of: FxHashMap<Expr, usize>,
    forbidden: FxHashSet<Expr>,
    pub nats: Vec<Arc<NatInfo>>,
    nat_type_id: FxHashMap<Expr, Option<usize>>,
    nat_struct_of: FxHashMap<Expr, usize>,
    /// `termMap` of each `NatStruct`.
    terms: Vec<FxHashMap<Expr, (Expr, Expr)>>,
}

/// `Case`.
struct Case {
    c: Arc<Diseq>,
    fvar: u32,
    saved: Struct,
}

#[derive(Default)]
struct Search {
    cases: Vec<Case>,
    dec_vars: BTreeSet<u32>,
}

const Z: Level = LevelStore::ZERO;

pub(in crate::elab) fn rat_floor(a: &Rat) -> BigInt {
    a.num.div_floor(&BigInt::from(a.den.clone()))
}
pub(in crate::elab) fn rat_ceil(a: &Rat) -> BigInt {
    -(-a.num.clone()).div_floor(&BigInt::from(a.den.clone()))
}
fn rat_div(a: &Rat, k: &BigInt) -> Rat {
    a.mul(&Rat::int(k.clone()).inv())
}

/// `Poly.eval?`.
fn eval(p: &[(BigInt, Var)], a: &[Rat]) -> Option<Rat> {
    let mut v = Rat::int(BigInt::zero());
    for (k, x) in p {
        v = v.add(&Rat::int(k.clone()).mul(a.get(*x as usize)?));
    }
    Some(v)
}

fn in_values(v: &Rat, d: &[(Rat, Arc<Diseq>)]) -> bool {
    d.iter().any(|t| t.0 == *v)
}

impl Struct {
    fn new(i: SInfo) -> Struct {
        Struct {
            i: Arc::new(i),
            vars: vec![],
            var_of: FxHashMap::default(),
            lowers: vec![],
            uppers: vec![],
            diseqs: vec![],
            assignment: vec![],
            case_splits: false,
            conflict: None,
            diseq_splits: FxHashMap::default(),
            elim_eqs: vec![],
            elim_stack: vec![],
            occurs: vec![],
        }
    }
    fn update_occs(&mut self, p: &LPoly) {
        if let Some((_, y)) = p.0.first() {
            for (_, x) in &p.0[1..] {
                self.occurs[*x as usize].insert(*y);
            }
        }
    }
    /// The first eliminated variable of `p`.
    fn to_subst(&self, p: &LPoly) -> Option<(BigInt, Var, Arc<LEq>)> {
        p.0.iter().find_map(|(k, x)| self.elim_eqs[*x as usize].as_ref().map(|c| (k.clone(), *x, c.clone())))
    }
    /// `getBestLower?` and `getBestUpper?`.
    fn best(&self, x: Var, lower: bool) -> Option<(Rat, Arc<Ineq>)> {
        let mut best: Option<(Rat, Arc<Ineq>)> = None;
        for c in if lower { &self.lowers[x as usize] } else { &self.uppers[x as usize] } {
            let v = rat_div(&eval(&c.p.0[1..], &self.assignment)?.neg(), &c.p.0[0].0);
            let better = best.as_ref().is_none_or(|(b, d)| match v.cmp(b) {
                Ordering::Equal => c.strict && !d.strict,
                o => (o == Ordering::Greater) == lower,
            });
            if better {
                best = Some((v, c.clone()));
            }
        }
        best
    }
    fn diseq_values(&self, x: Var) -> Vec<(Rat, Arc<Diseq>)> {
        self.diseqs[x as usize]
            .iter()
            .filter_map(|c| Some((rat_div(&eval(&c.p.0[1..], &self.assignment)?.neg(), &c.p.0[0].0), c.clone())))
            .collect()
    }
}

/// `geAvoiding` and `leAvoiding`.
fn avoiding(v: BigInt, step: i32, d: &[(Rat, Arc<Diseq>)]) -> Rat {
    let mut v = Rat::int(v);
    while in_values(&v, d) {
        v = v.add(&Rat::int(step.into()));
    }
    v
}

/// `findInt?`, else `findRat`.
fn between(lower: &Rat, ls: bool, upper: &Rat, us: bool, d: &[(Rat, Arc<Diseq>)]) -> Rat {
    let mut v = rat_ceil(lower);
    if ls && lower.is_int() {
        v += 1;
    }
    let mut stop = rat_floor(upper);
    if us && upper.is_int() {
        stop -= 1;
    }
    while v <= stop {
        let r = Rat::int(v.clone());
        if !in_values(&r, d) {
            return r;
        }
        v += 1;
    }
    let two = BigInt::from(2);
    let mut mid = rat_div(&lower.add(upper), &two);
    while in_values(&mid, d) {
        mid = rat_div(&mid.add(upper), &two);
    }
    mid
}

impl<C: Core> Elab<C> {
    /// `isIntModuleVirtualParent`.
    pub(in crate::elab) fn ga_is_module_parent(&self, g: &Grind, p: Expr) -> bool {
        self.m.st_ref().is_const_of(p, g.n.module_marker)
    }
    /// `getIntModuleVirtualParent`.
    pub(in crate::elab) fn ga_module_parent(&mut self, g: &Grind) -> Expr {
        self.m.st().cnst(g.n.module_marker, &[])
    }

    fn lin_om(&mut self, c: &str, us: &[Level], args: &[Expr]) -> Expr {
        self.mk_const_app(&format!("Lean.Grind.IntModule.OfNatModule.{c}"), us, args)
    }

    /// The argument at the end: the instance of an operation without its operands.
    fn lin_inst(&self, f: Expr) -> Option<Expr> {
        match self.m.st_ref().get(f) {
            E::App(_, a) => Some(a),
            _ => None,
        }
    }
    fn lin_is_inst(&self, f: Expr, i: Expr) -> bool {
        self.lin_inst(f) == Some(i)
    }

    // `StructId`.

    fn lin_const(&mut self, g: &mut Grind, c: Expr) -> R<Expr> {
        let c = self.ga_canon(g, c)?;
        self.gr_internalize(g, c, 0, None)?;
        Ok(c)
    }
    fn lin_get(&mut self, g: &mut Grind, c: &str, us: &[Level], args: &[Expr]) -> R<Option<Expr>> {
        let t = self.mk_const_app(c, us, args);
        self.gr_synth(g, t)
    }
    fn lin_need(&mut self, g: &mut Grind, c: &str, us: &[Level], args: &[Expr]) -> R<Expr> {
        match self.lin_get(g, c, us, args)? {
            Some(i) => Ok(i),
            None => err("`grind` failed to find instance"),
        }
    }
    fn lin_ensure(&mut self, a: Expr, b: Expr) -> R<()> {
        if self.is_def_eq_d(a, b)? { Ok(()) } else { err("`grind linarith` expected definitionally equal terms") }
    }

    /// `getStructId?`.
    pub(in crate::elab) fn lin_struct(&mut self, g: &mut Grind, ty: Expr) -> R<Option<usize>> {
        if !g.cfg.linarith || g.cfg.lia && self.cutsat_type(g, ty)? {
            return Ok(None);
        }
        if let Some(&r) = g.g.linear.type_id.get(&ty) {
            return Ok(r);
        }
        let r = match self.gr_args(ty, g.n.q_module, 2) {
            Some(a) => self.lin_struct_q(g, ty, a[0], a[1])?,
            None => self.lin_struct_core(g, ty)?,
        };
        g.g.linear.type_id.insert(ty, r);
        Ok(r)
    }

    /// `goQ?`.
    fn lin_struct_q(&mut self, g: &mut Grind, ty: Expr, base: Expr, nm: Expr) -> R<Option<usize>> {
        let Some(u) = self.ga_dec_level(base)? else { return Ok(None) };
        let us = [u];
        let le = self.lin_get(g, "LE", &us, &[base])?;
        let pre = match le {
            Some(le) => self.lin_get(g, "Std.IsPreorder", &us, &[base, le])?,
            None => None,
        };
        let ord = match (le, pre) {
            (Some(le), Some(pre)) => {
                let add = self.lin_need(g, "HAdd", &[u, u, u], &[base, base, base])?;
                self.lin_get(g, "Lean.Grind.OrderedAdd", &us, &[base, add, le, pre])?
            }
            _ => None,
        };
        let prem = match (le, pre, ord) {
            (Some(a), Some(b), Some(c)) => Some((a, b, c)),
            _ => None,
        };
        let mut q = |me: &mut Self, c: &str| prem.map(|(a, b, o)| me.lin_om(c, &us, &[base, nm, a, b, o]));
        let le_q = q(self, "instLEQOfOrderedAdd");
        let lt_q = q(self, "instLTQOfOrderedAdd");
        let pre_q = q(self, "instIsPreorderQ");
        let ord_q = q(self, "instOrderedAddQ");
        let lawful_q = le_q.map(|l| self.mk_const_app("Classical.Order.instLawfulOrderLT", &us, &[ty, l]));
        let linear_q = match prem {
            Some((le, _, ord)) => {
                self.lin_get(g, "Std.IsLinearOrder", &us, &[base, le])?.map(|lin| self.lin_om("instIsLinearOrderQ", &us, &[base, nm, le, lin, ord]))
            }
            None => None,
        };
        let mut no_nat_div = None;
        if let Some(add) = self.lin_get(g, "Add", &us, &[base])?
            && let Some(c) = self.lin_get(g, "Lean.Grind.AddRightCancel", &us, &[base, add])?
            && let Some(d) = self.lin_get(g, "Lean.Grind.NoNatZeroDivisors", &us, &[base, nm])?
        {
            no_nat_div = Some(self.lin_om("instNoNatZeroDivisorsQOfAddRightCancel", &us, &[base, nm, c, d]));
        }
        let im = self.lin_om("ofNatModule", &us, &[base, nm]);
        let acg = self.mk_const_app("Lean.Grind.IntModule.toAddCommGroup", &us, &[ty, im]);
        let acm = self.mk_const_app("Lean.Grind.AddCommGroup.toAddCommMonoid", &us, &[ty, acg]);
        let zero_i = self.mk_const_app("Lean.Grind.AddCommMonoid.toZero", &us, &[ty, acm]);
        let of_nat = self.mk_const_app("Zero.toOfNat0", &us, &[ty, zero_i]);
        let wrap = |me: &mut Self, w: &str, field: &str, of: Expr| {
            let i = me.mk_const_app(field, &us, &[ty, of]);
            me.mk_const_app(w, &us, &[ty, i])
        };
        let add = wrap(self, "instHAdd", "Lean.Grind.AddCommMonoid.toAdd", acm);
        let sub = wrap(self, "instHSub", "Lean.Grind.AddCommGroup.toSub", acg);
        let neg = self.mk_const_app("Lean.Grind.AddCommGroup.toNeg", &us, &[ty, acg]);
        let (int, nat) = (self.mk_const_app("Int", &[], &[]), self.mk_const_app("Nat", &[], &[]));
        let smul = |me: &mut Self, s: Expr, f: &str| {
            let i = me.mk_const_app(f, &us, &[ty, im]);
            me.mk_const_app("instHSMul", &[Z, u], &[s, ty, i])
        };
        let zsmul = smul(self, int, "Lean.Grind.IntModule.zsmul");
        let nsmul = smul(self, nat, "Lean.Grind.IntModule.nsmul");
        let zero_lit = self.m.st().nat_lit(0);
        let classes: [(&str, Vec<Level>, Vec<Expr>, Option<Expr>); 10] = [
            ("Lean.Grind.IntModule", vec![u], vec![ty], Some(im)),
            ("Zero", vec![u], vec![ty], Some(zero_i)),
            ("OfNat", vec![u], vec![ty, zero_lit], Some(of_nat)),
            ("HAdd", vec![u, u, u], vec![ty, ty, ty], Some(add)),
            ("HSub", vec![u, u, u], vec![ty, ty, ty], Some(sub)),
            ("Neg", vec![u], vec![ty], Some(neg)),
            ("HSMul", vec![Z, u, u], vec![int, ty, ty], Some(zsmul)),
            ("HSMul", vec![Z, u, u], vec![nat, ty, ty], Some(nsmul)),
            ("LE", vec![u], vec![ty], le_q),
            ("LT", vec![u], vec![ty], lt_q),
        ];
        for (c, ls, args, i) in classes {
            if let Some(i) = i {
                let c = self.mk_const_app(c, &ls, &args);
                g.arith.instances.insert(c, i);
            }
        }
        let z = self.mk_const_app("Zero.zero", &us, &[ty, zero_i]);
        let zero = self.lin_const(g, z)?;
        let z = self.mk_const_app("OfNat.ofNat", &us, &[ty, zero_lit, of_nat]);
        let of_nat_zero = self.ga_canon(g, z)?;
        let i = SInfo {
            ty,
            u,
            ring_id: None,
            module: im,
            le: le_q,
            lt: lt_q,
            lawful_lt: lawful_q,
            preorder: pre_q,
            ordered_add: ord_q,
            linear: linear_q,
            no_nat_div,
            ring: None,
            comm_ring: None,
            ordered_ring: None,
            field: None,
            char_: None,
            zero,
            of_nat_zero,
            one: None,
            add_fn: self.lin_fn(g, "HAdd.hAdd", &[u, u, u], &[ty, ty, ty, add])?,
            sub_fn: self.lin_fn(g, "HSub.hSub", &[u, u, u], &[ty, ty, ty, sub])?,
            neg_fn: self.lin_fn(g, "Neg.neg", &us, &[ty, neg])?,
            zsmul_fn: self.lin_fn(g, "HSMul.hSMul", &[Z, u, u], &[int, ty, ty, zsmul])?,
            nsmul_fn: self.lin_fn(g, "HSMul.hSMul", &[Z, u, u], &[nat, ty, ty, nsmul])?,
            le_fn: match le_q {
                Some(i) => Some(self.lin_fn(g, "LE.le", &us, &[ty, i])?),
                None => None,
            },
            lt_fn: match lt_q {
                Some(i) => Some(self.lin_fn(g, "LT.lt", &us, &[ty, i])?),
                None => None,
            },
        };
        g.g.linear.structs.push(Struct::new(i));
        Ok(Some(g.g.linear.structs.len() - 1))
    }

    fn lin_fn(&mut self, g: &mut Grind, f: &str, us: &[Level], args: &[Expr]) -> R<Expr> {
        let f = self.mk_const_app(f, us, args);
        self.ga_canon(g, f)
    }

    /// `checkToFieldDefEq?`.
    fn lin_to_field(&mut self, le: Option<Expr>, parent: Option<Expr>, child: Option<Expr>, field: &str, u: Level, ty: Expr) -> R<Option<Expr>> {
        let (Some(le), Some(parent), Some(child)) = (le, parent, child) else { return Ok(None) };
        let f = self.mk_const_app(field, &[u], &[ty, le, child]);
        Ok(self.is_def_eq_d(parent, f)?.then_some(child))
    }

    /// `goCore?`.
    fn lin_struct_core(&mut self, g: &mut Grind, ty: Expr) -> R<Option<usize>> {
        let Some(u) = self.ga_dec_level(ty)? else { return Ok(None) };
        let us = [u];
        let ring_id = match self.ga_classify(g, ty)? {
            Some(Alg::CommRing(i)) => Some(i),
            _ => None,
        };
        let le = self.lin_get(g, "LE", &us, &[ty])?;
        let lt = self.lin_get(g, "LT", &us, &[ty])?;
        let lawful_lt = match (lt, le) {
            (Some(lt), Some(le)) => self.lin_get(g, "Std.LawfulOrderLT", &us, &[ty, lt, le])?,
            _ => None,
        };
        let (mut preorder, mut partial, mut linear) = (None, None, None);
        if let Some(le) = le {
            preorder = self.lin_get(g, "Std.IsPreorder", &us, &[ty, le])?;
            partial = self.lin_get(g, "Std.IsPartialOrder", &us, &[ty, le])?;
            linear = self.lin_get(g, "Std.IsLinearOrder", &us, &[ty, le])?;
        }
        if g.cfg.ring && ring_id.is_some() && preorder.is_none() {
            g.g.linear.forbidden.insert(ty);
            return Ok(None);
        }
        let comm_ring = ring_id.and_then(|r| g.arith.rings[r].comm_ring);
        let ring = match comm_ring {
            Some(c) => Some(self.mk_const_app("Lean.Grind.CommRing.toRing", &us, &[ty, c])),
            None => self.lin_get(g, "Lean.Grind.Ring", &us, &[ty])?,
        };
        let module = match ring {
            Some(r) => Some(self.mk_const_app("Lean.Grind.Ring.toIntModule", &us, &[ty, r])),
            None => self.lin_get(g, "Lean.Grind.IntModule", &us, &[ty])?,
        };
        let Some(module) = module else { return Ok(None) };
        let us3 = [u, u, u];
        let add = self.lin_need(g, "HAdd", &us3, &[ty, ty, ty])?;
        let add_fn = self.lin_fn(g, "HAdd.hAdd", &us3, &[ty, ty, ty, add])?;
        let ordered_add = match (le, preorder) {
            (Some(le), Some(p)) => self.lin_get(g, "Lean.Grind.OrderedAdd", &us, &[ty, add, le, p])?,
            _ => None,
        };
        if ordered_add.is_none() {
            preorder = None;
        }
        if g.cfg.ring && ring_id.is_some() && preorder.is_none() {
            g.g.linear.forbidden.insert(ty);
            return Ok(None);
        }
        partial = self.lin_to_field(le, preorder, partial, "Std.IsPartialOrder.toIsPreorder", u, ty)?;
        linear = self.lin_to_field(le, partial, linear, "Std.IsLinearOrder.toIsPartialOrder", u, ty)?;
        let acg = self.mk_const_app("Lean.Grind.IntModule.toAddCommGroup", &us, &[ty, module]);
        let acm = self.mk_const_app("Lean.Grind.AddCommGroup.toAddCommMonoid", &us, &[ty, acg]);
        let semiring = match ring {
            Some(r) => Some(self.mk_const_app("Lean.Grind.Ring.toSemiring", &us, &[ty, r])),
            None => self.lin_get(g, "Lean.Grind.Semiring", &us, &[ty])?,
        };
        let field = self.lin_get(g, "Lean.Grind.Field", &us, &[ty])?;
        // `mkOne?`.
        let one = match self.lin_get(g, "One", &us, &[ty])? {
            Some(i) => {
                let e = self.mk_const_app("One.one", &us, &[ty, i]);
                let e = self.lin_const(g, e)?;
                let n = self.m.st().nat_lit(1);
                let i = self.mk_const_app("OfNat", &us, &[ty, n]);
                if self.m.synth_instance(i)?.is_none() {
                    return err("failed to synthesize `OfNat` instance");
                }
                Some(e)
            }
            None => None,
        };
        let ordered_ring = match (semiring, le, lt, preorder) {
            (Some(s), Some(le), Some(lt), Some(p)) => self.lin_get(g, "Lean.Grind.OrderedRing", &us, &[ty, s, le, lt, p])?,
            _ => None,
        };
        let char_ = match semiring {
            Some(s) => self.ga_char(g, u, ty, s)?,
            None => None,
        };
        let no_nat_div = self.ga_no_zero_div(g, u, ty)?;
        let zero_i = self.lin_need(g, "Zero", &us, &[ty])?;
        let z = self.mk_const_app("Zero.zero", &us, &[ty, zero_i]);
        let zero = self.lin_const(g, z)?;
        let zero_lit = self.m.st().nat_lit(0);
        let Some(i) = self.lin_get(g, "OfNat", &us, &[ty, zero_lit])? else { return Ok(None) };
        let z = self.mk_const_app("OfNat.ofNat", &us, &[ty, zero_lit, i]);
        let of_nat_zero = self.ga_canon(g, z)?;
        self.lin_ensure(zero, of_nat_zero)?;
        let sub = self.lin_need(g, "HSub", &us3, &[ty, ty, ty])?;
        let sub_fn = self.lin_fn(g, "HSub.hSub", &us3, &[ty, ty, ty, sub])?;
        let neg = self.lin_need(g, "Neg", &us, &[ty])?;
        let neg_fn = self.lin_fn(g, "Neg.neg", &us, &[ty, neg])?;
        let (int, nat) = (self.mk_const_app("Int", &[], &[]), self.mk_const_app("Nat", &[], &[]));
        let usm = [Z, u, u];
        let zsmul = self.lin_need(g, "HSMul", &usm, &[int, ty, ty])?;
        let zsmul_fn = self.lin_fn(g, "HSMul.hSMul", &usm, &[int, ty, ty, zsmul])?;
        let nsmul = self.lin_need(g, "HSMul", &usm, &[nat, ty, ty])?;
        let nsmul_fn = self.lin_fn(g, "HSMul.hSMul", &usm, &[nat, ty, ty, nsmul])?;
        let w = self.mk_const_app("Lean.Grind.AddCommMonoid.toZero", &us, &[ty, acm]);
        self.lin_ensure(zero_i, w)?;
        for (i, wrap, f, of) in [(add, "instHAdd", "Lean.Grind.AddCommMonoid.toAdd", acm), (sub, "instHSub", "Lean.Grind.AddCommGroup.toSub", acg)] {
            let w = self.mk_const_app(f, &us, &[ty, of]);
            let w = self.mk_const_app(wrap, &us, &[ty, w]);
            self.lin_ensure(i, w)?;
        }
        let w = self.mk_const_app("Lean.Grind.AddCommGroup.toNeg", &us, &[ty, acg]);
        self.lin_ensure(neg, w)?;
        for (i, s, f) in [(zsmul, int, "Lean.Grind.IntModule.zsmul"), (nsmul, nat, "Lean.Grind.IntModule.nsmul")] {
            let w = self.mk_const_app(f, &us, &[ty, module]);
            let w = self.mk_const_app("instHSMul", &[Z, u], &[s, ty, w]);
            self.lin_ensure(i, w)?;
        }
        let le_fn = match le {
            Some(i) => Some(self.lin_fn(g, "LE.le", &us, &[ty, i])?),
            None => None,
        };
        let lt_fn = match lt {
            Some(i) => Some(self.lin_fn(g, "LT.lt", &us, &[ty, i])?),
            None => None,
        };
        let has_char = char_.as_ref().is_some_and(|c| !c.1.is_one());
        let i = SInfo {
            ty,
            u,
            ring_id,
            module,
            le,
            lt,
            lawful_lt,
            preorder,
            ordered_add,
            linear,
            no_nat_div,
            ring,
            comm_ring,
            ordered_ring,
            field,
            char_,
            zero,
            of_nat_zero,
            one,
            le_fn,
            lt_fn,
            add_fn,
            zsmul_fn,
            nsmul_fn,
            sub_fn,
            neg_fn,
        };
        let (ordered, field) = (i.ordered_ring.is_some() && i.lawful_lt.is_some(), i.field.is_some());
        g.g.linear.structs.push(Struct::new(i));
        let id = g.g.linear.structs.len() - 1;
        if let (Some(one), Some(_)) = (one, ring)
            && (ordered || field || has_char)
        {
            let x = self.lin_var(g, id, one, false)?;
            let s = &mut g.g.linear.structs[id];
            if ordered {
                let p = LPoly(vec![(-BigInt::one(), x)]);
                s.lowers[x as usize].push(Arc::new(Ineq { p, strict: true, h: IneqH::OneGtZero }));
            }
            s.diseqs[x as usize].push(Arc::new(Diseq { p: LPoly(vec![(BigInt::one(), x)]), h: DiseqH::OneNeZero }));
        }
        Ok(Some(id))
    }

    /// `getNatStructId?`.
    fn lin_nat_struct(&mut self, g: &mut Grind, ty: Expr) -> R<Option<usize>> {
        if !g.cfg.linarith || g.g.linear.forbidden.contains(&ty) || g.cfg.lia && self.cutsat_type(g, ty)? {
            return Ok(None);
        }
        if let Some(&r) = g.g.linear.nat_type_id.get(&ty) {
            return Ok(r);
        }
        let r = self.lin_nat_struct_new(g, ty)?;
        g.g.linear.nat_type_id.insert(ty, r);
        Ok(r)
    }

    fn lin_nat_struct_new(&mut self, g: &mut Grind, ty: Expr) -> R<Option<usize>> {
        let Some(u) = self.ga_dec_level(ty)? else { return err("a type in `Type _` was expected") };
        let us = [u];
        let Some(module) = self.lin_get(g, "Lean.Grind.NatModule", &us, &[ty])? else { return Ok(None) };
        let q = self.lin_om("Q", &us, &[ty, module]);
        let q = self.ga_canon(g, q)?;
        let Some(struct_id) = self.lin_struct(g, q)? else { return err("`grind` unexpected failure, failure to initialize auxiliary `IntModule`") };
        let le = self.lin_get(g, "LE", &us, &[ty])?;
        let lt = self.lin_get(g, "LT", &us, &[ty])?;
        let (mut preorder, mut linear, mut lawful_lt) = (None, None, None);
        if let Some(le) = le {
            preorder = self.lin_get(g, "Std.IsPreorder", &us, &[ty, le])?;
            if let Some(lt) = lt {
                lawful_lt = self.lin_get(g, "Std.LawfulOrderLT", &us, &[ty, lt, le])?;
            }
            linear = self.lin_get(g, "Std.IsLinearOrder", &us, &[ty, le])?;
        }
        let add = self.lin_need(g, "HAdd", &[u, u, u], &[ty, ty, ty])?;
        let add_fn = self.lin_fn(g, "HAdd.hAdd", &[u, u, u], &[ty, ty, ty, add])?;
        let ordered_add = match (le, preorder) {
            (Some(le), Some(p)) => self.lin_get(g, "Lean.Grind.OrderedAdd", &us, &[ty, add, le, p])?,
            _ => None,
        };
        let add1 = self.lin_need(g, "Add", &us, &[ty])?;
        let add_right_cancel = self.lin_get(g, "Lean.Grind.AddRightCancel", &us, &[ty, add1])?;
        let f = self.lin_om("toQ", &us, &[ty, module]);
        let to_q = self.ga_canon(g, f)?;
        let i = self.lin_need(g, "Zero", &us, &[ty])?;
        let z = self.mk_const_app("Zero.zero", &us, &[ty, i]);
        let zero = self.lin_const(g, z)?;
        let nat = self.mk_const_app("Nat", &[], &[]);
        let i = self.lin_need(g, "HSMul", &[Z, u, u], &[nat, ty, ty])?;
        let smul_fn = self.lin_fn(g, "HSMul.hSMul", &[Z, u, u], &[nat, ty, ty, i])?;
        let su = self.m.st().lv.succ(u);
        let rfl_q = self.mk_const_app("Eq.refl", &[su], &[q]);
        g.g.linear.nats.push(Arc::new(NatInfo {
            struct_id,
            ty,
            u,
            module,
            le,
            lt,
            lawful_lt,
            preorder,
            ordered_add,
            linear,
            add_right_cancel,
            rfl_q,
            zero,
            to_q,
            add_fn,
            smul_fn,
        }));
        g.g.linear.terms.push(FxHashMap::default());
        Ok(Some(g.g.linear.nats.len() - 1))
    }

    // `Var` and `Reify`.

    /// `mkVar`.
    fn lin_var(&mut self, g: &mut Grind, s: usize, e: Expr, mark: bool) -> R<Var> {
        let st = &mut g.g.linear.structs[s];
        if let Some(&x) = st.var_of.get(&e) {
            return Ok(x);
        }
        let x = st.vars.len() as Var;
        st.vars.push(e);
        st.var_of.insert(e, x);
        st.lowers.push(vec![]);
        st.uppers.push(vec![]);
        st.diseqs.push(vec![]);
        st.occurs.push(BTreeSet::new());
        st.elim_eqs.push(None);
        g.g.linear.struct_of.entry(e).or_insert(s);
        if mark {
            self.gr_mark_term(g, Solver::Linear, e)?;
        }
        Ok(x)
    }

    /// `reify?`.
    fn lin_reify(&mut self, g: &mut Grind, s: usize, e: Expr) -> R<LE> {
        self.with_inc_rec_depth(|me| me.lin_reify_go(g, s, e))
    }
    fn lin_reify_go(&mut self, g: &mut Grind, s: usize, e: Expr) -> R<LE> {
        let i = g.g.linear.structs[s].i.clone();
        let (f, a) = self.m.st_ref().app_args(e);
        if let Some(c) = self.m.st_ref().const_name(f) {
            let n = g.n;
            match a.len() {
                6 if c == n.hadd && self.lin_is_inst(i.add_fn, a[3]) => {
                    return Ok(LE::Add(Arc::new(self.lin_reify(g, s, a[4])?), Arc::new(self.lin_reify(g, s, a[5])?)));
                }
                6 if c == n.hsub && self.lin_is_inst(i.sub_fn, a[3]) => {
                    return Ok(LE::Sub(Arc::new(self.lin_reify(g, s, a[4])?), Arc::new(self.lin_reify(g, s, a[5])?)));
                }
                6 if c == n.hsmul => {
                    if self.lin_is_inst(i.zsmul_fn, a[3]) {
                        if let Some(k) = self.sym_int_value(&g.sym, a[4]) {
                            return Ok(LE::IntMul(k, Arc::new(self.lin_reify(g, s, a[5])?)));
                        }
                    } else if self.lin_is_inst(i.nsmul_fn, a[3])
                        && let Some(k) = self.sym_nat_value(&g.sym, a[4])
                    {
                        return Ok(LE::NatMul(k.into(), Arc::new(self.lin_reify(g, s, a[5])?)));
                    }
                }
                3 if c == n.neg && self.lin_is_inst(i.neg_fn, a[1]) => return Ok(LE::Neg(Arc::new(self.lin_reify(g, s, a[2])?))),
                2 if c == n.zero && self.lin_is_inst(i.zero, a[1]) => return Ok(LE::Zero),
                3 if c == n.of_nat && self.is_def_eq_d(e, i.of_nat_zero)? => return Ok(LE::Zero),
                3 if c == n.nat_cast && i.ordered_ring.is_some() => self.lin_nat_cast_nonneg(g, &i, a[2])?,
                _ => {}
            }
        }
        if !g.g.has(e) {
            return err("`grind` internal error, linarith term has not been internalized");
        }
        Ok(LE::Var(self.lin_var(g, s, e, true)?))
    }

    /// `assertNatCastNonneg`.
    fn lin_nat_cast_nonneg(&mut self, g: &mut Grind, i: &SInfo, a: Expr) -> R<()> {
        let (Some(lawful), Some(ring), Some(le), Some(lt), Some(p), Some(o)) = (i.lawful_lt, i.ring, i.le, i.lt, i.preorder, i.ordered_ring) else {
            return Ok(());
        };
        let h = self.mk_const_app("Lean.Grind.OrderedRing.natCast_nonneg", &[i.u], &[i.ty, ring, le, lt, lawful, p, o, a]);
        let t = self.m.infer(h)?;
        let gen_ = g.g.generation(a);
        self.gr_new_fact(g, h, t, gen_);
        Ok(())
    }

    // `DenoteExpr`.

    /// `Poly.denoteExpr`.
    pub(in crate::elab) fn lin_poly(&mut self, g: &Grind, s: usize, p: &LPoly) -> Expr {
        let st = &g.g.linear.structs[s];
        let mut acc = None;
        for (k, x) in &p.0 {
            let mut t = st.vars[*x as usize];
            if !k.is_one() {
                let k = self.mk_int_lit(k);
                t = self.m.st().apps(st.i.zsmul_fn, &[k, t]);
            }
            acc = Some(match acc {
                None => t,
                Some(a) => self.m.st().apps(st.i.add_fn, &[a, t]),
            });
        }
        acc.unwrap_or(st.i.zero)
    }

    /// `toIntModuleExpr` read back as a linear expression.
    fn lin_of_ring_poly(&mut self, g: &mut Grind, s: usize, p: &Poly, gen_: u32) -> R<LE> {
        let i = g.g.linear.structs[s].i.clone();
        let Some(r) = i.ring_id else { return err("`grind linarith` internal error, structure is not a commutative ring") };
        let Some(one) = i.one else { return err("`grind linarith` internal error, structure is not a ring") };
        let k = self.mk_int_lit(&p.k);
        let mut e = self.m.st().apps(i.zsmul_fn, &[k, one]);
        for (k, m) in p.terms.iter().rev() {
            let m = self.ga_mon_expr(g, Alg::CommRing(r), m)?;
            let k = self.mk_int_lit(k);
            let t = self.m.st().apps(i.zsmul_fn, &[k, m]);
            e = self.m.st().apps(i.add_fn, &[t, e]);
        }
        let e = self.gr_preprocess_light(g, e)?;
        let parent = self.ga_module_parent(g);
        self.gr_internalize(g, e, gen_, Some(parent))?;
        self.lin_reify(g, s, e)
    }

    /// `cleanupDenominators`.
    fn lin_cleanup(&mut self, g: &mut Grind, s: usize, mut c: Arc<RingC>) -> R<Arc<RingC>> {
        let i = &g.g.linear.structs[s].i;
        let Some(r) = i.ring_id else { return Ok(c) };
        if i.field.is_none() || !i.char_.as_ref().is_some_and(|c| c.1.is_zero()) || c.rel == Rel::Ne && i.no_nat_div.is_none() {
            return Ok(c);
        }
        loop {
            let mut found = None;
            'terms: for (_, m) in &c.p.terms {
                for &(x, _) in &m.0 {
                    let e = g.g.ring.vars(Alg::CommRing(r)).vars[x as usize];
                    if let Some(a) = self.gr_args(e, g.n.inv, 3)
                        && let Some(a) = self.gr_args(a[2], g.n.of_nat, 3)
                        && let Some(n) = self.sym_raw_nat(a[1]).or_else(|| self.sym_nat_value(&g.sym, a[1]))
                    {
                        found = Some((BigInt::from(n), x));
                        break 'terms;
                    }
                }
            }
            let Some((val, x)) = found else { return Ok(c) };
            let n = c.p.max_degree_of(x);
            let p = c.p.mul_const(&val.pow(n)).cancel_var(&val, x);
            c = Arc::new(RingC { p, rel: c.rel, h: RingH::CancelDen(c, val, x, n) });
        }
    }

    // `Internalize`.

    /// `getType?`.
    fn lin_type(&self, g: &Grind, e: Expr) -> Option<Expr> {
        let (f, a) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        let n = &g.n;
        match a.len() {
            6 if c == n.hadd || c == n.hsub || c == n.hmul || c == n.hsmul => Some(a[2]),
            3 if c == n.neg || c == n.of_nat || c == n.nat_cast || c == n.int_cast => Some(a[0]),
            2 if c == n.zero || c == n.one => Some(a[0]),
            _ => None,
        }
    }

    /// `isForbiddenParent`.
    fn lin_forbidden_parent(&self, g: &Grind, p: Option<Expr>) -> bool {
        let Some(p) = p else { return true };
        if self.lin_type(g, p).is_some() {
            return true;
        }
        let (f, a) = self.m.st_ref().app_args(p);
        let Some(c) = self.m.st_ref().const_name(f) else { return false };
        let n = &g.n;
        match a.len() {
            4 => c == n.le || c == n.lt,
            6 => c == n.hdiv || c == n.hmod,
            3 => c == n.to_q,
            _ => false,
        }
    }

    /// `markVars`.
    fn lin_mark_vars(&mut self, g: &mut Grind, s: usize, e: Expr) -> R<()> {
        let i = g.g.linear.structs[s].i.clone();
        let (f, a) = self.m.st_ref().app_args(e);
        if let Some(c) = self.m.st_ref().const_name(f) {
            let n = g.n;
            match a.len() {
                6 if c == n.hadd && self.lin_is_inst(i.add_fn, a[3]) || c == n.hsub && self.lin_is_inst(i.sub_fn, a[3]) => {
                    self.lin_mark_vars(g, s, a[4])?;
                    return self.lin_mark_vars(g, s, a[5]);
                }
                6 if c == n.hsmul => {
                    let k = self.lin_is_inst(i.zsmul_fn, a[3]) && self.sym_int_value(&g.sym, a[4]).is_some()
                        || self.lin_is_inst(i.nsmul_fn, a[3]) && self.sym_nat_value(&g.sym, a[4]).is_some();
                    if k {
                        return self.lin_var(g, s, a[5], true).map(drop);
                    }
                }
                3 if c == n.neg => return self.lin_mark_vars(g, s, a[2]),
                3 if c == n.of_nat => return Ok(()),
                2 if c == n.zero => return Ok(()),
                _ => {}
            }
        }
        self.lin_var(g, s, e, true).map(drop)
    }

    /// `Linear.internalize`.
    pub(in crate::elab) fn lin_internalize(&mut self, g: &mut Grind, e: Expr, parent: Option<Expr>) -> R<()> {
        if !g.cfg.linarith || parent.is_some_and(|p| self.ga_is_module_parent(g, p)) {
            return Ok(());
        }
        let Some(ty) = self.lin_type(g, e) else { return Ok(()) };
        if self.lin_forbidden_parent(g, parent) {
            return Ok(());
        }
        if let Some(s) = self.lin_struct(g, ty)? {
            g.g.linear.struct_of.entry(e).or_insert(s);
            self.gr_mark_term(g, Solver::Linear, e)?;
            self.lin_mark_vars(g, s, e)
        } else if let Some(n) = self.lin_nat_struct(g, ty)? {
            self.lin_of_nat(g, n, e)?;
            self.gr_mark_term(g, Solver::Linear, e)
        } else {
            Ok(())
        }
    }

    // `OfNatModule`.

    fn lin_of_nat_var(&mut self, g: &mut Grind, n: usize, e: Expr) -> R<(Expr, Expr)> {
        if let Some(&r) = g.g.linear.terms[n].get(&e) {
            return Ok(r);
        }
        let ns = g.g.linear.nats[n].clone();
        let q = self.m.st().app(ns.to_q, e);
        let q = self.gr_share(g, q)?;
        let gen_ = g.g.generation(e);
        self.gr_internalize(g, q, gen_, None)?;
        let h = self.m.st().app(ns.rfl_q, q);
        g.g.linear.terms[n].insert(e, (q, h));
        g.g.linear.nat_struct_of.entry(e).or_insert(n);
        self.gr_mark_term(g, Solver::Linear, e)?;
        Ok((q, h))
    }

    fn lin_of_nat_go(&mut self, g: &mut Grind, n: usize, e: Expr) -> R<(Expr, Expr)> {
        let ns = g.g.linear.nats[n].clone();
        let s = g.g.linear.structs[ns.struct_id].i.clone();
        let us = [ns.u];
        let (f, a) = self.m.st_ref().app_args(e);
        if let Some(c) = self.m.st_ref().const_name(f) {
            let nm = g.n;
            match a.len() {
                6 if c == nm.hadd && self.lin_is_inst(ns.add_fn, a[3]) => {
                    let (x, hx) = self.lin_of_nat_go(g, n, a[4])?;
                    let (y, hy) = self.lin_of_nat_go(g, n, a[5])?;
                    let r = self.m.st().apps(s.add_fn, &[x, y]);
                    let h = self.lin_om("add_congr", &us, &[ns.ty, ns.module, a[4], a[5], x, y, hx, hy]);
                    return Ok((r, h));
                }
                6 if c == nm.hsmul && self.lin_is_inst(ns.smul_fn, a[3]) => {
                    let (y, hy) = self.lin_of_nat_go(g, n, a[5])?;
                    let r = self.m.st().apps(s.nsmul_fn, &[a[4], y]);
                    let h = self.lin_om("smul_congr", &us, &[ns.ty, ns.module, a[4], a[5], y, hy]);
                    return Ok((r, h));
                }
                _ => {
                    let zero = a.len() == 2 && c == nm.zero && self.lin_is_inst(ns.zero, a[1])
                        || a.len() == 3 && c == nm.of_nat && self.is_def_eq_d(e, ns.zero)?;
                    if zero {
                        return Ok((s.zero, self.lin_om("toQ_zero", &us, &[ns.ty, ns.module])));
                    }
                }
            }
        }
        self.lin_of_nat_var(g, n, e)
    }

    /// `ofNatModule`: `e` in the envelope, and the proof.
    pub(in crate::elab) fn lin_of_nat(&mut self, g: &mut Grind, n: usize, e: Expr) -> R<(Expr, Expr)> {
        if let Some(&r) = g.g.linear.terms[n].get(&e) {
            return Ok(r);
        }
        let (q, mut h) = self.lin_of_nat_go(g, n, e)?;
        let r = self.gr_preprocess(g, q)?;
        if let Some(p) = r.proof {
            h = self.mk_eq_trans(h, p)?;
        }
        let parent = self.ga_module_parent(g);
        let gen_ = g.g.generation(e);
        self.gr_internalize(g, r.expr, gen_, Some(parent))?;
        g.g.linear.nat_struct_of.entry(e).or_insert(n);
        g.g.linear.terms[n].insert(e, (r.expr, h));
        Ok((r.expr, h))
    }

    /// `normNatModuleDiseq`.
    fn lin_norm_nat_diseq(&mut self, g: &mut Grind, n: usize, a: Expr, b: Expr) -> R<()> {
        let mut vars = vec![];
        let (x, y) = (self.lin_nat_re(g, n, a, &mut vars)?, self.lin_nat_re(g, n, b, &mut vars)?);
        if x.norm() != y.norm() {
            return Ok(());
        }
        let ns = g.g.linear.nats[n].clone();
        let ctx = self.ga_rarray(ns.u, ns.ty, &vars, ns.zero);
        let (x, y, rfl) = (self.lin_le_term(&x), self.lin_le_term(&y), self.gr_eager_true());
        let h = self.mk_const_app("Lean.Grind.Linarith.eq_normN", &[ns.u], &[ns.ty, ns.module, ctx, x, y, rfl]);
        let Some(ne) = self.gr_diseq_proof(g, a, b)? else { return err("internal `grind` error, failed to build disequality proof") };
        let h = self.m.st().app(ne, h);
        self.gr_close(g, h)
    }
    fn lin_nat_re(&mut self, g: &mut Grind, n: usize, e: Expr, vars: &mut Vec<Expr>) -> R<LE> {
        let ns = g.g.linear.nats[n].clone();
        let (f, a) = self.m.st_ref().app_args(e);
        if let Some(c) = self.m.st_ref().const_name(f) {
            let nm = g.n;
            match a.len() {
                6 if c == nm.hadd && self.lin_is_inst(ns.add_fn, a[3]) => {
                    return Ok(LE::Add(Arc::new(self.lin_nat_re(g, n, a[4], vars)?), Arc::new(self.lin_nat_re(g, n, a[5], vars)?)));
                }
                6 if c == nm.hsmul && self.lin_is_inst(ns.smul_fn, a[3]) => {
                    if let Some(k) = self.sym_nat_value(&g.sym, a[4]) {
                        return Ok(LE::NatMul(k.into(), Arc::new(self.lin_nat_re(g, n, a[5], vars)?)));
                    }
                }
                2 if c == nm.zero && self.lin_is_inst(ns.zero, a[1]) => return Ok(LE::Zero),
                3 if c == nm.of_nat && self.is_def_eq_d(e, ns.zero)? => return Ok(LE::Zero),
                _ => {}
            }
        }
        let x = vars.iter().position(|&v| v == e).unwrap_or_else(|| {
            vars.push(e);
            vars.len() - 1
        });
        Ok(LE::Var(x as Var))
    }

    // `IneqCnstr`.

    fn lin_done(&self, g: &Grind, s: usize) -> bool {
        g.g.inconsistent || g.g.linear.structs[s].conflict.is_some()
    }

    /// `setInconsistent`.
    fn lin_conflict(&mut self, g: &mut Grind, s: usize, h: Unsat) -> R<()> {
        if g.g.linear.structs[s].case_splits {
            g.g.linear.structs[s].conflict = Some(h);
            return Ok(());
        }
        let h = self.lin_unsat_proof(g, s, &h)?;
        self.gr_close(g, h)
    }

    /// `IneqCnstr.assert`.
    fn lin_assert(&mut self, g: &mut Grind, s: usize, c: Ineq) -> R<()> {
        let Some((a, x)) = c.p.0.first().cloned() else {
            return if c.strict { self.lin_conflict(g, s, Unsat::Lt(Arc::new(c))) } else { Ok(()) };
        };
        let st = &mut g.g.linear.structs[s];
        st.update_occs(&c.p);
        let sat = eval(&c.p.0, &st.assignment).is_none_or(|v| if c.strict { v.num.is_negative() } else { !v.num.is_positive() });
        let c = Arc::new(c);
        if a.is_negative() { &mut st.lowers[x as usize] } else { &mut st.uppers[x as usize] }.push(c);
        if !sat {
            st.assignment.truncate(x as usize);
        }
        Ok(())
    }

    /// `propagateIneq`.
    pub(in crate::elab) fn lin_ineq(&mut self, g: &mut Grind, e: Expr, eq_true: bool) -> R<()> {
        if !g.cfg.linarith {
            return Ok(());
        }
        let a = self.m.st_ref().app_args(e).1;
        if a.len() != 4 {
            return Ok(());
        }
        let (ty, inst, lhs, rhs) = (a[0], a[1], a[2], a[3]);
        if let Some(s) = self.lin_struct(g, ty)? {
            let i = g.g.linear.structs[s].i.clone();
            let strict = if i.le_fn.is_some_and(|f| self.lin_is_inst(f, inst)) {
                false
            } else if i.lt_fn.is_some_and(|f| self.lin_is_inst(f, inst)) {
                true
            } else {
                return Ok(());
            };
            if strict && i.lawful_lt.is_none() {
                return Ok(());
            }
            let total = i.linear.is_some() && i.lawful_lt.is_some();
            if let (Some(r), true) = (i.ring_id, i.ordered_ring.is_some()) {
                let alg = Alg::CommRing(r);
                let Some(x) = self.ga_reify(g, alg, lhs, false)? else { return Ok(()) };
                let Some(y) = self.ga_reify(g, alg, rhs, false)? else { return Ok(()) };
                if !eq_true && !total {
                    return Ok(());
                }
                let gen_ = g.g.generation(e);
                let d = if eq_true { RE::sub(&x, &y) } else { RE::sub(&y, &x) };
                let p = self.lin_ring_poly(g, r, &d)?;
                let strict = strict == eq_true;
                let h = if eq_true { RingH::Core(e, e, x, y) } else { RingH::NotCore(e, x, y) };
                let c = Arc::new(RingC { p, rel: if strict { Rel::Lt } else { Rel::Le }, h });
                let c = self.lin_cleanup(g, s, c)?;
                let l = self.lin_of_ring_poly(g, s, &c.p, gen_)?;
                return self.lin_assert(g, s, Ineq { p: l.norm(), strict, h: IneqH::Ring(c, l) });
            }
            let (x, y) = (self.lin_reify(g, s, lhs)?, self.lin_reify(g, s, rhs)?);
            if eq_true {
                self.lin_assert(g, s, Ineq { p: LE::diff(&x, &y), strict, h: IneqH::Core(e, x, y) })
            } else if total {
                self.lin_assert(g, s, Ineq { p: LE::diff(&y, &x), strict: !strict, h: IneqH::NotCore(e, x, y) })
            } else {
                Ok(())
            }
        } else if let Some(n) = self.lin_nat_struct(g, ty)? {
            let ns = g.g.linear.nats[n].clone();
            if ns.le.is_none() || ns.preorder.is_none() || ns.ordered_add.is_none() {
                return Ok(());
            }
            let strict = if ns.le == Some(inst) {
                false
            } else if ns.lt == Some(inst) {
                true
            } else {
                return Ok(());
            };
            if strict && ns.lawful_lt.is_none() || !eq_true && ns.linear.is_none() {
                return Ok(());
            }
            let (l, r) = (self.lin_of_nat(g, n, lhs)?.0, self.lin_of_nat(g, n, rhs)?.0);
            let s = ns.struct_id;
            let (x, y) = (self.lin_reify(g, s, l)?, self.lin_reify(g, s, r)?);
            if eq_true {
                self.lin_assert(g, s, Ineq { p: LE::diff(&x, &y), strict, h: IneqH::CoreOfNat(e, n, x, y) })
            } else {
                self.lin_assert(g, s, Ineq { p: LE::diff(&y, &x), strict: !strict, h: IneqH::NotCoreOfNat(e, n, x, y) })
            }
        } else {
            Ok(())
        }
    }

    /// `Expr.toPoly`: over the integers, whatever the characteristic.
    fn lin_ring_poly(&self, g: &Grind, r: usize, e: &RE) -> R<Poly> {
        let mut cx = self.ga_cx(g, Alg::CommRing(r));
        cx.char_ = None;
        cx.of_re(e).ok_or_else(|| crate::meta::Ex::error("maximum recursion depth has been reached"))
    }

    // `PropagateEq`.

    /// `processNewEq`.
    pub(in crate::elab) fn lin_new_eq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        if a == b {
            return Ok(());
        }
        let st = &g.g.linear;
        if let (Some(&s), Some(&t)) = (st.struct_of.get(&a), st.struct_of.get(&b))
            && s == t
        {
            let i = st.structs[s].i.clone();
            if let Some(r) = i.ring_id {
                return if i.ordered_add.is_some() { self.lin_new_ring_eq(g, s, r, a, b) } else { Ok(()) };
            }
            let (x, y) = (self.lin_reify(g, s, a)?, self.lin_reify(g, s, b)?);
            let p = LE::diff(&x, &y);
            if p.is_nil() {
                return Ok(());
            }
            if i.ordered_add.is_none() {
                return self.lin_assert_eq(g, s, Arc::new(LEq { p, h: LEqH::Core(a, b, x, y) }));
            }
            let q = p.neg();
            self.lin_assert(g, s, Ineq { p, strict: false, h: IneqH::OfEq(a, b, x.clone(), y.clone()) })?;
            return self.lin_assert(g, s, Ineq { p: q, strict: false, h: IneqH::OfEq(b, a, y, x) });
        }
        if let (Some(&n), Some(&m)) = (st.nat_struct_of.get(&a), st.nat_struct_of.get(&b))
            && n == m
        {
            let ns = st.nats[n].clone();
            let s = ns.struct_id;
            let (l, r) = (self.lin_of_nat(g, n, a)?.0, self.lin_of_nat(g, n, b)?.0);
            let (x, y) = (self.lin_reify(g, s, l)?, self.lin_reify(g, s, r)?);
            let p = LE::diff(&x, &y);
            if p.is_nil() {
                return Ok(());
            }
            if ns.ordered_add.is_none() {
                return self.lin_assert_eq(g, s, Arc::new(LEq { p, h: LEqH::CoreOfNat(a, b, n, x, y) }));
            }
            let q = p.neg();
            self.lin_assert(g, s, Ineq { p, strict: false, h: IneqH::OfEqOfNat(a, b, n, x.clone(), y.clone()) })?;
            return self.lin_assert(g, s, Ineq { p: q, strict: false, h: IneqH::OfEqOfNat(b, a, n, y, x) });
        }
        Ok(())
    }

    /// `processNewCommRingEq'`.
    fn lin_new_ring_eq(&mut self, g: &mut Grind, s: usize, r: usize, a: Expr, b: Expr) -> R<()> {
        let alg = Alg::CommRing(r);
        let Some(x) = self.ga_reify(g, alg, a, false)? else { return Ok(()) };
        let Some(y) = self.ga_reify(g, alg, b, false)? else { return Ok(()) };
        let gen_ = g.g.generation(a).max(g.g.generation(b));
        let p = self.lin_ring_poly(g, r, &RE::sub(&x, &y))?;
        let c = self.lin_cleanup(g, s, Arc::new(RingC { p, rel: Rel::Eq, h: RingH::Core(a, b, x, y) }))?;
        let l = self.lin_of_ring_poly(g, s, &c.p, gen_)?;
        let p = l.norm();
        if p.is_nil() {
            return Ok(());
        }
        let q = p.neg();
        self.lin_assert(g, s, Ineq { p, strict: false, h: IneqH::RingEq(c.clone(), l) })?;
        let c = Arc::new(RingC { p: c.p.mul_const(&-BigInt::one()), rel: Rel::Eq, h: RingH::Symm(c) });
        let l = self.lin_of_ring_poly(g, s, &c.p, gen_)?;
        self.lin_assert(g, s, Ineq { p: q, strict: false, h: IneqH::RingEq(c, l) })
    }

    /// `EqCnstr.assert`.
    fn lin_assert_eq(&mut self, g: &mut Grind, s: usize, mut c: Arc<LEq>) -> R<()> {
        // `applySubsts`.
        while let Some((a, x, c1)) = g.g.linear.structs[s].to_subst(&c.p) {
            let b = c1.p.coeff(x);
            let p = c.p.mul(&b).combine(&c1.p.mul(&-a));
            c = Arc::new(LEq { p, h: LEqH::Subst(x, c1, c) });
        }
        if c.p.is_nil() {
            return Ok(());
        }
        // `norm`.
        if g.g.linear.structs[s].i.no_nat_div.is_some() {
            let k = c.p.gcd_coeffs();
            if !k.is_one() {
                c = Arc::new(LEq { p: c.p.div(&k), h: LEqH::Coeff(k, c) });
            }
        }
        let Some((k, x)) = c.p.pick() else { return Ok(()) };
        if k.is_negative() {
            c = Arc::new(LEq { p: c.p.neg(), h: LEqH::Neg(c) });
        }
        let a = k.abs();
        let st = &g.g.linear.structs[s];
        if !st.case_splits
            && let [(k1, x1), (k2, x2)] = &c.p.0[..]
            && k1.abs().is_one()
            && *k1 == -k2
        {
            let (u, v) = (st.vars[*x1 as usize], st.vars[*x2 as usize]);
            if !g.g.eqv(u, v) {
                let c = if k1.is_negative() { Arc::new(LEq { p: c.p.neg(), h: LEqH::Neg(c.clone()) }) } else { c.clone() };
                self.lin_imp_eq(g, s, &c, u, v)?;
            }
        }
        let st = &mut g.g.linear.structs[s];
        st.elim_eqs[x as usize] = Some(c.clone());
        st.elim_stack.push(x);
        let ys = std::mem::take(&mut st.occurs[x as usize]);
        for y in std::iter::once(x).chain(ys) {
            self.lin_update_occs(g, s, &a, x, &c, y)?;
        }
        Ok(())
    }

    /// `updateOccsAt`.
    fn lin_update_occs(&mut self, g: &mut Grind, s: usize, a: &BigInt, x: Var, c: &Arc<LEq>, y: Var) -> R<()> {
        for lower in [true, false] {
            if self.lin_done(g, s) {
                return Ok(());
            }
            let st = &mut g.g.linear.structs[s];
            let cs = if lower { &mut st.lowers[y as usize] } else { &mut st.uppers[y as usize] };
            let (keep, todo): (Vec<_>, Vec<_>) = std::mem::take(cs).into_iter().partition(|d| d.p.coeff(x).is_zero());
            *cs = keep;
            for d in todo {
                let b = d.p.coeff(x);
                let p = d.p.mul(a).combine(&c.p.mul(&-b));
                self.lin_assert(g, s, Ineq { p, strict: d.strict, h: IneqH::Subst(c.clone(), d) })?;
                if self.lin_done(g, s) {
                    return Ok(());
                }
            }
        }
        if self.lin_done(g, s) {
            return Ok(());
        }
        let cs = &mut g.g.linear.structs[s].diseqs[y as usize];
        let (keep, todo): (Vec<_>, Vec<_>) = std::mem::take(cs).into_iter().partition(|d| d.p.coeff(x).is_zero());
        *cs = keep;
        for d in todo {
            let b = d.p.coeff(x);
            if let Some(d) = self.lin_diseq_subst(g, s, a, c, &b, &d) {
                self.lin_assert_diseq(g, s, d)?;
                if self.lin_done(g, s) {
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    /// `DiseqCnstr.applyEq?`.
    fn lin_diseq_subst(&self, g: &Grind, s: usize, a: &BigInt, c1: &Arc<LEq>, b: &BigInt, c2: &Arc<Diseq>) -> Option<Arc<Diseq>> {
        if int_mod(b, a).is_zero() {
            let k = int_div(&-b, a);
            let p = c1.p.mul(&k).combine(&c2.p);
            Some(Arc::new(Diseq { p, h: DiseqH::Subst1(k, c1.clone(), c2.clone()) }))
        } else if g.g.linear.structs[s].i.no_nat_div.is_some() {
            let p = c1.p.mul(b).combine(&c2.p.mul(&-a));
            Some(Arc::new(Diseq { p, h: DiseqH::Subst(-a, b.clone(), c1.clone(), c2.clone()) }))
        } else {
            None
        }
    }

    /// `DiseqCnstr.assert`.
    fn lin_assert_diseq(&mut self, g: &mut Grind, s: usize, mut c: Arc<Diseq>) -> R<()> {
        while let Some((b, x, c1)) = g.g.linear.structs[s].to_subst(&c.p) {
            let a = c1.p.coeff(x);
            match self.lin_diseq_subst(g, s, &a, &c1, &b, &c) {
                Some(d) => c = d,
                None => return Ok(()),
            }
        }
        let Some((_, x)) = c.p.0.first().cloned() else { return self.lin_conflict(g, s, Unsat::Diseq(c)) };
        let st = &mut g.g.linear.structs[s];
        st.update_occs(&c.p);
        if eval(&c.p.0, &st.assignment).is_some_and(|v| v.num.is_zero()) {
            st.assignment.truncate(x as usize);
        }
        st.diseqs[x as usize].push(c);
        Ok(())
    }

    /// `processNewDiseq`.
    pub(in crate::elab) fn lin_new_diseq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        let st = &g.g.linear;
        if let (Some(&s), Some(&t)) = (st.struct_of.get(&a), st.struct_of.get(&b))
            && s == t
        {
            let c = if let Some(r) = st.structs[s].i.ring_id {
                let alg = Alg::CommRing(r);
                let Some(x) = self.ga_reify(g, alg, a, false)? else { return Ok(()) };
                let Some(y) = self.ga_reify(g, alg, b, false)? else { return Ok(()) };
                let p = self.lin_ring_poly(g, r, &RE::sub(&x, &y))?;
                let c = self.lin_cleanup(g, s, Arc::new(RingC { p, rel: Rel::Ne, h: RingH::Core(a, b, x, y) }))?;
                let gen_ = g.g.generation(a).max(g.g.generation(b));
                let l = self.lin_of_ring_poly(g, s, &c.p, gen_)?;
                Diseq { p: l.norm(), h: DiseqH::Ring(c, l) }
            } else {
                let (x, y) = (self.lin_reify(g, s, a)?, self.lin_reify(g, s, b)?);
                Diseq { p: LE::diff(&x, &y), h: DiseqH::Core(a, b, x, y) }
            };
            return self.lin_assert_diseq(g, s, Arc::new(c));
        }
        if let (Some(&n), Some(&m)) = (st.nat_struct_of.get(&a), st.nat_struct_of.get(&b))
            && n == m
        {
            let ns = st.nats[n].clone();
            if ns.add_right_cancel.is_none() {
                return self.lin_norm_nat_diseq(g, n, a, b);
            }
            let s = ns.struct_id;
            let (l, r) = (self.lin_of_nat(g, n, a)?.0, self.lin_of_nat(g, n, b)?.0);
            let (x, y) = (self.lin_reify(g, s, l)?, self.lin_reify(g, s, r)?);
            let c = Diseq { p: LE::diff(&x, &y), h: DiseqH::CoreOfNat(a, b, n, x, y) };
            return self.lin_assert_diseq(g, s, Arc::new(c));
        }
        Ok(())
    }

    // `Search`.

    /// `resolveLowerUpperConflict`.
    fn lin_resolve(&mut self, g: &mut Grind, s: usize, c1: Arc<Ineq>, c2: Arc<Ineq>) -> R<()> {
        let p = c1.p.mul(&c2.p.lead().abs()).combine(&c2.p.mul(&c1.p.lead().abs()));
        let strict = c1.strict || c2.strict;
        self.lin_assert(g, s, Ineq { p, strict, h: IneqH::Combine(c1, c2) })
    }

    /// `DiseqCnstr.split`.
    fn lin_split(&mut self, g: &mut Grind, s: usize, search: &mut Search, c: Arc<Diseq>) -> R<Arc<Ineq>> {
        let fvar = match g.g.linear.structs[s].diseq_splits.get(&c.p) {
            Some(&x) => x,
            None => {
                let i = g.g.linear.structs[s].i.clone();
                let Some(lt) = i.lt_fn else { return err("`grind linarith` internal error, structure is not an ordered module") };
                let e = self.lin_poly(g, s, &c.p);
                let t = self.m.st().apps(lt, &[e, i.zero]);
                let name = self.m.n("h");
                let x = self.m.push_local(name, t, None, crate::expr::BI::Default, false);
                let x = self.m.fvar_id(x);
                let st = &mut g.g.linear.structs[s];
                search.cases.push(Case { c: c.clone(), fvar: x, saved: st.clone() });
                search.dec_vars.insert(x);
                st.case_splits = true;
                st.diseq_splits.insert(c.p.clone(), x);
                x
            }
        };
        Ok(Arc::new(Ineq { p: c.p.clone(), strict: true, h: IneqH::Dec(fvar) }))
    }

    /// `processVar`.
    fn lin_process_var(&mut self, g: &mut Grind, s: usize, search: &mut Search, x: Var) -> R<()> {
        let st = &g.g.linear.structs[s];
        let d = st.diseq_values(x);
        let v = match (st.best(x, true), st.best(x, false)) {
            (None, None) => avoiding(BigInt::zero(), 1, &d),
            (Some((l, _)), None) => avoiding(rat_ceil(&l) + 1, 1, &d),
            (None, Some((u, _))) => avoiding(rat_floor(&u) - 1, -1, &d),
            (Some((l, c1)), Some((u, c2))) => match l.cmp(&u) {
                Ordering::Greater => return self.lin_resolve(g, s, c1, c2),
                Ordering::Equal if c1.strict || c2.strict => return self.lin_resolve(g, s, c1, c2),
                Ordering::Equal => {
                    if let Some((_, c)) = d.iter().find(|t| t.0 == l)
                        && st.i.linear.is_some()
                        && st.i.lawful_lt.is_some()
                    {
                        // `resolveLowerDiseqConflict`.
                        let c = if c.p.lead().is_negative() { Arc::new(Diseq { p: c.p.neg(), h: DiseqH::Neg(c.clone()) }) } else { c.clone() };
                        let c2 = self.lin_split(g, s, search, c)?;
                        return self.lin_resolve(g, s, c1, c2);
                    }
                    l
                }
                Ordering::Less => between(&l, c1.strict, &u, c2.strict, &d),
            },
        };
        g.g.linear.structs[s].assignment.push(v);
        Ok(())
    }

    /// `resolveConflict`.
    fn lin_resolve_conflict(&mut self, g: &mut Grind, s: usize, search: &mut Search, h: Unsat) -> R<()> {
        let mut dec = lin_dec_vars(&h, &search.dec_vars);
        if dec.is_empty() {
            let h = self.lin_unsat_proof(g, s, &h)?;
            return self.gr_close(g, h);
        }
        let case = loop {
            let Some(c) = search.cases.pop() else { return err("`grind linarith` internal cases, cases stack is empty") };
            if dec.contains(&c.fvar) {
                break c;
            }
        };
        g.g.linear.structs[s] = case.saved;
        dec.remove(&case.fvar);
        let p = case.c.p.neg();
        let c = Ineq { p, strict: true, h: IneqH::OfDiseqSplit(case.c, case.fvar, h, dec.into_iter().collect()) };
        self.lin_assert(g, s, c)
    }

    /// `searchAssignment`.
    fn lin_search(&mut self, g: &mut Grind, s: usize) -> R<()> {
        let mut search = Search::default();
        loop {
            if !self.m.check_system() {
                return Err(self.m.limit_error("linarith"));
            }
            let st = &g.g.linear.structs[s];
            if st.vars.len() == st.assignment.len() {
                if !self.lin_done(g, s) {
                    self.lin_assign_elim(g, s);
                }
                break;
            }
            if g.g.inconsistent {
                break;
            }
            if let Some(h) = st.conflict.clone() {
                self.lin_resolve_conflict(g, s, &mut search, h)?;
            } else {
                let x = st.assignment.len() as Var;
                self.lin_process_var(g, s, &mut search, x)?;
            }
        }
        // `resetDecisionStack`.
        if !search.cases.is_empty() {
            let st = &mut g.g.linear.structs[s];
            let a = std::mem::take(&mut st.assignment);
            *st = search.cases.swap_remove(0).saved;
            st.assignment = a;
        }
        Ok(())
    }

    /// `assignElimVars`.
    fn lin_assign_elim(&mut self, g: &mut Grind, s: usize) {
        let st = &mut g.g.linear.structs[s];
        for &x in st.elim_stack.iter().rev() {
            let Some(c) = &st.elim_eqs[x as usize] else { continue };
            st.assignment[x as usize] = Rat::int(BigInt::zero());
            if let Some(v) = eval(&c.p.0, &st.assignment) {
                st.assignment[x as usize] = rat_div(&v.neg(), &c.p.coeff(x));
            }
        }
    }

    /// `Linear.check`.
    pub(in crate::elab) fn lin_check(&mut self, g: &mut Grind) -> R<Checked> {
        let mut progress = false;
        for s in 0..g.g.linear.structs.len() {
            let st = &g.g.linear.structs[s];
            if st.vars.len() != st.assignment.len() {
                let saved = self.m.lctx();
                let r = self.lin_search(g, s);
                self.m.set_lctx(saved);
                r?;
                progress = true;
            }
            if g.g.inconsistent {
                return Ok(Checked::Closed);
            }
        }
        Ok(Checked::progress(progress))
    }

    // `MBTC`.

    /// `toRatValue?`.
    fn lin_rat_value(&mut self, g: &Grind, a: Expr) -> Option<Rat> {
        if let Some(n) = self.sym_raw_nat(a) {
            return Some(Rat::int(n.into()));
        }
        let (f, x) = self.m.st_ref().app_args(a);
        let c = self.m.st_ref().const_name(f)?;
        let n = &g.n;
        match x.len() {
            2 if c == n.zero => Some(Rat::int(BigInt::zero())),
            2 if c == n.one => Some(Rat::int(BigInt::one())),
            3 if c == n.of_nat => self.lin_rat_value(g, x[1]),
            3 if c == n.neg => self.lin_rat_value(g, x[2]).map(|v| v.neg()),
            6 if c == n.hdiv => {
                let (p, q) = (self.lin_rat_value(g, x[4])?, self.lin_rat_value(g, x[5])?);
                Some(p.mul(&q.inv()))
            }
            _ => None,
        }
    }

    /// `hasTheoryVar`.
    pub(in crate::elab) fn lin_theory_var(&mut self, g: &Grind, e: Expr) -> bool {
        g.g.root_node(e).terms[Solver::Linear as usize].is_some() || self.lin_rat_value(g, e).is_some()
    }

    /// `eqAssignment`.
    pub(in crate::elab) fn lin_eq_assignment(&mut self, g: &Grind, a: Expr, b: Expr) -> bool {
        let st = &g.g.linear;
        let Some(&s) = st.struct_of.get(&a).or_else(|| st.struct_of.get(&b)) else { return false };
        let s = &st.structs[s];
        if s.i.linear.is_none() {
            return false;
        }
        let mut value = |me: &mut Self, e: Expr| match s.var_of.get(&e).and_then(|&x| s.assignment.get(x as usize)) {
            Some(v) => Some(v.clone()),
            None => me.lin_rat_value(g, e),
        };
        matches!((value(self, a), value(self, b)), (Some(x), Some(y)) if x == y)
    }

    // Terms the kernel computes with.

    pub(in crate::elab) fn lin_poly_term(&mut self, p: &LPoly) -> Expr {
        let mut r = self.mk_const_app("Lean.Grind.Linarith.Poly.nil", &[], &[]);
        for (k, x) in p.0.iter().rev() {
            let (k, x) = (self.ga_int(k), self.m.st().nat_lit((*x).into()));
            r = self.mk_const_app("Lean.Grind.Linarith.Poly.add", &[], &[k, x, r]);
        }
        r
    }
    pub(in crate::elab) fn lin_le_term(&mut self, e: &LE) -> Expr {
        let (c, args) = match e {
            LE::Zero => ("zero", vec![]),
            LE::Var(x) => ("var", vec![self.m.st().nat_lit((*x).into())]),
            LE::Add(a, b) => ("add", vec![self.lin_le_term(a), self.lin_le_term(b)]),
            LE::Sub(a, b) => ("sub", vec![self.lin_le_term(a), self.lin_le_term(b)]),
            LE::Neg(a) => ("neg", vec![self.lin_le_term(a)]),
            LE::NatMul(k, a) => ("natMul", vec![self.m.mk_nat_big(k.magnitude().clone()), self.lin_le_term(a)]),
            LE::IntMul(k, a) => ("intMul", vec![self.ga_int(k), self.lin_le_term(a)]),
        };
        self.mk_const_app(&format!("Lean.Grind.Linarith.Expr.{c}"), &[], &args)
    }

    /// The monomial `m` of the ring as a term.
    fn ga_mon_expr(&mut self, g: &mut Grind, a: Alg, m: &Mon) -> R<Expr> {
        self.ga_poly(g, a, &Poly::of_mon(m.clone()))
    }

    // `Propagate`.

    /// `propagateMul`: a product with zero or one in a semiring no solver works in.
    pub(in crate::elab) fn ga_mul_up(&mut self, g: &mut Grind, e: Expr, k: &[Expr]) -> R<()> {
        let ty = k[0];
        if ty != k[1] || ty != k[2] {
            return Ok(());
        }
        let known = ["Nat", "Int", "Rat", "BitVec", "UInt8", "UInt16", "UInt32", "Int64", "Int8", "Int16", "Int32"];
        if self.m.st_ref().head_const(ty).is_some_and(|c| known.contains(&self.m.st_ref().names.display(c).to_string().as_str())) {
            return Ok(());
        }
        let alg = match self.ga_classify(g, ty)? {
            None | Some(Alg::CommRing(_)) => return Ok(()),
            Some(a) => a,
        };
        let rec = g.arith.rec(alg);
        let (u, inst) = (rec.u, rec.semiring);
        let (a, b) = (k[4], k[5]);
        let (ra, rb) = (g.g.root(a), g.g.root(b));
        let value = |me: &mut Self, g: &Grind, x: Expr| {
            let x = me.gr_args(x, g.n.of_nat, 3)?;
            me.sym_raw_nat(x[1]).or_else(|| me.sym_nat_value(&g.sym, x[1]))
        };
        let (of, root, v, zero, one, other) = if let Some(v) = value(self, g, ra) {
            (a, ra, v, "zero_mul_congr", "one_mul_congr", b)
        } else if let Some(v) = value(self, g, rb) {
            (b, rb, v, "mul_zero_congr", "mul_one_congr", a)
        } else {
            return Ok(());
        };
        let (thm, to) = if v.is_zero() {
            (zero, root)
        } else if v.is_one() {
            (one, other)
        } else {
            return Ok(());
        };
        let h = self.gr_eq_proof(g, of, root)?;
        let h = self.mk_const_app(&format!("Lean.Grind.Semiring.{thm}"), &[u], &[ty, inst, a, b, h]);
        self.gr_push_eq(g, e, to, h);
        Ok(())
    }

    /// `propagateNatBinOp`: the bitwise operations of natural numbers whose values are known.
    pub(in crate::elab) fn ga_nat_bits_up(&mut self, g: &mut Grind, e: Expr, op: crate::name::Name, k: &[Expr]) -> R<()> {
        let nat = g.n.nat;
        if !self.m.st_ref().is_const_of(k[0], nat) || !self.m.st_ref().is_const_of(k[1], nat) {
            return Ok(());
        }
        let (a, b) = (k[4], k[5]);
        let (ra, rb) = (g.g.root(a), g.g.root(b));
        let (Some(x), Some(y)) = (self.sym_nat_value(&g.sym, ra), self.sym_nat_value(&g.sym, rb)) else { return Ok(()) };
        let n = &g.n;
        let shift = || u32::try_from(&y).ok().filter(|&s| s <= 1 << 24);
        let (v, thm) = if op == n.hand {
            (&x & &y, "and_congr")
        } else if op == n.hor {
            (&x | &y, "or_congr")
        } else if op == n.hxor {
            (&x ^ &y, "xor_congr")
        } else if op == n.hshl {
            let Some(s) = shift() else { return Err(crate::elab::lean_meta::unsupported("`grind` with a large shift")) };
            (&x << s, "shiftLeft_congr")
        } else {
            let Some(s) = shift() else { return Err(crate::elab::lean_meta::unsupported("`grind` with a large shift")) };
            (&x >> s, "shiftRight_congr")
        };
        let r = self.sym_mk_nat_lit(v);
        let r = self.gr_share(g, r)?;
        self.gr_internalize(g, r, 0, None)?;
        let (ha, hb) = (self.gr_eq_proof(g, a, ra)?, self.gr_eq_proof(g, b, rb)?);
        let rfl = self.gr_eager_true();
        let h = self.mk_const_app(&format!("Lean.Grind.Nat.{thm}"), &[], &[a, b, ra, rb, r, ha, hb, rfl]);
        self.gr_push_eq(g, e, r, h);
        Ok(())
    }
}

/// `collectDecVars`.
fn lin_dec_vars(h: &Unsat, dec: &BTreeSet<u32>) -> BTreeSet<u32> {
    let mut found = BTreeSet::new();
    let mut seen: FxHashSet<*const ()> = FxHashSet::default();
    enum N {
        I(Arc<Ineq>),
        D(Arc<Diseq>),
    }
    let of = |h: &Unsat| match h {
        Unsat::Diseq(c) => N::D(c.clone()),
        Unsat::Lt(c) => N::I(c.clone()),
    };
    let mut todo = vec![of(h)];
    while let Some(n) = todo.pop() {
        match n {
            N::I(c) => {
                if !seen.insert(Arc::as_ptr(&c).cast()) {
                    continue;
                }
                match &c.h {
                    IneqH::Combine(a, b) => todo.extend([N::I(a.clone()), N::I(b.clone())]),
                    IneqH::Dec(x) => {
                        found.insert(*x);
                    }
                    IneqH::OfDiseqSplit(_, _, _, xs) => found.extend(xs.iter().copied()),
                    IneqH::Subst(_, b) => todo.push(N::I(b.clone())),
                    _ => {}
                }
            }
            N::D(c) => {
                if !seen.insert(Arc::as_ptr(&c).cast()) {
                    continue;
                }
                match &c.h {
                    DiseqH::Neg(a) | DiseqH::Subst(_, _, _, a) | DiseqH::Subst1(_, _, a) => todo.push(N::D(a.clone())),
                    _ => {}
                }
            }
        }
    }
    found.retain(|x| dec.contains(x));
    found
}
