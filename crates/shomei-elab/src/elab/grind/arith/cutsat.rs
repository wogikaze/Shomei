//! Linear integer arithmetic (`Lean/Meta/Tactic/Grind/Arith/Cutsat`): what is known of the variables, how terms of the
//! integers and of the natural numbers are read, and what the congruence closure tells the solver.
#![forbid(unsafe_code)]
use super::alg::Alg;
use super::cutsat_poly::Var;
use super::poly::{Poly, RE};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::grind::{Grind, Solver};
use crate::elab::norm_num::result::Rat;
use crate::elab::simp_arith::{IExpr, IPoly};
use crate::expr::Expr;
use crate::level::LevelStore;
use crate::meta::{R, err};
use crate::term::Args;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::sync::Arc;

/// `EqCnstr`: `p = 0`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct EqC {
    pub p: IPoly,
    pub h: EqH,
}

/// `EqCnstrProof`.
#[derive(Clone, Debug)]
pub(in crate::elab) enum EqH {
    Core(Expr, Expr, IPoly, IPoly),
    /// Two terms, the theorem that carries their equality to the integers, and both sides there.
    CoreToInt(Expr, Expr, Expr, IExpr, IExpr),
    Defn(Expr, IExpr),
    DefnNat(Expr, Var, IExpr),
    Norm(Arc<EqC>),
    DivCoeffs(Arc<EqC>),
    Subst(Var, Arc<EqC>, Arc<EqC>),
    OfLeGe(Arc<LeC>, Arc<LeC>),
    OfZeroDvd(Arc<DvdC>),
    Reorder(Arc<EqC>),
    CommRing(Arc<EqC>, Arc<(RE, Poly)>),
    DefnCommRing(Expr, IExpr, IPoly, Arc<(RE, Poly)>, IPoly),
    DefnNatCommRing(Expr, Var, IExpr, IPoly, Arc<(RE, Poly)>, IPoly),
    Mul(Option<Expr>, Vec<(Expr, BigInt, Arc<EqC>)>),
    Div(BigInt, Option<Var>, Arc<EqC>),
    Mod(BigInt, Option<Var>, Arc<EqC>),
    Pow(BigInt, Option<Arc<EqC>>, u32, Option<Arc<EqC>>),
}

/// `DvdCnstr`: `d ∣ p`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct DvdC {
    pub d: BigInt,
    pub p: IPoly,
    pub h: DvdH,
}

/// `DvdCnstrProof`.
#[derive(Clone, Debug)]
pub(in crate::elab) enum DvdH {
    Core(Expr),
    CoreOfNat(Expr, Expr, IExpr),
    Norm(Arc<DvdC>),
    DivCoeffs(Arc<DvdC>),
    SolveCombine(Arc<DvdC>, Arc<DvdC>),
    SolveElim(Arc<DvdC>, Arc<DvdC>),
    Elim(Arc<DvdC>),
    OfEq(Var, Arc<EqC>),
    Subst(Var, Arc<EqC>, Arc<DvdC>),
    Cooper1(Arc<CooperSplit>),
    Cooper2(Arc<CooperSplit>),
    Reorder(Arc<DvdC>),
    CommRing(Arc<DvdC>, Arc<(RE, Poly)>),
}

/// `LeCnstr`: `p ≤ 0`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct LeC {
    pub p: IPoly,
    pub h: LeH,
}

/// `LeCnstrProof`.
#[derive(Clone, Debug)]
pub(in crate::elab) enum LeH {
    Core(Expr),
    CoreNeg(Expr, IPoly),
    CoreToInt(Expr, bool, Expr, IExpr, IExpr),
    OfNatNonneg(Expr),
    Bound(Expr),
    Dec(u32),
    Norm(Arc<LeC>),
    DivCoeffs(Arc<LeC>),
    Combine(Arc<LeC>, Arc<LeC>),
    CombineDivCoeffs(Arc<LeC>, Arc<LeC>, BigInt),
    Subst(Var, Arc<EqC>, Arc<LeC>),
    OfLeDiseq(Arc<LeC>, Arc<DiseqC>),
    OfDiseqSplit(Arc<DiseqC>, u32, Unsat, Vec<u32>),
    Cooper(Arc<CooperSplit>),
    DvdTight(Arc<DvdC>, Arc<LeC>),
    NegDvdTight(Arc<DvdC>, Arc<LeC>),
    Reorder(Arc<LeC>),
    CommRing(Arc<LeC>, Arc<(RE, Poly)>),
}

/// `DiseqCnstr`: `p ≠ 0`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct DiseqC {
    pub p: IPoly,
    pub h: DiseqH,
}

/// `DiseqCnstrProof`.
#[derive(Clone, Debug)]
pub(in crate::elab) enum DiseqH {
    Core0(Expr, Expr),
    Core(Expr, Expr, IPoly, IPoly),
    CoreToInt(Expr, Expr, Expr, IExpr, IExpr),
    Norm(Arc<DiseqC>),
    DivCoeffs(Arc<DiseqC>),
    Neg(Arc<DiseqC>),
    Subst(Var, Arc<EqC>, Arc<DiseqC>),
    Reorder(Arc<DiseqC>),
    CommRing(Arc<DiseqC>, Arc<(RE, Poly)>),
}

/// `CooperSplitPred`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct CooperPred {
    pub left: bool,
    pub c1: Arc<LeC>,
    pub c2: Arc<LeC>,
    pub c3: Option<Arc<DvdC>>,
}

/// `CooperSplit`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct CooperSplit {
    pub pred: Arc<CooperPred>,
    pub k: BigInt,
    pub h: CooperH,
}

/// `CooperSplitProof`.
#[derive(Clone, Debug)]
pub(in crate::elab) enum CooperH {
    Dec(u32),
    Last(Vec<(u32, Unsat)>, Vec<u32>),
}

/// `UnsatProof`.
#[derive(Clone, Debug)]
pub(in crate::elab) enum Unsat {
    Dvd(Arc<DvdC>),
    Le(Arc<LeC>),
    Eq(Arc<EqC>),
    Diseq(Arc<DiseqC>),
    Cooper(Arc<LeC>, Arc<LeC>, Arc<DvdC>),
}

/// The variables in one order, and where each term is among them.
pub(in crate::elab) type Order = (Arc<Vec<Expr>>, Arc<FxHashMap<Expr, Var>>);

/// `Cutsat.State`.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct CutsatState {
    pub vars: Arc<Vec<Expr>>,
    pub var_map: Arc<FxHashMap<Expr, Var>>,
    /// The orders `reorderVars` replaced, the oldest first.
    pub history: Vec<Order>,
    pub nat_to_int: FxHashMap<Expr, (Expr, Expr)>,
    pub nat_def: FxHashMap<Expr, Var>,
    pub dvds: Vec<Option<Arc<DvdC>>>,
    pub lowers: Vec<Vec<Arc<LeC>>>,
    pub uppers: Vec<Vec<Arc<LeC>>>,
    pub diseqs: Vec<Vec<Arc<DiseqC>>>,
    pub elim_eqs: Vec<Option<Arc<EqC>>>,
    /// The newest last (Lean's list has it first).
    pub elim_stack: Vec<Var>,
    pub occurs: Vec<BTreeSet<Var>>,
    pub assignment: Vec<Rat>,
    pub case_splits: bool,
    pub steps: u32,
    pub conflict: Option<Unsat>,
    pub diseq_splits: FxHashMap<IPoly, u32>,
    pub div_mod: FxHashSet<(Expr, BigInt)>,
    /// The newest first, as in Lean's lists.
    pub nonlinear: FxHashMap<Var, Vec<Var>>,
}

/// `SupportedTermKind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Add,
    Mul,
    Num,
    Div,
    Mod,
    Sub,
    Pow,
    NatAbs,
    ToNat,
    NatCast,
    Neg,
    FinVal,
    FinMk,
}

pub(super) const INT_ADD: [&str; 2] = ["instHAdd", "Int.instAdd"];
pub(super) const INT_SUB: [&str; 2] = ["instHSub", "Int.instSub"];
pub(super) const INT_MUL: [&str; 2] = ["instHMul", "Int.instMul"];
pub(super) const INT_DIV: [&str; 2] = ["instHDiv", "Int.instDiv"];
pub(super) const INT_MOD: [&str; 2] = ["instHMod", "Int.instMod"];
pub(super) const INT_POW: [&str; 3] = ["instHPow", "instPowNat", "Int.instNatPow"];
const NAT_ADD: [&str; 2] = ["instHAdd", "instAddNat"];
const NAT_SUB: [&str; 2] = ["instHSub", "instSubNat"];
const NAT_MUL: [&str; 2] = ["instHMul", "instMulNat"];
const NAT_DIV: [&str; 2] = ["instHDiv", "Nat.instDiv"];
const NAT_MOD: [&str; 2] = ["instHMod", "Nat.instMod"];
const NAT_POW: [&str; 3] = ["instHPow", "instPowNat", "instNatPowNat"];

/// The machine integers, how many bits they have, and whether they are signed.
const MACHINE: [(&str, u32, bool); 8] = [
    ("UInt8", 8, false),
    ("UInt16", 16, false),
    ("UInt32", 32, false),
    ("UInt64", 64, false),
    ("Int8", 8, true),
    ("Int16", 16, true),
    ("Int32", 32, true),
    ("Int64", 64, true),
];

const Z: crate::level::Level = LevelStore::ZERO;

impl CutsatState {
    pub fn var(&self, e: Expr) -> Option<Var> {
        self.var_map.get(&e).copied()
    }
    /// `hasAssignment`.
    pub fn has_assignment(&self) -> bool {
        self.vars.len() == self.assignment.len()
    }
    /// `resetAssignmentFrom`.
    pub fn reset_from(&mut self, x: Var) {
        self.assignment.truncate(x as usize);
    }
    /// `Poly.updateOccs`.
    pub fn update_occs(&mut self, p: &IPoly) {
        if let Some(((_, y), rest)) = p.mons.split_first() {
            for (_, x) in rest {
                self.occurs[*x as usize].insert(*y);
            }
        }
    }
    /// `isVarEqConst?`.
    pub fn var_const(&self, y: Var) -> Option<(BigInt, Arc<EqC>)> {
        let c = self.elim_eqs[y as usize].as_ref()?;
        let [(k, _)] = &c.p.mons[..] else { return None };
        if !crate::elab::simp_arith::emod(&c.p.k, k).is_zero() {
            return None;
        }
        Some((crate::elab::simp_arith::ediv(&-&c.p.k, k), c.clone()))
    }
    /// `isExprEqConst?`.
    pub fn expr_const(&self, e: Expr) -> Option<(BigInt, Arc<EqC>)> {
        self.var_const(self.var(e)?)
    }
}

impl<C: Core> Elab<C> {
    // Reading terms.

    /// `Int.Internal.Linear.thm args`.
    pub(super) fn cut_thm(&mut self, thm: &str, args: &[Expr]) -> Expr {
        self.mk_const_app(&format!("Int.Internal.Linear.{thm}"), &[], args)
    }

    /// Whether `i` is the instance spelled by `chain`, each part the last argument of the one before (`Structural`).
    pub(in crate::elab) fn cut_inst(&mut self, mut i: Expr, chain: &[&str]) -> bool {
        let n = chain.len();
        for (j, c) in chain.iter().enumerate() {
            let c = self.m.n(c);
            let (f, a) = self.m.st_ref().app_args(i);
            if self.m.st_ref().const_name(f) != Some(c) || a.is_empty() != (j + 1 == n) {
                return false;
            }
            if let Some(&l) = a.last() {
                i = l;
            }
        }
        true
    }

    /// The operands of `e`, the operation `op` at the instance `chain`.
    pub(super) fn cut_bin(&mut self, e: Expr, op: crate::name::Name, chain: &[&str]) -> Option<(Expr, Expr)> {
        let a = self.gr_args(e, op, 6)?;
        self.cut_inst(a[3], chain).then(|| (a[4], a[5]))
    }

    /// `getNatValue?`.
    pub(super) fn cut_nat(&mut self, g: &Grind, e: Expr) -> Option<BigUint> {
        if let Some(n) = self.sym_raw_nat(e) {
            return Some(n);
        }
        let a = self.gr_args(e, g.n.of_nat, 3)?;
        if !self.m.st_ref().is_const_of(a[0], g.n.nat) { None } else { self.sym_raw_nat(a[1]) }
    }

    /// `getIntValue?`.
    pub(super) fn cut_int(&mut self, g: &Grind, e: Expr) -> Option<BigInt> {
        let of = |me: &mut Self, e: Expr| {
            let a = me.gr_args(e, g.n.of_nat, 3)?;
            if !me.m.st_ref().is_const_of(a[0], g.n.int) { None } else { me.sym_raw_nat(a[1]).map(BigInt::from) }
        };
        if let Some(k) = of(self, e) {
            return Some(k);
        }
        let a = self.gr_args(e, g.n.neg, 3)?;
        of(self, a[2]).map(|k| -k)
    }

    /// The natural number cast to the integers by `e`, `NatCast.natCast _ instNatCastInt a`.
    pub(super) fn cut_cast(&self, g: &Grind, e: Expr) -> Option<Expr> {
        let a = self.gr_args(e, g.n.nat_cast, 3)?;
        self.m.st_ref().is_const_of(a[1], g.n.inst_nat_cast_int).then(|| a[2])
    }
    /// `mkIntNatCast`.
    fn cut_mk_cast(&mut self, a: Expr) -> Expr {
        let int = self.lin_int_ty();
        let i = self.mk_const_app("instNatCastInt", &[], &[]);
        self.mk_const_app("NatCast.natCast", &[Z], &[int, i, a])
    }
    /// `mkIntDiv`.
    pub(super) fn cut_mk_div(&mut self, a: Expr, b: Expr) -> Expr {
        self.mk_int_op("HDiv.hDiv", "instHDiv", "Int.instDiv", a, b)
    }
    /// `mkIntMod`.
    pub(super) fn cut_mk_mod(&mut self, a: Expr, b: Expr) -> Expr {
        self.mk_int_op("HMod.hMod", "instHMod", "Int.instMod", a, b)
    }
    /// `mkIntPowNat`.
    fn cut_mk_pow(&mut self, a: Expr, k: Expr) -> Expr {
        let (int, nat) = (self.lin_int_ty(), self.mk_const_app("Nat", &[], &[]));
        let i = self.mk_const_app("Int.instNatPow", &[], &[]);
        let i = self.mk_const_app("instPowNat", &[Z], &[int, i]);
        let i = self.mk_const_app("instHPow", &[Z, Z], &[int, nat, i]);
        self.mk_const_app("HPow.hPow", &[Z, Z, Z], &[int, nat, int, i, a, k])
    }

    // `Var`.

    /// `isNonlinearTerm`, as variables are watched by it.
    fn cut_nonlinear_var(&mut self, g: &Grind, e: Expr) -> bool {
        let n = g.n;
        if self.cut_bin(e, n.hmul, &INT_MUL).is_some() {
            return true;
        }
        if let Some((_, b)) = self.cut_bin(e, n.hdiv, &INT_DIV).or_else(|| self.cut_bin(e, n.hmod, &INT_MOD)) {
            return self.cut_int(g, b).is_none();
        }
        match self.cut_bin(e, n.hpow, &INT_POW) {
            Some((a, b)) => self.cut_int(g, a).is_none() || self.cut_int(g, b).is_none(),
            None => false,
        }
    }

    /// `registerNonlinearOcc`.
    fn cut_register_occ(&mut self, g: &mut Grind, arg: Expr, x: Var) -> R<()> {
        let y = self.cut_var(g, arg)?;
        if g.g.cutsat.elim_eqs[y as usize].is_some() && self.cut_propagate_nonlinear(g, y, x)? {
            return Ok(());
        }
        let occs = g.g.cutsat.nonlinear.entry(y).or_default();
        if !occs.contains(&x) {
            occs.insert(0, x);
        }
        Ok(())
    }
    fn cut_register_factors(&mut self, g: &mut Grind, e: Expr, x: Var) -> R<()> {
        match self.cut_bin(e, g.n.hmul, &INT_MUL) {
            Some((a, b)) => {
                self.cut_register_factors(g, a, x)?;
                self.cut_register_factors(g, b, x)
            }
            None => self.cut_register_occ(g, e, x),
        }
    }
    /// `registerNonlinearOccsAt`.
    fn cut_register_occs(&mut self, g: &mut Grind, e: Expr, x: Var) -> R<()> {
        let n = g.n;
        if let Some(a) = self.gr_args(e, n.hmul, 6) {
            self.cut_register_factors(g, a[4], x)?;
            return self.cut_register_factors(g, a[5], x);
        }
        if let Some(a) = self.gr_args(e, n.hdiv, 6).or_else(|| self.gr_args(e, n.hmod, 6)) {
            return self.cut_register_occ(g, a[5], x);
        }
        if let Some(a) = self.gr_args(e, n.hpow, 6) {
            let (a, b) = (a[4], a[5]);
            if self.cut_int(g, a).is_none() {
                self.cut_register_occ(g, a, x)?;
            }
            if self.cut_int(g, b).is_none() && self.cut_nat(g, b).is_none() {
                let (b2, _) = self.cut_nat_var(g, b)?;
                let gen_ = g.g.generation(b);
                self.gr_internalize(g, b2, gen_, None)?;
                self.cut_register_occ(g, b2, x)?;
            }
        }
        Ok(())
    }

    /// `mkVar`.
    pub(super) fn cut_var(&mut self, g: &mut Grind, e: Expr) -> R<Var> {
        let s = &mut g.g.cutsat;
        if let Some(x) = s.var(e) {
            return Ok(x);
        }
        let x = s.vars.len() as Var;
        Arc::make_mut(&mut s.vars).push(e);
        Arc::make_mut(&mut s.var_map).insert(e, x);
        s.dvds.push(None);
        s.lowers.push(vec![]);
        s.uppers.push(vec![]);
        s.diseqs.push(vec![]);
        s.occurs.push(BTreeSet::new());
        s.elim_eqs.push(None);
        self.gr_mark_term(g, Solver::Cutsat, e)?;
        self.cut_assert_cast(g, e, x)?;
        self.cut_assert_nonneg(g, e, x)?;
        if self.cut_nonlinear_var(g, e) {
            self.cut_register_occs(g, e, x)?;
        }
        Ok(x)
    }

    /// `addMonomial`: the monomial of `e`, or a numeral.
    fn cut_monomial(&mut self, g: &mut Grind, e: Expr, p: &IPoly) -> R<IPoly> {
        if let Some((a, b)) = self.cut_bin(e, g.n.hmul, &INT_MUL)
            && let Some(k) = self.cut_int(g, a)
        {
            let x = self.cut_var(g, b)?;
            return Ok(IPoly::cons(k, x, p));
        }
        if p.is_num()
            && p.k.is_zero()
            && let Some(k) = self.cut_int(g, e)
        {
            return Ok(IPoly::num(k));
        }
        let x = self.cut_var(g, e)?;
        Ok(IPoly::cons(BigInt::one(), x, p))
    }
    /// `toPoly`.
    pub(super) fn cut_poly(&mut self, g: &mut Grind, mut e: Expr) -> R<IPoly> {
        let mut p = IPoly::num(BigInt::zero());
        while let Some((a, b)) = self.cut_bin(e, g.n.hadd, &INT_ADD) {
            p = self.cut_monomial(g, b, &p)?;
            e = a;
        }
        self.cut_monomial(g, e, &p)
    }

    // `Norm`.

    /// `toLinearExpr`.
    pub(super) fn cut_expr(&mut self, g: &mut Grind, e: Expr, gen_: u32) -> R<IExpr> {
        let n = g.n;
        let b = |e: IExpr| Box::new(e);
        if self.gr_args(e, n.of_nat, 3).is_some() {
            if let Some(k) = self.cut_int(g, e) {
                return Ok(IExpr::Num(k));
            }
        } else if let Some(a) = self.gr_args(e, n.neg, 3) {
            if self.cut_inst(a[1], &["Int.instNegInt"]) {
                return Ok(IExpr::Neg(b(self.cut_expr(g, a[2], 0)?)));
            }
        } else if let Some((x, y)) = self.cut_bin(e, n.hadd, &INT_ADD) {
            return Ok(IExpr::Add(b(self.cut_expr(g, x, 0)?), b(self.cut_expr(g, y, 0)?)));
        } else if let Some((x, y)) = self.cut_bin(e, n.hsub, &INT_SUB) {
            return Ok(IExpr::Sub(b(self.cut_expr(g, x, 0)?), b(self.cut_expr(g, y, 0)?)));
        } else if let Some((x, y)) = self.cut_bin(e, n.hmul, &INT_MUL) {
            if let Some(k) = self.cut_int(g, x) {
                return Ok(IExpr::MulL(k, b(self.cut_expr(g, y, 0)?)));
            }
            if let Some(k) = self.cut_int(g, y) {
                return Ok(IExpr::MulR(b(self.cut_expr(g, x, 0)?), k));
            }
        }
        let e = self.gr_share(g, e)?;
        if !g.g.has(e) {
            self.gr_internalize(g, e, gen_, None)?;
        }
        Ok(IExpr::Var(self.cut_var(g, e)?))
    }

    // `CommRing`.

    /// `Poly.normCommRing?`: `p` as the ring solver writes it, when that is something else.
    pub(super) fn cut_norm_ring(&mut self, g: &mut Grind, p: &IPoly) -> R<Option<(Arc<(RE, Poly)>, IPoly)>> {
        let n = g.n;
        let vars = g.g.cutsat.vars.clone();
        let nonlinear = p.mons.iter().any(|(_, x)| {
            let st = self.m.st_ref();
            st.const_name(st.app_fn(vars[*x as usize])).is_some_and(|c| c == n.hmul || c == n.hpow)
        });
        if !nonlinear {
            return Ok(None);
        }
        let int = self.lin_int_ty();
        let int = self.gr_share(g, int)?;
        let Some(alg @ Alg::CommRing(_)) = self.ga_classify(g, int)? else { return Ok(None) };
        let e = self.ipoly_denote(&vars, p);
        let e = self.ga_canon(g, e)?;
        let gen_ = p.mons.iter().map(|(_, x)| g.g.generation(vars[*x as usize])).max().unwrap_or(0);
        let Some(re) = self.ga_reify(g, alg, e, true)? else { return Ok(None) };
        let Some(rp) = self.ga_cx(g, alg).of_re(&re) else { return Ok(None) };
        let e = self.ga_poly(g, alg, &rp)?;
        let e = self.gr_preprocess_light(g, e)?;
        let parent = self.ga_module_parent(g);
        self.gr_internalize(g, e, gen_, Some(parent))?;
        let q = self.cut_poly(g, e)?;
        Ok((*p != q).then(|| (Arc::new((re, rp)), q)))
    }

    // `Nat`.

    /// `mkNatVar`.
    pub(super) fn cut_nat_var(&mut self, g: &mut Grind, e: Expr) -> R<(Expr, Expr)> {
        if let Some(&p) = g.g.cutsat.nat_to_int.get(&e) {
            return Ok(p);
        }
        let c = self.cut_mk_cast(e);
        let c = self.gr_share(g, c)?;
        let one = self.m.st().lv.one();
        let int = self.lin_int_ty();
        let h = self.mk_const_app("Eq.refl", &[one], &[int, c]);
        g.g.cutsat.nat_to_int.insert(e, (c, h));
        let gen_ = g.g.generation(e);
        self.gr_internalize(g, c, gen_, None)?;
        self.gr_mark_term(g, Solver::Cutsat, e)?;
        Ok((c, h))
    }

    /// `natImage`.
    fn cut_nat_image(&mut self, g: &mut Grind, e: Expr, i: Expr) -> R<Expr> {
        let i = self.gr_share(g, i)?;
        let gen_ = g.g.generation(e);
        self.gr_internalize(g, i, gen_, None)?;
        Ok(i)
    }

    /// `natToInt'`.
    fn cut_nat_to_int_go(&mut self, g: &mut Grind, e: Expr) -> R<(Expr, Expr)> {
        let n = g.n;
        for (op, chain, thm) in [
            (n.hadd, NAT_ADD, "add_congr"),
            (n.hmul, NAT_MUL, "mul_congr"),
            (n.hdiv, NAT_DIV, "div_congr"),
            (n.hmod, NAT_MOD, "mod_congr"),
        ] {
            let Some((a, b)) = self.cut_bin(e, op, &chain) else { continue };
            let (a2, h1) = self.cut_nat_to_int_go(g, a)?;
            let (b2, h2) = self.cut_nat_to_int_go(g, b)?;
            let h = self.mk_const_app(&format!("Nat.ToInt.{thm}"), &[], &[a, b, a2, b2, h1, h2]);
            let r = if op == n.hadd {
                self.mk_int_add(a2, b2)
            } else if op == n.hmul {
                self.mk_int_mul(a2, b2)
            } else {
                let r = if op == n.hdiv { self.cut_mk_div(a2, b2) } else { self.cut_mk_mod(a2, b2) };
                self.cut_nat_image(g, e, r)?
            };
            return Ok((r, h));
        }
        if self.gr_args(e, n.of_nat, 3).is_some()
            && let Some(k) = self.cut_nat(g, e)
        {
            // `natCast_ofNat` is of the raw literal.
            let raw = self.m.mk_nat_big(k.clone());
            let h = self.mk_const_app("Nat.ToInt.natCast_ofNat", &[], &[raw]);
            return Ok((self.mk_int_lit(&k.into()), h));
        }
        if let Some((a, k)) = self.cut_bin(e, n.hpow, &NAT_POW) {
            let (a2, h) = self.cut_nat_to_int_go(g, a)?;
            let h = self.mk_const_app("Nat.ToInt.pow_congr", &[], &[a, k, a2, h]);
            let r = self.cut_mk_pow(a2, k);
            return Ok((self.cut_nat_image(g, e, r)?, h));
        }
        if let Some(a) = self.gr_args(e, n.fin_val, 2) {
            let done = g.g.cutsat.nat_to_int.contains_key(&e);
            let r = self.cut_nat_var(g, e)?;
            if !done {
                let h = self.mk_const_app("Fin.isLt", &[], &[a[0], a[1]]);
                self.ga_push_fact(g, h)?;
            }
            return Ok(r);
        }
        self.cut_nat_var(g, e)
    }

    /// `natToInt`: for `a : Nat`, a term `a'` of the integers and a proof of `NatCast.natCast a = a'`.
    pub(in crate::elab) fn cutsat_nat_to_int(&mut self, g: &mut Grind, a: Expr) -> R<(Expr, Expr)> {
        let (b, h) = self.cut_nat_to_int_go(g, a)?;
        Ok((self.gr_share(g, b)?, h))
    }
    /// `natToIntExt`.
    fn cut_nat_to_int_ext(&mut self, g: &mut Grind, a: Expr) -> R<(Expr, Expr)> {
        match g.g.cutsat.nat_to_int.get(&a) {
            Some(&p) => Ok(p),
            None => self.cutsat_nat_to_int(g, a),
        }
    }

    /// `assertNatCast`.
    fn cut_assert_cast(&mut self, g: &mut Grind, e: Expr, x: Var) -> R<()> {
        let Some(a) = self.cut_cast(g, e) else { return Ok(()) };
        let f = self.m.st_ref().app_fn(a);
        if self.m.st_ref().is_const_of(f, g.n.of_nat) || g.g.cutsat.nat_def.contains_key(&a) {
            return Ok(());
        }
        self.cut_nat_var(g, a)?;
        self.cut_assert_le(g, LeC { p: IPoly::var(x).mul(&BigInt::from(-1)), h: LeH::OfNatNonneg(a) })
    }

    /// `mkNonnegThm?`.
    fn cut_nonneg(&mut self, g: &Grind, e: Expr) -> Option<Expr> {
        let n = g.n;
        if self.gr_args(e, n.of_nat, 3).is_some() {
            if self.cut_int(g, e)?.is_negative() {
                return None;
            }
            let t = self.gr_eager_true();
            return Some(self.mk_const_app("Int.Nonneg.num", &[], &[e, t]));
        }
        for (op, chain, thm, both) in
            [(n.hadd, INT_ADD, "add", true), (n.hmul, INT_MUL, "mul", true), (n.hdiv, INT_DIV, "div", true), (n.hmod, INT_MOD, "mod", false)]
        {
            if let Some((a, b)) = self.cut_bin(e, op, &chain) {
                let mut args = vec![a, b, self.cut_nonneg(g, a)?];
                if both {
                    args.push(self.cut_nonneg(g, b)?);
                }
                return Some(self.mk_const_app(&format!("Int.Nonneg.{thm}"), &[], &args));
            }
        }
        if let Some((a, k)) = self.cut_bin(e, n.hpow, &INT_POW) {
            let h = self.cut_nonneg(g, a)?;
            return Some(self.mk_const_app("Int.Nonneg.pow", &[], &[a, k, h]));
        }
        let a = self.cut_cast(g, e)?;
        Some(self.mk_const_app("Int.Nonneg.natCast", &[], &[a]))
    }
    /// `assertNonneg`.
    fn cut_assert_nonneg(&mut self, g: &mut Grind, e: Expr, x: Var) -> R<()> {
        let f = self.m.st_ref().app_fn(e);
        if self.m.st_ref().const_name(f).is_some_and(|c| c == g.n.nat_cast || c == g.n.of_nat) {
            return Ok(());
        }
        let Some(h) = self.cut_nonneg(g, e) else { return Ok(()) };
        let h = self.mk_const_app("Int.Nonneg.toPoly", &[], &[e, h]);
        self.cut_assert_le(g, LeC { p: IPoly::var(x).mul(&BigInt::from(-1)), h: LeH::Bound(h) })
    }

    // Internalization.

    /// `isSupportedType`: the types cutsat works in, whatever the configuration.
    pub(in crate::elab) fn cutsat_type(&mut self, g: &mut Grind, ty: Expr) -> R<bool> {
        let (f, a) = self.m.st_ref().app_args(ty);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(false) };
        if a.len() == 1 {
            return Ok(c == g.n.fin || c == g.n.bitvec);
        }
        let names = ["UInt8", "UInt16", "UInt32", "UInt64", "USize", "Int8", "Int16", "Int32", "Int64", "ISize"];
        Ok(a.is_empty() && (c == g.n.nat || c == g.n.int || names.contains(&self.m.st_ref().names.display(c).to_string().as_str())))
    }

    /// `getKindAndType?`.
    fn cut_kind(&mut self, g: &Grind, e: Expr) -> Option<(Kind, Expr)> {
        let n = g.n;
        let (f, a) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        let nat = |me: &mut Self| me.mk_const_app("Nat", &[], &[]);
        let k = match a.len() {
            6 => match c {
                c if c == n.hadd => Kind::Add,
                c if c == n.hsub => Kind::Sub,
                c if c == n.hmul => Kind::Mul,
                c if c == n.hdiv => Kind::Div,
                c if c == n.hmod => Kind::Mod,
                c if c == n.hpow => Kind::Pow,
                _ => return None,
            },
            3 if c == n.of_nat => Kind::Num,
            3 if c == n.neg => {
                if self.gr_args(a[2], n.of_nat, 3).is_some() { Kind::Num } else { Kind::Neg }
            }
            3 if c == n.nat_cast => Kind::NatCast,
            1 if c == n.int_nat_abs => return Some((Kind::NatAbs, nat(self))),
            1 if c == n.int_to_nat => return Some((Kind::ToNat, nat(self))),
            2 if c == n.fin_val => return Some((Kind::FinVal, nat(self))),
            2 | 3 => {
                let w = if a.len() == 3 && c == self.m.n("Fin.mk") {
                    a[0]
                } else if a.len() == 2 && c == self.m.n("Fin.succ") {
                    let one = self.sym_mk_nat_lit(BigUint::one());
                    self.sym_mk_nat_add(a[0], one)
                } else {
                    return None;
                };
                return Some((Kind::FinMk, self.mk_const_app("Fin", &[], &[w])));
            }
            _ => return None,
        };
        Some((k, a[0]))
    }

    /// `isForbiddenParent`.
    fn cut_forbidden_parent(&self, g: &Grind, parent: Option<Expr>, k: Kind) -> bool {
        let n = &g.n;
        let st = self.m.st_ref();
        let Some(c) = parent.and_then(|p| st.const_name(st.app_fn(p))) else { return false };
        if c == n.nat_cast {
            return true;
        }
        match k {
            Kind::Add | Kind::Mul | Kind::Num if c == n.hadd || c == n.le || c == n.dvd => true,
            Kind::Mul => c == n.hmul,
            Kind::Num => c == n.hmul || c == n.hpow,
            _ => false,
        }
    }

    /// `internalizeInt`: a variable for `e`, and what it is.
    fn cut_internalize_int(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        if g.g.cutsat.var(e).is_some() {
            return Ok(());
        }
        let p = self.cut_poly(g, e)?;
        let x = self.cut_var(g, e)?;
        if p == IPoly::var(x) {
            return Ok(());
        }
        let l = self.cut_expr(g, e, 0)?;
        let neg = BigInt::from(-1);
        let c = match self.cut_norm_ring(g, &p)? {
            Some((r, q)) => EqC { p: IPoly::cons(neg, x, &q), h: EqH::DefnCommRing(e, l, p, r, q) },
            None => EqC { p: IPoly::cons(neg, x, &p), h: EqH::Defn(e, l) },
        };
        self.cut_assert_eq(g, c)
    }

    /// `expandDivMod`.
    fn cut_expand_div_mod(&mut self, g: &mut Grind, a: Expr, b: BigInt) -> R<()> {
        if !g.g.cutsat.div_mod.insert((a, b.clone())) {
            return Ok(());
        }
        let lit = self.mk_int_lit(&b);
        let lit = self.gr_share(g, lit)?;
        if b.magnitude() <= &BigUint::one() {
            let gen_ = g.g.generation(a);
            let mut intern = |me: &mut Self, e: Expr| -> R<Expr> {
                let e = me.gr_share(g, e)?;
                me.gr_internalize(g, e, gen_, None)?;
                Ok(e)
            };
            intern(self, lit)?;
            let div = self.cut_mk_div(a, lit);
            let div = intern(self, div)?;
            let md = self.cut_mk_mod(a, lit);
            let md = intern(self, md)?;
            let (md2, hm, div2, hd) = if b.is_zero() {
                (a, "emod_zero", lit, "ediv_zero")
            } else {
                let zero = self.mk_int_lit(&BigInt::zero());
                let zero = intern(self, zero)?;
                if b.is_one() {
                    (zero, "emod_one", a, "ediv_one")
                } else {
                    let neg = self.mk_int_neg(a);
                    (zero, "emod_minus_one", intern(self, neg)?, "ediv_minus_one")
                }
            };
            let hm = self.mk_const_app(&format!("Int.{hm}"), &[], &[a]);
            self.gr_push_eq(g, md, md2, hm);
            let hd = self.mk_const_app(&format!("Int.{hd}"), &[], &[a]);
            self.gr_push_eq(g, div, div2, hd);
            return Ok(());
        }
        let t = self.gr_eager_true();
        let h = self.cut_thm("ediv_emod", &[a, lit]);
        self.ga_push_fact(g, h)?;
        let h = self.cut_thm("emod_nonneg", &[a, lit, t]);
        self.ga_push_fact(g, h)?;
        let n = self.mk_int_lit(&(BigInt::one() - b.abs()));
        let h = self.cut_thm("emod_le", &[a, lit, n, t]);
        self.ga_push_fact(g, h)
    }

    /// `internalizeIntTerm`.
    fn cut_internalize_int_term(&mut self, g: &mut Grind, e: Expr, parent: Option<Expr>, k: Kind) -> R<()> {
        if self.cut_forbidden_parent(g, parent, k) {
            return Ok(());
        }
        let (op, chain) = match k {
            Kind::Div => (g.n.hdiv, INT_DIV),
            Kind::Mod => (g.n.hmod, INT_MOD),
            _ => return self.cut_internalize_int(g, e),
        };
        let Some((a, b)) = self.cut_bin(e, op, &chain) else { return Ok(()) };
        match self.cut_int(g, b) {
            Some(b) => self.cut_expand_div_mod(g, a, b),
            None => self.cut_var(g, e).map(drop),
        }
    }

    /// `internalizeNatTerm`.
    fn cut_internalize_nat_term(&mut self, g: &mut Grind, e: Expr, parent: Option<Expr>, k: Kind) -> R<()> {
        if g.g.cutsat.nat_to_int.contains_key(&e) {
            return Ok(());
        }
        let h = match k {
            Kind::Sub => match self.cut_bin(e, g.n.hsub, &NAT_SUB) {
                Some((a, b)) => {
                    self.cut_nat_var(g, a)?;
                    self.cut_nat_var(g, b)?;
                    Some(self.cut_thm("natCast_sub", &[a, b]))
                }
                None => None,
            },
            Kind::NatAbs | Kind::ToNat => {
                let a = self.m.st_ref().app_args(e).1[0];
                Some(self.mk_const_app(if k == Kind::ToNat { "Nat.ToInt.ofNat_toNat" } else { "Lean.Omega.Int.ofNat_natAbs" }, &[], &[a]))
            }
            _ => None,
        };
        if let Some(h) = h {
            self.ga_push_fact(g, h)?;
        }
        if self.cut_forbidden_parent(g, parent, k) || g.g.cutsat.nat_to_int.contains_key(&e) {
            return Ok(());
        }
        let (i, h) = self.cutsat_nat_to_int(g, e)?;
        g.g.cutsat.nat_to_int.insert(e, (i, h));
        self.gr_mark_term(g, Solver::Cutsat, e)?;
        if self.gr_args(i, g.n.nat_cast, 3).is_some_and(|a| a[2] == e) {
            return Ok(());
        }
        let l = self.cut_expr(g, i, 0)?;
        let p = l.norm();
        let c = self.cut_mk_cast(e);
        let c = self.gr_share(g, c)?;
        let gen_ = g.g.generation(e);
        self.gr_internalize(g, c, gen_, None)?;
        let x = self.cut_var(g, c)?;
        g.g.cutsat.nat_def.insert(e, x);
        let neg = BigInt::from(-1);
        let c = match self.cut_norm_ring(g, &p)? {
            Some((r, q)) => EqC { p: IPoly::cons(neg, x, &q), h: EqH::DefnNatCommRing(h, x, l, p, r, q) },
            None => EqC { p: IPoly::cons(neg, x, &p), h: EqH::DefnNat(h, x, l) },
        };
        self.cut_assert_eq(g, c)
    }

    /// The machine integer type `ty`.
    fn cut_machine(&self, ty: Expr) -> Option<(&'static str, u32, bool)> {
        let c = self.m.st_ref().const_name(ty)?;
        let c = self.m.st_ref().names.display(c).to_string();
        MACHINE.into_iter().find(|t| t.0 == c)
    }

    /// `embeddingArg?`.
    fn cut_embedded(&self, g: &Grind, e: Expr) -> Option<Expr> {
        let (f, a) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        match a.len() {
            2 if c == g.n.fin_val || c == g.n.bitvec_to_nat || c == g.n.bitvec_to_int => Some(a[1]),
            1 => {
                let s = self.m.st_ref().names.display(c).to_string();
                let t = s.strip_suffix(".toBitVec")?;
                (t == "USize" || t == "ISize" || MACHINE.iter().any(|m| m.0 == t)).then(|| a[0])
            }
            _ => None,
        }
    }

    /// `isEmbeddingApp?`.
    fn cut_embedding(&self, g: &Grind, e: Expr) -> Option<Expr> {
        let (f, a) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        if a.len() != 2 {
            return None;
        }
        if c == g.n.fin_val {
            return Some(a[1]);
        }
        let signed = c == g.n.bitvec_to_int;
        if !signed && c != g.n.bitvec_to_nat {
            return None;
        }
        // Only the conversions of the kind that goes with the accessor are looked through.
        let st = self.m.st_ref();
        let t = st.const_name(st.app_fn(a[1])).map(|c| st.names.display(c).to_string()).unwrap_or_default();
        let ok = t.strip_suffix(".toBitVec").is_some_and(|t| t == if signed { "ISize" } else { "USize" } || MACHINE.iter().any(|m| m.0 == t && m.2 == signed));
        match self.cut_embedded(g, a[1]) {
            Some(x) if ok => Some(x),
            _ => Some(a[1]),
        }
    }

    /// `Cutsat.internalize`.
    pub(in crate::elab) fn cutsat_internalize(&mut self, g: &mut Grind, e: Expr, parent: Option<Expr>) -> R<()> {
        if !g.cfg.lia {
            return Ok(());
        }
        if let Some(a) = self.cut_embedding(g, e) {
            self.gr_mark_term(g, Solver::Cutsat, a)?;
        }
        let Some((k, ty)) = self.cut_kind(g, e) else { return Ok(()) };
        if self.m.st_ref().is_const_of(ty, g.n.int) {
            return self.cut_internalize_int_term(g, e, parent, k);
        }
        if self.m.st_ref().is_const_of(ty, g.n.nat) {
            return self.cut_internalize_nat_term(g, e, parent, k);
        }
        if self.cut_forbidden_parent(g, parent, k) {
            return Ok(());
        }
        if k == Kind::Num && self.gr_lit_modulus(g, ty)?.is_some() {
            return self.gr_mark_term(g, Solver::Cutsat, e);
        }
        if g.g.cutsat.var(e).is_some() {
            return Ok(());
        }
        let marker = if let Some(a) = self.gr_args(ty, g.n.fin, 1) {
            self.mk_const_app("Fin.val", &[], &[a[0], e])
        } else if let Some(a) = self.gr_args(ty, g.n.bitvec, 1) {
            self.mk_const_app("BitVec.toNat", &[], &[a[0], e])
        } else if let Some((t, w, signed)) = self.cut_machine(ty) {
            let w = self.ga_nat_lit(w);
            let v = self.mk_const_app(&format!("{t}.toBitVec"), &[], &[e]);
            self.mk_const_app(if signed { "BitVec.toInt" } else { "BitVec.toNat" }, &[], &[w, v])
        } else {
            return Ok(());
        };
        let marker = self.gr_share(g, marker)?;
        if !g.g.has(marker) {
            let gen_ = g.g.generation(e);
            self.gr_internalize(g, marker, gen_, None)?;
        }
        Ok(())
    }

    // Equalities and disequalities of the congruence closure.

    /// `exprAsPoly`.
    fn cut_as_poly(&mut self, g: &Grind, a: Expr) -> R<IPoly> {
        if let Some(k) = self.cut_int(g, a) {
            return Ok(IPoly::num(k));
        }
        match g.g.cutsat.var(a) {
            Some(x) => Ok(IPoly::var(x)),
            None => err("internal `grind` error, expression is not relevant to cutsat"),
        }
    }
    fn cut_both_nat(&self, g: &Grind, a: Expr, b: Expr) -> bool {
        g.g.cutsat.nat_to_int.contains_key(&a) && g.g.cutsat.nat_to_int.contains_key(&b)
    }
    fn cut_both_int(&self, g: &Grind, a: Expr, b: Expr) -> bool {
        g.g.cutsat.var(a).is_some() && g.g.cutsat.var(b).is_some()
    }
    /// Both sides of a relation of natural numbers in the integers: the theorem `thm` of it, and the sides read.
    fn cut_lift(&mut self, g: &mut Grind, thm: &str, a: Expr, b: Expr) -> R<(Expr, IExpr, IExpr)> {
        let gen_ = g.g.generation(a).max(g.g.generation(b));
        let (a2, h1) = self.cut_nat_to_int_ext(g, a)?;
        let (b2, h2) = self.cut_nat_to_int_ext(g, b)?;
        let thm = self.mk_const_app(&format!("Nat.ToInt.{thm}"), &[], &[a, b, a2, b2, h1, h2]);
        let l = self.cut_expr(g, a2, gen_)?;
        let r = self.cut_expr(g, b2, gen_)?;
        Ok((thm, l, r))
    }

    /// `Cutsat.processNewEq`.
    pub(in crate::elab) fn cutsat_new_eq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        if !g.cfg.lia {
            return Ok(());
        }
        let c = if self.cut_both_nat(g, a, b) {
            let (thm, l, r) = self.cut_lift(g, "of_eq", a, b)?;
            EqC { p: l.clone().sub(r.clone()).norm(), h: EqH::CoreToInt(a, b, thm, l, r) }
        } else if self.cut_both_int(g, a, b) {
            let (p1, p2) = (self.cut_as_poly(g, a)?, self.cut_as_poly(g, b)?);
            EqC { p: p1.combine(&p2.mul(&BigInt::from(-1))), h: EqH::Core(a, b, p1, p2) }
        } else {
            return Ok(());
        };
        let c = match self.cut_norm_ring(g, &c.p)? {
            Some((r, p)) => EqC { p, h: EqH::CommRing(Arc::new(c), r) },
            None => c,
        };
        self.cut_assert_eq(g, c)
    }

    /// `Cutsat.processNewDiseq`.
    pub(in crate::elab) fn cutsat_new_diseq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        if !g.cfg.lia {
            return Ok(());
        }
        if self.cut_both_nat(g, a, b) {
            let (thm, l, r) = self.cut_lift(g, "of_diseq", a, b)?;
            let c = DiseqC { p: l.clone().sub(r.clone()).norm(), h: DiseqH::CoreToInt(a, b, thm, l, r) };
            let c = match self.cut_norm_ring(g, &c.p)? {
                Some((r, p)) => DiseqC { p, h: DiseqH::CommRing(Arc::new(c), r) },
                None => c,
            };
            return self.cut_assert_diseq(g, c);
        }
        if !self.cut_both_int(g, a, b) {
            return Ok(());
        }
        let p1 = self.cut_as_poly(g, a)?;
        let c = if self.cut_int(g, b).is_some_and(|k| k.is_zero()) {
            DiseqC { p: p1, h: DiseqH::Core0(a, b) }
        } else {
            let p2 = self.cut_as_poly(g, b)?;
            DiseqC { p: p1.combine(&p2.mul(&BigInt::from(-1))), h: DiseqH::Core(a, b, p1, p2) }
        };
        self.cut_assert_diseq(g, c)
    }

    /// `LeCnstr.assertCore`.
    fn cut_le_core(&mut self, g: &mut Grind, c: LeC) -> R<()> {
        let c = match self.cut_norm_ring(g, &c.p)? {
            Some((r, p)) => LeC { p, h: LeH::CommRing(Arc::new(c), r) },
            None => c,
        };
        self.cut_assert_le(g, c)
    }

    /// `propagateLe`.
    pub(in crate::elab) fn cutsat_le(&mut self, g: &mut Grind, e: Expr, eq_true: bool) -> R<()> {
        if !g.cfg.lia {
            return Ok(());
        }
        let Some(x) = self.gr_args(e, g.n.le, 4) else { return Ok(()) };
        let (a, b) = (x[2], x[3]);
        if self.m.st_ref().is_const_of(x[0], g.n.nat) {
            let gen_ = g.g.generation(e);
            let (a2, h1) = self.cutsat_nat_to_int(g, a)?;
            let (b2, h2) = self.cutsat_nat_to_int(g, b)?;
            let thm = self.mk_const_app(if eq_true { "Nat.ToInt.of_le" } else { "Nat.ToInt.of_not_le" }, &[], &[a, b, a2, b2, h1, h2]);
            let (l, r) = if eq_true {
                (a2, b2)
            } else {
                let one = self.mk_int_lit(&BigInt::one());
                (self.mk_int_add(b2, one), a2)
            };
            let l = self.cut_expr(g, l, gen_)?;
            let r = self.cut_expr(g, r, gen_)?;
            return self.cut_le_core(g, LeC { p: l.clone().sub(r.clone()).norm(), h: LeH::CoreToInt(e, eq_true, thm, l, r) });
        }
        if !self.m.st_ref().is_const_of(x[0], g.n.int) || !self.cut_inst(x[1], &["Int.instLEInt"]) || !self.cut_int(g, b).is_some_and(|k| k.is_zero()) {
            return Ok(());
        }
        let p = self.cut_poly(g, a)?;
        let c = if eq_true {
            LeC { p, h: LeH::Core(e) }
        } else {
            LeC { p: p.mul(&BigInt::from(-1)).add_const(&BigInt::one()), h: LeH::CoreNeg(e, p) }
        };
        self.cut_le_core(g, c)
    }

    /// `propagateDvd`.
    pub(in crate::elab) fn cutsat_dvd(&mut self, g: &mut Grind, e: Expr, eq_true: bool) -> R<()> {
        if !g.cfg.lia {
            return Ok(());
        }
        let Some(x) = self.gr_args(e, g.n.dvd, 4) else { return Ok(()) };
        let x: Args = x;
        let (a, b) = (x[2], x[3]);
        let nat = self.m.st_ref().is_const_of(x[0], g.n.nat);
        if !self.cut_inst(x[1], &[if nat { "Nat.instDvd" } else { "Int.instDvd" }]) {
            return Ok(());
        }
        let Some(d) = (if nat { self.cut_nat(g, a).map(BigInt::from) } else { self.cut_int(g, a) }) else { return Ok(()) };
        if !eq_true {
            let h = self.ga_fact(g, e, false)?;
            let h = if nat {
                self.mk_const_app("Nat.emod_pos_of_not_dvd", &[], &[a, b, h])
            } else {
                let t = self.gr_eager_true();
                self.cut_thm("of_not_dvd", &[a, b, t, h])
            };
            return self.ga_push_fact(g, h);
        }
        let c = if nat {
            let (a2, h1) = self.cutsat_nat_to_int(g, a)?;
            let (b2, h2) = self.cutsat_nat_to_int(g, b)?;
            let gen_ = g.g.generation(e);
            let l = self.cut_expr(g, b2, gen_)?;
            let thm = self.mk_const_app("Nat.ToInt.of_dvd", &[], &[a, b, a2, b2, h1, h2]);
            DvdC { d, p: l.norm(), h: DvdH::CoreOfNat(e, thm, l) }
        } else {
            DvdC { d, p: self.cut_poly(g, b)?, h: DvdH::Core(e) }
        };
        let c = match self.cut_norm_ring(g, &c.p)? {
            Some((r, p)) => DvdC { d: c.d.clone(), p, h: DvdH::CommRing(Arc::new(c), r) },
            None => c,
        };
        self.cut_assert_dvd(g, c)
    }

    // `MBTC`.

    /// `isNonlinearTerm`.
    pub(in crate::elab) fn cutsat_nonlinear(&mut self, g: &Grind, e: Expr) -> bool {
        if let Some(a) = self.gr_args(e, g.n.hmul, 6) {
            return self.cut_int(g, a[4]).is_none() && self.cut_int(g, a[5]).is_none();
        }
        match self.gr_args(e, g.n.hdiv, 6).or_else(|| self.gr_args(e, g.n.hmod, 6)) {
            Some(a) => self.cut_int(g, a[5]).is_none(),
            None => false,
        }
    }

    /// `getEmbeddedLitValue?`.
    fn cut_embedded_value(&mut self, g: &Grind, e: Expr) -> R<Option<Rat>> {
        let (a, neg) = match self.gr_args(e, g.n.neg, 3) {
            Some(a) => (self.gr_args(a[2], g.n.of_nat, 3).map(|b| (a[0], b[1])), true),
            None => (self.gr_args(e, g.n.of_nat, 3).map(|b| (b[0], b[1])), false),
        };
        let Some((ty, k)) = a else { return Ok(None) };
        let Some(k) = self.cut_nat(g, k) else { return Ok(None) };
        let Some(m) = self.gr_lit_modulus(g, ty)? else { return Ok(None) };
        let m = match self.gr_args(ty, g.n.bitvec, 1).and_then(|a| self.cut_nat(g, a[0])).and_then(|w| u32::try_from(w).ok()) {
            Some(w) => BigInt::one() << w,
            None => BigInt::from(m),
        };
        let k = BigInt::from(k);
        let mut v = crate::elab::simp_arith::emod(&if neg { -k } else { k }, &m);
        if self.cut_machine(ty).is_some_and(|t| t.2) && v >= BigInt::from(&m / 2) {
            v -= m;
        }
        Ok(Some(Rat::int(v)))
    }

    /// `getAssignment?`.
    fn cut_value(&mut self, g: &Grind, e: Expr) -> Option<Rat> {
        let node = g.g.root_node(e);
        let s = &g.g.cutsat;
        if let Some(v) = node.terms[Solver::Cutsat as usize].and_then(|t| s.var(t)).and_then(|x| s.assignment.get(x as usize)) {
            return Some(v.clone());
        }
        self.cut_int(g, node.this).or_else(|| self.cut_nat(g, node.this).map(BigInt::from)).map(Rat::int)
    }

    /// `getAssignmentExt?`.
    fn cut_value_ext(&mut self, g: &mut Grind, e: Expr) -> R<Option<Rat>> {
        if let Some(v) = self.cut_embedded_value(g, e)? {
            return Ok(Some(v));
        }
        if let Some(v) = self.cut_value(g, e) {
            return Ok(Some(v));
        }
        let ty = self.gr_infer(g, e)?;
        if self.m.st_ref().is_const_of(ty, g.n.int) {
            return Ok(None);
        }
        if self.m.st_ref().is_const_of(ty, g.n.nat) {
            let p = g.g.parents_of(e).iter().copied().find(|&p| self.cut_cast(g, p).is_some());
            return Ok(p.and_then(|p| self.cut_value(g, p)));
        }
        let root = g.g.root(e);
        for &p in g.g.parents_of(root).iter() {
            if let Some(a) = self.cut_embedded(g, p)
                && g.g.eqv(a, e)
            {
                let r = g.g.root(p);
                if let Some(v) = self.cut_value_ext(g, r)? {
                    return Ok(Some(v));
                }
            }
        }
        Ok(None)
    }

    /// `eqAssignment`.
    pub(in crate::elab) fn cutsat_eq_assignment(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<bool> {
        let Some(x) = self.cut_value_ext(g, a)? else { return Ok(false) };
        Ok(self.cut_value_ext(g, b)?.is_some_and(|y| x == y))
    }
}
