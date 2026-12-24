//! The search for a model of the integer constraints (`Search.lean`, `SearchM.lean` and `ReorderVars.lean` of
//! `Lean/Meta/Tactic/Grind/Arith/Cutsat`): first with rational values where no integer is at hand, then, in an order
//! of the variables that makes the splits few, with integers alone.
#![forbid(unsafe_code)]
use super::cutsat::{CooperH, CooperPred, CooperSplit, CutsatState, DiseqC, DiseqH, DvdC, DvdH, EqH, LeC, LeH, Unsat};
use super::cutsat_cnstr::{reorder_diseq, reorder_dvd, reorder_eq, reorder_le, unexpected};
use super::cutsat_poly::Var;
use super::cutsat_proof::{dec_vars, num_cases};
use super::linear::{rat_ceil, rat_floor};
use super::poly::gcd_ext;
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::grind::Grind;
use crate::elab::grind::solvers::Checked;
use crate::elab::lean_meta::unsupported;
use crate::elab::norm_num::result::Rat;
use crate::elab::simp_arith::{IPoly, cdiv, ediv, emod, int_gcd};
use crate::expr::BI;
use crate::meta::{R, err};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::sync::Arc;

/// `CaseKind`.
enum CaseKind {
    Diseq(Arc<DiseqC>),
    Cooper(Arc<CooperPred>, Vec<(u32, Unsat)>, BTreeSet<u32>),
}

/// `Case`.
struct Case {
    kind: CaseKind,
    fvar: u32,
    saved: CutsatState,
}

/// `Search.State`, with its kind.
struct Search {
    /// Whether rational values are allowed (`Search.Kind.rat`).
    approx: bool,
    cases: Vec<Case>,
    precise: bool,
    dec_vars: BTreeSet<u32>,
    steps: u32,
}

impl Search {
    fn new(approx: bool) -> Search {
        Search { approx, cases: vec![], precise: true, dec_vars: BTreeSet::new(), steps: 0 }
    }
}

/// `DvdSolution`: the numbers `k * d + b`.
struct Sol {
    d: BigInt,
    b: BigInt,
}

type Avoid = [(Rat, Arc<DiseqC>)];

fn find_diseq(v: &BigInt, d: &Avoid) -> Option<Arc<DiseqC>> {
    d.iter().find(|t| t.0.is_int() && t.0.num == *v).map(|t| t.1.clone())
}
fn rat_div(a: &Rat, k: &BigInt) -> Rat {
    a.mul(&Rat::int(k.clone()).inv())
}

impl Sol {
    fn ge(&self, v: &BigInt) -> BigInt {
        cdiv(&(v - &self.b), &self.d) * &self.d + &self.b
    }
    fn le(&self, v: &BigInt) -> BigInt {
        ediv(&(v - &self.b), &self.d) * &self.d + &self.b
    }
    fn ge_avoiding(&self, v: BigInt, d: &Avoid) -> BigInt {
        let mut v = self.ge(&v);
        while find_diseq(&v, d).is_some() {
            v = self.ge(&(v + 1));
        }
        v
    }
    fn le_avoiding(&self, v: BigInt, d: &Avoid) -> BigInt {
        let mut v = self.le(&v);
        while find_diseq(&v, d).is_some() {
            v = self.le(&(v - 1));
        }
        v
    }
}

/// `FindIntValResult`.
enum Found {
    Val(BigInt),
    Diseq(Arc<DiseqC>),
    Dvd,
}

/// `findIntVal`.
fn find_int(s: &Sol, lower: &BigInt, upper: &BigInt, d: &Avoid) -> Found {
    let mut v = s.ge(lower);
    if v > *upper {
        return Found::Dvd;
    }
    while let Some(c) = find_diseq(&v, d) {
        v = s.ge(&(v + 1));
        if v > *upper {
            return Found::Diseq(c);
        }
    }
    Found::Val(v)
}

/// `findRatVal`.
fn find_rat(lower: &Rat, upper: &Rat, d: &Avoid) -> Rat {
    let two = BigInt::from(2);
    let mut v = rat_div(&lower.add(upper), &two);
    while d.iter().any(|t| t.0 == v) {
        v = rat_div(&lower.add(&v), &two);
    }
    v
}

/// `tightUsingDvd`.
fn tight(c: &Arc<LeC>, dvd: Option<&Arc<DvdC>>) -> Arc<LeC> {
    let Some(e) = dvd else { return c.clone() };
    for neg in [false, true] {
        if !e.p.eq_coeffs(&c.p, neg) {
            continue;
        }
        let b1 = if neg { -&e.p.k } else { e.p.k.clone() };
        let b2 = &c.p.k;
        if !emod(&(b2 - &b1), &e.d).is_zero() {
            let b = &b1 - &e.d * ediv(&(&b1 - b2), &e.d);
            let p = IPoly { mons: c.p.mons.clone(), k: b };
            let h = if neg { LeH::NegDvdTight(e.clone(), c.clone()) } else { LeH::DvdTight(e.clone(), c.clone()) };
            return Arc::new(LeC { p, h });
        }
    }
    c.clone()
}

/// The coefficients of a variable (`VarInfo`).
#[derive(Clone, Default)]
struct VarInfo {
    lower: BigUint,
    upper: BigUint,
    dvd: BigUint,
}

impl VarInfo {
    /// `cost₁`.
    fn cost1(&self) -> &BigUint {
        (&self.dvd).max((&self.lower).min(&self.upper))
    }
    /// `cost₂`.
    fn cost2(&self) -> &BigUint {
        (&self.dvd).max((&self.lower).max(&self.upper))
    }
}

impl CutsatState {
    /// `getBestLower?` and `getBestUpper?`.
    fn best(&self, x: Var, dvd: Option<&Arc<DvdC>>, lower: bool) -> R<Option<(Rat, Arc<LeC>)>> {
        let mut best: Option<(Rat, Arc<LeC>)> = None;
        for c in if lower { &self.lowers } else { &self.uppers }[x as usize].iter() {
            let c = tight(c, dvd);
            let Some(v) = c.p.tail().eval(&self.assignment) else { return Err(unexpected("inequality")) };
            let v = rat_div(&v, &-c.p.lead());
            let better = match &best {
                None => true,
                Some((b, _)) => v.cmp(b) == if lower { Ordering::Greater } else { Ordering::Less },
            };
            if better {
                best = Some((v, c));
            }
        }
        Ok(best)
    }
    /// `getDiseqValues`.
    fn diseq_values(&self, x: Var, approx: bool) -> R<Vec<(Rat, Arc<DiseqC>)>> {
        let mut r = vec![];
        for c in &self.diseqs[x as usize] {
            let Some(v) = c.p.tail().eval(&self.assignment) else { return Err(unexpected("disequality")) };
            let v = rat_div(&v.neg(), &c.p.lead());
            if approx || v.is_int() {
                r.push((v, c.clone()));
            }
        }
        Ok(r)
    }
    /// `collectVarInfo`.
    fn var_info(&self) -> Vec<VarInfo> {
        let mut r = vec![VarInfo::default(); self.vars.len()];
        for x in (0..self.vars.len()).filter(|&x| self.elim_eqs[x].is_none()) {
            for (a, y) in self.lowers[x].iter().chain(&self.uppers[x]).flat_map(|c| &c.p.mons) {
                let i = &mut r[*y as usize];
                let m = if a.is_negative() { &mut i.lower } else { &mut i.upper };
                if a.magnitude() > m {
                    *m = a.magnitude().clone();
                }
            }
            if let Some(c) = &self.dvds[x]
                && c.d.magnitude() > &r[x].dvd
            {
                r[x].dvd = c.d.magnitude().clone();
            }
        }
        r
    }
}

impl<C: Core> Elab<C> {
    /// `mkCase`.
    fn cut_case(&mut self, g: &mut Grind, s: &mut Search, kind: CaseKind) -> u32 {
        // The type of the decision is given where its proof abstracts it.
        let (h, ty) = (self.m.n("h"), g.sym.shared.false_);
        let x = self.m.push_local(h, ty, None, BI::Default, false);
        let x = self.m.fvar_id(x);
        s.cases.push(Case { kind, fvar: x, saved: g.g.cutsat.clone() });
        s.dec_vars.insert(x);
        g.g.cutsat.case_splits = true;
        x
    }

    /// `CooperSplit.assert`.
    fn cut_assert_split(&mut self, g: &mut Grind, s: CooperSplit) -> R<()> {
        let s = Arc::new(s);
        let CooperPred { left, c1, c2, c3 } = &*s.pred;
        let k = &s.k;
        let (p, q, a, b) = (c1.p.tail(), c2.p.tail(), c1.p.lead(), c2.p.lead());
        let r = p.mul(&b).combine(&q.mul(&-&a)).add_const(&if *left { &b * k } else { -&a * k });
        self.cut_assert_le(g, LeC { p: r, h: LeH::Cooper(s.clone()) })?;
        if self.cut_done(g) {
            return Ok(());
        }
        let d = if *left { &a } else { &b };
        if !d.magnitude().is_one() {
            let r = if *left { &p } else { &q }.add_const(k);
            self.cut_assert_dvd(g, DvdC { d: d.clone(), p: r, h: DvdH::Cooper1(s.clone()) })?;
            if self.cut_done(g) {
                return Ok(());
            }
        }
        let Some(c3) = c3 else { return Ok(()) };
        let (t, c) = (c3.p.tail(), c3.p.lead());
        let r = if *left {
            p.mul(&c).combine(&t.mul(&-&a)).add_const(&(&c * k))
        } else {
            q.mul(&-&c).combine(&t.mul(&b)).add_const(&(-&c * k))
        };
        self.cut_assert_dvd(g, DvdC { d: d * &c3.d, p: r, h: DvdH::Cooper2(s.clone()) })
    }

    /// `DvdCnstr.getSolutions?`.
    fn cut_solutions(&self, g: &Grind, s: &mut Search, c: &DvdC) -> R<Option<Sol>> {
        let Some(b) = c.p.tail().eval(&g.g.cutsat.assignment) else { return Err(unexpected("divisibility")) };
        if !b.is_int() {
            s.precise = false;
            return Ok(None);
        }
        let (b, a) = (b.num, c.p.lead());
        let k = int_gcd(&c.d, &a);
        if !emod(&b, &k).is_zero() {
            return Ok(None);
        }
        let (d, a, b) = (ediv(&c.d, &k), ediv(&a, &k), ediv(&b, &k));
        let (_, al, _) = gcd_ext(&a, &d);
        let al = if al.is_negative() { emod(&al, &d) } else { al };
        Ok(Some(Sol { d, b: -b * al }))
    }

    /// `resolveRealLowerUpperConflict`.
    fn cut_resolve_real(&mut self, g: &mut Grind, c1: &Arc<LeC>, c2: &Arc<LeC>) -> R<bool> {
        let p = c1.p.tail().mul(&c2.p.lead().abs()).combine(&c2.p.tail().mul(&c1.p.lead().abs()));
        if p.satisfied_le(&g.g.cutsat.assignment) != Some(false) {
            return Ok(false);
        }
        let k = p.gcd_coeffs_nat();
        let c = if k.is_one() {
            LeC { p, h: LeH::Combine(c1.clone(), c2.clone()) }
        } else {
            LeC { p: p.div(&k), h: LeH::CombineDivCoeffs(c1.clone(), c2.clone(), k) }
        };
        self.cut_assert_le(g, c)?;
        Ok(true)
    }

    /// `resolveCooperPred`, with `resolveCooperUnary` before it.
    fn cut_resolve_cooper(&mut self, g: &mut Grind, s: &mut Search, c1: Arc<LeC>, c2: Arc<LeC>, c3: Option<Arc<DvdC>>) -> R<()> {
        if let Some(c3) = &c3
            && let ([(ka, _)], [(kb, _)], [(c, _)]) = (&c1.p.mons[..], &c2.p.mons[..], &c3.p.mons[..])
            && *ka == BigInt::from(-1)
            && kb.is_one()
        {
            let (one, al, _) = gcd_ext(c, &c3.d);
            let r = emod(&(-al * &c3.p.k), &c3.d);
            if one.is_one() && -&c2.p.k < cdiv(&(&c1.p.k - &r), &c3.d) * &c3.d + &r {
                return self.cut_conflict(g, Unsat::Cooper(c1, c2, c3.clone()));
            }
        }
        let left = c1.p.lead().magnitude() < c2.p.lead().magnitude();
        let pred = Arc::new(CooperPred { left, c1, c2, c3 });
        let n = num_cases(&pred);
        let x = self.cut_case(g, s, CaseKind::Cooper(pred.clone(), vec![], BTreeSet::new()));
        self.cut_assert_split(g, CooperSplit { pred, k: n - 1, h: CooperH::Dec(x) })
    }

    /// `DiseqCnstr.split`.
    fn cut_split_diseq(&mut self, g: &mut Grind, s: &mut Search, c: Arc<DiseqC>) -> Arc<LeC> {
        let x = match g.g.cutsat.diseq_splits.get(&c.p) {
            Some(&x) => x,
            None => {
                let x = self.cut_case(g, s, CaseKind::Diseq(c.clone()));
                g.g.cutsat.diseq_splits.insert(c.p.clone(), x);
                x
            }
        };
        Arc::new(LeC { p: c.p.add_const(&BigInt::one()), h: LeH::Dec(x) })
    }

    /// `processVar`.
    fn cut_process_var(&mut self, g: &mut Grind, s: &mut Search, x: Var) -> R<()> {
        let i = x as usize;
        let st = &mut g.g.cutsat;
        if i >= st.vars.len() {
            return Err(unsupported("a `grind` integer model of variables that were taken back"));
        }
        if st.elim_eqs[i].is_some() {
            st.assignment.push(Rat::int(BigInt::zero()));
            return Ok(());
        }
        let dvd = st.dvds[i].clone();
        let sol = match &dvd {
            None => Sol { d: BigInt::one(), b: BigInt::zero() },
            Some(c) => match self.cut_solutions(g, s, c)? {
                Some(sol) => sol,
                None => {
                    // `resolveDvdConflict`.
                    let d = int_gcd(&c.p.lead(), &c.d);
                    return self.cut_assert_dvd(g, DvdC { d, p: c.p.tail(), h: DvdH::Elim(c.clone()) });
                }
            },
        };
        let st = &g.g.cutsat;
        let (lower, upper) = (st.best(x, dvd.as_ref(), true)?, st.best(x, dvd.as_ref(), false)?);
        let avoid = st.diseq_values(x, s.approx)?;
        let v = match (lower, upper) {
            (None, None) => Rat::int(sol.ge_avoiding(BigInt::zero(), &avoid)),
            (Some((l, _)), None) => Rat::int(sol.ge_avoiding(rat_ceil(&l), &avoid)),
            (None, Some((u, _))) => Rat::int(sol.le_avoiding(rat_floor(&u), &avoid)),
            (Some((l, c1)), Some((u, c2))) => {
                if l.cmp(&u) == Ordering::Greater {
                    return if self.cut_resolve_real(g, &c1, &c2)? { Ok(()) } else { err("`grind` internal error, conflict resolution failed") };
                }
                let (lo, hi) = (rat_ceil(&l), rat_floor(&u));
                if lo > hi {
                    if self.cut_resolve_real(g, &c1, &c2)? {
                        return Ok(());
                    }
                    if !s.approx {
                        return self.cut_resolve_cooper(g, s, c1, c2, None);
                    }
                }
                match find_int(&sol, &lo, &hi, &avoid) {
                    Found::Val(v) => Rat::int(v),
                    _ if s.approx => {
                        s.precise = false;
                        if l.cmp(&u) == Ordering::Less {
                            find_rat(&l, &u, &avoid)
                        } else if let Some((_, c)) = avoid.iter().find(|t| t.0 == l) {
                            // `resolveRatDiseq`.
                            let c = if c.p.lead().is_negative() { cut_neg(c) } else { c.clone() };
                            let c2 = self.cut_split_diseq(g, s, c);
                            return if self.cut_resolve_real(g, &c1, &c2)? { Ok(()) } else { err("`grind` internal error, conflict resolution failed") };
                        } else {
                            l
                        }
                    }
                    Found::Dvd => return self.cut_resolve_cooper(g, s, c1, c2, dvd),
                    Found::Diseq(c) => {
                        // `resolveCooperDiseq`.
                        let c = if c.p.lead().is_positive() { cut_neg(&c) } else { c };
                        let c1 = self.cut_split_diseq(g, s, c);
                        if self.cut_resolve_real(g, &c1, &c2)? {
                            return Ok(());
                        }
                        return self.cut_resolve_cooper(g, s, c1, c2, dvd);
                    }
                }
            }
        };
        g.g.cutsat.assignment.push(v);
        Ok(())
    }

    /// `resolveConflict`.
    fn cut_resolve_conflict(&mut self, g: &mut Grind, s: &mut Search, h: Unsat) -> R<()> {
        let mut dec = dec_vars(&h, &s.dec_vars);
        if dec.is_empty() {
            let h = self.cut_unsat_proof(g, &h)?;
            return self.gr_close(g, h);
        }
        let case = loop {
            let Some(c) = s.cases.pop() else { return err("`grind` internal error, no case of a conflict") };
            if dec.contains(&c.fvar) {
                break c;
            }
        };
        g.g.cutsat = case.saved;
        dec.remove(&case.fvar);
        match case.kind {
            CaseKind::Diseq(c) => {
                let p = c.p.mul(&BigInt::from(-1)).add_const(&BigInt::one());
                self.cut_assert_le(g, LeC { p, h: LeH::OfDiseqSplit(c, case.fvar, h, dec.into_iter().collect()) })
            }
            CaseKind::Cooper(pred, mut hs, old) => {
                dec.extend(old);
                hs.push((case.fvar, h));
                let left: BigInt = num_cases(&pred) - 1 - hs.len();
                let split = if left.is_positive() {
                    let x = self.cut_case(g, s, CaseKind::Cooper(pred.clone(), hs, dec));
                    CooperSplit { pred, k: left, h: CooperH::Dec(x) }
                } else {
                    CooperSplit { pred, k: BigInt::zero(), h: CooperH::Last(hs, dec.into_iter().collect()) }
                };
                self.cut_assert_split(g, split)
            }
        }
    }

    /// `searchAssignmentMain`, then `resetDecisionStack` and `saveSteps`: whether every constraint was respected.
    fn cut_search(&mut self, g: &mut Grind, approx: bool) -> R<bool> {
        let mut s = Search::new(approx);
        loop {
            if !self.m.check_system() {
                return Err(self.m.limit_error("cutsat"));
            }
            if g.g.cutsat.has_assignment() || g.g.inconsistent {
                break;
            }
            if let Some(h) = g.g.cutsat.conflict.clone() {
                self.cut_resolve_conflict(g, &mut s, h)?;
                continue;
            }
            s.steps += 1;
            if g.g.cutsat.steps + s.steps > g.cfg.lia_steps {
                s.precise = false;
                break;
            }
            let x = g.g.cutsat.assignment.len() as Var;
            self.cut_process_var(g, &mut s, x)?;
        }
        if !s.cases.is_empty() {
            let a = std::mem::take(&mut g.g.cutsat.assignment);
            g.g.cutsat = s.cases.swap_remove(0).saved;
            g.g.cutsat.assignment = a;
        }
        g.g.cutsat.steps += s.steps;
        Ok(s.precise)
    }

    /// `reorderVars`.
    fn cut_reorder(&mut self, g: &mut Grind) -> R<()> {
        let st = &mut g.g.cutsat;
        let n = st.vars.len();
        if n == 0 {
            return Ok(());
        }
        let infos = st.var_info();
        let mut old: Vec<usize> = (0..n).collect();
        old.sort_by(|&x, &y| infos[y].cost1().cmp(infos[x].cost1()).then_with(|| infos[y].cost2().cmp(infos[x].cost2())).then(x.cmp(&y)));
        let mut new = vec![0 as Var; n];
        for (i, &x) in old.iter().enumerate() {
            new[x] = i as Var;
        }
        let first = st.history.is_empty();
        if !(0..n).any(|x| new[x] != x as Var && (first || *infos[x].cost1() > BigUint::one())) {
            return Ok(());
        }
        let f = |x: Var| new[x as usize];
        let dvds: Vec<DvdC> = st.dvds.iter().flatten().map(|c| reorder_dvd(c, &f)).collect();
        let les: Vec<LeC> = st.lowers.iter().chain(&st.uppers).flatten().map(|c| reorder_le(c, &f)).collect();
        let diseqs: Vec<DiseqC> = st.diseqs.iter().flatten().map(|c| reorder_diseq(c, &f)).collect();
        st.history.push((st.vars.clone(), st.var_map.clone()));
        st.vars = Arc::new(old.iter().map(|&x| st.vars[x]).collect());
        st.var_map = Arc::new(st.var_map.iter().map(|(&e, &x)| (e, f(x))).collect());
        for x in st.nat_def.values_mut() {
            *x = f(*x);
        }
        st.dvds.fill(None);
        st.lowers.iter_mut().for_each(Vec::clear);
        st.uppers.iter_mut().for_each(Vec::clear);
        st.diseqs.iter_mut().for_each(Vec::clear);
        st.occurs.iter_mut().for_each(BTreeSet::clear);
        st.elim_eqs = old.iter().map(|&x| st.elim_eqs[x].as_ref().map(|c| Arc::new(reorder_eq(c, &f)))).collect();
        debug_assert!(st.elim_eqs.iter().flatten().all(|c| matches!(c.h, EqH::Reorder(_) | EqH::Norm(_))));
        for x in &mut st.elim_stack {
            *x = f(*x);
        }
        st.diseq_splits.clear();
        for c in dvds {
            self.cut_assert_dvd(g, c)?;
        }
        for c in les {
            self.cut_assert_le(g, c)?;
        }
        for c in diseqs {
            self.cut_assert_diseq(g, c)?;
        }
        Ok(())
    }

    /// `assignElimVars`.
    fn cut_assign_elim(&mut self, g: &mut Grind) -> R<()> {
        if self.cut_done(g) {
            return Ok(());
        }
        let st = &mut g.g.cutsat;
        for &x in st.elim_stack.iter().rev() {
            let i = x as usize;
            let Some(c) = &st.elim_eqs[i] else { return err("`grind` internal error, eliminated variable must have equation associated with it") };
            let a = c.p.coeff(x);
            st.assignment[i] = Rat::int(BigInt::zero());
            match c.p.eval(&st.assignment) {
                Some(v) if !a.is_zero() => st.assignment[i] = rat_div(&v.neg(), &a),
                _ => return Err(unexpected("equality")),
            }
        }
        Ok(())
    }

    /// `searchAssignment`.
    fn cut_search_model(&mut self, g: &mut Grind) -> R<()> {
        let precise = self.cut_search(g, true)?;
        if g.g.inconsistent {
            return Ok(());
        }
        if !g.cfg.qlia && !precise {
            g.g.cutsat.assignment.clear();
            self.cut_reorder(g)?;
            self.cut_search(g, false)?;
            if g.g.inconsistent {
                return Ok(());
            }
        }
        if g.g.cutsat.has_assignment() { self.cut_assign_elim(g) } else { Ok(()) }
    }

    /// `Cutsat.check`.
    pub(in crate::elab::grind) fn cutsat_check(&mut self, g: &mut Grind) -> R<Checked> {
        let st = &g.g.cutsat;
        if st.has_assignment() || st.steps >= g.cfg.lia_steps {
            return Ok(Checked::None);
        }
        let saved = self.m.lctx();
        let r = self.cut_search_model(g);
        self.m.set_lctx(saved);
        r?;
        Ok(if g.g.inconsistent { Checked::Closed } else { Checked::Progress })
    }
}

/// The disequality with its signs changed.
fn cut_neg(c: &Arc<DiseqC>) -> Arc<DiseqC> {
    Arc::new(DiseqC { p: c.p.mul(&BigInt::from(-1)), h: DiseqH::Neg(c.clone()) })
}
