//! The constraints of the integer solver as they are asserted (`DvdCnstr.lean`, `LeCnstr.lean`, `EqCnstr.lean` of
//! `Lean/Meta/Tactic/Grind/Arith/Cutsat`): each put in its normal form, the variables equations define replaced.
#![forbid(unsafe_code)]
use super::cutsat::{CutsatState, DiseqC, DiseqH, DvdC, DvdH, EqC, EqH, INT_DIV, INT_MOD, INT_MUL, INT_POW, LeC, LeH, Unsat};
use super::cutsat_poly::Var;
use super::poly::gcd_ext;
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::grind::Grind;
use crate::elab::simp_arith::{IPoly, ediv, emod};
use crate::expr::Expr;
use crate::meta::{Ex, R};
use num_bigint::BigInt;
use num_traits::{One, Pow, Signed, Zero};
use std::sync::Arc;

pub(super) fn unexpected(c: &str) -> Ex {
    Ex::error(format!("`grind` internal error, unexpected {c} constraint"))
}

/// `DvdCnstr.norm`.
fn norm_dvd(c: DvdC) -> DvdC {
    let c = if c.p.is_sorted() { c } else { DvdC { d: c.d.clone(), p: c.p.sorted(), h: DvdH::Norm(Arc::new(c)) } };
    let g = c.p.gcd_coeffs(&c.d);
    let g = if c.d.is_negative() { -g } else { g };
    if !g.is_one() && emod(&c.p.k, &g).is_zero() {
        DvdC { d: ediv(&c.d, &g), p: c.p.div(&g), h: DvdH::DivCoeffs(Arc::new(c)) }
    } else {
        c
    }
}
/// `LeCnstr.norm`.
fn norm_le(c: LeC) -> LeC {
    let c = if c.p.is_sorted() { c } else { LeC { p: c.p.sorted(), h: LeH::Norm(Arc::new(c)) } };
    let k = c.p.gcd_coeffs_nat();
    if k.is_one() { c } else { LeC { p: c.p.div(&k), h: LeH::DivCoeffs(Arc::new(c)) } }
}
/// `EqCnstr.norm`.
fn norm_eq(c: EqC) -> EqC {
    if c.p.is_sorted() { c } else { EqC { p: c.p.sorted(), h: EqH::Norm(Arc::new(c)) } }
}
/// `DiseqCnstr.norm`.
fn norm_diseq(c: DiseqC) -> DiseqC {
    if c.p.is_sorted() { c } else { DiseqC { p: c.p.sorted(), h: DiseqH::Norm(Arc::new(c)) } }
}

/// `DvdCnstr.reorder` and its kin.
pub(super) fn reorder_dvd(c: &Arc<DvdC>, f: &dyn Fn(Var) -> Var) -> DvdC {
    norm_dvd(DvdC { d: c.d.clone(), p: c.p.rename(f), h: DvdH::Reorder(c.clone()) })
}
pub(super) fn reorder_le(c: &Arc<LeC>, f: &dyn Fn(Var) -> Var) -> LeC {
    norm_le(LeC { p: c.p.rename(f), h: LeH::Reorder(c.clone()) })
}
pub(super) fn reorder_eq(c: &Arc<EqC>, f: &dyn Fn(Var) -> Var) -> EqC {
    norm_eq(EqC { p: c.p.rename(f), h: EqH::Reorder(c.clone()) })
}
pub(super) fn reorder_diseq(c: &Arc<DiseqC>, f: &dyn Fn(Var) -> Var) -> DiseqC {
    norm_diseq(DiseqC { p: c.p.rename(f), h: DiseqH::Reorder(c.clone()) })
}

/// `applyEq` of the four kinds: `x`, whose coefficient is `a` in `c1` and `b` in `c2`, replaced in `c2`.
fn subst_dvd(a: &BigInt, x: Var, c1: &Arc<EqC>, b: &BigInt, c2: Arc<DvdC>) -> DvdC {
    DvdC { d: (a * &c2.d).abs(), p: c2.p.mul(a).combine(&c1.p.mul(&-b)), h: DvdH::Subst(x, c1.clone(), c2) }
}
fn subst_le(a: &BigInt, x: Var, c1: &Arc<EqC>, b: &BigInt, c2: Arc<LeC>) -> LeC {
    let p = if a.is_negative() { c1.p.mul(b).combine(&c2.p.mul(&-a)) } else { c2.p.mul(a).combine(&c1.p.mul(&-b)) };
    LeC { p, h: LeH::Subst(x, c1.clone(), c2) }
}
fn subst_diseq(a: &BigInt, x: Var, c1: &Arc<EqC>, b: &BigInt, c2: Arc<DiseqC>) -> DiseqC {
    DiseqC { p: c1.p.mul(b).combine(&c2.p.mul(&-a)), h: DiseqH::Subst(x, c1.clone(), c2) }
}

impl CutsatState {
    /// `Poly.findVarToSubst`.
    fn to_subst(&self, p: &IPoly) -> Option<(BigInt, Var, Arc<EqC>)> {
        p.mons.iter().find_map(|(k, x)| self.elim_eqs[*x as usize].as_ref().map(|c| (k.clone(), *x, c.clone())))
    }
    /// `Poly.substVar`.
    fn subst_var(&self, p: &IPoly) -> Option<(Var, Arc<EqC>, IPoly)> {
        let (a, x, c) = self.to_subst(p)?;
        let b = c.p.coeff(x);
        let q = p.mul(&-b).combine(&c.p.mul(&a));
        Some((x, c, q))
    }
    /// `LeCnstr.erase`.
    fn erase_le(&mut self, c: &LeC) {
        let Some((a, x)) = c.p.mons.first() else { return };
        let l = if a.is_negative() { &mut self.lowers } else { &mut self.uppers };
        l[*x as usize].retain(|d| d.p != c.p);
    }
}

/// The constraints in `cs` without `x`, and those with it and its coefficient (`split`).
fn split<T>(cs: &mut Vec<Arc<T>>, x: Var, p: impl Fn(&T) -> &IPoly) -> Vec<(BigInt, Arc<T>)> {
    let mut todo = vec![];
    cs.retain(|c| {
        let b = p(c).coeff(x);
        let keep = b.is_zero();
        if !keep {
            todo.push((b, c.clone()));
        }
        keep
    });
    todo
}

impl<C: Core> Elab<C> {
    /// `inconsistent`.
    pub(super) fn cut_done(&self, g: &Grind) -> bool {
        g.g.inconsistent || g.g.cutsat.conflict.is_some()
    }

    /// `setInconsistent`.
    pub(super) fn cut_conflict(&mut self, g: &mut Grind, h: Unsat) -> R<()> {
        if g.g.cutsat.case_splits {
            g.g.cutsat.conflict = Some(h);
            return Ok(());
        }
        let h = self.cut_unsat_proof(g, &h)?;
        self.gr_close(g, h)
    }

    // `DvdCnstr`.

    /// `DvdCnstr.applySubsts`.
    fn cut_subst_dvd(&mut self, g: &Grind, c: DvdC) -> R<DvdC> {
        self.with_inc_rec_depth(|me| {
            let Some((b, x, c1)) = g.g.cutsat.to_subst(&c.p) else { return Ok(c) };
            let a = c1.p.coeff(x);
            me.cut_subst_dvd(g, subst_dvd(&a, x, &c1, &b, Arc::new(c)))
        })
    }

    /// `DvdCnstr.assert`.
    pub(super) fn cut_assert_dvd(&mut self, g: &mut Grind, c: DvdC) -> R<()> {
        self.with_inc_rec_depth(|me| me.cut_assert_dvd_go(g, c))
    }
    fn cut_assert_dvd_go(&mut self, g: &mut Grind, c: DvdC) -> R<()> {
        if self.cut_done(g) {
            return Ok(());
        }
        let c = Arc::new(self.cut_subst_dvd(g, norm_dvd(c))?);
        if c.p.is_unsat_dvd(&c.d) {
            return self.cut_conflict(g, Unsat::Dvd(c));
        }
        if if c.p.is_num() { emod(&c.p.k, &c.d).is_zero() } else { c.d.is_one() } {
            return Ok(());
        }
        if c.d.is_zero() {
            return self.cut_assert_eq(g, EqC { p: c.p.clone(), h: EqH::OfZeroDvd(c) });
        }
        let Some((a1, x)) = c.p.mons.first().cloned() else { return Err(unexpected("divisibility")) };
        let s = &mut g.g.cutsat;
        if c.p.eval(&s.assignment).is_some_and(|v| !v.is_int() || !emod(&v.num, &c.d).is_zero()) {
            s.reset_from(x);
        }
        let Some(c2) = s.dvds[x as usize].clone() else {
            s.update_occs(&c.p);
            s.dvds[x as usize] = Some(c);
            return Ok(());
        };
        let a2 = c2.p.lead();
        let (p1, p2) = (c.p.tail(), c2.p.tail());
        let (d, al, be) = gcd_ext(&(&a1 * &c2.d), &(&a2 * &c.d));
        let p = p1.mul(&(al * &c2.d)).combine(&p2.mul(&(be * &c.d)));
        let combine = DvdC { d: &c.d * &c2.d, p: IPoly::cons(d.clone(), x, &p), h: DvdH::SolveCombine(c.clone(), c2.clone()) };
        s.dvds[x as usize] = None;
        self.cut_assert_dvd(g, combine)?;
        let p = p1.mul(&a2).combine(&p2.mul(&-a1));
        self.cut_assert_dvd(g, DvdC { d, p, h: DvdH::SolveElim(c, c2) })
    }

    // `LeCnstr`.

    /// `LeCnstr.applySubsts`.
    fn cut_subst_le(&mut self, g: &Grind, c: LeC) -> R<LeC> {
        self.with_inc_rec_depth(|me| {
            let Some((b, x, c1)) = g.g.cutsat.to_subst(&c.p) else { return Ok(c) };
            let a = c1.p.coeff(x);
            me.cut_subst_le(g, subst_le(&a, x, &c1, &b, Arc::new(c)))
        })
    }

    /// `LeCnstr.assert`.
    pub(super) fn cut_assert_le(&mut self, g: &mut Grind, c: LeC) -> R<()> {
        if self.cut_done(g) {
            return Ok(());
        }
        let mut c = Arc::new(self.cut_subst_le(g, norm_le(c))?);
        if c.p.is_unsat_le() {
            return self.cut_conflict(g, Unsat::Le(c));
        }
        let Some((a, x)) = c.p.mons.first().cloned() else { return Ok(()) };
        let s = &mut g.g.cutsat;
        // `findEq`.
        let others = if a.is_negative() { &s.uppers } else { &s.lowers };
        if let Some(d) = others[x as usize].iter().find(|d| c.p.is_neg_eq(&d.p)).cloned() {
            s.erase_le(&d);
            return self.cut_assert_eq(g, EqC { p: c.p.clone(), h: EqH::OfLeGe(c, d) });
        }
        // `refineWithDiseq`.
        while let Some(d) = s.diseqs[x as usize].iter().find(|d| c.p == d.p || c.p.is_neg_eq(&d.p)).cloned() {
            s.diseqs[x as usize].retain(|e| e.p != d.p);
            c = Arc::new(LeC { p: c.p.add_const(&BigInt::one()), h: LeH::OfLeDiseq(c, d) });
        }
        s.update_occs(&c.p);
        let l = if a.is_negative() { &mut s.lowers } else { &mut s.uppers };
        l[x as usize].push(c.clone());
        if c.p.satisfied_le(&s.assignment) == Some(false) {
            s.reset_from(x);
        }
        Ok(())
    }

    // `DiseqCnstr`.

    /// `DiseqCnstr.applySubsts`.
    fn cut_subst_diseq(&mut self, g: &Grind, c: DiseqC) -> R<DiseqC> {
        self.with_inc_rec_depth(|me| {
            let Some((x, c1, p)) = g.g.cutsat.subst_var(&c.p) else { return Ok(c) };
            me.cut_subst_diseq(g, DiseqC { p, h: DiseqH::Subst(x, c1, Arc::new(c)) })
        })
    }

    /// `DiseqCnstr.assert`.
    pub(super) fn cut_assert_diseq(&mut self, g: &mut Grind, c: DiseqC) -> R<()> {
        if self.cut_done(g) {
            return Ok(());
        }
        let c = Arc::new(self.cut_subst_diseq(g, norm_diseq(c))?);
        if c.p.is_num() {
            return if c.p.k.is_zero() { self.cut_conflict(g, Unsat::Diseq(c)) } else { Ok(()) };
        }
        if !emod(&c.p.k, &c.p.gcd_coeffs_nat()).is_zero() {
            return Ok(());
        }
        let k = c.p.gcd_coeffs(&c.p.k);
        let c = if k.is_one() { c } else { Arc::new(DiseqC { p: c.p.div(&k), h: DiseqH::DivCoeffs(c) }) };
        let x = c.p.mons[0].1;
        let s = &mut g.g.cutsat;
        // `findLe`.
        let found = |cs: &[Arc<LeC>]| cs.iter().find(|d| c.p == d.p || c.p.is_neg_eq(&d.p)).cloned();
        if let Some(d) = found(&s.lowers[x as usize]).or_else(|| found(&s.uppers[x as usize])) {
            s.erase_le(&d);
            return self.cut_assert_le(g, LeC { p: d.p.add_const(&BigInt::one()), h: LeH::OfLeDiseq(d, c) });
        }
        s.update_occs(&c.p);
        s.diseqs[x as usize].push(c.clone());
        if c.p.eval(&s.assignment).is_some_and(|v| v.num.is_zero()) {
            s.reset_from(x);
        }
        Ok(())
    }

    // `EqCnstr`.

    /// `EqCnstr.applySubsts`.
    fn cut_subst_eq(&mut self, g: &Grind, c: EqC) -> R<EqC> {
        self.with_inc_rec_depth(|me| {
            let Some((x, c1, p)) = g.g.cutsat.subst_var(&c.p) else { return Ok(c) };
            me.cut_subst_eq(g, EqC { p, h: EqH::Subst(x, c1, Arc::new(c)) })
        })
    }

    /// `updateDvdCnstr`, `updateLowers`, `updateUppers` and `updateDiseqs`: `x` replaced in the constraints of `y`.
    fn cut_update_at(&mut self, g: &mut Grind, a: &BigInt, x: Var, c: &Arc<EqC>, y: Var) -> R<()> {
        let i = y as usize;
        if let Some(d) = g.g.cutsat.dvds[i].clone() {
            let b = d.p.coeff(x);
            if !b.is_zero() {
                g.g.cutsat.dvds[i] = None;
                self.cut_assert_dvd(g, subst_dvd(a, x, c, &b, d))?;
            }
        }
        for lower in [true, false] {
            if self.cut_done(g) {
                break;
            }
            let s = &mut g.g.cutsat;
            for (b, d) in split(if lower { &mut s.lowers[i] } else { &mut s.uppers[i] }, x, |c| &c.p) {
                self.cut_assert_le(g, subst_le(a, x, c, &b, d))?;
                if self.cut_done(g) {
                    break;
                }
            }
        }
        if self.cut_done(g) {
            return Ok(());
        }
        for (b, d) in split(&mut g.g.cutsat.diseqs[i], x, |c| &c.p) {
            self.cut_assert_diseq(g, subst_diseq(a, x, c, &b, d))?;
            if self.cut_done(g) {
                break;
            }
        }
        Ok(())
    }

    /// `updateElimEqs`.
    fn cut_update_elim(&mut self, g: &mut Grind, a: &BigInt, x: Var, c: &Arc<EqC>, y: Var) -> R<()> {
        if self.cut_done(g) {
            return Ok(());
        }
        let Some(c2) = g.g.cutsat.elim_eqs[y as usize].clone() else { return Ok(()) };
        let b = c2.p.coeff(x);
        if b.is_zero() {
            return Ok(());
        }
        let p = c2.p.mul(a).combine(&c.p.mul(&-b));
        g.g.cutsat.elim_eqs[y as usize] = Some(Arc::new(EqC { p, h: EqH::Subst(x, c2, c.clone()) }));
        self.cut_propagate_occs(g, y)
    }

    /// `EqCnstr.assert`.
    pub(super) fn cut_assert_eq(&mut self, g: &mut Grind, c: EqC) -> R<()> {
        if self.cut_done(g) {
            return Ok(());
        }
        let c = Arc::new(self.cut_subst_eq(g, norm_eq(c))?);
        if c.p.is_num() {
            return if c.p.k.is_zero() { Ok(()) } else { self.cut_conflict(g, Unsat::Eq(c)) };
        }
        let k = c.p.gcd_coeffs_nat();
        if emod(&c.p.k, &k).is_positive() {
            return self.cut_conflict(g, Unsat::Eq(c));
        }
        let c = if k.is_one() { c } else { Arc::new(EqC { p: c.p.div(&k), h: EqH::DivCoeffs(c) }) };
        let Some((k, x)) = c.p.pick() else { return Err(unexpected("equality")) };
        let s = &mut g.g.cutsat;
        if c.p.eval(&s.assignment).is_some_and(|v| !v.num.is_zero()) {
            s.reset_from(x);
        }
        s.elim_eqs[x as usize] = Some(c.clone());
        s.elim_stack.push(x);
        // `updateOccs`.
        let ys = std::mem::take(&mut s.occurs[x as usize]);
        self.cut_update_at(g, &k, x, &c, x)?;
        for y in ys {
            self.cut_update_at(g, &k, x, &c, y)?;
            self.cut_update_elim(g, &k, x, &c, y)?;
        }
        // `updateOccsForElimEq`.
        for (_, y) in &c.p.mons {
            if *y != x {
                g.g.cutsat.occurs[*y as usize].insert(x);
            }
        }
        if self.cut_done(g) {
            return Ok(());
        }
        if !k.magnitude().is_one() {
            let mut p = c.p.clone();
            p.insert(-&k, x);
            self.cut_assert_dvd(g, DvdC { d: k.abs(), p, h: DvdH::OfEq(x, c) })?;
        }
        if self.cut_done(g) {
            return Ok(());
        }
        self.cut_propagate_occs(g, x)
    }

    // Nonlinear terms whose parts become constants.

    /// `propagateNonlinearTerms`.
    fn cut_propagate_occs(&mut self, g: &mut Grind, y: Var) -> R<()> {
        let Some(occs) = g.g.cutsat.nonlinear.get(&y).cloned() else { return Ok(()) };
        let mut rest = vec![];
        for x in occs {
            if !self.cut_propagate_nonlinear(g, y, x)? {
                rest.push(x);
            }
        }
        g.g.cutsat.nonlinear.insert(y, rest);
        Ok(())
    }

    /// `propagateNonlinearTerm`.
    pub(super) fn cut_propagate_nonlinear(&mut self, g: &mut Grind, y: Var, x: Var) -> R<bool> {
        if g.g.cutsat.var_const(y).is_none() {
            return Ok(false);
        }
        let n = g.n;
        let e = g.g.cutsat.vars[x as usize];
        if self.gr_args(e, n.hmul, 6).is_some() {
            return self.cut_propagate_mul(g, x, e);
        }
        for (op, chain) in [(n.hdiv, INT_DIV), (n.hmod, INT_MOD)] {
            if let Some((a, b)) = self.cut_bin(e, op, &chain) {
                return self.cut_propagate_div(g, x, e, a, b, op == n.hdiv);
            }
        }
        match self.cut_bin(e, n.hpow, &INT_POW) {
            Some((a, b)) => self.cut_propagate_pow(g, x, a, b),
            None => Ok(false),
        }
    }

    /// `propagateNonlinearMul`.
    fn cut_propagate_mul(&mut self, g: &mut Grind, x: Var, e: Expr) -> R<bool> {
        let (mut a, mut k, mut cs, mut n) = (None, BigInt::one(), vec![], 0);
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if let Some((l, r)) = self.cut_bin(e, g.n.hmul, &INT_MUL) {
                todo.extend([r, l]);
            } else if let Some((v, c)) = g.g.cutsat.expr_const(e) {
                k *= &v;
                cs.push((e, v, c));
            } else {
                a = a.or(Some(e));
                n += 1;
            }
        }
        let c = if k.is_zero() || n == 0 {
            EqC { p: IPoly::cons(BigInt::one(), x, &IPoly::num(-k)), h: EqH::Mul(None, cs) }
        } else {
            let (1, Some(a)) = (n, a) else { return Ok(false) };
            let y = self.cut_var(g, a)?;
            EqC { p: IPoly::cons(BigInt::one(), x, &IPoly::cons(-k, y, &IPoly::num(BigInt::zero()))), h: EqH::Mul(Some(a), cs) }
        };
        self.cut_assert_eq(g, c)?;
        Ok(true)
    }

    /// `propagateNonlinearDiv` and `propagateNonlinearMod`.
    fn cut_propagate_div(&mut self, g: &mut Grind, x: Var, e: Expr, a: Expr, b: Expr, div: bool) -> R<bool> {
        let Some((k, c)) = g.g.cutsat.expr_const(b) else { return Ok(false) };
        let (rest, y) = match self.cut_int(g, a) {
            Some(a) => (IPoly::num(-if div { ediv(&a, &k) } else { emod(&a, &k) }), None),
            None => {
                let l = self.mk_int_lit(&k);
                let t = if div { self.cut_mk_div(a, l) } else { self.cut_mk_mod(a, l) };
                let t = self.gr_share(g, t)?;
                let gen_ = g.g.generation(e);
                self.gr_internalize(g, t, gen_, None)?;
                let y = self.cut_var(g, t)?;
                (IPoly::var(y).mul(&BigInt::from(-1)), Some(y))
            }
        };
        let p = IPoly::cons(BigInt::one(), x, &rest);
        self.cut_assert_eq(g, EqC { p, h: if div { EqH::Div(k, y, c) } else { EqH::Mod(k, y, c) } })?;
        Ok(true)
    }

    /// `propagateNonlinearPow`.
    fn cut_propagate_pow(&mut self, g: &mut Grind, x: Var, a: Expr, b: Expr) -> R<bool> {
        let (ka, ca) = match self.cut_int(g, a) {
            Some(k) => (k, None),
            None => match g.g.cutsat.expr_const(a) {
                Some((k, c)) => (k, Some(c)),
                None => return Ok(false),
            },
        };
        let (kb, cb) = match self.cut_nat(g, b) {
            Some(k) => (BigInt::from(k), None),
            None => {
                let (b2, _) = self.cut_nat_var(g, b)?;
                match g.g.cutsat.expr_const(b2) {
                    Some((k, c)) => (k.max(BigInt::zero()), Some(c)),
                    None => return Ok(false),
                }
            }
        };
        let Some(kb) = u32::try_from(&kb).ok().filter(|k| *k <= g.cfg.exp) else { return Ok(false) };
        let k = Pow::pow(&ka, kb);
        let p = IPoly::cons(BigInt::one(), x, &IPoly::num(-k));
        self.cut_assert_eq(g, EqC { p, h: EqH::Pow(ka, ca, kb, cb) })?;
        Ok(true)
    }
}
