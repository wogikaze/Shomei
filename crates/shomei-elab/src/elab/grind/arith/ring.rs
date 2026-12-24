//! The solver of commutative rings (`Lean/Meta/Tactic/Grind/Arith/CommRing`): the equations are completed to a Gröbner
//! basis, the disequalities and the terms are simplified with it. (Semi)rings without commutativity are only normalized.
#![forbid(unsafe_code)]
use super::alg::{Alg, Op};
use super::poly::{Mon, Poly, PolyCx, RE, Var, gcd_ext};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::grind::canon::int_mod;
use crate::elab::grind::solvers::Checked;
use crate::elab::grind::{Grind, Solver, Todo};
use crate::expr::Expr;
use crate::meta::{Ex, R, err};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::sync::Arc;

/// `EqCnstr`: the polynomial is zero.
#[derive(Debug)]
pub(in crate::elab) struct EqC {
    pub p: Poly,
    pub h: EqH,
    pub sugar: u64,
    pub id: u32,
}

/// `EqCnstrProof`.
#[derive(Clone, Debug)]
pub(in crate::elab) enum EqH {
    Core(Expr, Expr, RE, RE),
    /// The equation of a semiring, and both sides in its envelope.
    CoreS(Expr, Expr, RE, RE, RE, RE),
    Superpose(BigInt, Mon, Arc<EqC>, BigInt, Mon, Arc<EqC>),
    Simp(BigInt, Arc<EqC>, BigInt, Mon, Arc<EqC>),
    Mul(BigInt, Arc<EqC>),
    Div(BigInt, Arc<EqC>),
    Gcd(BigInt, BigInt, Arc<EqC>, Arc<EqC>),
    NumEq0(BigInt, Arc<EqC>, Arc<EqC>),
}

/// `PolyDerivation`: how a polynomial was simplified.
#[derive(Clone, Debug)]
pub(in crate::elab) enum Deriv {
    Input(Poly),
    Step(Poly, BigInt, Arc<Deriv>, BigInt, Mon, Arc<EqC>),
    NormEq0(Poly, Arc<Deriv>, Arc<EqC>),
}

impl Deriv {
    pub fn p(&self) -> &Poly {
        match self {
            Deriv::Input(p) | Deriv::Step(p, ..) | Deriv::NormEq0(p, ..) => p,
        }
    }
    /// `getMultiplier`.
    pub fn multiplier(&self) -> BigInt {
        let mut d = self;
        let mut k = BigInt::one();
        loop {
            match d {
                Deriv::Input(_) => return k,
                Deriv::Step(_, k1, e, ..) => {
                    k *= k1;
                    d = e;
                }
                Deriv::NormEq0(_, e, _) => d = e,
            }
        }
    }
}

/// `DiseqCnstr`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct Diseq {
    pub lhs: Expr,
    pub rhs: Expr,
    pub rl: RE,
    pub rr: RE,
    pub d: Arc<Deriv>,
    pub semiring: Option<(RE, RE)>,
}

/// `RingState` and `SemiringState`: the variables, and the terms read.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct Vars {
    pub vars: Vec<Expr>,
    pub var_of: FxHashMap<Expr, Var>,
    pub denote: FxHashMap<Expr, RE>,
}

/// `CommRingState`.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct Ring {
    pub v: Vars,
    entries: Vec<(Expr, RE)>,
    next_id: u32,
    queue: BTreeMap<(u64, u64, u32), Arc<EqC>>,
    basis: Vec<Arc<EqC>>,
    diseqs: Vec<Diseq>,
    recheck: bool,
    inv_set: FxHashSet<Expr>,
    pow_identity_vars: usize,
    num_eq0: Option<Arc<EqC>>,
    num_eq0_updated: bool,
}

/// `CommRing.State`.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct RingState {
    rings: Vec<Ring>,
    nc_rings: Vec<Vars>,
    semirings: Vec<Vars>,
    nc_semirings: Vec<Vars>,
    alg_of: FxHashMap<Expr, Alg>,
    steps: u64,
}

fn at<T: Default + Clone>(v: &mut Vec<T>, i: usize) -> &mut T {
    if v.len() <= i {
        v.resize(i + 1, T::default());
    }
    &mut v[i]
}

impl RingState {
    pub fn vars_mut(&mut self, a: Alg) -> &mut Vars {
        match a {
            Alg::CommRing(i) => &mut at(&mut self.rings, i).v,
            Alg::Ring(i) => at(&mut self.nc_rings, i),
            Alg::CommSemiring(i) => at(&mut self.semirings, i),
            Alg::Semiring(i) => at(&mut self.nc_semirings, i),
        }
    }
    /// The variables of an algebra some term of which was read.
    pub fn vars(&self, a: Alg) -> &Vars {
        match a {
            Alg::CommRing(i) => &self.rings[i].v,
            Alg::Ring(i) => &self.nc_rings[i],
            Alg::CommSemiring(i) => &self.semirings[i],
            Alg::Semiring(i) => &self.nc_semirings[i],
        }
    }
    pub fn set_alg(&mut self, e: Expr, a: Alg) {
        self.alg_of.entry(e).or_insert(a);
    }
    fn ring(&mut self, i: usize) -> &mut Ring {
        at(&mut self.rings, i)
    }
    /// The algebra both terms are of.
    fn same(&self, a: Expr, b: Expr) -> Option<Alg> {
        let x = *self.alg_of.get(&a)?;
        (self.alg_of.get(&b) == Some(&x)).then_some(x)
    }
}

/// `SimpResult`.
struct Simp {
    p: Poly,
    k1: BigInt,
    k2: BigInt,
    m2: Mon,
}

fn depth_error() -> Ex {
    Ex::error("maximum recursion depth has been reached")
}

/// `Poly.simpM?`: `p1` with its first term that `p2`'s leading one divides replaced.
fn simp(cx: &PolyCx, p1: &Poly, p2: &Poly, check: bool) -> R<Option<Simp>> {
    let Some((lc, lm)) = p2.terms.first() else { return Ok(None) };
    let Some(i) = p1.terms.iter().position(|(k, m)| lm.divides(m) && (!check || (k % lc).is_zero())) else { return Ok(None) };
    let (k, m) = &p1.terms[i];
    let m2 = m.div(lm);
    let g = k.abs().gcd(&lc.abs());
    let (k1, k2) = (lc / &g, -k / &g);
    let rest = Poly { terms: p1.terms[i + 1..].to_vec(), k: p1.k.clone() };
    let mut p = cx.combine(&cx.mul_mon(&p2.tail(), &k2, &m2), &cx.mul_const(&rest, &k1)).ok_or_else(depth_error)?;
    let mut terms: Vec<(BigInt, Mon)> = Vec::with_capacity(i + p.terms.len());
    for (k, m) in &p1.terms[..i] {
        let mut k = k * &k1;
        if let Some(c) = &cx.char_ {
            k = int_mod(&k, c);
            if k.is_zero() {
                continue;
            }
        }
        terms.push((k, m.clone()));
    }
    terms.append(&mut p.terms);
    p.terms = terms;
    Ok(Some(Simp { p, k1, k2, m2 }))
}

impl<C: Core> Elab<C> {
    fn ring_max_steps(&self, g: &Grind) -> bool {
        g.g.ring.steps >= g.cfg.ring_steps as u64
    }
    fn ring_no_zero_div(&self, g: &Grind, r: usize) -> bool {
        g.arith.rings[r].no_zero_div.is_some()
    }

    // `Internalize`.

    /// `getType?`.
    fn ring_type(&self, g: &Grind, e: Expr) -> Option<Expr> {
        let st = self.m.st_ref();
        let (f, a) = st.app_args(e);
        let c = st.const_name(f)?;
        let n = &g.n;
        match a.len() {
            6 if c == n.hadd || c == n.hsub || c == n.hmul => Some(a[0]),
            6 if c == n.hsmul => (st.is_const_of(a[0], n.nat) || st.is_const_of(a[0], n.int)).then_some(a[1]),
            6 if c == n.hpow => st.is_const_of(a[1], n.nat).then_some(a[0]),
            3 if c == n.neg || c == n.of_nat || c == n.nat_cast || c == n.int_cast => Some(a[0]),
            _ => None,
        }
    }

    /// `CommRing.internalize`.
    pub(in crate::elab) fn ring_internalize(&mut self, g: &mut Grind, e: Expr, parent: Option<Expr>) -> R<()> {
        if !g.cfg.ring {
            return Ok(());
        }
        if parent.is_some_and(|p| self.ga_is_module_parent(g, p)) {
            return Ok(());
        }
        let n = g.n;
        if let Some(a) = self.gr_args(e, n.inv, 3) {
            if let Some(Alg::CommRing(r)) = self.ga_classify(g, a[0])? {
                self.cring_inv(g, r, e, a[1], a[2])?;
            }
            return Ok(());
        }
        let Some(ty) = self.ring_type(g, e) else { return Ok(()) };
        if let Some(p) = parent {
            if self.ring_type(g, p).is_some() {
                return Ok(());
            }
            let (f, a) = self.m.st_ref().app_args(p);
            if let Some(c) = self.m.st_ref().const_name(f) {
                if a.len() == 6 && (c == n.hdiv || c == n.hmod) {
                    return Ok(());
                }
                if a.len() == 4 && (c == n.le || c == n.lt) && (self.m.st_ref().is_const_of(ty, n.int) || self.m.st_ref().is_const_of(ty, n.nat)) {
                    return Ok(());
                }
            }
        }
        let Some(a) = self.ga_classify(g, ty)? else { return Ok(()) };
        let Some(re) = self.ga_reify(g, a, e, true)? else { return Ok(()) };
        g.g.ring.set_alg(e, a);
        self.gr_mark_term(g, Solver::Ring, e)?;
        g.g.ring.vars_mut(a).denote.insert(e, re.clone());
        if let Alg::CommRing(r) = a {
            g.g.ring.ring(r).entries.push((e, re));
            self.ring_pow_identity(g, r)?;
        }
        Ok(())
    }

    /// `toInt?`.
    fn ring_int(&mut self, g: &mut Grind, r: usize, e: Expr) -> R<Option<BigInt>> {
        if let Some(a) = self.gr_args(e, g.n.neg, 3) {
            let f = self.ga_fn(g, Alg::CommRing(r), Op::Neg)?;
            if !matches!(self.m.st_ref().get(f), crate::expr::E::App(_, i) if i == a[1]) {
                return Ok(None);
            }
            return Ok(self.ring_nat(g, a[2]).filter(|v| !v.is_zero()).map(|v| -v));
        }
        Ok(self.ring_nat(g, e))
    }
    fn ring_nat(&mut self, g: &Grind, e: Expr) -> Option<BigInt> {
        let a = self.gr_args(e, g.n.of_nat, 3)?;
        // `Meta.getNatValue?` of the literal.
        self.sym_raw_nat(a[1]).or_else(|| self.sym_nat_value(&g.sym, a[1])).map(BigInt::from)
    }

    pub(in crate::elab) fn ring_eq(&mut self, g: &Grind, a: Alg, x: Expr, y: Expr) -> Expr {
        let rec = g.arith.rec(a);
        let (ty, u) = (rec.ty, rec.u);
        let u = self.m.st().lv.succ(u);
        self.mk_const_app("Eq", &[u], &[ty, x, y])
    }

    /// `pushInvFact`.
    fn ring_inv_fact(&mut self, g: &mut Grind, prop: Expr, proof: Expr) -> R<()> {
        let prop = self.ga_canon(g, prop)?;
        let proof = self.ga_hint(proof, prop);
        g.g.todo.push(Todo::Fact { prop, proof, generation: 0 });
        Ok(())
    }

    /// `mkExpectedPropHint`.
    pub(in crate::elab) fn ga_hint(&mut self, proof: Expr, prop: Expr) -> Expr {
        self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[prop, proof])
    }

    /// `pushNewFact`.
    pub(in crate::elab) fn ga_push_fact(&mut self, g: &mut Grind, proof: Expr) -> R<()> {
        let prop = self.m.infer(proof)?;
        self.gr_push_new_fact(g, prop, proof, 0)
    }

    /// `processInv`.
    fn cring_inv(&mut self, g: &mut Grind, r: usize, e: Expr, inst: Expr, a: Expr) -> R<()> {
        let alg = Alg::CommRing(r);
        let Some(field) = g.arith.rings[r].field else { return Ok(()) };
        let f = self.ga_fn(g, alg, Op::Inv)?;
        if !matches!(self.m.st_ref().get(f), crate::expr::E::App(_, i) if i == inst) {
            return Ok(());
        }
        if !g.g.ring.ring(r).inv_set.insert(a) {
            return Ok(());
        }
        let rec = &g.arith.rings[r];
        let (ty, u) = (rec.ty, rec.u);
        let char_ = rec.char_.clone();
        if let Some(k) = self.ring_int(g, r, a)? {
            if k.is_zero() {
                let h = self.mk_const_app("Lean.Grind.Field.inv_zero", &[u], &[ty, field]);
                self.gr_push_eq(g, e, a, h);
                return Ok(());
            }
            if let Some((ci, c)) = char_ {
                let kx = self.ga_int(&k);
                let rfl = self.gr_eager_true();
                let cx = self.m.mk_nat_big(c.magnitude().clone());
                if !c.is_zero() && int_mod(&k, &c).is_zero() {
                    let zero = self.ga_num(g, alg, &BigInt::zero())?;
                    let want = self.ring_eq(g, alg, e, zero);
                    let h = self.mk_const_app("Lean.Grind.CommRing.inv_zero_eqC", &[u], &[ty, cx, field, ci, kx, rfl]);
                    return self.ring_inv_fact(g, want, h);
                }
                let m = self.ga_app(g, alg, Op::Mul, &[a, e])?;
                let one = self.ga_num(g, alg, &BigInt::one())?;
                let want = self.ring_eq(g, alg, m, one);
                let h = if c.is_zero() {
                    self.mk_const_app("Lean.Grind.CommRing.inv_int_eq", &[u], &[ty, field, ci, kx, rfl])
                } else {
                    self.mk_const_app("Lean.Grind.CommRing.inv_int_eqC", &[u], &[ty, cx, field, ci, kx, rfl])
                };
                return self.ring_inv_fact(g, want, h);
            }
        }
        let h = self.mk_const_app("Lean.Grind.CommRing.inv_split", &[u], &[ty, field, a]);
        self.ga_push_fact(g, h)
    }

    /// `processPowIdentityVars`.
    fn ring_pow_identity(&mut self, g: &mut Grind, r: usize) -> R<()> {
        let rec = &g.arith.rings[r];
        let Some((inst, cs, p)) = rec.pow_identity.clone() else { return Ok(()) };
        let (ty, u) = (rec.ty, rec.u);
        let st = g.g.ring.ring(r);
        let vars = st.v.vars[st.pow_identity_vars..].to_vec();
        st.pow_identity_vars = st.v.vars.len();
        let p = self.sym_mk_nat_lit(p.magnitude().clone());
        for x in vars {
            let h = self.mk_const_app("Lean.Grind.PowIdentity.pow_eq", &[u], &[ty, cs, p, inst, x]);
            self.ga_push_fact(g, h)?;
        }
        Ok(())
    }

    // `EqCnstr`.

    /// `mkEqCnstr`.
    fn ring_mk(&mut self, g: &mut Grind, r: usize, p: Poly, h: EqH) -> EqC {
        let st = g.g.ring.ring(r);
        let id = st.next_id;
        st.next_id += 1;
        EqC { sugar: p.degree(), p, h, id }
    }

    /// `toRingExpr?` and `toSemiringExpr?`.
    fn ring_re(&self, g: &Grind, a: Alg, e: Expr) -> Option<RE> {
        let v = g.g.ring.vars(a);
        v.denote.get(&e).cloned().or_else(|| v.var_of.get(&e).map(|&x| RE::Var(x)))
    }

    /// `Poly.findSimp?`.
    fn ring_find(&self, g: &Grind, r: usize, p: &Poly, check: bool) -> Option<Arc<EqC>> {
        let any = !check || self.ring_no_zero_div(g, r);
        let basis = &g.g.ring.rings[r].basis;
        p.terms.iter().find_map(|(k, m)| basis.iter().find(|c| (any || (k % c.p.lc()).is_zero()) && c.p.divides(m)).cloned())
    }

    fn ring_simp(&self, g: &Grind, r: usize, p1: &Poly, p2: &Poly, check: bool) -> R<Option<Simp>> {
        let cx = self.ga_cx(g, Alg::CommRing(r));
        simp(&cx, p1, p2, check && !self.ring_no_zero_div(g, r))
    }

    /// `PolyDerivation.simplify`.
    fn ring_simplify_deriv(&mut self, g: &mut Grind, r: usize, mut d: Arc<Deriv>, check: bool) -> R<Arc<Deriv>> {
        loop {
            if let Some(c) = g.g.ring.ring(r).num_eq0.clone()
                && let Some(k) = c.p.as_num()
            {
                let p = d.p().norm_eq0(&k.abs());
                if p != *d.p() {
                    d = Arc::new(Deriv::NormEq0(p, d, c));
                }
            }
            if self.ring_max_steps(g) {
                return Ok(d);
            }
            let Some(c) = self.ring_find(g, r, d.p(), check) else { return Ok(d) };
            let Some(s) = self.ring_simp(g, r, d.p(), &c.p, check)? else { return Ok(d) };
            self.cring_tick(g, &s.p)?;
            d = Arc::new(Deriv::Step(s.p, s.k1, d, s.k2, s.m2, c));
        }
    }

    fn cring_tick(&mut self, g: &mut Grind, p: &Poly) -> R<()> {
        g.g.ring.steps += p.terms.len() as u64;
        if !self.m.check_system() {
            return Err(self.m.limit_error("ring"));
        }
        Ok(())
    }

    /// `simplifyWithCore`.
    fn ring_simplify_with(&mut self, g: &mut Grind, r: usize, c: &Arc<EqC>, d: &Arc<EqC>, check: bool) -> R<Option<Arc<EqC>>> {
        let Some(s) = self.ring_simp(g, r, &c.p, &d.p, check)? else { return Ok(None) };
        self.cring_tick(g, &s.p)?;
        Ok(Some(Arc::new(EqC { p: s.p, h: EqH::Simp(s.k1, c.clone(), s.k2, s.m2, d.clone()), sugar: c.sugar, id: c.id })))
    }

    /// `EqCnstr.simplify`.
    fn ring_simplify(&mut self, g: &mut Grind, r: usize, mut c: Arc<EqC>) -> R<Arc<EqC>> {
        loop {
            if let Some(n) = g.g.ring.ring(r).num_eq0.clone()
                && let Some(k) = n.p.as_num()
            {
                let k = k.abs();
                let p = c.p.norm_eq0(&k);
                if p != c.p {
                    c = Arc::new(EqC { p, sugar: c.sugar, id: c.id, h: EqH::NumEq0(k, n, c) });
                }
            }
            if self.ring_max_steps(g) {
                return Ok(c);
            }
            let Some(d) = self.ring_find(g, r, &c.p, true) else { return Ok(c) };
            match self.ring_simplify_with(g, r, &c, &d, true)? {
                Some(e) => c = e,
                None => return Ok(c),
            }
        }
    }

    /// `EqCnstr.checkConstant`.
    fn ring_check_constant(&mut self, g: &mut Grind, r: usize, c: &Arc<EqC>) -> R<bool> {
        let Some(n) = c.p.as_num() else { return Ok(false) };
        if n.is_zero() {
            return Ok(true);
        }
        let rec = &g.arith.rings[r];
        if rec.char_.is_some() || n.abs().is_one() && rec.field.is_some() {
            self.ring_unsat(g, r, c)?;
            return Ok(true);
        }
        let mut n = n.clone();
        let mut c = c.clone();
        if n.is_negative() {
            n = -n;
            c = Arc::new(EqC { p: Poly::num(n.clone()), sugar: c.sugar, id: c.id, h: EqH::Mul(-BigInt::one(), c) });
        }
        if let Some(d) = g.g.ring.ring(r).num_eq0.clone() {
            let m = d.p.k.clone();
            let (q, a, b) = gcd_ext(&n, &m);
            if q == m {
                return Ok(true);
            }
            c = Arc::new(EqC { p: Poly::num(q), sugar: c.sugar, id: c.id, h: EqH::Gcd(a, b, c, d) });
        }
        let st = g.g.ring.ring(r);
        st.num_eq0 = Some(c);
        st.num_eq0_updated = true;
        Ok(true)
    }

    /// `simplifyAndCheck`.
    fn ring_simplify_check(&mut self, g: &mut Grind, r: usize, c: Arc<EqC>) -> R<Option<Arc<EqC>>> {
        let c = self.ring_simplify(g, r, c)?;
        Ok(if self.ring_check_constant(g, r, &c)? { None } else { Some(c) })
    }

    /// `addToQueue`.
    fn ring_queue(&mut self, g: &mut Grind, r: usize, c: Arc<EqC>) -> R<()> {
        if self.ring_max_steps(g) || self.ring_check_constant(g, r, &c)? || c.p.degree() >= g.cfg.ring_max_degree as u64 {
            return Ok(());
        }
        g.g.ring.ring(r).queue.insert((c.sugar, c.p.degree(), c.id), c);
        Ok(())
    }

    /// `superposeWith`.
    fn ring_superpose(&mut self, g: &mut Grind, r: usize, c: &Arc<EqC>) -> R<()> {
        if self.ring_max_steps(g) || c.p.terms.is_empty() {
            return Ok(());
        }
        let cx = self.ga_cx(g, Alg::CommRing(r));
        for d in g.g.ring.ring(r).basis.clone() {
            if d.p.terms.is_empty() || !c.p.terms[0].1.shares_var(&d.p.terms[0].1) {
                continue;
            }
            let s = cx.spol(&c.p, &d.p).ok_or_else(depth_error)?;
            let e = self.ring_mk(g, r, s.spol, EqH::Superpose(s.k1, s.m1, c.clone(), s.k2, s.m2, d));
            self.ring_queue(g, r, Arc::new(e))?;
        }
        Ok(())
    }

    /// `toMonic`.
    fn ring_monic(&mut self, g: &Grind, r: usize, c: Arc<EqC>) -> Arc<EqC> {
        let k = c.p.lc().clone();
        if k.is_one() {
            return c;
        }
        let new = |p: Poly, h: EqH| Arc::new(EqC { p, h, sugar: c.sugar, id: c.id });
        if let Some((_, ch)) = g.arith.rings[r].nonzero_char() {
            let (q, a, _) = gcd_ext(&k, ch);
            if q.is_one() {
                let a = if a.is_negative() { int_mod(&a, ch) } else { a };
                return new(c.p.mul_const_c(&a, ch), EqH::Mul(a, c.clone()));
            }
        }
        if self.ring_no_zero_div(g, r) {
            let q = c.p.gcd_coeffs();
            if !q.is_one() {
                let q = if k.is_negative() { -q } else { q };
                return new(c.p.div_const(&q), EqH::Div(q, c.clone()));
            }
        }
        if k.is_negative() {
            let k = -BigInt::one();
            return new(c.p.mul_const(&k), EqH::Mul(k, c.clone()));
        }
        c
    }

    /// `simplifyBasis`.
    fn ring_simplify_basis(&mut self, g: &mut Grind, r: usize, c: &Arc<EqC>) -> R<()> {
        let Some((_, m)) = c.p.terms.first() else { return Ok(()) };
        let basis = g.g.ring.ring(r).basis.clone();
        let mut kept = Vec::with_capacity(basis.len());
        for d in basis {
            if d.p.terms.first().is_some_and(|t| m.divides(&t.1))
                && let Some(mut e) = self.ring_simplify_with(g, r, &d, c, true)?
            {
                while let Some(f) = self.ring_simplify_with(g, r, &e, c, true)? {
                    e = f;
                }
                if !self.ring_check_constant(g, r, &e)? {
                    self.ring_queue(g, r, e)?;
                }
            } else {
                kept.push(d);
            }
        }
        g.g.ring.ring(r).basis = kept;
        Ok(())
    }

    /// `addToBasisAfterSimp`.
    fn ring_add_basis(&mut self, g: &mut Grind, r: usize, c: Arc<EqC>) -> R<()> {
        let c = self.ring_monic(g, r, c);
        self.ring_simplify_basis(g, r, &c)?;
        self.ring_superpose(g, r, &c)?;
        let lm = c.p.lm();
        let st = g.g.ring.ring(r);
        let i = st.basis.iter().position(|d| lm.grevlex(&d.p.lm()) == Ordering::Greater).unwrap_or(st.basis.len());
        st.basis.insert(i, c);
        st.recheck = true;
        Ok(())
    }

    /// `checkNumEq0Updated`.
    fn ring_num_updated(&mut self, g: &mut Grind, r: usize) -> R<()> {
        let st = g.g.ring.ring(r);
        if st.num_eq0_updated {
            st.num_eq0_updated = false;
            for c in std::mem::take(&mut st.basis) {
                self.ring_queue(g, r, c)?;
            }
        }
        Ok(())
    }

    /// `addNewEq`.
    fn ring_add_eq(&mut self, g: &mut Grind, r: usize, c: EqC) -> R<()> {
        let done = (|| {
            let Some(c) = self.ring_simplify_check(g, r, Arc::new(c))? else { return Ok(()) };
            if c.p.degree() == 1 { self.ring_add_basis(g, r, c) } else { self.ring_queue(g, r, c) }
        })();
        self.ring_num_updated(g, r)?;
        done
    }

    /// `EqCnstr.addToBasis`.
    fn ring_add_queued(&mut self, g: &mut Grind, r: usize, c: Arc<EqC>) -> R<()> {
        if c.p.degree() >= g.cfg.ring_max_degree as u64 {
            return Ok(());
        }
        let done = (|| match self.ring_simplify_check(g, r, c)? {
            Some(c) => self.ring_add_basis(g, r, c),
            None => Ok(()),
        })();
        self.ring_num_updated(g, r)?;
        done
    }

    /// `addNewDiseq`.
    fn ring_add_diseq(&mut self, g: &mut Grind, r: usize, mut c: Diseq) -> R<()> {
        c.d = self.ring_simplify_deriv(g, r, c.d, true)?;
        if let Some(k) = c.d.p().as_num() {
            if k.is_zero() {
                self.ring_diseq_unsat(g, r, &c)?;
            }
            return Ok(());
        }
        g.g.ring.ring(r).diseqs.push(c);
        Ok(())
    }

    /// `denoteAsRingExpr`: a semiring's expression in its envelope.
    fn ring_of_semiring(&mut self, g: &mut Grind, s: usize, e: &RE, gen_: u32) -> R<Expr> {
        let r = self.ring_of_semiring_go(g, s, e, gen_)?;
        self.gr_share(g, r)
    }
    fn ring_of_semiring_go(&mut self, g: &mut Grind, s: usize, e: &RE, gen_: u32) -> R<Expr> {
        let ring = Alg::CommRing(g.arith.semirings[s].ring_id);
        let (op, a, b) = match e {
            RE::Num(k) | RE::NatCast(k) => return self.ga_num(g, ring, k),
            RE::Var(x) => {
                let x = g.g.ring.vars(Alg::CommSemiring(s)).vars[*x as usize];
                let e = self.ga_app(g, Alg::CommSemiring(s), Op::ToQ, &[x])?;
                let e = self.gr_share(g, e)?;
                self.gr_internalize(g, e, gen_, None)?;
                return Ok(e);
            }
            RE::Pow(a, k) => {
                let a = self.ring_of_semiring_go(g, s, a, gen_)?;
                let k = self.ga_nat_lit(*k);
                return self.ga_app(g, ring, Op::Pow, &[a, k]);
            }
            RE::Add(a, b) => (Op::Add, a, b),
            RE::Mul(a, b) => (Op::Mul, a, b),
            RE::Neg(_) | RE::Sub(..) | RE::IntCast(_) => return err("internal error: ring operation in semiring expression"),
        };
        let (a, b) = (self.ring_of_semiring_go(g, s, a, gen_)?, self.ring_of_semiring_go(g, s, b, gen_)?);
        self.ga_app(g, ring, op, &[a, b])
    }

    /// An (in)equation of a commutative semiring in its envelope: both sides there, and their difference.
    #[expect(clippy::type_complexity)]
    fn ring_lift(&mut self, g: &mut Grind, s: usize, a: Expr, b: Expr) -> R<Option<(usize, RE, RE, RE, RE, Poly)>> {
        let alg = Alg::CommSemiring(s);
        let (Some(sa), Some(sb)) = (self.ring_re(g, alg, a), self.ring_re(g, alg, b)) else { return Ok(None) };
        let (ga, gb) = (g.g.generation(a), g.g.generation(b));
        let lhs = self.ring_of_semiring(g, s, &sa, ga)?;
        let rhs = self.ring_of_semiring(g, s, &sb, gb)?;
        let r = g.arith.semirings[s].ring_id;
        let ring = Alg::CommRing(r);
        let Some(ra) = self.ga_reify(g, ring, lhs, false)? else { return Ok(None) };
        let Some(rb) = self.ga_reify(g, ring, rhs, false)? else { return Ok(None) };
        let Some(p) = self.ga_cx(g, ring).of_re(&RE::sub(&ra, &rb)) else { return Ok(None) };
        Ok(Some((r, sa, sb, ra, rb, p)))
    }

    /// `CommRing.processNewEq`.
    pub(in crate::elab) fn ring_new_eq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        if a == b {
            return Ok(());
        }
        match g.g.ring.same(a, b) {
            Some(alg @ Alg::CommRing(r)) => {
                let (Some(ra), Some(rb)) = (self.ring_re(g, alg, a), self.ring_re(g, alg, b)) else { return Ok(()) };
                let Some(p) = self.ga_cx(g, alg).of_re(&RE::sub(&ra, &rb)) else { return Ok(()) };
                let c = self.ring_mk(g, r, p, EqH::Core(a, b, ra, rb));
                self.ring_add_eq(g, r, c)
            }
            Some(Alg::CommSemiring(s)) => {
                let Some((r, sa, sb, ra, rb, p)) = self.ring_lift(g, s, a, b)? else { return Ok(()) };
                let c = self.ring_mk(g, r, p, EqH::CoreS(a, b, sa, sb, ra, rb));
                self.ring_add_eq(g, r, c)
            }
            _ => Ok(()),
        }
    }

    /// `getOne`.
    fn ring_one(&mut self, g: &mut Grind, r: usize) -> R<Expr> {
        let rec = &g.arith.rings[r];
        let one = match rec.one {
            Some(e) => e,
            None => {
                let (ty, u, s) = (rec.ty, rec.u, rec.semiring);
                let n = self.m.st().nat_lit(1);
                let i = self.mk_const_app("Lean.Grind.Semiring.ofNat", &[u], &[ty, s, n]);
                let e = self.mk_const_app("OfNat.ofNat", &[u], &[ty, n, i]);
                let e = self.ga_canon(g, e)?;
                g.arith.rings[r].one = Some(e);
                e
            }
        };
        if !g.g.ring.ring(r).v.denote.contains_key(&one) {
            self.gr_internalize(g, one, 0, None)?;
        }
        Ok(one)
    }

    /// `diseqToEq` and `diseqZeroToEq`: what is not zero in a field has an inverse.
    fn ring_diseq_to_eq(&mut self, g: &mut Grind, r: usize, a: Expr, b: Expr, zero: bool) -> R<()> {
        let alg = Alg::CommRing(r);
        let gen_ = if zero { g.g.generation(a) } else { g.g.generation(a).max(g.g.generation(b)) };
        let rec = &g.arith.rings[r];
        let (ty, u) = (rec.ty, rec.u);
        let Some(field) = rec.field else { return Ok(()) };
        let e = if zero {
            a
        } else {
            let e = self.ga_app(g, alg, Op::Sub, &[a, b])?;
            self.ga_canon(g, e)?
        };
        g.g.ring.ring(r).inv_set.insert(e);
        let i = self.ga_app(g, alg, Op::Inv, &[e])?;
        let i = self.ga_canon(g, i)?;
        let lhs = self.ga_app(g, alg, Op::Mul, &[e, i])?;
        let lhs = self.ga_canon(g, lhs)?;
        self.gr_internalize(g, lhs, gen_, None)?;
        let one = self.ring_one(g, r)?;
        let Some(h) = self.gr_diseq_proof(g, a, b)? else { return err("internal `grind` error, failed to build disequality proof") };
        let h = if zero {
            self.mk_const_app("Lean.Grind.CommRing.diseq0_to_eq", &[u], &[ty, field, a, h])
        } else {
            self.mk_const_app("Lean.Grind.CommRing.diseq_to_eq", &[u], &[ty, field, a, b, h])
        };
        self.gr_push_eq(g, lhs, one, h);
        Ok(())
    }

    /// `CommRing.processNewDiseq`.
    pub(in crate::elab) fn ring_new_diseq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        let Some(alg) = g.g.ring.same(a, b) else { return Ok(()) };
        match alg {
            Alg::CommRing(r) => {
                let (Some(ra), Some(rb)) = (self.ring_re(g, alg, a), self.ring_re(g, alg, b)) else { return Ok(()) };
                let Some(p) = self.ga_cx(g, alg).of_re(&RE::sub(&ra, &rb)) else { return Ok(()) };
                let rec = &g.arith.rings[r];
                if rec.field.is_some() && (p.as_num().is_none() || rec.char_.is_none()) {
                    return self.ring_diseq_to_eq(g, r, a, b, rb == RE::num(0));
                }
                self.ring_add_diseq(g, r, Diseq { lhs: a, rhs: b, rl: ra, rr: rb, d: Arc::new(Deriv::Input(p)), semiring: None })
            }
            Alg::CommSemiring(s) if self.ga_add_right_cancel(g, s)?.is_some() => {
                let Some((r, sa, sb, ra, rb, p)) = self.ring_lift(g, s, a, b)? else { return Ok(()) };
                self.ring_add_diseq(g, r, Diseq { lhs: a, rhs: b, rl: ra, rr: rb, d: Arc::new(Deriv::Input(p)), semiring: Some((sa, sb)) })
            }
            _ => {
                let (Some(x), Some(y)) = (self.ring_re(g, alg, a), self.ring_re(g, alg, b)) else { return Ok(()) };
                let mut cx = self.ga_cx(g, alg);
                if let Alg::Ring(_) = alg {
                    cx.char_ = g.arith.rec(alg).char_.as_ref().map(|c| c.1.clone());
                }
                if let (Some(p), Some(q)) = (cx.of_re(&x), cx.of_re(&y))
                    && p == q
                {
                    self.ring_norm_unsat(g, alg, a, b, &x, &y)?;
                }
                Ok(())
            }
        }
    }

    // The search.

    /// `propagateEqs`: the terms with one normal form are equal.
    fn ring_propagate(&mut self, g: &mut Grind, r: usize) -> R<bool> {
        if g.g.inconsistent {
            return Ok(false);
        }
        let mut seen: FxHashMap<(BigInt, Poly), (Expr, RE)> = FxHashMap::default();
        let mut propagated = false;
        let st = g.g.ring.ring(r);
        let vars: Vec<(Expr, Option<RE>)> = st.v.vars.iter().map(|&x| (x, None)).collect();
        let entries = st.entries.clone();
        for (a, ra) in vars.into_iter().chain(entries.into_iter().map(|(a, r)| (a, Some(r)))) {
            if self.ring_max_steps(g) {
                return Ok(propagated);
            }
            let Some(ra) = ra.or_else(|| self.ring_re(g, Alg::CommRing(r), a)) else { continue };
            let cx = self.ga_cx(g, Alg::CommRing(r));
            let Some(p) = cx.of_re(&ra) else { continue };
            let d = self.ring_simplify_deriv(g, r, Arc::new(Deriv::Input(p)), false)?;
            let key = (d.multiplier(), d.p().clone());
            let Some((b, rb)) = seen.get(&key).cloned() else {
                seen.insert(key, (a, ra));
                continue;
            };
            if g.g.eqv(a, b) {
                continue;
            }
            let Some(p) = cx.of_re(&RE::sub(&ra, &rb)) else { continue };
            let d = self.ring_simplify_deriv(g, r, Arc::new(Deriv::Input(p)), false)?;
            if !d.p().is_zero() {
                continue;
            }
            if !d.multiplier().is_one() && !self.ring_no_zero_div(g, r) {
                seen.insert(key, (a, ra));
                continue;
            }
            if self.ring_max_steps(g) {
                return Ok(propagated);
            }
            self.ring_propagate_eq(g, r, a, b, &ra, &rb, &d)?;
            propagated = true;
        }
        Ok(propagated)
    }

    /// `checkRing`.
    fn ring_check_one(&mut self, g: &mut Grind, r: usize) -> R<Checked> {
        let st = g.g.ring.ring(r);
        if st.queue.is_empty() && !st.recheck {
            return Ok(Checked::None);
        }
        while let Some((_, c)) = g.g.ring.ring(r).queue.pop_first() {
            g.g.ring.steps += 1;
            if !self.m.check_system() {
                return Err(self.m.limit_error("ring"));
            }
            self.ring_add_queued(g, r, c)?;
            if g.g.inconsistent {
                return Ok(Checked::Closed);
            }
            if self.ring_max_steps(g) {
                return Ok(Checked::Progress);
            }
        }
        for d in std::mem::take(&mut g.g.ring.ring(r).diseqs) {
            self.ring_add_diseq(g, r, d)?;
            if g.g.inconsistent {
                break;
            }
        }
        if self.ring_propagate(g, r)? {
            return Ok(Checked::Propagated);
        }
        g.g.ring.ring(r).recheck = false;
        Ok(Checked::Progress)
    }

    /// `CommRing.check`.
    pub(in crate::elab) fn ring_check(&mut self, g: &mut Grind) -> R<Checked> {
        if self.ring_max_steps(g) {
            return Ok(Checked::None);
        }
        let mut result = Checked::None;
        for r in 0..g.g.ring.rings.len() {
            result = result.join(self.ring_check_one(g, r)?);
            if g.g.inconsistent {
                return Ok(Checked::Closed);
            }
        }
        Ok(result)
    }

    /// `propagatePower`: `a ^ (b₁ + b₂) = a ^ b₁ * a ^ b₂`.
    pub(in crate::elab) fn ring_power_up(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        let n = g.n;
        let Some(k) = self.gr_args(e, n.hpow, 6) else { return Ok(()) };
        let (ty, a, b) = (k[0], k[4], k[5]);
        if !self.m.st_ref().is_const_of(k[1], n.nat) || ty != k[2] {
            return Ok(());
        }
        let nat_add = self.gr_nat_add_inst();
        for c in g.g.eqc(b) {
            let Some(s) = self.gr_args(c, n.hadd, 6) else { continue };
            if s[0] != k[1] || s[1] != k[1] || s[2] != k[1] || s[3] != nat_add {
                continue;
            }
            let f = self.m.st_ref().app_fn(e);
            let (x, y) = (self.m.st().apps(f, &[k[0], k[1], k[2], k[3], a, s[4]]), self.m.st().apps(f, &[k[0], k[1], k[2], k[3], a, s[5]]));
            let m = self.mk_app_m("HMul.hMul", &[x, y])?;
            let r = self.gr_preprocess(g, m)?;
            let gen_ = g.g.generation(e);
            self.gr_internalize(g, r.expr, gen_, None)?;
            let u = self.m.get_level(ty)?;
            let Some(u) = self.m.dec_level(u) else { return Ok(()) };
            let c0 = self.mk_const_app("Lean.Grind.Semiring", &[u], &[ty]);
            let Some(i) = self.gr_synth_meta(c0)? else { return Ok(()) };
            let hb = self.gr_eq_proof(g, b, c)?;
            let hr = match r.proof {
                Some(h) => h,
                None => self.gr_refl(g, r.expr, false)?,
            };
            let h = self.mk_const_app("Lean.Grind.Semiring.pow_add_congr", &[u], &[ty, i, a, r.expr, b, s[4], s[5], hb, hr]);
            self.gr_push_eq(g, e, r.expr, h);
        }
        Ok(())
    }

    /// `instHAdd Nat instAddNat`.
    pub(in crate::elab) fn gr_nat_add_inst(&mut self) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let i = self.mk_const_app("instAddNat", &[], &[]);
        self.mk_const_app("instHAdd", &[crate::level::LevelStore::ZERO], &[nat, i])
    }
}
