//! The `omega` decision procedure (Lean's `Elab/Tactic/Omega/Core.lean`): integer linear constraints
//! over atoms, equalities solved (exactly, or through a balanced-mod atom), Fourier–Motzkin
//! elimination without dark and grey shadows, and the justification of a contradiction as a proof
//! term over Lean's `Lean.Omega` library. The arithmetic here mirrors the library's definitions,
//! which the kernel re-evaluates when it checks the proof.
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use crate::lean_map::LeanMap;
use std::sync::Arc;

pub type Int = BigInt;
/// `Lean.Omega.Coeffs` (`List Int`): lengths matter, as for the library's lists.
pub type Coeffs = Vec<Int>;

/// `Lean.Omega.Constraint`: optional inclusive lower and upper bounds.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Constraint {
    pub lo: Option<Int>,
    pub hi: Option<Int>,
}

/// Lean's `Int.ediv` (`/` on `Int`): rounding so that the remainder is nonnegative.
pub fn ediv(a: &Int, b: &Int) -> Int {
    if b.is_zero() {
        return Int::zero();
    }
    let (q, r) = a.div_rem(b);
    if r.is_negative() {
        if b.is_positive() { q - 1 } else { q + 1 }
    } else {
        q
    }
}

/// Lean's `Int.emod`.
pub fn emod(a: &Int, b: &Int) -> Int {
    a - b * ediv(a, b)
}

/// Lean's `Int.bmod x m`: the balanced remainder in `[-m/2, m/2)`.
pub fn bmod(x: &Int, m: &Int) -> Int {
    let r = emod(x, m);
    if r < (m + Int::one()) / Int::from(2) { r } else { r - m }
}

impl Constraint {
    pub fn trivial() -> Self {
        Constraint { lo: None, hi: None }
    }
    pub fn impossible() -> Self {
        Constraint { lo: Some(Int::one()), hi: Some(Int::zero()) }
    }
    pub fn exact(r: Int) -> Self {
        Constraint { lo: Some(r.clone()), hi: Some(r) }
    }
    pub fn is_impossible(&self) -> bool {
        matches!((&self.lo, &self.hi), (Some(x), Some(y)) if y < x)
    }
    pub fn is_exact(&self) -> bool {
        matches!((&self.lo, &self.hi), (Some(x), Some(y)) if x == y)
    }
    pub fn sat(&self, t: &Int) -> bool {
        self.lo.as_ref().is_none_or(|x| x <= t) && self.hi.as_ref().is_none_or(|y| t <= y)
    }
    fn map(&self, f: impl Fn(&Int) -> Int) -> Self {
        Constraint { lo: self.lo.as_ref().map(&f), hi: self.hi.as_ref().map(&f) }
    }
    fn flip(&self) -> Self {
        Constraint { lo: self.hi.clone(), hi: self.lo.clone() }
    }
    pub fn neg(&self) -> Self {
        self.flip().map(|x| -x)
    }
    pub fn scale(&self, k: &Int) -> Self {
        if k.is_zero() {
            if self.is_impossible() { self.clone() } else { Constraint::exact(Int::zero()) }
        } else if k.is_positive() {
            self.map(|x| k * x)
        } else {
            self.flip().map(|x| k * x)
        }
    }
    pub fn add(&self, y: &Self) -> Self {
        let f = |a: &Option<Int>, b: &Option<Int>| match (a, b) {
            (Some(a), Some(b)) => Some(a + b),
            _ => None,
        };
        Constraint { lo: f(&self.lo, &y.lo), hi: f(&self.hi, &y.hi) }
    }
    pub fn combo(a: &Int, x: &Self, b: &Int, y: &Self) -> Self {
        x.scale(a).add(&y.scale(b))
    }
    /// The conjunction (`Option.merge max`/`min`).
    pub fn combine(&self, y: &Self) -> Self {
        let m = |a: &Option<Int>, b: &Option<Int>, f: fn(Int, Int) -> Int| match (a, b) {
            (Some(a), Some(b)) => Some(f(a.clone(), b.clone())),
            (Some(a), None) | (None, Some(a)) => Some(a.clone()),
            (None, None) => None,
        };
        Constraint { lo: m(&self.lo, &y.lo, std::cmp::max), hi: m(&self.hi, &y.hi, std::cmp::min) }
    }
    /// Division by a positive natural, tightened: the lower bound rounds up, the upper down.
    pub fn div(&self, k: &Int) -> Self {
        Constraint { lo: self.lo.as_ref().map(|x| -ediv(&-x, k)), hi: self.hi.as_ref().map(|y| ediv(y, k)) }
    }
}

pub fn coeffs_get(x: &Coeffs, i: usize) -> Int {
    x.get(i).cloned().unwrap_or_default()
}
fn coeffs_set(x: &Coeffs, i: usize, y: Int) -> Coeffs {
    let mut r = x.clone();
    while r.len() <= i {
        r.push(Int::zero());
    }
    r[i] = y;
    r
}
fn leading(x: &Coeffs) -> Int {
    x.iter().find(|a| !a.is_zero()).cloned().unwrap_or_default()
}
fn smul(x: &Coeffs, k: &Int) -> Coeffs {
    x.iter().map(|a| k * a).collect()
}
pub fn combo(a: &Int, x: &Coeffs, b: &Int, y: &Coeffs) -> Coeffs {
    let n = x.len().max(y.len());
    (0..n).map(|i| a * coeffs_get(x, i) + b * coeffs_get(y, i)).collect()
}
fn sdiv(x: &Coeffs, g: &Int) -> Coeffs {
    x.iter().map(|a| ediv(a, g)).collect()
}
fn gcd(x: &Coeffs) -> Int {
    x.iter().rev().fold(Int::zero(), |g, a| a.abs().gcd(&g))
}
pub fn is_zero(x: &Coeffs) -> bool {
    x.iter().all(|a| a.is_zero())
}
fn min_nat_abs(x: &Coeffs) -> Int {
    x.iter().map(|a| a.abs()).filter(|a| !a.is_zero()).min().unwrap_or_default()
}
fn max_nat_abs(x: &Coeffs) -> Int {
    x.iter().map(|a| a.abs()).max().unwrap_or_default()
}
pub fn bmod_coeffs(m: &Int, i: usize, x: &Coeffs) -> Coeffs {
    let b: Coeffs = x.iter().map(|a| bmod(a, m)).collect();
    coeffs_set(&b, i, m.clone())
}

/// Lean's `normalize?`: divide by the gcd of the coefficients.
fn normalize(s: &Constraint, x: &Coeffs) -> Option<(Constraint, Coeffs)> {
    let g = gcd(x);
    if g.is_zero() {
        Some((if s.sat(&Int::zero()) { Constraint::trivial() } else { Constraint::impossible() }, x.clone()))
    } else if g.is_one() {
        None
    } else {
        Some((s.div(&g), sdiv(x, &g)))
    }
}
/// Lean's `positivize?`: make the leading coefficient positive.
fn positivize(s: &Constraint, x: &Coeffs) -> Option<(Constraint, Coeffs)> {
    if !leading(x).is_negative() { None } else { Some((s.neg(), smul(x, &Int::from(-1)))) }
}
/// Lean's `tidy?`.
pub fn tidy(s: &Constraint, x: &Coeffs) -> Option<(Constraint, Coeffs)> {
    match positivize(s, x) {
        None => normalize(s, x),
        Some((s2, x2)) => Some(normalize(&s2, &x2).unwrap_or((s2, x2))),
    }
}

/// Lean's `hash` of `Coeffs` (`List Int`): `mixHash` folded from 7 over the elements' hashes, an `Int`'s hash
/// `2 * n` for `n ≥ 0` and `2 * (-n - 1) + 1` for a negative `n`, as a `UInt64`.
fn hash_coeffs(x: &Coeffs) -> u64 {
    x.iter().fold(7, |h, a| {
        let k: Int = if a.is_negative() { (-a - Int::one()) * 2 + 1 } else { a * 2 };
        crate::lean_rt::name::mix_hash(h, k.iter_u64_digits().next().unwrap_or(0))
    })
}

impl crate::lean_map::LeanHash for Coeffs {
    fn lean_hash(&self) -> u64 {
        hash_coeffs(self)
    }
}

/// Lean's `Justification`, each node with the constraint and coefficients it justifies.
#[derive(Debug)]
pub enum Just {
    Assumption(usize),
    Tidy(Arc<Fact>),
    Combine(Arc<Fact>, Arc<Fact>),
    Combo(Int, Arc<Fact>, Int, Arc<Fact>),
    Bmod(Int, Int, usize, Arc<Fact>),
}

/// Lean's `Fact`: coefficients, a constraint on their dot product with the atoms, and why.
#[derive(Debug)]
pub struct Fact {
    pub coeffs: Coeffs,
    pub constraint: Constraint,
    pub just: Just,
}

impl Fact {
    pub fn tidy(f: Arc<Fact>) -> Arc<Fact> {
        match tidy(&f.constraint, &f.coeffs) {
            Some((s, x)) => Arc::new(Fact { coeffs: x, constraint: s, just: Just::Tidy(f) }),
            None => f,
        }
    }
    pub fn combo(a: &Int, f: &Arc<Fact>, b: &Int, g: &Arc<Fact>) -> Arc<Fact> {
        Arc::new(Fact {
            coeffs: combo(a, &f.coeffs, b, &g.coeffs),
            constraint: Constraint::combo(a, &f.constraint, b, &g.constraint),
            just: Just::Combo(a.clone(), f.clone(), b.clone(), g.clone()),
        })
    }
}

/// Lean's `Problem` (proof terms are made only for the contradiction).
#[derive(Clone, Default)]
pub struct Problem {
    pub num_vars: usize,
    pub constraints: LeanMap<Coeffs, Arc<Fact>>,
    /// The coefficients of exact constraints (Lean's `Std.HashSet Coeffs`; never removed from).
    pub equalities: LeanMap<Coeffs, ()>,
    pub eliminations: Vec<(Arc<Fact>, usize, Int)>,
    /// The fact proving an impossible constraint, once found.
    pub contradiction: Option<Arc<Fact>>,
}

/// What `dealWithHardEquality` needs from the atom table: the index of the atom
/// `bmod_div_term m c atoms`.
pub trait Atoms {
    fn bmod_atom(&mut self, m: &Int, c: &Coeffs) -> usize;
}

impl Problem {
    pub fn possible(&self) -> bool {
        self.contradiction.is_none()
    }
    fn is_empty(&self) -> bool {
        self.constraints.is_empty()
    }

    fn insert_constraint(&mut self, f: Arc<Fact>) {
        if f.constraint.is_impossible() {
            self.contradiction = Some(f);
            return;
        }
        self.num_vars = self.num_vars.max(f.coeffs.len());
        self.constraints.insert(f.coeffs.clone(), f.clone());
        if f.constraint.is_exact() {
            self.equalities.insert_if_new(f.coeffs.clone(), ());
        }
    }

    pub fn add_constraint(&mut self, f: Arc<Fact>) {
        if !self.possible() {
            return;
        }
        match self.constraints.get(&f.coeffs).cloned() {
            None => {
                if f.constraint != Constraint::trivial() {
                    self.insert_constraint(f);
                }
            }
            Some(k) => {
                let r = f.constraint.combine(&k.constraint);
                if r == k.constraint {
                } else if r == f.constraint {
                    self.insert_constraint(f);
                } else {
                    let g = Arc::new(Fact { coeffs: f.coeffs.clone(), constraint: r, just: Just::Combine(f, k) });
                    self.insert_constraint(g);
                }
            }
        }
    }

    fn select_equality(&self) -> Option<(Coeffs, Int)> {
        let mut best: Option<(Coeffs, Int)> = None;
        for (c, ()) in self.equalities.iter() {
            best = match best {
                None => Some((c.clone(), min_nat_abs(c))),
                Some((r, m)) => {
                    if m >= Int::from(2) {
                        let m2 = min_nat_abs(c);
                        if m2 < m || (m2 == m && max_nat_abs(c) < max_nat_abs(&r)) { Some((c.clone(), m2)) } else { Some((r, m)) }
                    } else {
                        Some((r, m))
                    }
                }
            };
        }
        best
    }

    /// Lean's `replayEliminations`.
    pub fn replay_eliminations(&self, f: Arc<Fact>) -> Arc<Fact> {
        let mut g = f;
        for (e, i, s) in self.eliminations.iter().rev() {
            let y = coeffs_get(&g.coeffs, *i);
            if !y.is_zero() {
                g = Fact::combo(&(-(s * &y)), e, &Int::one(), &g);
            }
        }
        g
    }

    fn solve_easy_equality(&mut self, c: &Coeffs) {
        let i = c.iter().position(|a| a.abs().is_one()).unwrap_or(0);
        let sign = coeffs_get(c, i).signum();
        let Some(f) = self.constraints.get(c).cloned() else { return };
        let mut p = Problem { eliminations: self.eliminations.clone(), ..Problem::default() };
        p.eliminations.insert(0, (f.clone(), i, sign.clone()));
        for (coeffs, g) in self.constraints.iter() {
            let g = g.clone();
            let ci = coeffs_get(coeffs, i);
            if ci.is_zero() {
                p.add_constraint(g);
            } else {
                let k = -(&sign * &ci);
                p.add_constraint(Fact::tidy(Fact::combo(&k, &f, &Int::one(), &g)));
            }
        }
        *self = p;
    }

    fn deal_with_hard_equality(&mut self, c: &Coeffs, atoms: &mut dyn Atoms) {
        let Some(f) = self.constraints.get(c).cloned() else { return };
        let (Some(r), Some(_)) = (&f.constraint.lo, &f.constraint.hi) else { return };
        let m = min_nat_abs(c) + Int::one();
        let i = atoms.bmod_atom(&m, c);
        let g = Arc::new(Fact {
            coeffs: bmod_coeffs(&m, i, c),
            constraint: Constraint::exact(bmod(r, &m)),
            just: Just::Bmod(m, r.clone(), i, f),
        });
        self.add_constraint(g);
    }

    pub fn solve_equalities(&mut self, atoms: &mut dyn Atoms) {
        let mut fuel = 10_000;
        while self.possible() && fuel > 0 {
            fuel -= 1;
            crate::units::unit(crate::units::Path::Order);
            let Some((c, m)) = self.select_equality() else { return };
            if m.is_one() { self.solve_easy_equality(&c) } else { self.deal_with_hard_equality(&c, atoms) }
        }
    }

    /// `addInequality`/`addEquality`: `const + coeffs · atoms ≥ 0` (or `= 0`), assumption `i`.
    pub fn add_assumption(&mut self, constant: &Int, coeffs: Coeffs, exact: bool, i: usize) {
        let s = if exact { Constraint::exact(-constant) } else { Constraint { lo: Some(-constant), hi: None } };
        let f = Arc::new(Fact { coeffs, constraint: s, just: Just::Assumption(i) });
        let f = Fact::tidy(self.replay_eliminations(f));
        self.add_constraint(f);
    }

    fn fourier_motzkin(&mut self) {
        struct Data {
            irrelevant: Vec<Arc<Fact>>,
            lower: Vec<(Arc<Fact>, Int)>,
            upper: Vec<(Arc<Fact>, Int)>,
            lower_exact: bool,
            upper_exact: bool,
        }
        let n = self.num_vars;
        let mut data: Vec<Data> = (0..n).map(|_| Data { irrelevant: Vec::new(), lower: Vec::new(), upper: Vec::new(), lower_exact: true, upper_exact: true }).collect();
        for (_, f) in self.constraints.iter() {
            for (i, d) in data.iter_mut().enumerate() {
                let x = coeffs_get(&f.coeffs, i);
                if x.is_zero() {
                    d.irrelevant.insert(0, f.clone());
                } else {
                    let s = f.constraint.scale(&x);
                    if s.lo.is_some() {
                        d.lower.insert(0, (f.clone(), x.clone()));
                        d.lower_exact &= x.abs().is_one();
                    }
                    if s.hi.is_some() {
                        d.upper.insert(0, (f.clone(), x.clone()));
                        d.upper_exact &= x.abs().is_one();
                    }
                }
            }
        }
        let cands: Vec<&Data> = data.iter().filter(|d| !(d.lower.is_empty() && d.upper.is_empty())).collect();
        let Some(first) = cands.first() else { return };
        let size = |d: &Data| d.lower.len() * d.upper.len();
        let exact = |d: &Data| d.lower_exact || d.upper_exact;
        let mut best = *first;
        if size(best) != 0 {
            for d in &cands[1..] {
                let (e, sz) = (exact(d), size(d));
                if sz == 0 || (!exact(best) && e) || (exact(best) == e && sz < size(best)) {
                    best = d;
                    if sz == 0 {
                        break;
                    }
                }
            }
        }
        let mut r = Problem { eliminations: self.eliminations.clone(), ..Problem::default() };
        for f in &best.irrelevant {
            r.insert_constraint(f.clone());
        }
        for (f, b) in &best.lower {
            for (g, a) in &best.upper {
                crate::units::unit(crate::units::Path::Order);
                r.add_constraint(Fact::tidy(Fact::combo(a, f, &-b, g)));
            }
        }
        *self = r;
    }

    /// Lean's `runOmega`.
    pub fn run(&mut self, atoms: &mut dyn Atoms) {
        let mut fuel = 1_000;
        while self.possible() && fuel > 0 {
            fuel -= 1;
            self.solve_equalities(atoms);
            if !self.possible() || self.is_empty() {
                return;
            }
            self.fourier_motzkin();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct NoAtoms;
    impl Atoms for NoAtoms {
        fn bmod_atom(&mut self, _: &Int, _: &Coeffs) -> usize {
            unreachable!()
        }
    }

    fn ints(xs: &[i64]) -> Coeffs {
        xs.iter().map(|&x| Int::from(x)).collect()
    }

    /// Lean's `hash` and `Std.HashMap` iteration order, as `lean --run` prints them for these keys.
    #[test]
    fn lean_hash_map_order() {
        assert_eq!(hash_coeffs(&ints(&[1, -2, 3, 0])), 2686706881450207442);
        let mut m = LeanMap::default();
        for i in 0..40 {
            m.insert(ints(&[i, -(i % 7), 5]), i);
        }
        let order: Vec<i64> = m.iter().map(|(_, &v)| v).collect();
        assert_eq!(order, [16, 39, 3, 9, 10, 5, 26, 33, 25, 0, 27, 17, 7, 13, 12, 22, 6, 4, 2, 20, 23, 8, 18, 37, 11, 31, 21, 38, 15, 35, 19, 24, 36, 32, 1, 29, 30, 34, 28, 14]);
        m.insert(ints(&[3, -3, 5]), 100);
        assert_eq!(m.iter().map(|(_, &v)| v).nth(2), Some(100));
    }

    /// `a - v - 1 ≥ 0`, `v ≥ 0`, `r = s`, `s ≥ 0`, `r ≥ 0`, `v - r - 1 ≥ 0`, `a - 1 ≥ 0`, `s = a - 1`
    /// over atoms `a, v, r, s`: contradictory.
    #[test]
    fn finds_the_contradiction() {
        let mut p = Problem::default();
        let facts: [(i64, &[i64], bool); 8] = [
            (-1, &[1, -1], false),
            (0, &[0, 1], false),
            (0, &[0, 0, 1, -1], true),
            (0, &[0, 0, 0, 1], false),
            (0, &[0, 0, 1], false),
            (-1, &[0, 1, -1], false),
            (-1, &[1], false),
            (1, &[-1, 0, 0, 1], true),
        ];
        for (i, (c, x, exact)) in facts.into_iter().enumerate() {
            p.add_assumption(&Int::from(c), ints(x), exact, i);
            p.solve_equalities(&mut NoAtoms);
        }
        p.run(&mut NoAtoms);
        assert!(!p.possible());
    }
}
