//! The polynomials of `Lean.Grind.CommRing` (`Init/Grind/Ring/CommSolver.lean`, `Lean/Meta/Sym/Arith/Poly.lean`):
//! the kernel computes the same functions on the terms made of these, so each does what its namesake does.
#![forbid(unsafe_code)]
use crate::elab::grind::canon::{int_div, int_mod};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;
use std::sync::Arc;

pub(in crate::elab) type Var = u32;

/// `CommRing.Expr`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(in crate::elab) enum RE {
    Num(BigInt),
    NatCast(BigInt),
    IntCast(BigInt),
    Var(Var),
    Neg(Arc<RE>),
    Add(Arc<RE>, Arc<RE>),
    Sub(Arc<RE>, Arc<RE>),
    Mul(Arc<RE>, Arc<RE>),
    Pow(Arc<RE>, u32),
}

/// `Mon`: the powers (a variable, its exponent), by variable when multiplication commutes.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub(in crate::elab) struct Mon(pub Vec<(Var, u32)>);

/// `Poly`: the terms, the greatest monomial first, and the constant.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub(in crate::elab) struct Poly {
    pub terms: Vec<(BigInt, Mon)>,
    pub k: BigInt,
}

/// `SPolResult`.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct SPol {
    pub spol: Poly,
    pub k1: BigInt,
    pub m1: Mon,
    pub k2: BigInt,
    pub m2: Mon,
}

impl RE {
    pub fn num(k: impl Into<BigInt>) -> RE {
        RE::Num(k.into())
    }
    pub fn sub(a: &RE, b: &RE) -> RE {
        RE::Sub(Arc::new(a.clone()), Arc::new(b.clone()))
    }
    pub fn add(a: RE, b: RE) -> RE {
        RE::Add(Arc::new(a), Arc::new(b))
    }
    pub fn vars(&self, f: &mut dyn FnMut(Var)) {
        match self {
            RE::Num(_) | RE::NatCast(_) | RE::IntCast(_) => {}
            RE::Var(x) => f(*x),
            RE::Neg(a) | RE::Pow(a, _) => a.vars(f),
            RE::Add(a, b) | RE::Sub(a, b) | RE::Mul(a, b) => {
                a.vars(f);
                b.vars(f);
            }
        }
    }
}

impl Mon {
    pub fn unit() -> Mon {
        Mon(Vec::new())
    }
    pub fn of_var(x: Var) -> Mon {
        Mon(vec![(x, 1)])
    }
    pub fn is_unit(&self) -> bool {
        self.0.is_empty()
    }
    pub fn degree(&self) -> u64 {
        self.0.iter().map(|p| p.1 as u64).sum()
    }

    /// `Mon.grevlex`.
    pub fn grevlex(&self, o: &Mon) -> Ordering {
        self.degree().cmp(&o.degree()).then_with(|| self.revlex(o))
    }

    /// `Mon.revlex`: what the last variables say comes before what the first do.
    fn revlex(&self, o: &Mon) -> Ordering {
        let (a, b) = (&self.0, &o.0);
        let (mut i, mut j) = (0, 0);
        let mut last = Ordering::Equal;
        loop {
            match (a.get(i), b.get(j)) {
                (None, None) => return last,
                (None, Some(_)) => return Ordering::Greater,
                (Some(_), None) => return Ordering::Less,
                (Some(p), Some(q)) => {
                    let here = if p.0 == q.0 {
                        i += 1;
                        j += 1;
                        q.1.cmp(&p.1)
                    } else if p.0 < q.0 {
                        i += 1;
                        Ordering::Less
                    } else {
                        j += 1;
                        Ordering::Greater
                    };
                    if here != Ordering::Equal {
                        last = here;
                    }
                }
            }
        }
    }

    pub fn mul(&self, o: &Mon) -> Mon {
        self.merge(o, |a, b| a + b)
    }
    pub fn lcm(&self, o: &Mon) -> Mon {
        self.merge(o, |a, b| a.max(b))
    }
    fn merge(&self, o: &Mon, f: impl Fn(u32, u32) -> u32) -> Mon {
        let (a, b) = (&self.0, &o.0);
        let (mut i, mut j) = (0, 0);
        let mut r = Vec::with_capacity(a.len() + b.len());
        while let (Some(p), Some(q)) = (a.get(i), b.get(j)) {
            match p.0.cmp(&q.0) {
                Ordering::Less => {
                    r.push(*p);
                    i += 1;
                }
                Ordering::Greater => {
                    r.push(*q);
                    j += 1;
                }
                Ordering::Equal => {
                    r.push((p.0, f(p.1, q.1)));
                    i += 1;
                    j += 1;
                }
            }
        }
        r.extend_from_slice(&a[i..]);
        r.extend_from_slice(&b[j..]);
        Mon(r)
    }

    /// `Mon.mul_nc`: the product without exchanging factors.
    pub fn mul_nc(&self, o: &Mon) -> Mon {
        let Some((last, init)) = self.0.split_last() else { return o.clone() };
        let mut r = init.to_vec();
        match o.0.split_first() {
            Some((q, rest)) if q.0 == last.0 => {
                r.push((last.0, last.1 + q.1));
                r.extend_from_slice(rest);
            }
            _ => {
                r.push(*last);
                r.extend_from_slice(&o.0);
            }
        }
        Mon(r)
    }

    pub fn shares_var(&self, o: &Mon) -> bool {
        let (a, b) = (&self.0, &o.0);
        let (mut i, mut j) = (0, 0);
        while let (Some(p), Some(q)) = (a.get(i), b.get(j)) {
            match p.0.cmp(&q.0) {
                Ordering::Less => i += 1,
                Ordering::Greater => j += 1,
                Ordering::Equal => return true,
            }
        }
        false
    }
    pub fn divides(&self, o: &Mon) -> bool {
        let mut j = 0;
        for p in &self.0 {
            while o.0.get(j).is_some_and(|q| q.0 < p.0) {
                j += 1;
            }
            match o.0.get(j) {
                Some(q) if q.0 == p.0 && p.1 <= q.1 => j += 1,
                _ => return false,
            }
        }
        true
    }
    /// `self / o`, when `o` divides `self`.
    pub fn div(&self, o: &Mon) -> Mon {
        let mut j = 0;
        let mut r = Vec::new();
        for p in &self.0 {
            match o.0.get(j) {
                Some(q) if q.0 == p.0 => {
                    j += 1;
                    if p.1 > q.1 {
                        r.push((p.0, p.1 - q.1));
                    }
                }
                _ => r.push(*p),
            }
        }
        Mon(r)
    }
    pub fn degree_of(&self, x: Var) -> u32 {
        self.0.iter().find(|p| p.0 == x).map_or(0, |p| p.1)
    }
    pub fn cancel_var(&self, x: Var) -> Mon {
        let mut r = self.0.clone();
        if let Some(i) = r.iter().position(|p| p.0 == x) {
            r.remove(i);
        }
        Mon(r)
    }
    /// `Mon.toExpr`.
    pub fn to_re(&self) -> RE {
        let pw = |p: &(Var, u32)| if p.1 == 1 { RE::Var(p.0) } else { RE::Pow(Arc::new(RE::Var(p.0)), p.1) };
        let Some((p, rest)) = self.0.split_first() else { return RE::num(1) };
        rest.iter().fold(pw(p), |acc, p| RE::Mul(Arc::new(acc), Arc::new(pw(p))))
    }
}

impl Poly {
    pub fn num(k: impl Into<BigInt>) -> Poly {
        Poly { terms: Vec::new(), k: k.into() }
    }
    pub fn of_mon(m: Mon) -> Poly {
        Poly { terms: vec![(BigInt::one(), m)], k: BigInt::zero() }
    }
    pub fn of_var(x: Var) -> Poly {
        Poly::of_mon(Mon::of_var(x))
    }
    /// The constant that the polynomial is.
    pub fn as_num(&self) -> Option<&BigInt> {
        self.terms.is_empty().then_some(&self.k)
    }
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty() && self.k.is_zero()
    }
    pub fn degree(&self) -> u64 {
        self.terms.first().map_or(0, |t| t.1.degree())
    }
    pub fn lc(&self) -> &BigInt {
        self.terms.first().map_or(&self.k, |t| &t.0)
    }
    pub fn lm(&self) -> Mon {
        self.terms.first().map_or_else(Mon::unit, |t| t.1.clone())
    }
    /// `Poly.divides`: the leading monomial does.
    pub fn divides(&self, m: &Mon) -> bool {
        self.terms.first().is_none_or(|t| t.1.divides(m))
    }

    pub fn add_const(mut self, k: &BigInt) -> Poly {
        self.k += k;
        self
    }
    pub fn mul_const(&self, k: &BigInt) -> Poly {
        if k.is_zero() {
            return Poly::default();
        }
        Poly { terms: self.terms.iter().map(|(c, m)| (k * c, m.clone())).collect(), k: k * &self.k }
    }
    pub fn mul_mon(&self, k: &BigInt, m: &Mon) -> Poly {
        if k.is_zero() {
            return Poly::default();
        }
        if m.is_unit() {
            return self.mul_const(k);
        }
        let mut terms: Vec<(BigInt, Mon)> = self.terms.iter().map(|(c, n)| (k * c, m.mul(n))).collect();
        if !self.k.is_zero() {
            terms.push((k * &self.k, m.clone()));
        }
        Poly { terms, k: BigInt::zero() }
    }
    /// `Poly.insert`.
    pub fn insert(&mut self, k: &BigInt, m: &Mon) {
        if k.is_zero() {
            return;
        }
        if m.is_unit() {
            self.k += k;
            return;
        }
        for i in 0..self.terms.len() {
            match m.grevlex(&self.terms[i].1) {
                Ordering::Equal => {
                    self.terms[i].0 += k;
                    if self.terms[i].0.is_zero() {
                        self.terms.remove(i);
                    }
                    return;
                }
                Ordering::Greater => {
                    self.terms.insert(i, (k.clone(), m.clone()));
                    return;
                }
                Ordering::Less => {}
            }
        }
        self.terms.push((k.clone(), m.clone()));
    }
    pub fn mul_mon_nc(&self, k: &BigInt, m: &Mon) -> Poly {
        if k.is_zero() {
            return Poly::default();
        }
        if m.is_unit() {
            return self.mul_const(k);
        }
        let mut r = Poly::default();
        for (c, n) in &self.terms {
            r.insert(&(k * c), &m.mul_nc(n));
        }
        r.insert(&(k * &self.k), m);
        r
    }

    pub fn combine(&self, o: &Poly) -> Poly {
        self.combine_with(o, |k| k)
    }
    pub fn combine_c(&self, o: &Poly, c: &BigInt) -> Poly {
        self.combine_with(o, |k| int_mod(&k, c))
    }
    fn combine_with(&self, o: &Poly, red: impl Fn(BigInt) -> BigInt) -> Poly {
        let (a, b) = (&self.terms, &o.terms);
        let (mut i, mut j) = (0, 0);
        let mut terms = Vec::with_capacity(a.len() + b.len());
        while let (Some(p), Some(q)) = (a.get(i), b.get(j)) {
            match p.1.grevlex(&q.1) {
                Ordering::Greater => {
                    terms.push(p.clone());
                    i += 1;
                }
                Ordering::Less => {
                    terms.push(q.clone());
                    j += 1;
                }
                Ordering::Equal => {
                    let k = red(&p.0 + &q.0);
                    if !k.is_zero() {
                        terms.push((k, p.1.clone()));
                    }
                    i += 1;
                    j += 1;
                }
            }
        }
        terms.extend_from_slice(&a[i..]);
        terms.extend_from_slice(&b[j..]);
        Poly { terms, k: red(&self.k + &o.k) }
    }
    pub fn mul_const_c(&self, k: &BigInt, c: &BigInt) -> Poly {
        let k = int_mod(k, c);
        if k.is_zero() {
            return Poly::default();
        }
        if k.is_one() {
            return self.clone();
        }
        let terms = self.terms.iter().map(|(a, m)| (int_mod(&(&k * a), c), m.clone())).filter(|t| !t.0.is_zero()).collect();
        Poly { terms, k: int_mod(&(&k * &self.k), c) }
    }
    pub fn mul_mon_c(&self, k: &BigInt, m: &Mon, c: &BigInt) -> Poly {
        let k = int_mod(k, c);
        if k.is_zero() {
            return Poly::default();
        }
        if m.is_unit() {
            return self.mul_const_c(&k, c);
        }
        let mut terms: Vec<(BigInt, Mon)> =
            self.terms.iter().map(|(a, n)| (int_mod(&(&k * a), c), m.mul(n))).filter(|t| !t.0.is_zero()).collect();
        let last = int_mod(&(&k * &self.k), c);
        if !last.is_zero() {
            terms.push((last, m.clone()));
        }
        Poly { terms, k: BigInt::zero() }
    }
    pub fn mul_mon_c_nc(&self, k: &BigInt, m: &Mon, c: &BigInt) -> Poly {
        let k = int_mod(k, c);
        if k.is_zero() {
            return Poly::default();
        }
        if m.is_unit() {
            return self.mul_const_c(&k, c);
        }
        let mut r = Poly::default();
        for (a, n) in &self.terms {
            r.insert(&int_mod(&(&k * a), c), &m.mul_nc(n));
        }
        r.insert(&int_mod(&(&k * &self.k), c), m);
        r
    }
    /// `Poly.normEq0`.
    pub fn norm_eq0(&self, c: &BigInt) -> Poly {
        let zero = |a: &BigInt| int_mod(a, c).is_zero();
        Poly {
            terms: self.terms.iter().filter(|t| !zero(&t.0)).cloned().collect(),
            k: if zero(&self.k) { BigInt::zero() } else { self.k.clone() },
        }
    }
    /// `Poly.gcdCoeffs`: with the constant.
    pub fn gcd_coeffs(&self) -> BigInt {
        let mut ks = self.terms.iter().map(|t| &t.0).chain([&self.k]);
        let mut acc = ks.next().expect("a constant").abs();
        for k in ks {
            if acc.is_one() {
                break;
            }
            acc = acc.gcd(&k.abs());
        }
        acc
    }
    pub fn div_const(&self, a: &BigInt) -> Poly {
        Poly { terms: self.terms.iter().map(|(k, m)| (int_div(k, a), m.clone())).collect(), k: int_div(&self.k, a) }
    }
    pub fn max_degree_of(&self, x: Var) -> u32 {
        self.terms.iter().map(|t| t.1.degree_of(x)).max().unwrap_or(0)
    }
    /// `Poly.cancelVar`.
    pub fn cancel_var(&self, c: &BigInt, x: Var) -> Poly {
        let mut r = Poly::default();
        for (k, m) in &self.terms {
            let n = m.degree_of(x);
            if n > 0 {
                let d = num_traits::Pow::pow(c.clone(), n);
                if (d.is_zero() && k.is_zero()) || (!d.is_zero() && (k % &d).is_zero()) {
                    r.insert(&int_div(k, &d), &m.cancel_var(x));
                    continue;
                }
            }
            r.insert(k, m);
        }
        r.add_const(&self.k)
    }
    pub fn vars(&self, f: &mut dyn FnMut(Var)) {
        for (_, m) in &self.terms {
            for p in &m.0 {
                f(p.0);
            }
        }
    }
    /// `Poly.toExpr`.
    pub fn to_re(&self) -> RE {
        let term = |t: &(BigInt, Mon)| if t.0.is_one() { t.1.to_re() } else { RE::Mul(Arc::new(RE::Num(t.0.clone())), Arc::new(t.1.to_re())) };
        let Some((t, rest)) = self.terms.split_first() else { return RE::Num(self.k.clone()) };
        let r = rest.iter().fold(term(t), |acc, t| RE::add(acc, term(t)));
        if self.k.is_zero() { r } else { RE::add(r, RE::Num(self.k.clone())) }
    }
}

/// What a computation with polynomials is bounded by (`PolyConfig` and the limits of Lean's recursion).
#[derive(Clone, Debug)]
pub(in crate::elab) struct PolyCx {
    pub char_: Option<BigInt>,
    pub semiring: bool,
    pub commutative: bool,
    /// The greatest exponent of a numeral.
    pub exp: u32,
}

/// The number of terms from which Lean's recursion over a polynomial is too deep.
const MAX_TERMS: usize = 300;

impl PolyCx {
    fn red(&self, k: BigInt) -> BigInt {
        match &self.char_ {
            Some(c) => int_mod(&k, c),
            None => k,
        }
    }
    pub fn mul_const(&self, p: &Poly, k: &BigInt) -> Poly {
        match &self.char_ {
            Some(c) => p.mul_const_c(k, c),
            None => p.mul_const(k),
        }
    }
    pub fn mul_mon(&self, p: &Poly, k: &BigInt, m: &Mon) -> Poly {
        match (self.commutative, &self.char_) {
            (true, None) => p.mul_mon(k, m),
            (true, Some(c)) => p.mul_mon_c(k, m, c),
            (false, None) => p.mul_mon_nc(k, m),
            (false, Some(c)) => p.mul_mon_c_nc(k, m, c),
        }
    }
    /// `SafePoly.combine`; nothing when Lean's would run out of depth.
    pub fn combine(&self, a: &Poly, b: &Poly) -> Option<Poly> {
        if a.terms.len() + b.terms.len() > MAX_TERMS {
            return None;
        }
        Some(match &self.char_ {
            Some(c) => a.combine_c(b, c),
            None => a.combine(b),
        })
    }
    pub fn mul(&self, a: &Poly, b: &Poly) -> Option<Poly> {
        let mut acc = Poly::default();
        for (k, m) in &a.terms {
            acc = self.combine(&acc, &self.mul_mon(b, k, m))?;
        }
        self.combine(&acc, &self.mul_const(b, &a.k))
    }
    fn pow(&self, p: &Poly, k: u32) -> Option<Poly> {
        if k == 0 {
            return Some(Poly::num(1));
        }
        if k as usize > MAX_TERMS {
            return None;
        }
        let mut r = p.clone();
        for _ in 1..k {
            r = if self.commutative { self.mul(p, &r)? } else { self.mul(&r, p)? };
        }
        Some(r)
    }
    /// `toPoly?`.
    pub fn of_re(&self, e: &RE) -> Option<Poly> {
        Some(match e {
            RE::Num(n) if self.semiring => Poly::num(n.abs()),
            RE::NatCast(n) if self.semiring => Poly::num(n.clone()),
            RE::Num(n) | RE::NatCast(n) | RE::IntCast(n) => Poly::num(self.red(n.clone())),
            RE::Var(x) => Poly::of_var(*x),
            RE::Add(a, b) => self.combine(&self.of_re(a)?, &self.of_re(b)?)?,
            RE::Mul(a, b) => self.mul(&self.of_re(a)?, &self.of_re(b)?)?,
            RE::Neg(a) => self.mul_const(&self.of_re(a)?, &-BigInt::one()),
            RE::Sub(a, b) => self.combine(&self.of_re(a)?, &self.mul_const(&self.of_re(b)?, &-BigInt::one()))?,
            RE::Pow(_, 0) => Poly::num(1),
            RE::Pow(a, k) => match &**a {
                RE::Num(n) => {
                    if *k > self.exp {
                        return None;
                    }
                    let n = if self.semiring { n.abs() } else { n.clone() };
                    Poly::num(self.red(num_traits::Pow::pow(n, *k)))
                }
                RE::Var(x) => Poly::of_mon(Mon(vec![(*x, *k)])),
                _ => self.pow(&self.of_re(a)?, *k)?,
            },
        })
    }
    /// `Poly.spolM`.
    pub fn spol(&self, a: &Poly, b: &Poly) -> Option<SPol> {
        let (Some((k1, m1)), Some((k2, m2))) = (a.terms.first(), b.terms.first()) else { return Some(SPol::default()) };
        let m = m1.lcm(m2);
        let (m1, m2) = (m.div(m1), m.div(m2));
        let gcd = k1.abs().gcd(&k2.abs());
        let (c1, c2) = (k2 / &gcd, -k1 / &gcd);
        let p1 = self.mul_mon(&a.tail(), &c1, &m1);
        let p2 = self.mul_mon(&b.tail(), &c2, &m2);
        Some(SPol { spol: self.combine(&p1, &p2)?, k1: c1, m1, k2: c2, m2 })
    }
}

impl Poly {
    /// The polynomial without its first term.
    pub fn tail(&self) -> Poly {
        Poly { terms: self.terms.get(1..).unwrap_or(&[]).to_vec(), k: self.k.clone() }
    }
}

/// `gcdExt`: `g`, `a` and `b` with `g = a * x + b * y`.
pub(in crate::elab) fn gcd_ext(a: &BigInt, b: &BigInt) -> (BigInt, BigInt, BigInt) {
    if b.is_zero() {
        let s = if a.is_zero() { BigInt::zero() } else { int_div(a, &a.abs()) };
        return (a.abs(), s, BigInt::zero());
    }
    let (g, x, y) = gcd_ext(b, &int_mod(a, b));
    let z = &x - int_div(a, b) * &y;
    (g, y, z)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn m(ps: &[(u32, u32)]) -> Mon {
        Mon(ps.to_vec())
    }

    #[test]
    fn monomials_are_ordered_as_leans() {
        // By degree, then the last variable's lower power is greater.
        assert_eq!(m(&[(0, 2)]).grevlex(&m(&[(0, 1)])), Ordering::Greater);
        assert_eq!(m(&[(0, 1), (1, 1)]).grevlex(&m(&[(1, 2)])), Ordering::Greater);
        assert_eq!(m(&[(0, 1)]).grevlex(&m(&[(1, 1)])), Ordering::Greater);
        assert_eq!(m(&[(0, 1), (2, 1)]).grevlex(&m(&[(1, 2)])), Ordering::Less);
        assert_eq!(m(&[(0, 2), (2, 1)]).grevlex(&m(&[(0, 2), (2, 1)])), Ordering::Equal);
    }

    #[test]
    fn a_square_is_expanded() {
        let cx = PolyCx { char_: None, semiring: false, commutative: true, exp: 8 };
        let (x, y) = (RE::Var(0), RE::Var(1));
        let e = RE::Pow(Arc::new(RE::add(x.clone(), y.clone())), 2);
        let p = cx.of_re(&e).unwrap();
        let ks: Vec<BigInt> = p.terms.iter().map(|t| t.0.clone()).collect();
        assert_eq!(ks, [1, 2, 1].map(BigInt::from));
        assert_eq!(cx.of_re(&p.to_re()).unwrap(), p);
        let back = cx.of_re(&RE::sub(&e, &p.to_re())).unwrap();
        assert!(back.is_zero());
    }

    #[test]
    fn extended_gcd() {
        for (a, b) in [(12, 18), (-7, 3), (0, 5), (5, 0)] {
            let (a, b) = (BigInt::from(a), BigInt::from(b));
            let (g, x, y) = gcd_ext(&a, &b);
            assert_eq!(g, &x * &a + &y * &b);
            assert_eq!(g, a.gcd(&b));
        }
    }
}
