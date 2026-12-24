//! Linear integer polynomials as the integer solver computes with them (`Int.Internal.Linear.Poly`): the monomials in
//! the order they are written, the leading variable the greatest one once the polynomial is sorted.
#![forbid(unsafe_code)]
use crate::elab::norm_num::result::Rat;
use crate::elab::simp_arith::{IExpr, IPoly, emod};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

/// A variable of the solver.
pub(in crate::elab) type Var = u64;

impl IPoly {
    pub fn num(k: BigInt) -> IPoly {
        IPoly { mons: vec![], k }
    }
    /// `x`.
    pub fn var(x: Var) -> IPoly {
        IPoly { mons: vec![(BigInt::one(), x)], k: BigInt::zero() }
    }
    /// `.add k x p`.
    pub fn cons(k: BigInt, x: Var, p: &IPoly) -> IPoly {
        let mut mons = Vec::with_capacity(p.mons.len() + 1);
        mons.push((k, x));
        mons.extend_from_slice(&p.mons);
        IPoly { mons, k: p.k.clone() }
    }
    pub fn is_num(&self) -> bool {
        self.mons.is_empty()
    }
    /// `Poly.isSorted`.
    pub fn is_sorted(&self) -> bool {
        self.mons.windows(2).all(|w| w[0].1 > w[1].1)
    }
    /// `Poly.norm`.
    pub fn sorted(&self) -> IPoly {
        let mut r = IPoly::num(self.k.clone());
        for (k, x) in self.mons.iter().rev() {
            r.insert(k.clone(), *x);
        }
        r
    }
    /// `Poly.mul`.
    pub fn mul(&self, k: &BigInt) -> IPoly {
        if k.is_zero() {
            return IPoly::num(BigInt::zero());
        }
        IPoly { mons: self.mons.iter().map(|(c, x)| (k * c, *x)).collect(), k: k * &self.k }
    }
    /// `Poly.addConst`.
    pub fn add_const(&self, k: &BigInt) -> IPoly {
        IPoly { mons: self.mons.clone(), k: k + &self.k }
    }
    /// `Poly.combine`.
    pub fn combine(&self, o: &IPoly) -> IPoly {
        let (a, b) = (&self.mons, &o.mons);
        let mut mons = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            if a[i].1 == b[j].1 {
                let k = &a[i].0 + &b[j].0;
                if !k.is_zero() {
                    mons.push((k, a[i].1));
                }
                i += 1;
                j += 1;
            } else if b[j].1 < a[i].1 {
                mons.push(a[i].clone());
                i += 1;
            } else {
                mons.push(b[j].clone());
                j += 1;
            }
        }
        mons.extend_from_slice(&a[i..]);
        mons.extend_from_slice(&b[j..]);
        IPoly { mons, k: &self.k + &o.k }
    }
    /// `Poly.coeff`.
    pub fn coeff(&self, x: Var) -> BigInt {
        self.mons.iter().find(|m| m.1 == x).map_or_else(BigInt::zero, |m| m.0.clone())
    }
    /// `Poly.leadCoeff`.
    pub fn lead(&self) -> BigInt {
        self.mons.first().map_or_else(BigInt::one, |m| m.0.clone())
    }
    /// `Poly.tail`.
    pub fn tail(&self) -> IPoly {
        IPoly { mons: self.mons.get(1..).unwrap_or_default().to_vec(), k: self.k.clone() }
    }
    /// `Poly.isNegEq`.
    pub fn is_neg_eq(&self, o: &IPoly) -> bool {
        self.eq_coeffs(o, true) && self.k == -&o.k
    }
    /// `eqCoeffs`.
    pub fn eq_coeffs(&self, o: &IPoly, neg: bool) -> bool {
        self.mons.len() == o.mons.len()
            && self.mons.iter().zip(&o.mons).all(|(a, b)| a.1 == b.1 && if neg { a.0 == -&b.0 } else { a.0 == b.0 })
    }
    /// `Poly.isUnsatDvd`.
    pub fn is_unsat_dvd(&self, d: &BigInt) -> bool {
        !emod(&self.k, &self.gcd_coeffs(d)).is_zero()
    }
    /// `Poly.eval?`.
    pub fn eval(&self, a: &[Rat]) -> Option<Rat> {
        let mut v = Rat::int(self.k.clone());
        for (k, x) in &self.mons {
            v = v.add(&Rat::int(k.clone()).mul(a.get(*x as usize)?));
        }
        Some(v)
    }
    /// `Poly.pickVarToElim?`.
    pub fn pick(&self) -> Option<(BigInt, Var)> {
        let (mut best, rest) = self.mons.split_first()?;
        for m in rest {
            if best.0.magnitude().is_one() {
                break;
            }
            if m.0.magnitude() < best.0.magnitude() {
                best = m;
            }
        }
        Some(best.clone())
    }
    /// The variables renamed, the monomials where they were (`Poly.reorder`, `Poly.renameVars`).
    pub fn rename(&self, f: &dyn Fn(Var) -> Var) -> IPoly {
        IPoly { mons: self.mons.iter().map(|(k, x)| (k.clone(), f(*x))).collect(), k: self.k.clone() }
    }
    /// `Poly.satisfiedLe`: unknown when a variable has no value.
    pub fn satisfied_le(&self, a: &[Rat]) -> Option<bool> {
        self.eval(a).map(|v| !v.num.is_positive())
    }
}

impl IExpr {
    /// `Expr.collectVars`.
    pub fn vars(&self, f: &mut dyn FnMut(Var)) {
        match self {
            IExpr::Num(_) => {}
            IExpr::Var(x) => f(*x),
            IExpr::Neg(a) | IExpr::MulL(_, a) | IExpr::MulR(a, _) => a.vars(f),
            IExpr::Add(a, b) | IExpr::Sub(a, b) => {
                a.vars(f);
                b.vars(f);
            }
        }
    }
    /// `Expr.renameVars`.
    pub fn rename(&self, f: &dyn Fn(Var) -> Var) -> IExpr {
        let go = |a: &IExpr| Box::new(a.rename(f));
        match self {
            IExpr::Num(_) => self.clone(),
            IExpr::Var(x) => IExpr::Var(f(*x)),
            IExpr::Neg(a) => IExpr::Neg(go(a)),
            IExpr::Add(a, b) => IExpr::Add(go(a), go(b)),
            IExpr::Sub(a, b) => IExpr::Sub(go(a), go(b)),
            IExpr::MulL(k, a) => IExpr::MulL(k.clone(), go(a)),
            IExpr::MulR(a, k) => IExpr::MulR(go(a), k.clone()),
        }
    }
}
