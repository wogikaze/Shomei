//! The certificate `linarith` looks for (`Mathlib/Tactic/Linarith/Oracle/`): coefficients, none negative, that add
//! the hypotheses up to `0 < 0`.  As in Mathlib: Gaussian elimination, then the simplex algorithm by Bland's rule.
//! What it finds is only searched for here; the proof made of it is checked as any other.

use super::super::norm_num::Rat;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// A rational number, in machine words while it fits.
#[derive(Clone, Debug)]
enum Q {
    Small(i64, i64),
    Big(Rat),
}

impl Q {
    const ZERO: Q = Q::Small(0, 1);
    const ONE: Q = Q::Small(1, 1);

    fn of(n: &BigInt) -> Q {
        n.to_i64().map_or_else(|| Q::Big(Rat::int(n.clone())), |n| Q::Small(n, 1))
    }
    fn small(n: i128, d: i128) -> Option<Q> {
        let g = n.gcd(&d).max(1);
        let g = if d < 0 { -g } else { g };
        Some(Q::Small(i64::try_from(n / g).ok()?, i64::try_from(d / g).ok()?))
    }
    fn big(&self) -> Rat {
        match self {
            Q::Small(n, d) => Rat::new(BigInt::from(*n), d.unsigned_abs().into()),
            Q::Big(r) => r.clone(),
        }
    }
    fn norm(r: Rat) -> Q {
        match (r.num.to_i64(), r.den.to_i64()) {
            (Some(n), Some(d)) => Q::Small(n, d),
            _ => Q::Big(r),
        }
    }
    fn sign(&self) -> Ordering {
        match self {
            Q::Small(n, _) => n.cmp(&0),
            Q::Big(r) => r.num.cmp(&BigInt::zero()),
        }
    }
    fn is_zero(&self) -> bool {
        self.sign() == Ordering::Equal
    }
    fn neg(&self) -> Q {
        match self {
            Q::Small(n, d) if *n != i64::MIN => Q::Small(-n, *d),
            _ => Q::norm(self.big().neg()),
        }
    }
    /// `self - c * o`.
    fn sub_mul(&self, c: &Q, o: &Q) -> Q {
        if let (Q::Small(a, b), Q::Small(c1, c2), Q::Small(o1, o2)) = (self, c, o) {
            let small = (|| {
                let (pn, pd) = (i128::from(*c1) * i128::from(*o1), i128::from(*c2) * i128::from(*o2));
                let g = pn.gcd(&pd).max(1);
                let (pn, pd) = (pn / g, pd / g);
                let n = i128::from(*a).checked_mul(pd)?.checked_sub(pn.checked_mul(i128::from(*b))?)?;
                Q::small(n, i128::from(*b).checked_mul(pd)?)
            })();
            if let Some(q) = small {
                return q;
            }
        }
        Q::norm(self.big().sub(&c.big().mul(&o.big())))
    }
    fn div(&self, o: &Q) -> Q {
        if let (Q::Small(a, b), Q::Small(c, d)) = (self, o)
            && let Some(q) = Q::small(i128::from(*a) * i128::from(*d), i128::from(*b) * i128::from(*c))
        {
            return q;
        }
        Q::norm(self.big().mul(&o.big().inv()))
    }
    fn cmp(&self, o: &Q) -> Ordering {
        match (self, o) {
            (Q::Small(a, b), Q::Small(c, d)) => (i128::from(*a) * i128::from(*d)).cmp(&(i128::from(*c) * i128::from(*b))),
            _ => self.big().cmp(&o.big()),
        }
    }
}

/// A row, by column, without its zeros.
type Row = BTreeMap<usize, Q>;

/// `target - c * row`.
fn subtract(target: &mut Row, row: &Row, c: &Q) {
    for (&j, v) in row {
        let entry = target.entry(j).or_insert(Q::ZERO);
        let new = entry.sub_mul(c, v);
        if new.is_zero() {
            target.remove(&j);
        } else {
            *entry = new;
        }
    }
}

fn divide(row: &mut Row, c: &Q) {
    for v in row.values_mut() {
        *v = v.div(c);
    }
}

fn at(row: &Row, j: usize) -> Q {
    row.get(&j).cloned().unwrap_or(Q::ZERO)
}

/// `Tableau`: each basic variable as a combination of the free ones, the last of which is the constant.
struct Tableau {
    basic: Vec<usize>,
    free: Vec<usize>,
    mat: Vec<Row>,
}

/// `Gauss.getTableau`.
fn gauss(mut mat: Vec<Row>, columns: usize) -> Tableau {
    let n = mat.len();
    let (mut free, mut basic) = (Vec::new(), Vec::new());
    let (mut row, mut col) = (0, 0);
    while row < n && col < columns {
        let Some(found) = (row..n).find(|&i| mat[i].contains_key(&col)) else {
            free.push(col);
            col += 1;
            continue;
        };
        mat.swap(row, found);
        let c = at(&mat[row], col);
        divide(&mut mat[row], &c);
        let pivot = std::mem::take(&mut mat[row]);
        for other in &mut mat {
            if let Some(c) = other.get(&col).cloned() {
                subtract(other, &pivot, &c);
            }
        }
        mat[row] = pivot;
        basic.push(col);
        row += 1;
        col += 1;
    }
    free.extend(col..columns);
    let mut place = vec![usize::MAX; columns];
    for (i, &j) in free.iter().enumerate() {
        place[j] = i;
    }
    mat.truncate(basic.len());
    let mat = mat
        .into_iter()
        .enumerate()
        .map(|(i, row)| row.into_iter().filter(|(j, _)| *j != basic[i]).map(|(j, v)| (place[j], v.neg())).collect())
        .collect();
    Tableau { basic, free, mat }
}

impl Tableau {
    fn success(&self) -> bool {
        let last = self.free.len() - 1;
        at(&self.mat[0], last).sign() == Ordering::Greater && self.mat.iter().all(|r| at(r, last).sign() != Ordering::Less)
    }

    /// `chooseEnteringVar`; none when there is no certificate.
    fn entering(&self) -> Option<usize> {
        let last = self.free.len() - 1;
        self.mat[0].iter().filter(|(j, v)| **j < last && v.sign() == Ordering::Greater).map(|(j, _)| *j).min_by_key(|&j| self.free[j])
    }

    /// `chooseExitingVar`.
    fn exiting(&self, enter: usize) -> Option<usize> {
        let last = self.free.len() - 1;
        let mut best: Option<(usize, Q)> = None;
        for i in 1..self.basic.len() {
            let c = at(&self.mat[i], enter);
            if c.sign() != Ordering::Less {
                continue;
            }
            let coef = at(&self.mat[i], last).neg().div(&c);
            let better = best.as_ref().is_none_or(|(k, b)| match coef.cmp(b) {
                Ordering::Less => true,
                Ordering::Equal => self.basic[i] < self.basic[*k],
                Ordering::Greater => false,
            });
            if better {
                best = Some((i, coef));
            }
        }
        best.map(|(i, _)| i)
    }

    /// `doPivotOperation`.
    fn pivot(&mut self, exit: usize, enter: usize) {
        let c = at(&self.mat[exit], enter);
        let row = std::mem::take(&mut self.mat[exit]);
        for (i, other) in self.mat.iter_mut().enumerate() {
            if i != exit && let Some(v) = other.get(&enter) {
                let coef = v.div(&c);
                subtract(other, &row, &coef);
                other.insert(enter, coef);
            }
        }
        let mut row = row;
        row.insert(enter, Q::ONE.neg());
        divide(&mut row, &c.neg());
        self.mat[exit] = row;
        std::mem::swap(&mut self.basic[exit], &mut self.free[enter]);
    }
}

/// `produceCertificate`: how often to take each of the hypotheses, given as the coefficients of their left sides by
/// monomial (of `monomials`) and whether they are strict.  None when there is no contradiction; an error when `tick`
/// says to stop.
pub(super) fn certificate(hyps: &[(BTreeMap<usize, BigInt>, bool)], monomials: usize, tick: &mut dyn FnMut() -> bool) -> Result<Option<Vec<BigInt>>, ()> {
    let m = hyps.len();
    // `stateLP`: the strict ones' coefficients add up to the objective, and all of them to one at most.
    let mut rows = vec![Row::new(); monomials + 2];
    rows[0].insert(0, Q::ONE.neg());
    rows[1].insert(1, Q::ONE);
    rows[1].insert(m + 2, Q::ONE.neg());
    for (i, (form, strict)) in hyps.iter().enumerate() {
        if *strict {
            rows[0].insert(i + 2, Q::ONE);
        }
        rows[1].insert(i + 2, Q::ONE);
        for (&j, c) in form {
            if !c.is_zero() {
                rows[j + 2].insert(i + 2, Q::of(c));
            }
        }
    }
    let mut t = gauss(rows, m + 3);
    while !t.success() {
        if !tick() {
            return Err(());
        }
        let Some(enter) = t.entering() else { return Ok(None) };
        let Some(exit) = t.exiting(enter) else { return Ok(None) };
        t.pivot(exit, enter);
    }
    let last = t.free.len() - 1;
    let mut values = vec![Rat::int(BigInt::zero()); m];
    for i in 1..t.basic.len() {
        if let Some(k) = t.basic[i].checked_sub(2)
            && k < m
        {
            values[k] = at(&t.mat[i], last).big();
        }
    }
    let den = values.iter().fold(BigInt::from(1), |acc, v| acc.lcm(&BigInt::from(v.den.clone())));
    let counts: Vec<BigInt> = values.iter().map(|v| &v.num * (&den / BigInt::from(v.den.clone()))).collect();
    Ok(counts.iter().all(|c| !c.is_negative()).then_some(counts))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(hyps: &[(&[(usize, i64)], bool)], monomials: usize) -> Option<Vec<BigInt>> {
        let hyps: Vec<_> = hyps.iter().map(|(f, s)| (f.iter().map(|&(j, c)| (j, BigInt::from(c))).collect::<BTreeMap<_, _>>(), *s)).collect();
        let found = certificate(&hyps, monomials, &mut || true).unwrap();
        if let Some(c) = &found {
            for j in 0..monomials {
                let sum: BigInt = hyps.iter().zip(c).map(|((f, _), c)| f.get(&j).cloned().unwrap_or_default() * c).sum();
                assert!(sum.is_zero());
            }
            assert!(hyps.iter().zip(c).any(|((_, strict), c)| *strict && !c.is_zero()));
        }
        found
    }

    #[test]
    fn a_contradiction_is_found_and_adds_up() {
        // -1 < 0, x - 3 ≤ 0, 5 - x < 0 (the monomial 0 is the constant).
        assert!(run(&[(&[(0, -1)], true), (&[(1, 1), (0, -3)], false), (&[(1, -1), (0, 5)], true)], 2).is_some());
        // 2x + 3y ≤ 5, x ≥ 1, y ≥ 2.
        assert!(run(&[(&[(0, -1)], true), (&[(1, 2), (2, 3), (0, -5)], false), (&[(1, -1), (0, 1)], false), (&[(2, -1), (0, 2)], false)], 3).is_some());
    }

    #[test]
    fn without_a_contradiction_there_is_none() {
        assert!(run(&[(&[(0, -1)], true), (&[(1, 1), (0, -5)], false), (&[(1, -1), (0, 3)], true)], 2).is_none());
        assert!(run(&[(&[(1, 1)], false), (&[(1, -1)], false)], 2).is_none());
    }
}
