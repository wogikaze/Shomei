//! Abstracting occurrences of a term (Lean's `kabstract`).
use super::{Meta, R};
use crate::env::TCache;
use crate::expr::{E, Expr};

use crate::name::Name;

/// Lean's `Occurrences`. Indices are one-based and count successful matches.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Occurrences {
    All,
    Pos(Vec<u64>),
    Neg(Vec<u64>),
}

impl Occurrences {
    fn contains(&self, i: u64) -> bool {
        match self {
            Self::All => true,
            Self::Pos(indices) => indices.contains(&i),
            Self::Neg(indices) => !indices.contains(&i),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HeadIndex {
    FVar(u32),
    MVar(u32),
    Const(Name),
    Projection(Name, crate::expr::ProjIndex),
    Literal(Expr),
    Sort,
    Lambda,
    Forall,
}

impl Meta {
    /// Look through the application spine, annotations and let bodies. A let-bound
    /// head needs substitution only if the quick scan reaches a bound variable.
    fn head_index(&mut self, e: Expr) -> Option<HeadIndex> {
        let mut current = e;
        let mut expand_lets = false;
        loop {
            let head = self.st.app_fn(current);
            match self.st.get(head) {
                E::MData(_, b) => current = b,
                E::Let(_, _, v, b, _) => {
                    current = if expand_lets { self.st.instantiate1(b, v) } else { b };
                }
                E::BVar(_) if !expand_lets => {
                    current = e;
                    expand_lets = true;
                }
                E::BVar(_) => return None,
                E::FVar(x) => return Some(HeadIndex::FVar(self.st.fvar_root(x))),
                E::MVar(m) => return Some(HeadIndex::MVar(m)),
                E::Const(c, _) => return Some(HeadIndex::Const(c)),
                E::Proj(n, i, _) => return Some(HeadIndex::Projection(n, i)),
                E::Sort(_) => return Some(HeadIndex::Sort),
                E::Lam(..) => return Some(HeadIndex::Lambda),
                E::Pi(..) => return Some(HeadIndex::Forall),
                E::Nat(_) | E::BigNat(_) | E::Str(_) => return Some(HeadIndex::Literal(head)),
                E::App(..) => unreachable!("app_fn is an application head"),
            }
        }
    }

    /// Literal heads match by value: equal literals can be distinct nodes, one per store.
    fn head_matches(&mut self, e: Expr, ph: Option<HeadIndex>) -> bool {
        let h = self.head_index(e);
        let ex = &self.st.ex;
        match (h, ph) {
            (Some(HeadIndex::Literal(x)), Some(HeadIndex::Literal(y))) => match (self.st.get(x), self.st.get(y)) {
                (E::Nat(i), E::Nat(j)) => i == j,
                (E::BigNat(i), E::BigNat(j)) => ex.bignats[i as usize] == ex.bignats[j as usize],
                (E::Str(i), E::Str(j)) => ex.strs[i as usize] == ex.strs[j as usize],
                _ => false,
            },
            _ => h == ph,
        }
    }

    fn head_num_args(&self, mut e: Expr) -> usize {
        let mut n = 0;
        loop {
            n += self.st.app_nargs(e);
            match self.st.get(self.st.app_fn(e)) {
                E::MData(_, b) | E::Let(_, _, _, b, _) => e = b,
                _ => return n,
            }
        }
    }

    /// Whether `e` and `p` have the same head and number of arguments, as `kabstract` compares them.
    pub fn same_head_index(&mut self, e: Expr, p: Expr) -> bool {
        let head = self.head_index(p);
        self.head_matches(e, head) && self.head_num_args(e) == self.head_num_args(p)
    }

    pub fn kabstract(&mut self, e: Expr, p: Expr, occs: &Occurrences) -> R<Expr> {
        let e = self.instantiate_mvars(e);
        if *occs == Occurrences::All && let E::FVar(x) = self.st.get(p) {
            return Ok(self.st.abstract_fvars(e, &[x]));
        }
        let mut k = Kabs {
            p, ph: self.head_index(p), pn: self.head_num_args(p), occs,
            next_match: 1, tries: 0, plain: self.st.pool.take(),
        };
        let r = self.kabs_go(e, 0, &mut k);
        self.st.pool.give(k.plain);
        r
    }

    fn kabs_go(&mut self, e: Expr, off: u32, k: &mut Kabs<'_>) -> R<Expr> {
        if k.plain.get(e, 0).is_some() {
            return Ok(e);
        }
        let tries = k.tries;
        if self.st.ex.lbr(e) == 0 && self.head_num_args(e) == k.pn && self.head_matches(e, k.ph) {
            k.tries += 1;
            let selected = k.occs.contains(k.next_match);
            let before = (!selected).then(|| self.save());
            if self.is_def_eq(e, k.p)? {
                k.next_match += 1;
                match before {
                    None => return Ok(self.st.bvar(off)),
                    Some(s) => self.restore(s),
                }
            }
        }
        let r = match self.st.get(e) {
            E::App(f, a) => {
                let f2 = self.kabs_go(f, off, k)?;
                let a2 = self.kabs_go(a, off, k)?;
                if f2 == f && a2 == a { e } else { self.st.app(f2, a2) }
            }
            E::Proj(s, i, b) => {
                let b2 = self.kabs_go(b, off, k)?;
                if b2 == b { e } else { self.st.mk(E::Proj(s, i, b2)) }
            }
            E::MData(kv, b) => {
                let b2 = self.kabs_go(b, off, k)?;
                if b2 == b { e } else { self.st.mk(E::MData(kv, b2)) }
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.kabs_go(t, off, k)?;
                let v2 = self.kabs_go(v, off, k)?;
                let b2 = self.kabs_go(b, off + 1, k)?;
                if t2 == t && v2 == v && b2 == b { e } else { self.st.mk(E::Let(x, t2, v2, b2, nd)) }
            }
            E::Lam(x, bi, d, b) => {
                let d2 = self.kabs_go(d, off, k)?;
                let b2 = self.kabs_go(b, off + 1, k)?;
                if d2 == d && b2 == b { e } else { self.st.lam(x, bi, d2, b2) }
            }
            E::Pi(x, bi, d, b) => {
                let d2 = self.kabs_go(d, off, k)?;
                let b2 = self.kabs_go(b, off + 1, k)?;
                if d2 == d && b2 == b { e } else { self.st.pi(x, bi, d2, b2) }
            }
            _ => e,
        };
        if k.tries == tries {
            k.plain.put(e, 0, e);
        }
        Ok(r)
    }
}

/// One abstraction: the pattern, its head and number of arguments, the unifications tried so far, and the
/// subterms visited without trying one, which are left as they are with no effect.
struct Kabs<'a> {
    p: Expr,
    ph: Option<HeadIndex>,
    occs: &'a Occurrences,
    next_match: u64,
    pn: usize,
    tries: u64,
    plain: Box<TCache>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, expr::BI, meta::MKind};
    use num_bigint::BigUint;

    fn meta() -> Meta {
        Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default())
    }

    #[test]
    fn nested_let_heads_expand_only_to_identify_the_key() {
        let mut m = meta();
        let p = m.st.prop();
        let f = m.push_local(Name::ANON, p, None, BI::Default, false);
        let bvar = m.st.bvar(0);
        let inner = m.st.mk(E::Let(Name::ANON, p, bvar, bvar, false));
        let outer = m.st.mk(E::Let(Name::ANON, p, f, inner, false));
        assert_eq!(m.head_index(outer), m.head_index(f));
        assert_eq!(m.head_num_args(outer), 0);

        let low = m.st.nat_lit(2);
        let high = m.st.nat_lit((1 << 32) + 2);
        assert_ne!(m.head_index(low), m.head_index(high));
    }

    #[test]
    fn skipped_occurrence_restores_assignments_before_the_next_match() {
        let mut m = meta();
        let p = m.st.prop();
        let unary = m.st.pi(Name::ANON, BI::Default, p, p);
        let binary = m.st.pi(Name::ANON, BI::Default, p, unary);
        let op = m.push_local(Name::ANON, binary, None, BI::Default, false);
        let f = m.push_local(Name::ANON, unary, None, BI::Default, false);
        let x = m.push_local(Name::ANON, p, None, BI::Default, false);
        let y = m.push_local(Name::ANON, p, None, BI::Default, false);
        let hole = m.new_mvar(p, MKind::Natural);
        let pattern = m.st.app(f, hole);
        let a = m.st.app(f, x);
        let b = m.st.app(f, y);
        let target = m.st.apps(op, &[a, b]);
        let selected = m.kabstract(target, pattern, &Occurrences::Pos(vec![2])).unwrap();
        let var = m.st.bvar(0);
        assert_eq!(selected, m.st.apps(op, &[a, var]));
        assert_eq!(m.instantiate_mvars(hole), y);
        // The pattern's head is taken as supplied, even when it has an assignment.
        assert_eq!(m.kabstract(y, hole, &Occurrences::All).unwrap(), y);
    }

    /// A literal made in the declaration and its persisted copy are distinct nodes of one value, and the pattern
    /// matches either (Strata's `BitVecEvalProps`: `rw [← hname]` with `hname : _ = "Bv16.ULe"`, whose literal was
    /// persisted while the goal's was the declaration's).
    #[test]
    fn literal_heads_match_by_value() {
        let mut st = Store::empty();
        let s = st.ex.strs.intern("Bv16.ULe".into());
        let n = st.ex.bignats.intern(BigUint::from(1u32) << 100);
        let f = st.names.of("f");
        let fc = st.cnst(f, &[]);
        let mut cases = Vec::new();
        for lit in [E::Str(s), E::BigNat(n)] {
            let local = st.mk(lit);
            let persisted = st.persist(local).unwrap();
            assert_ne!(local, persisted);
            cases.push((st.app(fc, local), persisted));
        }
        let mut m = Meta::new(st, Env::from_consts(Vec::new()), Default::default());
        for (e, p) in cases {
            let r = m.kabstract(e, p, &Occurrences::All).unwrap();
            let E::App(_, b) = m.st.get(r) else { panic!() };
            assert!(matches!(m.st.get(b), E::BVar(0)));
        }
    }
}
