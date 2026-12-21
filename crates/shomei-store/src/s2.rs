//! Comparing two elaborations of the same declaration, as the subset
//! guarantee compares them (S2 in `language/subset-guarantee.md`).
//!
//! Two results agree when they have the same name, kind and universe
//! parameters, the same type including binder names and binder information,
//! and, for definitions, the same value up to the proofs inside it.  The
//! proof of a theorem is not compared.

use crate::{
    decl::{ConstVal, Decl},
    expr::{E, ExprId},
    name::NameId,
    store::Store,
};
use rustc_hash::FxHashSet;

/// Where two declarations differ.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mismatch {
    /// One is a definition where the other is, say, a theorem.
    Kind { left: &'static str, right: &'static str },
    /// The constants of the two units have different names.
    Names,
    LevelParams(NameId),
    Type(NameId),
    /// The values differ outside of proofs.
    Value(NameId),
    /// A field other than the type and value differs (reducibility hints,
    /// safety, the numbers of an inductive type, a recursor rule, ...).
    Field(NameId, &'static str),
}

/// A comparison of declarations whose terms live in one store.
pub struct Comparison<'a> {
    store: &'a Store,
    /// Whether a constant is a theorem (in either result): an application
    /// of one is a proof.
    is_theorem: &'a dyn Fn(NameId) -> bool,
    seen: FxHashSet<(ExprId, ExprId)>,
}

impl<'a> Comparison<'a> {
    pub fn new(store: &'a Store, is_theorem: &'a dyn Fn(NameId) -> bool) -> Self {
        Self { store, is_theorem, seen: FxHashSet::default() }
    }

    /// Whether a term is recognizably a proof: an application of a theorem,
    /// possibly under binders.
    fn is_proof(&self, mut e: ExprId) -> bool {
        loop {
            match self.store.node(e).view() {
                E::App(f, _) => e = f,
                E::Lam(_, _, _, body) | E::Let(_, _, _, body, _) | E::MData(_, body) => e = body,
                E::Const(name, _) => return (self.is_theorem)(name),
                _ => return false,
            }
        }
    }

    /// Whether two values are the same up to the proofs inside them.
    pub fn values_agree(&mut self, a: ExprId, b: ExprId) -> bool {
        if a == b || !self.seen.insert((a, b)) {
            return true;
        }
        if self.is_proof(a) && self.is_proof(b) {
            return true;
        }
        match (self.store.node(a).view(), self.store.node(b).view()) {
            (E::App(f, x), E::App(g, y)) => self.values_agree(f, g) && self.values_agree(x, y),
            (E::Lam(n, bi, t, body), E::Lam(n2, bi2, t2, body2))
            | (E::Pi(n, bi, t, body), E::Pi(n2, bi2, t2, body2)) => {
                n == n2 && bi == bi2 && self.values_agree(t, t2) && self.values_agree(body, body2)
            }
            (E::Let(n, t, v, body, nondep), E::Let(n2, t2, v2, body2, nondep2)) => {
                n == n2
                    && nondep == nondep2
                    && self.values_agree(t, t2)
                    && self.values_agree(v, v2)
                    && self.values_agree(body, body2)
            }
            (E::MData(_, x), _) => self.values_agree(x, b),
            (_, E::MData(_, y)) => self.values_agree(a, y),
            (E::Proj(s, i, x), E::Proj(s2, i2, y)) => s == s2 && i == i2 && self.values_agree(x, y),
            // Leaves with the same structure have the same index.
            _ => false,
        }
    }

    fn const_val(&mut self, a: &ConstVal, b: &ConstVal, out: &mut Vec<Mismatch>) {
        if a.lparams != b.lparams {
            out.push(Mismatch::LevelParams(a.name));
        }
        if a.ty != b.ty {
            out.push(Mismatch::Type(a.name));
        }
    }

    fn value(&mut self, name: NameId, a: ExprId, b: ExprId, out: &mut Vec<Mismatch>) {
        if !self.values_agree(a, b) {
            out.push(Mismatch::Value(name));
        }
    }

    /// The differences between two declarations of the same constants.
    pub fn compare(&mut self, a: &Decl, b: &Decl) -> Vec<Mismatch> {
        let mut out = Vec::new();
        if a.kind() != b.kind() {
            return vec![Mismatch::Kind { left: a.kind(), right: b.kind() }];
        }
        let (consts_a, consts_b) = (a.consts(), b.consts());
        if consts_a.len() != consts_b.len() || consts_a.iter().zip(&consts_b).any(|(x, y)| x.name != y.name) {
            return vec![Mismatch::Names];
        }
        for (x, y) in consts_a.iter().zip(&consts_b) {
            self.const_val(x, y, &mut out);
        }
        let field = |same: bool, name: NameId, what: &'static str, out: &mut Vec<Mismatch>| {
            if !same {
                out.push(Mismatch::Field(name, what));
            }
        };
        match (a, b) {
            (Decl::Axiom { val, is_unsafe }, Decl::Axiom { is_unsafe: u2, .. }) => {
                field(is_unsafe == u2, val.name, "isUnsafe", &mut out);
            }
            (
                Decl::Def { val, value, hints, safety, all },
                Decl::Def { value: v2, hints: h2, safety: s2, all: a2, .. },
            ) => {
                self.value(val.name, *value, *v2, &mut out);
                field(hints == h2, val.name, "hints", &mut out);
                field(safety == s2, val.name, "safety", &mut out);
                field(all == a2, val.name, "all", &mut out);
            }
            // The proof of a theorem is not part of the comparison.
            (Decl::Thm { val, all, .. }, Decl::Thm { all: a2, .. }) => {
                field(all == a2, val.name, "all", &mut out);
            }
            (Decl::Opaque { val, value, is_unsafe, all }, Decl::Opaque { value: v2, is_unsafe: u2, all: a2, .. }) => {
                self.value(val.name, *value, *v2, &mut out);
                field(is_unsafe == u2, val.name, "isUnsafe", &mut out);
                field(all == a2, val.name, "all", &mut out);
            }
            (Decl::Quot { val, kind }, Decl::Quot { kind: k2, .. }) => {
                field(kind == k2, val.name, "kind", &mut out);
            }
            (Decl::Inductive { types, ctors, recs }, Decl::Inductive { types: t2, ctors: c2, recs: r2 }) => {
                for (x, y) in types.iter().zip(t2) {
                    let n = x.val.name;
                    field(x.num_params == y.num_params, n, "numParams", &mut out);
                    field(x.num_indices == y.num_indices, n, "numIndices", &mut out);
                    field(x.all == y.all, n, "all", &mut out);
                    field(x.ctors == y.ctors, n, "ctors", &mut out);
                    field(x.num_nested == y.num_nested, n, "numNested", &mut out);
                    field(x.is_rec == y.is_rec, n, "isRec", &mut out);
                    field(x.is_unsafe == y.is_unsafe, n, "isUnsafe", &mut out);
                    field(x.is_reflexive == y.is_reflexive, n, "isReflexive", &mut out);
                }
                for (x, y) in ctors.iter().zip(c2) {
                    let n = x.val.name;
                    field(x.induct == y.induct, n, "induct", &mut out);
                    field(x.cidx == y.cidx, n, "cidx", &mut out);
                    field(x.num_params == y.num_params, n, "numParams", &mut out);
                    field(x.num_fields == y.num_fields, n, "numFields", &mut out);
                    field(x.is_unsafe == y.is_unsafe, n, "isUnsafe", &mut out);
                }
                for (x, y) in recs.iter().zip(r2) {
                    let n = x.val.name;
                    field(x.all == y.all, n, "all", &mut out);
                    field(x.num_params == y.num_params, n, "numParams", &mut out);
                    field(x.num_indices == y.num_indices, n, "numIndices", &mut out);
                    field(x.num_motives == y.num_motives, n, "numMotives", &mut out);
                    field(x.num_minors == y.num_minors, n, "numMinors", &mut out);
                    field(x.k == y.k, n, "k", &mut out);
                    field(x.is_unsafe == y.is_unsafe, n, "isUnsafe", &mut out);
                    let rules = x.rules.len() == y.rules.len()
                        && x.rules.iter().zip(&y.rules).all(|(r, s)| {
                            r.ctor == s.ctor && r.nfields == s.nfields && self.values_agree(r.rhs, s.rhs)
                        });
                    field(rules, n, "rules", &mut out);
                }
            }
            _ => unreachable!("the kinds were compared"),
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BinderInfo, LevelId,
        decl::{Hints, Safety},
        store::Terms,
    };

    #[test]
    fn theorem_proofs_and_proofs_inside_values_are_not_compared() {
        let store = Store::new();
        let n = |s: &str| store.names.dotted(s);
        let mut t = Terms::new(&store);
        let nat = t.const_with(n("Nat"), &[]);
        let prop = t.sort(LevelId::ZERO);
        let b0 = t.bvar(0);
        let ty = t.pi(n("x"), BinderInfo::Default, nat, prop);
        let ty_implicit = t.pi(n("x"), BinderInfo::Implicit, nat, prop);
        let ty_renamed = t.pi(n("y"), BinderInfo::Default, nat, prop);
        let (proof1, proof2) = (t.const_with(n("lemma1"), &[]), t.const_with(n("lemma2"), &[]));
        let mk = t.const_with(n("Subtype.mk"), &[]);
        let three = t.nat(3);
        let four = t.nat(4);
        let p1 = t.app(proof1, b0);
        let p2 = t.app(proof2, three);
        let v1 = t.apps(mk, &[three, p1]);
        let v2 = t.apps(mk, &[three, p2]);
        let v3 = t.apps(mk, &[four, p1]);
        let p = |t: &mut Terms<'_>, e| t.promote(e);
        let (ty, ty_implicit, ty_renamed) = (p(&mut t, ty), p(&mut t, ty_implicit), p(&mut t, ty_renamed));
        let (v1, v2, v3, proof1, proof2) =
            (p(&mut t, v1), p(&mut t, v2), p(&mut t, v3), p(&mut t, proof1), p(&mut t, proof2));
        let is_theorem = |c: NameId| c == n("lemma1") || c == n("lemma2");
        let mut cmp = Comparison::new(&store, &is_theorem);

        let val = |ty| ConstVal { name: n("foo"), lparams: vec![n("u")], ty };
        let thm = |ty, value| Decl::Thm { val: val(ty), value: Some(value), all: vec![n("foo")] };
        assert_eq!(cmp.compare(&thm(ty, proof1), &thm(ty, proof2)), []);
        // Binder information and binder names are part of the type.
        assert_eq!(cmp.compare(&thm(ty, proof1), &thm(ty_implicit, proof1)), [Mismatch::Type(n("foo"))]);
        assert_eq!(cmp.compare(&thm(ty, proof1), &thm(ty_renamed, proof1)), [Mismatch::Type(n("foo"))]);

        let def = |value, hints| Decl::Def { val: val(ty), value, hints, safety: Safety::Safe, all: vec![n("foo")] };
        // Values that differ only in a proof agree; a different datum does not.
        assert_eq!(cmp.compare(&def(v1, Hints::Abbrev), &def(v2, Hints::Abbrev)), []);
        assert_eq!(cmp.compare(&def(v1, Hints::Abbrev), &def(v3, Hints::Abbrev)), [Mismatch::Value(n("foo"))]);
        assert_eq!(
            cmp.compare(&def(v1, Hints::Abbrev), &def(v1, Hints::Regular(2))),
            [Mismatch::Field(n("foo"), "hints")]
        );
        assert_eq!(
            cmp.compare(&def(v1, Hints::Abbrev), &thm(ty, v1)),
            [Mismatch::Kind { left: "def", right: "thm" }]
        );
        let other = Decl::Thm {
            val: ConstVal { name: n("bar"), lparams: vec![n("u")], ty },
            value: Some(proof1),
            all: vec![n("bar")],
        };
        assert_eq!(cmp.compare(&thm(ty, proof1), &other), [Mismatch::Names]);
        let fewer =
            Decl::Thm { val: ConstVal { name: n("foo"), lparams: vec![], ty }, value: Some(proof1), all: vec![n("foo")] };
        assert_eq!(cmp.compare(&thm(ty, proof1), &fewer), [Mismatch::LevelParams(n("foo"))]);
    }
}
