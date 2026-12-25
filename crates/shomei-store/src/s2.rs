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
use rustc_hash::{FxHashMap, FxHashSet};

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

/// Where two terms first differ, in words: for the report of a mismatch.
/// `None` when they are the same term.
pub fn first_difference(store: &Store, a: ExprId, b: ExprId) -> Option<String> {
    difference(store, a, b, 0, &mut FxHashSet::default())
}

/// [`first_difference`] of a term and what a text written from it read back as
/// ([`Comparison::reads_back`]): a binder of `original` with a hygienic name
/// differs from none.
pub fn first_difference_read(store: &Store, original: ExprId, read: ExprId) -> Option<String> {
    difference(store, original, read, 1, &mut FxHashSet::default())
}

/// [`first_difference`] of a closed statement and what a text written from it
/// read back as ([`Comparison::reads_back_closed`]): the names of binders
/// differ from none.
pub fn first_difference_read_closed(store: &Store, original: ExprId, read: ExprId) -> Option<String> {
    difference(store, original, read, 2, &mut FxHashSet::default())
}

/// `names`: how the names of binders are compared (0: as they are, up to the
/// numbering of hygienic names; 1: a binder of `a` with a name no text can
/// write differs from none; 2: no names differ).
fn difference(store: &Store, a: ExprId, b: ExprId, names: u8, seen: &mut FxHashSet<(ExprId, ExprId)>) -> Option<String> {
        let go = |store: &Store, a: ExprId, b: ExprId, seen: &mut FxHashSet<(ExprId, ExprId)>| difference(store, a, b, names, seen);
        if a == b || !seen.insert((a, b)) {
            return None;
        }
        let name = |n: NameId| store.names.display(n);
        let hygienic = |n: NameId, n2: NameId| {
            if names == 2 {
                return true;
            }
            if names == 1 {
                return store.names.has_macro_scopes(n) || n == NameId::ANON || store.names.display(n) == "_";
            }
            store.names.has_macro_scopes(n) && store.names.has_macro_scopes(n2) && store.names.erase_macro_scopes(n) == store.names.erase_macro_scopes(n2)
        };
        let binder = |what: &str, n: NameId, bi: crate::BinderInfo, n2: NameId, bi2: crate::BinderInfo| {
            if n != n2 && !hygienic(n, n2) {
                Some(format!("{what} binder `{}` and `{}`", name(n), name(n2)))
            } else if bi != bi2 {
                Some(format!("{what} binder `{}`: {bi:?} and {bi2:?}", name(n)))
            } else {
                None
            }
        };
        let found = match (store.node(a).view(), store.node(b).view()) {
            (E::App(f, _), E::App(g, _)) if is_hygienic_literal(store, a) && is_hygienic_literal(store, b) => go(store, f, g, seen),
            (E::App(f, x), E::App(g, y)) => go(store, f, g, seen).or_else(|| go(store, x, y, seen)),
            (E::Lam(n, bi, t, body), E::Lam(n2, bi2, t2, body2)) => binder("fun", n, bi, n2, bi2)
                .or_else(|| go(store, t, t2, seen))
                .or_else(|| go(store, body, body2, seen)),
            (E::Pi(n, bi, t, body), E::Pi(n2, bi2, t2, body2)) => binder("∀", n, bi, n2, bi2)
                .or_else(|| go(store, t, t2, seen))
                .or_else(|| go(store, body, body2, seen)),
            (E::Let(n, t, v, body, nondep), E::Let(n2, t2, v2, body2, nondep2)) => {
                if n != n2 && !hygienic(n, n2) {
                    Some(format!("let binder `{}` and `{}`", name(n), name(n2)))
                } else if nondep != nondep2 {
                    Some(format!("let `{}`: `let` and `have`", name(n)))
                } else {
                    go(store, t, t2, seen).or_else(|| go(store, v, v2, seen)).or_else(|| go(store, body, body2, seen))
                }
            }
            (E::MData(_, x), _) => go(store, x, b, seen),
            (_, E::MData(_, y)) => go(store, a, y, seen),
            (E::Proj(s, i, x), E::Proj(s2, i2, y)) if s == s2 && i == i2 => go(store, x, y, seen),
            (E::Const(n, us), E::Const(n2, us2)) => Some(if n != n2 {
                format!("constant `{}` and `{}`", name(n), name(n2))
            } else {
                let show = |us: crate::LevelsId| {
                    store.levels.list_items(us).iter().map(|&u| store.levels.display(&store.names, u)).collect::<Vec<_>>().join(", ")
                };
                format!("universe levels of `{}`: {{{}}} and {{{}}}", name(n), show(us), show(us2))
            }),
            (E::Sort(u), E::Sort(u2)) => Some(format!(
                "sort `{}` and `{}`",
                store.levels.display(&store.names, u),
                store.levels.display(&store.names, u2)
            )),
            (x, y) => Some(format!("{} `{}` and {} `{}`", shape(&x), show(store, a, 160), shape(&y), show(store, b, 160))),
        };
    fn shape(e: &E) -> &'static str {
        match e {
            E::BVar(_) => "a bound variable",
            E::FVar(_) => "a free variable",
            E::MVar(_) => "a metavariable",
            E::Sort(_) => "a sort",
            E::Const(..) => "a constant",
            E::App(..) => "an application",
            E::Lam(..) => "a function",
            E::Pi(..) => "a function type",
            E::Let(..) => "a let",
            E::Nat(_) => "a number",
            E::Str(_) => "a string",
            E::MData(..) => "metadata",
            E::Proj(..) => "a projection",
        }
    }
    found
}

/// A term in brief, for a report: applications flat, bound variables by their indices, cut off after about `limit`
/// characters.
pub fn show(store: &Store, e: ExprId, limit: usize) -> String {
    fn go(store: &Store, e: ExprId, limit: usize, nested: bool, out: &mut String) {
        if out.len() >= limit {
            if !out.ends_with('…') {
                out.push('…');
            }
            return;
        }
        let open = |out: &mut String| {
            if nested {
                out.push('(');
            }
        };
        let close = |out: &mut String| {
            if nested {
                out.push(')');
            }
        };
        match store.node(e).view() {
            E::BVar(i) => out.push_str(&format!("#{i}")),
            E::FVar(_) => out.push_str("<fvar>"),
            E::MVar(_) => out.push_str("<mvar>"),
            E::Sort(u) => out.push_str(&format!("Sort {}", store.levels.display(&store.names, u))),
            E::Const(n, _) => out.push_str(&store.names.display(n)),
            E::Nat(_) => out.push_str("<number>"),
            E::Str(_) => out.push_str("<string>"),
            E::App(..) => {
                let (mut head, mut args) = (e, Vec::new());
                while let E::App(f, x) = store.node(head).view() {
                    args.push(x);
                    head = f;
                }
                open(out);
                go(store, head, limit, true, out);
                for x in args.into_iter().rev() {
                    out.push(' ');
                    go(store, x, limit, true, out);
                }
                close(out);
            }
            E::Lam(n, _, _, body) => {
                open(out);
                out.push_str(&format!("fun {} => ", store.names.display(n)));
                go(store, body, limit, false, out);
                close(out);
            }
            E::Pi(n, _, t, body) => {
                open(out);
                out.push_str(&format!("∀ {} : ", store.names.display(n)));
                go(store, t, limit, true, out);
                out.push_str(", ");
                go(store, body, limit, false, out);
                close(out);
            }
            E::Let(n, _, v, body, _) => {
                open(out);
                out.push_str(&format!("let {} := ", store.names.display(n)));
                go(store, v, limit, true, out);
                out.push_str("; ");
                go(store, body, limit, false, out);
                close(out);
            }
            E::MData(_, x) => go(store, x, limit, nested, out),
            E::Proj(_, i, x) => {
                go(store, x, limit, true, out);
                out.push_str(&format!(".{}", i + 1));
            }
        }
    }
    let mut out = String::new();
    go(store, e, limit, false, &mut out);
    out
}

/// Whether a term is the literal of a hygienic name with its number, `Lean.Name.num (Lean.Name.str p "_hyg") n`: the
/// label of a `sorry`, which a definition with a hole in it holds.  Its number counts what the elaborator did before,
/// as that of a binder's name does, and is compared no more than it.
fn is_hygienic_literal(store: &Store, e: ExprId) -> bool {
    let applied = |e: ExprId, name: &str| match store.node(e).view() {
        E::App(f, y) => match store.node(f).view() {
            E::App(g, x) => match store.node(g).view() {
                E::Const(c, _) if store.names.display(c) == name => Some((x, y)),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    };
    applied(e, "Lean.Name.num")
        .and_then(|(p, _)| applied(p, "Lean.Name.str"))
        .is_some_and(|(_, last)| matches!(store.node(last).view(), E::Str(s) if store.names.string(s) == "_hyg"))
}

/// A comparison of declarations whose terms live in one store.
pub struct Comparison<'a> {
    store: &'a Store,
    /// Whether a constant is a theorem (in either result): an application
    /// of one is a proof.
    is_theorem: &'a dyn Fn(NameId) -> bool,
    /// The pairs compared so far, as types or as values, with the result.
    seen: FxHashMap<(ExprId, ExprId, bool), bool>,
    /// A binder with a hygienic name on the left agrees with any binder
    /// on the right ([`Comparison::reads_back`]).
    hygienic_any: bool,
    /// Binders agree whatever their names
    /// ([`Comparison::reads_back_closed`]).
    any_names: bool,
    /// Constants that stand for one another ([`Comparison::pairing`]).
    pairs: Option<Pairs<'a>>,
}

/// Constants of the left that stand for constants of the right, one for one.
struct Pairs<'a> {
    /// Whether two constants with different names may stand for one another.
    alike: &'a dyn Fn(NameId, NameId) -> bool,
    left: FxHashMap<NameId, NameId>,
    right: FxHashMap<NameId, NameId>,
    /// The pairs are given ([`Comparison::paired`]): no more are made, and a term that is on both sides agrees
    /// with itself only when no paired constant is in it.
    given: bool,
    /// Whether a term mentions a paired constant.
    mentions: FxHashMap<ExprId, bool>,
}

impl<'a> Comparison<'a> {
    pub fn new(store: &'a Store, is_theorem: &'a dyn Fn(NameId) -> bool) -> Self {
        Self { store, is_theorem, seen: FxHashMap::default(), hygienic_any: false, any_names: false, pairs: None }
    }

    /// A comparison up to the names of constants that are `alike`: a constant of the left agrees with a constant
    /// of the right under another name when the two may stand for one another, and from then on with no other.
    ///
    /// For the constants a proof makes for itself (a matcher, a lemma for a part of the proof), whose names count
    /// what the elaborator made before them: nothing outside the proof refers to them.
    ///
    /// A term that is on both sides agrees with itself without being looked into, so a constant that is paired
    /// with another may still have met itself: [`Comparison::paired`] reads again with the pairs found.
    pub fn pairing(mut self, alike: &'a dyn Fn(NameId, NameId) -> bool) -> Self {
        self.pairs = Some(Pairs { alike, left: FxHashMap::default(), right: FxHashMap::default(), given: false, mentions: FxHashMap::default() });
        self
    }

    /// The pairs a comparison made ([`Comparison::pairing`]), left with right.
    pub fn pairs(&self) -> Vec<(NameId, NameId)> {
        self.pairs.as_ref().map(|p| p.left.iter().map(|(&a, &b)| (a, b)).collect()).unwrap_or_default()
    }

    /// A comparison under the pairs given, and no others: a paired constant agrees with its partner alone, not
    /// with itself.
    pub fn paired(mut self, pairs: &[(NameId, NameId)]) -> Self {
        self.pairs = Some(Pairs {
            alike: &|_, _| false,
            left: pairs.iter().copied().collect(),
            right: pairs.iter().map(|&(a, b)| (b, a)).collect(),
            given: true,
            mentions: FxHashMap::default(),
        });
        self
    }

    /// Whether the constants `a` of the left and `b` of the right, of different names, stand for one another.
    fn stand_for(&mut self, a: NameId, b: NameId) -> bool {
        let Some(pairs) = &mut self.pairs else { return false };
        match (pairs.left.get(&a), pairs.right.get(&b)) {
            (Some(&x), Some(&y)) => x == b && y == a,
            (None, None) if !pairs.given && (pairs.alike)(a, b) => {
                pairs.left.insert(a, b);
                pairs.right.insert(b, a);
                true
            }
            _ => false,
        }
    }

    /// Whether a paired constant is in `e`.
    fn mentions_paired(&mut self, e: ExprId) -> bool {
        let store = self.store;
        let Some(pairs) = &mut self.pairs else { return false };
        let mut stack = vec![(e, false)];
        while let Some((x, visited)) = stack.pop() {
            if pairs.mentions.contains_key(&x) {
                continue;
            }
            let children: Vec<ExprId> = match store.node(x).view() {
                E::App(f, a) => vec![f, a],
                E::Lam(_, _, t, body) | E::Pi(_, _, t, body) => vec![t, body],
                E::Let(_, t, v, body, _) => vec![t, v, body],
                E::MData(_, y) | E::Proj(_, _, y) => vec![y],
                E::Const(n, _) => {
                    pairs.mentions.insert(x, pairs.left.contains_key(&n) || pairs.right.contains_key(&n));
                    continue;
                }
                _ => {
                    pairs.mentions.insert(x, false);
                    continue;
                }
            };
            if visited {
                let found = children.iter().any(|c| pairs.mentions[c]);
                pairs.mentions.insert(x, found);
            } else {
                stack.push((x, true));
                stack.extend(children.into_iter().filter(|c| !pairs.mentions.contains_key(c)).map(|c| (c, false)));
            }
        }
        pairs.mentions[&e]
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

    /// Whether two binder names are the same for the comparison: the same
    /// name, or two hygienic names made from the same name.
    ///
    /// A macro expansion gives the binders it introduces names that no
    /// source text can refer to (`x._@.Module._hyg.42`).  The number counts
    /// the expansions the elaborator made before that one; two elaborators
    /// that expand in a different order, or one that does not elaborate
    /// every proof, number them differently (the official Lean and Leap do,
    /// premise V9).  Nothing a user writes can tell the numbers apart.
    fn binders_agree(&self, a: NameId, b: NameId) -> bool {
        a == b || self.any_names || {
            let names = &self.store.names;
            if self.hygienic_any {
                // A name no text can write: one a macro made, or the placeholder itself.
                return names.has_macro_scopes(a) || a == NameId::ANON || names.display(a) == "_";
            }
            names.has_macro_scopes(a) && names.has_macro_scopes(b) && names.erase_macro_scopes(a) == names.erase_macro_scopes(b)
        }
    }

    /// Whether two terms are the same up to the numbering of hygienic
    /// binder names, and, when `values`, up to the proofs inside them and
    /// to metadata.
    fn agree(&mut self, a: ExprId, b: ExprId, values: bool) -> bool {
        if a == b {
            return !self.pairs.as_ref().is_some_and(|p| p.given) || !self.mentions_paired(a);
        }
        if let Some(&known) = self.seen.get(&(a, b, values)) {
            return known;
        }
        let result = values && self.is_proof(a) && self.is_proof(b) || self.agree_nodes(a, b, values);
        self.seen.insert((a, b, values), result);
        result
    }

    fn agree_nodes(&mut self, a: ExprId, b: ExprId, values: bool) -> bool {
        match (self.store.node(a).view(), self.store.node(b).view()) {
            (E::App(f, _), E::App(g, _)) if is_hygienic_literal(self.store, a) && is_hygienic_literal(self.store, b) => self.agree(f, g, values),
            (E::App(..), E::App(..)) => {
                // Along the spine without recursion: applications nest deep.
                let (mut f, mut g) = (a, b);
                let mut args = Vec::new();
                while let (E::App(f2, x), E::App(g2, y)) = (self.store.node(f).view(), self.store.node(g).view()) {
                    if f == g {
                        break;
                    }
                    args.push((x, y));
                    (f, g) = (f2, g2);
                }
                self.agree(f, g, values) && args.into_iter().all(|(x, y)| self.agree(x, y, values))
            }
            (E::Lam(n, bi, t, body), E::Lam(n2, bi2, t2, body2))
            | (E::Pi(n, bi, t, body), E::Pi(n2, bi2, t2, body2)) => {
                self.binders_agree(n, n2) && bi == bi2 && self.agree(t, t2, values) && self.agree(body, body2, values)
            }
            (E::Let(n, t, v, body, nondep), E::Let(n2, t2, v2, body2, nondep2)) => {
                self.binders_agree(n, n2)
                    && nondep == nondep2
                    && self.agree(t, t2, values)
                    && self.agree(v, v2, values)
                    && self.agree(body, body2, values)
            }
            // The export the host's declarations are read from carries no metadata, as lean4export's.
            (E::MData(_, x), _) => self.agree(x, b, values),
            (_, E::MData(_, y)) => self.agree(a, y, values),
            (E::Proj(s, i, x), E::Proj(s2, i2, y)) => s == s2 && i == i2 && self.agree(x, y, values),
            (E::Const(n, us), E::Const(n2, us2)) => n != n2 && us == us2 && self.stand_for(n, n2),
            // Leaves with the same structure have the same index.
            _ => false,
        }
    }

    /// Whether two values are the same up to the proofs inside them.
    pub fn values_agree(&mut self, a: ExprId, b: ExprId) -> bool {
        self.agree(a, b, true)
    }

    /// Whether two types are the same: the same terms, up to the numbering
    /// of hygienic binder names.
    pub fn types_agree(&mut self, a: ExprId, b: ExprId) -> bool {
        self.agree(a, b, false)
    }

    /// Whether `read`, a term made by reading a text, is the term
    /// `original` the text was written from: the same term, but that a
    /// binder of `original` with a hygienic name may have any name in
    /// `read`.  No text can write a hygienic name, or refer to it.
    /// Whether `read`, made by reading a text, is the closed statement
    /// `original` the text was written from, up to the names of bound
    /// variables: a statement written out on its own binds its variables
    /// again, under whatever names the text could give them.
    pub fn reads_back_closed(&mut self, original: ExprId, read: ExprId) -> bool {
        let before = std::mem::replace(&mut self.any_names, true);
        let seen = std::mem::take(&mut self.seen);
        let result = self.agree(original, read, false);
        self.seen = seen;
        self.any_names = before;
        result
    }

    pub fn reads_back(&mut self, original: ExprId, read: ExprId) -> bool {
        let before = std::mem::replace(&mut self.hygienic_any, true);
        // What was found under the other rule is not what holds under this one.
        let seen = std::mem::take(&mut self.seen);
        let result = self.agree(original, read, false);
        self.seen = seen;
        self.hygienic_any = before;
        result
    }

    fn const_val(&mut self, a: &ConstVal, b: &ConstVal, out: &mut Vec<Mismatch>) {
        if a.lparams != b.lparams {
            out.push(Mismatch::LevelParams(a.name));
        }
        if !self.types_agree(a.ty, b.ty) {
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

    #[test]
    fn hygienic_binder_names_are_compared_by_the_name_they_were_made_from() {
        let store = Store::new();
        let n = |s: &str| store.names.dotted(s);
        // `base._@.M._hyg.scope`, as a macro expansion names a binder.
        let hygienic = |base: &str, scope: u64| {
            let at = store.names.str(n(base), "_@");
            store.names.num(store.names.str(store.names.str(at, "M"), "_hyg"), scope)
        };
        assert!(store.names.has_macro_scopes(hygienic("x", 3)));
        assert!(!store.names.has_macro_scopes(n("x")));
        assert_eq!(store.names.erase_macro_scopes(hygienic("a.x", 3)), n("a.x"));
        assert_eq!(store.names.erase_macro_scopes(n("a.x")), n("a.x"));

        let mut t = Terms::new(&store);
        let nat = t.const_with(n("Nat"), &[]);
        let prop = t.sort(LevelId::ZERO);
        let mut ty = |name: NameId| {
            let e = t.pi(name, BinderInfo::Default, nat, prop);
            t.promote(e)
        };
        let (x3, x7, y3, plain) = (ty(hygienic("x", 3)), ty(hygienic("x", 7)), ty(hygienic("y", 3)), ty(n("x")));
        let is_theorem = |_: NameId| false;
        let mut cmp = Comparison::new(&store, &is_theorem);
        let axiom = |ty| Decl::Axiom { val: ConstVal { name: n("foo"), lparams: vec![], ty }, is_unsafe: false };
        assert_eq!(cmp.compare(&axiom(x3), &axiom(x7)), []);
        assert_eq!(cmp.compare(&axiom(x3), &axiom(y3)), [Mismatch::Type(n("foo"))]);
        assert_eq!(cmp.compare(&axiom(x3), &axiom(plain)), [Mismatch::Type(n("foo"))]);
        assert_eq!(first_difference(&store, x3, x7), None);

        // The label of a `sorry`: up to its number, not up to the position in it.
        let mut label = |line: u64, scope: u64| {
            let (num, str, anonymous) = (t.const_with(n("Lean.Name.num"), &[]), t.const_with(n("Lean.Name.str"), &[]), t.const_with(n("Lean.Name.anonymous"), &[]));
            let (line, scope, hyg) = (t.nat(line), t.nat(scope), t.str_lit("_hyg"));
            let at = t.apps(num, &[anonymous, line]);
            let at = t.apps(str, &[at, hyg]);
            let e = t.apps(num, &[at, scope]);
            t.promote(e)
        };
        let (l3, l7, other) = (label(1, 3), label(1, 7), label(2, 3));
        assert!(cmp.values_agree(l3, l7));
        assert!(!cmp.values_agree(l3, other));
        assert_eq!(first_difference(&store, l3, l7), None);
        assert!(first_difference(&store, l3, other).is_some());
        assert!(first_difference(&store, x3, y3).is_some());
    }
}
