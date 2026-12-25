//! Terms as Lean shows them (D31, M4.1): the display builtins.
//!
//! The notations that a template declares are turned around ([`super::notation_of`]).  For the frequent ones that
//! code of Lean or of a library displays (`app_unexpander`, `app_delab`, `notation3`), this module has the display
//! as Shomei's own: quantifiers and bounded quantifiers, sums and products, set builders, finite collections,
//! tuples, conditionals, coercions, projections, and the binder notations of analysis.  As every builtin that
//! stands for the code of a library, one is in force only when the source it was made from has a registered
//! fingerprint (D32); without it the term is written as the application it is.
//!
//! The text is written for a reader, or (`to_read`) so that it is likely to read back: then binders and numerals
//! have their types.  That it does is found by reading it, as for every form (D24).
use super::{Bound, Display, Notation, Piece};
use crate::expr::{BI, E, Expr};
use crate::info::CoeKind;
use crate::level::{LNode, Level};
use crate::name::Name;
use rustc_hash::FxHashMap;

/// What the display knows of the constants of the environment.
pub trait Known {
    /// The universe parameters and the type of a constant.
    fn constant(&self, c: Name) -> Option<(&[Name], Expr)>;
    /// `@[coe]`: the kind of the coercion, how many arguments it takes, and which of them is coerced.
    fn coercion(&self, c: Name) -> Option<(CoeKind, usize, usize)>;
    /// For a projection of a structure that is no class: the number of the structure's parameters.
    fn projection(&self, c: Name) -> Option<usize>;
}

/// How applications are written: by the notations declared with a template, and by the builtins.
#[derive(Clone, Default)]
pub struct Notations {
    pub declared: FxHashMap<Name, Notation>,
    pub builtin: FxHashMap<Name, Builtin>,
    /// Bounded quantifiers are written as such (`∀ x ∈ s, p`, `∃ x > 0, p`).
    pub bounded_forall: bool,
    pub bounded_exists: bool,
}

impl Notations {
    /// How many constants have a notation declared with a template.
    pub fn len(&self) -> usize {
        self.declared.len()
    }

    pub fn is_empty(&self) -> bool {
        self.declared.is_empty()
    }

    /// The builtins whose upstream code is in force: `find` gives a declared name, `in_force` whether the code
    /// that declares it is.
    pub fn with_builtins(mut self, find: &dyn Fn(&str) -> Option<Name>, in_force: &dyn Fn(Name) -> bool) -> Self {
        let has = |upstream: &str| upstream.is_empty() || find(upstream).is_some_and(in_force);
        for (constant, upstream, builtin) in TABLE {
            if has(upstream)
                && let Some(c) = find(constant)
            {
                self.builtin.insert(c, *builtin);
            }
        }
        self.bounded_forall = has("PiNotation.delabPi");
        self.bounded_exists = has("exists_delab");
        self
    }
}

/// The way applications of a constant are written, when they have the form it is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Builtin {
    Exists,
    ExistsUnique,
    /// A sum or product over a finset.
    Big(&'static str),
    SetOf,
    Filter,
    Singleton,
    Insert,
    Pair,
    Unit,
    Nil,
    Cons,
    ToArray,
    Ite,
    Dite,
    Cond,
    Subtype,
    Sigma(&'static str),
    /// `a[i]` and what follows the bracket.
    GetElem(&'static str),
    Not,
    /// `|a|`, by the token that closes it.
    Abs(&'static str),
    VecEmpty,
    VecCons,
    Scientific,
    /// The numbered projection of a pair.
    PairProjection(&'static str),
    /// A supremum, infimum, union or intersection, by the number of the constant's arguments: `token x, f x`.
    Indexed(&'static str, usize),
    /// `∑ᶠ` and `∏ᶠ`.
    Finite(&'static str),
    /// `∑'` and `∏'`.
    Infinite(&'static str),
    /// `∀ᶠ` and `∃ᶠ`, or for the filter of a measure `∀ᵐ` and `∃ᵐ`.
    Eventually(&'static str, &'static str),
    /// An integral with respect to a measure.
    Integral(&'static str),
    IntervalIntegral,
}

/// The constants with a builtin: the constant, the upstream declaration that the builtin stands for (none for one
/// of Lean's own, which the toolchain fixes), and the builtin.
pub const TABLE: &[(&str, &str, Builtin)] = &[
    ("Exists", "", Builtin::Exists),
    ("Prod.mk", "", Builtin::Pair),
    ("Unit.unit", "", Builtin::Unit),
    ("List.nil", "", Builtin::Nil),
    ("List.cons", "", Builtin::Cons),
    ("List.toArray", "", Builtin::ToArray),
    ("ite", "", Builtin::Ite),
    ("dite", "", Builtin::Dite),
    ("cond", "", Builtin::Cond),
    ("Subtype", "", Builtin::Subtype),
    ("Sigma", "", Builtin::Sigma("×")),
    ("PSigma", "", Builtin::Sigma("×'")),
    ("GetElem.getElem", "", Builtin::GetElem("")),
    ("GetElem?.getElem!", "", Builtin::GetElem("!")),
    ("GetElem?.getElem?", "", Builtin::GetElem("?")),
    ("Singleton.singleton", "", Builtin::Singleton),
    ("Insert.insert", "", Builtin::Insert),
    ("OfScientific.ofScientific", "", Builtin::Scientific),
    ("Not", "delabNotIn", Builtin::Not),
    ("Prod.fst", "Prod.PrettyPrinting.delabProdFst", Builtin::PairProjection("1")),
    ("Prod.snd", "Prod.PrettyPrinting.delabProdSnd", Builtin::PairProjection("2")),
    ("ExistsUnique", "Mathlib.Notation.unexpandExistsUnique", Builtin::ExistsUnique),
    ("Set.ofPred", "Mathlib.Meta.ofPred.unexpander", Builtin::SetOf),
    ("Finset.filter", "Mathlib.Meta.delabFinsetFilter", Builtin::Filter),
    ("Finset.sum", "BigOperators.delabFinsetSum", Builtin::Big("∑")),
    ("Finset.prod", "BigOperators.delabFinsetProd", Builtin::Big("∏")),
    ("abs", "abs.unexpander", Builtin::Abs("|")),
    ("mabs", "mabs.unexpander", Builtin::Abs("|ₘ")),
    ("Matrix.vecEmpty", "Matrix.vecEmptyUnexpander", Builtin::VecEmpty),
    ("Matrix.vecCons", "Matrix.vecConsUnexpander", Builtin::VecCons),
    // Declared with `notation3`, whose code makes the display.
    ("iSup", "iSup_delab", Builtin::Indexed("⨆", 4)),
    ("iInf", "iInf_delab", Builtin::Indexed("⨅", 4)),
    ("Set.iUnion", "Set.iUnion_delab", Builtin::Indexed("⋃", 3)),
    ("Set.iInter", "Set.sInter_delab", Builtin::Indexed("⋂", 3)),
    ("finsum", "Mathlib.Notation3.notation3", Builtin::Finite("∑ᶠ")),
    ("finprod", "Mathlib.Notation3.notation3", Builtin::Finite("∏ᶠ")),
    ("tsum", "Mathlib.Notation3.notation3", Builtin::Infinite("∑'")),
    ("tprod", "Mathlib.Notation3.notation3", Builtin::Infinite("∏'")),
    ("Filter.Eventually", "Mathlib.Notation3.notation3", Builtin::Eventually("∀ᶠ", "∀ᵐ")),
    ("Filter.Frequently", "Mathlib.Notation3.notation3", Builtin::Eventually("∃ᶠ", "∃ᵐ")),
    ("MeasureTheory.integral", "Mathlib.Notation3.notation3", Builtin::Integral("∫")),
    ("MeasureTheory.lintegral", "Mathlib.Notation3.notation3", Builtin::Integral("∫⁻")),
    ("MeasureTheory.average", "Mathlib.Notation3.notation3", Builtin::Integral("⨍")),
    ("MeasureTheory.laverage", "Mathlib.Notation3.notation3", Builtin::Integral("⨍⁻")),
    ("intervalIntegral", "Mathlib.Notation3.notation3", Builtin::IntervalIntegral),
];

/// Lean's `maxPrec` (an argument), `leadPrec` (an application), and the precedence of an arrow.
const MAX: u32 = 1024;
const LEAD: u32 = 1023;
const ARROW: u32 = 25;

/// Where a term is written: the precedence it is read at, and whether it ends the text of the term around (or a
/// bracket, a comma or a keyword ends it).  Where something of the term around follows, a term that ends in one
/// that takes in all it can (`fun x => b`, `¬∃ x, p`) is put in parentheses.
#[derive(Clone, Copy)]
pub(super) struct At {
    precedence: u32,
    last: bool,
}

/// Anything may be written here.
pub(super) const OPEN: At = At { precedence: 0, last: true };
/// An argument that others follow.
const ARGUMENT: At = At { precedence: MAX, last: false };

type Bounds = Vec<Bound>;

impl<'a> Display<'a> {
    /// `write`, in parentheses when `needed`.  The text ends in what `write` says, or in what the term written last
    /// in it ends in.
    fn enclosed(&self, needed: bool, ends: u32, out: &mut String, write: &mut dyn FnMut(&mut String)) {
        if needed {
            out.push('(');
        }
        self.ends.set(MAX);
        write(out);
        self.ends.set(self.ends.get().min(ends));
        if needed {
            self.close(")", out);
        }
    }

    /// The bracket that closes a term.
    fn close(&self, bracket: &str, out: &mut String) {
        out.push_str(bracket);
        self.ends.set(MAX);
    }

    /// The binder's name as the text under it writes it.  A reader is shown the binder's own name, or, where the
    /// body has another variable of that name, one with a number (Lean's `withBindingBodyUnusedName`).
    fn name_for(&self, n: Name, body: Expr, bound: &Bounds) -> String {
        if self.to_read.get() {
            return self.written_name(n, bound);
        }
        let names = &self.st.names;
        let own = names.erase_macro_scopes(n);
        let own = if own.is_anon() { "a".to_string() } else { crate::pretty::names::to_string_escaped(names, own) };
        let clashes = |name: &str| {
            let at = |b: usize| (bound.len() - b) as u32;
            bound.iter().enumerate().any(|(b, x)| x.name.as_deref() == Some(name) && self.st.has_loose_bvar(body, at(b))) || self.locals.values().any(|l| l == name)
        };
        if !clashes(&own) {
            return own;
        }
        (1..).map(|i| format!("{own}_{i}")).find(|name| !clashes(name)).expect("a name is free")
    }

    /// `body` under a binder.
    fn under(&self, name: &str, ty: Expr, body: Expr, bound: &mut Bounds, at: At, out: &mut String) {
        bound.push(self.bound(Some(name.to_string()), ty));
        self.pretty(body, bound, at, out);
        bound.pop();
    }

    /// The parts of a function written with an explicit binder.
    fn function(&self, f: Expr) -> Option<(Name, Expr, Expr)> {
        match self.st.get(f) {
            E::Lam(n, BI::Default, t, b) => Some((n, t, b)),
            E::MData(_, f) => self.function(f),
            _ => None,
        }
    }

    fn text(&self, e: Expr, bound: &mut Bounds, at: At) -> String {
        let mut out = String::new();
        self.pretty(e, bound, at, &mut out);
        out
    }

    /// Whether `e` is a proposition, as far as its head tells; one that does not tell counts as one.
    fn proposition(&self, e: Expr, bound: &mut Bounds) -> bool {
        let st = self.st;
        match st.get(e) {
            E::Sort(_) | E::Lam(..) => false,
            E::Pi(_, _, t, b) => {
                bound.push(self.bound(None, t));
                let is = self.proposition(b, bound);
                bound.pop();
                is
            }
            E::Let(_, t, _, b, _) => {
                bound.push(self.bound(None, t));
                let is = self.proposition(b, bound);
                bound.pop();
                is
            }
            E::MData(_, x) => self.proposition(x, bound),
            E::Const(..) | E::App(..) | E::BVar(_) => {
                let (f, args) = st.app_args(e);
                let (params, levels, mut ty): (&[Name], &[Level], Expr) = match st.get(f) {
                    E::Const(c, ls) => match self.known.and_then(|k| k.constant(c)) {
                        Some((params, ty)) => (params, st.lv.list_get(ls), ty),
                        None => return true,
                    },
                    E::BVar(i) => match bound.len().checked_sub(1 + i as usize) {
                        Some(k) => (&[], &[], bound[k].ty),
                        None => return true,
                    },
                    _ => return true,
                };
                for _ in &args {
                    let E::Pi(_, _, _, b) = st.get(ty) else { return true };
                    ty = b;
                }
                match st.get(ty) {
                    E::Sort(l) => match st.lv.get(l) {
                        LNode::Param(p) => params.iter().position(|q| *q == p).and_then(|i| levels.get(i)).is_some_and(|l| st.lv.is_zero(*l)),
                        _ => st.lv.is_zero(l),
                    },
                    // The type is one of the arguments (`ite : … → α`).
                    E::BVar(i) => match args.len().checked_sub(1 + i as usize).map(|k| st.get(args[k])) {
                        Some(E::Sort(l)) => st.lv.is_zero(l),
                        _ => true,
                    },
                    _ => true,
                }
            }
            _ => true,
        }
    }

    /// `a ∈ s`, `a < b` and the other relations that a bounded quantifier is written with: the sign, and the sides.
    fn relation(&self, e: Expr) -> Option<(&'static str, Expr, Expr)> {
        let st = self.st;
        let (f, args) = st.app_args(e);
        let E::Const(c, _) = st.get(f) else { return None };
        Some(match (st.names.display(c).as_str(), &args[..]) {
            ("Membership.mem", [_, _, _, s, a]) => ("∈", *a, *s),
            ("Not", [p]) => match self.relation(*p)? {
                ("∈", a, s) => ("∉", a, s),
                _ => return None,
            },
            ("GT.gt", [_, _, a, b]) => (">", *a, *b),
            ("LT.lt", [_, _, a, b]) => ("<", *a, *b),
            ("GE.ge", [_, _, a, b]) => ("≥", *a, *b),
            ("LE.le", [_, _, a, b]) => ("≤", *a, *b),
            ("HasSubset.Subset", [_, _, a, b]) => ("⊆", *a, *b),
            ("HasSSubset.SSubset", [_, _, a, b]) => ("⊂", *a, *b),
            ("Superset", [_, _, a, b]) => ("⊇", *a, *b),
            ("SSuperset", [_, _, a, b]) => ("⊃", *a, *b),
            _ => return None,
        })
    }

    /// The bound of the variable of the innermost binder, when `e` is one: the sign and the other side.
    fn bounds_variable(&self, e: Expr) -> Option<(&'static str, Expr)> {
        let (sign, a, b) = self.relation(e)?;
        (matches!(self.st.get(a), E::BVar(0)) && !self.st.has_loose_bvar(b, 0)).then_some((sign, b))
    }

    /// The arguments of `e` when it is the constant of this name applied to so many.
    fn applied(&self, e: Expr, name: &str, arity: usize) -> Option<Vec<Expr>> {
        let (f, args) = self.st.app_args(e);
        match self.st.get(f) {
            E::Const(c, _) if args.len() == arity && self.st.names.display(c) == name => Some(args.to_vec()),
            _ => None,
        }
    }

    /// `e` where `at` says.
    pub(super) fn pretty(&self, e: Expr, bound: &mut Bounds, at: At, out: &mut String) {
        let start = out.len();
        self.term(e, bound, at.precedence, out);
        if !at.last && self.ends.get() < at.precedence {
            out.insert(start, '(');
            self.close(")", out);
        }
    }

    /// `e` where a term of precedence `at` is read, and nothing follows.
    fn term(&self, e: Expr, bound: &mut Bounds, at: u32, out: &mut String) {
        if self.stop(out) {
            return;
        }
        let st = self.st;
        let to_read = self.to_read.get();
        match st.get(e) {
            E::Const(..) | E::App(..) => return self.application(e, bound, at, out),
            E::Pi(..) => return self.pi(e, bound, at, out),
            E::MData(_, inner) if !to_read => return self.term(inner, bound, at, out),
            E::Lam(..) => {
                return self.enclosed(false, 0, out, &mut |out| {
                    out.push_str("fun");
                    let depth = bound.len();
                    let mut body = e;
                    while let E::Lam(n, bi, t, b) = st.get(body) {
                        let name = self.name_for(n, b, bound);
                        out.push(' ');
                        if to_read || bi == BI::Inst {
                            let ty = self.text(t, bound, OPEN);
                            self.binder(&Some(name.clone()), bi, &ty, out);
                        } else {
                            match bi {
                                BI::Implicit => out.push_str(&format!("{{{name}}}")),
                                BI::StrictImplicit => out.push_str(&format!("⦃{name}⦄")),
                                _ => out.push_str(&name),
                            }
                        }
                        bound.push(self.bound(Some(name), t));
                        body = b;
                    }
                    out.push_str(" => ");
                    self.pretty(body, bound, OPEN, out);
                    bound.truncate(depth);
                });
            }
            E::Let(n, t, v, b, nondep) => {
                return self.enclosed(at > LEAD, 0, out, &mut |out| {
                    let name = self.name_for(n, b, bound);
                    out.push_str(if nondep { "have " } else { "let " });
                    out.push_str(&name);
                    if to_read {
                        out.push_str(" : ");
                        self.pretty(t, bound, OPEN, out);
                    }
                    out.push_str(" := ");
                    self.pretty(v, bound, OPEN, out);
                    out.push_str("; ");
                    self.under(&name, t, b, bound, OPEN, out);
                });
            }
            E::Proj(_, i, inner) if !to_read => {
                self.pretty(inner, bound, ARGUMENT, out);
                out.push_str(&i.small().map_or(".…".to_string(), |i| format!(".{}", i + 1)));
            }
            E::MVar(i) if !to_read => out.push_str(&format!("?m.{i}")),
            E::Nat(k) if !to_read => out.push_str(&k.to_string()),
            E::BigNat(i) if !to_read => out.push_str(&st.ex.bignat(i).to_string()),
            E::BVar(i) if !to_read => match bound.len().checked_sub(1 + i as usize).and_then(|k| bound[k].name.as_deref()) {
                Some(name) => out.push_str(name),
                None => out.push_str("x✝"),
            },
            E::FVar(x) if !to_read => out.push_str(self.locals.get(&x).map_or("x✝", |name| name)),
            // Literals, sorts and variables are written as in the form without builtins.
            _ => self.plain(e, bound, at.saturating_sub(1), out),
        }
        self.ends.set(MAX);
    }

    /// `A → B`, `∀ (x y : A) {z : B}, p`, `∀ x ∈ s, p`, or `(x : A) → B x`.
    fn pi(&self, e: Expr, bound: &mut Bounds, at: u32, out: &mut String) {
        let st = self.st;
        let to_read = self.to_read.get();
        let prop = self.proposition(e, bound);
        // Whether the binder is written with its name.  (To read back, an arrow only where the binder's name is
        // nothing to the reader: no text can write it, or the statement is read up to its binders' names.)
        let named = |n: Name, bi: BI, t: Expr, b: Expr, bound: &mut Bounds| {
            bi != BI::Default || st.has_loose_bvar(b, 0) || (to_read && !self.rename && self.binder_name(n).is_some()) || (prop && !self.proposition(t, bound))
        };
        let E::Pi(n, bi, t, b) = st.get(e) else { unreachable!("a function type") };
        if !named(n, bi, t, b, bound) {
            return self.enclosed(at > ARROW, ARROW, out, &mut |out| {
                self.pretty(t, bound, At { precedence: ARROW + 1, last: false }, out);
                out.push_str(" → ");
                bound.push(self.bound(None, t));
                self.pretty(b, bound, At { precedence: ARROW, last: true }, out);
                bound.pop();
            });
        }
        if !prop {
            return self.enclosed(at > ARROW, ARROW, out, &mut |out| {
                let name = self.name_for(n, b, bound);
                let ty = self.text(t, bound, OPEN);
                self.binder(&Some(name.clone()), bi, &ty, out);
                out.push_str(" → ");
                self.under(&name, t, b, bound, At { precedence: ARROW, last: true }, out);
            });
        }
        self.enclosed(at > LEAD, 0, out, &mut |out| {
            out.push('∀');
            let depth = bound.len();
            let mut at_binder = e;
            let mut first = true;
            while let E::Pi(n, bi, t, b) = st.get(at_binder) {
                if !named(n, bi, t, b, bound) {
                    break;
                }
                // `∀ x ∈ s, p`, which begins a quantifier of its own.
                if self.notations.is_some_and(|n| n.bounded_forall)
                    && bi == BI::Default
                    && let E::Pi(_, BI::Default, h, p) = st.get(b)
                    && !st.has_loose_bvar(p, 0)
                    && let Some((sign, other)) = self.bounds_variable(h)
                {
                    if !first {
                        break;
                    }
                    let name = self.name_for(n, b, bound);
                    bound.push(self.bound(Some(name.clone()), t));
                    out.push_str(&format!(" {name} {sign} "));
                    self.pretty(other, bound, OPEN, out);
                    bound.push(self.bound(None, h));
                    at_binder = p;
                    break;
                }
                // The binders of one type in a row, together.
                let mut names = vec![self.name_for(n, b, bound)];
                let ty = self.text(t, bound, OPEN);
                bound.push(self.bound(names.last().cloned(), t));
                at_binder = b;
                while bi != BI::Inst
                    && let E::Pi(m, mbi, s, c) = st.get(at_binder)
                    && mbi == bi
                    && same_under(st, t, s, names.len() as u32)
                    && named(m, mbi, s, c, bound)
                {
                    names.push(self.name_for(m, c, bound));
                    bound.push(self.bound(names.last().cloned(), s));
                    at_binder = c;
                }
                out.push(' ');
                // An instance is written with its name only where the name is there to write.
                let shown = match bi {
                    BI::Inst if !to_read && (self.binder_name(n).is_none() || !st.has_loose_bvar(b, 0)) && st.names.has_macro_scopes(n) => None,
                    _ => Some(names.join(" ")),
                };
                self.binder(&shown, bi, &ty, out);
                first = false;
            }
            out.push_str(", ");
            self.pretty(at_binder, bound, OPEN, out);
            bound.truncate(depth);
        });
    }

    fn application(&self, e: Expr, bound: &mut Bounds, at: u32, out: &mut String) {
        let st = self.st;
        let to_read = self.to_read.get();
        let (f, args) = st.app_args(e);
        let E::Const(c, _) = st.get(f) else {
            let head = self.text(f, bound, ARGUMENT);
            return self.applied_to(&head, &args, bound, at, out);
        };
        // A numeral.
        if args.len() >= 3
            && st.names.display(c) == "OfNat.ofNat"
            && let E::Nat(k) = st.get(args[1])
        {
            let head = match to_read {
                false => k.to_string(),
                true => format!("({k} : {})", self.text(args[0], bound, OPEN)),
            };
            return self.applied_to(&head, &args[3..], bound, at, out);
        }
        if let Some(builtin) = self.notations.and_then(|n| n.builtin.get(&c))
            && self.builtin(c, *builtin, &args, bound, at, out)
        {
            return;
        }
        if let Some((kind, arity, coerced)) = self.known.and_then(|k| k.coercion(c))
            && args.len() >= arity
            && coerced < arity
        {
            let (inside, rest) = args.split_at(arity);
            let of = inside[coerced];
            let head = match kind {
                // A function coerced and applied is written as the function.
                CoeKind::CoeFun if !rest.is_empty() => self.text(of, bound, ARGUMENT),
                CoeKind::CoeFun => format!("⇑{}", self.text(of, bound, ARGUMENT)),
                CoeKind::CoeSort => format!("↥{}", self.text(of, bound, ARGUMENT)),
                CoeKind::Coe => {
                    let term = format!("↑{}", self.text(of, bound, ARGUMENT));
                    match to_read.then(|| self.result_type(c, inside, bound)).flatten() {
                        Some(ty) => format!("({term} : {ty})"),
                        None => term,
                    }
                }
            };
            return self.applied_to(&head, rest, bound, at, out);
        }
        // A projection of a structure.
        if let Some(params) = self.known.and_then(|k| k.projection(c))
            && args.len() > params
            && let Some(field) = st.names.last_str(c)
        {
            let of = self.text(args[params], bound, ARGUMENT);
            if !of.starts_with(|c: char| c.is_ascii_digit() || c == '@') {
                return self.applied_to(&format!("{of}.{field}"), &args[params + 1..], bound, at, out);
            }
        }
        let kinds = self.binders.map(|binders| binders(c)).unwrap_or_default();
        let shown: Vec<Expr> = args.iter().enumerate().filter(|(i, _)| kinds.get(*i).is_none_or(|bi| *bi == BI::Default)).map(|(_, a)| *a).collect();
        if let Some(notation) = self.notations.and_then(|n| n.declared.get(&c))
            && shown.len() >= notation.arity
        {
            let (inside, rest) = shown.split_at(notation.arity);
            if rest.is_empty() {
                return self.declared(notation, inside, bound, at, out);
            }
            let mut head = String::new();
            self.declared(notation, inside, bound, MAX, &mut head);
            if self.ends.get() < MAX {
                head = format!("({head})");
            }
            return self.applied_to(&head, rest, bound, at, out);
        }
        let Some(head) = self.head(f, args.len(), bound) else { return self.left_out("a private constant", out) };
        self.applied_to(&head, &shown, bound, at, out)
    }

    /// `head` applied to the arguments.
    fn applied_to(&self, head: &str, args: &[Expr], bound: &mut Bounds, at: u32, out: &mut String) {
        self.enclosed(!args.is_empty() && at > LEAD, MAX, out, &mut |out| {
            out.push_str(head);
            for (i, &a) in args.iter().enumerate() {
                out.push(' ');
                self.pretty(a, bound, At { precedence: MAX, last: i + 1 == args.len() }, out);
            }
        });
    }

    fn declared(&self, notation: &Notation, args: &[Expr], bound: &mut Bounds, at: u32, out: &mut String) {
        let ends = match notation.pieces.last() {
            Some(Piece::Arg { precedence, .. }) => *precedence,
            _ => MAX,
        };
        self.enclosed(at > notation.precedence, ends, out, &mut |out| {
            for (i, piece) in notation.pieces.iter().enumerate() {
                match piece {
                    Piece::Token(token) => self.close(token, out),
                    Piece::Arg { index, precedence } => {
                        let at = At { precedence: *precedence, last: *precedence == 0 || i + 1 == notation.pieces.len() };
                        self.pretty(args[*index], bound, at, out)
                    }
                }
            }
        });
    }

    /// The type of a coercion, with its arguments in place.
    fn result_type(&self, c: Name, args: &[Expr], bound: &mut Bounds) -> Option<String> {
        let (_, mut ty) = self.known?.constant(c)?;
        let mut places: Bounds = Vec::new();
        for &a in args {
            let E::Pi(_, _, t, b) = self.st.get(ty) else { return None };
            places.push(Bound { name: Some(self.text(a, bound, ARGUMENT)), implicit: false, ty: t });
            ty = b;
        }
        Some(self.text(ty, &mut places, OPEN))
    }

    /// A variable as a binder notation has it: with its type when the text is to read back, or when the type is a
    /// proposition.
    fn variable(&self, name: &str, ty: Expr, body: Expr, bound: &mut Bounds) -> String {
        let prop = !matches!(self.st.get(ty), E::Sort(_)) && self.is_known_proposition(ty, bound);
        let name = if prop && !self.st.has_loose_bvar(body, 0) { "_" } else { name };
        match prop || self.to_read.get() {
            true => format!("({name} : {})", self.text(ty, bound, OPEN)),
            false => name.to_string(),
        }
    }

    /// As [`Display::proposition`], but a type that does not tell counts as none.
    fn is_known_proposition(&self, e: Expr, bound: &mut Bounds) -> bool {
        let st = self.st;
        let tells = match st.get(st.app_args(e).0) {
            E::Const(c, _) => self.known.is_some_and(|k| k.constant(c).is_some()),
            E::BVar(_) | E::Pi(..) => true,
            _ => false,
        };
        tells && self.proposition(e, bound)
    }

    /// The elements of a collection written out: `cons` puts one before the rest, `end` gives the last ones.
    fn elements(&self, mut e: Expr, cons: (&str, usize), nil: (&str, usize)) -> Option<Vec<Expr>> {
        let mut out = Vec::new();
        loop {
            if self.applied(e, nil.0, nil.1).is_some() {
                return Some(out);
            }
            let args = self.applied(e, cons.0, cons.1)?;
            out.push(args[cons.1 - 2]);
            e = args[cons.1 - 1];
        }
    }

    fn listed(&self, open: &str, elements: &[Expr], close: &str, bound: &mut Bounds) -> String {
        let elements: Vec<String> = elements.iter().map(|&a| self.text(a, bound, OPEN)).collect();
        format!("{open}{}{close}", elements.join(", "))
    }

    /// With its type, when the text is to read back.
    fn of_type(&self, term: String, ty: Option<Expr>, bound: &mut Bounds) -> String {
        match ty.filter(|_| self.to_read.get()) {
            Some(ty) => format!("({term} : {})", self.text(ty, bound, OPEN)),
            None => term,
        }
    }

    /// The application written by a builtin; false when it has not the form the builtin is for.
    fn builtin(&self, constant: Name, builtin: Builtin, args: &[Expr], bound: &mut Bounds, at: u32, out: &mut String) -> bool {
        let st = self.st;
        let to_read = self.to_read.get();
        // A term that takes all that follows it.
        let leading = |text: String, out: &mut String| {
            self.enclosed(at > LEAD, 0, out, &mut |out| out.push_str(&text));
            true
        };
        let atom = |text: String, out: &mut String| {
            self.close(&text, out);
            true
        };
        match (builtin, args) {
            (Builtin::Exists, [_, f]) => {
                let Some(_) = self.function(*f) else { return false };
                let mut text = "∃".to_string();
                let depth = bound.len();
                // The binders in a row: all with their types, or none.
                let mut typed: Option<bool> = None;
                let mut body = None;
                let mut next = *f;
                while let Some((n, t, b)) = self.function(next) {
                    let name = self.name_for(n, b, bound);
                    if self.notations.is_some_and(|n| n.bounded_exists)
                        && let Some(sides) = self.applied(b, "And", 2)
                        && let Some((sign, other)) = self.bounds_variable(sides[0])
                    {
                        if typed.is_some() {
                            break;
                        }
                        text.push_str(&format!(" {name} {sign} "));
                        bound.push(self.bound(Some(name), t));
                        text.push_str(&self.text(other, bound, OPEN));
                        body = Some(sides[1]);
                        break;
                    }
                    let variable = self.variable(&name, t, b, bound);
                    let this = variable.starts_with('(');
                    if typed.is_some_and(|typed| typed != this) {
                        break;
                    }
                    typed = Some(this);
                    text.push_str(&format!(" {variable}"));
                    bound.push(self.bound(Some(name), t));
                    body = Some(b);
                    match self.applied(b, "Exists", 2) {
                        Some(inner) => next = inner[1],
                        None => break,
                    }
                }
                text.push_str(", ");
                let body = body.expect("the function has a body");
                text.push_str(&self.text(body, bound, OPEN));
                bound.truncate(depth);
                leading(text, out)
            }
            (Builtin::ExistsUnique, [_, f]) => {
                let Some((n, t, b)) = self.function(*f) else { return false };
                let name = self.name_for(n, b, bound);
                let mut text = match to_read {
                    true => format!("∃! {name} : {}, ", self.text(t, bound, OPEN)),
                    false => format!("∃! {name}, "),
                };
                self.under(&name, t, b, bound, OPEN, &mut text);
                leading(text, out)
            }
            (Builtin::Big(sign), [ty, _, _, s, f, rest @ ..]) => {
                let Some((n, t, b)) = self.function(*f) else { return false };
                let name = self.name_for(n, b, bound);
                let (over, condition) = match self.applied(*s, "Finset.filter", 4) {
                    Some(filter) => (filter[3], Some(filter[1])),
                    None => (*s, None),
                };
                let mut text = format!("{sign} {name}");
                let interval = |finset: &str| self.applied(over, finset, 4).map(|args| args[3]);
                if self.applied(over, "Finset.univ", 2).is_some() {
                    if to_read {
                        text.push_str(&format!(" : {}", self.text(*ty, bound, OPEN)));
                    }
                } else if let Some((sign, end)) = [("<", "Finset.Iio"), ("≤", "Finset.Iic"), (">", "Finset.Ioi"), ("≥", "Finset.Ici")].iter().find_map(|(sign, finset)| Some((sign, interval(finset)?))) {
                    text.push_str(&format!(" {sign} {}", self.text(end, bound, OPEN)));
                } else {
                    text.push_str(&format!(" ∈ {}", self.text(over, bound, OPEN)));
                }
                if let Some(p) = condition {
                    text.push_str(" with ");
                    match st.get(p) {
                        E::Lam(_, _, t, b) => self.under(&name, t, b, bound, OPEN, &mut text),
                        _ => text.push_str(&format!("{} {name}", self.text(p, bound, ARGUMENT))),
                    }
                }
                text.push_str(", ");
                // The body takes in what binds tighter than a sum does.
                let mut write = |at: u32, out: &mut String| {
                    self.enclosed(at > 67, 67, out, &mut |out| {
                        out.push_str(&text);
                        self.under(&name, t, b, bound, At { precedence: 67, last: true }, out);
                    })
                };
                if rest.is_empty() {
                    write(at, out);
                } else {
                    let mut head = String::new();
                    write(MAX, &mut head);
                    self.applied_to(&head, rest, bound, at, out);
                }
                true
            }
            (Builtin::SetOf, [_, f]) => {
                let Some((n, t, b)) = self.function(*f) else { return false };
                let name = self.name_for(n, b, bound);
                let mut text = match to_read {
                    true => format!("{{{name} : {} | ", self.text(t, bound, OPEN)),
                    false => format!("{{{name} | "),
                };
                self.under(&name, t, b, bound, OPEN, &mut text);
                atom(text + "}", out)
            }
            (Builtin::Filter, [ty, p, _, s]) => {
                let Some((n, t, b)) = self.function(*p) else { return false };
                let name = self.name_for(n, b, bound);
                let whole = self.applied(*s, "Finset.univ", 2).is_some();
                let over = match (whole, self.applied(*s, "Compl.compl", 3).map(|c| c[2])) {
                    (true, _) if to_read => format!(" : {}", self.text(*ty, bound, OPEN)),
                    (true, _) => String::new(),
                    (_, Some(out_of)) => match self.applied(out_of, "Singleton.singleton", 4) {
                        Some(single) => format!(" ≠ {}", self.text(single[3], bound, OPEN)),
                        None => format!(" ∉ {}", self.text(out_of, bound, OPEN)),
                    },
                    _ => format!(" ∈ {}", self.text(*s, bound, OPEN)),
                };
                let mut text = format!("{{{name}{over} | ");
                self.under(&name, t, b, bound, OPEN, &mut text);
                text.push('}');
                // Which kind of set a builder is for follows from the type expected of it.
                if to_read {
                    text = format!("({text} : Finset {})", self.text(*ty, bound, ARGUMENT));
                }
                atom(text, out)
            }
            (Builtin::Singleton, [_, ty, _, a]) => {
                let text = self.listed("{", &[*a], "}", bound);
                atom(self.of_type(text, Some(*ty), bound), out)
            }
            (Builtin::Insert, [_, ty, _, a, rest]) => {
                let mut elements = vec![*a];
                let mut next = *rest;
                while let Some(more) = self.applied(next, "Insert.insert", 5) {
                    elements.push(more[3]);
                    next = more[4];
                }
                let Some(last) = self.applied(next, "Singleton.singleton", 4) else { return false };
                elements.push(last[3]);
                let text = self.listed("{", &elements, "}", bound);
                atom(self.of_type(text, Some(*ty), bound), out)
            }
            (Builtin::Pair, [_, _, a, b]) => {
                let mut elements = vec![*a];
                let mut next = *b;
                while let Some(more) = self.applied(next, "Prod.mk", 4) {
                    elements.push(more[2]);
                    next = more[3];
                }
                elements.push(next);
                atom(self.listed("(", &elements, ")", bound), out)
            }
            (Builtin::Unit, []) => atom("()".into(), out),
            (Builtin::Nil, [ty]) => match to_read {
                true => atom(format!("([] : List {})", self.text(*ty, bound, ARGUMENT)), out),
                false => atom("[]".into(), out),
            },
            (Builtin::Cons, [ty, a, l]) => {
                let Some(rest) = self.elements(*l, ("List.cons", 3), ("List.nil", 1)) else { return false };
                let elements: Vec<Expr> = std::iter::once(*a).chain(rest).collect();
                let _ = ty;
                atom(self.listed("[", &elements, "]", bound), out)
            }
            (Builtin::ToArray, [ty, l]) => {
                let Some(elements) = self.elements(*l, ("List.cons", 3), ("List.nil", 1)) else { return false };
                let text = self.listed("#[", &elements, "]", bound);
                match to_read && elements.is_empty() {
                    true => atom(format!("({text} : Array {})", self.text(*ty, bound, ARGUMENT)), out),
                    false => atom(text, out),
                }
            }
            (Builtin::VecEmpty, [ty]) => match to_read {
                true => atom(format!("(![] : Fin 0 → {})", self.text(*ty, bound, At { precedence: ARROW, last: true })), out),
                false => atom("![]".into(), out),
            },
            (Builtin::VecCons, [_, _, a, v]) => {
                let Some(rest) = self.elements(*v, ("Matrix.vecCons", 4), ("Matrix.vecEmpty", 1)) else { return false };
                let elements: Vec<Expr> = std::iter::once(*a).chain(rest).collect();
                atom(self.listed("![", &elements, "]", bound), out)
            }
            (Builtin::Ite, [_, c, _, t, e]) => {
                let text = format!("if {} then {} else {}", self.text(*c, bound, OPEN), self.text(*t, bound, OPEN), self.text(*e, bound, OPEN));
                leading(text, out)
            }
            (Builtin::Cond, [_, c, t, e]) => {
                let text = format!("bif {} then {} else {}", self.text(*c, bound, OPEN), self.text(*t, bound, OPEN), self.text(*e, bound, OPEN));
                leading(text, out)
            }
            (Builtin::Dite, [_, c, _, t, e]) => {
                let (Some((n, h, t)), Some((_, g, e))) = (self.function(*t), self.function(*e)) else { return false };
                let name = self.name_for(n, t, bound);
                let mut text = format!("if {name} : {} then ", self.text(*c, bound, OPEN));
                self.under(&name, h, t, bound, OPEN, &mut text);
                text.push_str(" else ");
                self.under(&name, g, e, bound, OPEN, &mut text);
                leading(text, out)
            }
            (Builtin::Subtype, [_, f]) => {
                let Some((n, t, b)) = self.function(*f) else { return false };
                // The elements of a set-like object: the object, coerced to a type.
                if let Some(membership) = self.applied(b, "Membership.mem", 5)
                    && matches!(st.get(membership[4]), E::BVar(0))
                    && !st.has_loose_bvar(membership[3], 0)
                    && self.applied(membership[2], "SetLike.instMembership", 3).is_some()
                {
                    let mut text = "↥".to_string();
                    self.under("_", t, membership[3], bound, ARGUMENT, &mut text);
                    return atom(text, out);
                }
                let name = self.name_for(n, b, bound);
                let mut text = match to_read {
                    true => format!("{{ {name} : {} // ", self.text(t, bound, OPEN)),
                    false => format!("{{ {name} // "),
                };
                self.under(&name, t, b, bound, OPEN, &mut text);
                atom(text + " }", out)
            }
            (Builtin::Sigma(sign), [_, f]) => {
                let Some((n, t, b)) = self.function(*f) else { return false };
                let name = if st.has_loose_bvar(b, 0) { self.name_for(n, b, bound) } else { "_".into() };
                let text = format!("({name} : {}) {sign} ", self.text(t, bound, OPEN));
                self.enclosed(at > 35, 35, out, &mut |out| {
                    out.push_str(&text);
                    self.under(&name, t, b, bound, At { precedence: 35, last: true }, out);
                });
                true
            }
            (Builtin::GetElem(close), [_, _, _, _, _, rest @ ..]) => {
                // `getElem xs i h`; `getElem! xs i` with the default element's instance before.
                let (xs, i, more) = match (close, rest) {
                    ("", [xs, i, _, more @ ..]) => (xs, i, more),
                    ("!", [_, xs, i, more @ ..]) | ("!", [xs, i, more @ ..]) if rest.len() >= 3 || rest.len() == 2 => (xs, i, more),
                    ("?", [xs, i, more @ ..]) => (xs, i, more),
                    _ => return false,
                };
                let text = format!("{}[{}]{close}", self.text(*xs, bound, ARGUMENT), self.text(*i, bound, OPEN));
                self.applied_to(&text, more, bound, at, out);
                true
            }
            (Builtin::Not, [p]) => {
                let Some(("∈", a, s)) = self.relation(*p) else { return false };
                self.enclosed(at > 50, 50, out, &mut |out| {
                    self.pretty(a, bound, At { precedence: 50, last: false }, out);
                    out.push_str(" ∉ ");
                    self.pretty(s, bound, At { precedence: 50, last: true }, out);
                });
                true
            }
            (Builtin::Abs(close), [_, _, _, a]) => {
                let inside = self.text(*a, bound, OPEN);
                // `|(|a|)|`, `|(-a)|`: the bars and the sign would be read together.
                let apart = inside.starts_with('-') && self.applied(*a, "Neg.neg", 3).is_some() || self.applied(*a, "abs", 4).is_some() || self.applied(*a, "mabs", 4).is_some();
                atom(if apart { format!("|({inside}){close}") } else { format!("|{inside}{close}") }, out)
            }
            (Builtin::Scientific, [ty, _, m, sign, e]) => {
                let (E::Nat(m), E::Nat(e)) = (st.get(*m), st.get(*e)) else { return false };
                let down = self.applied(*sign, "Bool.true", 0).is_some();
                if !down && self.applied(*sign, "Bool.false", 0).is_none() {
                    return false;
                }
                let digits = m.to_string();
                let e = usize::try_from(e).unwrap_or(usize::MAX);
                let text = match down {
                    true if e == digits.len() => format!("0.{digits}"),
                    true if e < digits.len() => format!("{}.{}", &digits[..digits.len() - e], &digits[digits.len() - e..]),
                    true => format!("{digits}e-{e}"),
                    false => format!("{digits}e{e}"),
                };
                atom(self.of_type(text, Some(*ty), bound), out)
            }
            (Builtin::PairProjection(i), [_, _, p, rest @ ..]) => {
                let head = format!("{}.{i}", self.text(*p, bound, ARGUMENT));
                self.applied_to(&head, rest, bound, at, out);
                true
            }
            (Builtin::Indexed(sign, arity), _) if args.len() >= arity => {
                let (inside, rest) = args.split_at(arity);
                let Some((n, t, b)) = self.function(inside[arity - 1]) else { return false };
                let mut write = |at: u32, out: &mut String| {
                    self.enclosed(at > LEAD, 60, out, &mut |out| {
                        let name = self.name_for(n, b, bound);
                        // `⋃ x ∈ s, f x`: one over the members of a type that says `x ∈ s`.
                        let (inner, inner_args) = st.app_args(b);
                        if st.const_name(inner) == Some(constant)
                            && inner_args.len() == arity
                            && let Some((_, h, body)) = self.function(inner_args[arity - 1])
                            && !st.has_loose_bvar(body, 0)
                            && let Some(("∈", s)) = self.bounds_variable(h)
                        {
                            bound.push(self.bound(Some(name.clone()), t));
                            out.push_str(&format!("{sign} {name} ∈ {}, ", self.text(s, bound, OPEN)));
                            self.under("_", h, body, bound, At { precedence: 60, last: true }, out);
                            bound.pop();
                            return;
                        }
                        out.push_str(&format!("{sign} {}, ", self.variable(&name, t, b, bound)));
                        self.under(&name, t, b, bound, At { precedence: 60, last: true }, out);
                    })
                };
                if rest.is_empty() {
                    write(at, out);
                } else {
                    let mut head = String::new();
                    write(MAX, &mut head);
                    self.applied_to(&head, rest, bound, at, out);
                }
                true
            }
            (Builtin::Finite(sign), [.., f]) if args.len() == 4 => self.binders_of((constant, 4, 3), sign, "", *f, 67, bound, at, out),
            (Builtin::Infinite(sign), [.., f, over]) => {
                let sign = match self.applied_shown(*over, "SummationFilter.unconditional") {
                    Some(_) => sign.to_string(),
                    None => format!("{sign}[{}]", self.text(*over, bound, OPEN)),
                };
                self.binders_of((constant, args.len(), args.len() - 2), &sign, "", *f, 67, bound, at, out)
            }
            (Builtin::Eventually(plain, almost), [_, p, filter]) => {
                let (sign, of) = match self.applied_shown(*filter, "MeasureTheory.ae") {
                    Some(measure) => (almost, format!(" ∂{}", self.text(measure, bound, OPEN))),
                    None => (plain, format!(" in {}", self.text(*filter, bound, OPEN))),
                };
                self.binders_of((constant, 3, 1), sign, &of, *p, 0, bound, at, out)
            }
            (Builtin::Integral(sign), [.., measure, f]) => {
                let Some((n, t, b)) = self.function(*f) else { return false };
                let (measure, set) = match self.applied(*measure, "MeasureTheory.Measure.restrict", 4) {
                    Some(restricted) => (restricted[2], Some(restricted[3])),
                    None => (*measure, None),
                };
                let name = self.name_for(n, b, bound);
                let set = set.map(|set| format!(" in {}", self.text(set, bound, OPEN))).unwrap_or_default();
                let text = format!("{sign} ({name} : {}){set}, ", self.text(t, bound, OPEN));
                self.integral(&text, (&name, t, b), measure, bound, at, out)
            }
            (Builtin::IntervalIntegral, [.., f, a, b, measure]) => {
                let Some((n, t, body)) = self.function(*f) else { return false };
                let name = self.name_for(n, body, bound);
                let text = format!("∫ ({name} : {}) in {}..{}, ", self.text(t, bound, OPEN), self.text(*a, bound, OPEN), self.text(*b, bound, OPEN));
                self.integral(&text, (&name, t, body), *measure, bound, at, out)
            }
            _ => false,
        }
    }

    /// `text`, the integrand under its variable, and the measure when it is not the volume.
    fn integral(&self, text: &str, (name, t, b): (&str, Expr, Expr), measure: Expr, bound: &mut Bounds, at: u32, out: &mut String) -> bool {
        let volume = self.applied(measure, "MeasureTheory.MeasureSpace.volume", 2).is_some();
        self.enclosed(at > LEAD, if volume { 60 } else { 70 }, out, &mut |out| {
            out.push_str(text);
            self.under(name, t, b, bound, At { precedence: 60, last: volume }, out);
            if !volume {
                out.push_str(" ∂");
                self.pretty(measure, bound, At { precedence: 70, last: true }, out);
            }
        });
        true
    }

    /// `sign (x : A) (y : B) of, body`: a notation of `notation3` with binders, which are merged as long as the body
    /// is an application of the same constant that differs in the function only.  `notation`: the constant, how
    /// many arguments it takes, and which one the function is.
    #[allow(clippy::too_many_arguments)]
    fn binders_of(&self, notation: (Name, usize, usize), sign: &str, of: &str, f: Expr, precedence: u32, bound: &mut Bounds, at: u32, out: &mut String) -> bool {
        let (constant, arity, place) = notation;
        let depth = bound.len();
        let mut text = sign.to_string();
        let mut body = None;
        let mut next = Some(f);
        while let Some((n, t, b)) = next.and_then(|f| self.function(f)) {
            let name = self.name_for(n, b, bound);
            let shown = if self.is_known_proposition(t, bound) && !self.st.has_loose_bvar(b, 0) { "_" } else { &name };
            text.push_str(&format!(" ({shown} : {})", self.text(t, bound, OPEN)));
            bound.push(self.bound(Some(name), t));
            body = Some(b);
            let (inner, args) = self.st.app_args(b);
            // (What follows the binders is written once: it is to be the same.)
            let after = |args: &[Expr], bound: &mut Bounds| match args.get(place + 1) {
                Some(&a) if !of.is_empty() && !self.st.has_loose_bvar(a, 0) => of.ends_with(&format!(" {}", self.text(a, bound, OPEN))),
                other => other.is_none() || sign.ends_with('\'') && self.applied_shown(args[place + 1], "SummationFilter.unconditional").is_some(),
            };
            next = (self.st.const_name(inner) == Some(constant) && args.len() == arity && after(&args, bound)).then(|| args[place]);
        }
        let Some(body) = body else { return false };
        self.enclosed(at > LEAD, precedence, out, &mut |out| {
            out.push_str(&text);
            out.push_str(&format!("{of}, "));
            self.pretty(body, bound, At { precedence, last: true }, out);
        });
        bound.truncate(depth);
        true
    }

    /// The last argument of an application of the constant of this name.
    fn applied_shown(&self, e: Expr, name: &str) -> Option<Expr> {
        let (f, args) = self.st.app_args(e);
        match self.st.get(f) {
            E::Const(c, _) if self.st.names.display(c) == name => args.last().copied(),
            _ => None,
        }
    }
}

/// Whether `s`, `depth` binders further in, is the type `t`.
fn same_under(st: &crate::env::Store, t: Expr, s: Expr, depth: u32) -> bool {
    fn same(st: &crate::env::Store, t: Expr, s: Expr, depth: u32, under: u32) -> bool {
        if !st.has_loose_bvar_below(t, u32::MAX) {
            return t == s;
        }
        match (st.get(t), st.get(s)) {
            (E::BVar(i), E::BVar(j)) => if i < under { i == j } else { i + depth == j },
            (E::App(f, a), E::App(g, b)) => same(st, f, g, depth, under) && same(st, a, b, depth, under),
            (E::Lam(_, x, t, a), E::Lam(_, y, s, b)) | (E::Pi(_, x, t, a), E::Pi(_, y, s, b)) => x == y && same(st, t, s, depth, under) && same(st, a, b, depth, under + 1),
            (E::MData(_, a), E::MData(_, b)) => same(st, a, b, depth, under),
            (E::Proj(n, i, a), E::Proj(m, j, b)) => n == m && i == j && same(st, a, b, depth, under),
            _ => false,
        }
    }
    same(st, t, s, depth, 0)
}
