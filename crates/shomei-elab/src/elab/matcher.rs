//! Lean's match compiler (`Meta/Match/Match`, `Meta/Match/Basic`): a `match` with elaborated patterns becomes an
//! auxiliary matcher definition `D.match_i`, built by case analysis on a goal in Lean's order of moves, so that it is
//! the stock constant. Identical matchers made earlier in the module are reused (Lean's module-local `matcherExt`).
use super::Elab;
use super::goal::FVarSubst;
use crate::core::Core;
use crate::env::{Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::{LNode, Level};
use crate::meta::{MKind, R, err, msg_data::MsgData};
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::{FxHashMap, FxHashSet};

/// Lean's `Match.Pattern`.
#[derive(Clone, Debug)]
pub(super) enum Pattern {
    Inaccessible(Expr),
    Var(u32),
    Ctor(Name, Vec<Level>, Vec<Expr>, Vec<Pattern>),
    Val(Expr),
    ArrayLit(Expr, Vec<Pattern>),
    As(u32, Box<Pattern>, u32),
}

/// Lean's `AltLHS`: the pattern variables and the patterns of an alternative. The pattern variables are declared in
/// no goal's context: work on the alternative adds them (`with_existing_local_decls`).
#[derive(Clone)]
pub(super) struct AltLhs {
    /// The alternative's patterns, where errors about it are reported (missing for a constructed matcher).
    pub reference: Syntax,
    pub fvar_decls: Vec<u32>,
    pub patterns: Vec<Pattern>,
}

/// Lean's `Match.Alt`.
#[derive(Clone)]
pub(super) struct Alt {
    pub(super) reference: Syntax,
    pub(super) idx: usize,
    pub(super) rhs: Expr,
    pub(super) fvar_decls: Vec<u32>,
    pub(super) patterns: Vec<Pattern>,
    pub(super) cnstrs: Vec<(Expr, Expr)>,
    pub(super) not_alt_idxs: Vec<usize>,
}

/// Lean's `Match.Example`, for the missing cases of an incomplete match.
#[derive(Clone)]
pub(super) enum Example {
    Var(u32),
    Underscore,
    Ctor(Name, Vec<Example>),
    Val(Expr),
    ArrayLit(Vec<Example>),
}

/// Lean's `Match.Problem`.
#[derive(Clone)]
pub(super) struct Problem {
    pub(super) g: u32,
    pub(super) vars: Vec<Expr>,
    pub(super) alts: Vec<Alt>,
    pub(super) examples: Vec<Example>,
}

/// Lean's `Match.State`.
#[derive(Default)]
struct MState {
    used: FxHashSet<usize>,
    overlaps: FxHashMap<usize, Vec<usize>>,
    counter_examples: Vec<Vec<Example>>,
}

/// Lean's `DiscrInfo`.
#[derive(Clone, Default)]
pub(super) struct DiscrInfo {
    pub h_name: Option<Name>,
}

/// Lean's `MkMatcherInput`.
pub(super) struct MkMatcherInput {
    pub name: Name,
    pub match_type: Expr,
    pub discr_infos: Vec<DiscrInfo>,
    pub lhss: Vec<AltLhs>,
    /// For a splitter, the matcher's overlaps (as `MatcherInfo.overlaps`): its alternatives take the hypotheses that
    /// the earlier alternatives overlapping them do not match.
    pub is_splitter: Option<Vec<(u32, Vec<u32>)>>,
}

/// Lean's `MatcherResult`, with the matcher already added.
pub(super) struct MatcherResult {
    /// The matcher applied to the variables it closes over.
    pub matcher: Expr,
    pub counter_examples: Vec<Vec<Example>>,
    pub unused_alts: Vec<usize>,
    /// The info of a new matcher, which `add_matcher` adds it with (`MatcherResult.addMatcher`).
    pending: Option<crate::info::MatcherInfo>,
}

/// Lean's `AltParamInfo`.
struct AltInfo {
    num_fields: usize,
    num_overlaps: usize,
    has_unit_thunk: bool,
}

/// Lean's `Closure.MkValueTypeClosureResult`.
pub(super) struct Closure {
    pub level_params: Vec<Name>,
    pub level_args: Vec<Level>,
    pub ty: Expr,
    pub value: Expr,
    pub expr_args: Vec<Expr>,
}


/// A module-local matcher (`matcherExt`) or sparse `casesOn` (`sparseCasesOnCacheExt`) cache entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::elab) enum ModuleMatcherKind {
    /// A source matcher's closed cache key `(value, compile)`.
    Matcher(Expr, bool),
    /// A sparse `casesOn` combinator created with `SparseCasesOnKey.isPrivate` (`isModule && !isExporting`).
    SparseCasesOn { private: bool },
    /// A matcher or sparse `casesOn` from a replay prefix whose key is reconstructed on lookup.
    Replay,
}

/// A source matcher or sparse `casesOn` cached in the current module.
#[derive(Clone, Copy)]
pub struct ModuleMatcher {
    pub name: Name,
    pub(in crate::elab) kind: ModuleMatcherKind,
}

impl From<Name> for ModuleMatcher {
    fn from(name: Name) -> Self {
        Self { name, kind: ModuleMatcherKind::Replay }
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `withExistingLocalDecls`: `f` in the current context extended by the pattern variables `decls` of an
    /// alternative.
    pub(super) fn with_existing_local_decls<T>(&mut self, decls: &[u32], f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.m.lctx();
        let mut c = saved;
        for &x in decls {
            let name = self.m.fdecl(x).name;
            c = self.m.ctx_push(c, x, name);
        }
        self.m.set_lctx(c);
        let r = f(self);
        self.m.set_lctx(saved);
        r
    }

    // Patterns and alternatives.

    /// `Pattern.toExpr`.
    pub(super) fn pattern_expr(&mut self, p: &Pattern) -> Expr {
        match p {
            Pattern::Inaccessible(e) | Pattern::Val(e) => *e,
            Pattern::Var(x) => self.m.st().fvar(*x),
            Pattern::As(_, p, _) => self.pattern_expr(p),
            Pattern::ArrayLit(t, xs) => {
                let xs: Vec<Expr> = xs.iter().map(|x| self.pattern_expr(x)).collect();
                self.mk_array_lit(*t, &xs)
            }
            Pattern::Ctor(c, us, ps, fs) => {
                let f = self.m.st().cnst(*c, us);
                let fs: Vec<Expr> = fs.iter().map(|x| self.pattern_expr(x)).collect();
                let f = self.m.st().apps(f, ps);
                self.m.st().apps(f, &fs)
            }
        }
    }

    /// `#[xs]` at type `t`: `List.toArray [xs]`.
    pub(super) fn mk_array_lit_pub(&mut self, t: Expr, xs: &[Expr]) -> Expr {
        self.mk_array_lit(t, xs)
    }
    fn mk_array_lit(&mut self, t: Expr, xs: &[Expr]) -> Expr {
        let u = self.m.get_level(t).unwrap_or(crate::level::LevelStore::ZERO);
        let u = self.m.dec_level(u).unwrap_or(crate::level::LevelStore::ZERO);
        let mut l = self.mk_const_app("List.nil", &[u], &[t]);
        for &x in xs.iter().rev() {
            l = self.mk_const_app("List.cons", &[u], &[t, x, l]);
        }
        self.mk_const_app("List.toArray", &[u], &[t, l])
    }

    /// `Pattern.applyFVarSubst` with `s`, then the alternative-local variables renamed by `r`.
    fn pattern_subst(&mut self, p: &Pattern, s: &FVarSubst, r: &FxHashMap<u32, u32>) -> Pattern {
        match p {
            Pattern::Inaccessible(e) => Pattern::Inaccessible(self.subst_renamed(*e, s, r)),
            Pattern::Val(e) => Pattern::Val(self.subst_renamed(*e, s, r)),
            Pattern::Ctor(c, us, ps, fs) => {
                let ps = ps.iter().map(|&x| self.subst_renamed(x, s, r)).collect();
                let fs = fs.iter().map(|f| self.pattern_subst(f, s, r)).collect();
                Pattern::Ctor(*c, us.clone(), ps, fs)
            }
            Pattern::ArrayLit(t, xs) => {
                let t = self.subst_renamed(*t, s, r);
                Pattern::ArrayLit(t, xs.iter().map(|x| self.pattern_subst(x, s, r)).collect())
            }
            Pattern::Var(x) => match s.get(x) {
                Some(&v) => Pattern::Inaccessible(v),
                None => Pattern::Var(r.get(x).copied().unwrap_or(*x)),
            },
            Pattern::As(x, p, h) => match s.get(x) {
                None => Pattern::As(r.get(x).copied().unwrap_or(*x), Box::new(self.pattern_subst(p, s, r)), r.get(h).copied().unwrap_or(*h)),
                Some(_) => self.pattern_subst(p, s, r),
            },
        }
    }

    fn subst_renamed(&mut self, e: Expr, s: &FVarSubst, r: &FxHashMap<u32, u32>) -> Expr {
        let e = self.fsub_apply(s, e);
        if r.is_empty() {
            return e;
        }
        let mut rs = FVarSubst::default();
        for (&a, &b) in r {
            rs.insert(a, self.m.st().fvar(b));
        }
        self.fsub_apply(&rs, e)
    }

    /// Rebuild the pattern telescope in order, renaming references to each changed declaration.
    fn map_alt_decls(&mut self, vars: &[u32], s: &FVarSubst, drop: &[u32], instantiate: impl Fn(&mut Self, Expr) -> Expr) -> (Vec<u32>, FxHashMap<u32, u32>) {
        let mut r: FxHashMap<u32, u32> = FxHashMap::default();
        let mut decls = Vec::new();
        for &x in vars {
            if drop.contains(&x) {
                continue;
            }
            let d = self.m.fdecl(x).clone();
            let t = instantiate(self, d.ty);
            let ty = self.subst_renamed(t, s, &r);
            let val = d.val.map(|v| instantiate(self, v)).map(|v| self.subst_renamed(v, s, &r));
            if ty == d.ty && val == d.val {
                decls.push(x);
            } else {
                let saved = self.m.lctx();
                let y = self.m.push_local(d.name, ty, val, d.bi, d.nondep);
                self.m.set_lctx(saved);
                let E::FVar(y) = self.m.st_ref().get(y) else { unreachable!() };
                r.insert(x, y);
                decls.push(y);
            }
        }
        (decls, r)
    }

    /// Lean's `instantiateAltLHSMVars` instantiates the declarations as well as the patterns.
    pub(super) fn instantiate_alt_decls(&mut self, mut lhs: AltLhs) -> AltLhs {
        let empty = FVarSubst::default();
        let (decls, r) = self.map_alt_decls(&lhs.fvar_decls, &empty, &[], |me, e| me.m.instantiate_mvars(e));
        if !r.is_empty() {
            lhs.fvar_decls = decls;
            lhs.patterns = lhs.patterns.iter().map(|p| self.pattern_subst(p, &empty, &r)).collect();
        }
        lhs
    }

    /// `Alt.applyFVarSubst`: the substitution applied to the patterns, the types of the pattern variables, the
    /// right-hand side and the constraints. A pattern variable whose type changes is redeclared with the new type
    /// (Lean updates the declaration in place).
    fn alt_subst(&mut self, alt: &Alt, s: &FVarSubst, drop: &[u32]) -> Alt {
        let (decls, r) = self.map_alt_decls(&alt.fvar_decls, s, drop, |_, e| e);
        let patterns = alt.patterns.iter().map(|p| self.pattern_subst(p, s, &r)).collect();
        let rhs = self.subst_renamed(alt.rhs, s, &r);
        let cnstrs = alt.cnstrs.iter().map(|&(a, b)| (self.subst_renamed(a, s, &r), self.subst_renamed(b, s, &r))).collect();
        Alt { reference: alt.reference.clone(), idx: alt.idx, rhs, fvar_decls: decls, patterns, cnstrs, not_alt_idxs: alt.not_alt_idxs.clone() }
    }

    /// `Alt.replaceFVarId x v`: the pattern variable `x` replaced by `v` and dropped.
    fn alt_replace(&mut self, alt: &Alt, x: u32, v: Expr) -> Alt {
        let mut s = FVarSubst::default();
        s.insert(x, v);
        self.alt_subst(alt, &s, &[x])
    }

    fn example_replace(&mut self, ex: &Example, x: u32, by: &Example) -> Example {
        match ex {
            Example::Var(y) if *y == x => by.clone(),
            Example::Ctor(n, es) => Example::Ctor(*n, es.iter().map(|e| self.example_replace(e, x, by)).collect()),
            Example::ArrayLit(es) => Example::ArrayLit(es.iter().map(|e| self.example_replace(e, x, by)).collect()),
            e => e.clone(),
        }
    }
    fn example_subst(&mut self, ex: &Example, s: &FVarSubst) -> Example {
        match ex {
            Example::Var(x) => {
                let v = self.fsub_get(s, *x);
                match self.m.st_ref().get(v) {
                    E::FVar(y) => Example::Var(y),
                    _ => Example::Underscore,
                }
            }
            Example::Ctor(n, es) => Example::Ctor(*n, es.iter().map(|e| self.example_subst(e, s)).collect()),
            Example::ArrayLit(es) => Example::ArrayLit(es.iter().map(|e| self.example_subst(e, s)).collect()),
            e => e.clone(),
        }
    }
    /// `Example.toMessageData` of the example with its variables as `_` (`varsToUnderscore`).
    fn example_msg(&mut self, ex: &Example) -> crate::meta::msg_data::MsgData {
        use crate::meta::msg_data::MsgData;
        match ex {
            Example::Var(_) | Example::Underscore => "_".into(),
            Example::Ctor(n, es) if es.is_empty() => MsgData::Expr(self.m.st().cnst(*n, &[])),
            Example::Ctor(n, es) => {
                let mut parts = vec![MsgData::from("("), MsgData::ConstName(*n)];
                for e in es {
                    parts.push(" ".into());
                    parts.push(self.example_msg(e));
                }
                parts.push(")".into());
                MsgData::Compose(parts)
            }
            Example::ArrayLit(es) => {
                let mut parts = vec![MsgData::from("#[")];
                for (i, e) in es.iter().enumerate() {
                    if i > 0 { parts.push(", ".into()); }
                    parts.push(self.example_msg(e));
                }
                parts.push("]".into());
                MsgData::Compose(parts)
            }
            Example::Val(e) => MsgData::Expr(*e),
        }
    }

    /// Lean's `reportMatcherResultErrors`: the missing cases, else each redundant alternative, logged.
    pub(super) fn report_matcher_result_errors(&mut self, lhss: &[AltLhs], res: &MatcherResult) -> R<()> {
        use crate::meta::msg_data::MsgData;
        if !res.counter_examples.is_empty() {
            let max = self.max_counter_examples();
            let mut parts = vec![MsgData::from("Missing cases:\n")];
            for (i, cex) in res.counter_examples.iter().take(max).enumerate() {
                if i > 0 { parts.push(MsgData::Line); }
                for (j, e) in cex.iter().enumerate() {
                    if j > 0 { parts.push(", ".into()); }
                    parts.push(self.example_msg(e));
                }
            }
            if res.counter_examples.len() > max {
                parts.push(format!("\n(further cases omitted, increase `set_option match.maxCounterExamples {max}` to see more)").into());
            }
            // `withHeadRefOnly`.
            let head = self.get_ref().head().unwrap_or_else(|| self.get_ref().clone());
            return self.with_ref(&head, |me| {
                let msg = me.msg(MsgData::Compose(parts));
                me.log_at(&head, super::log::Severity::Error, msg)
            });
        }
        if self.m.opts().match_ignore_unused_alts {
            return Ok(());
        }
        for &i in &res.unused_alts {
            let lhs = &lhss[i];
            self.with_existing_local_decls(&lhs.fvar_decls, |me| {
                let mut pats = Vec::new();
                for (j, p) in lhs.patterns.iter().enumerate() {
                    if j > 0 { pats.push(", ".into()); }
                    pats.push(MsgData::Expr(me.pattern_expr(p)));
                }
                // `mkRedundantAlternativeMsg none pats`, its patterns `indentD`.
                let pats = MsgData::Nest(2, Box::new(MsgData::Compose(vec![MsgData::Line, MsgData::Compose(pats)])));
                let data = crate::md!["Redundant alternative: Any expression matching", pats, "\nwill match one of the preceding alternatives"];
                let r = lhs.reference.clone();
                me.with_ref(&r, |me| me.with_in_pattern(|me| me.log_named_error_at(&r, "lean.redundantMatchAlt", data)))
            })?;
        }
        Ok(())
    }

    // Values.

    /// Lean's `isMatchValue`: a literal of a type with decidable equality the compiler splits on by value.
    pub(super) fn is_match_value(&mut self, e: Expr) -> R<bool> {
        let e = self.m.instantiate_mvars(e);
        Ok(self.nat_value(e)?.is_some() || self.int_value(e)?.is_some() || self.fin_value(e)?.is_some() || self.bitvec_value(e)?.is_some()
            || matches!(self.m.st_ref().get(e), E::Str(_)) || self.char_value(e)?.is_some() || self.uint_value(e)?.is_some()
            || self.is_float_match_value(e)?)
    }

    /// Whether `getFloatValue?` or `getFloat32Value?` recognizes the term. `normLitValue` keeps the spelling
    /// of these literals, so this check needs only recognize their representation.
    fn is_float_match_value(&mut self, e: Expr) -> R<bool> {
        let e = self.m.st().strip_mdata(e);
        if !matches!(self.m.st_ref().get(e), E::App(..)) {
            return Ok(false);
        }
        let (mut head, mut args) = self.m.st_ref().app_args(e);
        if let &[_, _, operand] = args.as_slice()
            && self.m.st_ref().is_const_of(head, self.m.k().neg_neg)
        {
            let operand = self.m.st().strip_mdata(operand);
            (head, args) = self.m.st_ref().app_args(operand);
        }
        let of_nat = self.m.st_ref().is_const_of(head, self.m.k().of_nat);
        let of_scientific = self.m.st_ref().is_const_of(head, self.m.k().of_scientific);
        if let &[ty, _, mantissa, sign, exponent] = args.as_slice()
            && of_scientific
        {
            let ty = self.whnf_default(ty)?;
            let (float, float32) = (self.m.n("Float"), self.m.n("Float32"));
            let st = self.m.st_ref();
            if !st.is_const_of(ty, float) && !st.is_const_of(ty, float32) {
                return Ok(false);
            }
            let sign = self.m.st().strip_mdata(sign);
            let st = self.m.st_ref();
            if !st.is_const_of(sign, self.m.k().bool_true) && !st.is_const_of(sign, self.m.k().bool_false) {
                return Ok(false);
            }
            return Ok(self.nat_value_expr(mantissa)?.is_some() && self.nat_value_expr(exponent)?.is_some());
        }
        if let &[ty, n, _] = args.as_slice()
            && of_nat
        {
            let ty = self.whnf_default(ty)?;
            let (float, float32) = (self.m.n("Float"), self.m.n("Float32"));
            let n = self.m.st().strip_mdata(n);
            let st = self.m.st_ref();
            let head = st.app_fn(ty);
            return Ok((st.is_const_of(head, float) || st.is_const_of(head, float32))
                && matches!(st.get(n), E::Nat(_) | E::BigNat(_)));
        }
        Ok(false)
    }

    /// Lean's `getOfNatValue?`: `OfNat.ofNat T n _` with `n` a literal and `T` reducing (`whnfD`) to an application
    /// of `decl`, as `(n, T reduced)`.
    fn of_nat_lit_value(&mut self, e: Expr, decl: &str) -> R<Option<(u64, Expr)>> {
        let (n, ty) = crate::or_none!(self.of_nat_literal(e, decl)?);
        Ok(match self.m.st_ref().get(n) {
            E::Nat(n) => Some((n, ty)),
            _ => None,
        })
    }

    fn of_nat_literal(&mut self, e: Expr, decl: &str) -> R<Option<(Expr, Expr)>> {
        let e = self.m.st().strip_mdata(e);
        let (f, args) = self.m.st_ref().app_args(e);
        if !self.m.st_ref().is_const_of(f, self.m.k().of_nat) || args.len() != 3 {
            return Ok(None);
        }
        let ty = self.whnf_default(args[0])?;
        let head = self.m.st_ref().app_fn(ty);
        if self.m.st_ref().const_name(head) != Some(self.m.n(decl)) {
            return Ok(None);
        }
        let n = self.m.st().strip_mdata(args[1]);
        Ok(matches!(self.m.st_ref().get(n), E::Nat(_) | E::BigNat(_)).then_some((n, ty)))
    }

    fn nat_value_expr(&mut self, e: Expr) -> R<Option<Expr>> {
        let e = self.m.st().strip_mdata(e);
        if matches!(self.m.st_ref().get(e), E::Nat(_) | E::BigNat(_)) {
            return Ok(Some(e));
        }
        Ok(self.of_nat_literal(e, "Nat")?.map(|(n, _)| n))
    }

    /// Lean's `getNatValue?`: a raw literal or `OfNat.ofNat Nat n _`.
    pub(super) fn nat_value(&mut self, e: Expr) -> R<Option<u64>> {
        let n = crate::or_none!(self.nat_value_expr(e)?);
        Ok(match self.m.st_ref().get(n) {
            E::Nat(n) => Some(n),
            _ => None,
        })
    }

    /// Lean's `getIntValue?`: `OfNat.ofNat Int n _`, or its negation.
    pub(super) fn int_value(&mut self, e: Expr) -> R<Option<i128>> {
        if let Some((n, _)) = self.of_nat_lit_value(e, "Int")? {
            return Ok(Some(n as i128));
        }
        let e = self.m.st().strip_mdata(e);
        let (f, args) = self.m.st_ref().app_args(e);
        if self.m.st_ref().const_name(f) != Some(self.m.n("Neg.neg")) || args.len() != 3 {
            return Ok(None);
        }
        Ok(self.of_nat_lit_value(args[2], "Int")?.map(|(n, _)| -(n as i128)))
    }

    fn whnf_default(&mut self, e: Expr) -> R<Expr> {
        self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(e))
    }

    /// The argument of the type application `ty`.
    fn type_arg(&self, ty: Expr) -> Option<Expr> {
        match self.m.st_ref().get(ty) {
            E::App(_, a) => Some(a),
            _ => None,
        }
    }

    /// Lean's `getFinValue?`: `OfNat.ofNat (Fin n) k _` with `n` reducing to a positive literal, as `(n, k mod n)`.
    pub(super) fn fin_value(&mut self, e: Expr) -> R<Option<(u64, u64)>> {
        let (k, ty) = crate::or_none!(self.of_nat_lit_value(e, "Fin")?);
        let n = crate::or_none!(self.type_arg(ty));
        let n = self.whnf_default(n)?;
        let n = crate::or_none!(self.nat_value(n)?);
        if n == 0 {
            return Ok(None);
        }
        Ok(Some((n, k % n)))
    }

    /// Lean's `getBitVecValue?`: `BitVec.ofNat w k`, `BitVec.ofNatLT w k _` or `OfNat.ofNat (BitVec w) k _` with `w`
    /// reducing to a literal, as `(w, k mod 2^w)`.
    pub(super) fn bitvec_value(&mut self, e: Expr) -> R<Option<(u64, u64)>> {
        let e = self.m.st().strip_mdata(e);
        let (f, args) = self.m.st_ref().app_args(e);
        let head = self.m.st_ref().const_name(f);
        let (w, k) = if head == Some(self.m.n("BitVec.ofNat")) && args.len() == 2
            || head == Some(self.m.n("BitVec.ofNatLT")) && args.len() == 3
        {
            (crate::or_none!(self.nat_value(args[0])?), crate::or_none!(self.nat_value(args[1])?))
        } else {
            let (k, ty) = crate::or_none!(self.of_nat_lit_value(e, "BitVec")?);
            let w = crate::or_none!(self.type_arg(ty));
            let w = self.whnf_default(w)?;
            (crate::or_none!(self.nat_value(w)?), k)
        };
        Ok(Some((w, if w >= 64 { k } else { k % (1u64 << w) })))
    }

    /// Lean's `getCharValue?`: `Char.ofNat n`.
    pub(super) fn char_value(&mut self, e: Expr) -> R<Option<u64>> {
        let e = self.m.st().strip_mdata(e);
        let (f, args) = self.m.st_ref().app_args(e);
        let c = self.m.n("Char.ofNat");
        if self.m.st_ref().const_name(f) != Some(c) || args.len() != 1 {
            return Ok(None);
        }
        self.nat_value(args[0])
    }

    /// Lean's `getUIntNValue?`: `OfNat.ofNat UIntN k _`, with the type's name.
    pub(super) fn uint_value(&mut self, e: Expr) -> R<Option<(&'static str, u64)>> {
        for t in ["UInt8", "UInt16", "UInt32", "UInt64"] {
            if let Some((n, _)) = self.of_nat_lit_value(e, t)? {
                return Ok(Some((t, n)));
            }
        }
        Ok(None)
    }

    /// Lean's `normLitValue`: a literal value as its type's `toExpr` gives it.
    pub(super) fn norm_lit_value(&mut self, e: Expr) -> R<Expr> {
        let z = crate::level::LevelStore::ZERO;
        let e = self.m.instantiate_mvars(e);
        if let Some(n) = self.nat_value(e)? {
            return Ok(self.mk_nat_lit(n));
        }
        if let Some(i) = self.int_value(e)? {
            let int = self.mk_const_app("Int", &[], &[]);
            let r = self.m.st().nat_lit(i.unsigned_abs() as u64);
            let inst = self.mk_const_app("instOfNat", &[], &[r]);
            let n = self.mk_const_app("OfNat.ofNat", &[z], &[int, r, inst]);
            if i >= 0 {
                return Ok(n);
            }
            let neg = self.mk_const_app("Int.instNegInt", &[], &[]);
            return Ok(self.mk_const_app("Neg.neg", &[z], &[int, neg, n]));
        }
        if let Some((n, k)) = self.fin_value(e)? {
            let ne = self.mk_nat_lit(n);
            let fin = self.mk_const_app("Fin", &[], &[ne]);
            let r = self.m.st().nat_lit(k);
            let pred = self.mk_nat_lit(n - 1);
            let nz = self.mk_const_app("Nat.instNeZeroSucc", &[], &[pred]);
            let inst = self.mk_const_app("Fin.instOfNat", &[], &[ne, nz, r]);
            return Ok(self.mk_const_app("OfNat.ofNat", &[z], &[fin, r, inst]));
        }
        if let Some((w, k)) = self.bitvec_value(e)? {
            let (we, ke) = (self.mk_nat_lit(w), self.mk_nat_lit(k));
            return Ok(self.mk_const_app("BitVec.ofNat", &[], &[we, ke]));
        }
        if let E::Str(_) = self.m.st_ref().get(e) {
            return Ok(e);
        }
        if let Some(c) = self.char_value(e)? {
            let r = self.m.st().nat_lit(c);
            return Ok(self.mk_const_app("Char.ofNat", &[], &[r]));
        }
        if let Some((t, n)) = self.uint_value(e)? {
            let ty = self.mk_const_app(t, &[], &[]);
            let r = self.m.st().nat_lit(n);
            let inst = self.mk_const_app(&format!("{t}.instOfNat"), &[], &[r]);
            return Ok(self.mk_const_app("OfNat.ofNat", &[z], &[ty, r, inst]));
        }
        Ok(e)
    }

    // Moves.

    fn first_pat<'a>(&self, alt: &'a Alt) -> Option<&'a Pattern> {
        alt.patterns.first()
    }

    fn has_ctor_pattern(&self, p: &Problem) -> bool {
        p.alts.iter().any(|a| matches!(self.first_pat(a), Some(Pattern::Ctor(..))))
    }
    fn has_val_pattern(&self, p: &Problem) -> bool {
        p.alts.iter().any(|a| matches!(self.first_pat(a), Some(Pattern::Val(_))))
    }
    fn has_inaccessible_pattern(&self, p: &Problem) -> bool {
        p.alts.iter().any(|a| matches!(self.first_pat(a), Some(Pattern::Inaccessible(_))))
    }
    fn has_var_pattern(&self, p: &Problem) -> bool {
        p.alts.iter().any(|a| matches!(self.first_pat(a), Some(Pattern::Var(_))))
    }
    fn has_array_lit_pattern(&self, p: &Problem) -> bool {
        p.alts.iter().any(|a| matches!(self.first_pat(a), Some(Pattern::ArrayLit(..))))
    }
    fn has_nat_val_pattern(&mut self, p: &Problem) -> R<bool> {
        for a in &p.alts {
            if let Some(Pattern::Val(v)) = a.patterns.first() && self.nat_value(*v)?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn has_int_val_pattern(&mut self, p: &Problem) -> R<bool> {
        for a in &p.alts {
            if let Some(Pattern::Val(v)) = a.patterns.first() && self.int_value(*v)?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn is_next_var(&self, p: &Problem) -> bool {
        p.vars.first().is_some_and(|&v| matches!(self.m.st_ref().get(v), E::FVar(_)))
    }

    /// Lean's `getInductiveVal?` of the type of `x`, at default transparency.
    fn inductive_of(&mut self, x: Expr) -> R<Option<Name>> {
        let t = self.m.infer(x)?;
        let t = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(t))?;
        let (h, _) = self.m.st_ref().app_args(t);
        let c = crate::or_none!(self.m.st_ref().const_name(h));
        Ok(matches!(self.m.const_kind(c), Some(Kind::Induct { .. })).then_some(c))
    }

    /// The `match.maxCounterExamples` option: how many missing cases the match compiler explores and reports.
    pub(super) fn max_counter_examples(&self) -> usize {
        self.scope_option("match.maxCounterExamples").and_then(|v| v.parse().ok()).unwrap_or(5)
    }

    fn is_constructor_transition(&mut self, p: &Problem, st: &MState) -> R<bool> {
        let Some(&x) = p.vars.first() else { return Ok(false) };
        self.goal_type(p.g);
        if self.inductive_of(x)?.is_none() {
            return Ok(false);
        }
        if p.alts.is_empty() {
            return Ok(st.counter_examples.len() < self.max_counter_examples());
        }
        Ok(self.has_ctor_pattern(p) && p.alts.iter().all(|a| matches!(a.patterns.first(), Some(Pattern::Ctor(..) | Pattern::Inaccessible(_)))))
    }

    fn is_value_transition(&self, p: &Problem) -> bool {
        self.has_val_pattern(p)
            && self.has_inaccessible_pattern(p)
            && p.alts.iter().all(|a| matches!(a.patterns.first(), Some(Pattern::Val(_) | Pattern::Inaccessible(_))))
    }

    fn is_value_only_transition(&mut self, p: &Problem, is_value: fn(&mut Self, Expr) -> R<bool>) -> R<bool> {
        if self.has_var_pattern(p) || !self.has_val_pattern(p) {
            return Ok(false);
        }
        for a in &p.alts {
            let ok = match a.patterns.first() {
                Some(Pattern::Val(v)) => is_value(self, *v)?,
                Some(Pattern::Ctor(..)) => true,
                _ => false,
            };
            if !ok {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn is_array_lit_transition(&self, p: &Problem) -> bool {
        self.has_array_lit_pattern(p)
            && self.has_inaccessible_pattern(p)
            && p.alts.iter().all(|a| matches!(a.patterns.first(), Some(Pattern::ArrayLit(..) | Pattern::Inaccessible(_))))
    }

    fn has_ctor(&self, p: &Problem) -> bool {
        !self.is_next_var(p) || p.alts.iter().any(|a| matches!(a.patterns.first(), Some(Pattern::Ctor(..))))
    }

    fn is_nat_value_transition(&mut self, p: &Problem) -> R<bool> {
        Ok(self.has_nat_val_pattern(p)? && self.has_ctor(p))
    }

    fn is_int_value_transition(&mut self, p: &Problem) -> R<bool> {
        Ok(self.has_int_val_pattern(p)? && (self.has_ctor(p) || !self.has_inaccessible_pattern(p)))
    }

    // Constraints and leaves.

    /// Lean's `reorientCnstrs`.
    fn reorient_cnstrs(&self, alt: &mut Alt) {
        for c in alt.cnstrs.iter_mut() {
            let (lhs, rhs) = *c;
            let lf = matches!(self.m.st_ref().get(lhs), E::FVar(_));
            let rf = match self.m.st_ref().get(rhs) {
                E::FVar(x) => Some(x),
                _ => None,
            };
            if rf.is_some_and(|x| alt.fvar_decls.contains(&x)) || (!lf && rf.is_some()) {
                *c = (rhs, lhs);
            }
        }
    }

    /// Lean's `isDefEqGuarded`.
    pub(super) fn def_eq_guarded(&mut self, a: Expr, b: Expr) -> bool {
        let s = self.m.save();
        match self.m.is_def_eq(a, b) {
            Ok(true) => true,
            _ => {
                self.m.restore(s);
                false
            }
        }
    }

    /// Lean's `filterTrivialCnstrs`.
    fn filter_trivial_cnstrs(&mut self, alt: &mut Alt) {
        let cs = std::mem::take(&mut alt.cnstrs);
        alt.cnstrs = self.with_existing_local_decls(&alt.fvar_decls, |me| {
            cs.into_iter().filter(|&(lhs, rhs)| !me.def_eq_guarded(lhs, rhs) && !matches!(me.m.st_ref().get(lhs), E::FVar(_))).collect()
        });
    }

    /// Lean's `solveSomeLocalFVarIdCnstr?`.
    fn solve_some_local_cnstr(&mut self, alt: &Alt) -> R<Option<Alt>> {
        let found = self.with_existing_local_decls(&alt.fvar_decls, |me| {
            for (k, &(lhs, rhs)) in alt.cnstrs.iter().enumerate() {
                if let E::FVar(x) = me.m.st_ref().get(lhs)
                    && alt.fvar_decls.contains(&x)
                    && !me.expr_depends_on(rhs, x)
                {
                    let (lt, rt) = (me.m.infer(lhs)?, me.m.infer(rhs)?);
                    if me.def_eq_guarded(lt, rt) {
                        return Ok(Some((k, x, rhs)));
                    }
                }
            }
            Ok(None)
        })?;
        let Some((k, x, v)) = found else { return Ok(None) };
        let mut alt = alt.clone();
        alt.cnstrs.remove(k);
        Ok(Some(self.alt_replace(&alt, x, v)))
    }

    /// Lean's `solveCnstrs`: the goal assigned the alternative's right-hand side once its constraints are solved.
    fn solve_cnstrs(&mut self, g: u32, alt: &Alt, st: &mut MState) -> R<()> {
        let mut alt = alt.clone();
        self.reorient_cnstrs(&mut alt);
        loop {
            match self.solve_some_local_cnstr(&alt)? {
                Some(a) => alt = a,
                None => break,
            }
        }
        self.filter_trivial_cnstrs(&mut alt);
        if !alt.cnstrs.is_empty() {
            let mut msg = vec![crate::meta::msg_data::MsgData::from("Dependent match elimination failed: Could not solve constraints")];
            for &(l, r) in &alt.cnstrs {
                msg.extend([crate::meta::msg_data::MsgData::from("\n  "), crate::meta::msg_data::MsgData::Expr(l), crate::meta::msg_data::MsgData::from(" ≋ "), crate::meta::msg_data::MsgData::Expr(r)]);
            }
            return self.throw_msg(crate::meta::msg_data::MsgData::Compose(msg));
        }
        let target = self.goal_type(g);
        let ety = self.m.infer(alt.rhs)?;
        // A splitter's alternative takes its overlap hypotheses, proved by `solveOverlap`.
        let mut not_alts = Vec::new();
        let mut ety = ety;
        for _ in &alt.not_alt_idxs {
            let t = self.whnf_forall_pub(ety)?;
            let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else {
                return err(format!("Incorrect number of overlap hypotheses in the right-hand-side, expected {}", alt.not_alt_idxs.len()));
            };
            let h = self.m.new_mvar(d, MKind::Natural);
            ety = self.m.st().instantiate1(b, h);
            not_alts.push(h);
        }
        if !self.def_eq_guarded(target, ety) {
            let msg = crate::md!["Dependent elimination failed: Type mismatch when solving this alternative: it ",
                crate::meta::msg_data::MsgData::HasTypeButIsExpected(ety, target)];
            return self.with_ref(&alt.reference, |el| el.throw_msg(msg));
        }
        let saved = self.m.lctx();
        for &h in &not_alts {
            let hg = self.mvar_id(h);
            self.solve_overlap(hg)?;
        }
        self.m.set_lctx(saved);
        let rhs = self.m.st().apps(alt.rhs, &not_alts);
        self.m.assign(g, rhs);
        st.used.insert(alt.idx);
        Ok(())
    }

    /// `MVarId.exfalso`.
    pub(super) fn exfalso_goal(&mut self, g: u32) -> R<u32> {
        let target = self.goal_type(g);
        let u = self.m.get_level(target)?;
        let f = self.mk_const_app("False", &[], &[]);
        let ng = self.m.new_mvar(f, MKind::SyntheticOpaque);
        let v = self.mk_const_app("False.elim", &[u], &[target, ng]);
        self.m.assign(g, v);
        Ok(self.mvar_id(ng))
    }

    /// The match compiler's `contradiction`: `contradictionCore`, else the `ctorIdx` bit tests split, else the goal
    /// admitted (a missing case).
    fn match_contradiction(&mut self, g: u32) -> R<bool> {
        self.goal_type(g);
        if self.contradiction_core(g)? {
            return Ok(true);
        }
        let xs = self.m.ctx_fvars(self.m.lctx());
        for x in xs {
            let t = self.m.fdecl(x).ty;
            if let Some(major) = self.ctor_idx_has_not_bit(t) {
                let subs = self.meta_cases(g, major, &[], false, None)?;
                let mut all = true;
                for s in subs {
                    all &= self.match_contradiction(s.g)?;
                }
                return Ok(all);
            }
        }
        let target = self.goal_type(g);
        let u = self.m.get_level(target)?;
        let tt = self.mk_const_app("Bool.true", &[], &[]);
        let sorry = self.mk_const_app("sorryAx", &[u], &[target, tt]);
        self.m.assign(g, sorry);
        Ok(false)
    }

    /// Lean's `isCtorIdxHasNotBit?`: `x` of `Nat.hasNotBit mask (I.ctorIdx … x)`.
    fn ctor_idx_has_not_bit(&mut self, t: Expr) -> Option<u32> {
        let (f, args) = self.m.st_ref().app_args(t);
        let hnb = self.m.n("Nat.hasNotBit");
        if self.m.st_ref().const_name(f) != Some(hnb) || args.len() != 2 {
            return None;
        }
        let (cf, cargs) = self.m.st_ref().app_args(args[1]);
        let c = self.m.st_ref().const_name(cf)?;
        let crate::name::Part::Str(s) = self.m.st_ref().names.part(c) else { return None };
        if self.m.st_ref().names.sym_str(s) != "ctorIdx" {
            return None;
        }
        match self.m.st_ref().get(*cargs.last()?) {
            E::FVar(x) => Some(x),
            _ => None,
        }
    }

    /// Lean's `processLeaf`.
    /// Lean's `processLeaf`, in the goal's local context (`p.mvarId.withContext`).
    fn process_leaf(&mut self, p: &Problem, st: &mut MState) -> R<()> {
        let saved = self.m.lctx();
        let lctx = self.m.mdecl(p.g).lctx;
        self.m.set_lctx(lctx);
        let r = (|| match p.alts.split_first() {
            None => {
                let g = self.exfalso_goal(p.g)?;
                if !self.match_contradiction(g)? {
                    st.counter_examples.push(p.examples.clone());
                }
                Ok(())
            }
            Some((alt, overlapped)) => {
                self.solve_cnstrs(p.g, alt, st)?;
                for o in overlapped {
                    st.overlaps.entry(o.idx).or_default().push(alt.idx);
                }
                Ok(())
            }
        })();
        self.m.set_lctx(saved);
        r
    }

    fn collect_ctors(&self, p: &Problem) -> Vec<Name> {
        let mut out = Vec::new();
        for a in &p.alts {
            if let Some(Pattern::Ctor(n, ..)) = a.patterns.first()
                && !out.contains(n)
            {
                out.push(*n);
            }
        }
        out
    }

    /// Lean's `throwCasesException`: the error of `cases` with the examples processed so far and what the dependent
    /// pattern matcher can solve.
    fn throw_cases_exception<T>(&mut self, p: &Problem, e: crate::meta::Ex) -> R<T> {
        use crate::meta::msg_data::MsgData;
        let e = e.into_error()?;
        let examples = if p.examples.iter().any(|e| !matches!(e, Example::Underscore)) {
            // `examplesToMessageData`.
            let mut shown = Vec::new();
            for (i, e) in p.examples.clone().iter().enumerate() {
                if i > 0 { shown.push(MsgData::from(", ")); }
                shown.push(self.example_msg(e));
            }
            crate::md![" after processing", MsgData::indent_d(MsgData::Compose(shown))]
        } else {
            MsgData::Text(String::new())
        };
        self.throw_msg(crate::md![MsgData::Captured(e), examples, "\n",
            "the dependent pattern matcher can solve the following kinds of equations\n",
            "- <var> = <term> and <term> = <var>\n",
            "- <term> = <term> where the terms are definitionally equal\n",
            "- <constructor> = <constructor>, examples: List.cons x xs = List.cons y ys, and List.cons x xs = List.nil"])
    }

    /// Lean's `processConstructor`.
    fn match_process_constructor(&mut self, p: &Problem) -> R<Vec<Problem>> {
        let x = p.vars[0];
        let xs = p.vars[1..].to_vec();
        let E::FVar(xid) = self.m.st_ref().get(x) else { unreachable!() };
        let interesting = self.has_inaccessible_pattern(p).then(|| self.collect_ctors(p));
        let s = self.save_elab();
        let subgoals = match self.meta_cases(p.g, xid, &[], false, interesting.as_deref()) {
            Ok(sg) => {
                if sg.is_empty() || !p.alts.is_empty() {
                    Some(sg)
                } else {
                    self.goal_type(p.g);
                    let rec = self.inductive_of(x)?.is_some_and(|i| matches!(self.m.const_kind(i), Some(Kind::Induct { is_rec: true, .. })));
                    if rec {
                        self.restore_elab(&s);
                        None
                    } else {
                        Some(sg)
                    }
                }
            }
            Err(e) => {
                self.restore_elab(&s);
                if p.alts.is_empty() {
                    None
                } else {
                    return self.throw_cases_exception(p, e);
                }
            }
        };
        let Some(subgoals) = subgoals else {
            let mut q = p.clone();
            q.vars = xs;
            return Ok(vec![q]);
        };
        let mut out = Vec::new();
        for sg in subgoals {
            self.goal_type(sg.g);
            match sg.ctor {
                Some(ctor) => {
                    let mut new_vars = sg.fields.clone();
                    new_vars.extend(xs.iter().copied());
                    let new_vars: Vec<Expr> = new_vars.iter().map(|&v| self.fsub_apply(&sg.subst, v)).collect();
                    let subex = Example::Ctor(
                        ctor,
                        sg.fields
                            .iter()
                            .map(|&f| match self.m.st_ref().get(f) {
                                E::FVar(y) => Example::Var(y),
                                _ => Example::Underscore,
                            })
                            .collect(),
                    );
                    let examples: Vec<Example> = p.examples.iter().map(|e| self.example_replace(e, xid, &subex)).collect();
                    let examples = examples.iter().map(|e| self.example_subst(e, &sg.subst)).collect();
                    let mut alts = Vec::new();
                    for a in &p.alts {
                        let keep = match a.patterns.first() {
                            Some(Pattern::Ctor(n, ..)) => *n == ctor,
                            Some(Pattern::Inaccessible(_)) => true,
                            _ => return err("match: unexpected pattern in constructor step"),
                        };
                        if !keep {
                            continue;
                        }
                        let mut a = self.alt_subst(a, &sg.subst, &[]);
                        let first = a.patterns.remove(0);
                        let mut pats = match first {
                            Pattern::Ctor(_, _, _, fps) => fps,
                            Pattern::Inaccessible(_) => sg.fields.iter().map(|&f| Pattern::Inaccessible(f)).collect(),
                            _ => unreachable!(),
                        };
                        pats.append(&mut a.patterns);
                        a.patterns = pats;
                        alts.push(a);
                    }
                    out.push(Problem { g: sg.g, vars: new_vars, alts, examples });
                }
                None => {
                    let examples = p.examples.iter().map(|e| self.example_subst(e, &sg.subst)).collect();
                    let vars = p.vars.iter().map(|&v| self.fsub_apply(&sg.subst, v)).collect();
                    let mut alts = Vec::new();
                    for a in &p.alts {
                        if matches!(a.patterns.first(), Some(Pattern::Ctor(..))) {
                            continue;
                        }
                        alts.push(self.alt_subst(a, &sg.subst, &[]));
                    }
                    out.push(Problem { g: sg.g, vars, alts, examples });
                }
            }
        }
        Ok(out)
    }

    /// Lean's `processNonVariable`.
    fn process_non_variable(&mut self, p: &Problem) -> R<Problem> {
        self.goal_type(p.g);
        let x = p.vars[0];
        let xs = p.vars[1..].to_vec();
        if let Some((ctor, nparams, x_args)) = self.constructor_app_default(x)?
            && self.has_ctor_pattern(p)
        {
            let x_fields = x_args[nparams..].to_vec();
            let mut alts = Vec::new();
            for a in &p.alts {
                let mut a = a.clone();
                let first = a.patterns.remove(0);
                match first {
                    Pattern::Ctor(c, _, _, fields) => {
                        if c != ctor {
                            continue;
                        }
                        let mut ps = fields;
                        ps.append(&mut a.patterns);
                        a.patterns = ps;
                    }
                    Pattern::Inaccessible(_) => {
                        let mut ps: Vec<Pattern> = x_fields.iter().map(|&f| Pattern::Inaccessible(f)).collect();
                        ps.append(&mut a.patterns);
                        a.patterns = ps;
                    }
                    _ => return err("match: unexpected pattern in non-variable step"),
                }
                alts.push(a);
            }
            let mut vars = x_fields;
            vars.extend(xs);
            return Ok(Problem { g: p.g, vars, alts, examples: p.examples.clone() });
        }
        let mut alts = Vec::new();
        for a in &p.alts {
            let mut a = a.clone();
            let first = a.patterns.remove(0);
            if !matches!(first, Pattern::Inaccessible(_)) {
                let e = self.pattern_expr(&first);
                a.cnstrs.insert(0, (x, e));
            }
            alts.push(a);
        }
        Ok(Problem { g: p.g, vars: xs, alts, examples: p.examples.clone() })
    }

    /// Lean's `constructorApp'?` at default transparency: the constructor, its number of parameters and the
    /// arguments of `e`.
    fn constructor_app_default(&mut self, e: Expr) -> R<Option<(Name, usize, Vec<Expr>)>> {
        let saved = self.m.transparency();
        self.m.set_transparency(crate::meta::Transparency::Default);
        let r = self.ctor_args(e);
        self.m.set_transparency(saved);
        let (c, args) = crate::or_none!(r?);
        let Some(Kind::Ctor { nparams, .. }) = self.m.const_kind(c).cloned() else { return Ok(None) };
        Ok(Some((c, nparams as usize, args)))
    }

    fn collect_values(&self, p: &Problem) -> Vec<Expr> {
        let mut out = Vec::new();
        for a in &p.alts {
            if let Some(Pattern::Val(v)) = a.patterns.first()
                && !out.contains(v)
            {
                out.push(*v);
            }
        }
        out
    }

    fn pattern_refutable(p: &Pattern) -> bool {
        match p {
            Pattern::Var(_) | Pattern::Inaccessible(_) => false,
            Pattern::As(_, p, _) => Self::pattern_refutable(p),
            Pattern::ArrayLit(..) | Pattern::Ctor(..) | Pattern::Val(_) => true,
        }
    }

    /// Lean's `processValue`.
    fn process_value(&mut self, p: &Problem) -> R<Vec<Problem>> {
        let x = p.vars[0];
        let xs = p.vars[1..].to_vec();
        let E::FVar(xid) = self.m.st_ref().get(x) else { unreachable!() };
        let values = self.collect_values(p);
        let trivially_complete = p.alts.last().is_some_and(|a| a.patterns.iter().all(|q| !Self::pattern_refutable(q)));
        let need_hyps = !trivially_complete || p.alts.iter().any(|a| !a.not_alt_idxs.is_empty());
        let subgoals = self.case_values(p.g, xid, &values, need_hyps)?;
        let mut out = Vec::new();
        for (i, (g, subst)) in subgoals.into_iter().enumerate() {
            if let Some(&value) = values.get(i) {
                let examples: Vec<Example> = p.examples.iter().map(|e| self.example_replace(e, xid, &Example::Val(value))).collect();
                let examples = examples.iter().map(|e| self.example_subst(e, &subst)).collect();
                let mut alts = Vec::new();
                for a in &p.alts {
                    let keep = match a.patterns.first() {
                        Some(Pattern::Val(v)) => *v == value,
                        Some(Pattern::Inaccessible(_)) => true,
                        _ => return err("match: unexpected pattern in value step"),
                    };
                    if keep {
                        let mut a = self.alt_subst(a, &subst, &[]);
                        a.patterns.remove(0);
                        alts.push(a);
                    }
                }
                let vars = xs.iter().map(|&v| self.fsub_apply(&subst, v)).collect();
                out.push(Problem { g, vars, alts, examples });
            } else {
                let alts = p.alts.iter().filter(|a| matches!(a.patterns.first(), Some(Pattern::Inaccessible(_)))).cloned().collect();
                out.push(Problem { g, vars: p.vars.clone(), alts, examples: p.examples.clone() });
            }
        }
        Ok(out)
    }

    /// Lean's `introArrayLit`: quantify an array's elements and its equality to their literal,
    /// applying the new goal to `Array.getLit` and `Array.toArrayLit_eq`.
    fn intro_array_lit(&mut self, g: u32, a: Expr, n: usize, size_eq: Expr) -> R<u32> {
        let target = self.goal_type(g);
        let at = self.m.infer(a)?;
        let at = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(at))?;
        let array = self.m.n("Array");
        let (f, args) = self.m.st_ref().app_args(at);
        if self.m.st_ref().const_name(f) != Some(array) || args.len() != 1 {
            return err("array expected");
        }
        let alpha = args[0];
        let saved = self.m.lctx();
        let r = (|| {
            let mut xs = Vec::new();
            let mut args = Vec::new();
            let nat = self.mk_const_app("Nat", &[], &[]);
            let lt_inst = self.mk_const_app("instLTNat", &[], &[]);
            let nlit = self.m.st().nat_lit(n as u64);
            for i in 0..n {
                let name = self.m.n(&format!("x_{}", i + 1));
                xs.push(self.m.push_local(name, alpha, None, BI::Default, false));
                let ilit = self.m.st().nat_lit(i as u64);
                let lt = self.mk_const_app("LT.lt", &[crate::level::LevelStore::ZERO], &[nat, lt_inst, ilit, nlit]);
                let lt_proof = self.decide_proof(lt)?;
                args.push(self.mk_app_m("Array.getLit", &[a, ilit, size_eq, lt_proof])?);
            }
            let lit = self.mk_array_lit(alpha, &xs);
            let eq = self.mk_eq(a, lit)?;
            let eq_proof = self.mk_app_m("Array.toArrayLit_eq", &[a, nlit, size_eq])?;
            let hname = self.m.n("hEqALit");
            let h = self.m.push_local(hname, eq, None, BI::Default, false);
            xs.push(h);
            args.push(eq_proof);
            let t = self.m.mk_forall(&xs, target)?;
            self.m.set_lctx(saved);
            let ng = self.new_goal_of(g, t);
            let value = self.m.st().apps(ng, &args);
            self.m.assign(g, value);
            Ok(self.mvar_id(ng))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `processArrayLit` and `caseArraySizes`: split on each literal length, replace the
    /// array by its elements in each branch, and keep the other lengths as the catchall branch.
    fn process_array_lit(&mut self, p: &Problem) -> R<Vec<Problem>> {
        self.goal_type(p.g);
        let a = p.vars[0];
        let xid = self.m.fvar_id(a);
        let mut sizes = Vec::new();
        for alt in &p.alts {
            if let Some(Pattern::ArrayLit(_, ps)) = alt.patterns.first()
                && !sizes.contains(&ps.len())
            {
                sizes.push(ps.len());
            }
        }
        let size = self.mk_app_m("Array.size", &[a])?;
        let nat = self.mk_const_app("Nat", &[], &[]);
        let name = self.m.n("aSize");
        let g = self.assert_ext(p.g, name, nat, size)?;
        let (hs, g) = self.intro_n(g, 2, &[], false, false)?;
        let values: Vec<Expr> = sizes.iter().map(|&n| self.m.st().nat_lit(n as u64)).collect();
        let subgoals = self.case_values(g, hs[0], &values, true)?;
        let mut out = Vec::new();
        for (i, (g, subst)) in subgoals.into_iter().enumerate() {
            self.goal_type(g);
            let heq = self.m.st().fvar(hs[1]);
            let heq = self.fsub_apply(&subst, heq);
            let hid = self.m.fvar_id(heq);
            if let Some(&n) = sizes.get(i) {
                let symm = self.mk_eq_symm(heq)?;
                let g = self.intro_array_lit(g, a, n, symm)?;
                let (xs, g) = self.intro_n(g, n + 1, &[], false, false)?;
                let g = self.clear(g, hid)?;
                let (subst, g) = self.subst_core(g, xs[n], false, subst, false)?;
                let elems: Vec<Expr> = xs[..n].iter().map(|&x| self.m.st().fvar(x)).collect();
                let mut vars = elems.clone();
                vars.extend_from_slice(&p.vars[1..]);
                let vars = vars.iter().map(|&x| self.fsub_apply(&subst, x)).collect();
                let ex = Example::ArrayLit(xs[..n].iter().map(|&x| Example::Var(x)).collect());
                let examples: Vec<Example> = p.examples.iter().map(|e| self.example_replace(e, xid, &ex)).collect();
                let examples = examples.iter().map(|e| self.example_subst(e, &subst)).collect();
                let mut alts = Vec::new();
                for alt in &p.alts {
                    if matches!(alt.patterns.first(), Some(Pattern::ArrayLit(_, ps)) if ps.len() != n) {
                        continue;
                    }
                    let mut alt = self.alt_subst(alt, &subst, &[]);
                    let first = alt.patterns.remove(0);
                    let mut pats = match first {
                        Pattern::ArrayLit(_, ps) => ps,
                        Pattern::Inaccessible(_) => elems.iter().map(|&x| Pattern::Inaccessible(x)).collect(),
                        _ => unreachable!(),
                    };
                    pats.append(&mut alt.patterns);
                    alt.patterns = pats;
                    alts.push(alt);
                }
                out.push(Problem { g, vars, alts, examples });
            } else {
                let (_, g) = self.subst_core(g, hid, false, subst, false)?;
                let alts = p.alts.iter().filter(|a| matches!(a.patterns.first(), Some(Pattern::Inaccessible(_)))).cloned().collect();
                out.push(Problem { g, vars: p.vars.clone(), alts, examples: p.examples.clone() });
            }
        }
        Ok(out)
    }

    /// Lean's `caseValues`: a goal `x = vᵢ ⊢ C vᵢ` per value, then the goal with `x ≠ vᵢ` for each.
    fn case_values(&mut self, g: u32, x: u32, values: &[Expr], need_hyps: bool) -> R<Vec<(u32, FVarSubst)>> {
        if values.is_empty() {
            return err("caseValues: list of values must not be empty");
        }
        let mut hs: Vec<u32> = Vec::new();
        let mut out = Vec::new();
        let mut g = g;
        for (k, &v) in values.iter().enumerate() {
            let hname = self.m.n(&format!("h_{}", k + 1));
            let (then_g, else_g) = self.case_value(g, x, v, hname)?;
            let mut then_g = then_g;
            for &h in hs.iter().rev() {
                then_g = self.try_clear(then_g, h);
            }
            let (subst, then_g) = self.intro_subst_eq(then_g, true)?;
            out.push((then_g, subst));
            let else_g = if need_hyps {
                let (h, eg) = self.intro_n(else_g, 1, &[], false, true)?;
                hs.push(h[0]);
                eg
            } else {
                self.intro1_(else_g)?
            };
            g = else_g;
        }
        out.push((g, FVarSubst::default()));
        Ok(out)
    }

    /// Lean's `MVarId.intro1_`: the goal `β → α` as `fun h => ?g` with `?g : α` in the goal's context, `h` not
    /// introduced into it.
    fn intro1_(&mut self, g: u32) -> R<u32> {
        let saved = self.m.lctx();
        let decl = self.m.mdecl(g);
        let (target, lctx) = (decl.ty, decl.lctx);
        self.m.set_lctx(lctx);
        let result = (|| {
            let target = self.m.whnf(target)?;
            let target = self.m.instantiate_mvars(target);
            if let E::Pi(name, bi, domain, body) = self.m.st_ref().get(target)
                && self.m.st_ref().ex.lbr(body) == 0
            {
                let goal = self.new_goal_of(g, body);
                let value = self.m.st().lam(name, bi, domain, goal);
                self.m.assign(g, value);
                return Ok(self.mvar_id(goal));
            }
            self.throw_msg(crate::md!["intro1_: expected arrow type\n", MsgData::Goal(g)])
        })();
        self.m.set_lctx(saved);
        result
    }

    /// Lean's `caseValue`: `dite (x = v) (fun h => ?then) (fun h => ?else)`.
    fn case_value(&mut self, g: u32, x: u32, v: Expr, hname: Name) -> R<(u32, u32)> {
        let target = self.goal_type(g);
        let xe = self.m.st().fvar(x);
        let v = self.norm_lit_value(v)?;
        let eq = self.mk_eq(xe, v)?;
        let neq = self.mk_const_app("Not", &[], &[eq]);
        let tt = self.m.st().pi(hname, BI::Default, eq, target);
        let et = self.m.st().pi(hname, BI::Default, neq, target);
        let tm = self.m.new_mvar(tt, MKind::SyntheticOpaque);
        let em = self.m.new_mvar(et, MKind::SyntheticOpaque);
        let u = self.m.get_level(target)?;
        let dec = self.mk_const_app("Decidable", &[], &[eq]);
        let Some(inst) = self.m.synth_instance(dec)? else { return err("caseValue: no decidable equality") };
        let v = self.mk_const_app("dite", &[u], &[target, eq, inst, tm, em]);
        self.m.assign(g, v);
        Ok((self.mvar_id(tm), self.mvar_id(em)))
    }

    /// Lean's `introSubstEq`: the goal `x = v → C x` (or `v = x` unless `subst_lhs`) as `C v`, by `Eq.ndrec`.
    pub(super) fn intro_subst_eq(&mut self, g: u32, subst_lhs: bool) -> R<(FVarSubst, u32)> {
        let s = self.save_elab();
        match self.intro_subst_eq_core(g, subst_lhs) {
            Ok(r) => Ok(r),
            Err(_) => {
                self.restore_elab(&s);
                let (h, g) = self.intro_n(g, 1, &[], false, false)?;
                self.subst_eq(g, h[0], FVarSubst::default())
            }
        }
    }
    fn intro_subst_eq_core(&mut self, g: u32, subst_lhs: bool) -> R<(FVarSubst, u32)> {
        let gt = self.goal_type(g);
        let gt = self.m.whnf(gt)?;
        let E::Pi(_, _, heq, body) = self.m.st_ref().get(gt) else { return err("not an arrow type") };
        if self.m.st_ref().has_loose_bvar(body, 0) {
            return err("not an arrow type");
        }
        let (f, args) = self.m.st_ref().app_args(heq);
        let fname = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c));
        let (alpha, a, b, ndrec) = match (fname.as_deref(), args.len()) {
            (Some("Eq"), 3) => {
                if subst_lhs { (args[0], args[2], args[1], "Eq.ndrec_symm") } else { (args[0], args[1], args[2], "Eq.ndrec") }
            }
            (Some("HEq"), 4) => {
                if !self.m.is_def_eq(args[0], args[2])? {
                    return err("heterogeneous equality isn't homogeneous");
                }
                if subst_lhs { (args[0], args[3], args[1], "HEq.homo_ndrec_symm") } else { (args[0], args[1], args[3], "HEq.homo_ndrec") }
            }
            _ => return err("not an equality"),
        };
        let E::FVar(bx) = self.m.st_ref().get(b) else { return err("equality rhs not a free variable") };
        if self.m.fdecl(bx).val.is_some() {
            return err("equality rhs is a let-declaration");
        }
        let (reverted, g2) = self.revert(g, &[bx], false)?;
        if reverted.len() != 1 {
            return err("variable has forward dependencies");
        }
        self.goal_type(g2);
        let motive = self.m.mk_lambda(&[b], body)?;
        let goal = self.m.st().beta(motive, &[a]);
        let e = self.m.new_mvar(goal, MKind::SyntheticOpaque);
        let u1 = self.m.get_level(goal)?;
        let u2 = self.m.get_level(alpha)?;
        let v = self.mk_const_app(ndrec, &[u1, u2], &[alpha, a, motive, e]);
        self.m.assign(g2, v);
        let mut subst = FVarSubst::default();
        subst.insert(bx, a);
        Ok((subst, self.mvar_id(e)))
    }

    /// Lean's `expandNatValuePattern`.
    fn expand_nat_value_pattern(&mut self, p: &Problem) -> R<Problem> {
        let mut q = p.clone();
        for a in q.alts.iter_mut() {
            if let Some(Pattern::Val(v)) = a.patterns.first() {
                let v = *v;
                if let Some(n) = self.nat_value(v)? {
                    a.patterns[0] = if n == 0 {
                        Pattern::Ctor(self.m.n("Nat.zero"), Vec::new(), Vec::new(), Vec::new())
                    } else {
                        let lit = self.mk_nat_lit(n - 1);
                        Pattern::Ctor(self.m.n("Nat.succ"), Vec::new(), Vec::new(), vec![Pattern::Val(lit)])
                    };
                }
            }
        }
        Ok(q)
    }

    /// Lean's `expandIntValuePattern`.
    fn expand_int_value_pattern(&mut self, p: &Problem) -> R<Problem> {
        let mut q = p.clone();
        for a in q.alts.iter_mut() {
            if let Some(Pattern::Val(v)) = a.patterns.first() {
                let v = *v;
                if let Some(i) = self.int_value(v)? {
                    a.patterns[0] = if i >= 0 {
                        let lit = self.mk_nat_lit(i as u64);
                        Pattern::Ctor(self.m.n("Int.ofNat"), Vec::new(), Vec::new(), vec![Pattern::Val(lit)])
                    } else {
                        let lit = self.mk_nat_lit((-(i + 1)) as u64);
                        Pattern::Ctor(self.m.n("Int.negSucc"), Vec::new(), Vec::new(), vec![Pattern::Val(lit)])
                    };
                }
            }
        }
        Ok(q)
    }

    /// Lean's `expandFinValuePattern`: `Fin.mk v h` with `h` decided.
    fn expand_fin_value_pattern(&mut self, p: &Problem) -> R<Problem> {
        let mut q = p.clone();
        for a in q.alts.iter_mut() {
            if let Some(Pattern::Val(v)) = a.patterns.first() {
                let v = *v;
                if let Some((n, k)) = self.fin_value(v)? {
                    let (ne, ke) = (self.mk_nat_lit(n), self.mk_nat_lit(k));
                    let nat = self.mk_const_app("Nat", &[], &[]);
                    let inst = self.mk_const_app("instLTNat", &[], &[]);
                    let lt = self.mk_const_app("LT.lt", &[crate::level::LevelStore::ZERO], &[nat, inst, ke, ne]);
                    let h = self.decide_proof(lt)?;
                    a.patterns[0] = Pattern::Ctor(self.m.n("Fin.mk"), Vec::new(), vec![ne], vec![Pattern::Val(ke), Pattern::Inaccessible(h)]);
                }
            }
        }
        Ok(q)
    }

    /// Lean's `expandBitVecValuePattern`: `BitVec.ofFin v`.
    fn expand_bitvec_value_pattern(&mut self, p: &Problem) -> R<Problem> {
        let mut q = p.clone();
        for a in q.alts.iter_mut() {
            if let Some(Pattern::Val(v)) = a.patterns.first() {
                let v = *v;
                if let Some((w, k)) = self.bitvec_value(v)? {
                    let n = if w >= 64 { return Ok(q) } else { 1u64 << w };
                    let fin_n = self.mk_nat_lit(n);
                    let fin = self.mk_const_app("Fin", &[], &[fin_n]);
                    let lit = self.m.st().nat_lit(k);
                    let inst = self.mk_const_app("Fin.instOfNat", &[], &[fin_n]);
                    let fv = self.mk_const_app("OfNat.ofNat", &[crate::level::LevelStore::ZERO], &[fin, lit, inst]);
                    a.patterns[0] = Pattern::Ctor(self.m.n("BitVec.ofFin"), Vec::new(), Vec::new(), vec![Pattern::Val(fv)]);
                }
            }
        }
        Ok(q)
    }

    /// `toExpr (n : Nat)`: `OfNat.ofNat Nat n (instOfNatNat n)`.
    pub(super) fn mk_nat_lit(&mut self, n: u64) -> Expr {
        let lit = self.m.st().nat_lit(n);
        let nat = self.mk_const_app("Nat", &[], &[]);
        let inst = self.mk_const_app("instOfNatNat", &[], &[lit]);
        self.mk_const_app("OfNat.ofNat", &[crate::level::LevelStore::ZERO], &[nat, lit, inst])
    }

    /// Lean's `isExFalsoTransition`.
    fn is_ex_falso_transition(&mut self, p: &Problem) -> bool {
        if !p.alts.is_empty() {
            return false;
        }
        let t = self.goal_type(p.g);
        let f = self.m.n("False");
        self.m.st_ref().const_name(t) != Some(f)
    }

    /// Lean's `hasIndependentPatterns`.
    fn has_independent_patterns(&self, p: &Problem) -> bool {
        p.alts.iter().any(|a| {
            for (&v, pat) in p.vars.iter().zip(&a.patterns) {
                match pat {
                    Pattern::Inaccessible(e) => {
                        if *e == v {
                            continue;
                        }
                        return true;
                    }
                    Pattern::Var(_) | Pattern::As(..) => return true,
                    _ => return false,
                }
            }
            false
        })
    }

    /// Lean's `processIndependentPatterns`: the first pattern after the done prefix of each alternative processed.
    fn process_independent_patterns(&mut self, p: &Problem) -> R<Problem> {
        self.goal_type(p.g);
        let mut alts = Vec::new();
        for a in &p.alts {
            let mut done = 0;
            for (&v, pat) in p.vars.iter().zip(&a.patterns) {
                match pat {
                    Pattern::Inaccessible(e) if *e == v => done += 1,
                    _ => break,
                }
            }
            if done >= a.patterns.len() {
                alts.push(a.clone());
                continue;
            }
            let v = p.vars[done];
            let rest = a.patterns[done + 1..].to_vec();
            let pat = a.patterns[done].clone();
            match pat {
                Pattern::Inaccessible(e) => {
                    let mut a = a.clone();
                    let mut ps: Vec<Pattern> = p.vars[..done + 1].iter().map(|&x| Pattern::Inaccessible(x)).collect();
                    ps.extend(rest);
                    a.patterns = ps;
                    a.cnstrs.insert(0, (v, e));
                    alts.push(a);
                }
                Pattern::Var(x) => {
                    let mut a = a.clone();
                    let mut ps: Vec<Pattern> = p.vars[..done + 1].iter().map(|&x| Pattern::Inaccessible(x)).collect();
                    ps.extend(rest);
                    a.patterns = ps;
                    let xt = self.m.fdecl(x).ty;
                    let same = self.with_existing_local_decls(&a.fvar_decls, |me| {
                        let vt = me.m.infer(v)?;
                        Ok(me.def_eq_guarded(xt, vt))
                    })?;
                    if same {
                        alts.push(self.alt_replace(&a, x, v));
                    } else {
                        let xe = self.m.st().fvar(x);
                        a.cnstrs.insert(0, (xe, v));
                        alts.push(a);
                    }
                }
                Pattern::As(x, q, h) => {
                    let mut a = a.clone();
                    let mut ps: Vec<Pattern> = p.vars[..done].iter().map(|&x| Pattern::Inaccessible(x)).collect();
                    ps.push(*q);
                    ps.extend(rest);
                    a.patterns = ps;
                    // `replaceFVarId x v` then `replaceFVarId h rfl`, at once: `h`'s type mentions `x`.
                    let r = self.mk_eq_refl(v)?;
                    let mut s = FVarSubst::default();
                    s.insert(x, v);
                    s.insert(h, r);
                    alts.push(self.alt_subst(&a, &s, &[x, h]));
                }
                _ => alts.push(a.clone()),
            }
        }
        Ok(Problem { g: p.g, vars: p.vars.clone(), alts, examples: p.examples.clone() })
    }

    /// Lean's `isFirstVarDoneTransition`.
    fn is_first_var_done(&self, p: &Problem) -> bool {
        if p.alts.is_empty() {
            return false;
        }
        let x = p.vars[0];
        p.alts.iter().all(|a| matches!(a.patterns.first(), Some(Pattern::Inaccessible(e)) if *e == x))
    }

    /// Lean's `moveToFront`.
    fn move_to_front(p: &Problem, i: usize) -> Problem {
        if i == 0 || i >= p.vars.len() {
            return p.clone();
        }
        let mut q = p.clone();
        let v = q.vars.remove(i);
        q.vars.insert(0, v);
        for a in q.alts.iter_mut() {
            let pt = a.patterns.remove(i);
            a.patterns.insert(0, pt);
        }
        q
    }

    /// Lean's `checkNextPatternTypes`, then the stuck problem reported.
    fn throw_non_supported(&mut self, p: &Problem) -> R<()> {
        self.goal_type(p.g);
        if let Some(&x) = p.vars.first() {
            for a in &p.alts {
                let Some(pat) = a.patterns.first() else { continue };
                // `withRef alt.ref`, `withExistingLocalDecls alt.fvarDecls`.
                self.with_ref(&a.reference, |me| me.with_existing_local_decls(&a.fvar_decls, |me| {
                    let e = me.pattern_expr(pat);
                    let (xt, et) = (me.m.infer(x)?, me.m.infer(e)?);
                    if !me.m.is_def_eq(xt, et)? {
                        return me.throw_msg(crate::md!["Type mismatch in pattern: Pattern", crate::meta::msg_data::MsgData::Indent(e), "\n", crate::meta::msg_data::MsgData::HasTypeButIsExpected(et, xt)]);
                    }
                    Ok(())
                }))?;
            }
        }
        self.throw_stuck_match(p)
    }

    /// Lean's `Match.process`.
    fn process(&mut self, p: Problem, st: &mut MState) -> R<()> {
        if p.vars.is_empty() {
            return self.process_leaf(&p, st);
        }
        if self.is_ex_falso_transition(&p) {
            let g = self.exfalso_goal(p.g)?;
            return self.process(Problem { g, ..p }, st);
        }
        if self.has_independent_patterns(&p) {
            let q = self.process_independent_patterns(&p)?;
            return self.process(q, st);
        }
        if self.is_first_var_done(&p) {
            let mut q = p;
            q.vars.remove(0);
            for a in q.alts.iter_mut() {
                a.patterns.remove(0);
            }
            return self.process(q, st);
        }
        // `backward.match.rowMajor`: split at the first alternative's first constructor pattern; without it, from
        // left to right.
        if self.m.opts().match_row_major {
            match p.alts.first().and_then(|a| a.patterns.iter().position(Self::pattern_refutable)) {
                Some(i) => {
                    if i > 0 {
                        return self.process(Self::move_to_front(&p, i), st);
                    }
                }
                None => {
                    if p.alts.len() > 1 {
                        let mut q = p.clone();
                        let first = q.alts[0].idx;
                        for o in &q.alts[1..] {
                            st.overlaps.entry(o.idx).or_default().push(first);
                        }
                        q.alts.truncate(1);
                        return self.process(q, st);
                    }
                }
            }
        }
        if self.is_nat_value_transition(&p)? {
            let q = self.expand_nat_value_pattern(&p)?;
            return self.process(q, st);
        }
        if self.is_int_value_transition(&p)? {
            let q = self.expand_int_value_pattern(&p)?;
            return self.process(q, st);
        }
        if self.is_value_only_transition(&p, |me, e| Ok(me.fin_value(e)?.is_some()))? {
            let q = self.expand_fin_value_pattern(&p)?;
            return self.process(q, st);
        }
        if self.is_value_only_transition(&p, |me, e| Ok(me.bitvec_value(e)?.is_some()))? {
            let q = self.expand_bitvec_value_pattern(&p)?;
            return self.process(q, st);
        }
        if !self.is_next_var(&p) {
            let q = self.process_non_variable(&p)?;
            return self.process(q, st);
        }
        if self.is_constructor_transition(&p, st)? {
            for q in self.match_process_constructor(&p)? {
                self.process(q, st)?;
            }
            return Ok(());
        }
        if p.alts.is_empty() {
            let mut q = p;
            q.vars.remove(0);
            return self.process(q, st);
        }
        if self.is_value_transition(&p) {
            for q in self.process_value(&p)? {
                self.process(q, st)?;
            }
            return Ok(());
        }
        if self.is_array_lit_transition(&p) {
            for q in self.process_array_lit(&p)? {
                self.process(q, st)?;
            }
            return Ok(());
        }
        if self.has_nat_val_pattern(&p)? {
            let q = self.expand_nat_value_pattern(&p)?;
            return self.process(q, st);
        }
        self.throw_non_supported(&p)
    }

    // The matcher definition.

    /// Lean's `withAlts`: a minor premise `h_i : (xs) → motive pats` per alternative (a thunk on `Unit` when it has
    /// no parameters), with the alternative as an `Alt`. A splitter's minor premises also take the hypotheses that
    /// the overlapping earlier alternatives do not match (`mkSplitterHyps`).
    fn with_alts(&mut self, motive: Expr, discrs: &[Expr], infos: &[DiscrInfo], lhss: &[AltLhs], is_splitter: Option<&[(u32, Vec<u32>)]>) -> R<(Vec<Alt>, Vec<Expr>, Vec<AltInfo>)> {
        let overlapping_alts: FxHashSet<usize> = is_splitter.into_iter().flatten().flat_map(|(_, js)| js.iter().map(|&j| j as usize)).collect();
        let mut alts = Vec::new();
        let mut minors = Vec::new();
        let mut alt_infos = Vec::new();
        let mut not_alts: Vec<Option<Expr>> = Vec::new();
        for (idx, lhs) in lhss.iter().enumerate() {
            let xs: Vec<Expr> = lhs.fvar_decls.iter().map(|&x| self.m.st().fvar(x)).collect();
            let (not_alt_hs, not_alt_idxs) = match is_splitter {
                Some(o) => self.mk_splitter_hyps(idx, lhs, o, &not_alts)?,
                None => (Vec::new(), Vec::new()),
            };
            // `mkMinorType`.
            let mut minor_ty = self.with_existing_local_decls(&lhs.fvar_decls, |me| {
                let saved = me.m.lctx();
                let args: Vec<Expr> = lhs.patterns.iter().map(|p| me.pattern_expr_annotated(p)).collect();
                let mut minor_ty = me.m.st().apps(motive, &args);
                let eqs = me.discr_eqs(discrs, &args, infos)?;
                minor_ty = me.m.mk_forall(&eqs, minor_ty)?;
                for &h in not_alt_hs.iter().rev() {
                    minor_ty = me.mk_arrow(h, minor_ty)?;
                }
                minor_ty = me.m.mk_forall(&xs, minor_ty)?;
                me.m.set_lctx(saved);
                Ok(minor_ty)
            })?;
            let not_alt = if overlapping_alts.contains(&idx) { Some(self.mk_not_alt(discrs, &xs, lhs)?) } else { None };
            not_alts.push(not_alt);
            let has_params = !xs.is_empty() || !not_alt_hs.is_empty() || infos.iter().any(|i| i.h_name.is_some());
            if !has_params {
                // `mkSimpleThunkType`: `(_ : Unit) → type`.
                let unit = self.mk_const_app("Unit", &[], &[]);
                let x = self.m.n("_");
                minor_ty = self.m.st().pi(x, BI::Default, unit, minor_ty);
            }
            let name = self.m.n(&format!("h_{}", idx + 1));
            let minor = self.m.push_local(name, minor_ty, None, BI::Default, false);
            let rhs = if has_params {
                self.m.st().apps(minor, &xs)
            } else {
                let u = self.mk_const_app("Unit.unit", &[], &[]);
                self.m.st().app(minor, u)
            };
            minors.push(minor);
            alt_infos.push(AltInfo { num_fields: xs.len(), num_overlaps: not_alt_hs.len(), has_unit_thunk: !has_params });
            alts.push(Alt { reference: lhs.reference.clone(), idx, rhs, fvar_decls: lhs.fvar_decls.clone(), patterns: lhs.patterns.clone(), cnstrs: Vec::new(), not_alt_idxs });
        }
        Ok((alts, minors, alt_infos))
    }

    /// Lean's `mkSplitterHyps`: for each earlier alternative overlapping alternative `idx`, its `notAlt` at this
    /// alternative's patterns, simplified by `simpH?` (dropped when it holds trivially), with that alternative's index.
    fn mk_splitter_hyps(&mut self, idx: usize, lhs: &AltLhs, overlaps: &[(u32, Vec<u32>)], not_alts: &[Option<Expr>]) -> R<(Vec<Expr>, Vec<usize>)> {
        self.with_existing_local_decls(&lhs.fvar_decls, |me| me.mk_splitter_hyps_go(idx, lhs, overlaps, not_alts))
    }

    fn mk_splitter_hyps_go(&mut self, idx: usize, lhs: &AltLhs, overlaps: &[(u32, Vec<u32>)], not_alts: &[Option<Expr>]) -> R<(Vec<Expr>, Vec<usize>)> {
        let patterns: Vec<Expr> = lhs.patterns.iter().map(|p| self.pattern_expr_annotated(p)).collect();
        let mut hs = Vec::new();
        let mut idxs = Vec::new();
        let overlapping = overlaps.iter().find(|(k, _)| *k as usize == idx).map(|(_, js)| js.clone()).unwrap_or_default();
        for j in overlapping {
            let j = j as usize;
            let Some(not_alt) = not_alts[j] else { return err("match: overlapping alternative without its notAlt") };
            let h = self.instantiate_forall(not_alt, &patterns)?;
            if let Some(h) = self.simp_h(h, patterns.len())? {
                idxs.push(j);
                hs.push(h);
            }
        }
        Ok((hs, idxs))
    }

    /// Lean's `mkNotAlt`: `∀ discrs xs, discr₁ = pat₁ → … → False` (`HEq` across types).
    fn mk_not_alt(&mut self, discrs: &[Expr], xs: &[Expr], lhs: &AltLhs) -> R<Expr> {
        self.with_existing_local_decls(&lhs.fvar_decls, |me| me.mk_not_alt_go(discrs, xs, lhs))
    }

    fn mk_not_alt_go(&mut self, discrs: &[Expr], xs: &[Expr], lhs: &AltLhs) -> R<Expr> {
        let saved = self.m.lctx();
        let fls = self.mk_const_app("False", &[], &[]);
        let mut not_alt = fls;
        for (&d, p) in discrs.iter().zip(&lhs.patterns).rev() {
            let pe = self.pattern_expr(p);
            let e = self.mk_eq_heq(d, pe)?;
            not_alt = self.mk_arrow(e, not_alt)?;
        }
        let mut bs = discrs.to_vec();
        bs.extend(xs.iter().copied());
        let r = self.m.mk_forall(&bs, not_alt);
        self.m.set_lctx(saved);
        r
    }

    /// `Pattern.toExpr (annotate := true)`: inaccessible terms marked, `x@p` as `namedPattern x p h`.
    fn pattern_expr_annotated(&mut self, p: &Pattern) -> Expr {
        match p {
            Pattern::Inaccessible(e) => {
                let k = self.m.n("_inaccessible");
                self.mk_annotation(k, *e)
            }
            Pattern::As(x, q, h) => {
                let inner = self.pattern_expr_annotated(q);
                let xe = self.m.st().fvar(*x);
                let he = self.m.st().fvar(*h);
                let t = self.m.infer(xe).unwrap_or(xe);
                let u = self.m.get_level(t).unwrap_or(crate::level::LevelStore::ZERO);
                self.mk_const_app("namedPattern", &[u], &[t, xe, inner, he])
            }
            Pattern::Ctor(c, us, ps, fs) => {
                let f = self.m.st().cnst(*c, us);
                let f = self.m.st().apps(f, ps);
                let fs: Vec<Expr> = fs.iter().map(|x| self.pattern_expr_annotated(x)).collect();
                self.m.st().apps(f, &fs)
            }
            Pattern::ArrayLit(t, xs) => {
                let xs: Vec<Expr> = xs.iter().map(|x| self.pattern_expr_annotated(x)).collect();
                self.mk_array_lit(*t, &xs)
            }
            _ => self.pattern_expr(p),
        }
    }

    /// Lean's `withEqs`: `h : discr = pattern` (`HEq` across types) for each discriminant named `h :`.
    fn discr_eqs(&mut self, lhs: &[Expr], rhs: &[Expr], infos: &[DiscrInfo]) -> R<Vec<Expr>> {
        let mut out = Vec::new();
        for (i, info) in infos.iter().enumerate() {
            if let Some(h) = info.h_name {
                let t = self.mk_eq_heq(lhs[i], rhs[i])?;
                out.push(self.m.push_local(h, t, None, BI::Default, false));
            }
        }
        Ok(out)
    }

    /// `HEq.refl a`.
    pub(super) fn mk_heq_refl(&mut self, a: Expr) -> R<Expr> {
        let t = self.m.infer(a)?;
        let u = self.m.get_level(t)?;
        Ok(self.mk_const_app("HEq.refl", &[u], &[t, a]))
    }

    /// Lean's `mkEqHEq`.
    pub(super) fn mk_eq_heq(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let (at, bt) = (self.m.infer(a)?, self.m.infer(b)?);
        let u = self.m.get_level(at)?;
        if self.m.is_def_eq(at, bt)? {
            Ok(self.mk_const_app("Eq", &[u], &[at, a, b]))
        } else {
            Ok(self.mk_const_app("HEq", &[u], &[at, a, bt, b]))
        }
    }

    /// The splitter of the matcher `m` (Lean's `getEquationsFor` when `m` has overlaps or named patterns): the
    /// matcher made again from its type with named patterns unfolded, its alternatives taking the hypotheses that the
    /// overlapping earlier ones do not match, realized as `name`.
    pub fn mk_splitter(&mut self, m: Name, name: Name) -> R<()> {
        let Some(mi) = self.m.info().matchers.get(&m).map(|m| m.to_owned()) else { return err("mk_splitter: not a matcher") };
        let Some(c) = self.m.find(m).cloned() else { return err("mk_splitter: unknown matcher") };
        let arity = (mi.num_params + 1 + mi.num_discrs) as usize + mi.alt_num_params.len();
        let saved = self.m.lctx();
        let r = (|| {
            let mut t = c.ty;
            let mut xs = Vec::new();
            for _ in 0..arity {
                t = self.whnf_forall_pub(t)?;
                let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { return err("mk_splitter: unexpected matcher type") };
                let x = self.m.push_local(n, d, None, bi, false);
                xs.push(x);
                t = self.m.st().instantiate1(b, x);
            }
            let us: Vec<Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let f = self.m.st().cnst(m, &us);
            let app = self.m.st().apps(f, &xs);
            let Some(app) = self.match_matcher_app(app, false) else { return err("mk_splitter: not a matcher application") };
            let mut input = self.mk_matcher_input_in_context(&app, true)?;
            input.name = name;
            input.is_splitter = Some(mi.overlaps.clone());
            self.mk_matcher(input)?;
            self.register_splitter(m)?;
            Ok(())
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `getMkMatcherInputInContext`: the input that makes the matcher of `app` again, its alternatives'
    /// patterns read off their types (named patterns unfolded when `unfold_named`).
    pub(in crate::elab) fn mk_matcher_input_in_context(&mut self, app: &super::predef::MatcherApp, unfold_named: bool) -> R<MkMatcherInput> {
        let Some(mi) = self.m.info().matchers.get(&app.matcher_name).map(|m| m.to_owned()) else {
            return err(format!("Could not find a matcher named `{}`", self.m.st_ref().names.display(app.matcher_name)));
        };
        let Some((lparams, ty)) = self.m.find(app.matcher_name).map(|c| (c.lparams.clone(), c.ty)) else { return err("unknown matcher") };
        let mt = self.m.st().instantiate_lparams(ty, &lparams, &app.matcher_levels);
        let mut pm = app.params.clone();
        pm.push(app.motive);
        let mt = self.instantiate_forall(mt, &pm)?;
        let u = match mi.uelim_pos {
            Some(i) => self.m.st().lv.param(lparams[i as usize]),
            None => crate::level::LevelStore::ZERO,
        };
        let saved = self.m.lctx();
        let r = (|| {
            let mut t = mt;
            let mut ds = Vec::new();
            for _ in 0..mi.num_discrs {
                t = self.whnf_forall_pub(t)?;
                let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { return err("matcher: unexpected type") };
                let x = self.m.push_local(n, d, None, bi, false);
                ds.push(x);
                t = self.m.st().instantiate1(b, x);
            }
            let punit = self.mk_const_app("PUnit", &[u], &[]);
            let match_type = self.m.mk_forall(&ds, punit)?;
            self.m.set_lctx(saved);
            let mut t = self.instantiate_forall(mt, &app.discrs)?;
            let mut lhss = Vec::new();
            for _ in 0..app.alts.len() {
                t = self.whnf_forall_pub(t)?;
                let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { return err("matcher: unexpected type") };
                let a = self.m.push_local(n, d, None, bi, false);
                let ty = if unfold_named { self.unfold_named_pattern(d) } else { d };
                let saved2 = self.m.lctx();
                let (xs, body) = self.m.forall_telescope(ty);
                let mut fvar_decls = Vec::new();
                for &x in &xs {
                    let xi = self.m.fvar_id(x);
                    if self.depends_on(body, xi) {
                        fvar_decls.push(xi);
                    }
                }
                let (_, args) = self.m.st_ref().app_args(body);
                let mut patterns = Vec::new();
                for arg in args.to_vec() {
                    patterns.push(self.to_pattern(arg)?);
                }
                self.m.set_lctx(saved2);
                lhss.push(AltLhs { reference: Syntax::missing(), fvar_decls, patterns });
                t = self.m.st().instantiate1(b, a);
            }
            Ok(MkMatcherInput {
                name: app.matcher_name,
                match_type,
                discr_infos: mi.discr_hnames.iter().map(|&h_name| DiscrInfo { h_name }).collect(),
                lhss,
                is_splitter: None,
            })
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `Match.toPattern`.
    fn to_pattern(&mut self, e: Expr) -> R<Pattern> {
        let inacc = self.m.n("_inaccessible");
        if let Some(t) = self.annotation(inacc, e) {
            return Ok(Pattern::Inaccessible(t));
        }
        if let Some((ty, literals)) = self.array_lit(e) {
            let mut patterns = Vec::new();
            for literal in literals {
                patterns.push(self.to_pattern(literal)?);
            }
            return Ok(Pattern::ArrayLit(ty, patterns));
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let args = args.to_vec();
        let fname = self.m.st_ref().const_name(f);
        if fname == Some(self.m.n("namedPattern")) && args.len() == 4 {
            let p = self.to_pattern(args[2])?;
            return match (self.m.st_ref().get(args[1]), self.m.st_ref().get(args[3])) {
                (E::FVar(x), E::FVar(h)) => Ok(Pattern::As(x, Box::new(p), h)),
                _ => err("Unexpected occurrence of auxiliary declaration 'namedPattern'"),
            };
        }
        if self.is_match_value(e)? {
            return Ok(Pattern::Val(self.norm_lit_value(e)?));
        }
        if let E::FVar(x) = self.m.st_ref().get(e) {
            return Ok(Pattern::Var(x));
        }
        let e2 = self.m.whnf(e)?;
        if e2 != e {
            return self.to_pattern(e2);
        }
        if let E::Const(c, us) = self.m.st_ref().get(f)
            && let Some(Kind::Ctor { nparams, nfields, .. }) = self.m.const_kind(c).cloned()
            && args.len() == (nparams + nfields) as usize
        {
            let us = self.m.st_ref().lv.list_get(us).to_vec();
            let (ps, fs) = args.split_at(nparams as usize);
            let mut fields = Vec::new();
            for &x in fs {
                fields.push(self.to_pattern(x)?);
            }
            return Ok(Pattern::Ctor(c, us, ps.to_vec(), fields));
        }
        self.throw_msg(crate::md!["Unexpected pattern", crate::meta::msg_data::MsgData::Indent(e)])
    }

    /// Lean's `Expr.listLit?`: the elements of `[a, b, …]` (`List.cons`/`List.nil` applications).
    /// Lean's `Match.mkMatcher`.
    pub(super) fn mk_matcher(&mut self, input: MkMatcherInput) -> R<MatcherResult> {
        let saved = self.m.lctx();
        let r = self.mk_matcher_core(input);
        self.m.set_lctx(saved);
        r
    }

    fn mk_matcher_core(&mut self, input: MkMatcherInput) -> R<MatcherResult> {
        self.with_clean_lctx_for(&input);
        let num_discrs = input.discr_infos.len();
        let mut t = input.match_type;
        let mut discrs = Vec::new();
        for _ in 0..num_discrs {
            t = self.whnf_forall_pub(t)?;
            let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { return err("match: unexpected match type") };
            let x = self.m.push_local(n, d, None, bi, false);
            discrs.push(x);
            t = self.m.st().instantiate1(b, x);
        }
        let body = t;
        let u_elim = self.m.get_level(body)?;
        let u_elim_gen = if self.m.st_ref().lv.is_zero(u_elim) { crate::level::LevelStore::ZERO } else { self.m.new_lmvar() };
        let sort = self.m.st().sort(u_elim_gen);
        let motive_ty = self.m.mk_forall(&discrs, sort)?;
        let mn = self.m.n("motive");
        let motive = self.m.push_local(mn, motive_ty, None, BI::Default, false);
        let has_eqs = input.discr_infos.iter().any(|i| i.h_name.is_some());
        // With `h :` discriminants the goal is over fresh copies `discrs'` of the discriminants, under equations
        // `h : discr = discr'`, and the body is applied to the discriminants and reflexivity proofs.
        let (vars, mvar_ty, eq_mask) = if has_eqs {
            let mut t2 = input.match_type;
            let mut ds2 = Vec::new();
            for _ in 0..num_discrs {
                t2 = self.whnf_forall_pub(t2)?;
                let E::Pi(n, bi, d, b) = self.m.st_ref().get(t2) else { return err("match: unexpected match type") };
                let x = self.m.push_local(n, d, None, bi, false);
                ds2.push(x);
                t2 = self.m.st().instantiate1(b, x);
            }
            let saved = self.m.lctx();
            let eqs = self.discr_eqs(&discrs, &ds2, &input.discr_infos)?;
            let mut mask = Vec::new();
            for &h in &eqs {
                let t = self.m.infer(h)?;
                let (f, _) = self.m.st_ref().app_args(t);
                mask.push(self.m.st_ref().const_name(f) == Some(self.m.n("Eq")));
            }
            let body = self.m.st().apps(motive, &ds2);
            let mt = self.m.mk_forall(&eqs, body)?;
            self.m.set_lctx(saved);
            (ds2, mt, mask)
        } else {
            (discrs.clone(), self.m.st().apps(motive, &discrs), Vec::new())
        };
        let (alts, minors, alt_infos) = self.with_alts(motive, &discrs, &input.discr_infos, &input.lhss, input.is_splitter.as_deref())?;
        let mv = self.m.new_mvar(mvar_ty, MKind::Natural);
        let examples = vars
            .iter()
            .map(|&d| match self.m.st_ref().get(d) {
                E::FVar(x) => Example::Var(x),
                _ => Example::Underscore,
            })
            .collect();
        let mut st = MState::default();
        let matcher_lctx = self.m.lctx();
        self.process(Problem { g: self.mvar_id(mv), vars: vars.clone(), alts, examples }, &mut st)?;
        // Branch refinement may remove captured locals; the matcher closes in its original context.
        self.m.set_lctx(matcher_lctx);
        let mut body = mv;
        if has_eqs {
            body = self.m.mk_lambda(&vars, mv)?;
            let mut rfls = Vec::new();
            let mut k = 0;
            for (d, info) in discrs.iter().zip(&input.discr_infos) {
                if info.h_name.is_some() {
                    rfls.push(if eq_mask[k] { self.mk_eq_refl(*d)? } else { self.mk_heq_refl(*d)? });
                    k += 1;
                }
            }
            body = self.m.st().apps(body, &discrs);
            body = self.m.st().apps(body, &rfls);
        }
        let mut args = vec![motive];
        args.extend(discrs.iter().copied());
        args.extend(minors.iter().copied());
        let result_ty = self.m.st().apps(motive, &discrs);
        let ty = self.m.mk_forall(&args, result_ty)?;
        let val = self.m.mk_lambda(&args, body)?;
        let splitter = input.is_splitter.is_some();
        let (matcher, added) = self.mk_matcher_aux_definition(input.name, ty, val, splitter)?;
        let (mf, margs) = self.m.st_ref().app_args(matcher);
        let num_params = margs.len();
        let E::Const(mname, mlevels) = self.m.st_ref().get(mf) else { unreachable!() };
        let mlevels: Vec<Level> = self.m.st_ref().lv.list_get(mlevels).to_vec();
        let u_elim_gen = self.m.instantiate_level(u_elim_gen);
        let uelim_pos = if self.m.st_ref().lv.is_zero(u_elim_gen) {
            None
        } else {
            match mlevels.iter().position(|&l| l == u_elim_gen) {
                Some(p) => Some(p as u32),
                None => {
                    let ls: Vec<String> = mlevels.iter().map(|&l| format!("{:?}", self.m.st_ref().lv.get(l))).collect();
                    return err(format!("Dependent match elimination failed: Universe level not found {:?} in {:?}", self.m.st_ref().lv.get(u_elim_gen), ls));
                }
            }
        };
        let (s1, s2) = (self.m.st().sort(u_elim_gen), self.m.st().sort(u_elim));
        self.m.is_def_eq(s1, s2)?;
        let mut pending = None;
        if added && !splitter {
            let mi = crate::info::MatcherInfo {
                num_params: num_params as u32,
                num_discrs: num_discrs as u32,
                // `MatcherInfo.altNumParams`: fields, overlap hypotheses, the unit thunk and the discriminant equations.
                alt_num_params: {
                    let num_discr_eqs = input.discr_infos.iter().filter(|i| i.h_name.is_some()).count();
                    alt_infos.iter().map(|a| (a.num_fields + a.num_overlaps + a.has_unit_thunk as usize + num_discr_eqs) as u32).collect()
                },
                alt_infos: (alt_infos.iter())
                    .map(|a| crate::info::AltInfo {
                        num_fields: a.num_fields as u32,
                        num_overlaps: a.num_overlaps as u32,
                        has_unit_thunk: a.has_unit_thunk,
                    })
                    .collect(),
                uelim_pos,
                discr_hnames: input.discr_infos.iter().map(|i| i.h_name).collect(),
                overlaps: {
                    let mut o: Vec<(u32, Vec<u32>)> = (st.overlaps.iter())
                        .map(|(&i, js)| {
                            let mut js: Vec<u32> = js.iter().map(|&j| j as u32).collect();
                            js.sort_unstable();
                            js.dedup();
                            (i as u32, js)
                        })
                        .collect();
                    o.sort_unstable();
                    o
                },
            };
            let _ = mname;
            pending = Some(mi);
        }
        let counter_examples = st.counter_examples;
        let unused_alts = (0..input.lhss.len()).filter(|i| !st.used.contains(i)).collect();
        Ok(MatcherResult { matcher, counter_examples, unused_alts, pending })
    }

    /// `MatcherResult.addMatcher`: the new matcher `mk_matcher` prepared, added with its info. Lean's `match`
    /// elaborators add it after reporting the match's errors (`reportMatcherResultErrors`), so its `addDecl` sees them.
    pub(super) fn add_matcher(&mut self, res: &mut MatcherResult) -> R<()> {
        match res.pending.take() {
            Some(mi) => self.register_matcher(mi),
            None => Ok(()),
        }
    }

    /// Lean's `withCleanLCtxFor`: the context reduced to the variables the match type and the alternatives depend
    /// on (with their dependencies).
    fn with_clean_lctx_for(&mut self, input: &MkMatcherInput) {
        let mut needed: Vec<u32> = Vec::new();
        let mut es = vec![input.match_type];
        for lhs in &input.lhss {
            for &x in &lhs.fvar_decls {
                es.push(self.m.fdecl(x).ty);
            }
            for p in &lhs.patterns {
                es.push(self.pattern_expr(p));
            }
        }
        for e in es {
            let e = self.m.instantiate_mvars(e);
            for x in self.fvars_of(e) {
                if !needed.contains(&x) {
                    needed.push(x);
                }
            }
        }
        let lctx = self.m.lctx();
        let all = self.m.ctx_fvars(lctx);
        // `addDependencies`: the variables the needed ones' declarations mention, transitively.
        let mut changed = true;
        while changed {
            changed = false;
            for &y in all.iter().rev() {
                if !needed.contains(&y) {
                    continue;
                }
                let d = self.m.fdecl(y).clone();
                let t = self.m.instantiate_mvars(d.ty);
                let mut deps = self.fvars_of(t);
                if let Some(v) = d.val {
                    let v = self.m.instantiate_mvars(v);
                    deps.extend(self.fvars_of(v));
                }
                for z in deps {
                    if !needed.contains(&z) {
                        needed.push(z);
                        changed = true;
                    }
                }
            }
        }
        let drop: Vec<u32> = all.iter().copied().filter(|x| !needed.contains(x)).collect();
        let c = self.m.ctx_erase(lctx, &drop);
        self.m.set_lctx(c);
    }

    /// Lean's `mkMatcherAuxDefinition`: the matcher closed over its variables and universes, reusing an identical one
    /// the module made (never for a splitter), else prepared for adding; whether it is new.
    fn mk_matcher_aux_definition(&mut self, name: Name, ty: Expr, value: Expr, splitter: bool) -> R<(Expr, bool)> {
        let c = self.mk_value_type_closure(ty, value, false)?;
        let mk = |me: &mut Self, n: Name| {
            let f = me.m.st().cnst(n, &c.level_args);
            me.m.st().apps(f, &c.expr_args)
        };
        for e in [c.ty, c.value] {
            if self.m.st_ref().has_fvar(e) || self.m.st_ref().ex.has_any_mvar(e) {
                return self.throw_msg(crate::md!["match: the matcher is not closed: ", e]);
            }
        }
        let private = self.m.st_ref().names.is_private(name);
        let compile = self.m.opts().bootstrap_gen_matcher_code;
        // A matcher taken up from the host (`ModuleMatcherKind::Replay`) has the value the host's export gives it,
        // which carries no metadata: such a one is compared with this value without its metadata.
        let bare = self.m.st().strip_mdata_if(c.value, &|_, _| true);
        if !splitter && let Some(n) = self.find_module_matcher(c.value, bare, self.module_file && private, compile) {
            return Ok((mk(self, n), false));
        }
        let exporting = self.replace_exporting(false);
        let unsafe_ = self.mentions_unsafe(c.ty) || self.mentions_unsafe(c.value);
        self.set_exporting(exporting);
        let d = super::decl::AuxDecl { name, lparams: c.level_params.clone(), ty: c.ty, value: c.value, kind: super::decl::AuxKind::Def(crate::env::Hints::Abbrev), exported: self.aux_export(name, super::decl::AuxKind::Def(crate::env::Hints::Abbrev)), unsafe_, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone };
        let red = (!private).then_some(crate::info::Red::InstanceReducible);
        self.pending_matcher = Some((d, red));
        // `mkMatcherAuxDefinition`'s (and the splitter's) `setInlineAttribute`.
        if compile {
            self.set_inline(name, 0);
        }
        Ok((mk(self, name), true))
    }

    /// Realizes the splitter `mk_matcher_aux_definition` prepared, without matcher info (Lean's `addMatcher` for a
    /// splitter).
    fn register_splitter(&mut self, for_const: Name) -> R<()> {
        let Some((d, red)) = self.pending_matcher.take() else { return err("match: no splitter to add") };
        self.add_realized_const(for_const, crate::env::Const { name: d.name, lparams: d.lparams, ty: d.ty, kind: Kind::Def { value: d.value, hints: crate::env::Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: d.unsafe_ })?;
        if let Some(r) = red {
            let red_before = self.m.info().red.version();
            let prev = self.m.info_mut().red.insert(d.name, r);
            self.m.note_aux_reducibility(d.name, red_before);
            self.note_aux_registration(super::decl::AuxRestore::Red(d.name, prev));
        }
        // `addMatcher`'s `enableRealizationsForConst`, a splitter's too.
        self.enable_realizations(d.name);
        if self.m.opts().bootstrap_gen_matcher_code {
            self.queue_realization_compile(vec![d.name], super::CompileErrors::Report, for_const);
        }
        Ok(())
    }

    /// Adds the matcher `mk_matcher_aux_definition` prepared, with its info.
    fn register_matcher(&mut self, mi: crate::info::MatcherInfo) -> R<()> {
        let Some((d, red)) = self.pending_matcher.take() else { return err("match: no matcher to add") };
        let (kind, name) = (d.kind, d.name);
        // Keep the closed value before declaration export strips metadata from it.
        let value = self.m.st().persist(d.value).expect("the persistent segment is full");
        let compile = self.m.opts().bootstrap_gen_matcher_code;
        self.module_matchers.push(ModuleMatcher { name, kind: ModuleMatcherKind::Matcher(value, compile) });
        self.add_aux_decl(d, Some(mi), red)?;
        self.fork_on_add(kind, true);
        // `addMatcher`'s `enableRealizationsForConst`.
        self.enable_realizations(name);
        if self.m.opts().bootstrap_gen_matcher_code {
            self.compile_later(&[name]);
        }
        Ok(())
    }

    /// Lean's `matcherExt` lookup first tries the current privacy, then public matchers in a private context.
    fn find_module_matcher(&self, value: Expr, bare: Expr, private: bool, compile: bool) -> Option<Name> {
        let mut public_match = None;
        let (skip_lo, skip_hi) = self.realization_matcher_skip;
        for (idx, entry) in self.module_matchers.iter().enumerate().rev() {
            if idx >= skip_lo && idx < skip_hi { continue; }
            // A matcher of an environment Lean code went back from is not the caller's (`Meta::branch_hides`).
            if !self.m.info().matchers.contains_key(&entry.name) || self.m.branch_hides(entry.name) {
                continue;
            }
            let is_private = self.module_file && self.m.st_ref().names.is_private(entry.name);
            if is_private && !private {
                continue;
            }
            let (cached, compiled) = match entry.kind {
                ModuleMatcherKind::Matcher(value, compile) => (value, compile),
                ModuleMatcherKind::SparseCasesOn { .. } => continue,
                ModuleMatcherKind::Replay => {
                    let Some(body) = self.m.find(entry.name).and_then(|c| self.m.const_value(c)) else { continue };
                    if self.alpha_eq(body, bare) {
                        if is_private == private {
                            return Some(entry.name);
                        }
                        public_match.get_or_insert(entry.name);
                    }
                    continue;
                }
            };
            if compiled == compile && self.alpha_eq(cached, value) {
                if is_private == private {
                    return Some(entry.name);
                }
                public_match.get_or_insert(entry.name);
            }
        }
        public_match
    }

    /// Lean's `Expr.eqv`: equality up to binder names and binder annotations.
    pub(super) fn alpha_eq(&self, a: Expr, b: Expr) -> bool {
        self.m.st_ref().expr_eqv(a, b)
    }

    /// Lean's `LocalContext.any (·.isLet)`. Only inspect the declaration, leaving lazy values suspended.
    fn closure_has_let_decls(&self) -> bool {
        let mut ctx = self.m.lctx();
        while let Some((prev, x)) = self.m.ctx_tail(ctx) {
            let d = self.m.fdecl(x);
            if d.val.is_some() && !d.nondep {
                return true;
            }
            ctx = prev;
        }
        false
    }

    /// Lean's `Closure.mkValueTypeClosure`: `type` and `value` abstracted over the variables and metavariables they
    /// mention, with universe parameters `u_1, …` for their levels in order of occurrence; with `zeta_delta`, `let`
    /// variables replaced by their values.
    pub(super) fn mk_value_type_closure(&mut self, ty: Expr, value: Expr, zeta_delta: bool) -> R<Closure> {
        let check_lets = !zeta_delta && self.closure_has_let_decls();
        let mut cl = ClosureState { zeta_delta, check_lets, ..ClosureState::default() };
        let ty = self.m.instantiate_mvars(ty);
        let value = self.m.instantiate_mvars(value);
        // Without `zeta_delta`, under `withTrackingZetaDelta`: a `let` variable the type checks unfold stays a `let`.
        let tracking = (!zeta_delta).then(|| self.m.enter_zeta_tracking());
        let r = (|| {
            let ty2 = self.closure_expr(&mut cl, ty)?;
            let value2 = self.closure_expr(&mut cl, value)?;
            self.closure_process(&mut cl)?;
            Ok((ty2, value2))
        })();
        if let Some(t) = tracking {
            self.m.exit_zeta_tracking(t);
        }
        let (ty2, value2) = r?;
        let mut decls: Vec<ClosureDecl> = cl.new_decls.iter().rev().cloned().collect();
        let mut args: Vec<Expr> = cl.fvar_args.iter().rev().copied().collect();
        if !cl.mvar_decls.is_empty() {
            decls.extend(cl.mvar_decls.iter().cloned());
            args.extend(cl.mvar_args.iter().copied());
            (decls, args) = self.closure_sort_decls(decls, args)?;
        }
        let lets: Vec<ClosureDecl> = cl.let_decls.iter().rev().cloned().collect();
        let ty = self.closure_binding(false, &decls, &lets, ty2);
        let value = self.closure_binding(true, &decls, &lets, value2);
        Ok(Closure { level_params: cl.level_params, level_args: cl.level_args, ty, value, expr_args: args })
    }

    fn closure_level(&mut self, cl: &mut ClosureState, u: Level) -> Level {
        if !self.m.st_ref().lv.has_mvar(u) && !self.m.st_ref().lv.has_param(u) {
            return u;
        }
        // A parameter may occur in both the declaration arena and the persistent segment.
        let node = self.m.st_ref().lv.get(u);
        if let Some(&v) = cl.visited_level.get(&node) {
            return v;
        }
        let v = match node {
            LNode::Succ(a) => {
                let a = self.closure_level(cl, a);
                self.m.st().lv.succ(a)
            }
            LNode::Max(a, b) => {
                let (a, b) = (self.closure_level(cl, a), self.closure_level(cl, b));
                self.m.st().lv.max(a, b)
            }
            LNode::IMax(a, b) => {
                let (a, b) = (self.closure_level(cl, a), self.closure_level(cl, b));
                self.m.st().lv.imax(a, b)
            }
            LNode::Param(_) | LNode::MVar(_) => {
                let p = self.m.n(&format!("u_{}", cl.next_level));
                cl.next_level += 1;
                cl.level_params.push(p);
                cl.level_args.push(u);
                self.m.st().lv.param(p)
            }
            _ => u,
        };
        cl.visited_level.insert(node, v);
        v
    }

    fn closure_expr(&mut self, cl: &mut ClosureState, e: Expr) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        // `Closure.preprocess` checks for unfoldings only when a local let could require its value for typing.
        if cl.check_lets {
            self.m.check(e)?;
        }
        self.closure_visit(cl, e)
    }

    fn closure_visit(&mut self, cl: &mut ClosureState, e: Expr) -> R<Expr> {
        let st = self.m.st_ref();
        if !st.has_fvar(e) && !st.ex.has_any_mvar(e) && !st.ex.has_lparam(e) {
            return Ok(e);
        }
        // Lean visits free variables by FVarId and reads their declaration from the
        // closure's telescope. The type and proof may come from different goal versions.
        let e = match st.get(e) {
            E::FVar(x) if !st.fvar_alias.is_empty() => {
                let local = self.m.local_fvar(self.m.lctx(), x).unwrap_or(x);
                self.m.st().fvar(local)
            }
            _ => e,
        };
        if let Some(&r) = cl.visited.get(&e) {
            return Ok(r);
        }
        let r = match self.m.st_ref().get(e) {
            E::Proj(s, i, x) => {
                let x = self.closure_visit(cl, x)?;
                self.m.st().mk(E::Proj(s, i, x))
            }
            E::Pi(n, bi, d, b) => {
                let (d, b) = (self.closure_visit(cl, d)?, self.closure_visit(cl, b)?);
                self.m.st().pi(n, bi, d, b)
            }
            E::Lam(n, bi, d, b) => {
                let (d, b) = (self.closure_visit(cl, d)?, self.closure_visit(cl, b)?);
                self.m.st().lam(n, bi, d, b)
            }
            E::Let(n, t, v, b, nd) => {
                let (t, v, b) = (self.closure_visit(cl, t)?, self.closure_visit(cl, v)?, self.closure_visit(cl, b)?);
                self.m.st().mk(E::Let(n, t, v, b, nd))
            }
            E::App(f, a) => {
                let (f, a) = (self.closure_visit(cl, f)?, self.closure_visit(cl, a)?);
                self.m.st().app(f, a)
            }
            E::MData(kv, x) => {
                let x = self.closure_visit(cl, x)?;
                self.m.st().mk(E::MData(kv, x))
            }
            E::Sort(u) => {
                let u = self.closure_level(cl, u);
                self.m.st().sort(u)
            }
            E::Const(c, us) => {
                let us: Vec<Level> = self.m.st_ref().lv.list_get(us).to_vec();
                let us: Vec<Level> = us.into_iter().map(|u| self.closure_level(cl, u)).collect();
                self.m.st().cnst(c, &us)
            }
            E::MVar(m) => {
                let mt = self.m.mdecl(m).ty;
                let mt = self.closure_expr(cl, mt)?;
                let n = self.m.n(&format!("_x_{}", cl.next_expr));
                cl.next_expr += 1;
                let saved = self.m.lctx();
                self.m.set_lctx(crate::meta::Ctx(0));
                let x = self.m.push_local(n, mt, None, BI::Default, false);
                self.m.set_lctx(saved);
                let E::FVar(id) = self.m.st_ref().get(x) else { unreachable!() };
                cl.mvar_decls.push(ClosureDecl { id, name: n, ty: mt, val: None, bi: BI::Default });
                // A delayed-assigned metavariable is applied to its delayed variables, as such a metavariable must be:
                // the argument is its eta expansion over them.
                let arg = match self.m.delayed(m).map(|d| d.fvars.len()) {
                    Some(k) if k > 0 => {
                        let saved = self.m.lctx();
                        let ty = self.m.mdecl(m).ty;
                        let xs = self.forall_bounded_locals(ty, k)?;
                        let app = self.m.st().apps(e, &xs);
                        let r = self.m.mk_lambda(&xs, app);
                        self.m.set_lctx(saved);
                        r?
                    }
                    _ => e,
                };
                cl.mvar_args.push(arg);
                x
            }
            // Lean's `getValue?`: a non-dependent `let` (`have`) is abstracted like a hypothesis.
            E::FVar(x) if cl.zeta_delta && self.m.fdecl(x).val.is_some() && !self.m.fdecl(x).nondep => {
                let v = self.m.fdecl(x).val.unwrap();
                self.closure_expr(cl, v)?
            }
            E::FVar(x) => {
                let d = self.m.fdecl(x).clone();
                let saved = self.m.lctx();
                let name = self.m.local_name(saved, x);
                let bi = self.m.local_bi(saved, x);
                self.m.set_lctx(crate::meta::Ctx(0));
                let y = self.m.push_local(name, d.ty, None, bi, false);
                self.m.set_lctx(saved);
                let E::FVar(yid) = self.m.st_ref().get(y) else { unreachable!() };
                cl.to_process.push((x, yid));
                y
            }
            _ => e,
        };
        cl.visited.insert(e, r);
        Ok(r)
    }

    /// Lean's `Closure.process`: the variables met, the latest in the context first, abstracted with the variables
    /// their types mention.
    fn closure_process(&mut self, cl: &mut ClosureState) -> R<()> {
        let lctx = self.m.lctx();
        let order = self.dependency_order(self.m.ctx_fvars(lctx));
        if let Some(&(x, _)) = cl.to_process.iter().find(|(x, _)| !order.contains(x)) {
            let xe = self.m.st().fvar(x);
            return self.throw_msg(crate::md!["match: the matcher mentions a variable outside its context: ", xe]);
        }
        let pos = |x: u32| order.iter().position(|&y| y == x).unwrap_or(0);
        // `pickNextToProcess?`: the element of largest context index.
        while let Some(mut elem) = cl.to_process.pop() {
            for i in 0..cl.to_process.len() {
                let e2 = cl.to_process[i];
                if pos(elem.0) < pos(e2.0) {
                    cl.to_process[i] = elem;
                    elem = e2;
                }
            }
            let (x, y) = elem;
            let d = self.m.fdecl(x).clone();
            let name = self.m.local_name(self.m.lctx(), x);
            // A dependent `let` variable (one the type checks unfolded) stays a `let`, its value replacing it in the
            // declarations collected so far; any other is abstracted like a hypothesis.
            if let Some(v) = d.val
                && !d.nondep
                && self.m.zeta_tracked_contains(x)
            {
                let ty = self.closure_expr(cl, d.ty)?;
                let val = self.closure_expr(cl, v)?;
                cl.let_decls.push(ClosureDecl { id: y, name, ty, val: Some(val), bi: BI::Default });
                for nd in cl.new_decls.iter_mut() {
                    let a = self.m.st().abstract_fvars(nd.ty, &[y]);
                    nd.ty = self.m.st().instantiate1(a, val);
                }
                continue;
            }
            let ty = self.closure_expr(cl, d.ty)?;
            let bi = if d.val.is_some() { BI::Default } else { self.m.local_bi(self.m.lctx(), x) };
            cl.new_decls.push(ClosureDecl { id: y, name, ty, val: None, bi });
            cl.fvar_args.push(self.m.st().fvar(x));
        }
        Ok(())
    }

    /// The variables of a context, each after the variables its type and value mention once metavariables are
    /// instantiated: the context order (Lean's `LocalDecl.index`) where it respects dependencies, as when variables
    /// the header elaboration made from metavariables were added after the variables that use them.
    fn dependency_order(&mut self, xs: Vec<u32>) -> Vec<u32> {
        let mut pos = FxHashMap::with_capacity_and_hasher(xs.len(), Default::default());
        for (i, &x) in xs.iter().enumerate() {
            pos.entry(x).or_insert(i);
        }
        let mut out: Vec<u32> = Vec::with_capacity(xs.len());
        let mut done = rustc_hash::FxHashSet::with_capacity_and_hasher(xs.len(), Default::default());
        let mut visiting = rustc_hash::FxHashSet::with_capacity_and_hasher(xs.len(), Default::default());
        fn visit<C: Core>(
            me: &mut Elab<C>,
            x: u32,
            pos: &FxHashMap<u32, usize>,
            out: &mut Vec<u32>,
            done: &mut rustc_hash::FxHashSet<u32>,
            visiting: &mut rustc_hash::FxHashSet<u32>,
        ) {
            if done.contains(&x) || !visiting.insert(x) {
                return;
            }
            let d = me.m.fdecl(x).clone();
            let t = me.m.instantiate_mvars(d.ty);
            let mut deps = me.fvars_of(t);
            if let Some(v) = d.val {
                let v = me.m.instantiate_mvars(v);
                deps.extend(me.fvars_of(v));
            }
            deps.retain(|y| pos.contains_key(y));
            deps.sort_unstable_by_key(|y| pos[y]);
            deps.dedup();
            for y in deps {
                visit(me, y, pos, out, done, visiting);
            }
            done.insert(x);
            out.push(x);
        }
        for &x in &xs {
            visit(self, x, &pos, &mut out, &mut done, &mut visiting);
        }
        out
    }

    /// `Closure.mkBinding`: the declarations abstracted around `b`.
    /// Lean's `Closure.sortDecls`: the variables abstracted for metavariables, which follow those abstracted for free
    /// variables, inserted where their dependencies require, each variable after the variables its type mentions (in
    /// the order they occur).
    fn closure_sort_decls(&mut self, decls: Vec<ClosureDecl>, args: Vec<Expr>) -> R<(Vec<ClosureDecl>, Vec<Expr>)> {
        let index: FxHashMap<u32, usize> = decls.iter().enumerate().map(|(i, d)| (d.id, i)).collect();
        let mut temp = rustc_hash::FxHashSet::default();
        let mut done = rustc_hash::FxHashSet::default();
        let mut order = Vec::with_capacity(decls.len());
        for d in &decls {
            self.closure_sort_visit(d.id, &decls, &index, &mut temp, &mut done, &mut order)?;
        }
        let sorted_args = order.iter().map(|&i| args[i]).collect();
        let sorted = order.iter().map(|&i| decls[i].clone()).collect();
        Ok((sorted, sorted_args))
    }

    fn closure_sort_visit(&mut self, id: u32, decls: &[ClosureDecl], index: &FxHashMap<u32, usize>, temp: &mut rustc_hash::FxHashSet<u32>,
        done: &mut rustc_hash::FxHashSet<u32>, order: &mut Vec<usize>) -> R<()> {
        let Some(&i) = index.get(&id) else { return Ok(()) };
        if done.contains(&id) {
            return Ok(());
        }
        if !temp.insert(id) {
            return crate::meta::err("cycle detected in sorting abstracted variables");
        }
        let mut fvars = Vec::new();
        self.preorder_fvars(decls[i].ty, &mut rustc_hash::FxHashSet::default(), &mut fvars);
        for x in fvars {
            self.closure_sort_visit(x, decls, index, temp, done, order)?;
        }
        order.push(i);
        done.insert(id);
        Ok(())
    }

    /// The free variables of `e` in the order of `Expr.forEach'`: each subterm once, a node before its children,
    /// left to right.
    fn preorder_fvars(&self, e: Expr, seen: &mut rustc_hash::FxHashSet<Expr>, out: &mut Vec<u32>) {
        if !self.m.st_ref().has_fvar(e) || !seen.insert(e) {
            return;
        }
        match self.m.st_ref().get(e) {
            E::FVar(x) => out.push(x),
            E::App(f, a) => { self.preorder_fvars(f, seen, out); self.preorder_fvars(a, seen, out); }
            E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => { self.preorder_fvars(d, seen, out); self.preorder_fvars(b, seen, out); }
            E::Let(_, t, v, b, _) => { self.preorder_fvars(t, seen, out); self.preorder_fvars(v, seen, out); self.preorder_fvars(b, seen, out); }
            E::MData(_, x) | E::Proj(_, _, x) => self.preorder_fvars(x, seen, out),
            _ => {}
        }
    }

    fn closure_binding(&mut self, lambda: bool, decls: &[ClosureDecl], lets: &[ClosureDecl], b: Expr) -> Expr {
        let all: Vec<&ClosureDecl> = decls.iter().chain(lets.iter()).collect();
        let ids: Vec<u32> = all.iter().map(|d| d.id).collect();
        let mut r = self.m.st().abstract_fvars(b, &ids);
        for i in (0..all.len()).rev() {
            let d = all[i];
            let ty = self.m.st().abstract_fvars(d.ty, &ids[..i]);
            match d.val {
                Some(v) if i >= decls.len() => {
                    if self.m.st_ref().has_loose_bvar(r, 0) {
                        let v = self.m.st().abstract_fvars(v, &ids[..i]);
                        r = self.m.st().mk(E::Let(d.name, ty, v, r, false));
                    } else {
                        r = self.m.st().lower_loose(r, 1, 1);
                    }
                }
                _ => {
                    r = if lambda { self.m.st().lam(d.name, d.bi, ty, r) } else { self.m.st().pi(d.name, d.bi, ty, r) };
                }
            }
        }
        r
    }

    pub(super) fn whnf_forall_pub(&mut self, t: Expr) -> R<Expr> {
        if matches!(self.m.st_ref().get(t), E::Pi(..)) {
            return Ok(t);
        }
        let w = self.m.whnf(t)?;
        Ok(if matches!(self.m.st_ref().get(w), E::Pi(..)) { w } else { t })
    }
}

#[derive(Clone)]
struct ClosureDecl {
    id: u32,
    name: Name,
    ty: Expr,
    val: Option<Expr>,
    bi: BI,
}

struct ClosureState {
    visited_level: FxHashMap<LNode, Level>,
    visited: FxHashMap<Expr, Expr>,
    level_params: Vec<Name>,
    next_level: usize,
    level_args: Vec<Level>,
    new_decls: Vec<ClosureDecl>,
    mvar_decls: Vec<ClosureDecl>,
    let_decls: Vec<ClosureDecl>,
    next_expr: usize,
    mvar_args: Vec<Expr>,
    fvar_args: Vec<Expr>,
    to_process: Vec<(u32, u32)>,
    zeta_delta: bool,
    check_lets: bool,
}

impl Default for ClosureState {
    fn default() -> Self {
        ClosureState {
            visited_level: FxHashMap::default(),
            visited: FxHashMap::default(),
            level_params: Vec::new(),
            next_level: 1,
            level_args: Vec::new(),
            new_decls: Vec::new(),
            mvar_decls: Vec::new(),
            let_decls: Vec::new(),
            next_expr: 1,
            mvar_args: Vec::new(),
            fvar_args: Vec::new(),
            to_process: Vec::new(),
            zeta_delta: false,
            check_lets: false,
        }
    }
}

/// `splitter-check ENV`: for each matcher whose splitter some module realized as a definition of its own (overlaps or
/// named patterns), the splitter `mk_splitter` makes against stock's, type and value up to binder names.
pub fn splitter_check<C: Core>(e: &mut Elab<C>) {
    let mut ms: Vec<(Name, Name)> = Vec::new();
    let n = e.m.st_ref().names.len() as u32;
    for i in 0..n {
        let c = Name(i);
        if !e.m.st_ref().names.is_private(c) || e.m.st_ref().names.last_str(c) != Some("splitter") {
            continue;
        }
        let Some(Kind::Def { value, .. }) = e.m.env_get(c).map(|k| k.kind.clone()) else { continue };
        let m = e.private_to_user(e.m.st_ref().names.prefix(c));
        if e.m.info().matchers.contains_key(&m) && e.m.st_ref().const_name(value).is_none() {
            ms.push((m, c));
        }
    }
    ms.sort_by_key(|&(m, _)| e.m.st_ref().names.display(m));
    let (mut same, mut ty_differ, mut val_differ, mut failed) = (0, 0, 0, 0);
    let mut reasons: FxHashMap<String, usize> = FxHashMap::default();
    let show = std::env::var_os("LEAP_SPLITTER_SHOW").is_some();
    for (m, stock) in ms {
        e.reset();
        let name = e.m.n("_splitter_check");
        if let Err(x) = e.mk_splitter(m, name) {
            failed += 1;
            let r = format!("{x:?}");
            if show {
                eprintln!("{}: {}", e.m.st_ref().names.display(m), &r[..r.len().min(300)]);
            }
            *reasons.entry(r[..r.len().min(150)].to_string()).or_default() += 1;
            continue;
        }
        let Some(ours) = e.m.find(name).cloned() else { failed += 1; continue };
        let theirs = e.m.env_get(stock).cloned().unwrap();
        let (Kind::Def { value: ov, .. }, Kind::Def { value: tv, .. }) = (&ours.kind, &theirs.kind) else { unreachable!() };
        let ov = e.m.st().strip_mdata(*ov);
        if !e.alpha_eq(ours.ty, theirs.ty) {
            ty_differ += 1;
            if show {
                eprintln!("{} type:\n  ours:  {}\n  stock: {}", e.m.st_ref().names.display(m), e.show(ours.ty), e.show(theirs.ty));
            }
        } else if let Some((x, y)) = first_diff_mod_sparse(e, ov, *tv) {
            val_differ += 1;
            if show {
                eprintln!("{} value:\n  ours:  {}\n  stock: {}", e.m.st_ref().names.display(m), e.show(x), e.show(y));
            }
        } else {
            same += 1;
        }
    }
    eprintln!("splitters: {same} as stock, {ty_differ} types differ, {val_differ} values differ, {failed} not made");
    let mut rs: Vec<(String, usize)> = reasons.into_iter().collect();
    rs.sort_by_key(|(_, k)| std::cmp::Reverse(*k));
    for (r, k) in rs.iter().take(8) {
        eprintln!("  {k} {r}");
    }
}

/// The first subterms where `a` and `b` differ up to binder names, with the names of sparse `casesOn`s (which
/// depend on the realizing context's name generator) taken as equal.
fn first_diff_mod_sparse<C: Core>(e: &Elab<C>, a: Expr, b: Expr) -> Option<(Expr, Expr)> {
    if a == b {
        return None;
    }
    let st = e.m.st_ref();
    let sparse = |n: Name| st.names.last_str(n).is_some_and(|s| s.starts_with("_sparseCasesOn"));
    let pairs: Vec<(Expr, Expr)> = match (st.get(a), st.get(b)) {
        (E::App(f1, a1), E::App(f2, a2)) => vec![(f1, f2), (a1, a2)],
        (E::Lam(_, _, t1, b1), E::Lam(_, _, t2, b2)) | (E::Pi(_, _, t1, b1), E::Pi(_, _, t2, b2)) => vec![(t1, t2), (b1, b2)],
        (E::Let(_, t1, v1, b1, _), E::Let(_, t2, v2, b2, _)) => vec![(t1, t2), (v1, v2), (b1, b2)],
        (E::MData(_, x1), E::MData(_, x2)) => vec![(x1, x2)],
        (E::Proj(s1, i1, x1), E::Proj(s2, i2, x2)) if s1 == s2 && i1 == i2 => vec![(x1, x2)],
        (E::Const(n1, l1), E::Const(n2, l2)) if l1 == l2 && sparse(n1) && sparse(n2) => vec![],
        _ => return Some((a, b)),
    };
    pairs.into_iter().find_map(|(x, y)| first_diff_mod_sparse(e, x, y))
}
