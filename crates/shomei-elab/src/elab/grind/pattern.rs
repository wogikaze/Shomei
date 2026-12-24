//! The patterns of E-matching theorems (`Grind/EMatchTheorem.lean`).
#![forbid(unsafe_code)]
use super::{Grind, Head, Origin, Thm};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{BI, E, Expr};
use crate::meta::{R, Transparency as T, err};
use crate::name::Name;
use num_bigint::BigUint;
use num_traits::Zero;
use rustc_hash::{FxHashMap, FxHashSet};

/// `EMatchTheoremKind`, without `eqBoth`, which stands for two theorems, and `user`. The flags are `gen`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Kind {
    EqLhs(bool),
    EqRhs(bool),
    EqBwd,
    Fwd,
    Bwd(bool),
    LeftRight,
    RightLeft,
    Default(bool),
}

impl Kind {
    /// `toAttributeCore`.
    pub fn text(self) -> &'static str {
        match self {
            Kind::EqLhs(true) => "= gen",
            Kind::EqLhs(false) => "=",
            Kind::EqRhs(true) => "=_ gen",
            Kind::EqRhs(false) => "=_",
            Kind::EqBwd => "←=",
            Kind::Fwd => "→",
            Kind::Bwd(false) => "←",
            Kind::Bwd(true) => "← gen",
            Kind::LeftRight => "=>",
            Kind::RightLeft => "<=",
            Kind::Default(false) => ".",
            Kind::Default(true) => ". gen",
        }
    }

    pub fn gen_(self) -> bool {
        match self {
            Kind::EqLhs(g) | Kind::EqRhs(g) | Kind::Bwd(g) | Kind::Default(g) => g,
            _ => false,
        }
    }
}

/// `PatternArgKind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ArgKind {
    Relevant,
    Inst,
    Proof,
    TypeFormer,
    OutParam,
}

impl ArgKind {
    fn is_support(self) -> bool {
        self != ArgKind::Relevant
    }
}

/// `NormalizePattern.State`.
#[derive(Clone, Default)]
struct Found {
    symbols: Vec<Head>,
    bvars: FxHashSet<u32>,
}

/// `Collector.Context` with the states of the collection.
struct Collector {
    proof: Expr,
    xs: Vec<Expr>,
    fvars: Vec<u32>,
    min_prio: u32,
    min_indexable: bool,
    found: Found,
    patterns: Vec<Expr>,
    done: bool,
}

const GROUND: &str = "[grind_ground]";
const DONT_CARE: &str = "[grind_dontcare]";

impl<C: Core> Elab<C> {
    // The forms of patterns.

    fn dont_care(&mut self) -> Expr {
        let st = self.m.st();
        let n = st.names.str(Name::ANON, DONT_CARE);
        st.cnst(n, &[])
    }

    /// `isPatternDontCare`.
    pub(super) fn gr_is_dont_care(&mut self, e: Expr) -> bool {
        e == self.dont_care()
    }

    /// `mkGroundPattern`, an application of a constant that is in no environment.
    pub(super) fn gr_mk_ground_pattern(&mut self, e: Expr) -> Expr {
        let st = self.m.st();
        let n = st.names.str(Name::ANON, GROUND);
        let c = st.cnst(n, &[]);
        st.app(c, e)
    }

    /// `groundPattern?`.
    pub(super) fn gr_ground_pattern(&mut self, e: Expr) -> Option<Expr> {
        let E::App(f, b) = self.m.st_ref().get(e) else { return None };
        let E::Const(c, _) = self.m.st_ref().get(f) else { return None };
        (c == self.m.st().names.str(Name::ANON, GROUND)).then_some(b)
    }

    /// `isOffsetPattern?`.
    pub(super) fn gr_offset_pattern(&mut self, g: &Grind, e: Expr) -> Option<(Expr, BigUint)> {
        let a = self.gr_args(e, g.n.offset, 2)?;
        Some((a[0], self.raw_nat_lit(a[1])?))
    }

    /// `isOpaqueForIndexing`.
    pub(super) fn gr_opaque_for_indexing(&mut self, c: Name) -> bool {
        ["OfNat.ofNat", "Lean.Grind.nestedProof", "Lean.Grind.eqBwdPattern", "Lean.Grind.nestedDecidable", "ite"].iter().any(|n| self.m.n(n) == c)
    }

    /// `detectOffsets`, and with `expand` its inverse `expandOffsetPatterns`.
    fn gr_offsets(&mut self, g: &Grind, e: Expr, root: Option<Expr>, expand: bool, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if matches!(self.m.st_ref().get(e), E::Lam(..) | E::Pi(..) | E::Let(..)) && (expand || root != Some(e)) {
            return Ok(e);
        }
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let mut cur = e;
        if expand {
            if let Some((s, k)) = self.gr_offset_pattern(g, e)
                && !k.is_zero()
            {
                let k = self.sym_mk_nat_lit(k);
                cur = self.sym_mk_nat_add(s, k);
            }
        } else if root != Some(e)
            && let Some((s, k)) = self.gr_is_offset(g, e)
            && !k.is_zero()
        {
            let k = self.m.mk_nat_big(k);
            cur = self.m.st().cnst(g.n.offset, &[]);
            cur = self.m.st().apps(cur, &[s, k]);
        }
        // `Core.transform`: the parts of what `pre` gave.
        let r = match self.m.st_ref().get(cur) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(cur);
                let f2 = self.gr_offsets(g, f, root, expand, cache)?;
                let args = args.iter().map(|&a| self.gr_offsets(g, a, root, expand, cache)).collect::<R<Vec<_>>>()?;
                self.m.st().apps(f2, &args)
            }
            E::MData(k, b) => {
                let b = self.gr_offsets(g, b, root, expand, cache)?;
                self.m.st().mdata(k, b)
            }
            E::Proj(..) => {
                let mut parts = Vec::new();
                let r = self.gr_map_parts(cur, &mut |_, x| {
                    parts.push(x);
                    x
                });
                debug_assert_eq!(r, cur);
                let mut new = FxHashMap::default();
                for x in parts {
                    new.insert(x, self.gr_offsets(g, x, root, expand, cache)?);
                }
                self.gr_map_parts(cur, &mut |_, x| new.get(&x).copied().unwrap_or(x))
            }
            _ => cur,
        };
        cache.insert(e, r);
        Ok(r)
    }

    /// `preprocessPattern`.
    fn gr_preprocess_pattern(&mut self, g: &mut Grind, p: Expr, normalize: bool) -> R<Expr> {
        let p = self.m.instantiate_mvars(p);
        let mut p = self.sym_unfold_reducible(p)?;
        if normalize {
            let default = super::Config::default();
            p = if g.cfg == default {
                self.gr_simp(g, p)?.expr
            } else {
                let mut ctx = self.gr_simp_ctx(&default)?;
                self.simp_catching_runtime(&mut ctx, p)?.expr
            };
            p = self.m.instantiate_mvars(p);
            p = self.eta_reduce_all(p);
        }
        let p = self.gr_offsets(g, p, Some(p), false, &mut FxHashMap::default())?;
        self.sym_fold_projs(p)
    }

    /// `inferEMatchProofType`.
    fn gr_proof_type(&mut self, g: &Grind, proof: Expr, gen_: bool) -> R<Expr> {
        let ty = self.m.infer(proof)?;
        if let Some(c) = self.m.st_ref().const_name(proof)
            && self.is_match_congr_eq(c)
        {
            self.gr_match_congr_type(g, ty)
        } else if gen_ {
            self.gr_gen_type(g, ty)
        } else {
            Ok(ty)
        }
    }

    /// `isMatchCongrEqDeclName`.
    pub(super) fn is_match_congr_eq(&mut self, c: Name) -> bool {
        let names = &self.m.st_ref().names;
        let last = names.last_str(c).is_some_and(|s| s.strip_prefix("congr_eq_").is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit())));
        let m = names.prefix(c);
        last && self.m.info().matchers.get(&m).is_some()
    }

    /// The type of a hypothesis `h` as an equation between `a` and `b`: `Grind.genPattern` or `Grind.genHEqPattern` of it.
    fn gr_gen_pattern(&mut self, g: &Grind, h: Expr) -> R<Option<(Expr, Expr)>> {
        let t = self.m.infer(h)?;
        let t = self.m.instantiate_mvars(t);
        let (f, args) = self.m.st_ref().app_args(t);
        let E::Const(c, us) = self.m.st_ref().get(f) else { return Ok(None) };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        if c == self.m.k().eq && args.len() == 3 {
            let p = self.mk_const_app("Lean.Grind.genPattern", &us, &[args[0], h, args[1], args[2]]);
            Ok(Some((args[1], p)))
        } else if c == g.n.heq && args.len() == 4 {
            let p = self.mk_const_app("Lean.Grind.genHEqPattern", &us, &[args[0], args[2], h, args[1], args[3]]);
            Ok(Some((args[1], p)))
        } else {
            Ok(None)
        }
    }

    /// `preprocessMatchCongrEqType`.
    fn gr_match_congr_type(&mut self, g: &Grind, ty: Expr) -> R<Expr> {
        let lctx = self.m.lctx();
        let r = (|| {
            let (hs, result) = self.m.forall_telescope_reducing(ty)?;
            let (eq, mut parts) = {
                let (f, a) = self.m.st_ref().app_args(result);
                (f, a.to_vec())
            };
            if !(self.eq_args(result).is_some() || self.gr_args(result, g.n.heq, 4).is_some()) {
                return Ok(ty);
            }
            let lhs = parts[1];
            let (f, args) = self.m.st_ref().app_args(lhs);
            let mut args = args.to_vec();
            let range = self.m.st_ref().const_name(f).and_then(|c| {
                self.m.info().matchers.get(&c).map(|i| i.to_owned()).map(|i| {
                    let start = i.num_params as usize + 1;
                    start..start + i.num_discrs as usize
                })
            });
            let Some(range) = range else { return Ok(ty) };
            for &h in &hs {
                if let Some((a, p)) = self.gr_gen_pattern(g, h)?
                    && let Some(i) = range.clone().find(|&i| args.get(i) == Some(&a))
                {
                    args[i] = p;
                }
            }
            parts[1] = self.m.st().apps(f, &args);
            let result = self.m.st().apps(eq, &parts);
            self.m.mk_forall(&hs, result)
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// `detectGeneralizedPatterns?`.
    fn gr_gen_type(&mut self, g: &Grind, ty: Expr) -> R<Expr> {
        let lctx = self.m.lctx();
        let r = (|| {
            let (hs, result) = self.m.forall_telescope_reducing(ty)?;
            let mut s: FxHashMap<Expr, Expr> = FxHashMap::default();
            for &h in &hs {
                let t = self.m.infer(h)?;
                let t = self.m.instantiate_mvars(t);
                let rhs = match self.eq_args(t) {
                    Some((_, _, b)) => b,
                    None => match self.gr_args(t, g.n.heq, 4) {
                        Some(a) => a[3],
                        None => continue,
                    },
                };
                let Some((x, p)) = self.gr_gen_pattern(g, h)? else { continue };
                if !matches!(self.m.st_ref().get(x), E::FVar(_)) || !hs.contains(&x) || self.mentions_var(rhs, x) || s.contains_key(&x) {
                    continue;
                }
                let rhs2 = self.replace_exprs(rhs, &s);
                let (f, args) = self.m.st_ref().app_args(p);
                let mut args = args.to_vec();
                *args.last_mut().expect("the value") = rhs2;
                let p = self.m.st().apps(f, &args);
                s.insert(x, p);
            }
            if s.is_empty() {
                return Ok(ty);
            }
            let new = self.replace_exprs(result, &s);
            if new == result { Ok(ty) } else { self.m.mk_forall(&hs, new) }
        })();
        self.m.set_lctx(lctx);
        r
    }

    fn mentions_var(&self, e: Expr, x: Expr) -> bool {
        let mut fs = FxHashSet::default();
        self.collect_fvars(e, &mut fs);
        matches!(self.m.st_ref().get(x), E::FVar(i) if fs.contains(&i))
    }

    /// `FVarSubst.apply`.
    fn replace_exprs(&mut self, e: Expr, s: &FxHashMap<Expr, Expr>) -> Expr {
        if s.is_empty() {
            return e;
        }
        self.m.st().replace(e, &mut |_, x, _| s.get(&x).copied())
    }

    // Normalizing patterns.

    fn gr_prio(&self, g: &Grind, c: Name) -> u32 {
        g.exts.prios.get(&c).copied().unwrap_or(1000)
    }

    /// `isCandidateSymbol`.
    fn gr_candidate(&self, g: &Grind, c: Name, root: bool, min_prio: u32) -> bool {
        let p = self.gr_prio(g, c);
        p != 0 && (!root || p >= min_prio)
    }

    fn gr_save_symbol(&self, g: &Grind, found: &mut Found, h: Head) {
        if matches!(h, Head::Const(c) if c == g.n.gen_pattern || c == g.n.gen_heq_pattern) || found.symbols.contains(&h) {
            return;
        }
        found.symbols.push(h);
    }

    /// `saveSymbolsAt`.
    fn gr_save_symbols_at(&mut self, g: &Grind, found: &mut Found, e: Expr) {
        let mut seen = FxHashSet::default();
        let mut stack = vec![e];
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.m.st_ref().get(x) {
                E::Const(c, _) => {
                    if !self.gr_opaque_for_indexing(c) {
                        self.gr_save_symbol(g, found, Head::Const(c));
                    }
                }
                E::App(f, a) => {
                    if self.m.st_ref().head_const(x).is_some_and(|c| self.gr_opaque_for_indexing(c)) {
                        continue;
                    }
                    stack.extend([a, f]);
                }
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => stack.extend([b, d]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::MData(_, b) | E::Proj(_, _, b) => stack.push(b),
                _ => {}
            }
        }
    }

    /// `getPatternArgKinds`.
    fn gr_arg_kinds(&mut self, f: Expr, n: usize) -> R<Vec<ArgKind>> {
        let lctx = self.m.lctx();
        let r = self.at_transparency(T::Default, |me| {
            let ty = me.m.infer(f)?;
            let (xs, _) = me.forall_bounded(ty, n)?;
            // `hasFwdDeps`: a later parameter's type or the result's depends on it.
            let mut deps = FxHashSet::default();
            for &x in &xs {
                let t = me.m.infer(x)?;
                me.collect_fvars(t, &mut deps);
            }
            let applied = me.m.st().apps(f, &xs);
            let result = me.m.infer(applied)?;
            me.collect_fvars(result, &mut deps);
            xs.iter().map(|&x| {
                Ok(if me.m.is_prop(x)? {
                    ArgKind::Relevant
                } else if me.m.is_proof(x)? {
                    ArgKind::Proof
                } else if me.is_type_former(x)? {
                    if deps.contains(&me.m.fvar_id(x)) { ArgKind::TypeFormer } else { ArgKind::Relevant }
                } else {
                    let d = me.m.fdecl(me.m.fvar_id(x));
                    let (bi, ty) = (d.bi, d.ty);
                    let out = me.m.n("outParam");
                    if bi == BI::Inst || me.m.is_class(ty)?.is_some() {
                        ArgKind::Inst
                    } else if me.m.st_ref().head_const(ty) == Some(out) {
                        ArgKind::OutParam
                    } else {
                        ArgKind::Relevant
                    }
                })
            }).collect()
        });
        self.m.set_lctx(lctx);
        r
    }

    /// `getPatternFn?`.
    fn gr_pattern_fn(&mut self, g: &Grind, p: Expr, support: bool, root: bool, kind: ArgKind, min_prio: u32) -> Option<Expr> {
        if !matches!(self.m.st_ref().get(p), E::App(..) | E::Const(..)) {
            return None;
        }
        let f = self.m.st_ref().app_fn(p);
        match self.m.st_ref().get(f) {
            E::Const(c, _) => {
                if !self.gr_candidate(g, c, root, min_prio) {
                    return None;
                }
                if c == g.n.gen_pattern || c == g.n.gen_heq_pattern || !support {
                    return Some(f);
                }
                let inductive = matches!(self.m.const_kind(c), Some(crate::env::Kind::Induct { .. }));
                (matches!(kind, ArgKind::TypeFormer | ArgKind::Relevant) && inductive).then_some(f)
            }
            E::FVar(_) if !support => Some(f),
            _ => None,
        }
    }

    /// `NormalizePattern.go`.
    fn gr_norm_pattern(&mut self, g: &mut Grind, found: &mut Found, min_prio: u32, p: Expr, support: bool, root: bool) -> R<Expr> {
        if let Some((e, k)) = self.gr_offset_pattern(g, p) {
            let e = self.gr_norm_pattern_arg(g, found, min_prio, e, support, ArgKind::Relevant, None)?;
            if self.gr_is_dont_care(e) {
                return Ok(e);
            }
            let k = self.m.mk_nat_big(k);
            let c = self.m.st().cnst(g.n.offset, &[]);
            return Ok(self.m.st().apps(c, &[e, k]));
        }
        let Some(f) = self.gr_pattern_fn(g, p, support, root, ArgKind::Relevant, min_prio) else {
            return err("invalid pattern, (non-forbidden) application expected");
        };
        let special = self.m.st_ref().const_name(f).filter(|&c| c == g.n.eq_bwd_pattern || c == g.n.gen_pattern || c == g.n.gen_heq_pattern);
        if special.is_none() {
            let h = self.gr_head(f);
            self.gr_save_symbol(g, found, h);
        }
        let mut args = self.m.st_ref().app_args(p).1.to_vec();
        let kinds = self.gr_arg_kinds(f, args.len())?;
        for (i, a) in args.iter_mut().enumerate() {
            let kind = kinds.get(i).copied().unwrap_or(ArgKind::Relevant);
            *a = self.gr_norm_pattern_arg(g, found, min_prio, *a, support || kind.is_support(), kind, special)?;
        }
        Ok(self.m.st().apps(f, &args))
    }

    /// `goArg`.
    #[allow(clippy::too_many_arguments)]
    fn gr_norm_pattern_arg(&mut self, g: &mut Grind, found: &mut Found, min_prio: u32, a: Expr, support: bool, kind: ArgKind, parent: Option<Name>) -> R<Expr> {
        if !self.has_loose(a) {
            if self.m.st_ref().ex.has_any_mvar(a) || self.m.is_proof(a)? {
                return Ok(self.dont_care());
            }
            let a = self.gr_offsets(g, a, None, true, &mut FxHashMap::default())?;
            if !support && parent.is_none() {
                self.gr_save_symbols_at(g, found, a);
            }
            return Ok(self.gr_mk_ground_pattern(a));
        }
        if let E::BVar(i) = self.m.st_ref().get(a) {
            let in_gen = parent.is_some_and(|c| c != g.n.eq_bwd_pattern);
            if support && found.bvars.contains(&i) && !in_gen {
                return Ok(self.dont_care());
            }
            found.bvars.insert(i);
            return Ok(a);
        }
        if self.gr_pattern_fn(g, a, support, false, kind, min_prio).is_some() {
            self.gr_norm_pattern(g, found, min_prio, a, support, false)
        } else {
            Ok(self.dont_care())
        }
    }

    // Coverage.

    fn fvars_in(&self, e: Expr) -> FxHashSet<u32> {
        let mut s = FxHashSet::default();
        self.collect_fvars(e, &mut s);
        s
    }

    /// `checkCoverage`: whether the pattern variables `bvars` determine all of the `n` parameters of the theorem.
    fn gr_covers(&mut self, proof: Expr, n: usize, bvars: &FxHashSet<u32>) -> R<bool> {
        if bvars.len() == n {
            return Ok(true);
        }
        let lctx = self.m.lctx();
        let r = self.gr_covers_core(proof, n, bvars);
        self.m.set_lctx(lctx);
        r
    }

    fn gr_covers_core(&mut self, proof: Expr, n: usize, bvars: &FxHashSet<u32>) -> R<bool> {
        let ty = self.m.infer(proof)?;
        let (xs, _) = self.forall_bounded(ty, n)?;
        if xs.len() != n {
            return err("a theorem with fewer parameters than its patterns need");
        }
        let ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        let vars: FxHashSet<u32> = ids.iter().copied().collect();
        let mut processed: FxHashSet<u32> = bvars.iter().filter_map(|&b| (n - 1).checked_sub(b as usize).map(|i| ids[i])).collect();
        let mut found = processed.clone();
        for x in processed.clone() {
            let t = self.m.fdecl(x).ty;
            found.extend(self.fvars_in(t).intersection(&vars));
        }
        while found.len() != n {
            let mut modified = false;
            for &x in &ids {
                if processed.contains(&x) {
                    continue;
                }
                let d = self.m.fdecl(x);
                let (ty, inst) = (d.ty, d.bi == BI::Inst);
                let used = self.fvars_in(ty);
                if found.contains(&x) {
                    found.extend(used.intersection(&vars));
                } else if inst || self.m.is_class(ty)?.is_some() {
                    if !self.gr_can_synth(&vars, &found, ty)? {
                        continue;
                    }
                    found.insert(x);
                    found.extend(used.intersection(&vars));
                } else if self.m.is_prop(ty)? && used.intersection(&vars).all(|v| found.contains(v)) {
                    found.insert(x);
                } else {
                    continue;
                }
                processed.insert(x);
                modified = true;
            }
            if !modified {
                break;
            }
        }
        Ok(found.len() == n)
    }

    /// `canBeSynthesized`.
    fn gr_can_synth(&mut self, vars: &FxHashSet<u32>, found: &FxHashSet<u32>, ty: Expr) -> R<bool> {
        let known = |me: &Self, t: Expr| me.fvars_in(t).iter().all(|v| !vars.contains(v) || found.contains(v));
        let lctx = self.m.lctx();
        let r = (|| {
            let (xs, ty) = self.m.forall_telescope_reducing(ty)?;
            for x in xs {
                let t = self.m.infer(x)?;
                if !known(self, t) {
                    return Ok(false);
                }
            }
            let (f, args) = self.m.st_ref().app_args(ty);
            let args = args.to_vec();
            let ft = self.m.infer(f)?;
            let (params, _) = self.forall_bounded(ft, args.len())?;
            let (semi, out) = (self.m.n("semiOutParam"), self.m.n("outParam"));
            for (&p, &a) in params.iter().zip(&args) {
                let t = self.m.infer(p)?;
                if !matches!(self.m.st_ref().head_const(t), Some(c) if c == semi || c == out) && !known(self, a) {
                    return Ok(false);
                }
            }
            Ok(true)
        })();
        self.m.set_lctx(lctx);
        r
    }

    // Theorems.

    /// `mkEMatchTheoremCore`.
    #[allow(clippy::too_many_arguments)]
    fn gr_mk_thm(&mut self, g: &mut Grind, origin: Origin, level_params: &[Name], n: usize, proof: Expr, patterns: &[Expr], gen_: bool, min_indexable: bool) -> R<Thm> {
        let mut found = Found::default();
        let patterns = patterns.iter().map(|&p| self.gr_norm_pattern(g, &mut found, 1, p, false, true)).collect::<R<Vec<_>>>()?;
        if found.symbols.is_empty() {
            return err("invalid pattern: it has no constant symbols for indexing");
        }
        if !self.gr_covers(proof, n, &found.bvars)? {
            return err("invalid pattern: it does not determine the theorem's parameters");
        }
        Ok(Thm { level_params: level_params.to_vec(), proof, num_params: n as u32, patterns, symbols: found.symbols, origin, min_indexable, gen_kind: gen_, cnstrs: Vec::new() })
    }

    /// `splitWhileForbidden`.
    fn gr_split_forbidden(&mut self, g: &Grind, p: Expr, out: &mut Vec<Expr>) {
        let (h, args) = self.m.st_ref().app_args(p);
        let parts: Option<Vec<Expr>> = self.m.st_ref().const_name(h).and_then(|c| match args.len() {
            1 if c == g.n.not => Some(vec![args[0]]),
            2 if c == g.n.and || c == g.n.or || c == g.n.iff => Some(vec![args[0], args[1]]),
            3 if c == self.m.k().eq => Some(vec![args[1], args[2]]),
            4 if c == g.n.heq => Some(vec![args[1], args[3]]),
            _ => None,
        });
        match parts {
            Some(ps) => ps.into_iter().for_each(|p| self.gr_split_forbidden(g, p, out)),
            None => out.push(p),
        }
    }

    fn gr_abstract(&mut self, e: Expr, xs: &[Expr]) -> Expr {
        let ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        self.m.st().abstract_fvars(e, &ids)
    }

    /// `mkEMatchEqTheoremCore` and `mkEMatchEqBwdTheoremCore`.
    fn gr_mk_eq_thm_core(&mut self, g: &mut Grind, origin: Origin, level_params: &[Name], proof: Expr, normalize: bool, kind: Kind) -> R<Thm> {
        let ty = self.gr_proof_type(g, proof, kind.gen_())?;
        let lctx = self.m.lctx();
        let r = (|| {
            let (xs, ty) = self.m.forall_telescope_reducing(ty)?;
            let mut pats = Vec::new();
            let (h, args) = self.m.st_ref().app_args(ty);
            let args = args.to_vec();
            if kind == Kind::EqBwd {
                let E::Const(c, us) = self.m.st_ref().get(h) else { return err("invalid E-matching `←=` theorem, conclusion must be an equality") };
                if c != self.m.k().eq || args.len() != 3 {
                    return err("invalid E-matching `←=` theorem, conclusion must be an equality");
                }
                let us = self.m.st_ref().lv.list_get(us).to_vec();
                let p = self.mk_const_app("Lean.Grind.eqBwdPattern", &us, &args);
                let p = self.gr_preprocess_pattern(g, p, true)?;
                pats.push(self.gr_abstract(p, &xs));
            } else {
                let (lhs, rhs) = match (self.m.st_ref().const_name(h), args.len()) {
                    (Some(c), 3) if c == self.m.k().eq => (args[1], args[2]),
                    (Some(c), 2) if c == g.n.iff => (args[0], args[1]),
                    (Some(c), 4) if c == g.n.heq => (args[1], args[3]),
                    _ => return err("invalid E-matching equality theorem, conclusion must be an equality"),
                };
                let p = self.gr_preprocess_pattern(g, if matches!(kind, Kind::EqLhs(_)) { lhs } else { rhs }, normalize)?;
                let p = self.gr_abstract(p, &xs);
                self.gr_split_forbidden(g, p, &mut pats);
            }
            Ok((xs.len(), pats))
        })();
        self.m.set_lctx(lctx);
        let (n, pats) = r?;
        self.gr_mk_thm(g, origin, level_params, n, proof, &pats, kind.gen_(), false)
    }

    /// `getProofFor`.
    pub(super) fn gr_proof_for(&mut self, n: Name) -> R<Expr> {
        let (ps, ty, is_thm) = match self.m.find(n) {
            Some(c) => (c.lparams.to_vec(), c.ty, matches!(c.kind, crate::env::Kind::Thm { .. })),
            None => return err("unknown constant"),
        };
        if !is_thm && !self.m.is_prop(ty)? {
            return err("invalid E-matching theorem, type is not a proposition");
        }
        let st = self.m.st();
        let us: Vec<_> = ps.iter().map(|&p| st.lv.param(p)).collect();
        Ok(st.cnst(n, &us))
    }

    /// `mkEMatchEqTheorem`, of the left-hand side.
    pub(super) fn gr_mk_eq_thm(&mut self, g: &mut Grind, n: Name, normalize: bool) -> R<Thm> {
        let proof = self.gr_proof_for(n)?;
        self.gr_mk_eq_thm_core(g, Origin::Decl(n), &[], proof, normalize, Kind::EqLhs(false))
    }

    /// `mkEMatchTheoremWithKind?`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn gr_mk_thm_with_kind(&mut self, g: &mut Grind, origin: Origin, level_params: &[Name], proof: Expr, kind: Kind, ground: bool, min_indexable: bool) -> R<Option<Thm>> {
        if matches!(kind, Kind::EqLhs(_) | Kind::EqRhs(_) | Kind::EqBwd) {
            return self.gr_mk_eq_thm_core(g, origin, level_params, proof, true, kind).map(Some);
        }
        let ty = self.gr_proof_type(g, proof, kind.gen_())?;
        let lctx = self.m.lctx();
        let r = (|| {
            let (xs, ty) = self.at_transparency(T::Reducible, |me| me.m.forall_telescope_reducing(ty))?;
            self.at_transparency(T::Default, |me| {
                let props = me.gr_prop_types(&xs)?;
                let places: Vec<Expr> = match kind {
                    Kind::Fwd if props.is_empty() => return err("invalid `grind` forward theorem, it does not have propositional hypotheses"),
                    Kind::Fwd => props,
                    Kind::Bwd(_) => vec![ty],
                    Kind::LeftRight => props.into_iter().chain([ty]).collect(),
                    Kind::RightLeft => std::iter::once(ty).chain(props.into_iter().rev()).collect(),
                    _ => std::iter::once(ty).chain(props).collect(),
                };
                let mut prios: Vec<u32> = Vec::new();
                for &p in &places {
                    for c in me.consts_in(p) {
                        let p = me.gr_prio(g, c);
                        if p > 0 && !prios.contains(&p) {
                            prios.push(p);
                        }
                    }
                }
                if prios.is_empty() {
                    prios.push(1000);
                }
                prios.sort_unstable_by(|a, b| b.cmp(a));
                for min_prio in prios {
                    let mut c = me.gr_collector(proof, &xs, min_prio, min_indexable);
                    for &p in &places {
                        let p = me.gr_preprocess_pattern(g, p, true)?;
                        me.gr_collect(g, &mut c, p)?;
                        if c.done {
                            return Ok(Some((xs.len(), c.patterns, c.found.symbols)));
                        }
                    }
                    if ground && me.gr_covers(proof, xs.len(), &FxHashSet::default())? {
                        let mut c = me.gr_collector(proof, &xs, min_prio, min_indexable);
                        for &p in &places {
                            let p = me.gr_preprocess_pattern(g, p, true)?;
                            let p = me.gr_abstract(p, &xs);
                            if let Some(p) = me.gr_collect_ground(g, &mut c, p)? {
                                return Ok(Some((xs.len(), vec![p], c.found.symbols)));
                            }
                        }
                    }
                }
                Ok(None)
            })
        })();
        self.m.set_lctx(lctx);
        Ok(r?.map(|(n, patterns, symbols)| Thm { level_params: level_params.to_vec(), proof, num_params: n as u32, patterns, symbols, origin, min_indexable, gen_kind: kind.gen_(), cnstrs: Vec::new() }))
    }

    /// `getPropTypes`.
    fn gr_prop_types(&mut self, xs: &[Expr]) -> R<Vec<Expr>> {
        let mut out = Vec::new();
        for &x in xs {
            let t = self.m.infer(x)?;
            if self.m.is_prop(t)? {
                out.push(t);
            }
        }
        Ok(out)
    }

    pub(super) fn consts_in(&self, e: Expr) -> Vec<Name> {
        let mut out = Vec::new();
        let mut seen = FxHashSet::default();
        let mut stack = vec![e];
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.m.st_ref().get(x) {
                E::Const(c, _) => out.push(c),
                E::App(f, a) => stack.extend([a, f]),
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => stack.extend([b, d]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::MData(_, b) | E::Proj(_, _, b) => stack.push(b),
                _ => {}
            }
        }
        out
    }

    fn gr_collector(&mut self, proof: Expr, xs: &[Expr], min_prio: u32, min_indexable: bool) -> Collector {
        let fvars = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        Collector { proof, xs: xs.to_vec(), fvars, min_prio, min_indexable, found: Found::default(), patterns: Vec::new(), done: false }
    }

    /// `isPatternFnCandidate`.
    fn gr_fn_candidate(&mut self, g: &Grind, c: &Collector, f: Expr) -> bool {
        match self.m.st_ref().get(f) {
            E::Const(n, _) => self.gr_candidate(g, n, true, c.min_prio),
            E::FVar(_) => !c.xs.contains(&f),
            _ => false,
        }
    }

    /// `addNewPattern`.
    fn gr_add_pattern(&mut self, c: &mut Collector, p: Expr) -> R<()> {
        c.done = self.gr_covers(c.proof, c.xs.len(), &c.found.bvars)?;
        c.patterns.push(p);
        Ok(())
    }

    /// `isArrow` between propositions.
    fn gr_prop_arrow(&mut self, d: Expr, b: Expr) -> R<bool> {
        Ok(!self.has_loose(b) && self.m.is_prop(d)? && self.m.is_prop(b)?)
    }

    /// `collect`.
    fn gr_collect(&mut self, g: &mut Grind, c: &mut Collector, e: Expr) -> R<()> {
        if c.done {
            return Ok(());
        }
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let args = args.to_vec();
                let kinds = self.gr_arg_kinds(f, args.len())?;
                if self.gr_fn_candidate(g, c, f)
                    && let Some(p) = self.gr_try_pattern(g, c, e, &args, &kinds)?
                {
                    return self.gr_add_pattern(c, p);
                }
                for (&a, k) in args.iter().zip(&kinds) {
                    if !k.is_support() && self.gr_offset_pattern(g, a).is_none() {
                        self.gr_collect(g, c, a)?;
                    }
                }
                Ok(())
            }
            E::Pi(_, _, d, b) if self.gr_prop_arrow(d, b)? => {
                self.gr_collect(g, c, d)?;
                self.gr_collect(g, c, b)
            }
            _ => Ok(()),
        }
    }

    /// `normalizePattern?`.
    fn gr_try_pattern(&mut self, g: &mut Grind, c: &mut Collector, e: Expr, args: &[Expr], kinds: &[ArgKind]) -> R<Option<Expr>> {
        let p = self.m.st().abstract_fvars(e, &c.fvars);
        if !self.has_loose(p) {
            return Ok(None);
        }
        let before = c.found.clone();
        let new = |f: &Found| f.bvars.difference(&before.bvars).count();
        let mut found = before.clone();
        let p = self.gr_norm_pattern(g, &mut found, c.min_prio, p, false, true);
        let Some(p) = crate::meta::none_on_error(p.map(Some))? else { return Ok(None) };
        let count = new(&found);
        if count == 0 {
            return Ok(None);
        }
        if c.min_indexable {
            for (&a, k) in args.iter().zip(kinds) {
                if k.is_support() || matches!(self.m.st_ref().get(a), E::FVar(_)) || self.gr_offset_pattern(g, a).is_some() {
                    continue;
                }
                let f = self.m.st_ref().app_fn(a);
                if self.gr_fn_candidate(g, c, f) {
                    let q = self.m.st().abstract_fvars(a, &c.fvars);
                    let mut inner = before.clone();
                    let r = self.gr_norm_pattern(g, &mut inner, c.min_prio, q, false, true);
                    // An error there is an error of the whole attempt.
                    if crate::meta::none_on_error(r.map(Some))?.is_none() || new(&inner) == count {
                        return Ok(None);
                    }
                }
            }
        }
        c.found = found;
        Ok(Some(p))
    }

    /// `collectGroundPattern?`'s `visit?`.
    fn gr_collect_ground(&mut self, g: &mut Grind, c: &mut Collector, e: Expr) -> R<Option<Expr>> {
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let args = args.to_vec();
                if self.gr_fn_candidate(g, c, f) {
                    let mut found = std::mem::take(&mut c.found);
                    let r = self.gr_norm_pattern(g, &mut found, c.min_prio, e, false, true);
                    c.found = found;
                    return r.map(Some);
                }
                let kinds = self.gr_arg_kinds(f, args.len())?;
                for (&a, k) in args.iter().zip(&kinds) {
                    if !k.is_support()
                        && let Some(r) = self.gr_collect_ground(g, c, a)?
                    {
                        return Ok(Some(r));
                    }
                }
                Ok(None)
            }
            E::Pi(_, _, d, b) if self.gr_prop_arrow(d, b)? => match self.gr_collect_ground(g, c, d)? {
                Some(r) => Ok(Some(r)),
                None => self.gr_collect_ground(g, c, b),
            },
            _ => Ok(None),
        }
    }

    /// `mkEMatchTheoremUsingSingletonPatterns`.
    pub(super) fn gr_singleton_thms(&mut self, g: &mut Grind, origin: Origin, proof: Expr, min_prio: u32) -> R<Vec<Thm>> {
        let ty = self.gr_proof_type(g, proof, false)?;
        let lctx = self.m.lctx();
        let r = (|| {
            let (xs, ty) = self.at_transparency(T::Reducible, |me| me.m.forall_telescope_reducing(ty))?;
            self.at_transparency(T::Default, |me| {
                let mut out: Vec<(Expr, Vec<Head>)> = Vec::new();
                let mut c = me.gr_collector(proof, &xs, min_prio, false);
                for &x in &xs {
                    let t = me.m.infer(x)?;
                    me.gr_collect_singletons(g, &mut c, t, &mut out)?;
                }
                me.gr_collect_singletons(g, &mut c, ty, &mut out)?;
                Ok((xs.len(), out))
            })
        })();
        self.m.set_lctx(lctx);
        let (n, out) = r?;
        Ok(out.into_iter().map(|(p, symbols)| Thm {
            level_params: Vec::new(), proof, num_params: n as u32, patterns: vec![p], symbols, origin, min_indexable: false, gen_kind: false, cnstrs: Vec::new(),
        }).collect())
    }

    /// `collectSingletons`.
    fn gr_collect_singletons(&mut self, g: &mut Grind, c: &mut Collector, e: Expr, out: &mut Vec<(Expr, Vec<Head>)>) -> R<()> {
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let args = args.to_vec();
                let kinds = self.gr_arg_kinds(f, args.len())?;
                if self.gr_fn_candidate(g, c, f) {
                    let p = self.m.st().abstract_fvars(e, &c.fvars);
                    if !self.has_loose(p) {
                        return Ok(());
                    }
                    let mut found = Found::default();
                    let r = self.gr_norm_pattern(g, &mut found, c.min_prio, p, false, true);
                    if let Some(p) = crate::meta::none_on_error(r.map(Some))?
                        && self.gr_covers(c.proof, c.xs.len(), &found.bvars)?
                        && out.iter().all(|&(q, _)| q != p)
                    {
                        out.push((p, found.symbols));
                    }
                }
                for (&a, k) in args.iter().zip(&kinds) {
                    if !k.is_support() {
                        self.gr_collect_singletons(g, c, a, out)?;
                    }
                }
                Ok(())
            }
            E::Pi(_, _, d, b) if self.gr_prop_arrow(d, b)? => {
                self.gr_collect_singletons(g, c, d, out)?;
                self.gr_collect_singletons(g, c, b, out)
            }
            _ => Ok(()),
        }
    }

    /// `mkEMatchTheoremAndSuggest` without its messages: the first modifier that gives a theorem.
    pub(super) fn gr_infer_thm(&mut self, g: &mut Grind, n: Name, min_indexable: bool, is_param: bool) -> R<(Kind, Thm)> {
        let proof = self.gr_proof_for(n)?;
        let eqs = [(Kind::EqLhs(false), false), (Kind::EqRhs(false), false)];
        let core = [Kind::Default(false), Kind::Bwd(false), Kind::Fwd, Kind::RightLeft, Kind::LeftRight];
        let both = |b: bool| core.iter().map(move |&k| (k, b));
        let order: Vec<(Kind, bool)> = if min_indexable {
            both(true).collect()
        } else if is_param {
            // Both forms are made of each kind: one that fails takes the other with it.
            for k in core {
                let mut thms = Vec::new();
                for min in [true, false] {
                    let r = self.gr_mk_thm_with_kind(g, Origin::Decl(n), &[], proof, k, true, min);
                    match crate::meta::none_on_error(r)? {
                        Some(t) => thms.push(t),
                        None => break,
                    }
                }
                if let [a, b] = &thms[..] {
                    return Ok((k, if a.patterns == b.patterns { b.clone() } else { a.clone() }));
                }
            }
            eqs.to_vec()
        } else {
            eqs.into_iter().chain(both(false)).chain(both(true)).collect()
        };
        for (k, min) in order {
            let r = self.gr_mk_thm_with_kind(g, Origin::Decl(n), &[], proof, k, true, min);
            if let Some(t) = crate::meta::none_on_error(r)? {
                return Ok((k, t));
            }
        }
        err("invalid `grind` theorem, failed to find a usable pattern using different modifiers")
    }

    /// Whether a term mentions a universe parameter.
    pub(super) fn has_level_param(&self, e: Expr) -> bool {
        self.m.st_ref().ex.has_lparam(e)
    }

    /// `instantiateLevelParams` of all the universe parameters of `e`, with metavariables.
    pub(super) fn level_params_to_mvars(&mut self, e: Expr) -> Expr {
        let mut ps: Vec<Name> = Vec::new();
        self.collect_lparams_pub(e, &mut ps);
        let us: Vec<_> = ps.iter().map(|_| self.m.new_lmvar()).collect();
        self.m.st().instantiate_lparams(e, &ps, &us)
    }
}
