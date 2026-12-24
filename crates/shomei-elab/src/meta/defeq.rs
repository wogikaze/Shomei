//! Definitional equality with metavariable assignment (Lean's `ExprDefEq.lean`).
use super::{Ex, MKind, Meta, R, Transparency as T};
use crate::env::{Hints, Kind, TCache};
use crate::expr::{E, Expr, BI, ProjIndex};
use crate::level::Level;
use crate::name::Name;
use num_bigint::BigUint;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LB {
    True,
    False,
    Undef,
}

fn lb(b: bool) -> LB {
    if b { LB::True } else { LB::False }
}

/// The engine's `Meta.Config` beyond transparency, `zetaDelta` and `etaStruct := .none`.
#[derive(Clone, Copy, Debug)]
pub struct Cfg {
    pub fo_approx: bool,
    pub ctx_approx: bool,
    pub quasi_pattern_approx: bool,
    pub const_approx: bool,
    pub stuck_ex: bool,
    pub univ_approx: bool,
    pub assign_synthetic_opaque: bool,
    pub in_tc: bool,
    /// Whether whnfCore reduces projection structures at most at instances
    /// transparency (`proj := .yesWithDeltaI`).
    pub proj_i: bool,
    /// Whether whnfCore leaves projections alone (`proj := .no`), as simp indexes theorems and terms.
    pub proj_none: bool,
    /// Whether whnfCore leaves matchers, recursors and quotients alone (`iota := false`), as simp indexes global
    /// theorems (`simpGlobalConfig`).
    pub no_iota: bool,
    /// `beta := false`: whnfCore beta-reduces only a head it reduced to a lambda.
    pub no_beta: bool,
    /// `zeta := false`: whnfCore leaves `let`s alone.
    pub no_zeta: bool,
    /// `zetaHave := false`: whnfCore leaves nondependent `let`s (`have`s) alone.
    pub no_zeta_have: bool,
    /// `zetaUnused := false`.
    pub no_zeta_unused: bool,
    /// `proofIrrelevance := false`.
    pub no_proof_irrel: bool,
    /// `offsetCnstrs := false`: no `Nat` offset constraints (`isDefEqOffsetNat`).
    pub no_offset: bool,
    /// `proj := .yes`: whnfCore reduces a projection's structure with whnfCore only.
    pub proj_yes: bool,
    /// `etaStruct := .notClasses` (with the engine's `eta_struct` on): no structure eta for classes.
    pub eta_not_classes: bool,
    /// `unificationHints := false`.
    pub no_unification_hints: bool,
}

impl Cfg {
    fn flags(&self) -> [bool; 20] {
        [
            self.fo_approx, self.ctx_approx, self.quasi_pattern_approx, self.const_approx, self.stuck_ex, self.univ_approx,
            self.assign_synthetic_opaque, self.in_tc, self.proj_i, self.proj_none, self.no_iota, self.no_beta, self.no_zeta,
            self.no_zeta_have, self.no_zeta_unused, self.no_proof_irrel, self.no_offset, self.proj_yes, self.eta_not_classes,
            self.no_unification_hints,
        ]
    }
    pub fn bits(&self) -> u32 {
        self.flags().iter().enumerate().fold(0, |acc, (i, &b)| acc | ((b as u32) << i))
    }
    pub fn of_bits(x: u32) -> Cfg {
        let b = |i: u32| x & (1 << i) != 0;
        Cfg {
            fo_approx: b(0),
            ctx_approx: b(1),
            quasi_pattern_approx: b(2),
            const_approx: b(3),
            stuck_ex: b(4),
            univ_approx: b(5),
            assign_synthetic_opaque: b(6),
            in_tc: b(7),
            proj_i: b(8),
            proj_none: b(9),
            no_iota: b(10),
            no_beta: b(11),
            no_zeta: b(12),
            no_zeta_have: b(13),
            no_zeta_unused: b(14),
            no_proof_irrel: b(15),
            no_offset: b(16),
            proj_yes: b(17),
            eta_not_classes: b(18),
            no_unification_hints: b(19),
        }
    }
    /// The flags whnf results depend on, 0 for the default configuration: with the transparency, the whnf caches' part
    /// of Lean's `configKey` (structure eta and `zetaDelta` choose the cache set).
    pub fn whnf_bits(&self) -> u32 {
        [self.proj_none, self.proj_i, self.proj_yes, self.no_iota, self.no_beta, self.no_zeta, self.no_zeta_have, self.no_zeta_unused, self.eta_not_classes, self.no_unification_hints]
            .iter().enumerate().fold(0, |acc, (i, &b)| acc | ((b as u32) << i))
    }
    /// The configuration with Lean's `withImplicitConfig`, `withExactInstancesConfig` and `withInferTypeConfig`
    /// settings: `beta`, `iota`, `zeta` and `zetaHave` on, `proj := .yesWithDelta`.
    pub fn full_reduction(&self) -> Cfg {
        Cfg { no_beta: false, no_iota: false, no_zeta: false, no_zeta_have: false, proj_i: false, proj_none: false, proj_yes: false, ..*self }
    }
}

impl Default for Cfg {
    fn default() -> Self {
        Cfg {
            fo_approx: true,
            ctx_approx: true,
            quasi_pattern_approx: false,
            const_approx: false,
            stuck_ex: false,
            univ_approx: false,
            assign_synthetic_opaque: false,
            in_tc: false,
            proj_i: false,
            proj_none: false,
            no_iota: false,
            no_beta: false,
            no_zeta: false,
            no_zeta_have: false,
            no_zeta_unused: false,
            no_proof_irrel: false,
            no_offset: false,
            proj_yes: false,
            eta_not_classes: false,
            no_unification_hints: false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ParamInfo {
    pub bi: BI,
    pub is_prop: bool,
    pub is_inst: bool,
    pub ho_out: bool,
    pub dep_ho_out: bool,
}

pub type FunInfo = Arc<Vec<ParamInfo>>;

/// A defeq cache key (Lean's `DefEqCacheKey`): the two terms in a fixed order and the configuration's key.
pub type DefEqKey = (Expr, Expr, u64);

/// A comparison can read a metavariable through a local let value without either term mentioning it.
/// Reuse those answers within the same metavariable state and local context.
#[derive(Default)]
pub struct LocalDefEqCache {
    values: FxHashMap<(DefEqKey, super::Ctx, u32, u32), (u64, bool)>,
}

impl super::inst::Caches {
    pub(super) fn clear_defeq_per_call(&mut self) {
        crate::shared::clear_map(&mut self.defeq_local.values);
        let c = &mut self.defeq;
        if c.is_empty() {
            return;
        }
        // A large table emptied would be cleared again at its full capacity on every later call.
        if c.capacity() > 4096 { *c = FxHashMap::default() } else { c.clear() }
    }
}

#[derive(Default)]
pub struct DefEqState {
    /// Lean's `defEqTrans`: results of problems with metavariables (or under a custom unfolding predicate), keyed by
    /// the terms as instantiated when the result was found; emptied by every `checkpointDefEq`.
    pub transient: FxHashMap<DefEqKey, bool>,
    pub fun_info: FxHashMap<(Expr, u32), FunInfo>,
    /// Metavariable-free terms whose free variables all belong to an immutable local context.
    pub(super) assignment_scopes: super::ctx::Membership,
    /// The information of constants, which does not depend on the declaration: by name, universe levels (as
    /// level tokens) and number of arguments.
    pub const_fun_info: FxHashMap<(Name, Vec<u32>, u32), (FunInfo, super::Found)>,
}

/// A level without metavariables as tokens, the same in every declaration.
fn level_tokens(lv: &crate::level::LevelStore, l: Level, out: &mut Vec<u32>) {
    use crate::level::LNode;
    match lv.get(l) {
        LNode::Zero => out.push(0),
        LNode::Succ(a) => {
            out.push(1);
            level_tokens(lv, a, out);
        }
        LNode::Max(a, b) | LNode::IMax(a, b) => {
            out.push(if matches!(lv.get(l), LNode::Max(..)) { 2 } else { 3 });
            level_tokens(lv, a, out);
            level_tokens(lv, b, out);
        }
        LNode::Param(n) => out.extend([4, n.0]),
        LNode::MVar(i) => out.extend([5, i]),
    }
}

/// Lean's `DeltaStepResult`.
enum Step {
    Eq,
    Unknown,
    Cont(Expr, Expr),
    /// Different after the step: the terms it reached.
    Diff(Expr, Expr),
}

impl Meta {
    #[cfg(feature = "meta-profile")]
    fn profile_defeq(&self, t: Expr, s: Expr, entry: bool) -> super::profile::Scope {
        super::profile::enter(match (self.st.ex.has_any_mvar(t) || self.st.ex.has_any_mvar(s),
            self.st.ex.has_fvar(t) || self.st.ex.has_fvar(s), t == s) {
            (true, _, true) => if entry { "is_def_eq.mvar.same" } else { "defeq.mvar.same" },
            (true, _, false) => if entry { "is_def_eq.mvar.distinct" } else { "defeq.mvar.distinct" },
            (false, true, true) => if entry { "is_def_eq.fvar.same" } else { "defeq.fvar.same" },
            (false, true, false) => if entry { "is_def_eq.fvar.distinct" } else { "defeq.fvar.distinct" },
            (false, false, true) => if entry { "is_def_eq.no_vars.same" } else { "defeq.no_vars.same" },
            (false, false, false) => if entry { "is_def_eq.no_vars.distinct" } else { "defeq.no_vars.distinct" },
        })
    }

    // Entry points.

    /// `isDefEq`: unify, keeping assignments only on success.
    pub fn is_def_eq(&mut self, t: Expr, s: Expr) -> R<bool> {
        let _clock = crate::clock::enter(crate::clock::Work::DefEq);
        #[cfg(feature = "meta-profile")]
        let _scope = self.profile_defeq(t, s, true);
        // Lean's `isExprDefEq` resets the permanent cache on every call: a result without metavariables in `t` and
        // `s` can still depend on metavariables in their free variables' types. Closed problems keep theirs.
        self.caches.clear_defeq_per_call();
        let context = self.defeq_context.replace(super::DefEqContext { lhs: t, rhs: s, local: self.lctx });
        let result = self.checkpoint_defeq(true, |m| m.defeq(t, s));
        self.defeq_context = context;
        result
    }
    /// Lean's `configKey`: what defeq results depend on beyond the terms, namely the configuration flags,
    /// transparency, `zetaDelta` and structure eta.
    pub(crate) fn defeq_config_key(&self) -> u64 {
        self.cfg.bits() as u64
            | (self.transparency as u64) << 32
            | (self.zeta_delta as u64) << 40
            | (self.eta_struct as u64) << 41
            | (self.at_matcher as u64) << 42
            | ((self.level_assign_depth != self.depth) as u64) << 43
            | (self.opts.defeq_options_key() as u64) << 44
    }
    /// Lean's `mkDefEqCacheKey`: the pair in a fixed order, so that `s =?= t` finds `t =?= s`.
    fn defeq_key(&self, t: Expr, s: Expr) -> DefEqKey {
        let cfg = self.defeq_config_key();
        if t.0 <= s.0 { (t, s, cfg) } else { (s, t, cfg) }
    }
    /// Like `is_def_eq`, treating stuck problems as failure.
    pub fn is_def_eq_ok(&mut self, t: Expr, s: Expr) -> bool {
        self.is_def_eq(t, s).unwrap_or(false)
    }

    pub fn checkpoint_defeq(&mut self, may_postpone: bool, f: impl FnOnce(&mut Self) -> R<bool>) -> R<bool> {
        let saved = self.save();
        if !self.dq.transient.is_empty() {
            self.dq.transient.clear();
        }
        let mut postponed = std::mem::take(&mut self.postponed);
        let r = f(self);
        match r {
            Ok(true) => match self.process_postponed_cfg(may_postpone) {
                Ok(true) => {
                    if self.postponed.is_empty() {
                        self.postponed = postponed;
                    } else if !postponed.is_empty() {
                        drop(saved);
                        let mut newp = self.postponed.take_vec();
                        let mut all = postponed.take_vec();
                        all.append(&mut newp);
                        self.postponed = super::PostponedList::from_vec(all);
                    }
                    Ok(true)
                }
                Ok(false) => {
                    self.restore(saved);
                    Ok(false)
                }
                Err(e) => {
                    self.restore_after(saved, &e);
                    Err(e)
                }
            },
            Ok(false) => {
                self.restore(saved);
                Ok(false)
            }
            Err(e) => {
                self.restore_after(saved, &e);
                Err(e)
            }
        }
    }
    pub(crate) fn process_postponed_cfg(&mut self, may_postpone: bool) -> R<bool> {
        Ok(self.retry_postponed_cfg(may_postpone)?.is_ok())
    }

    pub(crate) fn retry_postponed_cfg(&mut self, may_postpone: bool) -> R<Result<(), super::levels::PostponedFailure>> {
        let result = self.retry_postponed(may_postpone)?;
        if may_postpone || self.cfg.in_tc || self.cfg.univ_approx
            || !matches!(result, Err(super::levels::PostponedFailure::Stuck)) {
            return Ok(result);
        }
        self.cfg.univ_approx = true;
        let result = self.retry_postponed(false);
        self.cfg.univ_approx = false;
        result
    }

    /// Lean's `useEtaStruct`: whether structure eta applies to the structure `induct`.
    pub(crate) fn use_eta_struct(&self, induct: Name) -> bool {
        self.eta_struct && !(self.cfg.eta_not_classes && self.info.is_class(induct))
    }

    /// Lean's `withExactInstancesConfig` (`t` instances) and, through `with_at_least`, `withImplicitConfig` and
    /// `withInferTypeConfig`: transparency `t` with `beta`, `iota`, `zeta`, `zetaHave` and `zetaDelta` on and
    /// `proj := .yesWithDelta`.
    fn with_trans<X>(&mut self, t: T, f: impl FnOnce(&mut Self) -> X) -> X {
        let old = self.transparency;
        self.transparency = t;
        let cfg = self.cfg;
        self.cfg = cfg.full_reduction();
        let r = if self.zeta_delta { f(self) } else { self.with_zeta_delta(true, Default::default(), f) };
        self.cfg = cfg;
        self.transparency = old;
        r
    }
    /// Lean's `withImplicitConfig`: at least `implicit` transparency, the raise traced.
    pub(crate) fn with_implicit_config<X>(&mut self, f: impl FnOnce(&mut Self) -> X) -> X {
        let old = self.transparency;
        if old < T::Implicit {
            self.trace_leaf(super::trace::Class::IsDefEqTransparency, |_| format!("raising transparency {} → implicit", old.lean_name()).into());
        }
        self.with_at_least(T::Implicit, f)
    }

    pub(crate) fn with_at_least<X>(&mut self, t: T, f: impl FnOnce(&mut Self) -> X) -> X {
        let t = self.transparency.max(t);
        self.with_trans(t, f)
    }

    /// Lean's `withInferTypeConfig` also enables structure eta for classes.
    pub(super) fn with_infer_type_config<X>(&mut self, f: impl FnOnce(&mut Self) -> X) -> X {
        let eta_not_classes = self.cfg.eta_not_classes;
        self.cfg.eta_not_classes = false;
        let r = self.with_at_least(T::Default, |m| m.with_eta_struct(true, f));
        self.cfg.eta_not_classes = eta_not_classes;
        r
    }

    // Function information.

    pub fn fun_info(&mut self, f: Expr, nargs: usize) -> R<FunInfo> {
        // The information depends on a constant's levels only through which binder types are propositions, and
        // an unassigned universe metavariable is never known to be zero, like a parameter: such heads share the
        // information of the head with a canonical parameter in their place.
        let f = match self.st.get(f) {
            E::Const(c, us) if self.st.lv.list_flags(us) & crate::level::HAS_MVAR != 0 => {
                let us = self.instantiate_levels(us);
                let p = self.st.lv.param(self.k.fun_info_param);
                let mut v: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(us));
                for l in &mut v {
                    *l = self.st.lv.replace_mvars(*l, p);
                }
                self.st.cnst(c, &v)
            }
            _ => f,
        };
        let key = (f, nargs as u32);
        let cacheable = !self.st.ex.has_any_mvar(f);
        if cacheable && let Some(fi) = self.dq.fun_info.get(&key) {
            return Ok(fi.clone());
        }
        let ckey = match self.st.get(f) {
            E::Const(c, us) if cacheable && !self.is_hidden(c) => {
                let mut toks = Vec::new();
                for &l in self.st.lv.list_get(us) {
                    level_tokens(&self.st.lv, l, &mut toks);
                }
                Some((c, toks, nargs as u32))
            }
            _ => None,
        };
        if let Some(k) = &ckey
            && let Some((fi, found)) = self.dq.const_fun_info.get(k)
            && self.shared_readable(found)
        {
            let fi = fi.clone();
            self.dq.fun_info.insert(key, fi.clone());
            return Ok(fi);
        }
        let fi = Arc::new(self.compute_fun_info(f, nargs)?);
        if cacheable {
            self.dq.fun_info.insert(key, fi.clone());
        }
        if let Some(k) = ckey {
            self.dq.const_fun_info.insert(k, (fi.clone(), self.found.clone()));
        }
        Ok(fi)
    }
    /// `getFunInfoAux`: errors inferring the types it inspects are its own.
    fn compute_fun_info(&mut self, f: Expr, nargs: usize) -> R<Vec<ParamInfo>> {
        let ft = self.infer(f)?;
        let saved = self.lctx;
        let old = self.transparency;
        self.transparency = self.transparency.max(T::Default);
        let r = self.fun_info_params(ft, nargs);
        self.transparency = old;
        self.lctx = saved;
        r
    }
    fn fun_info_params(&mut self, mut ft: Expr, nargs: usize) -> R<Vec<ParamInfo>> {
        let mut out: Vec<ParamInfo> = Vec::with_capacity(nargs);
        let mut fvars: Vec<u32> = Vec::new();
        let mut ho: Vec<u32> = Vec::new();
        // The binders of `ft` refer to `hs[start..]`, substituted into each domain and, when reducing, the body.
        let mut hs: Vec<Expr> = Vec::new();
        let mut start = 0;
        while out.len() < nargs {
            if !matches!(self.st.get(ft), E::Pi(..)) {
                ft = self.st.instantiate_rev(ft, &hs[start..]);
                start = hs.len();
                let t2 = self.whnf(ft)?;
                if !matches!(self.st.get(t2), E::Pi(..)) {
                    break;
                }
                ft = t2;
            }
            let E::Pi(x, bi, d, b) = self.st.get(ft) else { break };
            let d = self.st.instantiate_rev(d, &hs[start..]);
            let dep_ho = !ho.is_empty() && ho.iter().any(|&h| self.mentions_fvar(d, h));
            let class = self.is_class(d)?;
            let is_inst = class.is_some() && !bi.is_explicit();
            let is_prop = self.is_prop(d)?;
            let h = self.push_local_raw(x, d, None, bi);
            let hid = self.fvar_id(h);
            out.push(ParamInfo { bi, is_prop, is_inst, ho_out: false, dep_ho_out: dep_ho });
            if is_inst
                && let Some(c) = class
                && let Some(ci) = self.info.classes.get(&c)
                && !ci.out_params.is_empty()
            {
                let outs = ci.out_params.to_vec();
                let (_, args) = self.st.app_args(d);
                for (i, &a) in args.iter().enumerate() {
                    if outs.contains(&(i as u32))
                        && let E::FVar(y) = self.st.get(a)
                        && let Some(idx) = fvars.iter().position(|&z| z == y)
                    {
                        let at = self.infer(a)?;
                        let at = self.whnf(at)?;
                        if matches!(self.st.get(at), E::Pi(..)) {
                            out[idx].ho_out = true;
                            ho.push(y);
                        }
                    }
                }
            }
            fvars.push(hid);
            hs.push(h);
            ft = b;
        }
        Ok(out)
    }
    pub fn mentions_fvar_pub(&self, e: Expr, x: u32) -> bool {
        self.mentions_fvar(e, x)
    }
    fn mentions_fvar(&self, e: Expr, x: u32) -> bool {
        if !self.st.has_fvar(e) {
            return false;
        }
        match self.st.get(e) {
            E::FVar(y) => self.st.same_fvar(x, y),
            E::App(f, a) => self.mentions_fvar(f, x) || self.mentions_fvar(a, x),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => self.mentions_fvar(t, x) || self.mentions_fvar(b, x),
            E::Let(_, t, v, b, _) => self.mentions_fvar(t, x) || self.mentions_fvar(v, x) || self.mentions_fvar(b, x),
            E::Proj(_, _, y) | E::MData(_, y) => self.mentions_fvar(y, x),
            _ => false,
        }
    }

    // Helpers on metavariables.

    pub(crate) fn is_abstracted_unassigned_mvar(&self, mut e: Expr) -> bool {
        loop {
            match self.st.get(e) {
                E::Lam(_, _, _, b) => e = b,
                E::App(f, _) => e = f,
                E::MVar(m) => return !self.is_read_only_or_synthetic_opaque(m) && !self.is_assigned(m),
                _ => return false,
            }
        }
    }
    pub(crate) fn eta_expanded(&mut self, e: Expr) -> Option<Expr> {
        // `fun xs => f xs` → `f`.
        let mut n = 0;
        let mut b = e;
        while let E::Lam(_, _, _, body) = self.st.get(b) {
            b = body;
            n += 1;
        }
        if n == 0 {
            return Some(e);
        }
        let (f, args) = self.st.app_args(b);
        if args.len() < n {
            return None;
        }
        let k = args.len() - n;
        for (i, &a) in args[k..].iter().enumerate() {
            if self.st.get(a) != E::BVar((n - 1 - i) as u32) {
                return None;
            }
        }
        let g = self.st.apps(f, &args[..k]);
        if self.st.ex.lbr(g) > n as u32 - n as u32 && self.st.ex.lbr(g) > 0 {
            return None;
        }
        Some(g)
    }
    pub(crate) fn is_eta_unassigned_mvar(&mut self, e: Expr) -> bool {
        match self.eta_expanded(e) {
            Some(x) => match self.st.get(x) {
                E::MVar(m) => !self.is_read_only_or_synthetic_opaque(m) && !self.is_assigned(m),
                _ => false,
            },
            None => false,
        }
    }
    fn mvar_assignable(&self, e: Expr) -> bool {
        match self.st.get(e) {
            E::MVar(m) => !self.is_read_only_or_synthetic_opaque(m),
            _ => false,
        }
    }
    /// Lean's `MVarId.isReadOnlyOrSyntheticOpaque`: from an outer depth, or synthetic opaque unless
    /// `assignSyntheticOpaque` is set.
    pub(crate) fn is_read_only_or_synthetic_opaque(&self, m: u32) -> bool {
        !self.is_assignable(m) || (self.mvars[m as usize].kind == MKind::SyntheticOpaque && !self.cfg.assign_synthetic_opaque)
    }
    fn mvar_is_assigned(&self, e: Expr) -> bool {
        match self.st.get(e) {
            E::MVar(m) => self.is_assigned(m),
            _ => false,
        }
    }

    fn try_synth_pending(&mut self, e: Expr) -> R<bool> {
        match self.get_stuck_mvar(e)? {
            Some(m) => self.synth_pending(m),
            None => Ok(false),
        }
    }

    // Arguments.

    fn defeq_args(&mut self, f: Expr, a1: &[Expr], a2: &[Expr]) -> R<bool> {
        if a1.len() != a2.len() {
            return Ok(false);
        }
        let fi = self.fun_info(f, a1.len())?;
        let mut post_impl: SmallVec<[usize; 8]> = SmallVec::new();
        let mut post_ho: SmallVec<[usize; 8]> = SmallVec::new();
        let tracing = self.trace_enabled(super::trace::Class::IsDefEq)
            || self.trace_enabled(super::trace::Class::IsDefEqTransparency);
        for (i, info) in fi.iter().enumerate() {
            let (x, y) = (a1[i], a2[i]);
            if !tracing && x == y && !self.st.has_mvar(x) {
                continue;
            }
            if info.dep_ho_out || info.ho_out {
                post_ho.push(i);
            } else if info.bi.is_explicit() {
                if info.is_prop && !self.is_abstracted_unassigned_mvar(x) && !self.is_abstracted_unassigned_mvar(y) {
                    continue;
                }
                if !self.defeq(x, y)? {
                    return Ok(false);
                }
            } else if self.is_eta_unassigned_mvar(x) || self.is_eta_unassigned_mvar(y) {
                let ok = if self.opts.respect_transparency && (info.bi == BI::Inst || self.opts.implicit_bump) {
                    self.with_implicit_config(|m| m.defeq(x, y))?
                } else {
                    self.defeq(x, y)?
                };
                if !ok {
                    return Ok(false);
                }
            } else {
                if info.is_prop && !self.is_abstracted_unassigned_mvar(x) && !self.is_abstracted_unassigned_mvar(y) {
                    continue;
                }
                post_impl.push(i);
            }
        }
        for i in fi.len()..a1.len() {
            if !self.defeq(a1[i], a2[i])? {
                return Ok(false);
            }
        }
        for i in post_impl {
            let (x, y) = (a1[i], a2[i]);
            if fi[i].bi == BI::Inst {
                self.try_synth_pending(x)?;
                self.try_synth_pending(y)?;
            }
            let ok = if !self.opts.respect_transparency {
                self.with_infer_type_config(|m| m.defeq(x, y))?
            } else if fi[i].bi == BI::Inst || self.opts.implicit_bump {
                self.with_implicit_config(|m| m.defeq(x, y))?
            } else {
                self.defeq(x, y)?
            };
            if !ok {
                return Ok(false);
            }
        }
        for i in post_ho {
            let (x, y) = (a1[i], a2[i]);
            let ok = if self.opts.respect_transparency && (fi[i].is_inst || self.opts.implicit_bump) {
                self.with_implicit_config(|m| m.defeq(x, y))?
            } else if !self.opts.respect_transparency && fi[i].is_inst {
                self.with_infer_type_config(|m| m.defeq(x, y))?
            } else {
                self.defeq(x, y)?
            };
            if !ok {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Binders.

    fn defeq_binding(&mut self, a: Expr, b: Expr) -> R<bool> {
        let key = (a, b, self.lctx, self.defeq_config_key(), self.depth, self.level_assign_depth);
        self.sync_reducibility();
        let state = self.state_id();
        if self.can_unfold_custom.is_none()
            && let Some(&(cached_state, r, let_mvar)) = self.caches.binding.get(&key)
            && cached_state == state
        {
            self.whnf_let_mvar |= let_mvar;
            return Ok(r);
        }
        let np = self.postponed.len();
        let outer = std::mem::replace(&mut self.whnf_let_mvar, false);
        let saved = self.lctx;
        let r = self.defeq_binding_go(a, b, saved, &mut Vec::new(), &mut Vec::new());
        self.lctx = saved;
        let let_mvar = self.whnf_let_mvar;
        self.whnf_let_mvar |= outer;
        if self.can_unfold_custom.is_none()
            && self.state_id() == state
            && self.postponed.len() == np
            && let Ok(r) = r
        {
            self.caches.binding.insert(key, (state, r, let_mvar));
        }
        r
    }
    /// Lean's `isDefEqBindingAux`: the binders as locals of `base`, then `isDefEqBindingDomain`.
    fn defeq_binding_go(&mut self, a: Expr, b: Expr, base: super::Ctx, fvars: &mut Vec<Expr>, ds2: &mut Vec<Expr>) -> R<bool> {
        match (self.st.get(a), self.st.get(b)) {
            (E::Pi(n, _, d1, b1), E::Pi(_, _, d2, b2)) | (E::Lam(n, _, d1, b1), E::Lam(_, _, d2, b2)) => {
                crate::units::unit(crate::units::Path::Defeq);
                let d1 = self.st.instantiate_rev(d1, fvars);
                let d2 = self.st.instantiate_rev(d2, fvars);
                // Lean's `mkLocalDecl`: the default binder info, whatever the binder's.
                let x = self.push_local_raw(n, d1, None, BI::Default);
                fvars.push(x);
                ds2.push(d2);
                self.defeq_binding_go(b1, b2, base, fvars, ds2)
            }
            _ => {
                // `isDefEqBindingDomain`: a binder whose domains agree and whose type is a class is a local instance
                // for the remaining domains and the bodies (`withNewLocalInstance`).
                for (i, &x) in fvars.iter().enumerate() {
                    let id = self.fvar_id(x);
                    let xt = self.fvars[id as usize].ty;
                    if !self.defeq(xt, ds2[i])? {
                        return Ok(false);
                    }
                    if self.is_class(xt)?.is_some() {
                        self.fvars[id as usize].inst = true;
                        let mut c = base;
                        for &y in fvars.iter() {
                            c = self.push_node_pub(c, self.fvar_id(y));
                        }
                        self.lctx = c;
                    }
                }
                let a2 = self.st.instantiate_rev(a, fvars);
                let b2 = self.st.instantiate_rev(b, fvars);
                self.defeq(a2, b2)
            }
        }
    }

    // Assignment.

    pub(crate) fn check_types_and_assign(&mut self, mvar: Expr, v: Expr) -> R<bool> {
        self.trace_node_before(super::trace::Class::AssignCheckTypes, |me| {
            let (mt, vt) = (me.infer(mvar)?, me.infer(v)?);
            Ok(crate::md!["(", mvar, " : ", mt, ") := (", v, " : ", vt, ")"])
        }, |me| me.check_types_and_assign_core(mvar, v))
    }

    fn check_types_and_assign_core(&mut self, mvar: Expr, v: Expr) -> R<bool> {
        let E::MVar(m) = self.st.get(mvar) else {
            self.trace_leaf(super::trace::Class::AssignCheckTypes, |_| "metavariable expected".into());
            return Ok(false);
        };
        let mt = self.mvar_ty(m);
        if self.opts.respect_instance_search_types && self.mvars[m as usize].instance_typed {
            // The value must have the instance's type up to instances transparency, or be the synthesized
            // instance (`backward.isDefEq.respectTransparency.instanceSearchTypes`).
            let v = self.instantiate_mvars(v);
            if self.spine_mvars_admissible(v) {
                let vt = self.infer(v)?;
                if self.check_types_for_instance_typed(mt, vt, v)? {
                    if !self.is_assigned(m) {
                        self.assign(m, v);
                    }
                    return Ok(true);
                }
            }
            return self.checkpoint_defeq(true, |me| {
                if !me.synth_pending(m)? {
                    return Ok(false);
                }
                let inst = me.instantiate_mvars(mvar);
                me.defeq(v, inst)
            });
        }
        let vt = self.infer(v)?;
        let ok = if self.respect_transparency_at_types() {
            self.with_implicit_config(|me| me.defeq(mt, vt))?
        } else {
            self.with_infer_type_config(|me| me.defeq(mt, vt))?
        };
        if ok {
            if !self.is_assigned(m) {
                self.assign(m, v);
            }
            Ok(true)
        } else {
            Ok(false)
        }
    }
    /// `fullApproxDefEq`: `approxDefEq` with the constant approximation too.
    pub fn full_approx_def_eq(&mut self, t: Expr, s: Expr) -> R<bool> {
        let old = self.cfg;
        self.cfg.fo_approx = true;
        self.cfg.ctx_approx = true;
        self.cfg.quasi_pattern_approx = true;
        self.cfg.const_approx = true;
        let r = self.is_def_eq(t, s);
        self.cfg = old;
        r
    }
    pub(crate) fn respect_transparency_at_types(&self) -> bool {
        self.opts.respect_transparency && self.opts.respect_transparency_types
    }
    /// Lean's `checkTypesForInstanceTypedMVarAssignment`.
    fn check_types_for_instance_typed(&mut self, mt: Expr, vt: Expr, v: Expr) -> R<bool> {
        if self.with_trans(T::Instances, |me| me.defeq(mt, vt))? {
            return Ok(true);
        }
        if !matches!(self.st.get(mt), E::Pi(..)) {
            return Ok(false);
        }
        let t = if self.respect_transparency_at_types() { T::Implicit } else { T::Default };
        if !self.with_at_least(t, |me| me.defeq(mt, vt))? {
            return Ok(false);
        }
        let saved = self.lctx;
        let r = (|| {
            let (xs, body) = self.forall_telescope(mt);
            let vx = self.st.apps(v, &xs);
            let vxt = self.infer(vx)?;
            self.with_trans(T::Instances, |me| me.defeq(body, vxt))
        })();
        self.lctx = saved;
        r
    }
    fn mvar_admissible(&self, m: u32) -> bool {
        if let Some(d) = self.dassign.get(&m) {
            return self.mvar_admissible(d.pending);
        }
        // `isInstanceTyped <||> isReadOnlyOrSyntheticOpaque`.
        let d = &self.mvars[m as usize];
        d.instance_typed || d.depth != self.depth || d.kind == MKind::SyntheticOpaque && !self.cfg.assign_synthetic_opaque
    }
    /// Lean's `spineMVarsAdmissible`.
    pub(crate) fn spine_mvars_admissible(&self, e: Expr) -> bool {
        if !self.st.has_mvar(e) {
            return true;
        }
        match self.st.get(e) {
            E::MVar(m) => self.mvar_admissible(m),
            E::App(f, _) => self.spine_mvars_admissible(f),
            E::Lam(_, _, _, b) => self.spine_mvars_admissible(b),
            E::Let(_, _, v, b, _) => self.spine_mvars_admissible(v) && self.spine_mvars_admissible(b),
            E::Proj(_, _, x) => self.spine_mvars_admissible(x),
            E::MData(_, x) => self.spine_mvars_admissible(x),
            _ => true,
        }
    }

    /// The value to assign to `?m` such that `?m fvars := v`, with scope and occurs checks.
    pub(crate) fn check_assignment(&mut self, m: u32, fvars: &[Expr], v: Expr) -> R<Option<Expr>> {
        for &x in fvars {
            let xt = self.infer(x)?;
            if self.occurs_mvar(m, xt) {
                return Ok(None);
            }
        }
        if !self.st.has_mvar(v) && !self.st.has_fvar(v) {
            return Ok(Some(v));
        }
        let decl_lctx = self.mvars[m as usize].lctx;
        let fv: Vec<u32> = fvars.iter().map(|&x| self.fvar_id(x)).collect();
        let has_ctx_locals = fv.iter().any(|&x| self.local_fvar(decl_lctx, x).is_some());
        let mut seen = self.st.pool.take();
        let quick = self.ca_quick(m, decl_lctx, &fv, has_ctx_locals, v, &mut seen);
        self.st.pool.give(seen);
        let r = if quick {
            Ok(v)
        } else {
            let v = self.instantiate_mvars(v);
            let mut cache = self.take_map();
            let r = self.ca_check(m, decl_lctx, &fv, has_ctx_locals, v, &mut cache);
            self.give_map(cache);
            r
        };
        match r {
            Ok(v) => {
                if self.type_occurs(m, v) {
                    return Ok(None);
                }
                Ok(Some(v))
            }
            Err(CA::Fail) | Err(CA::OutOfScope) => Ok(None),
            Err(CA::Ex(e)) => Err(e),
        }
    }

    /// Lean's `occursCheck` with the result expressed as occurrence. Follow assignments
    /// in the original expression, including arguments a beta reduction would discard.
    pub fn occurs_mvar(&mut self, needle: u32, root: Expr) -> bool {
        if !self.st.has_mvar(root) {
            return false;
        }
        let mut seen = self.take_set();
        let mut pending: smallvec::SmallVec<[Expr; 32]> = smallvec::smallvec![root];
        let mut found = false;
        while let Some(e) = pending.pop() {
            if !self.st.has_mvar(e) || !seen.insert(e) {
                continue;
            }
            match self.st.get(e) {
                E::MVar(id) => {
                    if id == needle {
                        found = true;
                        break;
                    }
                    if let Some(value) = self.assignment(id) {
                        pending.push(value);
                    } else if let Some(delayed) = self.dassign.get(&id) {
                        pending.push(self.st.mvar(delayed.pending));
                    }
                }
                E::App(f, a) => pending.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => pending.extend([b, t]),
                E::Let(_, t, v, b, _) => pending.extend([b, v, t]),
                E::Proj(_, _, x) | E::MData(_, x) => pending.push(x),
                _ => {}
            }
        }
        self.give_set(seen);
        found
    }

    /// Whether `m` occurs in the type of a metavariable of `v`.
    fn type_occurs(&mut self, m: u32, v: Expr) -> bool {
        if !self.st.has_mvar(v) {
            return false;
        }
        let ms = self.st.expr_mvars([v]);
        for n in ms {
            let t = self.mvar_ty(n);
            if self.occurs_mvar(m, t) {
                return true;
            }
        }
        false
    }
    /// `CheckAssignmentQuick`: whether `ca_check` would return `e` itself without assigning, by checks alone.
    /// A let-bound free variable outside the context, a metavariable with a delayed assignment and
    /// one whose context needs restricting are left to `ca_check`.
    fn ca_quick(&self, m: u32, lctx: super::Ctx, fvars: &[u32], hcl: bool, e: Expr, seen: &mut TCache) -> bool {
        let has_mvar = self.st.has_mvar(e);
        if !has_mvar && (!self.st.has_fvar(e) || self.dq.assignment_scopes.get(lctx, e.0) == Some(true))
            || seen.get(e, 0).is_some()
        {
            return true;
        }
        let ok = match self.st.get(e) {
            E::App(f, a) => self.ca_quick(m, lctx, fvars, hcl, f, seen) && self.ca_quick(m, lctx, fvars, hcl, a, seen),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                self.ca_quick(m, lctx, fvars, hcl, t, seen) && self.ca_quick(m, lctx, fvars, hcl, b, seen)
            }
            E::Let(_, t, v, b, _) => {
                self.ca_quick(m, lctx, fvars, hcl, t, seen)
                    && self.ca_quick(m, lctx, fvars, hcl, v, seen)
                    && self.ca_quick(m, lctx, fvars, hcl, b, seen)
            }
            E::Proj(_, _, x) | E::MData(_, x) => self.ca_quick(m, lctx, fvars, hcl, x, seen),
            E::FVar(x) => {
                self.ctx_contains(lctx, x)
                    || (self.fvars[x as usize].val.is_none() || self.fvars[x as usize].nondep) && fvars.contains(&x)
            }
            E::MVar(n) => {
                n != m
                    && !hcl
                    && self.assignment(n).is_none()
                    && !self.dassign.contains_key(&n)
                    && self.is_sub_prefix(self.mvars[n as usize].lctx, lctx, fvars)
            }
            _ => true,
        };
        if ok {
            seen.put(e, 0, e);
            // Success without extra variables certifies membership in the context itself. It remains
            // valid across assignments and backtracking, since this term contains no expression mvars.
            if !has_mvar && fvars.is_empty() { self.dq.assignment_scopes.put(lctx, e.0, true); }
        }
        ok
    }

    fn ca_check(
        &mut self,
        m: u32,
        lctx: super::Ctx,
        fvars: &[u32],
        hcl: bool,
        e: Expr,
        cache: &mut FxHashMap<Expr, Expr>,
    ) -> Result<Expr, CA> {
        if !self.st.has_mvar(e) && !self.st.has_fvar(e) {
            return Ok(e);
        }
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let r = match self.st.get(e) {
            E::Proj(s, i, x) => {
                let x2 = self.ca_check(m, lctx, fvars, hcl, x, cache)?;
                self.st.mk(E::Proj(s, i, x2))
            }
            E::MData(kv, x) => {
                let x2 = self.ca_check(m, lctx, fvars, hcl, x, cache)?;
                self.st.mdata(kv, x2)
            }
            E::Lam(x, bi, t, b) => {
                let t2 = self.ca_check(m, lctx, fvars, hcl, t, cache)?;
                let b2 = self.ca_check(m, lctx, fvars, hcl, b, cache)?;
                self.st.lam(x, bi, t2, b2)
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.ca_check(m, lctx, fvars, hcl, t, cache)?;
                let b2 = self.ca_check(m, lctx, fvars, hcl, b, cache)?;
                self.st.pi(x, bi, t2, b2)
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.ca_check(m, lctx, fvars, hcl, t, cache)?;
                let v2 = self.ca_check(m, lctx, fvars, hcl, v, cache)?;
                let b2 = self.ca_check(m, lctx, fvars, hcl, b, cache)?;
                self.st.mk(E::Let(x, t2, v2, b2, nd))
            }
            E::FVar(x) => {
                if let Some(local) = self.local_fvar(lctx, x) {
                    self.st.fvar(local)
                } else if let Some(v) = self.fvar_let_val(x) {
                    self.ca_check(m, lctx, fvars, hcl, v, cache)?
                } else if let Some(i) = self.st.fvar_pos(fvars, x) {
                    self.st.fvar(fvars[i])
                } else {
                    return Err(CA::OutOfScope);
                }
            }
            E::MVar(n) => self.ca_mvar(m, lctx, fvars, hcl, n, cache)?,
            E::App(..) => match self.ca_app(m, lctx, fvars, hcl, e, cache) {
                Ok(r) => r,
                Err(CA::Fail) | Err(CA::OutOfScope) if self.st.is_head_beta_target(e) => {
                    let e2 = self.st.head_beta(e);
                    self.ca_app(m, lctx, fvars, hcl, e2, cache)?
                }
                Err(x) => return Err(x),
            },
            _ => e,
        };
        cache.insert(e, r);
        Ok(r)
    }
    /// Lean's `checkMVar`. `cache` is the run's (`CheckAssignmentM`'s state), shared by the checks of an assigned
    /// metavariable's value and of a restricted one's type.
    fn ca_mvar(&mut self, m: u32, lctx: super::Ctx, fvars: &[u32], hcl: bool, n: u32, cache: &mut FxHashMap<Expr, Expr>) -> Result<Expr, CA> {
        let e = self.st.mvar(n);
        if n == m {
            return Err(CA::Fail);
        }
        if let Some(v) = self.assignment(n) {
            return self.ca_check(m, lctx, fvars, hcl, v, cache);
        }
        if hcl {
            return Err(CA::Fail);
        }
        if let Some(d) = self.dassign.get(&n) {
            let p = self.st.mvar(d.pending);
            if self.occurs_mvar(m, p) {
                return Err(CA::Fail);
            }
        }
        let nl = self.mvars[n as usize].lctx;
        if self.is_sub_prefix(nl, lctx, fvars) {
            return Ok(e);
        }
        if self.mvars[n as usize].depth != self.depth || self.mvars[n as usize].kind == MKind::SyntheticOpaque {
            return Err(CA::Fail);
        }
        if !(self.cfg.ctx_approx && self.is_sub_prefix(lctx, nl, &[])) {
            return Err(CA::Fail);
        }
        // Restrict ?n's context to ?m's (plus fvars that do not depend on erased ones).
        let nfv = self.ctx_fvars(nl);
        let mut erase: Vec<u32> = Vec::new();
        for x in nfv {
            if self.local_fvar(lctx, x).is_some() {
                continue;
            }
            if self.st.fvar_pos(fvars, x).is_some() {
                let t = self.fvars[x as usize].ty;
                if self.depends_on_any(t, &erase) {
                    erase.push(x);
                }
            } else {
                erase.push(x);
            }
        }
        let new_lctx = self.ctx_erase(nl, &erase);
        let nt = self.mvar_ty(n);
        let nt = self.ca_check(m, lctx, fvars, hcl, nt, cache)?;
        let nm = self.new_mvar_in(nt, new_lctx, MKind::Natural, Name::ANON);
        let nsa = self.mvars[n as usize].num_scope_args;
        if let E::MVar(k) = self.st.get(nm) {
            self.mvars[k as usize].num_scope_args = nsa;
        }
        self.assign(n, nm);
        Ok(nm)
    }
    /// Lean's `LocalContext.isSubPrefixOf`: `a`'s variables, but for `extra`, are in `b` in their order.
    pub(super) fn is_sub_prefix(&self, mut a: super::Ctx, mut b: super::Ctx, extra: &[u32]) -> bool {
        // Reverse subsequence matching follows the contexts' persistent tails and stops at a shared prefix.
        while a.0 != 0 && a != b {
            let an = self.ctx_nodes[a.0 as usize];
            if self.st.fvar_pos(extra, an.fvar).is_some() {
                a = an.prev;
                continue;
            }
            if b.0 < self.fvars[self.st.fvar_root(an.fvar) as usize].home.0 { return false; }
            loop {
                if b.0 == 0 { return false; }
                let bn = self.ctx_nodes[b.0 as usize];
                b = bn.prev;
                if self.st.same_fvar(an.fvar, bn.fvar) { break; }
            }
            a = an.prev;
        }
        true
    }
    fn ca_app(
        &mut self,
        m: u32,
        lctx: super::Ctx,
        fvars: &[u32],
        hcl: bool,
        e: Expr,
        cache: &mut FxHashMap<Expr, Expr>,
    ) -> Result<Expr, CA> {
        let (f, args) = self.st.app_args(e);
        if matches!(self.st.get(f), E::MVar(_))
            && self.cfg.ctx_approx
            && args.iter().all(|&a| matches!(self.st.get(a), E::FVar(_)))
        {
            let f2 = self.ca_check(m, lctx, fvars, hcl, f, cache)?;
            let mut out = Vec::with_capacity(args.len());
            let mut oos = false;
            for &a in &args {
                match self.ca_check(m, lctx, fvars, hcl, a, cache) {
                    Ok(a2) => out.push(a2),
                    Err(CA::OutOfScope) => {
                        oos = true;
                        break;
                    }
                    Err(x) => return Err(x),
                }
            }
            if !oos {
                return Ok(self.st.apps(f2, &out));
            }
            let E::MVar(fm) = self.st.get(f2) else { return Err(CA::OutOfScope) };
            if self.is_delayed(fm) {
                return Err(CA::OutOfScope);
            }
            let et = self.infer(e).map_err(CA::Ex)?;
            // Lean's `check eType` runs in the same `CheckAssignmentM`: its cache already maps an out-of-scope
            // application this check restricted to a constant function, which the type may mention.
            let mt = self.ca_check(m, lctx, fvars, hcl, et, cache)?;
            let nm = self.new_mvar_in(mt, lctx, MKind::Natural, Name::ANON);
            if self.assign_to_const_fun(f2, args.len(), nm).map_err(CA::Ex)? {
                return Ok(nm);
            }
            return Err(CA::OutOfScope);
        }
        let f2 = self.ca_check(m, lctx, fvars, hcl, f, cache)?;
        let mut out = Vec::with_capacity(args.len());
        for &a in &args {
            out.push(self.ca_check(m, lctx, fvars, hcl, a, cache)?);
        }
        Ok(self.st.apps(f2, &out))
    }
    fn assign_to_const_fun(&mut self, mvar: Expr, nargs: usize, v: Expr) -> R<bool> {
        let E::MVar(m) = self.st.get(mvar) else { return Ok(false) };
        let mt = self.mvar_ty(m);
        let saved = self.lctx;
        let r = (|| {
            let xs = self.forall_bounded(mt, nargs)?;
            if xs.len() != nargs {
                return Ok(false);
            }
            let lam = self.mk_lambda(&xs, v)?;
            let Some(lam) = self.check_assignment(m, &[], lam)? else { return Ok(false) };
            self.check_types_and_assign(mvar, lam)
        })();
        self.lctx = saved;
        r
    }
    /// Introduce up to `n` binders of `t` (whnf-ing as needed) as locals.
    pub fn forall_bounded(&mut self, mut t: Expr, n: usize) -> R<Vec<Expr>> {
        let mut xs = Vec::new();
        while xs.len() < n {
            if !matches!(self.st.get(t), E::Pi(..)) {
                let t2 = self.whnf(t)?;
                if !matches!(self.st.get(t2), E::Pi(..)) {
                    break;
                }
                t = t2;
            }
            let E::Pi(x, bi, d, b) = self.st.get(t) else { break };
            let h = self.push_local_raw(x, d, None, bi);
            xs.push(h);
            t = self.st.instantiate1(b, h);
        }
        Ok(xs)
    }

    fn fo_approx_aux(&mut self, mvar: Expr, args: &[Expr], v: Expr) -> R<bool> {
        match self.st.get(v) {
            E::MData(_, x) => self.fo_approx_aux(mvar, args, x),
            E::App(f, a) => {
                if args.is_empty() {
                    return Ok(false);
                }
                if !self.defeq(*args.last().unwrap(), a)? {
                    return Ok(false);
                }
                let lhs = self.st.apps(mvar, &args[..args.len() - 1]);
                self.defeq(lhs, f)
            }
            _ => Ok(false),
        }
    }
    fn fo_approx(&mut self, mvar: Expr, args: &[Expr], v: Expr) -> R<bool> {
        if !self.cfg.fo_approx {
            return Ok(false);
        }
        let mut v = v;
        loop {
            self.trace_leaf(super::trace::Class::IsDefEqFoApprox, |_| {
                let mut parts = vec![crate::meta::msg_data::MsgData::Expr(mvar), " [".into()];
                for (i, &a) in args.iter().enumerate() {
                    if i > 0 { parts.push(", ".into()); }
                    parts.push(crate::meta::msg_data::MsgData::Expr(a));
                }
                parts.extend(["] := ".into(), crate::meta::msg_data::MsgData::Expr(v)]);
                crate::meta::msg_data::MsgData::Compose(parts)
            });
            v = self.st.head_beta(v);
            if self.checkpoint_defeq(true, |me| me.fo_approx_aux(mvar, args, v))? {
                return Ok(true);
            }
            match self.unfold_definition(v)? {
                Some(v2) => v = v2,
                None => return Ok(false),
            }
        }
    }
    pub(crate) fn assign_const(&mut self, mvar: Expr, nargs: usize, v: Expr) -> R<bool> {
        let E::MVar(m) = self.st.get(mvar) else { return Ok(false) };
        let mt = self.mvar_ty(m);
        let saved = self.lctx;
        let r = (|| {
            let xs = self.forall_bounded(mt, nargs)?;
            if xs.len() != nargs {
                return Ok(false);
            }
            let Ok(lam) = self.mk_lambda_with_let_deps(&xs, v) else { return Ok(false) };
            match self.check_assignment(m, &[], lam)? {
                None => Ok(false),
                Some(lam) => self.check_types_and_assign(mvar, lam),
            }
        })();
        self.lctx = saved;
        r
    }
    pub(crate) fn const_approx(&mut self, mvar: Expr, args: &[Expr], prefix: usize, v: Expr) -> R<bool> {
        let E::MVar(m) = self.st.get(mvar) else { return Ok(false) };
        let nsa = self.mvars[m as usize].num_scope_args as usize;
        if nsa != args.len() && !self.cfg.const_approx {
            return Ok(false);
        }
        if prefix == 0 {
            return self.assign_const(mvar, args.len(), v);
        }
        // Abstract the pattern prefix, then the suffix as constant.
        let mt = self.mvar_ty(m);
        let saved = self.lctx;
        let r = (|| {
            let t = self.instantiate_forall(mt, &args[..prefix])?;
            let suffix = args.len() - prefix;
            let ys = self.forall_bounded(t, suffix)?;
            if ys.len() != suffix {
                return self.assign_const(mvar, args.len(), v);
            }
            // Lean builds every candidate with `mkLambdaFVarsWithLetDeps` (eta-reduced, with let dependencies); where
            // that fails it falls back to the constant function.
            // `defaultCase` assigns the constant function of the original value.
            let v0 = v;
            let Ok(mut v) = self.mk_lambda_with_let_deps(&ys, v) else { return self.assign_const(mvar, args.len(), v0) };
            let mut pre: SmallVec<[Expr; 16]> = SmallVec::from_slice(&args[..prefix]);
            loop {
                if let Some(vn) = self.check_assignment(m, &pre, v)?
                    && let Ok(vn2) = self.mk_lambda_with_let_deps(&pre, vn)
                {
                    let lctx = self.mvars[m as usize].lctx;
                    let has_ctx = pre.iter().any(|&a| self.local_fvar(lctx, self.fvar_id(a)).is_some());
                    let ok = if has_ctx { self.is_type_correct(vn2) && self.check_types_and_assign(mvar, vn2)? } else { self.check_types_and_assign(mvar, vn2)? };
                    if ok {
                        return Ok(true);
                    }
                }
                match pre.pop() {
                    None => return self.assign_const(mvar, args.len(), v0),
                    Some(x) => match self.mk_lambda_with_let_deps(&[x], v) {
                        Ok(v2) => v = v2,
                        Err(_) => return self.assign_const(mvar, args.len(), v0),
                    },
                }
            }
        })();
        self.lctx = saved;
        r
    }
    pub fn instantiate_forall(&mut self, mut t: Expr, args: &[Expr]) -> R<Expr> {
        for &a in args {
            if !matches!(self.st.get(t), E::Pi(..)) {
                t = self.whnf(t)?;
            }
            let E::Pi(_, _, _, b) = self.st.get(t) else { return Err(Ex::error("function expected")) };
            t = self.st.instantiate1(b, a);
        }
        Ok(t)
    }
    /// Lean's `isTypeCorrect`.
    pub fn is_type_correct(&mut self, e: Expr) -> bool {
        self.check(e).is_ok()
    }
    /// Type-check `e` (Lean's `Meta.check`, at its default transparency `all`).
    pub fn check(&mut self, e: Expr) -> R<()> {
        let mut seen = self.take_set();
        let r = self.with_transparency(super::Transparency::All, |m| m.check_go(e, &mut seen));
        self.give_set(seen);
        r
    }
    fn check_go(&mut self, e: Expr, seen: &mut super::mpool::ExprSet) -> R<()> {
        if !seen.insert(e) {
            return Ok(());
        }
        match self.st.get(e) {
            E::App(..) => {
                let (f, args) = self.st.app_args(e);
                self.check_go(f, seen)?;
                let mut ft = None;
                for (i, &a) in args.iter().enumerate() {
                    self.check_go(a, seen)?;
                    let fty = match ft {
                        Some(ty) => ty,
                        None => self.infer(f)?,
                    };
                    let fty = self.whnf(fty)?;
                    let E::Pi(_, _, d, b) = self.st.get(fty) else { return Err(Ex::error("function expected")) };
                    let at = self.infer(a)?;
                    if !self.is_def_eq(d, at)? {
                        // `throwAppTypeMismatch` of the partial application and the argument.
                        let fa = self.st.apps(f, &args[..i]);
                        let args = vec![self.instantiate_mvars(fa), self.instantiate_mvars(a)];
                        let msg = super::Msg::Throw { lean: super::LeanThrow::AppTypeMismatch, args };
                        // In the local context it was thrown in, as `throwError`'s `addMessageContext` captures it.
                        let ctx = super::projection::DiagnosticReader::capture(self);
                        let data = crate::elab::lean_meta::StructuredMessage::native(ctx, msg);
                        return Err(Ex::error(super::ErrMsg::from("Application type mismatch".to_string()).with_structure(data)));
                    }
                    // `checkApp` infers each partial application's type, which `instantiateBetaRevRange` beta-reduces
                    // where an argument lands at an application's head.
                    ft = Some(self.instantiate_beta_rev(b, &[a]));
                }
                Ok(())
            }
            E::Const(c, us) => {
                // `checkConstant`.
                let n = self.st.lv.list_get(us).len();
                match self.find(c) {
                    Some(k) if k.lparams.len() == n => Ok(()),
                    Some(_) => Err(Ex::error("incorrect number of universe levels")),
                    None => {
                        let text = format!("Unknown constant `{}`", self.st.names.display(c));
                        let msg = super::Msg::Throw { lean: super::LeanThrow::UnknownConstant(c), args: Vec::new() };
                        let ctx = super::projection::DiagnosticReader::capture(self);
                        let data = crate::elab::lean_meta::StructuredMessage::native(ctx, msg);
                        Err(Ex::error(super::ErrMsg::from(text).with_structure(data)))
                    }
                }
            }
            E::Proj(_, _, x) => {
                self.check_go(x, seen)?;
                // `checkProj`: no data out of a proof.
                let xt = self.infer(x)?;
                let xt = self.whnf(xt)?;
                let pt = self.infer(e)?;
                if self.is_prop(xt)? && !self.is_prop(pt)? {
                    return Err(Ex::error("invalid projection"));
                }
                Ok(())
            }
            E::Lam(..) | E::Pi(..) | E::Let(..) => {
                let saved = self.lctx;
                let r = self.check_binder_body(e, seen);
                self.lctx = saved;
                r
            }
            E::MData(_, x) => self.check_go(x, seen),
            _ => Ok(()),
        }
    }

    /// Open the telescope, then check its declarations and body in the extended context.
    /// Lean's `checkAux` shares one cache across telescopes. Opened binders have
    /// distinct free variables, while shared closed terms keep their identity.
    fn check_binder_body(&mut self, e: Expr, seen: &mut super::mpool::ExprSet) -> R<()> {
        let forall = matches!(self.st.get(e), E::Pi(..));
        let (locals, body) = if forall {
            self.forall_telescope(e)
        } else {
            let mut locals = Vec::new();
            let mut body = e;
            loop {
                match self.st.get(body) {
                    E::Lam(x, bi, d, b) => {
                        let d = self.st.instantiate_rev(d, &locals);
                        locals.push(self.push_local(x, d, None, bi, false));
                        body = b;
                    }
                    E::Let(x, t, v, b, nd) => {
                        let t = self.st.instantiate_rev(t, &locals);
                        let v = self.st.instantiate_rev(v, &locals);
                        locals.push(self.push_local(x, t, Some(v), BI::Default, nd));
                        body = b;
                    }
                    _ => break,
                }
            }
            let body = self.st.instantiate_rev(body, &locals);
            (locals, body)
        };
        for x in locals {
            let id = self.fvar_id(x);
            let ty = self.fvars[id as usize].ty;
            let value = self.fvar_val(id);
            self.get_level(ty)?;
            self.check_go(ty, seen)?;
            if let Some(value) = value {
                let vt = self.infer(value)?;
                if !self.is_def_eq(ty, vt)? {
                    return Err(Ex::error("let declaration type mismatch"));
                }
                self.check_go(value, seen)?;
            }
        }
        if forall {
            self.get_level(body)?;
        }
        self.check_go(body, seen)
    }

    /// Lean's `processAssignment`: `?m a₁ … aₙ =?= v` by assigning `?m`, which is unassigned.
    fn process_assignment(&mut self, mvar_app: Expr, v: Expr) -> R<bool> {
        self.trace_node_before(super::trace::Class::Assign, |_| Ok(crate::md![mvar_app, " := ", v]),
            |me| me.process_assignment_core(mvar_app, v))
    }

    fn process_assignment_core(&mut self, mvar_app: Expr, v: Expr) -> R<bool> {
        let (mvar, mut args) = self.st.app_args(mvar_app);
        let E::MVar(m) = self.st.get(mvar) else { return Ok(false) };
        let lctx = self.mvars[m as usize].lctx;
        let mut i = 0;
        let use_fo = |me: &mut Self, args: &[Expr], i: usize| -> R<bool> {
            if me.fo_approx(mvar, args, v)? {
                return Ok(true);
            }
            me.const_approx(mvar, args, i, v)
        };
        while i < args.len() {
            let mut a = args[i];
            if self.st.has_mvar(self.st.app_fn(a)) {
                a = self.instantiate_mvars(a);
            }
            // `simpAssignmentArgAux`: metadata removed and let variables zeta-expanded.
            loop {
                match self.st.get(a) {
                    E::MData(_, x) => a = x,
                    E::FVar(x) => match self.fvar_let_val(x) {
                        Some(val) => a = val,
                        None => break,
                    },
                    _ => break,
                }
            }
            args[i] = a;
            match self.st.get(a) {
                E::FVar(x) => {
                    if args[..i].iter().any(|&arg| matches!(self.st.get(arg), E::FVar(y) if self.st.same_fvar(x, y))) {
                        return use_fo(self, &args, i);
                    }
                    if self.local_fvar(lctx, x).is_some() && !self.cfg.quasi_pattern_approx {
                        return use_fo(self, &args, i);
                    }
                    i += 1;
                }
                _ => return use_fo(self, &args, i),
            }
        }
        let v = self.instantiate_mvars(v);
        if self.st.app_fn(v) == mvar {
            return use_fo(self, &args, i);
        }
        match self.check_assignment(m, &args, v)? {
            None => use_fo(self, &args, i),
            Some(v2) => {
                self.trace_leaf(super::trace::Class::AssignBeforeMkLambda, |_| {
                    // `{mvar} {args} := {v}`, the arguments as Lean shows an array (`MessageData.ofList`).
                    let mut parts = vec![super::msg_data::MsgData::Expr(mvar), " [".into()];
                    for (k, &a) in args.iter().enumerate() {
                        if k != 0 { parts.push(", ".into()); }
                        parts.push(super::msg_data::MsgData::Expr(a));
                    }
                    parts.extend(["] := ".into(), super::msg_data::MsgData::Expr(v2)]);
                    super::msg_data::MsgData::Compose(parts)
                });
                let lam = self.mk_lambda_with_let_deps(&args, v2)?;
                let has_ctx = args.iter().any(|&a| self.local_fvar(lctx, self.fvar_id(a)).is_some());
                if has_ctx {
                    if self.is_type_correct(lam) {
                        self.check_types_and_assign(mvar, lam)
                    } else {
                        self.trace_leaf(super::trace::Class::AssignTypeError, |_| crate::md![mvar, " := ", lam]);
                        use_fo(self, &args, i)
                    }
                } else {
                    self.check_types_and_assign(mvar, lam)
                }
            }
        }
    }
    /// Lean's `mkLambdaFVarsWithLetDeps`: `fun xs => v`, eta-reduced, with the `let` variables between the first and
    /// the last of `xs` that their types and values depend on bound in place.
    fn mk_lambda_with_let_deps(&mut self, xs: &[Expr], v: Expr) -> R<Expr> {
        if xs.len() <= 1 {
            return self.mk_lambda_eta(xs, v);
        }
        let all = self.ctx_fvars(self.lctx);
        let pos: FxHashMap<u32, usize> = all.iter().enumerate().map(|(i, &y)| (y, i)).collect();
        let ids: Vec<u32> = xs.iter().map(|&x| self.fvar_id(x)).collect();
        let (Some(&start), Some(&stop)) = (pos.get(&ids[0]), pos.get(ids.last().unwrap())) else { return self.mk_lambda_eta(xs, v) };
        // `hasLetDeclsInBetween`: none when the first argument does not come before the last.
        // `LocalDecl.isLet`: a `have` (`nondep`) is not a `let`.
        let is_let = |m: &Self, y: u32| m.fvars[y as usize].val.is_some() && !m.fvars[y as usize].nondep;
        if start >= stop || !all[start + 1..stop].iter().any(|&y| is_let(self, y)) {
            return self.mk_lambda_eta(xs, v);
        }
        let mut set: rustc_hash::FxHashSet<u32> = ids.iter().copied().collect();
        for i in (start + 1..=stop).rev() {
            let y = all[i];
            if set.contains(&y) {
                let d = self.fvars[y as usize].clone();
                self.collect_let_decls(d.ty, start, &pos, &mut set);
                // `LocalDecl.value?`: a `have`'s value is not a dependency.
                if let Some(val) = self.fvar_let_val(y) {
                    self.collect_let_decls(val, start, &pos, &mut set);
                }
            }
        }
        let ys: Vec<Expr> = all[start..=stop].iter().filter(|y| set.contains(y)).map(|&y| self.st.fvar(y)).collect();
        self.mk_lambda_eta(&ys, v)
    }

    /// The `let` variables after position `start` that `e` mentions, added to `set` (`collectLetDeclsFrom`).
    fn collect_let_decls(&mut self, e: Expr, start: usize, pos: &FxHashMap<u32, usize>, set: &mut rustc_hash::FxHashSet<u32>) {
        let e = self.instantiate_mvars(e);
        let mut seen = self.take_set();
        let mut todo: smallvec::SmallVec<[Expr; 32]> = smallvec::smallvec![e];
        while let Some(e) = todo.pop() {
            if !self.st.has_fvar(e) || !seen.insert(e) {
                continue;
            }
            match self.st.get(e) {
                E::FVar(y) => {
                    if self.fvars[y as usize].val.is_some() && !self.fvars[y as usize].nondep && pos.get(&y).is_some_and(|&p| p > start) {
                        set.insert(y);
                    }
                }
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::MData(_, b) | E::Proj(_, _, b) => todo.push(b),
                _ => {}
            }
        }
        self.give_set(seen);
    }

    /// `fun xs => v`, eta-reduced at each binder that is not a `let` (`mkBinding`'s `etaReduce`): after the
    /// metavariables whose context has the binder are made to depend on it, so they block the reduction.
    pub(crate) fn mk_lambda_eta(&mut self, xs: &[Expr], v: Expr) -> R<Expr> {
        let mut r = v;
        for &x in xs.iter().rev() {
            let id = self.fvar_id(x);
            r = self.mk_binding(true, &[id], r, false)?;
            // Eta: `fun x => f x` with `x` not in `f`.
            if self.fvars[id as usize].val.is_none()
                && let E::Lam(_, _, _, b) = self.st.get(r)
                && let E::App(f, a) = self.st.get(b)
                && self.st.get(a) == E::BVar(0)
                && !self.st.has_loose_bvar(f, 0)
            {
                r = self.st.lower_loose(f, 1, 1);
            }
        }
        Ok(r)
    }
    fn process_assignment2(&mut self, mvar_app: Expr, v: Expr) -> R<bool> {
        if self.process_assignment(mvar_app, v)? {
            return Ok(true);
        }
        let v2 = self.whnf(v)?;
        if v2 != v {
            if self.st.expr_eqv(mvar_app, v2) {
                return Ok(true);
            }
            return self.process_assignment(mvar_app, v2);
        }
        Ok(false)
    }

    // Quick checks.

    /// Lean's `consumeLetIfZeta`: unused `let`s consumed as `zeta`, `zetaHave` and `zetaUnused` allow.
    fn consume_let(&mut self, e: Expr) -> Expr {
        if self.cfg.no_zeta && self.cfg.no_zeta_unused {
            return e;
        }
        let nondep = !self.cfg.no_zeta_unused || !self.cfg.no_zeta_have;
        self.consume_unused_let(e, nondep)
    }

    fn quick(&mut self, t: Expr, s: Expr) -> R<LB> {
        let t = self.consume_let(t);
        let s = self.consume_let(s);
        match (self.st.get(t), self.st.get(s)) {
            (a @ (E::Nat(_) | E::BigNat(_) | E::Str(_)), b @ (E::Nat(_) | E::BigNat(_) | E::Str(_))) => {
                Ok(lb(self.st.same_leaf(a, b)))
            }
            (E::Sort(u), E::Sort(v)) => Ok(lb(self.is_level_defeq(u, v)?)),
            (E::Lam(..), E::Lam(..)) | (E::Pi(..), E::Pi(..)) => {
                if eqv(&self.st, t, s) {
                    Ok(LB::True)
                } else {
                    Ok(lb(self.defeq_binding(t, s)?))
                }
            }
            (E::FVar(x), E::FVar(y)) => {
                if self.st.same_fvar(x, y) {
                    Ok(LB::True)
                } else if self.fvars[x as usize].val.is_some() || self.fvars[y as usize].val.is_some() {
                    Ok(LB::Undef)
                } else {
                    self.proof_irrel(t, s)
                }
            }
            _ => self.quick_other(t, s),
        }
    }

    fn eta_eq(&mut self, t: Expr, s: Expr) -> bool {
        matches!(self.st.get(t), E::Lam(..))
            && self.eta_expanded(t).is_some_and(|t| self.st.expr_eqv(t, s))
    }

    fn expand_delayed(&mut self, t: Expr) -> Option<Expr> {
        let f = self.st.app_fn(t);
        let E::MVar(m) = self.st.get(f) else { return None };
        let d = self.dassign.get(&m)?.clone();
        let t2 = self.instantiate_mvars(t);
        if t2 != t {
            return Some(t2);
        }
        if !self.cfg.assign_synthetic_opaque {
            return None;
        }
        let args = self.st.app_args(t).1;
        if args.len() < d.fvars.len() {
            return None;
        }
        let p = self.st.mvar(d.pending);
        Some(self.st.apps(p, &args[d.fvars.len()..]))
    }

    fn pattern_annotation(&self, e: Expr) -> Option<Expr> {
        let E::MData(kv, body) = self.st.get(e) else { return None };
        match self.st.kv_entries(kv) {
            [(k, crate::expr::KVal::Bool(true))] if *k == self.k.inaccessible => Some(body),
            _ if matches!(self.st.kv_get(kv, self.k.pattern_ref), Some(crate::expr::KVal::Syntax(_))) => Some(body),
            _ => None,
        }
    }

    fn quick_other(&mut self, t: Expr, s: Expr) -> R<LB> {
        // Pattern annotations belong to their occurrence. An assignment must not
        // mark an independent occurrence of the same pattern as inaccessible.
        if let Some(body) = self.pattern_annotation(t) {
            return self.quick(body, s);
        }
        if let Some(body) = self.pattern_annotation(s) {
            return self.quick(t, body);
        }
        if eqv(&self.st, t, s) {
            return Ok(LB::True);
        }
        if self.eta_eq(t, s) || self.eta_eq(s, t) {
            return Ok(LB::True);
        }
        let tf = self.st.app_fn(t);
        let sf = self.st.app_fn(s);
        let tm = matches!(self.st.get(tf), E::MVar(_));
        let sm = matches!(self.st.get(sf), E::MVar(_));
        if !tm && !sm {
            return Ok(LB::Undef);
        }
        if self.mvar_is_assigned(tf) {
            let t2 = self.instantiate_mvars(t);
            return self.quick(t2, s);
        }
        if self.mvar_is_assigned(sf) {
            let s2 = self.instantiate_mvars(s);
            return self.quick(t, s2);
        }
        if let Some(t2) = self.expand_delayed(t) {
            return self.quick(t2, s);
        }
        if let Some(s2) = self.expand_delayed(s) {
            return self.quick(t, s2);
        }
        if tm && sm && tf == sf {
            let a1 = self.st.app_args(t).1;
            let a2 = self.st.app_args(s).1;
            return Ok(lb(self.mvar_self(tf, &a1, &a2)?));
        }
        let ta = self.mvar_assignable(tf);
        let sa = self.mvar_assignable(sf);
        let assignable = |b: bool| if b { " [assignable]" } else { " [nonassignable]" };
        self.trace_leaf(super::trace::Class::IsDefEq, |_| crate::md![t, assignable(ta), " =?= ", s, assignable(sa)]);
        if ta && !sa {
            return Ok(lb(self.process_assignment2(t, s)?));
        }
        if !ta && sa {
            return Ok(lb(self.process_assignment2(s, t)?));
        }
        if !ta && !sa {
            match self.proof_irrel(t, s)? {
                LB::True => return Ok(LB::True),
                LB::False => return Ok(LB::False),
                LB::Undef => {
                    if self.cfg.stuck_ex {
                        return Err(Ex::stuck());
                    }
                    return Ok(LB::False);
                }
            }
        }
        // Both assignable.
        if matches!(self.st.get(s), E::MVar(_)) && !matches!(self.st.get(t), E::MVar(_)) {
            if self.checkpoint_defeq(true, |me| me.process_assignment(s, t))? {
                return Ok(LB::True);
            }
            return Ok(lb(self.process_assignment(t, s)?));
        }
        if self.checkpoint_defeq(true, |me| me.process_assignment(t, s))? {
            return Ok(LB::True);
        }
        Ok(lb(self.process_assignment(s, t)?))
    }

    fn mvar_self(&mut self, mvar: Expr, a1: &[Expr], a2: &[Expr]) -> R<bool> {
        if a1.len() != a2.len() {
            return Ok(false);
        }
        if self.defeq_args(mvar, a1, a2)? {
            return Ok(true);
        }
        if !self.mvar_assignable(mvar) {
            return Ok(false);
        }
        let E::MVar(m) = self.st.get(mvar) else { return Ok(false) };
        let nsa = self.mvars[m as usize].num_scope_args as usize;
        if nsa == a1.len() || self.cfg.const_approx {
            let app = self.st.apps(mvar, a1);
            let ty = self.infer(app)?;
            let lctx = self.mvars[m as usize].lctx;
            let aux = self.new_mvar_in(ty, lctx, MKind::Natural, Name::ANON);
            return self.assign_const(mvar, a1.len(), aux);
        }
        Ok(false)
    }

    fn proof_irrel(&mut self, t: Expr, s: Expr) -> R<LB> {
        if self.cfg.no_proof_irrel || !self.is_proof(t)? {
            return Ok(LB::Undef);
        }
        let tt = self.infer(t)?;
        let st = self.infer(s)?;
        let eq = if self.opts.respect_transparency {
            self.defeq(tt, st)
        } else {
            self.with_infer_type_config(|m| m.defeq(tt, st))
        };
        Ok(lb(eq?))
    }

    // The main loop.

    pub fn defeq(&mut self, t: Expr, s: Expr) -> R<bool> {
        #[cfg(feature = "meta-profile")]
        let _scope = self.profile_defeq(t, s, false);
        // `isExprDefEqAuxImpl`'s `withTraceNodeBefore `Meta.isDefEq` "t =?= s"`, around its quick checks too.
        if self.trace_enabled(super::trace::Class::IsDefEq) {
            return self.trace_node_before(super::trace::Class::IsDefEq, |_| Ok(crate::md![t, " =?= ", s]),
                |me| if t == s { Ok(true) } else { me.with_inc_rec_depth(|me| me.defeq_go(t, s)) });
        }
        if t == s {
            return Ok(true);
        }
        // `isExprDefEqAuxImpl`'s `withIncRecDepth`.
        self.with_inc_rec_depth(|me| me.defeq_go(t, s))
    }

    fn defeq_go(&mut self, t: Expr, s: Expr) -> R<bool> {
        crate::units::unit(crate::units::Path::Defeq);
        if !self.tick() {
            return Err(self.limit_error("isDefEq"));
        }
        if self.trace_defeq {
            eprintln!("{:w$}. {} =?= {}", "", crate::pp::pp(self, t, 3), crate::pp::pp(self, s, 3), w = self.defeq_depth);
        }
        match self.quick(t, s)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        match self.proof_irrel(t, s)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        let t2 = self.whnf_core_defeq(t)?;
        let s2 = self.whnf_core_defeq(s)?;
        if t2 != t || s2 != s {
            return self.defeq(t2, s2);
        }
        let t = self.instantiate_mvars(t);
        let s = self.instantiate_mvars(s);
        // Lean's `getDefEqCacheKind`.
        let perm = !self.st.ex.has_any_mvar(t) && !self.st.ex.has_any_mvar(s) && self.can_unfold_custom.is_none();
        let key = self.defeq_key(t, s);
        // In diagnostic mode keep Lean's per-call cache lifetime so we report the
        // reductions from checking a closed pair again in another isDefEq call.
        let closed = perm && !self.opts.diagnostics && !self.st.ex.has_fvar(t) && !self.st.ex.has_fvar(s);
        self.sync_reducibility();
        if closed {
            let stamp = (self.environment_generation, self.aux.revision(), self.exporting);
            if self.caches.closed_stamp != stamp {
                self.caches.closed_stamp = stamp;
                self.caches.defeq_closed.clear();
            }
        }
        let cached = if closed { self.caches.defeq_closed.get(&key) } else if perm { self.caches.defeq.get(&key) } else { self.dq.transient.get(&key) };
        if let Some(&r) = cached {
            return Ok(r);
        }
        let state = self.state_id();
        let local_key = (key, self.lctx, self.depth, self.level_assign_depth);
        if self.can_unfold_custom.is_none()
            && let Some(&(cached_state, r)) = self.caches.defeq_local.values.get(&local_key)
            && cached_state == state
        {
            self.whnf_let_mvar = true;
            return Ok(r);
        }
        let np = self.postponed.len();
        if self.trace_defeq {
            eprintln!("{:w$}{} =?= {}", "", crate::pp::pp(self, t, 6), crate::pp::pp(self, s, 6), w = self.defeq_depth);
        }
        self.defeq_depth += 1;
        let outer = std::mem::replace(&mut self.whnf_let_mvar, false);
        let r = self.expensive(t, s);
        // Unfolding a local let can reveal metavariables whose assignments leave the cache key unchanged.
        let let_mvar = self.whnf_let_mvar;
        self.whnf_let_mvar |= outer;
        self.defeq_depth -= 1;
        if self.trace_defeq {
            eprintln!("{:w$}=> {:?}", "", r, w = self.defeq_depth);
        }
        let r = r?;
        if np == self.postponed.len() {
            if let_mvar {
                if self.can_unfold_custom.is_none() && self.state_id() == state {
                    self.caches.defeq_local.values.insert(local_key, (state, r));
                }
            } else if closed {
                self.caches.defeq_closed.insert(key, r);
            } else if perm {
                self.caches.defeq.insert(key, r);
            } else {
                // Keyed by the terms with the assignments made meanwhile instantiated, so that the key stays valid
                // when they are undone (Lean's `cacheResult`).
                let (t, s) = (self.instantiate_mvars(t), self.instantiate_mvars(s));
                let key = self.defeq_key(t, s);
                self.dq.transient.insert(key, r);
            }
        }
        Ok(r)
    }

    /// Lean's `whnfCoreAtDefEq`: whnfCore with `proj := .yesWithDeltaI`, every projection's structure reduced at most at
    /// instances transparency.
    fn whnf_core_defeq(&mut self, e: Expr) -> R<Expr> {
        if !self.opts.lazy_whnf_core {
            return self.whnf_core(e);
        }
        let cfg = self.cfg;
        self.cfg = Cfg { proj_i: true, proj_none: false, proj_yes: false, ..cfg };
        let r = self.whnf_core(e);
        self.cfg = cfg;
        r
    }

    fn expensive(&mut self, t: Expr, s: Expr) -> R<bool> {
        match self.defeq_eta(t, s)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        match self.defeq_eta(s, t)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        if self.defeq_proj(t, s)? {
            return Ok(true);
        }
        let t2 = self.whnf_core(t)?;
        let s2 = self.whnf_core(s)?;
        if t2 != t || s2 != s {
            return self.defeq(t2, s2);
        }
        match self.defeq_nat(t, s)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        match self.defeq_offset(t, s)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        match self.defeq_delta(t, s)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        if self.eta_struct && (self.eta_struct(t, s)? || self.eta_struct(s, t)?) {
            return Ok(true);
        }
        match (self.st.get(t), self.st.get(s)) {
            (E::Const(c, us), E::Const(d, vs)) => {
                if c == d {
                    self.is_levels_defeq_lists(us, vs)
                } else {
                    Ok(false)
                }
            }
            (E::App(..), E::App(..)) => {
                if self.defeq_app(t, s)? {
                    return Ok(true);
                }
                self.app_fallback(t, s)
            }
            _ => match self.late_special(t, s)? {
                LB::True => Ok(true),
                LB::False => Ok(false),
                LB::Undef => self.on_failure(t, s),
            },
        }
    }

    fn defeq_eta(&mut self, a: Expr, b: Expr) -> R<LB> {
        if matches!(self.st.get(a), E::Lam(..)) && !matches!(self.st.get(b), E::Lam(..)) {
            let bt = self.infer(b)?;
            let bt = self.whnf_d(bt)?;
            if let E::Pi(n, bi, d, _) = self.st.get(bt) {
                let b1 = self.st.lift_loose(b, 0, 1);
                let v0 = self.st.bvar(0);
                let body = self.st.app(b1, v0);
                let b2 = self.st.lam(n, bi, d, body);
                return Ok(lb(self.defeq(a, b2)?));
            }
        }
        Ok(LB::Undef)
    }

    fn defeq_nat(&mut self, s: Expr, t: Expr) -> R<LB> {
        if self.st.has_fvar(s) || self.st.has_mvar(s) || self.st.has_fvar(t) || self.st.has_mvar(t) {
            return Ok(LB::Undef);
        }
        let s2 = self.nat_bin_pub(s)?;
        let t2 = self.nat_bin_pub(t)?;
        match (s2, t2) {
            (Some(a), Some(b)) => Ok(lb(self.defeq(a, b)?)),
            (Some(a), None) => Ok(lb(self.defeq(a, t)?)),
            (None, Some(b)) => Ok(lb(self.defeq(s, b)?)),
            _ => Ok(LB::Undef),
        }
    }

    /// Lean's `evalNat`: the value of a `Nat` expression of literals, `Nat.zero`, `Nat.succ` and the
    /// arithmetic operations at the `Nat` instances (tested structurally), powers whose exponent passes
    /// `check_exponent`.
    pub(crate) fn eval_nat(&mut self, e: Expr) -> Option<BigUint> {
        match self.st.get(e) {
            E::MData(_, x) => return self.eval_nat(x),
            E::Nat(k) => return Some(BigUint::from(k)),
            E::BigNat(_) => return self.nat_value(e),
            E::Const(c, _) => return (c == self.k.nat_zero).then(BigUint::default),
            E::App(..) => {}
            _ => return None,
        }
        let c = self.st.head_const(e)?;
        let k = &self.k;
        // Only the operations below evaluate; the head decides before the spine is read.
        let ops = [k.nat_succ, k.nat_add, k.nat_sub, k.nat_mul, k.nat_div, k.nat_mod, k.nat_pow, k.of_nat, k.add_add, k.sub_sub,
            k.mul_mul, k.div_div, k.mod_mod, k.nat_pow_pow, k.pow_pow, k.hadd, k.hsub, k.hmul, k.hdiv, k.hmod, k.hpow];
        if !ops.contains(&c) {
            return None;
        }
        let (_, args) = self.st.app_args(e);
        let k = &self.k;
        let is = |me: &Self, i: Expr, c: Name| me.st.is_const_of(i, c);
        // `instHOp _ i` with `i` the given instance constant.
        let is_h = |me: &Self, i: Expr, h: Name, c: Name| {
            let (f, xs) = me.st.app_args(i);
            me.st.is_const_of(f, h) && xs.len() == 2 && me.st.is_const_of(xs[1], c)
        };
        let bin = |me: &mut Self, a: Expr, b: Expr| -> Option<(BigUint, BigUint)> { Some((me.eval_nat(a)?, me.eval_nat(b)?)) };
        let (op, a, b) = match args.len() {
            1 if c == k.nat_succ => return Some(self.eval_nat(args[0])? + 1u32),
            2 if c == k.nat_add => ('+', args[0], args[1]),
            2 if c == k.nat_sub => ('-', args[0], args[1]),
            2 if c == k.nat_mul => ('*', args[0], args[1]),
            2 if c == k.nat_div => ('/', args[0], args[1]),
            2 if c == k.nat_mod => ('%', args[0], args[1]),
            2 if c == k.nat_pow => ('^', args[0], args[1]),
            3 if c == k.of_nat => {
                let (f, xs) = self.st.app_args(args[2]);
                return (self.st.is_const_of(f, self.k.inst_of_nat_nat) && xs.len() == 1).then(|| self.eval_nat(args[1])).flatten();
            }
            4 if c == k.add_add && is(self, args[1], k.inst_add_nat) => ('+', args[2], args[3]),
            4 if c == k.sub_sub && is(self, args[1], k.inst_sub_nat) => ('-', args[2], args[3]),
            4 if c == k.mul_mul && is(self, args[1], k.inst_mul_nat) => ('*', args[2], args[3]),
            4 if c == k.div_div && is(self, args[1], k.inst_div_nat) => ('/', args[2], args[3]),
            4 if c == k.mod_mod && is(self, args[1], k.inst_mod_nat) => ('%', args[2], args[3]),
            4 if c == k.nat_pow_pow && is(self, args[1], k.inst_nat_pow_nat) => ('^', args[2], args[3]),
            5 if c == k.pow_pow && {
                let (f, xs) = self.st.app_args(args[2]);
                self.st.is_const_of(f, k.inst_pow_nat) && xs.len() == 2 && self.st.is_const_of(xs[1], k.inst_nat_pow_nat)
            } => ('^', args[3], args[4]),
            6 if c == k.hadd && is_h(self, args[3], k.inst_hadd, k.inst_add_nat) => ('+', args[4], args[5]),
            6 if c == k.hsub && is_h(self, args[3], k.inst_hsub, k.inst_sub_nat) => ('-', args[4], args[5]),
            6 if c == k.hmul && is_h(self, args[3], k.inst_hmul, k.inst_mul_nat) => ('*', args[4], args[5]),
            6 if c == k.hdiv && is_h(self, args[3], k.inst_hdiv, k.inst_div_nat) => ('/', args[4], args[5]),
            6 if c == k.hmod && is_h(self, args[3], k.inst_hmod, k.inst_mod_nat) => ('%', args[4], args[5]),
            6 if c == k.hpow && {
                let (f, xs) = self.st.app_args(args[3]);
                let (g, ys) = if xs.len() == 3 { self.st.app_args(xs[2]) } else { (f, Vec::new().into()) };
                self.st.is_const_of(f, k.inst_hpow) && xs.len() == 3 && self.st.is_const_of(g, k.inst_pow_nat) && ys.len() == 2 && self.st.is_const_of(ys[1], k.inst_nat_pow_nat)
            } => ('^', args[4], args[5]),
            _ => return None,
        };
        if op == '^' {
            let n = self.eval_nat(b)?;
            if !self.check_exponent(&n, true) { return None; }
            return Some(self.eval_nat(a)?.pow(u32::try_from(&n).ok()?));
        }
        let (x, y) = bin(self, a, b)?;
        Some(match op {
            '+' => x + y,
            '-' => if x >= y { x - y } else { BigUint::default() },
            '*' => x * y,
            '/' => if y == BigUint::default() { y } else { x / y },
            _ => if y == BigUint::default() { x } else { x % y },
        })
    }
    /// Lean's `mkNatLit`: `OfNat.ofNat Nat k (instOfNatNat k)`.
    pub(crate) fn mk_nat_lit(&mut self, k: BigUint) -> Expr {
        let raw = self.mk_nat_big(k);
        let nat = self.st.cnst(self.k.nat, &[]);
        let inst = self.st.cnst(self.k.inst_of_nat_nat, &[]);
        let inst = self.st.app(inst, raw);
        let z = crate::level::LevelStore::ZERO;
        let of_nat = self.st.cnst(self.k.of_nat, &[z]);
        self.st.apps(of_nat, &[nat, raw, inst])
    }
    /// Lean's `mkOffset`: `e + k` as `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) e k`, `k`
    /// itself when `e` evaluates to zero.
    pub(crate) fn mk_offset(&mut self, e: Expr, k: u64) -> Expr {
        if k == 0 {
            return e;
        }
        let lit = self.mk_nat_lit(BigUint::from(k));
        if self.eval_nat(e).is_some_and(|v| v == BigUint::default()) {
            return lit;
        }
        crate::core::Core::mk_nat_add(self, e, lit)
    }
    fn defeq_offset(&mut self, s: Expr, t: Expr) -> R<LB> {
        if self.cfg.no_offset {
            return Ok(LB::Undef);
        }
        // Lean's `ifNatExpr`: whether the left side has type `Nat`, assigning no metavariable.
        let left = s;
        let is_nat = move |me: &mut Self, _: Expr| -> R<bool> {
            let ty = me.infer(left)?;
            let nat = me.k.nat;
            let nat = me.st.cnst(nat, &[]);
            Ok(me.new_depth(|me| me.defeq(ty, nat)).unwrap_or(false))
        };
        let so = self.is_nat_offset(s)?;
        // `isOffset? t` only when `s` is an offset or a numeral: its `matchesInstance` unifies at a new depth, where a
        // stuck instance of the search's own throws.
        if so.is_none() && self.eval_nat(s).is_none() {
            return Ok(LB::Undef);
        }
        let to = self.is_nat_offset(t)?;
        match (so, to) {
            (Some((s1, k1)), Some((t1, k2))) => {
                let (a, b) = if k1 == k2 {
                    (s1, t1)
                } else if k1 < k2 {
                    let t3 = self.mk_offset(t1, k2 - k1);
                    (s1, t3)
                } else {
                    let s3 = self.mk_offset(s1, k1 - k2);
                    (s3, t1)
                };
                if !is_nat(self, s)? {
                    return Ok(LB::Undef);
                }
                Ok(lb(self.defeq(a, b)?))
            }
            (Some((s1, k1)), None) => match self.eval_nat(t) {
                Some(v) => {
                    if !is_nat(self, s)? {
                        return Ok(LB::Undef);
                    }
                    if v >= BigUint::from(k1) {
                        let lit = self.mk_nat_lit(v - k1);
                        Ok(lb(self.defeq(s1, lit)?))
                    } else {
                        Ok(LB::False)
                    }
                }
                None => Ok(LB::Undef),
            },
            (None, Some((t1, k2))) => match self.eval_nat(s) {
                Some(v) => {
                    if !is_nat(self, t)? {
                        return Ok(LB::Undef);
                    }
                    if v >= BigUint::from(k2) {
                        let lit = self.mk_nat_lit(v - k2);
                        Ok(lb(self.defeq(lit, t1)?))
                    } else {
                        Ok(LB::False)
                    }
                }
                None => Ok(LB::Undef),
            },
            (None, None) => match (self.eval_nat(s), self.eval_nat(t)) {
                (Some(a), Some(b)) => {
                    if !is_nat(self, s)? {
                        return Ok(LB::Undef);
                    }
                    Ok(lb(a == b))
                }
                _ => Ok(LB::Undef),
            },
        }
    }

    // Lazy delta reduction.

    fn delta_candidate(&mut self, t: Expr) -> Option<(Name, Hints)> {
        let f = self.st.app_fn(t);
        let E::Const(c, _) = self.st.get(f) else { return None };
        self.unfoldable_value(c)?;
        match self.find(c)?.kind {
            Kind::Def { hints, .. } => Some((c, hints)),
            _ => None,
        }
    }

    pub(crate) fn hints_lt(a: Hints, b: Hints) -> bool {
        // Lean's `ReducibilityHints.lt`.
        match (a, b) {
            (Hints::Abbrev, Hints::Abbrev) => false,
            (Hints::Abbrev, _) => true,
            (Hints::Regular(x), Hints::Regular(y)) => x > y,
            (Hints::Regular(_), Hints::Opaque) => true,
            _ => false,
        }
    }

    pub(crate) fn is_non_trivial_regular(&mut self, c: Name) -> bool {
        let Some(ci) = self.find(c) else { return false };
        let Kind::Def { value, hints, .. } = ci.kind else { return false };
        match hints {
            Hints::Regular(d) => {
                if d > 2 {
                    return true;
                }
                // `consumeDefnPreamble`.
                let mut v = value;
                while let E::Lam(_, _, _, b) | E::MData(_, b) = self.st.get(v) {
                    v = b;
                }
                !self.is_simple(v, true)
            }
            Hints::Abbrev => {
                if let Some(p) = self.info.projections.get(&c) {
                    return p.from_class && self.opts.reducible_class_field && self.transparency == T::Reducible;
                }
                false
            }
            Hints::Opaque => false,
        }
    }
    fn is_simple(&self, e: Expr, allow_app: bool) -> bool {
        match self.st.get(e) {
            E::BVar(_) | E::Sort(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) | E::FVar(_) | E::MVar(_) => true,
            E::App(f, a) => self.is_simple(a, false) && self.is_simple(f, allow_app),
            E::Proj(_, _, b) => self.is_simple(b, false),
            E::MData(_, b) => self.is_simple(b, allow_app),
            _ => false,
        }
    }

    fn try_heuristic(&mut self, t: Expr, s: Expr) -> R<bool> {
        let tf = self.st.app_fn(t);
        let sf = self.st.app_fn(s);
        let E::Const(c, us) = self.st.get(tf) else { return Ok(false) };
        let E::Const(_, vs) = self.st.get(sf) else { return Ok(false) };
        if self.const_kind_tag(c) != Some(Kind::DEFINITION) {
            return Ok(false);
        }
        if !self.is_non_trivial_regular(c) && !self.info.matchers.contains_key(&c) && !self.st.has_mvar(t) && !self.st.has_mvar(s) {
            return Ok(false);
        }
        self.record_defeq_heuristic(c);
        let a1 = self.st.app_args(t).1;
        let a2 = self.st.app_args(s).1;
        self.checkpoint_defeq(true, |me| Ok(me.defeq_args(tf, &a1, &a2)? && me.is_levels_defeq_lists(us, vs)?))
    }

    fn unfold_both(&mut self, t: Expr, s: Expr) -> R<LB> {
        match (self.st.get(t), self.st.get(s)) {
            (E::Const(_, us), E::Const(_, vs)) => {
                // Lean's `unfoldBothDefEq`: a failed level comparison is not rolled back.
                if self.is_levels_defeq_lists(us, vs)? {
                    return Ok(LB::True);
                }
                let (Some(t2), Some(s2)) = (self.unfold_definition(t)?, self.unfold_definition(s)?) else { return Ok(LB::Undef) };
                Ok(lb(self.defeq(t2, s2)?))
            }
            (E::App(..), E::App(..)) => {
                if self.try_heuristic(t, s)? {
                    return Ok(LB::True);
                }
                match self.unfold_definition(t)? {
                    None => match self.unfold_definition(s)? {
                        None => Ok(LB::Undef),
                        Some(s2) => Ok(lb(self.defeq(t, s2)?)),
                    },
                    Some(t2) => match self.unfold_definition(s)? {
                        None => Ok(lb(self.defeq(t2, s)?)),
                        Some(s2) => Ok(lb(self.defeq(t2, s2)?)),
                    },
                }
            }
            _ => Ok(LB::False),
        }
    }

    fn same_head(&self, t: Expr, s: Expr) -> bool {
        match (self.st.get(self.st.app_fn(t)), self.st.get(self.st.app_fn(s))) {
            (E::Const(a, _), E::Const(b, _)) => a == b,
            _ => false,
        }
    }

    fn unfold_comparing_heads(&mut self, t: Expr, s: Expr) -> R<LB> {
        match self.unfold_definition(t)? {
            None => match self.unfold_definition(s)? {
                None => Ok(LB::Undef),
                Some(s2) => Ok(lb(self.defeq(t, s2)?)),
            },
            Some(t2) => {
                if self.same_head(t2, s) {
                    return Ok(lb(self.defeq(t2, s)?));
                }
                match self.unfold_definition(s)? {
                    None => Ok(lb(self.defeq(t2, s)?)),
                    Some(s2) => {
                        if self.same_head(t, s2) {
                            Ok(lb(self.defeq(t, s2)?))
                        } else {
                            Ok(lb(self.defeq(t2, s2)?))
                        }
                    }
                }
            }
        }
    }

    fn unfold_defeq(&mut self, th: Hints, sh: Hints, t: Expr, s: Expr) -> R<LB> {
        if !self.st.has_mvar(t) && !self.st.has_mvar(s) {
            if Self::hints_lt(th, sh) {
                return match self.unfold_definition(t)? {
                    Some(t2) => Ok(lb(self.defeq(t2, s)?)),
                    None => self.unfold_comparing_heads(t, s),
                };
            }
            if Self::hints_lt(sh, th) {
                return match self.unfold_definition(s)? {
                    Some(s2) => Ok(lb(self.defeq(t, s2)?)),
                    None => self.unfold_comparing_heads(t, s),
                };
            }
        }
        self.unfold_comparing_heads(t, s)
    }

    fn unfold_reducible(&mut self, tc: Name, th: Hints, sc: Name, sh: Hints, t: Expr, s: Expr) -> R<LB> {
        if self.transparency == T::Reducible {
            return self.unfold_defeq(th, sh, t, s);
        }
        let tr = self.info.red(tc) == crate::info::Red::Reducible;
        let sr = self.info.red(sc) == crate::info::Red::Reducible;
        if tr && !sr {
            return match self.unfold_definition(t)? {
                Some(t2) => Ok(lb(self.defeq(t2, s)?)),
                None => self.unfold_defeq(th, sh, t, s),
            };
        }
        if !tr && sr {
            return match self.unfold_definition(s)? {
                Some(s2) => Ok(lb(self.defeq(t, s2)?)),
                None => self.unfold_defeq(th, sh, t, s),
            };
        }
        self.unfold_defeq(th, sh, t, s)
    }

    fn packed_instance_of(&mut self, c: Name, e: Expr, target: Name) -> R<Option<Expr>> {
        self.eval_packed_instance_of(c, e, target)
    }

    fn unfold_non_proj(&mut self, tc: Name, th: Hints, sc: Name, sh: Hints, t: Expr, s: Expr) -> R<LB> {
        if let Some(t2) = self.packed_instance_of(tc, t, sc)? {
            return Ok(lb(self.defeq(t2, s)?));
        }
        if let Some(s2) = self.packed_instance_of(sc, s, tc)? {
            return Ok(lb(self.defeq(t, s2)?));
        }
        let tp = self.info.projections.contains_key(&tc);
        let sp = self.info.projections.contains_key(&sc);
        match (tp, sp) {
            (true, false) => match self.unfold_definition(s)? {
                Some(s2) => Ok(lb(self.defeq(t, s2)?)),
                None => self.unfold_defeq(th, sh, t, s),
            },
            (false, true) => match self.unfold_definition(t)? {
                Some(t2) => Ok(lb(self.defeq(t2, s)?)),
                None => self.unfold_defeq(th, sh, t, s),
            },
            _ => self.unfold_reducible(tc, th, sc, sh, t, s),
        }
    }

    fn defeq_delta(&mut self, t: Expr, s: Expr) -> R<LB> {
        let ti = self.delta_candidate(t);
        let si = self.delta_candidate(s);
        if self.trace_defeq {
            eprintln!("{:w$}delta {:?} {:?}", "", ti.map(|x| self.st.names.display(x.0)), si.map(|x| self.st.names.display(x.0)), w = self.defeq_depth);
        }
        match (ti, si) {
            (None, None) => Ok(LB::Undef),
            (Some(_), None) => match self.unfold_definition(t)? {
                Some(t2) => Ok(lb(self.defeq(t2, s)?)),
                None => Ok(LB::Undef),
            },
            (None, Some(_)) => match self.unfold_definition(s)? {
                Some(s2) => Ok(lb(self.defeq(t, s2)?)),
                None => Ok(LB::Undef),
            },
            (Some((tc, th)), Some((sc, sh))) => {
                if tc == sc {
                    self.unfold_both(t, s)
                } else {
                    self.unfold_non_proj(tc, th, sc, sh, t, s)
                }
            }
        }
    }

    fn delta_step(&mut self, t: Expr, s: Expr) -> R<Step> {
        let ti = self.delta_candidate(t);
        let si = self.delta_candidate(s);
        let k = |me: &mut Self, t: Expr, s: Expr| -> R<Step> {
            let t = me.whnf_core(t)?;
            let s = me.whnf_core(s)?;
            Ok(match me.quick(t, s)? {
                LB::True => Step::Eq,
                LB::False => Step::Diff(t, s),
                LB::Undef => Step::Cont(t, s),
            })
        };
        let both = |me: &mut Self, t: Expr, s: Expr| -> R<Step> {
            match me.unfold_definition(t)? {
                None => match me.unfold_definition(s)? {
                    None => Ok(Step::Unknown),
                    Some(s2) => k(me, t, s2),
                },
                Some(t2) => match me.unfold_definition(s)? {
                    None => k(me, t2, s),
                    Some(s2) => k(me, t2, s2),
                },
            }
        };
        match (ti, si) {
            (None, None) => Ok(Step::Unknown),
            (Some(_), None) => match self.unfold_definition(t)? {
                Some(t2) => k(self, t2, s),
                None => Ok(Step::Unknown),
            },
            (None, Some(_)) => match self.unfold_definition(s)? {
                Some(s2) => k(self, t, s2),
                None => Ok(Step::Unknown),
            },
            (Some((tc, th)), Some((sc, sh))) => {
                if Self::hints_lt(th, sh) {
                    match self.unfold_definition(t)? {
                        Some(t2) => k(self, t2, s),
                        None => Ok(Step::Unknown),
                    }
                } else if Self::hints_lt(sh, th) {
                    match self.unfold_definition(s)? {
                        Some(s2) => k(self, t, s2),
                        None => Ok(Step::Unknown),
                    }
                } else if tc == sc && self.st.is_app(t) && self.st.is_app(s) && self.try_heuristic(t, s)? {
                    Ok(Step::Eq)
                } else {
                    both(self, t, s)
                }
            }
        }
    }

    /// Lean's isDefEqProjDelta reduces the structures with ordinary whnfCore before
    /// comparing them. Recursing on an inner pair of stuck projections first can
    /// assign a structure metavariable from a field with a different dependent type.
    fn proj_delta(&mut self, t: Expr, s: Expr, i: u32) -> R<bool> {
        let mut t = self.whnf_core(t)?;
        let mut s = self.whnf_core(s)?;
        if self.quick(t, s)? == LB::True {
            return Ok(true);
        }
        loop {
            match self.delta_step(t, s)? {
                Step::Cont(a, b) => {
                    t = a;
                    s = b;
                }
                Step::Eq => return Ok(true),
                Step::Unknown => return self.try_reduce_projs(t, s, i),
                Step::Diff(a, b) => return self.try_reduce_projs(a, b, i),
            }
        }
    }
    fn try_reduce_projs(&mut self, t: Expr, s: Expr, i: u32) -> R<bool> {
        match (self.project_core(t, i)?, self.project_core(s, i)?) {
            (Some(x), Some(y)) => self.defeq(x, y),
            _ => self.defeq(t, s),
        }
    }

    fn defeq_proj(&mut self, t: Expr, s: Expr) -> R<bool> {
        match (self.st.get(t), self.st.get(s)) {
            (E::Proj(m, i, a), E::Proj(n, j, b)) => {
                let from_class = self.info.is_class(m);
                let go = |me: &mut Self| -> R<bool> {
                    if m != n || !me.st.ex.proj_index_eq(i, j) {
                        return Ok(false);
                    }
                    if let Some(i) = i.small()
                        && !me.cfg.in_tc && me.opts.lazy_proj_delta
                    {
                        me.proj_delta(a, b, i)
                    } else {
                        me.defeq(a, b)
                    }
                };
                if from_class { self.with_implicit_config(go) } else { go(self) }
            }
            (E::Proj(sn, ProjIndex::Small(0), x), _) => self.defeq_singleton(sn, x, s),
            (_, E::Proj(sn, ProjIndex::Small(0), x)) => self.defeq_singleton(sn, x, t),
            _ => Ok(false),
        }
    }
    fn defeq_singleton(&mut self, sn: Name, x: Expr, v: Expr) -> R<bool> {
        if self.info.is_class(sn) {
            return Ok(false);
        }
        let Some((ctor, _, nf)) = self.is_structure_like(sn) else { return Ok(false) };
        if nf != 1 {
            return Ok(false);
        }
        let xt = self.infer(x)?;
        let xt = self.whnf(xt)?;
        let (xf, xargs) = self.st.app_args(xt);
        let E::Const(c, us) = self.st.get(xf) else { return Ok(false) };
        if c != sn {
            return Ok(false);
        }
        let x = self.whnf(x)?;
        let f = self.st.app_fn(x);
        if !matches!(self.st.get(f), E::MVar(_)) || !self.mvar_assignable(f) {
            return Ok(false);
        }
        let cf = self.st.cnst_l(ctor, us);
        let app = self.st.apps(cf, &xargs);
        let app = self.st.app(app, v);
        self.process_assignment2(x, app)
    }

    fn eta_struct(&mut self, a: Expr, b: Expr) -> R<bool> {
        let bf = self.st.app_fn(b);
        let E::Const(c, us) = self.st.get(bf) else { return Ok(false) };
        let Some(&Kind::Ctor { induct, nparams, nfields, .. }) = self.find(c).map(|x| &x.kind) else { return Ok(false) };
        let (_, bargs) = self.st.app_args(b);
        if !self.use_eta_struct(induct) {
            return Ok(false);
        }
        let af = self.st.app_fn(a);
        if let E::Const(ac, _) = self.st.get(af)
            && self.const_kind_tag(ac) == Some(Kind::CTOR)
        {
            return Ok(false);
        }
        if (nparams + nfields) as usize != bargs.len() {
            return Ok(false);
        }
        if self.is_structure_like(induct).is_none() {
            return Ok(false);
        }
        // As Lean's `isDefEqEtaStruct`, through the full `isDefEq`: a failed comparison leaves no assignment.
        let at = self.infer(a)?;
        let bt = self.infer(b)?;
        if !self.is_def_eq(at, bt)? {
            return Ok(false);
        }
        self.checkpoint_defeq(true, |me| {
            for i in nparams as usize..bargs.len() {
                let j = (i - nparams as usize) as u32;
                let proj = me.mk_proj_fn(induct, us, &bargs[..nparams as usize], j, a);
                if me.is_proof(proj)? && !me.is_abstracted_unassigned_mvar(bargs[i]) {
                    continue;
                }
                if !me.is_def_eq(proj, bargs[i])? {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    }

    #[inline]
    fn is_levels_defeq_lists(&mut self, us: crate::level::Levels, vs: crate::level::Levels) -> R<bool> {
        if us == vs && (us == crate::level::Levels(0) || (!self.trace_enabled(super::trace::Class::LevelDefEq) && !self.opts.trace_profiler)) {
            return Ok(true);
        }
        let us: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(us));
        let vs: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(vs));
        self.is_levels_defeq(&us, &vs)
    }

    fn defeq_app(&mut self, t: Expr, s: Expr) -> R<bool> {
        let (tf, a1) = self.st.app_args(t);
        let (sf, a2) = self.st.app_args(s);
        if let (E::Const(c, us), E::Const(d, vs)) = (self.st.get(tf), self.st.get(sf))
            && c == d
        {
            return self.checkpoint_defeq(true, |me| Ok(me.defeq_args(tf, &a1, &a2)? && me.is_levels_defeq_lists(us, vs)?));
        }
        self.checkpoint_defeq(true, |me| Ok(me.defeq(tf, sf)? && me.defeq_args(tf, &a1, &a2)?))
    }

    fn unit_like(&mut self, t: Expr, s: Expr) -> R<bool> {
        let tt = self.infer(t)?;
        let tt = self.whnf(tt)?;
        let f = self.st.app_fn(tt);
        let E::Const(c, _) = self.st.get(f) else { return Ok(false) };
        let Some((_, _, nf)) = self.is_structure_like(c) else { return Ok(false) };
        if nf != 0 || !self.use_eta_struct(c) {
            return Ok(false);
        }
        let st = self.infer(s)?;
        self.defeq(tt, st)
    }

    /// Lean's `isDefEqStringLit`: `"…" =?= String.ofList cs` through the literal's constructor form.
    fn defeq_string_lit(&mut self, t: Expr, s: Expr) -> R<LB> {
        let of_list = self.k.string_of_list;
        let is_str = |me: &Self, e: Expr| matches!(me.st.get(e), E::Str(_));
        if is_str(self, t) && self.st.head_const(s) == Some(of_list) {
            let t2 = self.to_ctor_if_lit(t)?;
            return Ok(lb(self.defeq(t2, s)?));
        }
        if self.st.head_const(t) == Some(of_list) && is_str(self, s) {
            let s2 = self.to_ctor_if_lit(s)?;
            return Ok(lb(self.defeq(t, s2)?));
        }
        Ok(LB::Undef)
    }

    fn late_special(&mut self, t: Expr, s: Expr) -> R<LB> {
        if matches!(self.transparency, T::Instances | T::Implicit) {
            let t2 = self.unfold_proj_inst(t)?;
            let s2 = self.unfold_proj_inst(s)?;
            if t2.is_some() || s2.is_some() {
                return Ok(lb(self.defeq(t2.unwrap_or(t), s2.unwrap_or(s))?));
            }
        }
        match self.defeq_string_lit(t, s)? {
            LB::Undef => {}
            r => return Ok(r),
        }
        Ok(if self.unit_like(t, s)? { LB::True } else { LB::Undef })
    }

    fn unstuck(&mut self, e: Expr) -> R<Option<Expr>> {
        if let Some(m) = self.get_stuck_mvar(e)? {
            if self.synth_pending(m)? {
                return Ok(Some(self.instantiate_mvars(e)));
            }
            if self.cfg.stuck_ex && self.mvars[m as usize].depth < self.depth {
                return Err(Ex::stuck());
            }
        }
        Ok(None)
    }

    fn on_failure(&mut self, t: Expr, s: Expr) -> R<bool> {
        self.trace_node_before(super::trace::Class::IsDefEqOnFailure, |_| Ok(crate::md![t, " =?= ", s]), |me| me.on_failure_go(t, s))
    }

    fn on_failure_go(&mut self, t: Expr, s: Expr) -> R<bool> {
        if let Some(t2) = self.unstuck(t)? {
            return self.defeq(t2, s);
        }
        if let Some(s2) = self.unstuck(s)? {
            return self.defeq(t, s2);
        }
        if !self.cfg.no_unification_hints
            && !(self.info.unification_hints.entries.is_empty() && self.unification_hint_scope.is_empty() && self.hint_overlay.is_none())
        {
            return Ok(self.try_unification_hints(t, s)? || self.try_unification_hints(s, t)?);
        }
        Ok(false)
    }

    fn app_fallback(&mut self, t: Expr, s: Expr) -> R<bool> {
        if self.opts.throw_on_stuck_after_app {
            if self.on_failure(t, s)? {
                return Ok(true);
            }
            return match self.late_special(t, s)? {
                LB::True => Ok(true),
                LB::False => Ok(false),
                LB::Undef => self.on_failure(t, s),
            };
        }
        let saved = self.save();
        let r = match self.on_failure(t, s) {
            Ok(b) => Some(b),
            Err(ex) if ex.is_stuck() => {
                self.restore(saved);
                None
            }
            Err(e) => return Err(e),
        };
        if r == Some(true) {
            return Ok(true);
        }
        if self.late_special(t, s)? == LB::True {
            return Ok(true);
        }
        if r.is_none() {
            return Err(Ex::stuck());
        }
        Ok(false)
    }

    pub fn nat_bin_pub(&mut self, e: Expr) -> R<Option<Expr>> {
        self.reduce_nat(e)
    }

    pub fn level_of_type(&mut self, ty: Expr) -> R<Level> {
        self.get_level(ty)
    }
}

enum CA {
    Fail,
    OutOfScope,
    Ex(Ex),
}

impl From<Ex> for CA {
    fn from(e: Ex) -> Self {
        CA::Ex(e)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Store};

    // leap-elab makes closed terms in its lasting segment as it goes; Shomei promotes a declaration's terms when the declaration is kept.
    #[cfg(any())]
    #[test]
    fn literal_equality_survives_persistence() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let numeral = m.st.nat_lit(499);
        let big = m.st.ex.bignats.intern(BigUint::from(u64::MAX) + 1u32);
        let big = m.st.mk(E::BigNat(big));
        let text = m.st.ex.strs.intern("same literal".into());
        let text = m.st.mk(E::Str(text));
        for literal in [numeral, big, text] {
            let persisted = m.st.persist(literal).unwrap();
            assert_eq!(literal, persisted, "a closed term is made persisted");
            assert!(m.is_def_eq(literal, persisted).unwrap());
        }
        let other = m.st.nat_lit(500);
        assert!(!m.is_def_eq(numeral, other).unwrap());
    }

    // leap-elab makes closed terms in its lasting segment as it goes; Shomei promotes a declaration's terms when the declaration is kept.
    #[cfg(any())]
    #[test]
    fn eta_equality_of_read_only_metavariable_survives_persistence() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let nat_name = m.k.nat;
        let type_level = m.st.lv.succ(Level(0));
        let nat_type = m.st.sort(type_level);
        m.env.push(Const { name: nat_name, ty: nat_type, lparams: vec![], kind: Kind::Axiom, unsafe_: false });
        let nat = m.st.cnst(nat_name, &[]);
        let output = m.st.pi(Name::ANON, BI::Default, nat, nat);
        let ty = m.st.pi(Name::ANON, BI::Default, nat, output);
        let f = m.new_mvar(ty, MKind::SyntheticOpaque);
        let numeral = m.st.nat_lit(499);
        let persisted = m.st.persist(numeral).unwrap();
        assert_eq!(numeral, persisted, "a closed term is made persisted");
        let bvar = m.st.bvar(0);
        let body = m.st.apps(f, &[numeral, bvar]);
        let eta = m.st.lam(Name::ANON, BI::Default, nat, body);
        let app = m.st.app(f, persisted);
        assert!(m.is_def_eq(eta, app).unwrap());
        let E::MVar(id) = m.st.get(f) else { unreachable!() };
        assert!(!m.is_assigned(id));
    }

    // leap-elab makes closed terms in its lasting segment as it goes; Shomei promotes a declaration's terms when the declaration is kept.
    #[cfg(any())]
    #[test]
    fn assignment_retry_recognizes_the_same_application_after_persistence() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        m.cfg.fo_approx = false;
        m.cfg.const_approx = false;
        let nat = m.st.cnst(m.k.nat, &[]);
        let ty = m.st.pi(Name::ANON, BI::Default, nat, nat);
        let f = m.new_mvar(ty, MKind::Natural);
        let numeral = m.st.nat_lit(499);
        let original = m.st.app(f, numeral);
        let persisted = m.st.persist(numeral).unwrap();
        let rhs = m.st.app(f, persisted);
        assert_eq!(original, rhs, "a closed argument is made persisted");
        let redex = m.st.lam(Name::ANON, BI::Default, nat, rhs);
        let redex = m.st.app(redex, numeral);
        assert!(m.process_assignment2(original, redex).unwrap());
        let E::MVar(id) = m.st.get(f) else { unreachable!() };
        assert!(!m.is_assigned(id));
    }

    #[test]
    fn out_of_scope_application_types_reuse_the_checks_constant_functions() {
        // `?β := P (?φ i) (?ts i)` with `i` out of `?β`'s scope and `?ts : (j : ι) → C (?φ j)`: `?φ i` becomes a constant
        // function's fresh metavariable, and the type `C (?φ i)` of `?ts i` is checked with that same result.
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let one = m.st.lv.succ(Level(0));
        let ty = m.st.sort(one);
        let ty_to_ty = m.st.pi(Name::ANON, BI::Default, ty, ty);
        let c_name = m.n("C");
        m.env.push(Const { name: c_name, ty: ty_to_ty, lparams: vec![], kind: Kind::Axiom, unsafe_: false });
        let c = m.st.cnst(c_name, &[]);
        let c_b0 = { let b0 = m.st.bvar(0); m.st.app(c, b0) };
        let p_ty = m.st.pi(Name::ANON, BI::Default, c_b0, ty);
        let p_ty = m.st.pi(Name::ANON, BI::Default, ty, p_ty);
        let p_name = m.n("P");
        m.env.push(Const { name: p_name, ty: p_ty, lparams: vec![], kind: Kind::Axiom, unsafe_: false });
        let p = m.st.cnst(p_name, &[]);
        let iota_name = m.n("ι");
        let iota = m.push_local(iota_name, ty, None, BI::Default, false);
        let beta = m.new_mvar(ty, MKind::Natural);
        let i_name = m.n("i");
        let i = m.push_local(i_name, iota, None, BI::Default, false);
        let phi_ty = m.st.pi(Name::ANON, BI::Default, iota, ty);
        let phi = m.new_mvar(phi_ty, MKind::Natural);
        let phi_b0 = { let b0 = m.st.bvar(0); m.st.app(phi, b0) };
        let ts_body = m.st.app(c, phi_b0);
        let ts_ty = m.st.pi(Name::ANON, BI::Default, iota, ts_body);
        let ts = m.new_mvar(ts_ty, MKind::Natural);
        let phi_i = m.st.app(phi, i);
        let ts_i = m.st.app(ts, i);
        let value = m.st.apps(p, &[phi_i, ts_i]);
        assert!(m.is_def_eq(beta, value).unwrap());
        let assigned = m.instantiate_mvars(beta);
        assert!(!m.st.has_fvar(assigned));
    }

    #[test]
    fn checking_binder_telescopes_does_not_copy_each_remaining_body() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let p = m.st.prop();
        let mut body = m.st.bvar(0);
        for _ in 0..256 { body = m.st.lam(Name::ANON, BI::Default, p, body); }
        let before = m.st.ex.local_len();
        let context = m.lctx;
        m.check(body).unwrap();
        assert_eq!(m.lctx, context);
        assert!(m.st.ex.local_len() - before < 1024, "checking opens each binder once");
    }

    #[test]
    fn checking_shares_closed_subterms_across_telescopes() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let shared = m.st.pi(Name::ANON, BI::Default, prop, prop);
        let x = m.st.bvar(0);
        let term = m.st.lam(Name::ANON, BI::Default, shared, x);
        let mut seen = m.take_set();
        m.check_go(term, &mut seen).unwrap();
        let before = m.fvars.len();
        m.check_go(shared, &mut seen).unwrap();
        assert_eq!(m.fvars.len(), before, "the shared domain was already opened and checked");
        m.give_set(seen);
    }

    #[test]
    fn checking_telescopes_instantiates_dependent_domains_and_let_values() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let one = m.st.lv.succ(Level(0));
        let ty = m.st.sort(one);
        let b0 = m.st.bvar(0);
        let b1 = m.st.bvar(1);
        let b2 = m.st.bvar(2);
        let body = m.st.mk(E::Let(Name::ANON, b1, b0, b2, false));
        let body = m.st.pi(Name::ANON, BI::Default, b0, body);
        let body = m.st.lam(Name::ANON, BI::Default, ty, body);
        let context = m.lctx;
        let first = m.fvars.len();
        m.check(body).unwrap();
        assert_eq!(m.lctx, context);
        let alpha = m.st.fvar(first as u32);
        let x = m.st.fvar(first as u32 + 1);
        assert_eq!(m.fvars[first].ty, ty);
        assert_eq!(m.fvars[first + 1].ty, alpha);
        assert_eq!(m.fvars[first + 2].ty, alpha);
        assert_eq!(m.fvars[first + 2].val, Some(x));

        let p = m.st.prop();
        let invalid = m.st.app(p, p);
        let inner = m.st.lam(Name::ANON, BI::Default, p, invalid);
        let outer = m.st.lam(Name::ANON, BI::Default, p, inner);
        assert!(m.check(outer).is_err());
        assert_eq!(m.lctx, context);
    }

    #[test]
    fn checking_rejects_a_let_whose_value_has_another_type() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let bound = m.st.bvar(0);
        let invalid = m.st.mk(E::Let(Name::ANON, prop, prop, bound, false));
        let nested = m.st.lam(Name::ANON, BI::Default, prop, invalid);
        let context = m.lctx;
        for term in [invalid, nested] {
            assert!(m.check(term).is_err());
            assert_eq!(m.lctx, context);
        }
    }

    #[test]
    fn delta_keeps_the_shared_dependency_folded() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let nat = m.st.cnst(m.k.nat, &[]);
        let one = m.st.lv.succ(Level(0));
        let sort = m.st.sort(one);
        m.env.push(Const { name: m.k.nat, lparams: Vec::new(), ty: sort, kind: Kind::Axiom, unsafe_: false });
        let f = m.n("f");
        let g = m.n("g");
        let ty = m.st.pi(Name::ANON, BI::Default, nat, nat);
        let zero = m.st.nat_lit(0);
        let value = m.st.lam(Name::ANON, BI::Default, nat, zero);
        m.env.push(Const { name: f, lparams: Vec::new(), ty, kind: Kind::Def { value, hints: Hints::Regular(1), all: crate::env::Block::Alone, partial: false }, unsafe_: false });
        let f = m.st.cnst(f, &[]);
        let arg = m.st.bvar(0);
        let body = m.st.app(f, arg);
        let value = m.st.lam(Name::ANON, BI::Default, nat, body);
        m.env.push(Const { name: g, lparams: Vec::new(), ty, kind: Kind::Def { value, hints: Hints::Regular(2), all: crate::env::Block::Alone, partial: false }, unsafe_: false });
        let g = m.st.cnst(g, &[]);
        let arg = m.push_local(Name::ANON, nat, None, BI::Default, false);
        let fa = m.st.app(f, arg);
        let ga = m.st.app(g, arg);
        assert!(m.is_def_eq(ga, fa).unwrap());
        assert!(m.syntactic.delta.keys().all(|&(_, app)| app != fa));
    }

    #[test]
    fn let_value_comparisons_follow_assignment_rollback() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let nat = m.st.cnst(m.k.nat, &[]);
        let one = m.st.lv.succ(Level(0));
        let sort = m.st.sort(one);
        m.env.push(Const { name: m.k.nat, lparams: Vec::new(), ty: sort, kind: Kind::Axiom, unsafe_: false });
        let f = m.n("f");
        let ty = m.st.pi(Name::ANON, BI::Default, nat, nat);
        m.env.push(Const { name: f, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false });
        let f = m.st.cnst(f, &[]);
        let value = m.new_mvar(nat, MKind::Natural);
        let E::MVar(id) = m.st.get(value) else { unreachable!() };
        let local = m.push_local(Name::ANON, nat, Some(value), BI::Default, false);
        let zero = m.st.nat_lit(0);
        let one = m.st.nat_lit(1);
        let lhs = m.st.app(f, local);
        let rhs = m.st.app(f, zero);
        let saved = m.save();

        m.assign(id, zero);
        assert!(m.defeq(lhs, rhs).unwrap());
        assert!(!m.caches.defeq_local.values.is_empty());
        m.whnf_let_mvar = false;
        assert!(m.defeq(lhs, rhs).unwrap());
        assert!(m.whnf_let_mvar);

        m.unification_hints_changed();
        assert!(m.caches.defeq_local.values.is_empty());
        assert!(m.defeq(lhs, rhs).unwrap());

        m.restore(saved);
        m.assign(id, one);
        assert!(!m.defeq(lhs, rhs).unwrap());
    }

    #[test]
    fn let_value_comparisons_survive_rolled_back_checkpoint() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let nat = m.st.cnst(m.k.nat, &[]);
        let one_lv = m.st.lv.succ(Level(0));
        let sort = m.st.sort(one_lv);
        m.env.push(Const { name: m.k.nat, lparams: Vec::new(), ty: sort, kind: Kind::Axiom, unsafe_: false });
        let f = m.n("f");
        let ty = m.st.pi(Name::ANON, BI::Default, nat, nat);
        m.env.push(Const { name: f, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false });
        let f = m.st.cnst(f, &[]);
        let value = m.new_mvar(nat, MKind::Natural);
        let E::MVar(id) = m.st.get(value) else { unreachable!() };
        let other = m.new_mvar(nat, MKind::Natural);
        let E::MVar(other_id) = m.st.get(other) else { unreachable!() };
        let local = m.push_local(Name::ANON, nat, Some(value), BI::Default, false);
        let zero = m.st.nat_lit(0);
        let one = m.st.nat_lit(1);
        let lhs = m.st.app(f, local);
        let rhs = m.st.app(f, one);
        let rhs_other = m.st.app(f, zero);
        let saved = m.save();

        m.assign(id, zero);
        let state_before = m.state_id();
        assert!(!m.defeq(lhs, rhs).unwrap());
        assert_eq!(m.state_id(), state_before);

        // A speculative checkpoint that assigns an unrelated metavariable, caches a different key, and rolls back
        // must return to the same state_id and leave the outer defeq_local entry usable.
        let epoch_before = m.assign_epoch;
        let ok = m.checkpoint_defeq(true, |m| {
            m.assign(other_id, one);
            assert!(m.defeq(lhs, rhs_other).unwrap());
            Ok(false)
        }).unwrap();
        assert!(!ok);
        assert!(m.assign_epoch > epoch_before);
        assert_eq!(m.state_id(), state_before);
        let key = (m.defeq_key(lhs, rhs), m.lctx, m.depth, m.level_assign_depth);
        assert_eq!(m.caches.defeq_local.values.get(&key), Some(&(state_before, false)));

        // Rolling back past `id := zero` and assigning `id := one` must NOT reuse the old state_id.
        m.restore(saved);
        m.assign(id, one);
        assert_ne!(m.state_id(), state_before);
        assert!(m.defeq(lhs, rhs).unwrap());
    }

    #[test]
    fn binder_comparisons_follow_assignment_rollback() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let u = m.new_lmvar();
        let p = m.st.prop();
        let body = m.st.sort(u);
        let a = m.st.lam(Name::ANON, BI::Default, p, body);
        let b = m.st.lam(Name::ANON, BI::Default, p, p);
        let saved = m.save();
        assert!(m.defeq(a, b).unwrap());
        m.restore(saved.clone());
        let one = m.st.lv.succ(Level(0));
        assert!(m.is_level_defeq(u, one).unwrap());
        assert!(!m.defeq(a, b).unwrap());
        assert!(!m.defeq(a, b).unwrap());
        m.restore(saved);
        assert!(m.is_level_defeq(u, Level(0)).unwrap());
        assert!(m.defeq(a, b).unwrap());
    }
    #[test]
    fn persistent_sub_prefix_matches_ordered_subsequence() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let p = m.st.prop();
        let mut xs = Vec::new();
        let mut contexts = vec![super::super::Ctx(0)];
        for _ in 0..4 {
            let e = m.push_local_raw(Name::ANON, p, None, BI::Default);
            xs.push(m.fvar_id(e));
            contexts.push(m.lctx);
        }
        for mask in 0..16 {
            for reverse in [false, true] {
                let mut c = super::super::Ctx(0);
                for i in 0..4 {
                    let i = if reverse { 3 - i } else { i };
                    if mask & (1 << i) != 0 { c = m.push_node_pub(c, xs[i]); }
                }
                contexts.push(c);
            }
        }
        for &a in &contexts {
            for &b in &contexts {
                for mask in 0..16 {
                    let extra: Vec<_> = xs.iter().enumerate().filter(|(i, _)| mask & (1 << i) != 0).map(|(_, &x)| x).collect();
                    let av = m.ctx_fvars(a);
                    let bv = m.ctx_fvars(b);
                    let mut next = bv.iter();
                    let expected = av.iter().filter(|x| !extra.contains(x)).all(|x| next.any(|y| x == y));
                    assert_eq!(m.is_sub_prefix(a, b, &extra), expected, "{av:?} {bv:?} {extra:?}");
                    let erased = m.ctx_erase(a, &extra);
                    assert_eq!(m.ctx_fvars(erased), av.iter().copied().filter(|x| !extra.contains(x)).collect::<Vec<_>>());
                }
            }
        }
    }

    #[test]
    fn assignment_scope_memo_preserves_erasure_extra_variables_and_metavariable_checks() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let p = m.st.prop();
        let a = m.push_local_raw(Name::ANON, p, None, BI::Default);
        let ca = m.lctx;
        let b = m.push_local_raw(Name::ANON, p, None, BI::Default);
        let cb = m.lctx;
        let (ai, bi) = (m.fvar_id(a), m.fvar_id(b));
        let erased = m.ctx_erase(cb, &[ai]);
        let e = m.st.app(a, b);
        let mut seen = m.st.pool.take();
        for (ctx, extra, expected) in [
            (cb, vec![], true), (cb, vec![], true),
            (ca, vec![], false), (ca, vec![bi], true), (ca, vec![], false),
            (erased, vec![], false), (erased, vec![ai], true), (erased, vec![], false),
        ] {
            assert_eq!(m.ca_quick(u32::MAX, ctx, &extra, false, e, &mut seen), expected);
            m.st.pool.give(seen); seen = m.st.pool.take();
        }
        let n = m.new_mvar(p, MKind::Natural);
        let E::MVar(ni) = m.st.get(n) else { unreachable!() };
        let t = m.st.app(e, n);
        assert!(m.ca_quick(u32::MAX, cb, &[], false, t, &mut seen));
        m.st.pool.give(seen); seen = m.st.pool.take();
        assert!(!m.ca_quick(ni, cb, &[], false, t, &mut seen));
        m.st.pool.give(seen); seen = m.st.pool.take();
        m.set_assignment(ni, a);
        assert!(!m.ca_quick(u32::MAX, cb, &[], false, t, &mut seen));
        m.st.pool.give(seen);
        assert_eq!(m.dq.assignment_scopes.get(cb, e.0), Some(true));
        m.clear_ctx_membership();
        assert_eq!(m.dq.assignment_scopes.get(cb, e.0), None);
        let mut seen = m.st.pool.take();
        assert!(m.ca_quick(u32::MAX, cb, &[], false, e, &mut seen));
        m.st.pool.give(seen);
        m.reset();
        assert_eq!(m.dq.assignment_scopes.get(cb, e.0), None);
    }

}

/// Lean's `Expr.eqv`, which `==` on terms is: structural equality up to binder names and binder infos. Most pairs
/// differ near the root, which a walk of a few nodes settles; a larger one compares shared subterms once. Each pair of
/// nodes it visits is a unit, as the walk is as long as the terms are deep.
pub(super) fn eqv(st: &crate::env::Store, a: Expr, b: Expr) -> bool {
    if a == b {
        return true;
    }
    let mut budget = 64u32;
    match eqv_small(st, a, b, &mut budget) {
        Some(r) => r,
        None => eqv_go(st, a, b, &mut rustc_hash::FxHashSet::default()),
    }
}

/// `eqv` within `budget` nodes, `None` past it.
fn eqv_small(st: &crate::env::Store, a: Expr, b: Expr, budget: &mut u32) -> Option<bool> {
    if a == b {
        return Some(true);
    }
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    crate::units::unit(crate::units::Path::Eqv);
    if st.ex.properties(a) != st.ex.properties(b) {
        return Some(false);
    }
    Some(match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => eqv_small(st, f, g, budget)? && eqv_small(st, x, y, budget)?,
        (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => {
            eqv_small(st, t, u, budget)? && eqv_small(st, x, y, budget)?
        }
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => {
            eqv_small(st, t, u, budget)? && eqv_small(st, v, w, budget)? && eqv_small(st, x, y, budget)?
        }
        (E::Proj(s, i, x), E::Proj(t, j, y)) => s == t && st.ex.proj_index_eq(i, j) && eqv_small(st, x, y, budget)?,
        (E::MData(k, x), E::MData(l, y)) => k == l && eqv_small(st, x, y, budget)?,
        (x, y) => st.same_leaf(x, y),
    })
}

/// `eqv` below the first node, each pair of shared subterms compared once.
fn eqv_go(st: &crate::env::Store, a: Expr, b: Expr, seen: &mut rustc_hash::FxHashSet<(Expr, Expr)>) -> bool {
    if a == b {
        return true;
    }
    crate::units::unit(crate::units::Path::Eqv);
    if st.ex.properties(a) != st.ex.properties(b) {
        return false;
    }
    if !seen.insert((a, b)) {
        return true;
    }
    match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => eqv_go(st, f, g, seen) && eqv_go(st, x, y, seen),
        (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => {
            eqv_go(st, t, u, seen) && eqv_go(st, x, y, seen)
        }
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => eqv_go(st, t, u, seen) && eqv_go(st, v, w, seen) && eqv_go(st, x, y, seen),
        (E::Proj(s, i, x), E::Proj(t, j, y)) => s == t && st.ex.proj_index_eq(i, j) && eqv_go(st, x, y, seen),
        (E::MData(k, x), E::MData(l, y)) => k == l && eqv_go(st, x, y, seen),
        (x, y) => st.same_leaf(x, y),
    }
}
