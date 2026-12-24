//! Lean's `cbv` evaluator (`Meta/Tactic/Cbv`): a proof-producing evaluator that follows call-by-value evaluation, run as
//! the `pre` and `post` methods of `Sym.Simp`. The pre-pass dispatches on the term's form (projections, `let`s,
//! constants, control flow before the arguments are visited), skipping proofs and literal values; the post-pass
//! evaluates ground arithmetic, then unfolds applications by `@[cbv_eval]` rules, equation theorems, unfold equations
//! or matcher and recursor reduction. Neither pass enters binders.
//!
//! The attributes' data (`@[cbv_opaque]`, `@[cbv_eval]`, cbv simprocs) is the Lean environment's, read from the
//! meta layer once per run.
mod control;
mod ground;

use super::Elab;
use super::sym::rewrite::{Theorems, discharge_none};
use super::sym::simp::{SimpConfig, SimpCx, SymMethods, SymRes};
use super::sym::{SymConfig, SymState};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::discr::{Key, Trie};
use crate::meta::{R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::sync::Arc;

/// `cbv`'s attribute data in the environment.
#[derive(Default)]
pub struct CbvData {
    pub opaque: FxHashSet<Name>,
    /// The theorems of each function's `@[cbv_eval]` rules, in their order.
    pub eval: FxHashMap<Name, Vec<Name>>,
    /// The cbv simprocs by phase (pre, eval, post), indexing `procs`.
    pub trees: [Trie; 3],
    pub procs: Vec<Name>,
}

/// Lean's built-in cbv simprocs, which run natively.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Builtin {
    Ite,
    DIte,
    Decide,
    Cond,
    DecidableRec,
    Or,
    And,
    ArrayGetElem,
    ArrayGetElemOpt,
    StringAppend,
    StringPush,
    StringSingleton,
    StringOfList,
    StringToList,
}

/// A run of the evaluator: its data and the theorems built so far (Lean's `cbvTheoremsLookup` and the
/// `@[cbv_eval]` theorems).
pub struct Cbv {
    pub data: CbvData,
    pub opaque: Arc<FxHashSet<Name>>,
    eqns: RefCell<FxHashMap<Name, Arc<Theorems>>>,
    unfolds: RefCell<FxHashMap<Name, Option<Arc<Theorems>>>>,
    matches: RefCell<FxHashMap<Name, Arc<Theorems>>>,
    evals: RefCell<FxHashMap<Name, Option<Arc<Theorems>>>>,
    /// Lean's built-in cbv simprocs, by declaration name.
    builtins: FxHashMap<Name, Builtin>,
    /// The opaque guard's unfolding predicate at each transparency.
    guards: RefCell<FxHashMap<T, crate::meta::CanUnfold>>,
}

impl<C: Core> SymMethods<C> for Cbv {
    fn pre(&self, el: &mut Elab<C>, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        el.cbv_pre(self, cx, e)
    }
    fn post(&self, el: &mut Elab<C>, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        el.cbv_post(self, cx, e)
    }
}

/// Lean's `Simproc.orElse` chain: the first result other than a plain `.rfl`, context dependence carried.
macro_rules! or_else {
    ($el:expr, $cx:expr, $e:expr, $first:expr $(, $rest:expr)* $(,)?) => {{
        let r: SymRes = $first;
        $(
            let r = match r {
                SymRes::Step { .. } | SymRes::Rfl { done: true, .. } => r,
                SymRes::Rfl { done: false, cd } => ($rest)($el, $cx, $e)?.or_cd(cd),
            };
        )*
        r
    }};
}

impl<C: Core> Elab<C> {
    /// `Leap.cbvData`'s JSON decoded.
    fn cbv_data(&mut self) -> R<CbvData> {
        let json = self.lean_meta_cbv_data()?;
        let v: serde_json::Value = serde_json::from_str(&json).map_err(|e| crate::meta::Ex::error(format!("cbvData: {e}")))?;
        let mut d = CbvData::default();
        let names = |me: &mut Self, v: &serde_json::Value| crate::syntax::name_of_json(&mut me.m.st().names, v);
        for n in v["opaque"].as_array().into_iter().flatten() {
            let n = names(self, n);
            d.opaque.insert(n);
        }
        for e in v["eval"].as_array().into_iter().flatten() {
            let f = names(self, &e[0]);
            let thms: Vec<Name> = e[1].as_array().into_iter().flatten().map(|t| names(self, t)).collect();
            d.eval.insert(f, thms);
        }
        for p in v["simprocs"].as_array().into_iter().flatten() {
            let n = names(self, &p[0]);
            let phase = p[1].as_u64().unwrap_or(2) as usize;
            let mut keys: Vec<Key> = Vec::new();
            for k in p[2].as_array().into_iter().flatten() {
                let s = k.as_str().unwrap_or("other");
                let mut big = std::mem::take(&mut *self.m.info_mut().big_lits);
                let key = crate::meta::discr::parse_key(&mut self.m.st().names, &mut big, s);
                *self.m.info_mut().big_lits = big;
                keys.push(key);
            }
            let i = d.procs.len() as u32;
            d.procs.push(n);
            d.trees[phase.min(2)].insert(&keys, i);
        }
        Ok(d)
    }

    fn cbv_new(&mut self) -> R<Cbv> {
        let data = self.cbv_data()?;
        let opaque = Arc::new(data.opaque.clone());
        let builtins = self.cbv_builtins();
        Ok(Cbv { data, opaque, builtins, eqns: Default::default(), unfolds: Default::default(), matches: Default::default(), evals: Default::default(), guards: Default::default() })
    }

    /// The value of option `key` in scope, as its source literal.
    pub(crate) fn scope_option(&self, key: &str) -> Option<String> {
        self.scope.options.iter().rev().chain(self.project_options.iter().rev())
            .find(|(k, _)| k == key).map(|(_, v)| v.clone())
    }

    fn cbv_config(&self) -> SimpConfig {
        let max_steps = self.scope_option("cbv.maxSteps").and_then(|v| v.parse().ok()).unwrap_or(100_000);
        SimpConfig { max_steps, ..SimpConfig::default() }
    }

    /// Lean's `withCbvOpaqueGuard` around `f` at transparency `tr`: `whnf` unable to unfold `@[cbv_opaque]`
    /// definitions, the others unfolding as `tr` allows (`canUnfoldDefault`).
    pub(super) fn with_cbv_guard<X>(&mut self, cbv: &Cbv, tr: T, f: impl FnOnce(&mut Self) -> X) -> X {
        use crate::info::Red;
        let cached = cbv.guards.borrow().get(&tr).cloned();
        let p = match cached {
            Some(p) => p,
            None => {
                let opaque = cbv.opaque.clone();
                let red = self.m.info().red.clone();
                let p: crate::meta::CanUnfold = Arc::new(move |_: &mut crate::meta::Meta, n: Name| {
                    if opaque.contains(&n) {
                        return false;
                    }
                    let r = red.get(&n).copied().unwrap_or(Red::Semireducible);
                    match tr {
                        T::None => false,
                        T::All => true,
                        T::Default => r != Red::Irreducible,
                        T::Instances => matches!(r, Red::Reducible | Red::InstanceReducible),
                        T::Implicit => matches!(r, Red::Reducible | Red::InstanceReducible | Red::ImplicitReducible),
                        T::Reducible => r == Red::Reducible,
                    }
                });
                cbv.guards.borrow_mut().insert(tr, p.clone());
                p
            }
        };
        let key = self.m.meta_config_key();
        let saved = self.m.enter_meta_config(key, Default::default(), false, false, false, Some(p));
        let old = self.m.transparency();
        self.m.set_transparency(tr);
        let r = f(self);
        self.m.set_transparency(old);
        self.m.exit_meta_config(saved);
        r
    }

    // The passes.

    /// Lean's `cbvPre`.
    fn cbv_pre(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let is_val = self.sym_is_val(cx.sym, e);
        Ok(or_else!(self, cx, e,
            SymRes::rfl(is_val, false),
            |me: &mut Self, _cx: &mut SimpCx<'_, C>, e| -> R<SymRes> { Ok(SymRes::rfl(me.m.is_proof(e)?, false)) },
            |me: &mut Self, cx: &mut SimpCx<'_, C>, e| me.cbv_dispatch(cbv, cx, 0, e),
            |me: &mut Self, cx: &mut SimpCx<'_, C>, e| me.cbv_pre_step(cbv, cx, e),
        ))
    }

    /// Lean's `cbvPost`.
    fn cbv_post(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let r = self.cbv_eval_ground(cx, e)?;
        Ok(or_else!(self, cx, e,
            r,
            |me: &mut Self, cx: &mut SimpCx<'_, C>, e| me.cbv_dispatch(cbv, cx, 1, e),
            |me: &mut Self, cx: &mut SimpCx<'_, C>, e| me.cbv_handle_app(cbv, cx, e),
            |me: &mut Self, cx: &mut SimpCx<'_, C>, e| me.cbv_dispatch(cbv, cx, 2, e),
        ))
    }

    /// Lean's `cbvPreStep`.
    fn cbv_pre_step(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        match self.m.st_ref().get(e) {
            E::Nat(_) | E::BigNat(_) => self.cbv_fold_lit(cx, e),
            E::Str(_) => Ok(SymRes::RFL),
            E::Proj(..) => self.cbv_handle_proj(cbv, cx, e),
            E::Const(..) => {
                let r1 = self.cbv_handle_opaque_const(cbv, cx, e)?;
                self.sym_and_then(cx, e, r1, |me, cx, e| {
                    let r = me.cbv_try_cbv_theorems(cbv, cx, e)?;
                    me.sym_or_else(cx, e, r, |me, cx, e| me.cbv_handle_const(cx, e))
                })
            }
            E::App(..) => {
                let r = self.cbv_try_matcher(cbv, cx, e)?;
                self.sym_or_else(cx, e, r, |me, cx, e| me.cbv_simplify_app_fn(cx, e))
            }
            E::Let(_, _, _, _, nondep) => {
                if nondep {
                    let (b, h) = self.sym_to_beta_app(cx.sym, e)?;
                    Ok(SymRes::step(b, h))
                } else {
                    self.cbv_zeta_reduce(cx, e)
                }
            }
            E::Pi(..) | E::Lam(..) | E::FVar(_) | E::MVar(_) | E::BVar(_) | E::Sort(_) => Ok(SymRes::rfl(true, false)),
            E::MData(..) => Ok(SymRes::RFL),
        }
    }

    // Simprocs.

    /// Lean's `cbvSimprocDispatch` on the simprocs of `phase`.
    fn cbv_dispatch(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, phase: usize, e: Expr) -> R<SymRes> {
        let tree = &cbv.data.trees[phase];
        let candidates = self.sym_get_match_with_extra(tree, e);
        for (i, extra) in candidates {
            let name = cbv.data.procs[i as usize];
            let r = if extra == 0 {
                self.cbv_simproc(cbv, cx, name, e)?
            } else {
                self.sym_simp_over_applied(cx, e, extra, &mut |me, cx, x| me.cbv_simproc(cbv, cx, name, x))?
            };
            if matches!(r, SymRes::Step { .. } | SymRes::Rfl { done: true, .. }) {
                return Ok(r);
            }
        }
        Ok(SymRes::RFL)
    }

    /// The cbv simproc `name` on `e`.
    fn cbv_simproc(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, name: Name, e: Expr) -> R<SymRes> {
        let Some(&b) = cbv.builtins.get(&name) else {
            let (step, done, cd) = self.lean_cbv_simproc(name, e, cx.cfg.max_steps)?;
            return Ok(match step {
                None => SymRes::Rfl { done, cd },
                Some((e2, h)) => {
                    let e2 = self.sym_share_inc(cx.sym, e2)?;
                    SymRes::Step { e: e2, proof: h, done, cd }
                }
            });
        };
        match b {
            Builtin::Ite => self.cbv_simp_ite(cbv, cx, e),
            Builtin::DIte => self.cbv_simp_dite(cbv, cx, e),
            Builtin::Decide => self.cbv_simp_decide(cbv, cx, e),
            Builtin::Cond => self.cbv_simp_cond(cx, e),
            Builtin::DecidableRec => {
                let r = self.sym_simp_interlaced(cx, e, &[false, false, false, true])?;
                self.sym_and_then(cx, e, r, |me, cx, e| me.cbv_reduce_rec_matcher(cbv, cx, e))
            }
            Builtin::Or => self.cbv_simp_or(cx, e),
            Builtin::And => self.cbv_simp_and(cx, e),
            Builtin::ArrayGetElem => self.cbv_simp_array_get_elem(cx, e),
            Builtin::ArrayGetElemOpt => self.cbv_simp_array_get_elem_opt(cx, e),
            Builtin::StringAppend | Builtin::StringPush | Builtin::StringSingleton | Builtin::StringOfList | Builtin::StringToList => {
                self.cbv_simp_string(cx, b, e)
            }
        }
    }

    /// Lean's built-in cbv simprocs by their declarations' names: private declarations of the modules that define
    /// them (`_private.M.0.` and the user name).
    fn cbv_builtins(&mut self) -> FxHashMap<Name, Builtin> {
        const CF: &str = "Lean.Meta.Tactic.Cbv.ControlFlow";
        const B: &str = "Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs";
        let table: [(&str, &str, Builtin); 14] = [
            (CF, "Lean.Meta.Sym.Simp.simpIteCbv", Builtin::Ite),
            (CF, "Lean.Meta.Sym.Simp.simpDIteCbv", Builtin::DIte),
            (CF, "Lean.Meta.Sym.Simp.simpDecideCbv", Builtin::Decide),
            (CF, "Lean.Meta.Tactic.Cbv.simpCbvCond", Builtin::Cond),
            (CF, "Lean.Meta.Tactic.Cbv.simpDecidableRec", Builtin::DecidableRec),
            ("Core", "Lean.Meta.Sym.Simp.simpOr", Builtin::Or),
            ("Core", "Lean.Meta.Sym.Simp.simpAnd", Builtin::And),
            ("Array", "Lean.Meta.Tactic.Cbv.simpArrayGetElem", Builtin::ArrayGetElem),
            ("Array", "Lean.Meta.Tactic.Cbv.simpArrayGetElem?", Builtin::ArrayGetElemOpt),
            ("String", "Lean.Meta.Tactic.Cbv.simpStringAppend", Builtin::StringAppend),
            ("String", "Lean.Meta.Tactic.Cbv.simpStringPush", Builtin::StringPush),
            ("String", "Lean.Meta.Tactic.Cbv.simpStringSingleton", Builtin::StringSingleton),
            ("String", "Lean.Meta.Tactic.Cbv.simpStringOfList", Builtin::StringOfList),
            ("String", "Lean.Meta.Tactic.Cbv.simpStringToList", Builtin::StringToList),
        ];
        let names = &mut self.m.st().names;
        let mut out = FxHashMap::default();
        for (module, user, b) in table {
            let module = if module == CF { CF.to_string() } else { format!("{B}.{module}") };
            let mut n = names.of("_private");
            for c in module.split('.') {
                n = names.str(n, c);
            }
            n = names.num(n, 0);
            for c in user.split('.') {
                n = names.str(n, c);
            }
            out.insert(n, b);
        }
        out
    }

    // Pre-pass handlers.

    /// Lean's `foldLit`: a raw natural number literal as `OfNat.ofNat`.
    fn cbv_fold_lit(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let Some(n) = self.sym_raw_nat(e) else { return Ok(SymRes::RFL) };
        let new = self.sym_mk_nat_lit(n);
        let new = self.sym_share_inc(cx.sym, new)?;
        let h = self.sym_eq_refl(cx.sym, e)?;
        Ok(SymRes::step(new, h))
    }

    /// Lean's `zetaReduce`: the `let` telescope expanded.
    fn cbv_zeta_reduce(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let E::Let(_, _, v, b, _) = self.m.st_ref().get(e) else { return Ok(SymRes::RFL) };
        let new = self.expand_let(b, vec![v]);
        let new = self.sym_share_inc(cx.sym, new)?;
        let h = self.sym_eq_refl(cx.sym, new)?;
        Ok(SymRes::step(new, h))
    }

    /// Lean's `expandLet` (with `zetaHave`).
    fn expand_let(&mut self, e: Expr, mut vs: Vec<Expr>) -> Expr {
        let mut e = e;
        while let E::Let(_, _, v, b, _) = self.m.st_ref().get(e) {
            let v = self.m.st().instantiate_rev(v, &vs);
            vs.push(v);
            e = b;
        }
        self.m.st().instantiate_rev(e, &vs)
    }

    /// Lean's `handleOpaqueConst`.
    fn cbv_handle_opaque_const(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let E::Const(c, _) = self.m.st_ref().get(e) else { return Ok(SymRes::RFL) };
        if cbv.opaque.contains(&c) {
            return Ok(self.cbv_try_cbv_theorems(cbv, cx, e)?.mark_done_if_failed());
        }
        Ok(SymRes::RFL)
    }

    /// Lean's `isPartialApp`: `e`'s type is a function type (after `whnfD`).
    fn cbv_is_partial_app(&mut self, s: &mut SymState, e: Expr) -> R<bool> {
        let t = self.sym_infer(s, e)?;
        if matches!(self.m.st_ref().get(t), E::Pi(..)) {
            return Ok(true);
        }
        let t = self.whnf_d(t)?;
        Ok(matches!(self.m.st_ref().get(t), E::Pi(..)))
    }

    /// Lean's `handleConst`: a definition's constant (not partially applied) unfolded.
    fn cbv_handle_const(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let E::Const(c, us) = self.m.st_ref().get(e) else { return Ok(SymRes::RFL) };
        let Some(k) = self.m.find(c).cloned() else { return err(format!("unknown constant `{}`", self.m.st_ref().names.display(c))) };
        if !matches!(k.kind, crate::env::Kind::Def { .. }) {
            return Ok(SymRes::RFL);
        }
        if self.cbv_is_partial_app(cx.sym, e)? {
            return Ok(SymRes::RFL);
        }
        if k.lparams.len() != self.m.st_ref().lv.list_get(us).len() {
            return Ok(SymRes::RFL);
        }
        let Some(body) = self.m.instantiate_value(c, us) else { return Ok(SymRes::RFL) };
        let body = self.sym_unfold_reducible(body)?;
        let new = self.sym_share(cx.sym, body)?;
        let h = self.sym_eq_refl(cx.sym, new)?;
        Ok(SymRes::step(new, h))
    }

    /// Lean's `tryCbvTheorems`: the `@[cbv_eval]` rules of the head constant.
    fn cbv_try_cbv_theorems(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let Some(f) = self.m.st_ref().head_const(e) else { return Ok(SymRes::RFL) };
        let thms = match cbv.evals.borrow().get(&f) {
            Some(t) => Some(t.clone()),
            None => None,
        };
        let thms = match thms {
            Some(t) => t,
            None => {
                let t = match cbv.data.eval.get(&f) {
                    Some(names) => Some(Arc::new(self.sym_theorems_of(cx.sym, &names.clone())?)),
                    None => None,
                };
                cbv.evals.borrow_mut().insert(f, t.clone());
                t
            }
        };
        let Some(thms) = thms else { return Ok(SymRes::RFL) };
        let r = self.sym_theorems_rewrite(cx, &thms, e, discharge_none);
        self.sym_try_catch(r)
    }

    /// Lean's `getEqnTheorems`.
    fn cbv_eqn_theorems(&mut self, cbv: &Cbv, s: &SymState, f: Name) -> R<Arc<Theorems>> {
        if let Some(t) = cbv.eqns.borrow().get(&f) {
            return Ok(t.clone());
        }
        let t = match self.eqns_for(f)? {
            Some(names) => self.sym_theorems_of(s, &names)?,
            None => Theorems::default(),
        };
        let t = Arc::new(t);
        cbv.eqns.borrow_mut().insert(f, t.clone());
        Ok(t)
    }

    /// Lean's `getUnfoldTheorem` (as a one-theorem set).
    fn cbv_unfold_theorem(&mut self, cbv: &Cbv, s: &SymState, f: Name) -> R<Option<Arc<Theorems>>> {
        if let Some(t) = cbv.unfolds.borrow().get(&f) {
            return Ok(t.clone());
        }
        let t = match self.unfold_eqn_for(f, true)? {
            Some(n) => Some(Arc::new(self.sym_theorems_of(s, &[n])?)),
            None => None,
        };
        cbv.unfolds.borrow_mut().insert(f, t.clone());
        Ok(t)
    }

    /// Lean's `getMatchTheorems`.
    fn cbv_match_theorems(&mut self, cbv: &Cbv, s: &SymState, m: Name) -> R<Arc<Theorems>> {
        if let Some(t) = cbv.matches.borrow().get(&m) {
            return Ok(t.clone());
        }
        let eqns = self.match_eqns(m)?;
        let t = Arc::new(self.sym_theorems_of(s, &eqns.eqn_names)?);
        cbv.matches.borrow_mut().insert(m, t.clone());
        Ok(t)
    }

    /// Lean's `tryMatcher`: the discriminants of a matcher application simplified, then its equations or its
    /// reduction.
    fn cbv_try_matcher(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let Some(f) = self.m.st_ref().head_const(e) else { return Ok(SymRes::RFL) };
        let Some(mi) = self.m.info().matchers.get(&f).map(|m| m.to_owned()) else { return Ok(SymRes::RFL) };
        let start = mi.num_params as usize + 1;
        let stop = start + mi.num_discrs as usize;
        let r = self.sym_simp_app_arg_range(cx, e, start, stop)?;
        let r = self.sym_and_then(cx, e, r, |me, cx, e| {
            let thms = me.cbv_match_theorems(cbv, cx.sym, f)?;
            me.sym_theorems_rewrite(cx, &thms, e, discharge_none)
        })?;
        self.sym_or_else(cx, e, r, |me, cx, e| me.cbv_reduce_rec_matcher(cbv, cx, e))
    }

    /// Lean's `reduceRecMatcher` simproc: one step of matcher, recursor or quotient reduction (under the opaque
    /// guard).
    pub(super) fn cbv_reduce_rec_matcher(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let t = self.m.transparency();
        let r = self.with_cbv_guard(cbv, t, |me| me.m.reduce_rec_matcher(e))?;
        match r {
            Some(e2) => {
                let h = self.sym_eq_refl(cx.sym, e2)?;
                Ok(SymRes::step(e2, h))
            }
            None => Ok(SymRes::RFL),
        }
    }

    /// Lean's `simplifyAppFn`: an application whose head is neither a constant nor a lambda, its head simplified.
    fn cbv_simplify_app_fn(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let (f, args) = self.m.st_ref().app_args(e);
        if matches!(self.m.st_ref().get(f), E::Lam(..) | E::Const(..)) {
            return Ok(SymRes::RFL);
        }
        let r = self.sym_simp(cx, f)?;
        let SymRes::Step { e: f2, proof, cd, .. } = r else { return Ok(r) };
        let s = &mut *cx.sym;
        let new_ty = self.sym_infer(s, f2)?;
        let b0 = self.m.st().bvar(0);
        let body = self.m.st().apps(b0, &args);
        let x = self.m.n("x");
        let fun = self.m.st().lam(x, BI::Default, new_ty, body);
        let new_value = self.sym_apps(s, f2, &args)?;
        let res_ty = self.sym_infer(s, e)?;
        let u = self.sym_level(s, new_ty)?;
        let v = self.sym_level(s, res_ty)?;
        let ca = self.m.st().cnst(s.ns.congr_arg, &[u, v]);
        let h = self.m.st().apps(ca, &[new_ty, res_ty, f, f2, fun, proof]);
        Ok(SymRes::step_cd(new_value, h, cd))
    }

    /// Lean's `handleProj`.
    fn cbv_handle_proj(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let E::Proj(sn, crate::expr::ProjIndex::Small(idx), s) = self.m.st_ref().get(e) else { return Ok(SymRes::RFL) };
        let res = self.sym_simp(cx, s)?;
        match res {
            SymRes::Rfl { cd, .. } => {
                let reduced = self.with_cbv_guard(cbv, T::Default, |me| {
                    let w = me.m.whnf(s)?;
                    me.m.project_core(w, idx)
                })?;
                match reduced {
                    None => self.cbv_try_spine_congr_arg(cx, e, cd),
                    Some(r) => {
                        let r = self.sym_share_inc(cx.sym, r)?;
                        let h = self.sym_eq_refl(cx.sym, r)?;
                        // Lean's `.step reduced proof cd` gives `cd` as `done`.
                        Ok(SymRes::Step { e: r, proof: h, done: cd, cd: false })
                    }
                }
            }
            SymRes::Step { e: s2, proof, cd, .. } => {
                let ty = self.sym_infer(cx.sym, s2)?;
                let x = self.m.n("x");
                let b0 = self.m.st().bvar(0);
                let pb = self.m.st().proj(sn, idx, b0);
                let fun = self.m.st().lam(x, BI::Default, ty, pb);
                let ft = self.sym_infer(cx.sym, fun)?;
                if let E::Pi(_, _, alpha, beta) = self.m.st_ref().get(ft)
                    && !self.m.st_ref().has_loose_bvar(beta, 0)
                {
                    let u = self.sym_level(cx.sym, alpha)?;
                    let v = self.sym_level(cx.sym, beta)?;
                    let ca = self.m.st().cnst(cx.sym.ns.congr_arg, &[u, v]);
                    let h = self.m.st().apps(ca, &[alpha, beta, s, s2, fun, proof]);
                    let ne = self.m.st().proj(sn, idx, s2);
                    let ne = self.sym_share_inc(cx.sym, ne)?;
                    return Ok(SymRes::Step { e: ne, proof: h, done: cd, cd: false });
                }
                let reduced = self.with_cbv_guard(cbv, T::Default, |me| {
                    let w = me.m.whnf(s)?;
                    me.m.project_core(w, idx)
                })?;
                if let Some(r) = reduced {
                    let r = self.sym_share_inc(cx.sym, r)?;
                    let h = self.sym_eq_refl(cx.sym, r)?;
                    return Ok(SymRes::Step { e: r, proof: h, done: cd, cd: false });
                }
                if !self.sym_is_def_eq_i(cx.sym, s, s2)? {
                    return Ok(SymRes::rfl(true, cd));
                }
                let hc = self.mk_hcongr(fun, 1)?;
                let hp = self.m.st().apps(hc.proof, &[s, s2, proof]);
                let h = self.mk_eq_of_heq_unchecked(hp)?;
                let ne = self.m.st().proj(sn, idx, s2);
                let ne = self.sym_share_inc(cx.sym, ne)?;
                Ok(SymRes::Step { e: ne, proof: h, done: cd, cd: false })
            }
        }
    }

    /// Lean's `mkEqOfHEq (check := false)`.
    fn mk_eq_of_heq_unchecked(&mut self, h: Expr) -> R<Expr> {
        let t = self.m.infer(h)?;
        let t = self.m.whnf(t)?;
        let (f, args) = self.m.st_ref().app_args(t);
        let heq = self.m.n("HEq");
        if !self.m.st_ref().is_const_of(f, heq) || args.len() != 4 {
            return err("mkEqOfHEq: heterogeneous equality expected");
        }
        let u = self.m.get_level(args[0])?;
        let c = self.m.n("eq_of_heq");
        let c = self.m.st().cnst(c, &[u]);
        Ok(self.m.st().apps(c, &[args[0], args[1], args[3], h]))
    }

    /// Lean's `trySpineCongrArg`: a stuck tower of projections over a base that simplifies, by `congrArg` with the
    /// composite projection.
    fn cbv_try_spine_congr_arg(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, cd: bool) -> R<SymRes> {
        let mut projs = Vec::new();
        let mut base = e;
        while let E::Proj(sn, i, s) = self.m.st_ref().get(base) {
            projs.push((sn, i));
            base = s;
        }
        if projs.len() < 2 {
            return Ok(SymRes::rfl(true, cd));
        }
        let res = self.sym_simp(cx, base)?;
        let SymRes::Step { e: base2, proof, cd: cd2, .. } = res else { return Ok(SymRes::rfl(true, cd || res.cd())) };
        let cd = cd || cd2;
        let mut body = self.m.st().bvar(0);
        for &(sn, i) in projs.iter().rev() {
            body = self.m.st().mk(E::Proj(sn, i, body));
        }
        let ty = self.sym_infer(cx.sym, base2)?;
        let x = self.m.n("x");
        let fun = self.m.st().lam(x, BI::Default, ty, body);
        let ft = self.sym_infer(cx.sym, fun)?;
        let E::Pi(_, _, alpha, beta) = self.m.st_ref().get(ft) else { return Ok(SymRes::rfl(true, cd)) };
        if self.m.st_ref().has_loose_bvar(beta, 0) {
            return Ok(SymRes::rfl(true, cd));
        }
        let u = self.sym_level(cx.sym, alpha)?;
        let v = self.sym_level(cx.sym, beta)?;
        let ca = self.m.st().cnst(cx.sym.ns.congr_arg, &[u, v]);
        let h = self.m.st().apps(ca, &[alpha, beta, base, base2, fun, proof]);
        let mut ne = base2;
        for &(sn, i) in projs.iter().rev() {
            ne = self.m.st().mk(E::Proj(sn, i, ne));
            ne = self.sym_share_inc(cx.sym, ne)?;
        }
        if ne == e {
            return Ok(SymRes::rfl(true, cd));
        }
        Ok(SymRes::Step { e: ne, proof: h, done: cd, cd: false })
    }

    // Post-pass handlers.

    /// Lean's `handleApp`.
    fn cbv_handle_app(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        if !matches!(self.m.st_ref().get(e), E::App(..)) {
            return Ok(SymRes::RFL);
        }
        let f = self.m.st_ref().app_fn(e);
        match self.m.st_ref().get(f) {
            E::Const(c, _) => {
                if cbv.opaque.contains(&c) || self.cbv_is_partial_app(cx.sym, e)? {
                    return Ok(self.cbv_try_cbv_theorems(cbv, cx, e)?.mark_done_if_failed());
                }
                let has_value = matches!(self.m.find(c).map(|k| &k.kind), Some(crate::env::Kind::Def { .. } | crate::env::Kind::Thm { .. }));
                let r = self.cbv_try_cbv_theorems(cbv, cx, e)?;
                let r = self.sym_or_else(cx, e, r, |me, cx, e| {
                    if !has_value {
                        return Ok(SymRes::RFL);
                    }
                    let r = me.cbv_try_equations(cbv, cx, e)?;
                    me.sym_or_else(cx, e, r, |me, cx, e| me.cbv_try_unfold(cbv, cx, e))
                })?;
                self.sym_or_else(cx, e, r, |me, cx, e| me.cbv_reduce_rec_matcher(cbv, cx, e))
            }
            E::Lam(..) => {
                let new = self.m.st().head_beta(e);
                let new = self.sym_share_inc(cx.sym, new)?;
                let h = self.sym_eq_refl(cx.sym, new)?;
                Ok(SymRes::step(new, h))
            }
            _ => Ok(SymRes::RFL),
        }
    }

    /// Lean's `tryEquations`.
    fn cbv_try_equations(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let Some(f) = self.m.st_ref().head_const(e) else { return Ok(SymRes::RFL) };
        let thms = self.cbv_eqn_theorems(cbv, cx.sym, f)?;
        let r = self.sym_theorems_rewrite(cx, &thms, e, discharge_none);
        self.sym_try_catch(r)
    }

    /// Lean's `tryUnfold`.
    fn cbv_try_unfold(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let Some(f) = self.m.st_ref().head_const(e) else { return Ok(SymRes::RFL) };
        let Some(thms) = self.cbv_unfold_theorem(cbv, cx.sym, f)? else { return Ok(SymRes::RFL) };
        let thm = thms.thms[0].clone();
        let r = self.sym_theorem_rewrite(cx, &thm, e, discharge_none);
        self.sym_try_catch(r)
    }

    // Entry points.

    /// Lean's `cbvCore`: the evaluation of `e` (shared), the sharing checks off.
    fn cbv_core(&mut self, cbv: &Cbv, s: &mut SymState, e: Expr) -> R<SymRes> {
        let cfg = self.cbv_config();
        let saved = s.cfg;
        s.cfg.enforce_unfold_reducible = false;
        s.cfg.enforce_fold_projs = false;
        let r = self.sym_simp_run(s, cbv, cfg, |me, cx| me.sym_simp(cx, e));
        s.cfg = saved;
        r
    }

    /// Lean's `cbvGoal`: the target of goal `g` evaluated (closing it when it becomes `True`), then `MVarId.refl`
    /// tried. The remaining goal, if any.
    fn cbv_goal(&mut self, cbv: &Cbv, g: u32) -> R<Option<u32>> {
        let mut s = self.sym_new(SymConfig::default());
        let g = self.sym_preprocess_mvar(&mut s, g)?;
        self.goal_type(g);
        let target = self.m.mdecl(g).ty;
        let r = self.cbv_core(cbv, &mut s, target)?;
        let mut g = g;
        if let SymRes::Step { e: t2, proof, .. } = r {
            if s.is_true(t2) {
                let p = self.mk_of_eq_true_app(proof)?;
                self.m.assign(g, p);
                return Ok(None);
            }
            let mut gs = vec![g];
            self.replace_target_eq(g, t2, proof, Vec::new(), &mut gs)?;
            g = gs[0];
        }
        let saved = self.save_elab();
        match self.mvar_refl(g) {
            Ok(()) => Ok(None),
            Err(_) => {
                self.restore_elab(&saved);
                Ok(Some(g))
            }
        }
    }

    /// Lean's `mkOfEqTrue`: `p` of `eq_true p`, else `of_eq_true h`.
    fn mk_of_eq_true_app(&mut self, h: Expr) -> R<Expr> {
        let eq_true = self.m.n("eq_true");
        if let Some(a) = self.match_app(h, eq_true, 2) {
            return Ok(a[1]);
        }
        self.mk_app_m("of_eq_true", &[h])
    }

    /// Lean's `cbvHyp`: the type of hypothesis `x` evaluated in its own run (closing the goal when it becomes `False`).
    fn cbv_hyp(&mut self, cbv: &Cbv, g: u32, x: u32) -> R<Option<u32>> {
        self.goal_type(g);
        let ty = self.m.fdecl(x).ty;
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.sym_unfold_reducible(ty)?;
        let mut s = self.sym_new(SymConfig::default());
        s.cfg.enforce_unfold_reducible = false;
        s.cfg.enforce_fold_projs = false;
        let ty = self.sym_share(&mut s, ty)?;
        let r = self.cbv_core(cbv, &mut s, ty)?;
        match r {
            SymRes::Rfl { .. } => Ok(Some(g)),
            SymRes::Step { e: t2, proof, .. } => {
                self.goal_type(g);
                if s.is_false(t2) {
                    let target = self.goal_type(g);
                    let xe = self.m.st().fvar(x);
                    let mp = self.mk_app_m("Eq.mp", &[proof, xe])?;
                    let u = self.m.get_level(target)?;
                    let c = self.m.n("False.elim");
                    let c = self.m.st().cnst(c, &[u]);
                    let p = self.m.st().apps(c, &[target, mp]);
                    self.m.assign(g, p);
                    return Ok(None);
                }
                let mut gs = vec![g];
                self.replace_hyp_eq(g, x, t2, proof, Vec::new(), &mut gs)?;
                Ok(Some(gs[0]))
            }
        }
    }

    /// Lean's `cbvDecideGoal` on the goal `decide p = true` (`of_decide_eq_true` applied).
    fn cbv_decide_goal(&mut self, cbv: &Cbv, g: u32) -> R<()> {
        let mut s = self.sym_new(SymConfig::default());
        let g = self.sym_preprocess_mvar(&mut s, g)?;
        let t = self.goal_type(g);
        let Some(args) = self.match_app(t, s.ns.eq, 3) else {
            return self.throw_msg(crate::md!["`decide_cbv`: expected goal of the form `decide _ = true`, got: ", crate::meta::msg_data::MsgData::Indent(t)]);
        };
        let lhs = args[1];
        let r = self.cbv_core(cbv, &mut s, lhs)?;
        let (val, proof) = match r {
            SymRes::Rfl { .. } => (lhs, None),
            SymRes::Step { e, proof, .. } => (e, Some(proof)),
        };
        if s.is_btrue(val) {
            match proof {
                Some(p) => self.m.assign(g, p),
                None => self.mvar_refl(g)?,
            }
            Ok(())
        } else if s.is_bfalse(val) {
            err("`decide_cbv` failed: the proposition evaluates to `false`")
        } else {
            self.throw_msg(crate::md!["`decide_cbv` failed: could not reduce the expression to a boolean value; got stuck at: ", crate::meta::msg_data::MsgData::Indent(val)])
        }
    }

    // Tactics.

    /// Lean's `cbv (at loc)?` (`evalCbv`): each location evaluated in its own run, at `*` the target and the
    /// hypotheses `getNondepPropHyps` gives.
    pub(super) fn tac_cbv(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.cbv_usage_warning(stx, "cbv")?;
        let cbv = self.cbv_new()?;
        let loc = self.expand_location(&stx.arg(1));
        let wildcard = if matches!(loc, super::location::Location::Wildcard) {
            let g = self.main_goal(goals)?;
            Some(self.nondep_prop_hyps(g)?)
        } else { None };
        self.with_location(&loc, goals, |el, hyp, gs| match hyp {
            Some(x) if wildcard.as_ref().is_some_and(|xs| !xs.iter().any(|&y|
                el.m.st_ref().fvar_root(y) == el.m.st_ref().fvar_root(x))) => Ok(()),
            Some(x) => el.cbv_at_local(&cbv, x, gs),
            None => el.cbv_at_target(&cbv, gs),
        }, |_, _| err("`cbv` failed"))
    }

    /// The warning the `cbv.warning` option enables.
    fn cbv_usage_warning(&mut self, stx: &Syntax, tactic: &str) -> R<()> {
        if self.scope_option("cbv.warning").as_deref() != Some("true") {
            return Ok(());
        }
        let msg = format!("The `{tactic}` usage warning option is enabled. Disable it by setting `set_option cbv.warning false`.");
        self.log_at(stx, super::log::Severity::Warning, msg.into())
    }

    fn cbv_at_target(&mut self, cbv: &Cbv, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        match self.cbv_goal(cbv, g)? {
            None => {
                goals.remove(0);
            }
            Some(g2) => goals[0] = g2,
        }
        Ok(())
    }

    fn cbv_at_local(&mut self, cbv: &Cbv, x: u32, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        match self.cbv_hyp(cbv, g, x)? {
            None => {
                goals.remove(0);
            }
            Some(g2) => goals[0] = g2,
        }
        Ok(())
    }

    /// Lean's `decide_cbv` (`evalDecideCbv`): `of_decide_eq_true` applied, then `cbvDecideGoal`.
    pub(super) fn tac_decide_cbv(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.cbv_usage_warning(stx, "decide_cbv")?;
        let cbv = self.cbv_new()?;
        self.main_goal(goals)?;
        let mut gs = vec![goals[0]];
        let c = self.m.n("of_decide_eq_true");
        self.apply_const_pub(c, &mut gs)?;
        let [g2] = gs.as_slice() else { return err("Could not apply `of_decide_eq_true`") };
        self.cbv_decide_goal(&cbv, *g2)?;
        goals.remove(0);
        Ok(())
    }
}
