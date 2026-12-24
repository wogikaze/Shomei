//! Lean's `extract_lets`, `lift_lets` and `let_to_have` (`Lean/Meta/Tactic/Lets.lean`, `Lean/Elab/Tactic/Lets.lean`).
use super::Elab;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::{FxHashMap, FxHashSet};

/// `ExtractLetsConfig`.
#[derive(Clone, Copy)]
struct LetsConfig {
    proofs: bool,
    types: bool,
    implicits: bool,
    descend: bool,
    under_binder: bool,
    used_only: bool,
    merge: bool,
    use_context: bool,
    only_given_names: bool,
    preserve_binder_names: bool,
    lift: bool,
}

/// `ExtractLets.State`, with the cache of `extractCore`.
struct Extraction {
    cfg: LetsConfig,
    names: std::collections::VecDeque<Name>,
    /// The locals made, in order, each with whether it is a `let`.
    decls: Vec<(u32, bool)>,
    values: FxHashMap<Expr, u32>,
    cache: FxHashMap<(bool, Expr), Expr>,
    /// Whether a term has a `let` in it.
    lets: FxHashMap<Expr, bool>,
}

impl<C: Core> Elab<C> {
    fn lets_config(&mut self, stx: &Syntax, of: &str, lift: bool) -> R<LetsConfig> {
        let [proofs, types, implicits, descend, under_binder, used_only, merge, use_context, only_given_names, preserve_binder_names, lift] = self.native_flags(
            stx,
            of,
            [
                ("proofs", false),
                ("types", true),
                ("implicits", false),
                ("descend", true),
                ("underBinder", true),
                ("usedOnly", false),
                ("merge", true),
                ("useContext", true),
                ("onlyGivenNames", false),
                ("preserveBinderNames", lift),
                ("lift", lift),
            ],
        )?;
        Ok(LetsConfig { proofs, types, implicits, descend, under_binder, used_only, merge, use_context, only_given_names, preserve_binder_names, lift })
    }

    /// `ExtractLets.extract`: the terms without what is taken out of them.
    fn extract_lets(&mut self, cfg: LetsConfig, names: Vec<Name>, es: &[Expr]) -> R<(Vec<Expr>, Extraction)> {
        let mut st = Extraction { cfg, names: names.into(), decls: Vec::new(), values: FxHashMap::default(), cache: FxHashMap::default(), lets: FxHashMap::default() };
        if cfg.merge && cfg.use_context {
            for x in self.m.ctx_fvars(self.m.lctx()) {
                let d = self.m.fdecl(x);
                if let (Some(v), false) = (d.val, d.nondep) {
                    let v = self.m.instantiate_mvars(v);
                    st.values.insert(v, x);
                }
            }
        }
        let saved = self.m.lctx();
        let mut out = Vec::new();
        for &e in es {
            let e = self.m.instantiate_mvars(e);
            let r = self.extract_core(&mut st, &mut Vec::new(), e, true);
            self.m.set_lctx(saved);
            out.push(r?);
        }
        Ok((out, st))
    }

    fn contains_let(&self, st: &mut Extraction, e: Expr) -> bool {
        if let Some(&known) = st.lets.get(&e) {
            return known;
        }
        let r = match self.m.st_ref().get(e) {
            E::Let(..) => true,
            E::App(f, a) => self.contains_let(st, f) || self.contains_let(st, a),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => self.contains_let(st, t) || self.contains_let(st, b),
            E::MData(_, b) | E::Proj(_, _, b) => self.contains_let(st, b),
            _ => false,
        };
        st.lets.insert(e, r);
        r
    }

    fn extract_core(&mut self, st: &mut Extraction, under: &mut Vec<u32>, e: Expr, top: bool) -> R<Expr> {
        let cfg = st.cfg;
        if matches!(self.m.st_ref().get(e), E::BVar(_) | E::FVar(_) | E::MVar(_) | E::Sort(_) | E::Const(..) | E::Nat(_) | E::BigNat(_) | E::Str(_)) || (!cfg.descend && !top) {
            return Ok(e);
        }
        if let Some(&r) = st.cache.get(&(top, e)) {
            return Ok(r);
        }
        let r = self.extract_visit(st, under, e, top)?;
        st.cache.insert((top, e), r);
        Ok(r)
    }

    fn extract_visit(&mut self, st: &mut Extraction, under: &mut Vec<u32>, e: Expr, top: bool) -> R<Expr> {
        let cfg = st.cfg;
        if !self.contains_let(st, e) {
            return Ok(e);
        }
        let node = self.m.st_ref().get(e);
        if !(top && matches!(node, E::Let(..) | E::MData(..))) && ((!cfg.proofs && self.m.is_proof(e)?) || (!cfg.types && self.m.is_type(e)?)) {
            return Ok(e);
        }
        match node {
            E::MData(d, b) => {
                let b = self.extract_core(st, under, b, top)?;
                Ok(self.m.st().mk(E::MData(d, b)))
            }
            E::Let(n, t, v, b, nondep) => self.extract_let(st, under, (n, t, v, b, nondep), top),
            _ if !cfg.descend => Ok(e),
            E::App(..) => {
                let (f, mut args) = self.m.st_ref().app_args(e);
                let head = self.extract_core(st, under, f, false)?;
                let explicit = if cfg.implicits { vec![true; args.len()] } else { self.explicit_args(f, &args)? };
                for (a, explicit) in args.iter_mut().zip(explicit) {
                    if explicit {
                        *a = self.extract_core(st, under, *a, false)?;
                    }
                }
                Ok(self.m.st().apps(head, &args))
            }
            E::Proj(s, i, b) => {
                let b = self.extract_core(st, under, b, false)?;
                Ok(self.m.st().mk(E::Proj(s, i, b)))
            }
            E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                let t = self.extract_core(st, under, t, false)?;
                let mut b = b;
                if cfg.under_binder {
                    let saved = self.m.lctx();
                    let x = self.m.push_local(n, t, None, bi, false);
                    let id = self.m.fvar_id(x);
                    let inner = self.m.st().instantiate1(b, x);
                    under.push(id);
                    let r = self.extract_core(st, under, inner, false);
                    under.pop();
                    self.m.set_lctx(saved);
                    let mut r = r?;
                    if cfg.lift {
                        let flushed = self.flush_lets(st, id);
                        r = self.lets_around(&flushed, r);
                    }
                    b = self.m.st().abstract_fvars(r, &[id]);
                }
                Ok(match node {
                    E::Lam(..) => self.m.st().lam(n, bi, t, b),
                    _ => self.m.st().pi(n, bi, t, b),
                })
            }
            _ => Ok(e),
        }
    }

    /// Which arguments of `f args` are explicit ones (`instantiateForallWithParamInfos`).
    fn explicit_args(&mut self, f: Expr, args: &[Expr]) -> R<Vec<bool>> {
        let mut ty = self.m.infer(f)?;
        let mut out = Vec::new();
        for &a in args {
            if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                ty = self.m.whnf(ty)?;
            }
            let E::Pi(_, bi, _, b) = self.m.st_ref().get(ty) else { return err("extract_lets: a function type expected") };
            out.push(bi == BI::Default);
            ty = self.m.st().instantiate1(b, a);
        }
        Ok(out)
    }

    /// `flushDecls`: the locals made that depend on `x`, taken out of the state.
    fn flush_lets(&mut self, st: &mut Extraction, x: u32) -> Vec<(u32, bool)> {
        let mut dependent = FxHashSet::from_iter([x]);
        let (mut kept, mut flushed) = (Vec::new(), Vec::new());
        for d in std::mem::take(&mut st.decls) {
            let (ty, val) = (self.m.fdecl(d.0).ty, self.m.fdecl(d.0).val);
            let on: Vec<u32> = dependent.iter().copied().collect();
            if self.mentions_one_of(ty, &on) || val.is_some_and(|v| self.mentions_one_of(v, &on)) {
                dependent.insert(d.0);
                flushed.push(d);
            } else {
                kept.push(d);
            }
        }
        st.decls = kept;
        flushed
    }

    /// Whether one of `xs` is in `e`.
    fn mentions_one_of(&mut self, e: Expr, xs: &[u32]) -> bool {
        self.m.st().abstract_fvars(e, xs) != e
    }

    /// `mkLetDecls`.
    fn lets_around(&mut self, decls: &[(u32, bool)], e: Expr) -> Expr {
        let mut e = e;
        for &(x, is_let) in decls.iter().rev() {
            let d = self.m.fdecl(x).clone();
            let b = self.m.st().abstract_fvars(e, &[x]);
            e = self.m.st().mk(E::Let(d.name, d.ty, d.val.expect("a local with a value"), b, !is_let));
        }
        e
    }

    /// `extractLetLike`.
    fn extract_let(&mut self, st: &mut Extraction, under: &mut Vec<u32>, (n, t, v, b, nondep): (Name, Expr, Expr, Expr, bool), top: bool) -> R<Expr> {
        let cfg = st.cfg;
        let t = self.extract_core(st, under, t, false)?;
        let v = self.extract_core(st, under, v, false)?;
        if cfg.used_only && self.m.st_ref().ex.lbr(b) == 0 {
            return self.extract_core(st, under, b, top);
        }
        if cfg.merge
            && let Some(&x) = st.values.get(&v)
        {
            if !nondep && cfg.lift {
                st.decls.iter_mut().filter(|d| d.0 == x).for_each(|d| d.1 = true);
            }
            let x = self.m.st().fvar(x);
            let b = self.m.st().instantiate1(b, x);
            return self.extract_core(st, under, b, top);
        }
        // `isExtractableLet`.
        let free = !self.mentions_one_of(t, under) && !self.mentions_one_of(v, under);
        let mut name = None;
        if free && (!cfg.only_given_names || !st.names.is_empty()) {
            let underscore = self.m.n("_");
            let given = st.names.pop_front().unwrap_or(underscore);
            name = Some(if given != underscore {
                given
            } else if n.is_anon() {
                self.macro_scoped("a")
            } else if cfg.preserve_binder_names {
                given
            } else {
                self.inaccessible(n)
            });
        }
        let extract = name.is_some() || cfg.lift;
        if !extract && (!cfg.under_binder || !cfg.descend) {
            return Ok(self.m.st().mk(E::Let(n, t, v, b, nondep)));
        }
        let saved = self.m.lctx();
        let x = self.m.push_local(name.unwrap_or(n), t, Some(v), BI::Default, false);
        let id = self.m.fvar_id(x);
        let b = self.m.st().instantiate1(b, x);
        if extract {
            st.decls.push((id, !nondep));
            if cfg.merge {
                st.values.insert(v, id);
            }
            return self.extract_core(st, under, b, top);
        }
        under.push(id);
        let r = self.extract_core(st, under, b, false);
        under.pop();
        self.m.set_lctx(saved);
        let r = r?;
        let b = self.m.st().abstract_fvars(r, &[id]);
        Ok(self.m.st().mk(E::Let(n, t, v, b, nondep)))
    }

    /// The goal `g` under the locals of `decls`, with the target `ty`.
    fn goal_under_lets(&mut self, g: u32, decls: &[(u32, bool)], ty: Expr) -> R<u32> {
        let base = self.m.mdecl(g).lctx;
        let mut lctx = base;
        for &(x, _) in decls {
            let name = self.m.fdecl(x).name;
            lctx = self.m.ctx_push(lctx, x, name);
        }
        self.m.set_lctx(lctx);
        let new = self.new_goal_of(g, ty);
        let xs: Vec<u32> = decls.iter().map(|d| d.0).collect();
        let value = self.m.mk_let_fvars(&xs, new, false);
        self.m.set_lctx(base);
        let value = value?;
        self.m.assign(g, value);
        Ok(self.mvar_id(new))
    }

    /// The binder of the first hypothesis reverted: its type, and its value when it has one.
    fn lets_of_binder(&mut self, g: u32, cfg: LetsConfig, names: Vec<Name>, what: &str) -> R<(Vec<(u32, bool)>, Expr)> {
        let ty = self.enter_goal(g);
        let unchanged = || err(format!("Tactic `{what}` failed: made no progress"));
        match self.m.st_ref().get(ty) {
            E::Pi(n, bi, t, b) => {
                let (es, st) = self.extract_lets(cfg, names, &[t])?;
                if st.decls.is_empty() && es[0] == t {
                    return unchanged();
                }
                Ok((st.decls, self.m.st().pi(n, bi, es[0], b)))
            }
            E::Let(n, t, v, b, nondep) => {
                let (es, st) = self.extract_lets(cfg, names, &[t, v])?;
                if st.decls.is_empty() && es == [t, v] {
                    return unchanged();
                }
                Ok((st.decls, self.m.st().mk(E::Let(n, es[0], es[1], b, nondep))))
            }
            _ => err(format!("Tactic `{what}` failed: unexpected auxiliary target")),
        }
    }

    /// `extract_lets cfg names* loc?`.
    pub(super) fn tac_extract_lets(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let cfg = self.lets_config(&stx.arg(1), "extract_lets", false)?;
        let underscore = self.m.n("_");
        let names: Vec<Name> = stx.arg(2).args().iter().map(|n| n.ident_name().unwrap_or(underscore)).collect();
        let loc = self.expand_location(&stx.arg(3));
        self.with_location(
            &loc,
            goals,
            |me, x, goals| {
                let g = goals[0];
                goals[0] = match x {
                    None => {
                        let ty = me.goal_type(g);
                        let ty = me.m.instantiate_mvars(ty);
                        let (es, st) = me.extract_lets(cfg, names.clone(), &[ty])?;
                        if st.decls.is_empty() && es[0] == ty {
                            return err("Tactic `extract_lets` failed: made no progress");
                        }
                        me.goal_under_lets(g, &st.decls, es[0])?
                    }
                    Some(x) => {
                        let (xs, g) = me.revert(g, &[x], true)?;
                        let (decls, ty) = me.lets_of_binder(g, cfg, names.clone(), "extract_lets")?;
                        let g = me.goal_under_lets(g, &decls, ty)?;
                        me.intro_n(g, xs.len(), &[], false, true)?.1
                    }
                };
                Ok(())
            },
            |_, _| err("`extract_lets` tactic failed"),
        )
    }

    /// `lift_lets cfg loc?`.
    pub(super) fn tac_lift_lets(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let mut cfg = self.lets_config(&stx.arg(1), "lift_lets", true)?;
        cfg.only_given_names = true;
        let loc = self.expand_location(&stx.arg(2));
        self.with_location(
            &loc,
            goals,
            |me, x, goals| {
                let g = goals[0];
                goals[0] = match x {
                    None => {
                        let ty = me.goal_type(g);
                        let ty = me.m.instantiate_mvars(ty);
                        let new = me.lift_lets(cfg, ty)?;
                        if new == ty {
                            return err("Tactic `lift_lets` failed: made no progress");
                        }
                        me.replace_target_def_eq(g, new)?
                    }
                    Some(x) => {
                        let (xs, g) = me.revert(g, &[x], true)?;
                        let ty = me.enter_goal(g);
                        let new = match me.m.st_ref().get(ty) {
                            E::Pi(n, bi, t, b) => {
                                let t = me.lift_lets(cfg, t)?;
                                me.m.st().pi(n, bi, t, b)
                            }
                            E::Let(n, t, v, b, nondep) => {
                                let (t, v) = (me.lift_lets(cfg, t)?, me.lift_lets(cfg, v)?);
                                me.m.st().mk(E::Let(n, t, v, b, nondep))
                            }
                            _ => return err("Tactic `lift_lets` failed: unexpected auxiliary target"),
                        };
                        if new == ty {
                            return err("Tactic `lift_lets` failed: made no progress");
                        }
                        let g = me.replace_target_def_eq(g, new)?;
                        me.intro_n(g, xs.len(), &[], false, true)?.1
                    }
                };
                Ok(())
            },
            |_, _| err("`lift_lets` tactic failed"),
        )
    }

    fn lift_lets(&mut self, cfg: LetsConfig, e: Expr) -> R<Expr> {
        let (es, st) = self.extract_lets(cfg, Vec::new(), &[e])?;
        Ok(self.lets_around(&st.decls, es[0]))
    }

    /// `let_to_have loc?`.
    pub(super) fn tac_let_to_have(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let loc = self.expand_location(&stx.arg(1));
        self.with_location(
            &loc,
            goals,
            |me, x, goals| {
                let g = goals[0];
                let ty = match x {
                    None => me.goal_type(g),
                    Some(x) => me.m.fdecl(x).ty,
                };
                let new = me.m.let_to_have(ty)?;
                if new == ty {
                    return err("Tactic `let_to_have` failed: made no progress");
                }
                goals[0] = match x {
                    None => me.replace_target_def_eq(g, new)?,
                    Some(x) => me.replace_local_defeq(g, x, new)?.1,
                };
                Ok(())
            },
            |_, _| err("`let_to_have` tactic failed"),
        )
    }
}
