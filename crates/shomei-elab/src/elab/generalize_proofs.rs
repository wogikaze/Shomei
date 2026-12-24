//! Batteries' `generalize_proofs` (`Batteries/Tactic/GeneralizeProofs.lean`): the proofs in the goal and in hypotheses
//! replaced by local hypotheses.
use super::Elab;
use super::lean_meta::unsupported;
use super::location::Location;
use super::tactic::Goals;
use super::tactic_config::CfgVal;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{R, Transparency as T, err};
use crate::syntax::Syntax;
use rustc_hash::FxHashMap;

/// `GeneralizeProofs.Config` without `debug`, which only checks.
#[derive(Clone, Copy)]
struct ProofsConfig {
    max_depth: u64,
    abstracts: bool,
}

/// An `ExprMap Expr`: the keys are compared up to the names of binders.
type Table = Vec<(Expr, Expr)>;

/// The context and the state of `MAbs`.
struct Abstraction {
    cfg: ProofsConfig,
    /// The locals of the bound variables passed.
    fvars: Vec<Expr>,
    prop_to_fvar: Table,
    depth: u64,
    init_lctx: crate::meta::Ctx,
    /// The propositions with their proofs to become locals, in order.
    generalizations: Table,
    cache: FxHashMap<(Expr, Option<Expr>), Expr>,
}

impl<C: Core> Elab<C> {
    fn gp_find(&self, table: &Table, key: Expr) -> Option<Expr> {
        table.iter().rev().find(|(k, _)| self.m.st_ref().expr_eqv(*k, key)).map(|&(_, v)| v)
    }

    /// `e.replace proofToFVar.get?`.
    fn gp_replace(&mut self, e: Expr, table: &Table) -> Expr {
        if table.is_empty() {
            return e;
        }
        self.m.st().replace(e, &mut |st, x, _| table.iter().rev().find(|(k, _)| st.expr_eqv(*k, x)).map(|&(_, v)| v))
    }

    /// `initialPropToFVar`: of propositions that are there twice, the first local.
    fn gp_props(&mut self) -> R<Table> {
        let mut out = Vec::new();
        for x in self.m.ctx_fvars(self.m.lctx()).into_iter().rev() {
            if self.m.fdecl(x).is_implementation_detail() {
                continue;
            }
            let ty = self.m.fdecl(x).ty;
            let ty = self.m.instantiate_mvars(ty);
            let ty = self.cleanup_annotations(ty);
            if self.m.is_prop(ty)? {
                let x = self.m.st().fvar(x);
                out.push((ty, x));
            }
        }
        Ok(out)
    }

    /// `appArgExpectedTypes`: the types the arguments of `f args : ty` are expected to have.
    fn gp_expected_types(&mut self, f: Expr, args: &[Expr], ty: Option<Expr>) -> R<Vec<Expr>> {
        self.with_transparency(T::All, |me| {
            let scope = me.m.enter_depth_scope();
            let mut run = || -> R<Vec<Expr>> {
                if ty.is_some()
                    && let Some(tys) = me.observing(|me| me.gp_expected_types_go(f, args, ty))?
                {
                    return Ok(tys);
                }
                me.gp_expected_types_go(f, args, None)
            };
            let r = run();
            me.m.exit_depth_scope(scope);
            r
        })
    }

    fn gp_expected_types_go(&mut self, f: Expr, args: &[Expr], ty: Option<Expr>) -> R<Vec<Expr>> {
        let mut margs: Vec<Expr> = Vec::new();
        let mut fty = self.m.infer(f)?;
        let mut unified = false;
        for (i, &arg) in args.iter().enumerate() {
            if i >= margs.len() {
                let (new, _, rest) = self.meta_telescope(fty, args.len() - i)?;
                if new.is_empty() {
                    return err("could not make progress at an argument");
                }
                fty = rest;
                margs.extend(new);
            }
            let marg = margs[i];
            if !unified
                && margs.len() == args.len()
                && let Some(ty) = ty
            {
                unified = self.observing(|me| me.m.is_def_eq(fty, ty))?.unwrap_or(false);
            }
            let (mt, at) = (self.m.infer(marg)?, self.m.infer(arg)?);
            if !self.m.is_def_eq(mt, at)? {
                return err("failed isDefEq types");
            }
            if !self.m.is_def_eq(marg, arg)? {
                return err("failed isDefEq values");
            }
            let m = self.mvar_id(marg);
            if !self.m.is_assigned(m) {
                self.m.assign(m, arg);
            }
        }
        let mut out = Vec::new();
        for marg in margs {
            let ty = self.m.infer(marg)?;
            let ty = self.m.instantiate_mvars(ty);
            out.push(self.cleanup_annotations(ty));
        }
        Ok(out)
    }

    /// `mkLambdaFVarsUsedOnly`: `e` over those of `xs` that are in it, the `let`s put in their places.
    fn gp_lambda_used(&mut self, xs: &[Expr], e: Expr) -> R<(Vec<Expr>, Expr)> {
        let mut e = e;
        let mut used = Vec::new();
        for &x in xs.iter().rev() {
            let id = self.m.fvar_id(x);
            e = self.m.mk_binding(true, &[id], e, false)?;
            match self.m.st_ref().get(e) {
                E::Let(_, _, v, b, _) => e = self.m.st().instantiate1(b, v),
                E::Lam(_, _, _, b) => {
                    if self.m.st_ref().ex.lbr(b) > 0 {
                        used.push(x);
                    } else {
                        e = b;
                    }
                }
                // The `unreachable!` a `let` that is not used runs into.
                _ => return err("generalize_proofs: a proof under a `let` that it does not use"),
            }
        }
        used.reverse();
        Ok((used, e))
    }

    /// `abstractProofs`.
    fn gp_abstract(&mut self, st: &mut Abstraction, e: Expr, ty: Option<Expr>) -> R<Expr> {
        if st.depth > st.cfg.max_depth {
            return Ok(e);
        }
        let e = self.m.instantiate_mvars(e);
        let lctx = self.m.lctx();
        self.m.set_lctx(st.init_lctx);
        let fvars = std::mem::take(&mut st.fvars);
        st.depth += 1;
        let r = self.gp_visit(st, e, ty);
        st.depth -= 1;
        st.fvars = fvars;
        self.m.set_lctx(lctx);
        r
    }

    fn gp_visit(&mut self, st: &mut Abstraction, e: Expr, ty: Option<Expr>) -> R<Expr> {
        if matches!(self.m.st_ref().get(e), E::BVar(_) | E::FVar(_) | E::MVar(_) | E::Sort(_) | E::Const(..) | E::Nat(_) | E::BigNat(_) | E::Str(_)) {
            return Ok(e);
        }
        if let Some(&r) = st.cache.get(&(e, ty)) {
            return Ok(r);
        }
        let r = self.with_inc_rec_depth(|me| if me.m.is_proof(e)? { me.gp_visit_proof(st, e, ty) } else { me.gp_visit_node(st, e, ty) })?;
        st.cache.insert((e, ty), r);
        Ok(r)
    }

    /// The body `b` of a binder, visited with the local `x` for its variable; the local taken out again.
    fn gp_visit_body(&mut self, st: &mut Abstraction, x: Expr, b: Expr, ty: Option<Expr>) -> R<Expr> {
        let b = self.m.st().instantiate1(b, x);
        st.fvars.push(x);
        let r = self.gp_visit(st, b, ty);
        st.fvars.pop();
        r
    }

    fn gp_visit_node(&mut self, st: &mut Abstraction, e: Expr, ty: Option<Expr>) -> R<Expr> {
        let lctx = self.m.lctx();
        match self.m.st_ref().get(e) {
            E::Pi(n, bi, t, b) => {
                let t = self.gp_visit(st, t, None)?;
                let x = self.m.push_local(n, t, None, bi, false);
                let r = self.gp_visit_body(st, x, b, None).and_then(|b| self.m.mk_forall(&[x], b));
                self.m.set_lctx(lctx);
                r
            }
            E::Lam(n, bi, t, b) => {
                let t = self.gp_visit(st, t, None)?;
                let x = self.m.push_local(n, t, None, bi, false);
                let mut run = || -> R<Expr> {
                    let ty = match ty {
                        Some(ty) => {
                            let ty = self.whnf_d(ty)?;
                            let E::Pi(_, _, _, tb) = self.m.st_ref().get(ty) else { return err("Expecting forall in abstractProofs .lam") };
                            Some(self.m.st().instantiate1(tb, x))
                        }
                        None => None,
                    };
                    let b = self.gp_visit_body(st, x, b, ty)?;
                    self.m.mk_lambda(&[x], b)
                };
                let r = run();
                self.m.set_lctx(lctx);
                r
            }
            E::Let(n, t, v, b, nondep) => {
                let t = self.gp_visit(st, t, None)?;
                let v = self.gp_visit(st, v, Some(t))?;
                let x = self.m.push_local(n, t, Some(v), BI::Default, nondep);
                let id = self.m.fvar_id(x);
                // `mapLetDecl`, whose `let` goes when its variable is not used.
                let r = self.gp_visit_body(st, x, b, ty).and_then(|b| self.m.mk_let_fvars(&[id], b, true));
                self.m.set_lctx(lctx);
                r
            }
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let f = self.gp_visit(st, f, None)?;
                let tys = self.gp_expected_types(f, &args, ty)?;
                let mut out = Vec::new();
                for (&a, ty) in args.iter().zip(tys) {
                    out.push(self.gp_visit(st, a, Some(ty))?);
                }
                Ok(self.m.st().apps(f, &out))
            }
            E::MData(d, b) => {
                let b = self.gp_visit(st, b, ty)?;
                Ok(self.m.st().mk(E::MData(d, b)))
            }
            E::Proj(s, i, b) => {
                let b = self.gp_visit(st, b, None)?;
                Ok(self.m.st().mk(E::Proj(s, i, b)))
            }
            _ => Ok(e),
        }
    }

    /// `e.withApp' fun f args => …`: the function and the arguments of `e`, without the metadata between them.
    fn gp_app_parts(&self, e: Expr) -> (Expr, Vec<Expr>) {
        let (mut f, mut args) = (e, Vec::new());
        loop {
            match self.m.st_ref().get(f) {
                E::MData(_, b) => f = b,
                E::App(g, a) => {
                    args.push(a);
                    f = g;
                }
                _ => break,
            }
        }
        args.reverse();
        (f, args)
    }

    /// `visitProof`.
    fn gp_visit_proof(&mut self, st: &mut Abstraction, orig: Expr, ty: Option<Expr>) -> R<Expr> {
        let (f, args) = self.gp_app_parts(orig);
        let e = self.m.st().beta(f, &args);
        let (f, args) = self.gp_app_parts(e);
        let atomic = matches!(self.m.st_ref().get(f), E::BVar(_) | E::FVar(_) | E::MVar(_) | E::Sort(_) | E::Const(..) | E::Nat(_) | E::BigNat(_) | E::Str(_));
        if atomic && args.iter().all(|a| st.fvars.contains(a)) {
            return Ok(e);
        }
        let e = match ty {
            Some(ty) => self.mk_expected_type_hint(e, ty)?,
            None => e,
        };
        let fvars = st.fvars.clone();
        let (used, pf) = self.gp_lambda_used(&fvars, e)?;
        if !st.cfg.abstracts && !used.is_empty() {
            return Ok(orig);
        }
        let ty = self.m.infer(pf)?;
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.gp_abstract(st, ty, None)?;
        let known = self.gp_find(&st.prop_to_fvar, ty).or_else(|| self.gp_find(&st.generalizations, ty));
        if let Some(known) = known {
            return Ok(self.m.st().apps(known, &used));
        }
        st.generalizations.push((ty, pf));
        Ok(self.m.st().apps(pf, &used))
    }

    /// `withGeneralizedProofs`: `e` with its proofs as new locals, which stay in the context; the locals, and the
    /// proofs they stand for.
    fn gp_generalize(&mut self, cfg: ProofsConfig, props: &mut Table, e: Expr, ty: Option<Expr>) -> R<(Vec<Expr>, Vec<Expr>, Expr)> {
        let mut st = Abstraction {
            cfg,
            fvars: Vec::new(),
            prop_to_fvar: props.clone(),
            depth: 0,
            init_lctx: self.m.lctx(),
            generalizations: Vec::new(),
            cache: FxHashMap::default(),
        };
        let e = self.gp_abstract(&mut st, e, ty)?;
        let (mut fvars, mut pfs, mut known) = (Vec::new(), Vec::new(), Vec::new());
        for (ty, pf) in st.generalizations {
            let ty = self.gp_replace(ty, &known);
            let ty = self.m.instantiate_mvars(ty);
            let ty = self.cleanup_annotations(ty);
            let name = self.macro_scoped("pf");
            let x = self.m.push_local(name, ty, None, BI::Default, false);
            fvars.push(x);
            pfs.push(pf);
            known.push((pf, x));
            props.push((ty, x));
        }
        let e = self.gp_replace(e, &known);
        Ok((fvars, pfs, e))
    }

    /// The goal `g` become `ty` under the locals `hs`, which stand for `pfs`.
    fn gp_goal_under(&mut self, g: u32, hs: &[Expr], pfs: &[Expr], ty: Expr) -> R<u32> {
        let new = self.new_goal_of(g, ty);
        let f = self.m.mk_lambda(hs, new)?;
        let value = self.m.st().apps(f, pfs);
        self.m.assign(g, value);
        Ok(self.mvar_id(new))
    }

    /// `generalizeProofsCore`: `reverted` are the locals reverted from `g`, `chosen` those to generalize in.
    fn gp_core(&mut self, cfg: ProofsConfig, props: &mut Table, g: u32, chosen: &[u32], reverted: &[u32], target: bool) -> R<(Vec<Expr>, u32)> {
        let (mut g, mut i, mut hs) = (g, 0, Vec::new());
        while i < reverted.len() {
            self.enter_goal(g);
            if !chosen.contains(&reverted[i]) {
                g = self.intro_n(g, 1, &[], false, true)?.1;
                i += 1;
                continue;
            }
            let tgt = self.goal_type(g);
            let (name, bi, t, value, b, nondep) = match self.m.st_ref().get(tgt) {
                E::Pi(n, bi, t, b) => (n, bi, t, None, b, false),
                E::Let(n, t, v, b, nondep) => (n, BI::Default, t, Some(v), b, nondep),
                _ => return err("generalize_proofs: unexpected auxiliary target"),
            };
            let ty = self.cleanup_annotations(t);
            if let Some(v) = value
                && self.m.is_prop(ty)?
            {
                let new = self.m.st().pi(name, BI::Default, ty, b);
                let new = self.new_goal_of(g, new);
                let value = self.m.st().app(new, v);
                self.m.assign(g, value);
                g = self.mvar_id(new);
                continue;
            }
            if let Some(pf) = self.gp_find(props, ty) {
                let new = self.m.st().instantiate1(b, pf);
                let new = self.new_goal_of(g, new);
                let value = self.m.st().lam(name, bi, t, new);
                self.m.assign(g, value);
                g = self.mvar_id(new);
                i += 1;
                continue;
            }
            match value {
                None => {
                    let prop = self.m.is_prop(t)?;
                    let (new, pfs, t) = self.gp_generalize(cfg, props, t, None)?;
                    let t = self.cleanup_annotations(t);
                    let tgt = self.m.st().pi(name, bi, t, b);
                    let next = self.gp_goal_under(g, &new, &pfs, tgt)?;
                    let (xs, next) = self.intro_n(next, 1, &[], false, true)?;
                    if prop {
                        let x = self.m.st().fvar(xs[0]);
                        props.push((t, x));
                    }
                    hs.extend(new);
                    g = next;
                }
                Some(v) => {
                    let (mut new, mut pfs, t) = self.gp_generalize(cfg, props, t, None)?;
                    let (new2, pfs2, v) = self.gp_generalize(cfg, props, v, Some(t))?;
                    new.extend(new2);
                    pfs.extend(pfs2);
                    let tgt = self.m.st().mk(E::Let(name, t, v, b, nondep));
                    let next = self.gp_goal_under(g, &new, &pfs, tgt)?;
                    g = self.intro_n(next, 1, &[], false, true)?.1;
                    hs.extend(new);
                }
            }
            i += 1;
        }
        if target {
            let ty = self.enter_goal(g);
            let (new, pfs, ty) = self.gp_generalize(cfg, props, ty, None)?;
            g = self.gp_goal_under(g, &new, &pfs, ty)?;
            hs.extend(new);
        }
        Ok((hs, g))
    }

    /// `generalize_proofs cfg h* (at loc)?`.
    pub(super) fn tac_generalize_proofs(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let defaults = ProofsConfig { max_depth: 8, abstracts: true };
        let mut cfg = defaults;
        for item in self.config_items(&stx.arg(1), "generalize_proofs")? {
            match item {
                None => cfg = defaults,
                Some((field, CfgVal::Nat(n))) if field == "maxDepth" => cfg.max_depth = n,
                Some((field, CfgVal::Bool(b))) if field == "abstract" => cfg.abstracts = b,
                Some((field, CfgVal::Bool(false))) if field == "debug" => {}
                Some(_) => return Err(unsupported("a setting of `generalize_proofs` that is not read here")),
            }
        }
        let (chosen, target) = match self.expand_location(&stx.arg(3)) {
            Location::Wildcard => (self.m.ctx_fvars(self.m.lctx()), true),
            Location::Targets(hyps, target) => (hyps.iter().map(|h| self.location_fvar(h)).collect::<R<Vec<_>>>()?, target),
        };
        let (reverted, g) = self.revert_clearing_aux(g, &chosen, false)?;
        self.enter_goal(g);
        let mut props = self.gp_props()?;
        let (hs, mut g) = self.gp_core(cfg, &mut props, g, &chosen, &reverted, target)?;
        for (id, h) in stx.arg(2).args().iter().zip(hs) {
            if let Some(name) = id.arg(0).ident_name() {
                let x = self.m.fvar_id(h);
                g = self.rename_goal_local(g, x, name)?;
            }
        }
        self.enter_goal(g);
        goals[0] = g;
        Ok(())
    }
}
