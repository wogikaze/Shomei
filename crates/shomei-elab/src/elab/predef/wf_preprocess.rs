//! Lean's `WF.preprocess` dsimprocs: `wfParam` marks the parameters of a well-founded definition and is pushed
//! through projections, matches and `let`s, so that the `wf_preprocess` simp set can attach membership proofs to
//! the higher-order calls on them.
use super::super::Elab;
use super::PreDef;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::R;
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// `x` of `wfParam x` (Lean's `isWfParam?`).
    fn is_wf_param(&mut self, e: Expr) -> Option<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        let wp = self.m.n("wfParam");
        (self.m.st_ref().const_name(f) == Some(wp) && args.len() == 2).then(|| args[1])
    }

    /// Lean's `mkWfParam`: `@wfParam α e`.
    pub(super) fn mk_wf_param(&mut self, e: Expr) -> R<Expr> {
        let t = self.m.infer(e)?;
        let u = self.m.get_level(t)?;
        let wp = self.m.n("wfParam");
        let c = self.cnst(wp, &[u]);
        Ok(self.m.st().apps(c, &[t, e]))
    }

    /// The pre-step dsimproc `paramMatcher`: `match (wfParam x) with con y => alt[y]` becomes
    /// `match x with con y => alt[wfParam y]`.
    pub(in crate::elab) fn wf_param_pre(&mut self, e: Expr) -> R<Option<Expr>> {
        let Some(mut ma) = self.match_matcher_app(e, true) else { return Ok(None) };
        if !ma.discrs.clone().into_iter().any(|d| self.is_wf_param(d).is_some()) {
            return Ok(None);
        }
        for k in 0..ma.discrs.len() {
            if let Some(x) = self.is_wf_param(ma.discrs[k]) {
                ma.discrs[k] = x;
            }
        }
        for k in 0..ma.alts.len() {
            let saved = self.m.lctx();
            let r = (|| {
                let (xs, body) = self.lambda_telescope(ma.alts[k]);
                let mut body = body;
                for &x in &xs {
                    let w = self.mk_wf_param(x)?;
                    let i = self.m.fvar_id(x);
                    body = self.replace_fvar(body, i, w);
                }
                self.m.mk_lambda(&xs, body)
            })();
            self.m.set_lctx(saved);
            ma.alts[k] = r?;
        }
        Ok(Some(self.matcher_app_to_expr(&ma)))
    }

    /// The post-step dsimprocs `paramProj` (`f (wfParam x)` becomes `wfParam (f x)` for a projection `f`, a `done`
    /// step) and `paramLet` (`let x := wfParam e; b[x]` becomes `let x := e; b[wfParam x]`, `b[x]` for a
    /// proposition); with whether the step is `done`.
    pub(in crate::elab) fn wf_param_post(&mut self, e: Expr) -> R<Option<(Expr, bool)>> {
        if let E::App(f, a) = self.m.st_ref().get(e)
            && let Some(a2) = self.is_wf_param(a)
            && let Some(c) = self.m.st_ref().const_name(self.m.st_ref().app_fn(f))
            && self.m.info().projections.contains_key(&c)
        {
            let x = self.m.st().app(f, a2);
            return Ok(Some((self.mk_wf_param(x)?, true)));
        }
        if matches!(self.m.st_ref().get(e), E::Let(..)) {
            let r = self.process_param_let(e)?;
            return Ok((r != e).then_some((r, false)));
        }
        Ok(None)
    }

    /// Lean's `processParamLet`.
    fn process_param_let(&mut self, e: Expr) -> R<Expr> {
        let E::Let(n, t, v, b, nd) = self.m.st_ref().get(e) else { return Ok(e) };
        if let Some(v2) = self.is_wf_param(v) {
            if self.m.is_prop(t)? {
                let r = self.m.st().mk(E::Let(n, t, v2, b, nd));
                return self.process_param_let(r);
            }
            let u = self.m.get_level(t)?;
            let wp = self.m.n("wfParam");
            let c = self.cnst(wp, &[u]);
            let bv = self.m.st().bvar(0);
            let w = self.m.st().apps(c, &[t, bv]);
            // `b.instantiate1 (wfParam #0)`: the body has no other loose bound variable here.
            let b2 = self.m.st().instantiate1(b, w);
            let r = self.m.st().mk(E::Let(n, t, v2, b2, nd));
            return self.process_param_let(r);
        }
        // The `let`s up to the next one bound to a `wfParam`, then the rest.
        let saved = self.m.lctx();
        let r = (|| {
            let mut xs = Vec::new();
            let mut body = e;
            while let E::Let(n, t, v, b, nd) = self.m.st_ref().get(body) {
                let t = self.m.st().instantiate_rev(t, &xs);
                let v = self.m.st().instantiate_rev(v, &xs);
                if self.is_wf_param(v).is_some() {
                    break;
                }
                xs.push(self.m.push_local(n, t, Some(v), crate::expr::BI::Default, nd));
                body = b;
            }
            let body = self.m.st().instantiate_rev(body, &xs);
            if xs.is_empty() {
                return Ok(e);
            }
            let mut body = self.process_param_let(body)?;
            // `mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false)`: the `let`s and `have`s kept.
            for &x in xs.iter().rev() {
                body = self.let_close(x, body, false)?;
            }
            Ok(body)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `WF.preprocess` on the unary pre-definition's value `fun xs => b`: `let`s that may be `have`s made
    /// so (`letToHave`), the parameters marked `wfParam`, `b` simplified by the `wf_preprocess` simp set with the
    /// `wfParam` dsimprocs (neutral configuration, `dsimp` on), the markers erased, and `have`s of non-propositions
    /// made `let`s again. Returns the new value and, unless the simplification was definitional, the proof of
    /// `b = b'` abstracted over `xs`.
    pub(super) fn wf_preprocess(&mut self, unary: &PreDef) -> R<(Expr, Option<Expr>)> {
        self.add_rec_funs_as_axioms(std::slice::from_ref(unary));
        if !self.m.opts().wf_preprocess {
            return Ok((unary.value, None));
        }
        let value = self.m.let_to_have(unary.value)?;
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.lambda_telescope(value);
            let mut marked = Vec::new();
            for &x in &xs {
                marked.push(self.mk_wf_param(x)?);
            }
            let body = self.m.st().beta(value, &marked);
            let set = self.m.n("wf_preprocess");
            let cfg = super::super::simp::SimpCfg { dsimp: true, fail_if_unchanged: false, congr_consts: false, ..super::super::simp::SimpCfg::neutral() };
            let mut ctx = super::super::simp::SimpCtx::new(vec![set], cfg);
            ctx.simprocs = false;
            ctx.wf_param = true;
            ctx.user_congr = false;
            let r = self.simp_main(&mut ctx, body)?;
            let e = self.erase_wf_param(r.expr);
            let e = self.non_prop_have_to_let(e)?;
            let v = self.m.mk_lambda(&xs, e)?;
            let p = match r.proof {
                Some(p) => Some(self.m.mk_lambda(&xs, p)?),
                None => None,
            };
            Ok::<_, crate::meta::Ex>((v, p))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Whether `e` contains a `let`.
    fn has_let(&self, e: Expr) -> bool {
        let st = self.m.st_ref();
        let mut stack = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            match st.get(x) {
                E::Let(..) => return true,
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        false
    }

    /// `WF.preprocess`'s `nonPropHaveToLet`: proofs kept as they are, and the `have`s of non-propositions made
    /// `let`s.
    fn non_prop_have_to_let(&mut self, e: Expr) -> R<Expr> {
        if !self.has_let(e) || self.m.is_proof(e)? {
            return Ok(e);
        }
        Ok(match self.m.st_ref().get(e) {
            E::App(f, a) => {
                let f = self.non_prop_have_to_let(f)?;
                let a = self.non_prop_have_to_let(a)?;
                self.m.st().app(f, a)
            }
            E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                let t = self.non_prop_have_to_let(t)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let x = self.m.push_local(n, t, None, bi, false);
                    let b = self.m.st().instantiate1(b, x);
                    let b = self.non_prop_have_to_let(b)?;
                    if lam { self.m.mk_lambda(&[x], b) } else { self.m.mk_forall(&[x], b) }
                })();
                self.m.set_lctx(saved);
                r?
            }
            E::Let(n, t, v, b, nd) => {
                let t = self.non_prop_have_to_let(t)?;
                let v = self.non_prop_have_to_let(v)?;
                let nondep = nd && self.m.is_prop(t)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let x = self.m.push_local(n, t, Some(v), BI::Default, nondep);
                    let b = self.m.st().instantiate1(b, x);
                    let b = self.non_prop_have_to_let(b)?;
                    self.let_close(x, b, false)
                })();
                self.m.set_lctx(saved);
                r?
            }
            E::MData(kv, x) => {
                let x = self.non_prop_have_to_let(x)?;
                self.m.st().mdata(kv, x)
            }
            E::Proj(s, i, x) => {
                let x = self.non_prop_have_to_let(x)?;
                self.m.st().mk(E::Proj(s, i, x))
            }
            _ => e,
        })
    }

    /// Lean's `Expr.resolveBinderNameHint`: each `binderNameHint v b e` replaced by `e`, the binder of the bound
    /// variable `v` renamed after `b`'s binder (or made inaccessible when `b` binds nothing).
    pub(in crate::elab) fn resolve_binder_name_hint(&mut self, e: Expr) -> Expr {
        let hint = self.m.n("binderNameHint");
        if !self.mentions_any(e, &[hint]) {
            return e;
        }
        let mut names = Vec::new();
        self.rbnh_go(e, hint, &mut names)
    }

    fn rbnh_go(&mut self, e: Expr, hint: Name, names: &mut Vec<Name>) -> Expr {
        if !self.mentions_any(e, &[hint]) {
            return e;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if self.m.st_ref().const_name(f) == Some(hint) && args.len() == 6 {
            let (v, b, body) = (args[3], args[4], args[5]);
            let body = self.rbnh_go(body, hint, names);
            if let E::BVar(i) = self.m.st_ref().get(v)
                && (i as usize) < names.len()
            {
                let at = names.len() - 1 - i as usize;
                let b = self.m.st().head_beta(b);
                names[at] = match self.m.st_ref().get(b) {
                    E::Lam(n, ..) | E::Pi(n, ..) => n,
                    _ => self.inaccessible(names[at]),
                };
            }
            return body;
        }
        match self.m.st_ref().get(e) {
            E::Lam(n, bi, d, b) | E::Pi(n, bi, d, b) => {
                let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                let d = self.rbnh_go(d, hint, names);
                names.push(n);
                let b = self.rbnh_go(b, hint, names);
                let n = names.pop().unwrap();
                if lam { self.m.st().lam(n, bi, d, b) } else { self.m.st().pi(n, bi, d, b) }
            }
            E::Let(n, t, v, b, nd) => {
                let t = self.rbnh_go(t, hint, names);
                let v = self.rbnh_go(v, hint, names);
                names.push(n);
                let b = self.rbnh_go(b, hint, names);
                let n = names.pop().unwrap();
                self.m.st().mk(E::Let(n, t, v, b, nd))
            }
            E::App(f, a) => {
                let f = self.rbnh_go(f, hint, names);
                let a = self.rbnh_go(a, hint, names);
                self.m.st().app(f, a)
            }
            E::MData(kv, b) => {
                let b = self.rbnh_go(b, hint, names);
                self.m.st().mdata(kv, b)
            }
            E::Proj(s, i, b) => {
                let b = self.rbnh_go(b, hint, names);
                self.m.st().mk(E::Proj(s, i, b))
            }
            _ => e,
        }
    }


    /// The last step of `WF.preprocess`: leftover `wfParam` applications removed, by Lean's `Core.transform` with a
    /// `pre` step that replaces `wfParam a b…` by `a b…` and goes on into the replacement's subterms, not into the
    /// replacement itself: of `wfParam (wfParam x)`, which `paramMatcher` makes of a match arm's variable when it pushes
    /// into one match twice, `wfParam x` stays.
    pub(super) fn erase_wf_param(&mut self, e: Expr) -> Expr {
        let wp = self.m.n("wfParam");
        if !self.mentions_any(e, &[wp]) {
            return e;
        }
        erase_wf_param_visit(self.m.st(), e, wp, &mut rustc_hash::FxHashMap::default())
    }
}

fn erase_wf_param_visit(st: &mut crate::env::Store, e: Expr, wp: crate::name::Name, cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
    if let Some(&r) = cache.get(&e) {
        return r;
    }
    let (f, args) = st.app_args(e);
    let e2 = if st.const_name(f) == Some(wp) && args.len() >= 2 { st.apps(args[1], &args[2..]) } else { e };
    let r = match st.get(e2) {
        E::App(..) => {
            let (f, args) = st.app_args(e2);
            let f = erase_wf_param_visit(st, f, wp, cache);
            let args: Vec<Expr> = args.iter().map(|&a| erase_wf_param_visit(st, a, wp, cache)).collect();
            st.apps(f, &args)
        }
        E::Lam(n, bi, d, b) => {
            let d = erase_wf_param_visit(st, d, wp, cache);
            let b = erase_wf_param_visit(st, b, wp, cache);
            st.lam(n, bi, d, b)
        }
        E::Pi(n, bi, d, b) => {
            let d = erase_wf_param_visit(st, d, wp, cache);
            let b = erase_wf_param_visit(st, b, wp, cache);
            st.pi(n, bi, d, b)
        }
        E::Let(n, t, v, b, nd) => {
            let t = erase_wf_param_visit(st, t, wp, cache);
            let v = erase_wf_param_visit(st, v, wp, cache);
            let b = erase_wf_param_visit(st, b, wp, cache);
            st.mk(E::Let(n, t, v, b, nd))
        }
        E::MData(kv, b) => {
            let b = erase_wf_param_visit(st, b, wp, cache);
            st.mdata(kv, b)
        }
        E::Proj(s, i, b) => {
            let b = erase_wf_param_visit(st, b, wp, cache);
            st.mk(E::Proj(s, i, b))
        }
        _ => e2,
    };
    cache.insert(e, r);
    r
}
