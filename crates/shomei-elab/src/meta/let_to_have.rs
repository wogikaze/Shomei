//! Lean's `Meta.letToHave`: the nondependent `let`s of an expression made `have`s.
//!
//! A `let x : t := v; b` is nondependent when `fun x : t => b` is type correct. The body is type checked with the
//! `let` variable in the local context and zeta-delta tracking on: the `let`s whose variables were never unfolded
//! become `have`s. Checking only runs under a dependent `let` (outside of one, nothing can depend on it), and results
//! are cached per expression.
use super::msg_data::MsgData;
use super::trace::Class;
use super::{Ex, Meta, R, Transparency, err};
use crate::core::Core;
use crate::expr::{BI, E, Expr, ProjIndex};
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, Copy)]
struct Res {
    expr: Expr,
    ty: Option<Expr>,
}

struct St {
    /// The number of `let`s made `have`s.
    count: usize,
    results: FxHashMap<Expr, Res>,
    /// The dependent `let` variables being checked under (Lean's `Context.letFVars`): checking is needed when any.
    let_fvars: Vec<u32>,
}

impl St {
    fn check(&self) -> bool {
        !self.let_fvars.is_empty()
    }
}

impl Meta {
    /// Lean's `letToHave`: `e` with its nondependent `let`s made `have`s.
    pub fn let_to_have(&mut self, e: Expr) -> R<Expr> {
        let e = self.instantiate_mvars(e);
        let (e, _) = self.trace_action(Class::LetToHave, |me| {
            if !me.has_dep_let(e) {
                return Ok((e, None));
            }
            let can_cache_top = !me.st.ex.has_fvar(e)
                && !me.st.ex.has_any_mvar(e)
                && me.zeta_delta_set.is_empty()
                && me.can_unfold_custom.is_none()
                && !me.opts.diagnostics
                && !me.cfg.no_proof_irrel
                && !me.opts.trace_meta.enabled(Class::LetToHave)
                && !me.opts.trace_meta.enabled(Class::LetToHaveDebug);
            if can_cache_top {
                me.sync_reducibility();
                if let Some(&cached) = me.closed_let_to_have.get(&e) {
                    return Ok((cached, Some(0)));
                }
            }
            let tracking = me.enter_zeta_tracking();
            let mut st = St { count: 0, results: FxHashMap::default(), let_fvars: Vec::new() };
            let r = me.with_transparency(Transparency::All, |me| me.with_infer_type_config(|me| me.lth_visit(e, &mut st)));
            let unfolded = me.exit_zeta_tracking(tracking);
            // `withTrackingZetaDelta` leaves the unfolded variables in an enclosing tracking's set.
            for x in unfolded {
                me.note_zeta(x);
            }
            let r = r?;
            if can_cache_top {
                me.closed_let_to_have.insert(e, r.expr);
                me.closed_let_to_have.insert(r.expr, r.expr);
            }
            if st.count == 0 {
                me.trace_leaf(Class::LetToHave, |_| "result: (no change)".into());
            } else {
                me.trace_leaf(Class::LetToHave, |_| crate::md!["result:", MsgData::Indent(r.expr)]);
            }
            Ok((r.expr, Some(st.count)))
        }, |_, r| {
            let msg = match r {
                Ok((_, None)) => MsgData::from("no `let` expressions"),
                Ok((_, Some(n))) => MsgData::from(format!("transformed {n} `let` expressions into `have` expressions")),
                Err(_) => MsgData::from("letToHave failed"),
            };
            (msg, true)
        })?;
        Ok(e)
    }

    /// `hasDepLet`: a `let` that is not a `have` occurs.
    fn has_dep_let(&self, e: Expr) -> bool {
        let st = self.st_ref();
        if st.ex.flags(e) & crate::expr::F_LET == 0 {
            return false;
        }
        let mut stack = vec![e];
        let mut seen = FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            match st.get(x) {
                E::Let(_, _, _, _, false) => return true,
                E::Let(_, t, v, b, true) => stack.extend([t, v, b]),
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        false
    }

    /// `approxDepth ≤ d`, Lean's depth saturating at 255.
    fn depth_at_most(&self, e: Expr, d: u32) -> bool {
        let st = self.st_ref();
        match st.get(e) {
            E::App(f, a) => d > 0 && self.depth_at_most(f, d - 1) && self.depth_at_most(a, d - 1),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => d > 0 && self.depth_at_most(t, d - 1) && self.depth_at_most(b, d - 1),
            E::Let(_, t, v, b, _) => d > 0 && self.depth_at_most(t, d - 1) && self.depth_at_most(v, d - 1) && self.depth_at_most(b, d - 1),
            E::Proj(_, _, y) | E::MData(_, y) => d > 0 && self.depth_at_most(y, d - 1),
            _ => true,
        }
    }

    /// `canSkip`: a closed, metavariable-free, shallow expression without dependent `let`s needs no visit.
    fn lth_can_skip(&self, e: Expr, max_depth: u32) -> bool {
        let st = self.st_ref();
        !st.has_fvar(e) && !st.has_mvar(e) && self.depth_at_most(e, max_depth) && !self.has_dep_let(e)
    }

    /// `Result.type`: the type of `r`, computed and cached when unknown.
    fn lth_type(&mut self, r: Res, st: &mut St) -> R<Expr> {
        if let Some(t) = r.ty {
            return Ok(t);
        }
        let t = self.infer(r.expr)?;
        st.results.insert(r.expr, Res { expr: r.expr, ty: Some(t) });
        Ok(t)
    }

    /// `checkCache`.
    fn lth_cached(&mut self, e: Expr, st: &mut St, f: impl FnOnce(&mut Self, &mut St) -> R<Res>) -> R<Res> {
        if let Some(&r) = st.results.get(&e) {
            return Ok(r);
        }
        let can_global = !st.check()
            && !self.st.ex.has_fvar(e)
            && !self.st.ex.has_any_mvar(e)
            && self.zeta_delta_set.is_empty()
            && self.can_unfold_custom.is_none()
            && !self.opts.diagnostics
            && !self.cfg.no_proof_irrel
            && !self.opts.trace_meta.enabled(Class::LetToHave)
            && !self.opts.trace_meta.enabled(Class::LetToHaveDebug);
        if can_global {
            self.sync_reducibility();
            if let Some(&cached) = self.closed_let_to_have.get(&e) {
                let r = Res { expr: cached, ty: None };
                st.results.insert(e, r);
                return Ok(r);
            }
        }
        let r = if self.lth_can_skip(e, 2) { Res { expr: e, ty: None } } else { f(self, st)? };
        if can_global && (self.st.ex.flags(e) & crate::expr::F_LET != 0) {
            self.closed_let_to_have.insert(e, r.expr);
            self.closed_let_to_have.insert(r.expr, r.expr);
        }
        st.results.insert(e, r);
        Ok(r)
    }

    /// `visitDepExpr`: the `let` variables `e` reaches, through types too, marked unfolded.
    fn lth_visit_dep_expr(&mut self, e: Expr) {
        let mut visited = FxHashSet::default();
        let mut worklist = vec![e];
        while let Some(e) = worklist.pop() {
            let e = self.instantiate_mvars(e);
            for x in self.lth_fvars(e) {
                if visited.insert(x) {
                    let d = self.fdecl(x);
                    let (is_let, ty) = (d.val.is_some(), d.ty);
                    if is_let {
                        self.note_zeta(x);
                    }
                    worklist.push(ty);
                }
            }
        }
    }

    fn lth_fvars(&self, e: Expr) -> Vec<u32> {
        let st = self.st_ref();
        let mut out = Vec::new();
        let mut stack = vec![e];
        let mut seen = FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !st.has_fvar(x) || !seen.insert(x) {
                continue;
            }
            match st.get(x) {
                E::FVar(i) => out.push(i),
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        out
    }

    /// `checkMVar`: a delayed assignment's arguments for `let` variables of its pending context are dependencies.
    fn lth_check_mvar(&mut self, m: u32, args: &[Expr], st: &St) {
        let Some(d) = self.delayed(m).cloned() else { return };
        if d.fvars.len() > args.len() {
            // An invalid delayed assignment: no `let` in scope becomes a `have`.
            for &x in &st.let_fvars {
                self.note_zeta(x);
            }
            return;
        }
        for (&x, &a) in d.fvars.iter().zip(args) {
            if self.fdecl(x).val.is_some() {
                self.lth_visit_dep_expr(a);
            }
        }
    }

    /// `ensureType`: when checking, `r`'s type a sort.
    fn lth_ensure_type(&mut self, r: Res, st: &mut St) -> R<Res> {
        if !st.check() {
            return Ok(r);
        }
        let ty = self.lth_type(r, st)?;
        if matches!(self.st_ref().get(ty), E::Sort(_)) {
            return Ok(Res { expr: r.expr, ty: Some(ty) });
        }
        let w = self.whnf(ty)?;
        if !matches!(self.st_ref().get(w), E::Sort(_)) {
            let parts = vec!["type expected".into(), MsgData::Indent(r.expr)];
            return Err(Ex::error(self.message_from_parts(parts)));
        }
        let r = Res { expr: r.expr, ty: Some(w) };
        st.results.insert(r.expr, r);
        Ok(r)
    }

    fn lth_visit(&mut self, e: Expr, st: &mut St) -> R<Res> {
        let check = st.check();
        self.trace_action(Class::LetToHaveDebug, |me| me.lth_visit_core(e, st), |_, _| {
            (crate::md![format!("visit (check := {check})"), MsgData::Indent(e)], true)
        })
    }

    fn lth_visit_core(&mut self, e: Expr, st: &mut St) -> R<Res> {
        match self.st_ref().get(e) {
            E::BVar(_) => err("unexpected bound variable"),
            E::FVar(x) => Ok(Res { expr: e, ty: Some(self.fdecl(x).ty) }),
            E::MVar(m) => {
                if st.check() {
                    self.lth_check_mvar(m, &[], st);
                }
                Ok(Res { expr: e, ty: Some(self.mdecl(m).ty) })
            }
            E::Sort(u) => {
                let u1 = self.st().lv.succ(u);
                Ok(Res { expr: e, ty: Some(self.st().sort(u1)) })
            }
            E::Const(n, us) => {
                if !st.check() {
                    return Ok(Res { expr: e, ty: None });
                }
                match self.instantiate_type(n, us) {
                    Some(ty) => Ok(Res { expr: e, ty: Some(ty) }),
                    None => {
                        if self.find(n).is_none() {
                            err(format!("unknown constant `{}`", self.st_ref().names.display(n)))
                        } else {
                            err(format!("incorrect number of universe levels for `{}`", self.st_ref().names.display(n)))
                        }
                    }
                }
            }
            E::App(..) => self.lth_cached(e, st, |me, st| me.lth_visit_app_args(e, st)),
            E::Pi(..) => self.lth_cached(e, st, |me, st| me.lth_visit_forall(e, st)),
            E::Lam(..) | E::Let(..) => self.lth_cached(e, st, |me, st| me.lth_visit_lambda_let(e, st)),
            E::Nat(_) | E::BigNat(_) | E::Str(_) => Ok(Res { expr: e, ty: Some(self.infer(e)?) }),
            E::MData(kv, x) => {
                let r = self.lth_visit(x, st)?;
                let expr = if r.expr == x { e } else { self.st().mdata(kv, r.expr) };
                Ok(Res { expr, ty: r.ty })
            }
            E::Proj(s, i, x) => self.lth_cached(e, st, |me, st| {
                let r = me.lth_visit(x, st)?;
                me.lth_visit_proj(e, s, i, r, st)
            }),
        }
    }

    /// `visitApp`: the application of `f` to `a`, its type checked when checking.
    fn lth_app(&mut self, e: Expr, f: Res, a: Res, st: &mut St) -> R<Res> {
        let expr = match self.st_ref().get(e) {
            E::App(f0, a0) if f0 == f.expr && a0 == a.expr => e,
            _ => self.st().app(f.expr, a.expr),
        };
        if !st.check() {
            return Ok(Res { expr, ty: None });
        }
        let mut ft = self.lth_type(f, st)?;
        if !matches!(self.st_ref().get(ft), E::Pi(..)) {
            ft = self.whnf(ft)?;
        }
        let E::Pi(_, _, d, b) = self.st_ref().get(ft) else {
            return err("function expected");
        };
        let at = self.lth_type(a, st)?;
        if !self.is_def_eq(d, at)? {
            return err("application type mismatch");
        }
        Ok(Res { expr, ty: Some(self.st().instantiate1(b, a.expr)) })
    }

    /// `visitAppArgs`: when checking, every prefix of the application is cached.
    fn lth_visit_app_args(&mut self, e: Expr, st: &mut St) -> R<Res> {
        if st.check() {
            let (h, args) = self.st_ref().app_args(e);
            if let E::MVar(m) = self.st_ref().get(h) {
                let args = args.to_vec();
                self.lth_check_mvar(m, &args, st);
            }
            self.lth_app_go(e, st)
        } else {
            let expr = self.lth_app_go_unchecked(e, st)?;
            Ok(Res { expr, ty: None })
        }
    }

    fn lth_app_go(&mut self, e: Expr, st: &mut St) -> R<Res> {
        let E::App(f, a) = self.st_ref().get(e) else { return self.lth_visit(e, st) };
        let fr = self.lth_cached(f, st, |me, st| me.lth_app_go(f, st))?;
        let ar = self.lth_visit(a, st)?;
        self.lth_app(e, fr, ar, st)
    }

    fn lth_app_go_unchecked(&mut self, e: Expr, st: &mut St) -> R<Expr> {
        let E::App(f, a) = self.st_ref().get(e) else { return Ok(self.lth_visit(e, st)?.expr) };
        let f2 = self.lth_app_go_unchecked(f, st)?;
        let a2 = self.lth_visit(a, st)?.expr;
        Ok(if f2 == f && a2 == a { e } else { self.st().app(f2, a2) })
    }

    /// `visitForall`: the whole telescope entered, the domains' and body's levels giving its sort when checking.
    fn lth_visit_forall(&mut self, e: Expr, st: &mut St) -> R<Res> {
        if self.lth_can_skip(e, 5) {
            return Ok(Res { expr: e, ty: None });
        }
        let saved = self.lctx();
        let r = (|| {
            let mut xs: Vec<Expr> = Vec::new();
            let mut doms: Vec<Res> = Vec::new();
            let mut b = e;
            let body = loop {
                if self.st_ref().ex.lbr(b) == 0 && let Some(&r) = st.results.get(&b) {
                    break r;
                }
                match self.st_ref().get(b) {
                    E::Pi(n, bi, t, body) => {
                        let t = self.st().instantiate_rev(t, &xs);
                        let tr = self.lth_visit(t, st)?;
                        let tr = self.lth_ensure_type(tr, st)?;
                        xs.push(self.push_local(n, tr.expr, None, bi, false));
                        doms.push(tr);
                        b = body;
                    }
                    _ => {
                        let b = self.st().instantiate_rev(b, &xs);
                        break self.lth_visit(b, st)?;
                    }
                }
            };
            let ids: Vec<u32> = xs.iter().map(|&x| self.fvar_id(x)).collect();
            let mut out = self.st().abstract_fvars(body.expr, &ids);
            for i in (0..ids.len()).rev() {
                let d = self.fdecl(ids[i]).clone();
                let t = self.st().abstract_fvars(d.ty, &ids[..i]);
                out = self.st().pi(d.name, d.bi, t, out);
            }
            let ty = if st.check() {
                let body = self.lth_ensure_type(body, st)?;
                let E::Sort(mut u) = self.st_ref().get(body.ty.expect("checked sort")) else { unreachable!() };
                for dom in doms.iter().rev() {
                    let dt = self.lth_type(*dom, st)?;
                    let E::Sort(v) = self.st_ref().get(dt) else { return err("type expected") };
                    u = self.st().lv.imax(v, u);
                }
                Some(self.st().sort(u))
            } else {
                None
            };
            Ok(Res { expr: out, ty })
        })();
        self.set_lctx(saved);
        r
    }

    /// `visitLambdaLet`: the whole lambda/`let`/`have` telescope entered; each `let`'s value checked against its type
    /// under a dependent `let`, and the `let`s whose variables were never unfolded made `have`s (`finalize`).
    fn lth_visit_lambda_let(&mut self, e: Expr, st: &mut St) -> R<Res> {
        if self.lth_can_skip(e, 5) {
            return Ok(Res { expr: e, ty: None });
        }
        let saved = self.lctx();
        let outer_lets = st.let_fvars.len();
        let r = (|| {
            let mut xs: Vec<Expr> = Vec::new();
            let mut b = e;
            loop {
                match self.st_ref().get(b) {
                    E::Lam(n, bi, t, body) => {
                        let t = self.st().instantiate_rev(t, &xs);
                        let tr = self.lth_visit(t, st)?;
                        let tr = self.lth_ensure_type(tr, st)?;
                        xs.push(self.push_local(n, tr.expr, None, bi, false));
                        b = body;
                    }
                    E::Let(n, t, v, body, nondep) => {
                        let t = self.st().instantiate_rev(t, &xs);
                        let tr = self.lth_visit(t, st)?;
                        let tr = self.lth_ensure_type(tr, st)?;
                        let v = self.st().instantiate_rev(v, &xs);
                        let vr = self.lth_visit(v, st)?;
                        if st.check() {
                            let vt = self.lth_type(vr, st)?;
                            if !self.is_def_eq(tr.expr, vt)? {
                                return err("invalid let declaration: the value's type is not the declared one");
                            }
                        }
                        let x = self.push_local(n, tr.expr, Some(vr.expr), BI::Default, nondep);
                        if !nondep {
                            st.let_fvars.push(self.fvar_id(x));
                        }
                        xs.push(x);
                        b = body;
                    }
                    _ => break,
                }
            }
            let b = self.st().instantiate_rev(b, &xs);
            let body = self.lth_visit(b, st)?;
            self.lth_finalize(&xs, body, st)
        })();
        st.let_fvars.truncate(outer_lets);
        self.set_lctx(saved);
        r
    }

    /// `finalize`: the telescope rebuilt around `body`, a dependent `let` whose variable was never unfolded made a
    /// `have`.
    fn lth_finalize(&mut self, xs: &[Expr], body: Res, st: &mut St) -> R<Res> {
        self.trace_leaf(Class::LetToHaveDebug, |_| crate::md!["finalize ", MsgData::ExprArray(xs.to_vec()), ",", MsgData::Indent(body.expr)]);
        let ids: Vec<u32> = xs.iter().map(|&x| self.fvar_id(x)).collect();
        let mut expr = self.st().abstract_fvars(body.expr, &ids);
        let mut ty = body.ty.map(|t| self.st().abstract_fvars(t, &ids));
        for i in (0..ids.len()).rev() {
            let d = self.fdecl(ids[i]).clone();
            let t = self.st().abstract_fvars(d.ty, &ids[..i]);
            match d.val {
                None => {
                    expr = self.st().lam(d.name, d.bi, t, expr);
                    ty = ty.map(|b| self.st().pi(d.name, d.bi, t, b));
                }
                Some(v) => {
                    let nondep = d.nondep || {
                        let unfolded = self.zeta_tracked_contains(ids[i]);
                        if !unfolded {
                            st.count += 1;
                        }
                        !unfolded
                    };
                    let v = self.st().abstract_fvars(v, &ids[..i]);
                    expr = self.st().mk(E::Let(d.name, t, v, expr, nondep));
                    ty = ty.map(|b| {
                        if self.st_ref().has_loose_bvar(b, 0) {
                            self.st().mk(E::Let(d.name, t, v, b, nondep))
                        } else {
                            self.st().lower_loose(b, 1, 1)
                        }
                    });
                }
            }
        }
        Ok(Res { expr, ty })
    }

    /// `visitProj`: when checking, the field's type from the structure's constructor.
    fn lth_visit_proj(&mut self, e: Expr, s: Name, i: ProjIndex, r: Res, st: &mut St) -> R<Res> {
        let expr = match self.st_ref().get(e) {
            E::Proj(_, _, x) if x == r.expr => e,
            _ => self.st().mk(E::Proj(s, i, r.expr)),
        };
        if !st.check() {
            return Ok(Res { expr, ty: None });
        }
        let sty = self.lth_type(r, st)?;
        let sty = self.whnf(sty)?;
        let prop = self.is_prop(sty)?;
        let failed = |me: &mut Self| -> R<Res> {
            let parts = vec![
                "invalid projection".into(), MsgData::Indent(expr),
                "\nfrom type".into(), MsgData::Indent(sty),
            ];
            Err(Ex::error(me.message_from_parts(parts)))
        };
        let Some(i) = i.small() else { return failed(self) };
        let (h, targs) = self.st_ref().app_args(sty);
        let targs = targs.to_vec();
        let E::Const(sn, slv) = self.st_ref().get(h) else { return failed(self) };
        // `matchConstStructure`: any inductive type with one constructor.
        let Some((ctor, nparams, _)) = self.one_ctor_induct(sn) else { return failed(self) };
        let Some(&crate::env::Kind::Induct { nindices, .. }) = self.find(sn).map(|c| &c.kind) else { return failed(self) };
        if sn != s || (nparams + nindices) as usize != targs.len() {
            return failed(self);
        }
        let slv = self.st_ref().lv.list_get(slv).to_vec();
        let c = self.st().cnst(ctor, &slv);
        let c = self.st().apps(c, &targs[..nparams as usize]);
        let mut ct = self.infer(c)?;
        let mut args: Vec<Expr> = Vec::new();
        let mut j = 0;
        let mut last = ct;
        for k in 0..=i as usize {
            if !matches!(self.st_ref().get(ct), E::Pi(..)) {
                let inst = self.st().instantiate_rev(ct, &args[j..k]);
                ct = self.whnf(inst)?;
                j = k;
            }
            let E::Pi(_, _, dom, body) = self.st_ref().get(ct) else { return failed(self) };
            let dom = self.st().instantiate_rev(dom, &args[j..k]);
            if prop && !self.is_prop(dom)? {
                return failed(self);
            }
            args.push(self.st().proj(s, k as u32, r.expr));
            ct = body;
            last = dom;
        }
        let last = self.cleanup_annotations(last);
        Ok(Res { expr, ty: Some(last) })
    }
}
