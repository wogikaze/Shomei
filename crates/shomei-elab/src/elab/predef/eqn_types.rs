//! Equation statements from the definition's unfolding equality (Lean's `mkEqnTypes`).
//! Each alternative has the local context produced by the matcher's splitter.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{MKind, R, Transparency, err};
use crate::name::Name;

use rustc_hash::{FxHashMap, FxHashSet};

impl<C: Core> Elab<C> {
    pub(super) fn mk_eqn_types(&mut self, decl_names: &[Name], target: Expr) -> R<Vec<Expr>> {
        let root = self.m.new_mvar(target, MKind::SyntheticOpaque);
        let mut pending = vec![self.mvar_id(root)];
        let mut out = Vec::new();
        while let Some(g) = pending.pop() {
            if !self.m.tick() { return Err(self.m.limit_error("mkEqnTypes")); }
            let target = self.goal_type(g);
            if let Some((_, lhs, rhs)) = self.match_eq(target)? {
                let mut r = rhs;
                loop {
                    match self.m.st_ref().get(r) {
                        E::Let(_, _, v, b, _) => r = self.m.st().instantiate1(b, v),
                        E::MData(_, b) => r = b,
                        _ => break,
                    }
                }
                if r != rhs {
                    let ty = self.mk_eq(lhs, r)?;
                    let next = self.new_goal_of(g, ty);
                    self.m.assign(g, next);
                    pending.push(self.mvar_id(next));
                    continue;
                }
            }
            if self.should_use_simp_match(target) {
                let next = self.simp_match_target(g)?;
                if next != g {
                    pending.push(next);
                    continue;
                }
            }
            if let Some(gs) = self.split_equation_match(g, target, decl_names) {
                pending.extend(gs.into_iter().rev());
                continue;
            }
            out.push(self.save_eqn(g)?);
        }
        Ok(out)
    }

    /// Lean's `shouldUseSimpMatch`: a matcher application with a constructor application as a discriminant.
    fn should_use_simp_match(&mut self, e: Expr) -> bool {
        let mut stack = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            if let Some(ma) = self.match_matcher_app(x, false) {
                for &d in &ma.discrs {
                    if self.m.is_constructor_app(d).is_some() {
                        return true;
                    }
                }
            }
            match self.m.st_ref().get(x) {
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        false
    }

    /// Lean's `reduceMatcher?`: the matcher applied to locals for its alternatives is reduced; when the result
    /// is one of them applied to arguments, the alternative applied to those, beta-reduced.
    pub(super) fn reduce_matcher_app(&mut self, e: Expr) -> R<Option<Expr>> {
        let e = self.m.st().strip_mdata(e);
        let ma = crate::or_none!(self.match_matcher_app(e, false));
        let saved = self.m.lctx();
        let r = (|| -> R<Option<(usize, Vec<Expr>)>> {
            let f = self.m.st_ref().app_fn(e);
            let mut pre = ma.params.to_vec();
            pre.push(ma.motive);
            pre.extend(ma.discrs.iter().copied());
            let aux = self.m.st().apps(f, &pre);
            let ty = self.m.infer(aux)?;
            let (hs, _) = self.forall_bounded(ty, ma.alts.len())?;
            let app = self.m.st().apps(aux, &hs);
            // `simpMatch` and `MatchEqs` run with `etaStruct := .none`.
            let r = self.m.with_eta_struct(false, |me| me.with_transparency(Transparency::Default, |me| me.whnf_core(app)))?;
            let (h, rargs) = self.m.st_ref().app_args(r);
            let j = crate::or_none!(hs.iter().position(|&x| x == h));
            let rargs = rargs.to_vec();
            Ok(Some((j, rargs)))
        })();
        self.m.set_lctx(saved);
        let (j, rargs) = crate::or_none!(r?);
        let res = self.m.st().apps(ma.alts[j], &rargs);
        let res = self.m.st().apps(res, &ma.remaining);
        Ok(Some(self.m.st().head_beta(res)))
    }

    /// Lean's `findMatchToSplit?`: a matcher application with a local discriminant, not under a binder it
    /// depends on, not inside a `.brecOn` or `WellFounded.fix`.
    fn find_match_to_split(&mut self, e: Expr, decl_names: &[Name], bad: &rustc_hash::FxHashSet<Expr>) -> Option<Expr> {
        let fix = self.m.n("WellFounded.fix");
        let split_all = decl_names.is_empty() || self.m.opts().deep_recursive_split;
        let mut stack = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            let visit = self.m.st_ref().ex.lbr(x) > 0 || bad.contains(&x);
            if !visit {
                if let Some(ma) = self.match_matcher_app(x, false) {
                    if ma.discrs.iter().any(|&d| matches!(self.m.st_ref().get(d), E::FVar(_)))
                        && (split_all
                            || ma.alts.iter().any(|&alt| self.has_bound_recursive_app(alt, decl_names)))
                    {
                        return Some(x);
                    }
                } else if let Some(c) = self.m.st_ref().const_name(self.m.st_ref().app_fn(x))
                    && (c == fix || self.is_brec_on_recursor(c))
                {
                    continue;
                }
            }
            // Lean's `findExt?` visits the head and arguments of an application,
            // without visiting partial applications in between.
            match self.m.st_ref().get(x) {
                E::App(mut head, argument) => {
                    stack.push(argument);
                    while let E::App(f, a) = self.m.st_ref().get(head) {
                        stack.push(a);
                        head = f;
                    }
                    stack.push(head);
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        None
    }

    fn has_bound_recursive_app(&self, alt: Expr, names: &[Name]) -> bool {
        let st = self.m.st_ref();
        let mut todo = vec![alt];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue; }
            if st.ex.lbr(e) != 0 && st.head_const(e).is_some_and(|n| names.contains(&n)) {
                return true;
            }
            match st.get(e) {
                E::App(f, a) => todo.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
                E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
                E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
                _ => {}
            }
        }
        false
    }

    /// Try each closed matcher with a variable discriminant, keeping only a successful split.
    fn split_equation_match(&mut self, g: u32, target: Expr, decl_names: &[Name]) -> Option<Vec<u32>> {
        let mut bad = rustc_hash::FxHashSet::default();
        while let Some(e) = self.find_match_to_split(target, decl_names, &bad) {
            let saved = self.save_elab();
            match self.split_match(g, e) {
                Ok(gs) => return Some(gs),
                Err(_) => {
                    self.restore_elab(&saved);
                    self.goal_type(g);
                    bad.insert(e);
                }
            }
        }
        None
    }

    /// Lean's `saveEqn`: the goal closed over the locals its target mentions, their dependencies, and the
    /// propositions about them that are not just equations eliminating a local, then `simpEqnType`.
    fn save_eqn(&mut self, goal: u32) -> R<Expr> {
        let target = self.goal_type(goal);
        let locals = self.m.ctx_fvars(self.m.lctx());
        let mut used: FxHashSet<u32> = self.fvars_of(target).into_iter().collect();
        for &id in locals.iter().rev() {
            if used.contains(&id) {
                let ty = self.m.instantiate_mvars(self.m.fdecl(id).ty);
                used.extend(self.fvars_of(ty));
            }
        }
        let mut order: Vec<_> = locals.iter().copied().filter(|id| used.contains(id)).collect();
        // The target's dependencies come first. Append each relevant hypothesis with its
        // dependencies in context order, as in `saveEqn.pushDecl`.
        let positions: FxHashMap<_, _> = locals.iter().enumerate().map(|(i, &id)| (id, i)).collect();
        loop {
            let start = order.len();
            for &id in &locals {
                if used.contains(&id) { continue; }
                let ty = self.m.instantiate_mvars(self.m.fdecl(id).ty);
                if !self.m.is_prop(ty)? || !self.fvars_of(ty).iter().any(|x| used.contains(x)) {
                    continue;
                }
                if let Some((_, lhs, rhs)) = self.match_eq(ty)?
                    && [lhs, rhs].iter().any(|&e| matches!(self.m.st_ref().get(e), E::FVar(x) if !used.contains(&x)))
                {
                    continue;
                }
                self.push_eqn_local(id, &positions, &mut used, &mut order);
            }
            if start == order.len() { break; }
        }
        let ctx: Vec<_> = order.into_iter().map(|id| self.m.st().fvar(id)).collect();
        let ty = self.m.mk_forall(&ctx, target)?;
        self.simp_eqn_type(ty)
    }

    fn push_eqn_local(&mut self, id: u32, positions: &FxHashMap<u32, usize>, used: &mut FxHashSet<u32>, order: &mut Vec<u32>) {
        if !used.insert(id) { return; }
        let ty = self.m.instantiate_mvars(self.m.fdecl(id).ty);
        let mut deps = self.fvars_of(ty);
        deps.sort_unstable_by_key(|x| positions[x]);
        for x in deps {
            self.push_eqn_local(x, positions, used, order);
        }
        order.push(id);
    }

    /// Lean's `simpEqnType`: named patterns and trivial hypotheses eliminated.
    fn simp_eqn_type(&mut self, ty: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let ty = self.m.instantiate_mvars(ty);
            let (ys, body) = self.m.forall_telescope_reducing(ty)?;
            let proof_vars = self.named_pattern_proofs(body);
            let mut t = self.unfold_named_pattern(body);
            let mut eliminated: Vec<Expr> = Vec::new();
            let mut pending: Vec<Expr> = Vec::new();
            for &y in ys.iter().rev() {
                let yt = self.m.fdecl(self.m.fvar_id(y)).ty;
                if proof_vars.contains(&y) {
                    if !pending.is_empty() {
                        pending.reverse();
                        t = self.m.mk_forall(&pending, t)?;
                        pending.clear();
                    }
                    let Some((_, x, rhs)) = self.match_eq(yt)? else { return err("unexpected hypothesis in alternative") };
                    if !matches!(self.m.st_ref().get(x), E::FVar(_)) {
                        return err("unexpected hypothesis in alternative");
                    }
                    eliminated.push(x);
                    let xi = self.m.fvar_id(x);
                    t = self.replace_fvar(t, xi, rhs);
                } else if eliminated.contains(&y) {
                    if !pending.is_empty() {
                        pending.reverse();
                        t = self.m.mk_forall(&pending, t)?;
                        pending.clear();
                    }
                    if self.has_local(t, y) {
                        pending.push(y);
                    }
                } else {
                    if let Some((_, l, r)) = self.match_eq(yt)?
                        && self.m.with_transparency(Transparency::Reducible, |m| m.is_def_eq(l, r)).unwrap_or(false)
                    {
                        if !pending.is_empty() {
                            pending.reverse();
                            t = self.m.mk_forall(&pending, t)?;
                            pending.clear();
                        }
                        if !self.has_local(t, y) {
                            continue;
                        }
                        if !self.lhs_depends_on(t, y)? {
                            let refl = self.mk_eq_refl(l)?;
                            let yi = self.m.fvar_id(y);
                            t = self.replace_fvar(t, yi, refl);
                            continue;
                        }
                    }
                    pending.push(y);
                }
            }
            if !pending.is_empty() {
                pending.reverse();
                t = self.m.mk_forall(&pending, t)?;
            }
            Ok(t)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// The locals `h` of the `namedPattern _ _ _ h` in `e`.
    fn named_pattern_proofs(&mut self, e: Expr) -> Vec<Expr> {
        let np = self.m.n("namedPattern");
        let st = self.m.st_ref();
        let mut out = Vec::new();
        let mut stack = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            let (f, args) = st.app_args(x);
            if st.const_name(f) == Some(np) && args.len() == 4 {
                let mut proof = args[3];
                while let E::MData(_, inner) = st.get(proof) { proof = inner; }
                if matches!(st.get(proof), E::FVar(_)) && !out.contains(&proof) { out.push(proof); }
            }
            match st.get(x) {
                E::App(a, b) => stack.extend([a, b]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        out
    }

    /// `lhsDependsOn`: whether the left side of the equation under `t`'s binders mentions `y`.
    fn lhs_depends_on(&mut self, t: Expr, y: Expr) -> R<bool> {
        let saved = self.m.lctx();
        let (_, body) = self.m.forall_telescope(t);
        let r = match self.match_eq(body)? {
            Some((_, l, _)) => self.has_local(l, y),
            None => self.has_local(body, y),
        };
        self.m.set_lctx(saved);
        Ok(r)
    }
}
