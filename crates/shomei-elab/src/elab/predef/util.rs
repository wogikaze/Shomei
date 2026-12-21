//! Lean's telescopes and small `MetaM` helpers the definition machinery uses, on `Core`. Locals they introduce
//! stay in the local context; callers restore it.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{R, Transparency, err};
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// Lean's `mapLetDecl` closing: the `let` of the local `y` (its `nonDep` flag kept) around `b`, dropped when
    /// `used_only` and `b` does not use it.
    pub(super) fn let_close(&mut self, y: Expr, b: Expr, used_only: bool) -> R<Expr> {
        let b = self.m.instantiate_mvars(b);
        if used_only && !self.has_local(b, y) && !self.m.st_ref().ex.has_any_mvar(b) {
            return Ok(b);
        }
        let id = self.m.fvar_id(y);
        // `mkBinding`: metavariables whose context has the local are abstracted over it first.
        let b = self.m.elim_mvar_deps(&[id], b)?;
        if used_only && !self.has_local(b, y) {
            return Ok(b);
        }
        let d = self.m.fdecl(id).clone();
        let b = self.m.st().abstract_fvars(b, &[id]);
        Ok(self.m.st().mk(E::Let(d.name, d.ty, d.val.expect("a let-bound local"), b, d.nondep)))
    }

    /// Lean's `lambdaTelescope` (no `let`s): the leading lambdas of `e` as locals, and the body.
    pub(in crate::elab) fn lambda_telescope(&mut self, e: Expr) -> (Vec<Expr>, Expr) {
        self.lambda_bounded(e, usize::MAX)
    }

    /// `lambdaTelescope (cleanupAnnotations := true)`: binder types without annotations.
    pub(super) fn lambda_telescope_clean(&mut self, e: Expr) -> (Vec<Expr>, Expr) {
        let mut xs: Vec<Expr> = Vec::new();
        let mut body = e;
        while let E::Lam(x, bi, d, b) = self.m.st_ref().get(body) {
            let d = self.m.st().instantiate_rev(d, &xs);
            let d = self.cleanup_annotations(d);
            xs.push(self.m.push_local(x, d, None, bi, false));
            body = b;
        }
        let body = self.m.st().instantiate_rev(body, &xs);
        (xs, body)
    }

    /// Lean's `lambdaBoundedTelescope`: at most `n` leading lambdas.
    pub(in crate::elab) fn lambda_bounded(&mut self, e: Expr, n: usize) -> (Vec<Expr>, Expr) {
        let mut xs: Vec<Expr> = Vec::new();
        let mut body = e;
        while xs.len() < n {
            let E::Lam(x, bi, d, b) = self.m.st_ref().get(body) else { break };
            let d = self.m.st().instantiate_rev(d, &xs);
            xs.push(self.m.push_local(x, d, None, bi, false));
            body = b;
        }
        let body = self.m.st().instantiate_rev(body, &xs);
        (xs, body)
    }

    /// Lean's `forallBoundedTelescope`: at most `n` binders, putting the type in weak head normal form where no
    /// binder is manifest.
    pub(in crate::elab) fn forall_bounded(&mut self, t: Expr, n: usize) -> R<(Vec<Expr>, Expr)> {
        self.forall_bounded_core(t, n, false)
    }

    /// `forallBoundedTelescope` with `cleanupAnnotations`: the locals' types without `optParam`, `autoParam` and
    /// `outParam`.
    pub(in crate::elab) fn forall_bounded_clean(&mut self, t: Expr, n: usize) -> R<(Vec<Expr>, Expr)> {
        self.forall_bounded_core(t, n, true)
    }

    /// `forall_bounded` with the locals named by `names` where given (Lean's `withUserNames`).
    pub(super) fn forall_bounded_named(&mut self, t: Expr, n: usize, names: &[Name]) -> R<(Vec<Expr>, Expr)> {
        self.forall_bounded_core_named(t, n, false, names)
    }

    fn forall_bounded_core(&mut self, t: Expr, n: usize, clean: bool) -> R<(Vec<Expr>, Expr)> {
        self.forall_bounded_core_named(t, n, clean, &[])
    }

    fn forall_bounded_core_named(&mut self, t: Expr, n: usize, clean: bool, names: &[Name]) -> R<(Vec<Expr>, Expr)> {
        let mut xs: Vec<Expr> = Vec::new();
        let mut t = t;
        let mut start = 0;
        while xs.len() < n {
            if let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) {
                let d = self.m.st().instantiate_rev(d, &xs[start..]);
                let d = if clean { self.cleanup_annotations(d) } else { d };
                let x = names.get(xs.len()).copied().unwrap_or(x);
                let x = self.m.push_local(x, d, None, bi, false);
                xs.push(x);
                t = b;
            } else {
                if start < xs.len() {
                    t = self.m.st().instantiate_rev(t, &xs[start..]);
                    start = xs.len();
                }
                let w = self.m.whnf(t)?;
                if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                    break;
                }
                t = w;
            }
        }
        if start < xs.len() {
            t = self.m.st().instantiate_rev(t, &xs[start..]);
        }
        Ok((xs, t))
    }

    /// Lean's `instantiateForall`: the body of `t`'s binders instantiated with `args`.
    pub(in crate::elab) fn instantiate_forall(&mut self, t: Expr, args: &[Expr]) -> R<Expr> {
        let mut t = t;
        let mut i = 0;
        while i < args.len() {
            let start = i;
            while i < args.len() && let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                t = b;
                i += 1;
            }
            if i > start {
                t = self.m.st().instantiate_rev(t, &args[start..i]);
            } else {
                t = self.m.whnf(t)?;
                if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                    return err("invalid instantiateForall, too many arguments");
                }
            }
        }
        Ok(t)
    }

    /// Lean's `instantiateLambda`: `whnf` where `e` is not a lambda.
    pub(super) fn instantiate_lambda(&mut self, e: Expr, args: &[Expr]) -> R<Expr> {
        let mut e = e;
        let mut i = 0;
        while i < args.len() {
            let start = i;
            while i < args.len() && let E::Lam(_, _, _, b) = self.m.st_ref().get(e) {
                e = b;
                i += 1;
            }
            if i > start {
                e = self.m.st().instantiate_rev(e, &args[start..i]);
            } else {
                e = self.m.whnf(e)?;
                if !matches!(self.m.st_ref().get(e), E::Lam(..)) {
                    return err("invalid instantiateLambda, too many arguments");
                }
            }
        }
        Ok(e)
    }

    /// Lean's `arrowDomainsN`: the domains of the first `n` binders of `t`, none depending on another.
    pub(in crate::elab) fn arrow_domains_n(&mut self, n: usize, t: Expr) -> R<Vec<Expr>> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.forall_bounded(t, n)?;
            if xs.len() != n {
                return self.throw_msg(crate::md!["type ", t, format!(" does not have {n} parameters")]);
            }
            let mut tys = Vec::new();
            for &x in &xs {
                let ty = self.m.fdecl(self.m.fvar_id(x)).ty;
                if xs.iter().any(|&y| self.has_local(ty, y)) {
                    return self.throw_msg(crate::md!["unexpected dependent type ", ty, " in ", t]);
                }
                tys.push(ty);
            }
            Ok(tys)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `inferArgumentTypesN`.
    pub(super) fn infer_argument_types_n(&mut self, n: usize, e: Expr) -> R<Vec<Expr>> {
        let t = self.m.infer(e)?;
        self.arrow_domains_n(n, t)
    }

    /// Whether the local `x` occurs in `e`.
    pub(super) fn has_local(&self, e: Expr, x: Expr) -> bool {
        let st = self.m.st_ref();
        if !st.has_fvar(e) {
            return false;
        }
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if e == x {
                return true;
            }
            if !st.has_fvar(e) || !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    /// Lean's `dependsOn` for a local given as a term.
    pub(super) fn depends_on_local(&mut self, e: Expr, x: Expr) -> bool {
        let i = self.m.fvar_id(x);
        self.expr_depends_on(e, i)
    }

    /// Lean's `whnfD`: `whnf` at default transparency.
    pub(in crate::elab) fn whnf_d(&mut self, e: Expr) -> R<Expr> {
        self.m.with_transparency(Transparency::Default, |m| m.whnf(e))
    }

    /// `isDefEq` at reducible transparency.
    pub(super) fn is_def_eq_reducible(&mut self, a: Expr, b: Expr) -> R<bool> {
        self.m.with_transparency(Transparency::Reducible, |m| m.is_def_eq(a, b))
    }

    /// `isDefEq` that leaves the metavariable context as it was when it fails (Lean's `isDefEqGuarded` minus
    /// exceptions).
    pub(in crate::elab) fn is_def_eq_guarded(&mut self, a: Expr, b: Expr) -> bool {
        let s = self.m.save();
        match self.m.is_def_eq(a, b) {
            Ok(true) => true,
            _ => {
                self.m.restore(s);
                false
            }
        }
    }

    /// `Expr.const n us`.
    pub(super) fn cnst(&mut self, n: Name, us: &[Level]) -> Expr {
        self.m.st().cnst(n, us)
    }

    /// A fresh local of type `ty`.
    pub(super) fn local(&mut self, n: Name, ty: Expr) -> Expr {
        self.m.push_local(n, ty, None, BI::Default, false)
    }

    /// Lean's `MVarId.cleanup`: the goal `g` in a context of the locals its target uses, their dependencies, and the
    /// propositions and local definitions mentioning a used local; returns the new goal. A `have`'s value is not
    /// looked at (`LocalDecl.value?`).
    pub(in crate::elab) fn mvar_cleanup(&mut self, g: u32) -> R<u32> {
        let saved = self.m.lctx();
        let target = self.goal_type(g);
        let lctx = self.m.lctx();
        let decls = self.m.ctx_fvars(lctx);
        let mut used: rustc_hash::FxHashSet<u32> = Default::default();
        let mut todo: Vec<u32> = self.fvars_of(target).into_iter().collect();
        loop {
            while let Some(x) = todo.pop() {
                if used.insert(x) {
                    let d = self.m.fdecl(x).clone();
                    todo.extend(self.fvars_of(d.ty));
                    if let Some(v) = d.val.filter(|_| !d.nondep) {
                        todo.extend(self.fvars_of(v));
                    }
                }
            }
            let mut changed = false;
            for &x in &decls {
                if used.contains(&x) {
                    continue;
                }
                let d = self.m.fdecl(x).clone();
                let prop_dep = self.m.is_prop(d.ty)? && self.fvars_of(d.ty).iter().any(|y| used.contains(y));
                let val_dep = d.val.filter(|_| !d.nondep).is_some_and(|v| self.fvars_of(v).iter().any(|y| used.contains(y)));
                if prop_dep || val_dep {
                    todo.push(x);
                    changed = true;
                    break;
                }
            }
            if !changed {
                break;
            }
        }
        let unused: Vec<u32> = decls.iter().copied().filter(|x| !used.contains(x)).collect();
        let new_lctx = self.m.ctx_erase(lctx, &unused);
        self.m.set_lctx(new_lctx);
        let ng = self.new_goal_of(g, target);
        self.m.set_lctx(saved);
        self.m.assign(g, ng);
        Ok(self.mvar_id(ng))
    }
}

