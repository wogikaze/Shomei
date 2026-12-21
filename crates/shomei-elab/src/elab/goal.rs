//! Goal manipulation (Lean's `Meta/Tactic`): reverting and introducing variables, clearing,
//! asserting, and substituting equations, on goals given by their metavariable.
use crate::meta::kabstract::Occurrences;
use crate::meta::msg_data::MsgData;
use super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R, err};
use crate::name::Name;
use rustc_hash::FxHashMap;

/// Lean's `FVarSubst`: what free variables of an old goal became in a new one.
pub type FVarSubst = FxHashMap<u32, Expr>;

impl<C: Core> Elab<C> {
    /// A goal of type `ty` replacing goal `g`, with `g`'s tag (as Lean's goal replacements keep it).
    pub(super) fn new_goal_of(&mut self, g: u32, ty: Expr) -> Expr {
        let tag = self.m.mdecl(g).user_name;
        self.m.new_mvar_named(ty, MKind::SyntheticOpaque, tag)
    }

    /// Lean's `MVarId.rename` changes one local declaration's display name and retains its identity.
    pub(super) fn rename_goal_local(&mut self, goal: u32, fvar: u32, name: Name) -> R<u32> {
        if self.m.is_assigned(goal) {
            return err("Tactic `rename` failed: The metavariable below has already been assigned\n\nNote: This likely indicates an internal error in this tactic or a prior one");
        }
        let decl = self.m.mdecl(goal);
        let (mut ctx, ty) = (decl.lctx, decl.ty);
        let Some(local) = self.m.local_fvar(ctx, fvar) else {
            return err("unknown free variable");
        };
        let mut tail = Vec::new();
        while let Some((prev, x)) = self.m.ctx_tail(ctx) {
            let old = self.m.local_name(ctx, x);
            let bi = self.m.local_bi(ctx, x);
            ctx = prev;
            if x == local {
                ctx = self.m.ctx_push_bi(ctx, x, name, bi);
                break;
            }
            tail.push((x, old, bi));
        }
        for (x, old, bi) in tail.into_iter().rev() {
            ctx = self.m.ctx_push_bi(ctx, x, old, bi);
        }
        let outer = self.m.lctx();
        self.m.set_lctx(ctx);
        let next = self.new_goal_of(goal, ty);
        self.m.set_lctx(outer);
        self.m.assign(goal, next);
        Ok(self.mvar_id(next))
    }

    /// Lean's `MVarId.replaceTargetDefEq`: `g` itself when its target is `target_new`, else a goal of the
    /// definitionally equal `target_new` with `g`'s tag, assigned to `g` under `mkExpectedTypeHint`.
    pub(super) fn replace_target_def_eq(&mut self, g: u32, target_new: Expr) -> R<u32> {
        let raw = self.m.mdecl(g).ty;
        if self.m.st_ref().expr_equal(raw, target_new, true) {
            return Ok(g);
        }
        let target = self.goal_type(g);
        let target_new = self.m.instantiate_mvars(target_new);
        if self.m.st_ref().expr_equal(target, target_new, true) {
            let d = self.m.mdecl(g);
            let (lctx, kind, depth, user_name) = (d.lctx, d.kind, d.depth, d.user_name);
            self.m.redeclare_mvar(g, target, lctx, kind, depth, user_name);
            return Ok(g);
        }
        let ng = self.new_goal_of(g, target_new);
        let u = self.m.get_level(target)?;
        let value = self.mk_const_app("id", &[u], &[target, ng]);
        self.m.assign(g, value);
        Ok(self.mvar_id(ng))
    }

    /// The goal's raw type (`MVarId.getType`), with the local context set to the goal's, without
    /// instantiating metavariables (preserving delayed metavariables across `revert`, `assert`, `subst`).
    pub(super) fn raw_goal_type(&mut self, g: u32) -> Expr {
        let d = self.m.mdecl(g);
        let (ty, lctx) = (d.ty, d.lctx);
        self.m.set_lctx(lctx);
        ty
    }

    /// The goal's instantiated type, with the local context set to the goal's.
    pub(super) fn goal_type(&mut self, g: u32) -> Expr {
        let ty = self.raw_goal_type(g);
        self.m.instantiate_mvars(ty)
    }

    /// Whether `e` mentions the free variable `x`.
    pub(super) fn depends_on(&mut self, e: Expr, x: u32) -> bool {
        self.fvar_dependency(e, x, false)
    }

    /// Lean's `exprDependsOn` includes a free variable an unassigned metavariable could capture: one whose context
    /// declares the same Lean free variable, as itself or as an alias (a hypothesis `replaceLocalDeclDefEq` retyped).
    pub(super) fn expr_depends_on(&mut self, e: Expr, x: u32) -> bool {
        self.fvar_dependency(e, x, true)
    }

    fn fvar_dependency(&mut self, e: Expr, x: u32, include_mvar_context: bool) -> bool {
        let mut seen = self.m.st().pool.take();
        let mut todo = vec![e];
        let mut found = false;
        while let Some(e) = todo.pop() {
            if !self.m.st_ref().has_mvar(e) {
                if self.m.st().contains_fvar(e, x) { found = true; break; }
                continue;
            }
            if seen.get(e, 0).is_some() { continue; }
            seen.put(e, 0, e);
            match self.m.st_ref().get(e) {
                E::MVar(m) => {
                    if let Some(value) = self.m.assignment(m) {
                        todo.push(value);
                    } else if include_mvar_context && self.m.local_fvar(self.m.mdecl(m).lctx, x).is_some() {
                        found = true;
                        break;
                    }
                }
                E::App(f, a) => {
                    // Instantiation beta-reduces assigned metavariable heads, which can discard arguments.
                    let head = self.m.st_ref().app_fn(e);
                    if matches!(self.m.st_ref().get(head), E::MVar(_)) {
                        let instantiated = self.m.instantiate_mvars(e);
                        if instantiated != e { todo.push(instantiated); continue; }
                    }
                    todo.extend([a, f]);
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
                E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
                E::Proj(_, _, a) | E::MData(_, a) => todo.push(a),
                _ => {}
            }
        }
        self.m.st().pool.give(seen);
        found
    }

    /// Lean's `localDeclDependsOn`: nondependent `have` values are generalized, while
    /// ordinary `let` values and every declaration's type contribute dependencies.
    pub(super) fn decl_depends_on(&mut self, y: u32, x: u32) -> bool {
        let d = self.m.fdecl(y);
        let (t, v) = (d.ty, d.visible_value());
        self.expr_depends_on(t, x) || v.is_some_and(|v| self.expr_depends_on(v, x))
    }

    /// Lean's `collectForwardDeps`: `xs` and the later variables of the current context that depend
    /// on them, in context order, or `xs` first when `preserve_order`.
    pub(super) fn collect_forward_deps(&mut self, xs: &[u32], preserve_order: bool) -> Vec<u32> {
        let lctx = self.m.lctx();
        let all = self.m.ctx_fvars(lctx);
        // A term may name a variable by another of its declarations (an alias): use the context's.
        let xs: Vec<u32> = xs.iter().map(|&x| self.m.local_fvar(lctx, x).unwrap_or(x)).collect();
        let xs = &xs[..];
        let mut out: Vec<u32> = if preserve_order { xs.to_vec() } else { Vec::new() };
        let Some(start) = all.iter().position(|x| xs.contains(x)) else { return out };
        for &y in &all[start..] {
            if out.contains(&y) {
                continue;
            }
            let deps: Vec<u32> = out.clone();
            if xs.contains(&y) || deps.iter().any(|&x| self.decl_depends_on(y, x)) {
                out.push(y);
            }
        }
        out
    }

    /// Lean's `MVarId.revert`: the reverted variables (with their forward dependencies) and the new
    /// goal `∀ xs, target`.
    pub(super) fn revert(&mut self, g: u32, xs: &[u32], preserve_order: bool) -> R<(Vec<u32>, u32)> {
        for &x in xs {
            if self.aux_rec_name(x).is_some() {
                let name = self.m.local_name(self.m.mdecl(g).lctx, x);
                return err(format!("Failed to revert `{}`: It is an auxiliary declaration created to represent a recursive reference to an in-progress definition", self.m.st_ref().names.display(name)));
            }
        }
        self.revert_clearing_aux(g, xs, preserve_order)
    }

    /// Reverting a context suffix also clears explicitly selected recursive references.
    pub(super) fn revert_clearing_aux(&mut self, mut g: u32, xs: &[u32], preserve_order: bool) -> R<(Vec<u32>, u32)> {
        if xs.is_empty() {
            return Ok((Vec::new(), g));
        }
        self.m.set_lctx(self.m.mdecl(g).lctx);
        let mut to_revert = self.collect_forward_deps(xs, preserve_order);
        if !self.aux_rec_decls.is_empty() {
            for &x in &to_revert {
                if self.aux_rec_name(x).is_some() {
                    g = self.clear(g, x)?;
                }
            }
            to_revert.retain(|x| self.aux_rec_name(*x).is_none());
        }
        let target = self.raw_goal_type(g);
        let lctx = self.m.lctx();
        let ty = self.revert_type(&to_revert, target)?;
        let new_lctx = self.m.ctx_erase(lctx, &to_revert);
        self.m.set_lctx(new_lctx);
        let ng = self.new_goal_of(g, ty);
        self.m.set_lctx(lctx);
        // `mkMVarApp`: the new goal applied to its binders' variables (a `let` is no binder).
        let kept: Vec<u32> = to_revert
            .iter()
            .copied()
            .filter(|&x| {
                let d = self.m.fdecl(x);
                d.val.is_none() || d.nondep
            })
            .collect();
        let args: Vec<Expr> = kept.iter().map(|&x| self.m.st().fvar(x)).collect();
        let v = self.m.st().apps(ng, &args);
        self.m.assign(g, v);
        Ok((to_revert, self.mvar_id(ng)))
    }

    /// Lean's `mkAuxMVarType` as `revert` calls it, on the goal made natural (`usedLetOnly := false`): `∀ xs,
    /// target`, a `have` a binder, a `let x := v` kept as a `let`, used or not.
    fn revert_type(&mut self, xs: &[u32], target: Expr) -> R<Expr> {
        let e = self.m.elim_mvar_deps(xs, target)?;
        let mut r = self.m.st().abstract_fvars(e, xs);
        let lctx = self.m.lctx();
        for i in (0..xs.len()).rev() {
            let d = self.m.fdecl(xs[i]).clone();
            let name = self.m.local_name(lctx, xs[i]);
            let t = self.m.st().head_beta(d.ty);
            let t = self.m.elim_mvar_deps(xs, t)?;
            let t = self.m.st().abstract_fvars(t, &xs[..i]);
            r = match d.val {
                None => self.m.st().pi(name, d.bi, t, r),
                Some(_) if d.nondep => self.m.st().pi(name, BI::Default, t, r),
                Some(v) => {
                    let v = self.m.elim_mvar_deps(xs, v)?;
                    let v = self.m.st().abstract_fvars(v, &xs[..i]);
                    self.m.st().mk(E::Let(name, t, v, r, false))
                }
            };
        }
        Ok(r)
    }

    /// `MVarId.intros`: every leading binder of the target introduced, with inaccessible names.
    pub(super) fn intros(&mut self, g: u32) -> R<u32> {
        let mut t = self.m.instantiate_mvars(self.m.mdecl(g).ty);
        let mut n = 0;
        loop {
            match self.m.st_ref().get(t) {
                E::Pi(_, _, _, b) | E::Let(_, _, _, b, _) => {
                    n += 1;
                    t = b;
                }
                E::MData(_, x) => t = x,
                _ => break,
            }
        }
        Ok(self.intro_n(g, n, &[], false, false)?.1)
    }

    /// Lean's `introNCore`: introduce `n` binders of the goal, named by `names` in order (for the
    /// explicit binders only when `explicit_only`; `_` and missing names make inaccessible names, or
    /// keep the binder names when `preserve`).
    pub(super) fn intro_n(&mut self, g: u32, n: usize, names: &[Name], explicit_only: bool, preserve: bool) -> R<(Vec<u32>, u32)> {
        if n == 0 {
            return Ok((Vec::new(), g));
        }
        let saved = self.m.lctx();
        let decl = self.m.mdecl(g);
        let mut ty = decl.ty;
        self.m.set_lctx(decl.lctx);
        let result = (|| {
            if self.m.is_assigned(g) {
                return self.intro_error(g, "The metavariable below has already been assigned\n\nNote: This likely indicates an internal error in this tactic or a prior one");
            }
            let mut xs = Vec::new();
            let mut names = names.iter().copied();
            let mut start = 0;
            let underscore = self.m.n("_");
            while xs.len() < n {
                let (binder, bi, domain, value, body) = match self.m.st_ref().get(ty) {
                    E::Pi(name, bi, domain, body) => (name, bi, domain, None, body),
                    E::Let(name, domain, value, body, _) => (name, BI::Default, domain, Some(value), body),
                    _ => {
                        ty = self.m.st().instantiate_rev(ty, &xs[start..]);
                        start = xs.len();
                        ty = self.m.instantiate_mvars(ty);
                        ty = self.cleanup_annotations(ty);
                        if !matches!(self.m.st_ref().get(ty), E::Pi(..) | E::Let(..)) {
                            ty = self.m.whnf(ty)?;
                            if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                                return self.intro_error(g, "There are no additional binders or `let` bindings in the goal to introduce");
                            }
                        }
                        continue;
                    }
                };
                let domain = self.m.st().instantiate_rev(domain, &xs[start..]);
                let domain = self.m.st().head_beta(domain);
                let value = value.map(|v| self.m.st().instantiate_rev(v, &xs[start..]));
                let given = if explicit_only && bi != BI::Default { None } else { names.next() };
                let name = match given {
                    Some(name) if name != underscore => name,
                    _ => {
                        let binder = if binder.is_anon() { self.macro_scoped("a") } else { binder };
                        if preserve { binder } else { self.fresh_binder_name_for_tactic(binder) }
                    }
                };
                xs.push(self.m.push_local(name, domain, value, bi, false));
                ty = body;
            }
            let ty = self.m.st().instantiate_rev(ty, &xs[start..]);
            let ty = self.m.st().head_beta(ty);
            let goal = self.new_goal_of(g, ty);
            let proof = self.m.mk_lambda(&xs, goal)?;
            self.m.assign(g, proof);
            Ok((xs.iter().map(|&x| self.m.fvar_id(x)).collect(), self.mvar_id(goal)))
        })();
        self.m.set_lctx(saved);
        result
    }

    fn intro_error<A>(&mut self, g: u32, message: &str) -> R<A> {
        self.throw_tactic_ex("introN", g, message.into())
    }

    /// Lean's `mkFreshBinderNameForTactic`: under `tactic.hygienic` an inaccessible name based on `n`, otherwise
    /// `n` without macro scopes made unused in the local context (`getUnusedName`).
    pub(super) fn fresh_binder_name_for_tactic(&mut self, n: Name) -> Name {
        if self.m.opts().tactic_hygienic && !self.suppress_tactic_hygiene {
            let scope = self.fresh_macro_scope();
            return self.add_scope(n, scope);
        }
        let used: Vec<Name> = self.m.ctx_named(self.m.lctx()).into_iter().map(|(_, n)| n).collect();
        self.unused_name(n, &used)
    }

    /// Lean's `LocalContext.getUnusedName`: `n` without macro scopes, or with the first index `_i` making it not
    /// among `used`.
    pub(super) fn unused_name(&mut self, n: Name, used: &[Name]) -> Name {
        let base = self.m.st().names.erase_macro_scopes(n);
        if !used.contains(&base) {
            return base;
        }
        let mut i = 1;
        loop {
            let c = self.append_index_after(base, i);
            if !used.contains(&c) {
                return c;
            }
            i += 1;
        }
    }

    /// Lean's `withOptions (tactic.hygienic.set · false)`.
    pub(super) fn without_tactic_hygiene<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = std::mem::replace(&mut self.suppress_tactic_hygiene, true);
        let r = f(self);
        self.suppress_tactic_hygiene = saved;
        r
    }

    /// `x._@._hyg.N`: an inaccessible name based on a binder name (Lean's `mkFreshUserName`).
    pub(super) fn inaccessible(&mut self, n: Name) -> Name {
        let base = if n.is_anon() { "a".to_string() } else { self.m.st_ref().names.display(self.m.st_ref().names.erase_macro_scopes(n)) };
        self.macro_scoped(&base)
    }

    /// Lean's `MVarId.clear`: the new goal's type is `g`'s as it is, its metavariables uninstantiated (an `induction`
    /// alternative's `?motive …` stays one, without the annotations of the goal its motive abstracts).
    pub(super) fn clear(&mut self, g: u32, x: u32) -> R<u32> {
        let raw = self.m.mdecl(g).ty;
        let target = self.goal_type(g);
        let lctx = self.m.lctx();
        let x = self.m.local_fvar(lctx, x).unwrap_or(x);
        for y in self.m.ctx_fvars(lctx) {
            if y != x && self.decl_depends_on(y, x) {
                let (ye, xe) = (self.m.st().fvar(y), self.m.st().fvar(x));
                return self.throw_tactic_ex("clear", g, crate::md!["variable '", ye, "' depends on '", xe, "'"]);
            }
        }
        if self.expr_depends_on(target, x) {
            let xe = self.m.st().fvar(x);
            return self.throw_tactic_ex("clear", g, crate::md!["target depends on '", xe, "'"]);
        }
        let c = self.m.ctx_erase(lctx, &[x]);
        self.m.set_lctx(c);
        let ng = self.new_goal_of(g, raw);
        self.m.set_lctx(lctx);
        self.m.assign(g, ng);
        Ok(self.mvar_id(ng))
    }

    /// Lean's `MVarId.tryClear`.
    pub(super) fn try_clear(&mut self, g: u32, x: u32) -> u32 {
        let s = self.m.save();
        match self.clear(g, x) {
            Ok(ng) => ng,
            Err(_) => {
                self.m.restore(s);
                g
            }
        }
    }

    /// Lean's `MVarId.assert`: the new goal `(name : ty) → target`, applied to `val`.
    pub(super) fn assert_hyp(&mut self, g: u32, name: Name, ty: Expr, val: Expr) -> R<u32> {
        let target = self.raw_goal_type(g);
        let t = self.m.st().pi(name, BI::Default, ty, target);
        let ng = self.new_goal_of(g, t);
        let v = self.m.st().app(ng, val);
        self.m.assign(g, v);
        Ok(self.mvar_id(ng))
    }

    /// Lean's `MVarId.assertExt`: introduce `name : ty` and its equality to `val`.
    pub(super) fn assert_ext(&mut self, g: u32, name: Name, ty: Expr, val: Expr) -> R<u32> {
        let target = self.raw_goal_type(g);
        let u = self.m.get_level(ty)?;
        let x = self.m.st().bvar(0);
        let heq = self.mk_const_app("Eq", &[u], &[ty, x, val]);
        let hname = self.m.n("h");
        let t = self.m.st().pi(hname, BI::Default, heq, target);
        let t = self.m.st().pi(name, BI::Default, ty, t);
        let ng = self.new_goal_of(g, t);
        let refl = self.mk_eq_refl(val)?;
        let v = self.m.st().apps(ng, &[val, refl]);
        self.m.assign(g, v);
        Ok(self.mvar_id(ng))
    }

    /// `e` with the free variable `x` replaced by `v`.
    pub(super) fn replace_fvar(&mut self, e: Expr, x: u32, v: Expr) -> Expr {
        let ab = self.m.st().abstract_fvars(e, &[x]);
        self.m.st().instantiate1(ab, v)
    }

    /// Lean's `Expr.eq?`: the type and sides of a direct equality application.
    pub(super) fn eq_args(&self, t: Expr) -> Option<(Expr, Expr, Expr)> {
        let st = self.m.st_ref();
        let E::App(ab, rhs) = st.get(t) else { return None };
        let E::App(a, lhs) = st.get(ab) else { return None };
        let E::App(head, ty) = st.get(a) else { return None };
        st.is_const_of(head, self.m.k().eq).then_some((ty, lhs, rhs))
    }

    /// Lean's `matchEq?`: recognize an equation directly, or reduce using the caller's transparency.
    pub(super) fn match_eq(&mut self, t: Expr) -> R<Option<(Expr, Expr, Expr)>> {
        if let Some(r) = self.eq_args(t) {
            return Ok(Some(r));
        }
        let t = self.m.whnf(t)?;
        Ok(self.eq_args(t))
    }

    /// Lean's `substCore`: with `h : a = b` (`b = a` when `symm`) and `a` a free variable, replace
    /// `a` by `b` everywhere, by `Eq.rec`/`Eq.ndrec` on the reverted goal.
    pub(super) fn subst_core(&mut self, g: u32, h: u32, symm: bool, mut fsub: FVarSubst, try_to_skip: bool) -> R<(FVarSubst, u32)> {
        self.goal_type(g);
        let hty = self.m.fdecl(h).ty;
        let Some((_, lhs, rhs)) = self.match_eq(hty)? else {
            return self.throw_tactic_ex("subst", g, crate::md!["argument must be an equality proof"]);
        };
        let a = self.m.instantiate_mvars(if symm { rhs } else { lhs });
        let b = self.m.instantiate_mvars(if symm { lhs } else { rhs });
        let E::FVar(a_id) = self.m.st_ref().get(a) else {
            let form = if symm { "(t = x)" } else { "(x = t)" };
            return self.throw_tactic_ex("subst", g, crate::md!["invalid equality proof, it is not of the form ", form,
                MsgData::Indent(hty), "\nafter WHNF, variable expected, but obtained", MsgData::Indent(a)]);
        };
        if self.depends_on(b, a_id) {
            return self.throw_tactic_ex("subst", g, crate::md!["'", a, "' occurs at", MsgData::Indent(b)]);
        }
        let (vars, g) = self.revert(g, &[a_id, h], true)?;
        // The equation mentions a variable reverted after it (`h : n = ↑i`, `i : Fin (n + 1)`): out of scope once the
        // two are introduced, where Lean's elimination fails on it.
        let hty0 = self.m.fdecl(h).ty;
        if vars[2..].iter().any(|&y| self.depends_on(hty0, y)) {
            return err("subst: the equation mentions a variable that depends on the substituted one");
        }
        let (two, g) = self.intro_n(g, 2, &[], false, true)?;
        let (a2, h2) = (two[0], two[1]);
        let a = self.m.st().fvar(a2);
        let he = self.m.st().fvar(h2);
        let ty = self.raw_goal_type(g);
        let skip = try_to_skip && vars.len() == 2 && !self.depends_on(ty, a2) && !self.depends_on(ty, h2);
        if skip {
            let g = self.clear(g, h2)?;
            let g = self.clear(g, a2)?;
            return Ok((fsub, g));
        }
        let hty = self.m.fdecl(h2).ty;
        let Some((alpha, lhs, rhs)) = self.match_eq(hty)? else { unreachable!() };
        let b = self.m.instantiate_mvars(if symm { lhs } else { rhs });
        let dep = self.depends_on(ty, h2);
        let (motive, new_ty) = if dep {
            let refl = self.mk_eq_refl(b)?;
            let nt = self.replace_fvar(ty, a2, b);
            let nt = self.replace_fvar(nt, h2, refl);
            if symm {
                (self.m.mk_lambda(&[a, he], ty)?, nt)
            } else {
                let aux_ty = self.mk_eq(b, a)?;
                let saved = self.m.lctx();
                let n = self.m.n("_h");
                let aux = self.m.push_local(n, aux_ty, None, BI::Default, false);
                let aux_symm = self.mk_eq_symm(aux)?;
                let t2 = self.replace_fvar(ty, h2, aux_symm);
                let m = self.m.mk_lambda(&[a, aux], t2)?;
                self.m.set_lctx(saved);
                (m, nt)
            }
        } else {
            let m = self.m.mk_lambda(&[a], ty)?;
            (m, self.replace_fvar(ty, a2, b))
        };
        let major = if symm { he } else { self.mk_eq_symm(he)? };
        let ng = self.new_goal_of(g, new_ty);
        let u1 = self.m.get_level(alpha)?;
        let mt = self.m.infer(motive)?;
        let u2 = self.motive_level(mt, if dep { 2 } else { 1 })?;
        let rec = if dep { "Eq.rec" } else { "Eq.ndrec" };
        let rc = self.m.n(rec);
        let rc = self.m.st().cnst(rc, &[u2, u1]);
        let v = self.m.st().apps(rc, &[alpha, b, motive, ng, a, major]);
        self.m.assign(g, v);
        let g = self.mvar_id(ng);
        let g = self.clear(g, h2)?;
        let g = self.clear(g, a2)?;
        let (news, g) = self.intro_n(g, vars.len() - 2, &[], false, true)?;
        for (i, &nv) in news.iter().enumerate() {
            let e = self.m.st().fvar(nv);
            self.fsub_insert(&mut fsub, vars[i + 2], e);
        }
        self.fsub_insert(&mut fsub, vars[0], b);
        let hf = self.m.st().fvar(h2);
        self.fsub_insert(&mut fsub, vars[1], hf);
        Ok((fsub, g))
    }

    /// Lean's `heqToEq`: a heterogeneous equation `x` between terms of definitionally equal types made
    /// homogeneous (`eq_of_heq`), with the equation's local and the goal.
    pub(super) fn heq_to_eq(&mut self, g: u32, x: u32) -> R<(u32, u32)> {
        self.goal_type(g);
        let d = self.m.fdecl(x).clone();
        let t = self.m.whnf(d.ty)?;
        let (hf, args) = self.m.st_ref().app_args(t);
        if !(args.len() == 4 && self.m.st_ref().const_name(hf) == Some(self.m.n("HEq"))) {
            return Ok((x, g));
        }
        if !self.m.is_def_eq(args[0], args[2])? {
            return Ok((x, g));
        }
        let u = self.m.get_level(args[0])?;
        let xe = self.m.st().fvar(x);
        let pr = self.mk_const_app("eq_of_heq", &[u], &[args[0], args[1], args[3], xe]);
        let eq = self.mk_eq(args[1], args[3])?;
        let name = self.m.local_name(self.m.lctx(), x);
        let g = self.assert_hyp(g, name, eq, pr)?;
        let g = self.try_clear(g, x);
        let (ys, g) = self.intro_n(g, 1, &[], false, true)?;
        Ok((ys[0], g))
    }

    fn invalid_subst_eq(&mut self, g: u32, ty: Expr) -> crate::meta::Ex {
        let goal = self.m.st().mvar(g);
        let text = "Tactic `subst` failed: invalid equality proof, it is not of the form (x = t) or (t = x)";
        let msg = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::SubstInvalidEq, args: vec![goal, ty] };
        crate::meta::Ex::error(self.structured_message(text.into(), msg))
    }

    /// Lean's `substEq`: `h : a = b` (after `heqToEq`) with a free variable on either side (the right
    /// side first, up to `whnf`).
    pub(super) fn subst_eq(&mut self, g: u32, h: u32, fsub: FVarSubst) -> R<(FVarSubst, u32)> {
        let (h, g) = self.heq_to_eq(g, h)?;
        self.goal_type(g);
        let hname = self.m.local_name(self.m.lctx(), h);
        let hty = self.m.fdecl(h).ty;
        let Some((_, lhs, rhs)) = self.match_eq(hty)? else { return Err(self.invalid_subst_eq(g, hty)) };
        let rhs2 = self.m.whnf(rhs)?;
        let (symm, new_ty) = if matches!(self.m.st_ref().get(rhs2), E::FVar(_)) {
            (true, if rhs2 != rhs { Some(self.mk_eq(lhs, rhs2)?) } else { None })
        } else {
            let lhs2 = self.m.whnf(lhs)?;
            if !matches!(self.m.st_ref().get(lhs2), E::FVar(_)) {
                return Err(self.invalid_subst_eq(g, hty));
            }
            (false, if lhs2 != lhs { Some(self.mk_eq(lhs2, rhs)?) } else { None })
        };
        match new_ty {
            None => self.subst_core(g, h, symm, fsub, true),
            Some(t) => {
                let he = self.m.st().fvar(h);
                let g = self.assert_hyp(g, hname, t, he)?;
                let (h2, g) = self.intro_n(g, 1, &[], false, true)?;
                let g = self.clear(g, h)?;
                self.subst_core(g, h2[0], symm, fsub, true)
            }
        }
    }

    /// Lean's `substVar`: eliminate `x` by a hypothesis `x = t` or `t = x`.
    pub(super) fn subst_var(&mut self, g: u32, x: u32) -> R<u32> {
        self.goal_type(g);
        let var = self.m.st().fvar(x);
        if self.m.fdecl(x).val.is_some() {
            return self.throw_tactic_ex("subst", g, crate::md!["variable '", var, "' is a let-declaration"]);
        }
        for y in self.local_hyps() {
            let t = self.m.fdecl(y).ty;
            let Some((_, lhs, rhs)) = self.match_eq(t)? else { continue };
            let lhs = self.m.instantiate_mvars(lhs);
            let rhs = self.m.instantiate_mvars(rhs);
            if matches!(self.m.st_ref().get(rhs), E::FVar(z) if z == x) && !self.depends_on(lhs, x) {
                return Ok(self.subst_core(g, y, true, FVarSubst::default(), true)?.1);
            }
            if matches!(self.m.st_ref().get(lhs), E::FVar(z) if z == x) && !self.depends_on(rhs, x) {
                return Ok(self.subst_core(g, y, false, FVarSubst::default(), true)?.1);
            }
        }
        self.throw_tactic_ex("subst", g, crate::md!["did not find equation for eliminating '", var, "'"])
    }

    /// The let branch of Lean's `evalSubst`. Revert the let with its dependencies, inline its
    /// value in the target, and reintroduce the dependencies with their original aliases.
    pub(super) fn subst_let(&mut self, g: u32, x: u32) -> R<u32> {
        let (reverted, g) = self.revert(g, &[x], true)?;
        let target = self.raw_goal_type(g);
        let E::Let(_, _, value, body, _) = self.m.st_ref().get(target) else {
            unreachable!("reverting a let leaves it as the first binder");
        };
        let target = self.m.st().instantiate1(body, value);
        let g = self.replace_target_def_eq(g, target)?;
        let dependencies = &reverted[1..];
        let (locals, g) = self.intro_n(g, dependencies.len(), &[], false, true)?;
        let lctx = self.m.mdecl(g).lctx;
        for (id, &base) in locals.into_iter().zip(dependencies) {
            let user_name = self.m.local_name(lctx, id);
            self.push_info_leaf(super::info_tree::Info::FVarAlias { user_name, id, base });
        }
        Ok(g)
    }

    /// Lean's `subst`: an equation, or a variable with an equation for it.
    pub(super) fn subst(&mut self, g: u32, h: u32) -> R<u32> {
        self.goal_type(g);
        let t = self.m.fdecl(h).ty;
        if self.match_eq(t)?.is_some() {
            return Ok(self.subst_eq(g, h, FVarSubst::default())?.1);
        }
        // `matchHEq?`: a heterogeneous equation between terms of the same type is made homogeneous first.
        let t = self.m.instantiate_mvars(t);
        let (f, args) = self.m.st_ref().app_args(t);
        if args.len() == 4 && self.m.st_ref().const_name(f) == Some(self.m.n("HEq")) {
            let (h2, g2) = self.heq_to_eq(g, h)?;
            if g2 == g {
                return self.subst_var(g, h);
            }
            return self.subst(g2, h2);
        }
        self.subst_var(g, h)
    }

    /// The universe of the sort a motive `∀ xs, Sort u` returns.
    /// Peel exactly `arity` leading `Pi` binders from `mt` and return the resulting `Sort` level,
    /// matching Lean's `mkEqNDRec` (1 binder) and `mkEqRec` (2 binders). Rejects `let`-bound motives
    /// whose inferred type is a `Sort` directly rather than a function into `Sort`.
    fn motive_level(&mut self, mt: Expr, arity: usize) -> R<crate::level::Level> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut t = mt;
            for _ in 0..arity {
                let w = self.m.whnf(t)?;
                let E::Pi(n, bi, d, b) = self.m.st_ref().get(w) else {
                    return err("invalid motive");
                };
                let x = self.m.push_local(n, d, None, bi, false);
                t = self.m.st().instantiate1(b, x);
            }
            let w = self.m.whnf(t)?;
            match self.m.st_ref().get(w) {
                E::Sort(l) => Ok(l),
                _ => err("invalid motive"),
            }
        })();
        self.m.set_lctx(saved);
        r
    }

    pub(super) fn mk_eq_refl(&mut self, a: Expr) -> R<Expr> {
        let t = self.m.infer(a)?;
        let u = self.m.get_level(t)?;
        let r = self.m.n("Eq.refl");
        let r = self.m.st().cnst(r, &[u]);
        Ok(self.m.st().apps(r, &[t, a]))
    }

    /// Lean's `MVarId.generalize`: each `(e, x?, h?)` replaced by a new variable `x` (`x✝` when not
    /// named) in the target (`kabstract` at instances transparency), with `h : e = x` (`HEq` across
    /// types) when named. The new variables, followed by the equations, and the new goal.
    pub(super) fn generalize(&mut self, g: u32, args: &[(Expr, Option<Name>, Option<Name>)]) -> R<(Vec<u32>, u32)> {
        let target = self.goal_type(g);
        let mut t = target;
        for &(e, x, _) in args.iter().rev() {
            let x = match x {
                Some(x) => x,
                None => {
                    let x = self.m.n("x");
                    self.inaccessible(x)
                }
            };
            let e = self.m.instantiate_mvars(e);
            let ety = self.m.infer(e)?;
            let ety = self.m.instantiate_mvars(ety);
            let abst = self.m.with_transparency(crate::meta::Transparency::Instances, |m| m.kabstract(t, e, &Occurrences::All))?;
            t = self.m.st().pi(x, BI::Default, ety, abst);
        }
        if !self.m.is_type_correct(t) {
            return self.throw_tactic_ex("generalize", g, crate::md!["result is not type correct", crate::meta::msg_data::MsgData::indent_expr(t)]);
        }
        let es: Vec<Expr> = args.iter().map(|&(e, _, _)| e).collect();
        let named = args.iter().filter(|(_, _, h)| h.is_some()).count();
        let mut new_t = t;
        let mut rfls = Vec::new();
        if named > 0 {
            // `∀ xs, (h : e = x) → … → type`.
            let saved = self.m.lctx();
            let r = (|| {
                let mut xs = Vec::new();
                let mut b = t;
                for _ in 0..args.len() {
                    let E::Pi(n, bi, d, body) = self.m.st_ref().get(b) else { unreachable!() };
                    let d = self.m.st().instantiate_rev(d, &xs);
                    xs.push(self.m.push_local(n, d, None, bi, false));
                    b = body;
                }
                let body = self.m.st().instantiate_rev(b, &xs);
                let mut hyps = Vec::new();
                for (i, &(e, _, h)) in args.iter().enumerate() {
                    let Some(h) = h else { continue };
                    let xty = self.m.infer(xs[i])?;
                    let ety = self.m.infer(e)?;
                    let (hty, r) = if self.m.is_def_eq(xty, ety)? {
                        (self.mk_eq(e, xs[i])?, self.mk_eq_refl(e)?)
                    } else {
                        let ux = self.m.get_level(ety)?;
                        let heq = self.mk_const_app("HEq", &[ux], &[ety, e, xty, xs[i]]);
                        (heq, self.mk_const_app("HEq.refl", &[ux], &[ety, e]))
                    };
                    hyps.push((h, hty));
                    rfls.push(r);
                }
                let mut body = body;
                for &(h, hty) in hyps.iter().rev() {
                    body = self.m.st().pi(h, BI::Default, hty, body);
                }
                self.m.mk_forall(&xs, body)
            })();
            self.m.set_lctx(saved);
            new_t = r?;
        }
        let tag_goal = self.new_goal_of(g, new_t);
        let mut v = self.m.st().apps(tag_goal, &es);
        v = self.m.st().apps(v, &rfls);
        self.m.assign(g, v);
        let ng = self.mvar_id(tag_goal);
        self.intro_n(ng, args.len() + rfls.len(), &[], false, true)
    }

    /// Lean's `mkNoConfusion`: from `h : a = b` between constructor applications, a proof of `target`
    /// when the constructors differ (`False.elim (noConfusion_of_Nat T.ctorIdx h)`), else, by the
    /// constructor's `noConfusion`, a proof of `(field equations → target) → target`.
    pub(super) fn mk_no_confusion(&mut self, target: Expr, h: Expr) -> R<Expr> {
        let ht = self.m.infer(h)?;
        let ht = self.m.whnf(ht)?;
        let Some((alpha, a, b)) = self.match_eq(ht)? else { return err("noConfusion: equality expected") };
        let alpha = self.m.whnf(alpha)?;
        let (ind, iargs) = self.m.st_ref().app_args(alpha);
        let E::Const(iname, us) = self.m.st_ref().get(ind) else { return err("noConfusion: inductive type expected") };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let u = self.m.get_level(target)?;
        // `constructorApp'?` of each side: a `Nat` offset is `Nat.succ` of its predecessor.
        let (Some((ca, fa)), Some((cb, fb))) = (self.ctor_args(a)?, self.ctor_args(b)?) else {
            return err("noConfusion: no manifest constructors");
        };
        let (Some(crate::env::Kind::Ctor { cidx: ia, nparams, .. }), Some(crate::env::Kind::Ctor { cidx: ib, .. })) =
            (self.m.const_kind(ca).cloned(), self.m.const_kind(cb).cloned())
        else {
            return err("noConfusion: constructor expected");
        };
        if ia != ib {
            let ci = self.m.st().names.str(iname, "ctorIdx");
            if self.m.find(ci).is_none() {
                return err("noConfusion: missing ctorIdx");
            }
            let ci = self.m.st().cnst(ci, &us);
            let ctor_idx = self.m.st().apps(ci, &iargs);
            let v = self.m.get_level(alpha)?;
            let nc = self.mk_const_app("noConfusion_of_Nat", &[v], &[alpha, ctor_idx, a, b, h]);
            return Ok(self.mk_const_app("False.elim", &[u], &[target, nc]));
        }
        let (f1, f2) = (&fa[nparams as usize..], &fb[nparams as usize..]);
        if f1.is_empty() {
            let pn = self.m.n("P");
            let saved = self.m.lctx();
            let p = self.m.push_local(pn, target, None, BI::Default, false);
            let r = self.m.mk_lambda(&[p], p);
            self.m.set_lctx(saved);
            return r;
        }
        let nc = self.m.st().names.str(ca, "noConfusion");
        let Some(arity) = self.m.find(nc).map(|c| c.ty) else { return err("noConfusion: missing the constructor's noConfusion") };
        let mut arity_n = 0;
        let mut t = arity;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
            arity_n += 1;
            t = b;
        }
        let mut lv = vec![u];
        lv.extend(us);
        let mut args: Vec<Expr> = iargs[..nparams as usize].to_vec();
        args.push(target);
        args.extend_from_slice(f1);
        args.extend_from_slice(f2);
        let nc = self.m.st().cnst(nc, &lv);
        let mut e = self.m.st().apps(nc, &args);
        let ind_eqs = arity_n - (nparams as usize + f1.len() + f2.len() + 3);
        let next_domain = |me: &mut Self, e: Expr| -> R<Expr> {
            let t = me.m.infer(e)?;
            let t = me.m.whnf(t)?;
            let E::Pi(_, _, d, _) = me.m.st_ref().get(t) else { return err("noConfusion: unexpected type") };
            me.m.whnf(d)
        };
        for _ in 0..ind_eqs {
            let eq = next_domain(self, e)?;
            let (f, xs) = self.m.st_ref().app_args(eq);
            let heq = self.m.st_ref().const_name(f) == Some(self.m.n("HEq"));
            let refl = if heq {
                let lv = self.m.get_level(xs[0])?;
                self.mk_const_app("HEq.refl", &[lv], &[xs[0], xs[1]])
            } else {
                self.mk_eq_refl(xs[1])?
            };
            e = self.m.st().app(e, refl);
        }
        let eq = next_domain(self, e)?;
        let heq = self.m.st_ref().const_name(self.m.st_ref().app_fn(eq)) == Some(self.m.n("HEq"));
        let h = if heq {
            let lv = self.m.get_level(alpha)?;
            self.mk_const_app("heq_of_eq", &[lv], &[alpha, a, b, h])
        } else {
            h
        };
        Ok(self.m.st().app(e, h))
    }

    pub(super) fn ctor_app_pub(&mut self, e: Expr) -> R<Option<Name>> {
        Ok(self.ctor_app(e)?.map(|(c, _)| c))
    }

    /// Lean's `constructorApp'?` after `whnf`: the constructor and the arguments of `e`, a numeral
    /// as `Nat.zero` or `Nat.succ`.
    /// The value of a natural number literal: raw, or `OfNat.ofNat Nat k _` (Lean's `getNatValue?` in `litToCtor`).
    pub(super) fn nat_lit_of(&self, e: Expr) -> Option<u64> {
        let st = self.m.st_ref();
        if let E::Nat(k) = st.get(e) {
            return Some(k);
        }
        let (f, args) = st.app_args(e);
        if args.len() != 3 || st.const_name(f) != Some(self.m.k().of_nat) || st.const_name(args[0]) != Some(self.m.k().nat) {
            return None;
        }
        match st.get(args[1]) {
            E::Nat(k) => Some(k),
            _ => None,
        }
    }

    fn ctor_app(&mut self, e: Expr) -> R<Option<(Name, Vec<Expr>)>> {
        // `litToCtor` first, then the weak head normal form.
        let e = match self.nat_lit_of(e) {
            Some(k) => self.m.st().nat_lit(k),
            None => self.m.whnf(e)?,
        };
        Ok(match self.m.st_ref().get(e) {
            E::Nat(0) => Some((self.m.k().nat_zero, Vec::new())),
            E::Nat(k) => {
                let p = self.m.st().nat_lit(k - 1);
                Some((self.m.k().nat_succ, vec![p]))
            }
            E::BigNat(_) => None,
            _ => {
                let c = crate::or_none!(self.m.is_constructor_app(e));
                Some((c, self.m.st_ref().app_args(e).1.to_vec()))
            }
        })
    }
}

#[cfg(test)]
mod dependency_tests {
    use super::*;

    #[test]
    fn nondependent_prop_hypotheses_follow_assignments_and_visible_let_values() {
        use crate::{env::{Env, Store}, meta::Meta};
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let p = el.m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let family_ty = el.m.st.pi(Name::ANON, BI::Default, p, prop);
        let family = el.m.push_local_raw(Name::ANON, family_ty, None, BI::Default);
        let [from_assignment, independent, from_let, from_target] =
            std::array::from_fn(|_| el.m.push_local_raw(Name::ANON, p, None, BI::Default));
        let hidden = el.m.new_mvar(p, MKind::Natural);
        let hidden_id = el.mvar_id(hidden);
        el.m.assign(hidden_id, from_assignment);
        let dependent_ty = el.m.st.app(family, hidden);
        let dependent = el.m.push_local_raw(Name::ANON, dependent_ty, None, BI::Default);
        el.m.push_local(Name::ANON, p, Some(from_let), BI::Default, false);
        let have = el.m.push_local(Name::ANON, p, Some(independent), BI::Default, true);
        let ignored_ty = el.m.st.app(family, independent);
        let ignored = el.m.push_local_raw(Name::ANON, ignored_ty, None, BI::Default);
        let ignored_id = el.m.fvar_id(ignored);
        el.m.set_local_kind(ignored_id, crate::meta::LocalKind::ImplDetail);
        let target = el.m.st.app(family, from_target);
        let goal = el.m.new_mvar(target, MKind::SyntheticOpaque);
        let id = el.mvar_id(goal);
        assert_eq!(el.nondep_prop_hyps(id).unwrap(), [independent, dependent, have].map(|e| el.m.fvar_id(e)));
    }

    #[test]
    fn dependency_queries_match_collecting_instantiated_free_variables() {
        use crate::{env::{Store, Env}, meta::Meta};
        let mut e = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let ty = e.m.st.prop();
        let mut terms = vec![ty];
        let mut xs = Vec::new();
        for i in 0..16 {
            let v = e.m.push_local_raw(Name::ANON, ty, None, BI::Default);
            xs.push(e.m.fvar_id(v));
            let app = e.m.st.app(terms[i], v);
            let binder = e.m.st.lam(Name::ANON, BI::Default, v, app);
            let let_ = e.m.st.mk(E::Let(Name::ANON, ty, v, binder, false));
            let projection = e.m.st.proj(Name::ANON, 0, let_);
            terms.extend([app, binder, let_, projection]);
            let mv = e.m.new_mvar(ty, MKind::Natural);
            let id = e.mvar_id(mv);
            e.m.assign(id, projection);
            terms.push(mv);
        }
        let argument = e.m.st.fvar(xs[0]);
        let bvar = e.m.st.bvar(0);
        let identity = e.m.st.lam(Name::ANON, BI::Default, ty, bvar);
        let constant = e.m.st.lam(Name::ANON, BI::Default, ty, ty);
        for body in [identity, constant] {
            let mv = e.m.new_mvar(ty, MKind::Natural);
            let id = e.mvar_id(mv);
            let app = e.m.st.app(mv, argument);
            terms.push(app);
            e.m.assign(id, body);
        }
        let open = e.m.new_mvar(ty, MKind::Natural);
        terms.push(open);
        let open_app = e.m.st.app(open, argument);
        terms.push(open_app);
        let later = e.m.push_local_raw(Name::ANON, ty, None, BI::Default);
        let later = e.m.fvar_id(later);
        for term in [open, open_app] {
            assert!(xs.iter().all(|&x| e.expr_depends_on(term, x)));
            assert!(!e.expr_depends_on(term, later));
        }
        for term in terms {
            let free = e.fvars_of(term);
            for &x in &xs { assert_eq!(e.depends_on(term, x), free.contains(&x)); }
        }
    }
}

#[cfg(test)]
mod intro_tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::Meta};

    #[test]
    fn intro_typed_local_preserves_let_and_dependent_context_on_both_branches() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let one = el.m.st.lv.one();
        let sort = el.m.st.sort(one);
        let key = el.m.st.kv(&[]);
        let wrapped = el.m.st.mdata(key, sort);
        let a = el.m.n("A");
        let z = el.m.n("z");
        let v = el.m.n("v");
        let tag = el.m.n("branch");
        let x = el.m.push_local(a, sort, Some(prop), BI::Default, false);
        let y = el.m.push_local(z, x, None, BI::Implicit, false);
        let other = el.m.push_local(v, sort, None, BI::Default, false);
        let original = el.m.lctx();
        let goal = el.m.new_mvar_named(x, MKind::SyntheticOpaque, tag);
        let g = el.mvar_id(goal);
        let before = el.m.save();
        let (s, next) = el.replace_local_defeq(g, el.m.fvar_id(x), wrapped).unwrap();
        let alias = s[&el.m.fvar_id(x)];
        let alias_id = el.m.fvar_id(alias);
        let dependent = el.m.fvar_id(s[&el.m.fvar_id(y)]);
        let ctx = el.m.mdecl(next).lctx;
        assert_eq!(el.m.ctx_fvars(ctx), [alias_id, dependent, el.m.fvar_id(other)]);
        assert_eq!(el.m.fdecl(alias_id).val, Some(prop));
        assert_eq!(el.m.fdecl(alias_id).ty, wrapped);
        assert_eq!(el.m.fdecl(dependent).ty, alias);
        assert_eq!(el.m.fdecl(dependent).bi, BI::Implicit);
        assert_eq!(el.m.mdecl(next).ty, alias);
        assert_eq!(el.m.mdecl(next).user_name, tag);
        assert_eq!(el.m.st.fvar_root(alias_id), el.m.fvar_id(x));
        let (empty, unchanged) = el.replace_local_defeq(next, alias_id, wrapped).unwrap();
        assert!(empty.is_empty());
        assert_eq!(unchanged, next);
        el.m.assign(next, s[&el.m.fvar_id(y)]);
        // The proof names Lean's FVarId of `y`, which each context reads as its own declaration.
        assert_eq!(el.m.lctx(), ctx);
        assert_eq!(el.m.instantiate_mvars(goal), s[&el.m.fvar_id(y)]);
        el.m.set_lctx(original);
        let proof = el.m.instantiate_mvars(goal);
        assert_eq!(proof, y);
        let original_y = el.m.fvar_id(y);
        assert_eq!(el.m.st.abstract_fvars(proof, &[original_y]), el.m.st.bvar(0));
        el.m.restore(before);
        el.enter_goal(g);
        assert_eq!(el.m.lctx(), original);
        assert_eq!(el.m.fdecl(el.m.fvar_id(x)).ty, sort);
        assert_eq!(el.m.fdecl(el.m.fvar_id(y)).ty, x);
        assert!(!el.m.is_assigned(g));
    }

    /// An unassigned metavariable may depend on every variable its context declares (`exprDependsOn`), a hypothesis
    /// `replaceLocalDeclDefEq` has since retyped, an alias in the new goal's context, included (grh-compact's
    /// `EichlerFlag`, whose `simp_rw … at *` cleared an induction hypothesis the metavariables `choose` left depend on).
    #[test]
    fn mvar_context_dependency_sees_an_aliased_hypothesis() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let key = el.m.st.kv(&[]);
        let wrapped = el.m.st.mdata(key, prop);
        let (h_name, tag) = (el.m.n("h"), el.m.n("goal"));
        let h = el.m.push_local(h_name, prop, None, BI::Default, false);
        let hole = el.m.new_mvar(prop, MKind::Natural);
        let goal = el.m.new_mvar_named(prop, MKind::SyntheticOpaque, tag);
        let g = el.mvar_id(goal);
        let (s, _) = el.replace_local_defeq(g, el.m.fvar_id(h), wrapped).unwrap();
        let alias = el.m.fvar_id(s[&el.m.fvar_id(h)]);
        assert_ne!(alias, el.m.fvar_id(h));
        assert!(el.expr_depends_on(hole, alias));
    }

    #[test]
    fn rename_finds_the_current_declaration_of_a_simplified_hypothesis() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let name = el.m.n("h");
        let new_name = el.m.n("simplified");
        let hypothesis = el.m.push_local_raw(name, prop, None, BI::Default);
        let original = el.m.lctx();
        let id = el.m.fvar_id(hypothesis);
        el.m.set_lctx(crate::meta::Ctx(0));
        let alias = el.m.push_local_alias(original, id, prop, None, false);
        let current = el.m.fvar_id(alias);
        let old_goal = el.m.new_mvar(prop, MKind::SyntheticOpaque);
        let goal = el.mvar_id(old_goal);
        el.m.set_lctx(original);
        let renamed = el.rename_goal_local(goal, id, new_name).unwrap();
        let ctx = el.m.mdecl(renamed).lctx;
        assert_eq!(el.m.ctx_find_name(ctx, new_name), Some(current));
        assert_eq!(el.m.ctx_find_name(ctx, name), None);
        assert_eq!(el.m.lctx(), original);
        assert_eq!(el.m.ctx_find_name(original, name), Some(id));
        assert_eq!(el.m.assignment(goal), Some(el.m.st.mvar(renamed)));
    }

    #[test]
    fn binding_an_open_goal_reverts_the_declaration_in_its_own_context() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let x = el.m.push_local(Name::ANON, prop, None, BI::Default, false);
        let original = el.m.lctx();
        let root = el.m.fvar_id(x);
        el.m.set_lctx(crate::meta::Ctx(0));
        let kv = el.m.st.kv(&[]);
        let annotated = el.m.st.mdata(kv, prop);
        let alias = el.m.push_local_alias(original, root, annotated, None, false);
        let hole = el.m.new_mvar(prop, MKind::SyntheticOpaque);
        el.m.set_lctx(original);
        let body = el.m.mk_lambda(&[x], hole).unwrap();
        el.m.assign(el.mvar_id(hole), alias);
        let body = el.m.instantiate_mvars(body);
        let zero = el.m.st.bvar(0);
        assert_eq!(body, el.m.st.lam(Name::ANON, BI::Default, prop, zero));
    }

    #[test]
    fn intro_telescope_substitutes_through_annotations_and_keeps_let_locals() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let level = el.m.st.lv.one();
        let sort = el.m.st.sort(level);
        let zero = el.m.st.bvar(0);
        let one = el.m.st.bvar(1);
        let a = el.m.n("A");
        let z = el.m.n("z");
        let p = el.m.n("p");
        let tag = el.m.n("branch");
        let inner = el.m.st.pi(p, BI::Default, zero, one);
        let value = el.m.st.mk(E::Let(z, sort, zero, inner, true));
        let kv = el.m.st.kv(&[]);
        let target = el.m.st.mdata(kv, value);
        let target = el.m.st.pi(a, BI::Implicit, sort, target);
        let goal = el.m.new_mvar_named(target, MKind::SyntheticOpaque, tag);
        let g = el.mvar_id(goal);
        el.m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let caller = el.m.lctx();
        let name = el.m.n("local");
        let (locals, next) = el.intro_n(g, 3, &[name], true, true).unwrap();
        assert_eq!(el.m.lctx(), caller);
        let [alpha, zeta, proof] = locals[..] else { panic!("expected three locals") };
        let alpha_expr = el.m.st.fvar(alpha);
        let zeta_expr = el.m.st.fvar(zeta);
        assert_eq!(el.m.fdecl(alpha).name, a);
        assert_eq!(el.m.fdecl(zeta).name, name);
        assert_eq!(el.m.fdecl(zeta).val, Some(alpha_expr));
        assert!(!el.m.fdecl(zeta).nondep);
        assert_eq!(el.m.fdecl(proof).ty, zeta_expr);
        assert_eq!(el.m.mdecl(next).ty, zeta_expr);
        assert_eq!(el.m.mdecl(next).user_name, tag);
        assert_eq!(el.intro_n(g, 0, &[], false, false).unwrap(), (vec![], g));
        assert!(el.intro_n(g, 1, &[], false, false).is_err());
        assert_eq!(el.m.lctx(), caller);
    }
}
