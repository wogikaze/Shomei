//! `induction` and `cases` (Lean's `Elab/Tactic/Induction.lean` with `Meta/Tactic/ElimInfo.lean`,
//! `UnifyEq.lean` and `Injection.lean`): an eliminator application whose motive abstracts the
//! targets in the goal, one goal per alternative, and for `cases` the index equations unified away.
use crate::meta::kabstract::Occurrences;
use super::Elab;
use super::goal::FVarSubst;
use super::meta_cases::CasesSubgoal;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

#[derive(Clone, Copy)]
struct AltInfo {
    num_fields: usize,
    proves_motive: bool,
    /// The constructor the alternative is for (`declName?`): the eliminator's namespace, when an inductive type,
    /// followed by the alternative's name.
    decl: Option<Name>,
}

/// Lean's `ElimInfo`.
struct ElimInfo {
    elim: Expr,
    elim_ty: Expr,
    motive_pos: usize,
    targets_pos: Vec<usize>,
    alts: Vec<AltInfo>,
}

struct Alt {
    name: Name,
    info: AltInfo,
    goal: u32,
}

/// Lean's `ElimApp.Result`.
struct ElimApp {
    app: Expr,
    args: Vec<Expr>,
    motive: u32,
    complex_args: Vec<Expr>,
    alts: Vec<Alt>,
    others: Vec<u32>,
}

impl<C: Core> Elab<C> {
    /// Lean's `getElimExprInfo`.
    fn tac_elim_info(&mut self, elim: Expr) -> R<ElimInfo> {
        let elim_ty = self.m.infer(elim)?;
        // `getElimNameInfo`'s `getBaseName?`: the eliminator's namespace when it is an inductive type.
        let head = self.m.st_ref().app_fn(elim);
        let base = self.m.st_ref().const_name(head).map(|c| self.m.st_ref().names.prefix(c))
            .filter(|&t| matches!(self.m.const_kind(t), Some(crate::env::Kind::Induct { .. })));
        let saved = self.m.lctx();
        let r = (|| {
            use crate::meta::msg_data::MsgData;
            let (xs, body) = self.m.forall_telescope_reducing(elim_ty)?;
            let (motive, margs) = self.m.st_ref().app_args(body);
            if !matches!(self.m.st_ref().get(motive), E::FVar(_)) {
                return self.throw_msg(crate::md!["Expected resulting type of eliminator to be an application of one of its parameters (the motive), but found", MsgData::indent_expr(body)]);
            }
            let targets: Vec<Expr> = margs.iter().copied().take_while(|&a| matches!(self.m.st_ref().get(a), E::FVar(_))).collect();
            let motive_ty = self.m.infer(motive)?;
            let inner = self.m.lctx();
            let (params, result) = self.m.forall_telescope_reducing(motive_ty)?;
            self.m.set_lctx(inner);
            if params.len() != margs.len() {
                return self.throw_msg(crate::md![format!("Expected {} parameters at motive type, got {}:", margs.len(), params.len()), MsgData::indent_expr(motive_ty)]);
            }
            if !matches!(self.m.st_ref().get(result), E::Sort(_)) {
                return self.throw_msg(crate::md!["Motive result type must be a sort, not", MsgData::indent_expr(motive_ty)]);
            }
            let Some(motive_pos) = xs.iter().position(|&x| x == motive) else {
                return self.throw_msg(crate::md!["Unexpected eliminator type", MsgData::indent_expr(elim_ty)]);
            };
            let mut targets_pos = Vec::new();
            for &t in &targets {
                let Some(p) = xs.iter().position(|&x| x == t) else {
                    return self.throw_msg(crate::md!["Unexpected eliminator type", MsgData::indent_expr(elim_ty)]);
                };
                targets_pos.push(p);
            }
            let mut alts = Vec::new();
            for &x in &xs {
                if x == motive || targets.contains(&x) {
                    continue;
                }
                let d = self.m.fdecl(self.m.fvar_id(x));
                let (bi, mut t, name) = (d.bi, d.ty, d.name);
                if bi != BI::Default {
                    continue;
                }
                let mut n = 0;
                loop {
                    match self.m.st_ref().get(t) {
                        E::Pi(_, _, _, b) | E::Let(_, _, _, b, _) => {
                            n += 1;
                            t = b;
                        }
                        _ => break,
                    }
                }
                let proves_motive = self.m.st_ref().app_fn(t) == motive;
                let decl = base.map(|b| self.m.st().names.append(b, name)).filter(|&c| self.m.find(c).is_some());
                alts.push(AltInfo { num_fields: n, proves_motive, decl });
            }
            Ok(ElimInfo { elim, elim_ty, motive_pos, targets_pos, alts })
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `addImplicitTargets`: the eliminator's targets, the implicit ones (indices) inferred.
    fn add_implicit_targets(&mut self, info: &ElimInfo, targets: &[Expr]) -> R<Vec<Expr>> {
        use crate::meta::msg_data::MsgData;
        let mut t = info.elim_ty;
        let mut out = Vec::new();
        let mut implicits = Vec::new();
        let mut ti = 0;
        let mut i = 0;
        loop {
            t = self.m.whnf(t)?;
            let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { break };
            let a = if info.targets_pos.contains(&i) {
                if bi == BI::Default {
                    let Some(&target) = targets.get(ti) else {
                        return self.throw_msg(crate::md!["Insufficient number of targets for `", MsgData::Expr(info.elim), "`"]);
                    };
                    ti += 1;
                    let tt = self.m.infer(target)?;
                    if !self.m.is_def_eq(d, tt)? {
                        return self.throw_msg(crate::md!["Invalid target:", crate::meta::msg_data::MsgData::Indent(target), "\n", crate::meta::msg_data::MsgData::HasTypeButIsExpected(tt, d)]);
                    }
                    out.push(target);
                    target
                } else {
                    let mv = self.m.new_mvar_named(d, MKind::Natural, n);
                    implicits.push(self.mvar_id(mv));
                    out.push(mv);
                    mv
                }
            } else {
                self.m.new_mvar(d, MKind::Natural)
            };
            t = self.m.st().instantiate1(b, a);
            i += 1;
        }
        if ti != targets.len() {
            return self.throw_msg(crate::md!["Too many targets for `", MsgData::Expr(info.elim), "`"]);
        }
        for m in implicits {
            if !self.m.is_assigned(m) {
                let name = self.m.mdecl(m).user_name;
                if name.is_anon() || self.m.st_ref().names.has_macro_scopes(name) {
                    return err("Failed to infer implicit target");
                }
                return self.throw_msg(crate::md!["Failed to infer implicit target `", MsgData::Name(name), "`"]);
            }
        }
        Ok(out.into_iter().map(|e| self.m.instantiate_mvars(e)).collect())
    }

    /// Lean's `ElimApp.mkElimApp`.
    fn mk_elim_app(&mut self, info: &ElimInfo, targets: &[Expr], tag: Name) -> R<ElimApp> {
        use crate::meta::msg_data::MsgData;
        let mut f = info.elim;
        let mut ft = info.elim_ty;
        let mut motive = None;
        let mut alts = Vec::new();
        let mut insts = Vec::new();
        let mut ti = 0;
        let mut pos = 0;
        let elim_nargs = self.m.st_ref().app_args(info.elim).1.len();
        loop {
            if !matches!(self.m.st_ref().get(ft), E::Pi(..)) {
                ft = self.m.whnf(ft)?;
            }
            let E::Pi(bn, bi, d, b) = self.m.st_ref().get(ft) else { break };
            let a = if pos == info.motive_pos {
                let m = self.m.new_mvar(d, MKind::SyntheticOpaque);
                motive = Some(self.mvar_id(m));
                m
            } else if info.targets_pos.contains(&pos) {
                let Some(&target) = targets.get(ti) else {
                    return self.throw_msg(crate::md!["Insufficient number of targets for `", MsgData::Expr(info.elim), "`"]);
                };
                ti += 1;
                let tt = self.m.infer(target)?;
                let old = self.m.cfg_mut().assign_synthetic_opaque;
                self.m.cfg_mut().assign_synthetic_opaque = true;
                let ok = self.m.is_def_eq(tt, d);
                self.m.cfg_mut().assign_synthetic_opaque = old;
                if !ok? {
                    return self.throw_type_mismatch("", d, tt, target);
                }
                target
            } else {
                match bi {
                    BI::Implicit | BI::StrictImplicit => self.m.new_mvar(d, MKind::Natural),
                    BI::Inst => {
                        let m = self.m.new_mvar(d, MKind::Synthetic);
                        insts.push(self.mvar_id(m));
                        m
                    }
                    BI::Default => {
                        // `mkElimApp`: the alternative's goal tagged `appendTag tag altName`.
                        let alt_tag = super::hygiene::append_tag(&mut self.m.st().names, tag, bn);
                        let m = self.m.new_mvar_named(d, MKind::SyntheticOpaque, alt_tag);
                        let k = alts.len();
                        let Some(&ai) = info.alts.get(k) else { return err("Internal error in mkElimApp: more alternatives than the eliminator's") };
                        alts.push(Alt { name: bn, info: ai, goal: self.mvar_id(m) });
                        m
                    }
                }
            };
            f = self.m.st().app(f, a);
            ft = self.m.st().instantiate1(b, a);
            pos += 1;
        }
        if ti != targets.len() {
            return self.throw_msg(crate::md!["Unexpected number of targets for `", MsgData::Expr(info.elim), "`"]);
        }
        // An instance that is not synthesized becomes a goal (`setKind .syntheticOpaque`).
        let mut others = Vec::new();
        for m in insts {
            let s = self.m.save();
            if !self.synth_inst_core(m).unwrap_or(false) {
                self.m.restore(s);
                self.m.set_mvar_kind(m, MKind::SyntheticOpaque);
                others.push(m);
            }
        }
        let alts = alts.into_iter().filter(|a| !self.m.is_assigned(a.goal)).collect();
        let Some(motive) = motive else { return err("Internal error in mkElimApp: Motive not found") };
        let (head, motive_args) = self.m.st_ref().app_args(ft);
        if !matches!(self.m.st_ref().get(head), E::MVar(m) if m == motive) {
            let mv = self.m.st().mvar(motive);
            return self.throw_msg(crate::md!["Internal error in mkElimApp: Expected application of ", MsgData::Expr(mv), ":", MsgData::indent_expr(ft)]);
        }
        // The motive can take the targets in another order than the eliminator.
        if !motive_args.iter().take(targets.len()).all(|a| targets.contains(a)) {
            return self.throw_msg(crate::md![format!("Internal error in mkElimApp: Expected first {} arguments of motive in conclusion to be one of the targets:", targets.len()), MsgData::indent_expr(ft)]);
        }
        let complex_args = motive_args[targets.len().min(motive_args.len())..].to_vec();
        let app = self.m.instantiate_mvars(f);
        let args = self.m.st_ref().app_args(app).1[elim_nargs..].to_vec();
        Ok(ElimApp { app, args, motive, complex_args, alts, others })
    }

    /// Lean's `setMotiveArg`: abstract the targets and the extra motive arguments of
    /// an unfolding induction principle, keeping the abstraction well typed.
    fn set_motive_arg(&mut self, g: u32, app: &ElimApp, targets: &[u32]) -> R<()> {
        let mut ty = self.goal_type(g);
        let xs: Vec<Expr> = targets.iter().map(|&x| self.m.st().fvar(x)).collect();
        let expected = self.m.mdecl(app.motive).ty;
        if !app.complex_args.is_empty() {
            let rest = self.instantiate_forall(expected, &xs)?;
            let domains = self.arrow_domains_n(app.complex_args.len(), rest)?;
            for (&arg, domain) in app.complex_args.iter().zip(domains).rev() {
                let actual = self.m.infer(arg)?;
                let domain = if self.m.is_def_eq(actual, domain)? {
                    let body = self.m.kabstract(ty, arg, &Occurrences::All)?;
                    let name = self.fresh_size_of_name("x");
                    let candidate = self.m.st().lam(name, BI::Default, actual, body);
                    if self.m.is_type_correct(candidate) {
                        ty = candidate;
                        continue;
                    }
                    actual
                } else {
                    domain
                };
                let name = self.fresh_size_of_name("x");
                ty = self.m.st().lam(name, BI::Default, domain, ty);
            }
        }
        let m = self.m.mk_lambda(&xs, ty)?;
        let mt = self.m.infer(m)?;
        // `isDefEqGuarded`: an exception is a failure.
        if !self.m.is_def_eq(mt, expected).unwrap_or(false) {
            use crate::meta::msg_data::MsgData;
            return self.throw_msg(crate::md!["Type mismatch when assigning motive", MsgData::indent_expr(m), "\n", MsgData::HasTypeButIsExpected(mt, expected)]);
        }
        self.m.assign(app.motive, m);
        Ok(())
    }

    /// Split a quotient hypothesis using `Quot.ind`, reverting its forward dependencies before
    /// abstracting the motive and reintroducing them after the representative.
    pub(super) fn quot_induction(&mut self, g: u32, x: u32, name: Name) -> R<CasesSubgoal> {
        let ind = self.m.n("Quot.ind");
        let elim = self.const_fresh(ind);
        let target = self.m.st().fvar(x);
        let (reverted, g) = self.generalize_vars(g, &[], &[target], elim)?;
        self.goal_type(g);
        let info = self.tac_elim_info(elim)?;
        let app = self.mk_elim_app(&info, &[target], self.m.mdecl(g).user_name)?;
        let [alt] = app.alts.as_slice() else { return err("rcases: expected one alternative from Quot.ind") };
        self.set_motive_arg(g, &app, &[x])?;
        self.m.assign(g, app.app);
        let (fields, g) = self.intro_n(alt.goal, 1, &[name], false, false)?;
        let (introduced, g) = if reverted.is_empty() {
            (Vec::new(), g)
        } else {
            self.intro_n(g, reverted.len(), &[], false, true)?
        };
        let fields = fields.into_iter().map(|x| self.m.st().fvar(x)).collect();
        let subst = reverted.into_iter().zip(introduced).map(|(v, w)| (v, self.m.st().fvar(w))).collect();
        Ok(CasesSubgoal { g, fields, subst, ctor: Some(alt.name) })
    }

    /// The fvars `targets` depend on, with the targets (Lean's `mkGeneralizationForbiddenSet`).
    fn generalization_forbidden(&mut self, targets: &[Expr]) -> R<Vec<u32>> {
        let mut s: Vec<u32> = Vec::new();
        let mut todo: Vec<u32> = Vec::new();
        for &t in targets {
            if let E::FVar(x) = self.m.st_ref().get(t) {
                todo.push(x);
            }
            let tt = self.m.infer(t)?;
            todo.extend(self.fvars_of(tt));
        }
        while let Some(x) = todo.pop() {
            if s.contains(&x) {
                continue;
            }
            s.push(x);
            let d = self.m.fdecl(x);
            let (t, v) = (d.ty, d.visible_value());
            todo.extend(self.fvars_of(t));
            if let Some(v) = v {
                todo.extend(self.fvars_of(v));
            }
        }
        Ok(s)
    }

    /// Lean's `generalizeVars`: revert the hypotheses that depend on the targets, and those named
    /// by `generalizing`.
    fn generalize_vars(&mut self, g: u32, user: &[u32], targets: &[Expr], elim: Expr) -> R<(Vec<u32>, u32)> {
        self.goal_type(g);
        let forbidden1 = self.generalization_forbidden(targets)?;
        let forbidden2 = self.generalization_forbidden(&[elim])?;
        let mut forbidden = forbidden1.clone();
        forbidden.extend(forbidden2.iter().copied());
        let mut s: Vec<u32> = targets.iter().filter_map(|&t| match self.m.st_ref().get(t) {
            E::FVar(x) => Some(x),
            _ => None,
        }).collect();
        let mut r = Vec::new();
        for y in self.m.ctx_fvars(self.m.lctx()) {
            if forbidden.contains(&y) {
                continue;
            }
            let d = self.m.fdecl(y);
            if d.bi == BI::Inst || self.aux_rec_name(y).is_some() {
                continue;
            }
            let (t, v) = (d.ty, d.visible_value());
            let mut fs = self.fvars_of(t);
            if let Some(v) = v {
                fs.extend(self.fvars_of(v));
            }
            if fs.iter().any(|f| s.contains(f)) {
                r.push(y);
                s.push(y);
            }
        }
        for &u in user {
            use crate::meta::msg_data::MsgData;
            let x = self.m.st().fvar(u);
            if forbidden1.contains(&u) {
                return self.throw_msg(crate::md!["Variable `", MsgData::Expr(x), "` cannot be generalized because the induction target depends on it"]);
            }
            if forbidden2.contains(&u) {
                return self.throw_msg(crate::md!["Variable `", MsgData::Expr(x), "` cannot be generalized because the induction principle depends on it"]);
            }
            if r.contains(&u) {
                let here = self.get_ref().clone();
                self.throw_or_log_msg_at(&here, crate::md!["Unnecessary `generalizing` argument: Variable `", MsgData::Expr(x), "` is generalized automatically"])?;
            } else {
                r.push(u);
            }
        }
        let order = self.m.ctx_fvars(self.m.lctx());
        r.sort_by_key(|x| order.iter().position(|y| y == x));
        self.revert(g, &r, false)
    }

    /// Lean's `generalizeTargetsEq`: `∀ ys, targets = ys → goal`, applied to the targets and
    /// reflexivity proofs.
    pub(super) fn generalize_targets_eq(&mut self, g: u32, motive_ty: Expr, targets: &[Expr]) -> R<u32> {
        let goal = self.goal_type(g);
        let saved = self.m.lctx();
        let r = (|| {
            let (ys, _) = self.m.forall_telescope_reducing(motive_ty)?;
            if ys.len() < targets.len() {
                return err(format!("Invalid number of targets: {} targets provided, but motive only takes {}", targets.len(), ys.len()));
            }
            // The motive's parameters after the targets are its complex arguments.
            let ys = ys[..targets.len()].to_vec();
            let mut eqs = Vec::new();
            let mut refls = Vec::new();
            for (&t, &y) in targets.iter().zip(&ys) {
                let tt = self.m.infer(t)?;
                let yt = self.m.infer(y)?;
                if self.m.is_def_eq(tt, yt)? {
                    eqs.push(self.mk_eq(t, y)?);
                    let u = self.m.get_level(tt)?;
                    refls.push(self.mk_const_app("Eq.refl", &[u], &[tt, t]));
                } else {
                    let u = self.m.get_level(tt)?;
                    eqs.push(self.mk_const_app("HEq", &[u], &[tt, t, yt, y]));
                    refls.push(self.mk_const_app("HEq.refl", &[u], &[tt, t]));
                }
            }
            // `withNewEqs`: each equation a local `h`.
            let mut body = goal;
            let h = self.m.n("h");
            for &e in eqs.iter().rev() {
                body = self.m.st().pi(h, BI::Default, e, body);
            }
            let ty = self.m.mk_forall(&ys, body)?;
            Ok((ty, refls))
        })();
        self.m.set_lctx(saved);
        let (ty, refls) = r?;
        let tag = self.m.mdecl(g).user_name;
        let ng = self.m.new_mvar_named(ty, MKind::SyntheticOpaque, tag);
        let v = self.m.st().apps(ng, targets);
        let v = self.m.st().apps(v, &refls);
        self.m.assign(g, v);
        Ok(self.mvar_id(ng))
    }

    /// Lean's `Cases.unifyEqs?`: introduce and solve `n` equations, in the case of constructor `case`; `None` when the
    /// goal is closed.
    pub(super) fn unify_eqs(&mut self, mut n: usize, mut g: u32, mut fsub: FVarSubst, case: Option<Name>) -> R<Option<(u32, FVarSubst)>> {
        while n > 0 {
            let (h, g2) = self.intro_n(g, 1, &[], false, false)?;
            match self.unify_eq(g2, h[0], fsub, true, case)? {
                None => return Ok(None),
                Some((g3, s, k)) => {
                    g = g3;
                    fsub = s;
                    n = n - 1 + k;
                }
            }
        }
        Ok(Some((g, fsub)))
    }

    /// Lean's `isConstructorApp?` (after `litToCtor`): the constructor of `e`, a natural number literal or
    /// `OfNat.ofNat Nat k _` being `Nat.zero` or `Nat.succ`.
    fn constructor_app_of_lit(&mut self, e: Expr) -> Option<Name> {
        match self.nat_lit_of(e) {
            Some(0) => Some(self.m.k().nat_zero),
            Some(_) => Some(self.m.k().nat_succ),
            None => self.m.is_constructor_app(e),
        }
    }

    /// `unifyEq?` of the equation `h` in goal `g` with no substitution: the new goal, `None` when the goal is closed.
    pub(super) fn unify_eq_pub(&mut self, g: u32, h: u32) -> R<Option<u32>> {
        Ok(self.unify_eq(g, h, Default::default(), false, None)?.map(|(g, _, _)| g))
    }

    /// Lean's `MVarId.acyclic`: if a variable equals a constructor term containing it,
    /// simplify the strict inequality of their sizes and transport it along the equality.
    fn acyclic(&mut self, g: u32, h: u32, lhs: Expr, rhs: Expr) -> R<bool> {
        let (x, rhs, symm) = match (self.m.st_ref().get(lhs), self.m.st_ref().get(rhs)) {
            (E::FVar(x), _) => (x, rhs, false),
            (_, E::FVar(x)) => (x, lhs, true),
            _ => return Ok(false),
        };
        if !self.m.st().contains_fvar(rhs, x) {
            return Ok(false);
        }
        if self.constructor_app_of_lit(rhs).is_none() {
            let reduced = self.m.whnf(rhs)?;
            if self.constructor_app_of_lit(reduced).is_none() {
                return Ok(false);
            }
        }
        let lhs = self.m.st().fvar(x);
        let a = self.mk_app_m("SizeOf.sizeOf", &[lhs])?;
        let b = self.mk_app_m("SizeOf.sizeOf", &[rhs])?;
        let lt = self.mk_app_m("LT.lt", &[a, b])?;
        let hlt = self.new_goal_of(g, lt);
        let simp = self.m.n("simp");
        let cfg = super::simp::SimpCfg { arith: true, ..Default::default() };
        let mut ctx = super::simp::SimpCtx::new(vec![simp], cfg);
        ctx.base = Some(simp);
        ctx.simprocs = false;
        ctx.user_congr = false;
        self.add_set_state(&mut ctx, simp);
        if self.simp_target(&mut ctx, self.mvar_id(hlt))?.is_some() {
            return Ok(false);
        }
        let target = self.goal_type(g);
        let h = self.m.st().fvar(h);
        let h = if symm { self.mk_eq_symm(h)? } else { h };
        let rev = self.mk_eq_symm(h)?;
        let E::App(size, _) = self.m.st_ref().get(a) else { unreachable!("sizeOf application") };
        let eq = self.mk_congr_arg(size, rev)?;
        let lt_self = self.mk_app_m("Nat.lt_of_lt_of_eq", &[hlt, eq])?;
        let irrefl = self.mk_app_m("Nat.lt_irrefl", &[a])?;
        let contra = self.m.st().app(irrefl, lt_self);
        let u = self.m.get_level(target)?;
        let proof = self.mk_const_app("False.elim", &[u], &[target, contra]);
        self.m.assign(g, proof);
        Ok(true)
    }

    /// Lean's `unifyEq?`: the new goal, substitution and number of new equations, or `None` when
    /// the goal is closed.
    fn unify_eq(&mut self, g: u32, h: u32, fsub: FVarSubst, try_acyclic: bool, case: Option<Name>) -> R<Option<(u32, FVarSubst, usize)>> {
        self.goal_type(g);
        let hname = self.m.local_name(self.m.lctx(), h);
        let hty = self.m.fdecl(h).ty;
        let hw = self.m.whnf_r(hty)?;
        let (f, args) = self.m.st_ref().app_args(hw);
        if self.m.st_ref().const_name(f).is_some_and(|c| self.m.st_ref().names.display(c) == "HEq") && args.len() == 4 {
            let he = self.m.st().fvar(h);
            let us = match self.m.st_ref().get(f) {
                E::Const(_, us) => self.m.st_ref().lv.list_get(us).to_vec(),
                _ => unreachable!(),
            };
            let prf = self.mk_const_app("eq_of_heq", &us, &[args[0], args[1], args[3], he]);
            let t = self.m.infer(prf)?;
            let t = self.m.whnf(t)?;
            let g = self.assert_hyp(g, hname, t, prf)?;
            let g = self.clear(g, h)?;
            return Ok(Some((g, fsub, 1)));
        }
        use crate::meta::msg_data::MsgData;
        let Some((_, a, b)) = self.match_eq(hty)? else {
            return self.throw_msg(crate::md!["Expected an equality, but found", MsgData::indent_expr(hty)]);
        };
        let a = self.m.instantiate_mvars(a);
        let b = self.m.instantiate_mvars(b);
        let subst = |me: &mut Self, symm: bool, fsub: FVarSubst| -> R<Option<(u32, FVarSubst, usize)>> {
            let s = me.m.save();
            match me.subst_core(g, h, symm, fsub.clone(), true) {
                Ok((fs, g2)) => Ok(Some((g2, fs, 0))),
                Err(_) => {
                    me.m.restore(s);
                    me.goal_type(g);
                    if me.m.is_def_eq(a, b)? {
                        let g2 = me.clear(g, h)?;
                        Ok(Some((g2, fsub, 0)))
                    } else {
                        if try_acyclic {
                            let saved = me.save_elab();
                            match me.acyclic(g, h, a, b) {
                                Ok(true) => return Ok(None),
                                Err(ex) if ex.is_runtime() => return Err(ex),
                                Ok(false) | Err(_) => me.restore_elab(&saved),
                            }
                        }
                        me.throw_msg(crate::md!["Dependent elimination failed: Failed to solve equation", MsgData::indent_expr(hty)])
                    }
                }
            }
        };
        match (self.m.st_ref().get(a), self.m.st_ref().get(b)) {
            (E::FVar(x), E::FVar(y)) => {
                let order = self.m.ctx_fvars(self.m.lctx());
                let px = order.iter().position(|&z| z == x);
                let py = order.iter().position(|&z| z == y);
                subst(self, px < py, fsub)
            }
            (E::FVar(_), _) => subst(self, false, fsub),
            (_, E::FVar(_)) => subst(self, true, fsub),
            _ => {
                if self.m.is_def_eq(a, b)? {
                    let g2 = self.clear(g, h)?;
                    return Ok(Some((g2, fsub, 0)));
                }
                if let Some(g) = self.injection_offset(g, h, a, b)? {
                    return Ok(Some((g, fsub, 1)));
                }
                let ac = self.constructor_app_of_lit(a);
                let bc = self.constructor_app_of_lit(b);
                if ac.is_some() && bc.is_some() {
                    return Ok(self.injection_core(g, h)?.map(|(g, k)| (g, fsub, k)));
                }
                let a2 = self.m.whnf(a)?;
                let b2 = self.m.whnf(b)?;
                if a2 != a || b2 != b {
                    let eq = self.mk_eq(a2, b2)?;
                    let he = self.m.st().fvar(h);
                    let g = self.assert_hyp(g, hname, eq, he)?;
                    let g = self.clear(g, h)?;
                    return Ok(Some((g, fsub, 1)));
                }
                let mut msg = crate::md!["Dependent elimination failed: Failed to solve equation", MsgData::indent_expr(hty)];
                if let Some(case) = case {
                    msg = crate::md![msg, "\nat case `", MsgData::ConstName(case), "`"];
                }
                self.throw_msg(msg)
            }
        }
    }

    /// `unifyEq?`'s `injectionOffset?`: `h : x + ka = y + kb` (each side an offset or a ground natural number, both
    /// offsets positive) replaced through `Nat.Internal.elimOffset` by `x' = y'` with the common offset removed.
    fn injection_offset(&mut self, g: u32, h: u32, a: Expr, b: Expr) -> R<Option<u32>> {
        let elim = self.m.n("Nat.Internal.elimOffset");
        if self.m.find(elim).is_none() { return Ok(None); }
        let mut to_offset = |me: &mut Self, e: Expr| -> R<Option<(Expr, u64)>> {
            match me.m.eval_nat(e) {
                Some(k) => Ok(u64::try_from(k).ok().map(|k| (me.mk_nat_lit_expr(0), k))),
                None => me.m.is_nat_offset(e),
            }
        };
        let Some((xa, ka)) = to_offset(self, a)? else { return Ok(None) };
        let Some((xb, kb)) = to_offset(self, b)? else { return Ok(None) };
        if ka == 0 || kb == 0 { return Ok(None); }
        let (x, y, k) = if ka < kb {
            let d = self.mk_nat_lit_expr(kb - ka);
            (xa, self.m.mk_nat_add(xb, d), ka)
        } else if ka == kb {
            (xa, xb, ka)
        } else {
            let d = self.mk_nat_lit_expr(ka - kb);
            (self.m.mk_nat_add(xa, d), xb, kb)
        };
        let target = self.goal_type(g);
        let u = self.m.get_level(target)?;
        let eq = self.mk_eq(x, y)?;
        // `mkArrow`: a fresh binder name.
        let binder = self.m.n("x");
        let binder = self.inaccessible(binder);
        let new_target = self.m.st().pi(binder, BI::Default, eq, target);
        let ng = self.new_goal_of(g, new_target);
        let lit = self.mk_nat_lit_expr(k);
        let he = self.m.st().fvar(h);
        let v = self.mk_const_app("Nat.Internal.elimOffset", &[u], &[target, x, y, lit, he, ng]);
        self.m.assign(g, v);
        let ng = self.mvar_id(ng);
        Ok(Some(self.try_clear(ng, h)))
    }

    /// `injection e (with xs)?` (Lean's `evalInjection`): `injectionCore` on `e` (a hypothesis, or
    /// the term asserted as one), the field equations introduced with the names `xs` (an `HEq`
    /// between terms of one type as an `Eq`), then `assumption` tried.
    pub(super) fn tac_injection(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let mut g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        let local = stx.arg(1).ident_name().and_then(|n| self.resolve_local(n)).filter(|(_, fs)| fs.is_empty());
        let h = match local {
            Some((x, _)) => self.m.fvar_id(x),
            None => {
                let e = self.with_synthesize(|el| el.elab_term(&stx.arg(1), None, true, true))?;
                let t = self.m.infer(e)?;
                let t = self.m.instantiate_mvars(t);
                let n = self.m.n("h");
                let n = self.inaccessible(n);
                let g2 = self.assert_hyp(g, n, t, e)?;
                let (xs, g3) = self.intro_n(g2, 1, &[n], false, true)?;
                g = g3;
                xs[0]
            }
        };
        let names: Vec<Option<Name>> = if stx.arg(2).nargs() > 0 { stx.arg(2).arg(1).args().iter().map(|a| a.ident_name()).collect() } else { Vec::new() };
        let Some((g, _, _)) = self.injection_named(g, h, names)? else {
            goals.remove(0);
            return Ok(());
        };
        let mut one = vec![g];
        let _ = self.backtracking(&mut one, |me, gs| me.tac_assumption_pub(gs))?;
        goals.splice(0..1, one);
        Ok(())
    }

    /// Lean's `injection`: none when `h` closes the goal, else the new goal with the equations of the fields, and the
    /// names left over.
    pub(super) fn injection_named(&mut self, g: u32, h: u32, names: Vec<Option<Name>>) -> R<Option<(u32, Vec<u32>, Vec<Option<Name>>)>> {
        let Some((mut g, k)) = self.injection_core(g, h)? else { return Ok(None) };
        let mut eqs = Vec::new();
        for i in 0..k {
            g = self.intro1(g, names.get(i).copied().flatten())?;
            // `heqToEq`.
            self.goal_type(g);
            let x = *self.m.ctx_fvars(self.m.lctx()).last().unwrap();
            let (xn, xt) = {
                let d = self.m.fdecl(x);
                (d.name, d.ty)
            };
            let xt = self.m.whnf_r(xt)?;
            let (f, a) = self.m.st_ref().app_args(xt);
            if self.m.st_ref().const_name(f) == Some(self.m.n("HEq")) && a.len() == 4 && self.m.is_def_eq(a[0], a[2])? {
                let xe = self.m.st().fvar(x);
                let u = self.m.get_level(a[0])?;
                let pf = self.mk_const_app("eq_of_heq", &[u], &[a[0], a[1], a[3], xe]);
                let eq = self.mk_eq(a[1], a[3])?;
                let g2 = self.assert_hyp(g, xn, eq, pf)?;
                let (_, g3) = self.intro_n(g2, 1, &[xn], false, true)?;
                g = crate::meta::catch(self.clear(g3, x), |_| Ok(g3))?;
                self.goal_type(g);
            }
            eqs.push(*self.m.ctx_fvars(self.m.lctx()).last().unwrap());
        }
        Ok(Some((g, eqs, names.into_iter().skip(k).collect())))
    }

    /// Lean's `injectionCore`: `C as = D bs` closes the goal when the constructors differ, else
    /// `noConfusion` leaves the goal with the field equations as premises.
    pub(super) fn injection_core(&mut self, g: u32, h: u32) -> R<Option<(u32, usize)>> {
        let target = self.goal_type(g);
        let hty = self.m.fdecl(h).ty;
        let mut he = self.m.st().fvar(h);
        let mut hty = self.m.whnf(hty)?;
        if let Some((t, l, t2, r)) = self.match_heq(hty)?
            && self.m.is_def_eq(t, t2)?
        {
            let u = self.m.get_level(t)?;
            he = self.mk_const_app("eq_of_heq", &[u], &[t, l, r, he]);
            hty = self.mk_eq(l, r)?;
        }
        let Some((_, a, b)) = self.match_eq(hty)? else { return err("injection: equality expected") };
        // `isConstructorApp'?` of each side.
        let (Some((ac, _)), Some((bc, _))) = (self.ctor_args(a)?, self.ctor_args(b)?) else {
            return err("injection: equality of constructor applications expected");
        };
        let (nparams, nfields) = match self.m.const_kind(ac) {
            Some(crate::env::Kind::Ctor { nparams, nfields, .. }) => (*nparams as usize, *nfields as usize),
            _ => return err("injection: constructor expected"),
        };
        let val = self.mk_no_confusion(target, he)?;
        if ac != bc {
            self.m.assign(g, val);
            return Ok(None);
        }
        let vt = self.m.infer(val)?;
        let vt = self.m.whnf(vt)?;
        let E::Pi(_, _, nt, _) = self.m.st_ref().get(vt) else { return err("injection: ill-formed noConfusion") };
        let nt = self.m.st().head_beta(nt);
        let ng = self.new_goal_of(g, nt);
        let v = self.m.st().app(val, ng);
        self.m.assign(g, v);
        let ng = self.mvar_id(ng);
        let ng = self.try_clear(ng, h);
        // `noConfusion` has no equations for the fields that are proofs (`getCtorNumPropFields`).
        let props = self.ctor_num_prop_fields(ac, nparams, nfields)?;
        Ok(Some((ng, nfields - props)))
    }

    /// Lean's `getCtorNumPropFields`: the number of fields of the constructor `c` whose types are propositions.
    fn ctor_num_prop_fields(&mut self, c: Name, nparams: usize, nfields: usize) -> R<usize> {
        let Some(ty) = self.m.find(c).map(|k| k.ty) else { return err("injection: unknown constructor") };
        let saved = self.m.lctx();
        let (xs, _) = self.m.forall_telescope_reducing(ty)?;
        let mut n = 0;
        for &x in xs.iter().skip(nparams).take(nfields) {
            let t = self.m.infer(x)?;
            if self.m.is_prop(t)? {
                n += 1;
            }
        }
        self.m.set_lctx(saved);
        Ok(n)
    }

    /// Lean's `mkInitialTacticInfoForInduction`: for a tactic with alternatives, the syntax up to `with` and the
    /// goals before it, for the node the alternatives are recorded in.
    fn induction_initial_info(&mut self, stx: &Syntax, alts_pos: usize, goals: &Goals) -> Option<(Syntax, super::info_tree::TacticState)> {
        let opt_alts = stx.arg(alts_pos);
        if !self.info.enabled || opt_alts.nargs() == 0 {
            return None;
        }
        let mut shown: Vec<Syntax> = stx.args()[..alts_pos].to_vec();
        shown.push(opt_alts.arg(0).arg(0));
        let mut before = goals.clone();
        self.prune(&mut before);
        Some((Syntax::node(self.k.null, shown), super::info_tree::TacticState::capture(&mut self.m, before)))
    }

    /// Lean's `evalAlts`.  `initial`: the node of `induction … with` (`induction_initial_info`), which takes the
    /// trees recorded so far and those of the alternatives, with the goals the alternatives leave.
    #[allow(clippy::too_many_arguments)]
    fn eval_alts(&mut self, alts: Vec<Alt>, alts_stx: Option<&Syntax>, tac_stx: &Syntax, num_eqs: usize, generalized: usize, to_clear: &[u32], goals: &mut Goals, initial: Option<(Syntax, super::info_tree::TacticState)>) -> R<()> {
        let pre_tactic = alts_stx.map_or_else(Syntax::missing, |stx| stx.arg(1).arg(0));
        let mut pending: Vec<Alt> = alts;
        let mut out: Goals = Vec::new();
        // Goals of omitted alternatives, admitted at the end.
        let mut to_admit: Goals = Vec::new();
        let tac_kind = self.get_ref().kind();
        if let Some(stx) = alts_stx {
            // Lean's `expandAlt?`: each LHS an alternative of its own, with the same RHS or a hole at that LHS.
            // With the alternative's `=>`, `mkAtomFrom lhs "=>"` when it has no right-hand side.
            let mut lhss: Vec<(Syntax, Syntax, Syntax)> = Vec::new();
            for alt in stx.arg(2).args() {
                let rhs = alt.arg(1).arg(1);
                for lhs in alt.arg(0).args() {
                    let (arrow, rhs) = if rhs.is_missing() {
                        (Syntax(Syntax::atom("=>").0, lhs.synth_info()), Syntax(self.hole().0, lhs.synth_info()))
                    } else {
                        (alt.arg(1).arg(0), rhs.clone())
                    };
                    lhss.push((lhs.clone(), rhs, arrow));
                }
            }
            // Each alternative as `expandAlt?` makes it: one left-hand side, with its arrow and right-hand side.
            let alt_kind = stx.arg(2).args().first().map_or(Name::ANON, |a| a.kind());
            let lhss_view: Vec<(Syntax, Syntax)> = lhss.iter().map(|(l, r, a)| {
                let alt = Syntax::node(alt_kind, vec![Syntax::node(self.k.null, vec![l.clone()]), Syntax::node(self.k.null, vec![a.clone(), r.clone()])]);
                (l.clone(), alt)
            }).collect();
            self.check_alt_names(&pending, &lhss_view)?;
            for ((lhs, rhs, arrow), (_, alt_stx)) in lhss.iter().zip(&lhss_view) {
                let head = lhs.arg(1);
                let explicit = head.arg(0).nargs() > 0;
                let id = head.arg(1);
                let vars: Vec<Name> = lhs.arg(2).args().iter().map(|v| v.ident_name().unwrap_or_else(|| self.m.n("_"))).collect();
                let chosen: Vec<Alt> = if let Some(n) = id.ident_name() {
                    let n = self.m.st_ref().names.erase_macro_scopes(n);
                    // An invalid or duplicate name was reported by `checkAltNames`.
                    let Some(i) = pending.iter().position(|alt| alt.name == n) else { continue };
                    vec![pending.remove(i)]
                } else if head.kind() != self.k.hole {
                    // An alternative without a name was reported by `checkAltNames`.
                    continue;
                } else {
                    if pending.is_empty() {
                        self.throw_or_log_error_at(alt_stx, "Wildcard alternative is not needed".into())?;
                    }
                    std::mem::take(&mut pending)
                };
                for alt in chosen {
                    // `applyAltStx`: at most as many names as the fields they name, the explicit ones without `@`.
                    let to_name = if explicit { alt.info.num_fields } else { self.num_explicit_fields(alt.goal, alt.info.num_fields)? };
                    if vars.len() > to_name {
                        let msg = format!("Too many variable names provided at alternative `{}`: {} provided, but {to_name} expected",
                            self.m.st_ref().names.display(alt.name), vars.len());
                        self.throw_or_log_error_at(alt_stx, msg)?;
                    }
                    // `unusedAlt` of an unreachable alternative.
                    let (fields, g) = self.alt_goal(&alt, &vars, explicit, num_eqs, generalized, to_clear)?;
                    let Some(g) = g else {
                        self.alt_add_info(lhs, alt.info.decl, fields.0, &fields.1, explicit)?;
                        if id.is_ident() {
                            let msg = format!("Alternative `{}` is not needed", self.m.st_ref().names.display(alt.name));
                            self.throw_or_log_error_at(alt_stx, msg)?;
                        }
                        continue;
                    };
                    let Some(remaining) = self.run_alt_pre_tactic(g, &pre_tactic)? else { continue };
                    let added = (alt.info.decl, fields);
                    if remaining.is_empty() {
                        self.alt_add_info(lhs, added.0, added.1.0, &added.1.1, explicit)?;
                    }
                    if remaining.is_empty() && id.is_ident() {
                        let msg = format!("Alternative `{}` is not needed", self.m.st_ref().names.display(alt.name));
                        self.throw_or_log_error_at(alt_stx, msg)?;
                    }
                    // `withNarrowedArgTacticReuse` on the right-hand side; `withoutTacticIncrementality` if it runs
                    // more than once.
                    let incremental = self.tac_incremental;
                    self.tac_incremental &= remaining.len() == 1 && head.kind() != self.k.hole;
                    let info_stx = Syntax::node(self.k.null, vec![Syntax::node(self.k.null, vec![lhs.clone()]), arrow.clone()]);
                    let r = self.with_reuse_context(rhs, |me| remaining.into_iter().try_for_each(|g| {
                        me.eval_alt_rhs(g, rhs, arrow, &info_stx, tac_kind, &mut out, |me| me.alt_add_info(lhs, added.0, added.1.0, &added.1.1, explicit))
                    }));
                    self.tac_incremental = incremental;
                    r?;
                }
            }
        }
        // Unreachable branches are dropped. With alternatives, the pre-tactic must close each omitted branch.
        for alt in pending {
            if let (_, Some(g)) = self.alt_goal(&alt, &[], false, num_eqs, generalized, to_clear)? {
                let Some(remaining) = self.run_alt_pre_tactic(g, &pre_tactic)? else { continue };
                out.extend(remaining.iter().copied());
                if !remaining.is_empty() && alts_stx.is_some() {
                    let msg = format!("Alternative `{}` has not been provided", self.m.st_ref().names.display(alt.name));
                    self.throw_or_log_error_at(tac_stx, msg)?;
                    to_admit.splice(0..0, remaining);
                }
            }
        }
        // The goals of the alternatives that were left out are admitted after the node is made, so that it shows them.
        if let Some((shown, before)) = initial {
            let mut left = out.clone();
            self.prune(&mut left);
            let after = super::info_tree::TacticState::capture(&mut self.m, left);
            let step = crate::tactic_dump::step(self, &shown, &after.goals, false);
            let children = std::mem::take(&mut self.info.trees);
            let info = super::info_tree::Info::Tactic { elaborator: super::info_tree::Elaborator::TacticKind(tac_kind), stx: shown, before, after, step };
            self.info.trees.push(super::info_tree::Tree::Node(info, children));
        }
        goals.splice(0..0, out);
        for g in to_admit {
            self.admit_goal(g, true)?;
        }
        self.prune(goals);
        Ok(())
    }

    /// Lean's `getNumExplicitFields`: of the `num_fields` fields `introN` introduces in `goal`, how many the user can
    /// name without `@` (the explicit and the `let`-bound ones).
    fn num_explicit_fields(&mut self, goal: u32, num_fields: usize) -> R<usize> {
        let saved = self.m.save();
        let lctx = self.m.lctx();
        let r = self.intro_n(goal, num_fields, &[], false, false).map(|(xs, _)| xs.iter().filter(|&&x| self.m.fdecl(x).bi == BI::Default).count());
        self.m.restore(saved);
        self.m.set_lctx(lctx);
        r
    }

    /// Lean's `checkAltNames`: a wildcard only last; duplicate, unknown and missing alternative names reported
    /// (`throwOrLogErrorAt`).
    fn check_alt_names(&mut self, alts: &[Alt], lhss: &[(Syntax, Syntax)]) -> R<()> {
        let mut seen: Vec<Name> = Vec::new();
        let mut invalid: Vec<(Syntax, Option<Name>)> = Vec::new();
        for (i, (lhs, alt)) in lhss.iter().enumerate() {
            // `getAltName`: a hole in place of `@? name` is the wildcard.
            let head = lhs.arg(1);
            let wildcard = head.kind() == self.k.hole;
            let id = head.arg(1);
            if wildcard && i != lhss.len() - 1 {
                return self.with_ref(alt, |_| err("Invalid occurrence of the wildcard alternative `| _ => ...`: It must be the last alternative"));
            }
            if wildcard {
                continue;
            }
            match id.ident_name() {
                Some(n) => {
                    let n = self.m.st_ref().names.erase_macro_scopes(n);
                    if seen.contains(&n) {
                        let msg = format!("Duplicate alternative name `{}`", self.m.st_ref().names.display(n));
                        self.throw_or_log_error_at(alt, msg)?;
                    } else {
                        seen.push(n);
                        if !alts.iter().any(|a| a.name == n) {
                            invalid.push((alt.clone(), Some(n)));
                        }
                    }
                }
                None => invalid.push((alt.clone(), None)),
            }
        }
        if invalid.is_empty() {
            return Ok(());
        }
        let unhandled: Vec<String> =
            alts.iter().filter(|a| !seen.contains(&a.name)).map(|a| format!("`{}`", self.m.st_ref().names.display(a.name))).collect();
        let msg = if unhandled.is_empty() { "There are no unhandled alternatives".to_string() } else { format!("Expected {}", or_list(&unhandled)) };
        for (alt, n) in invalid {
            let text = match n {
                None => format!("Missing alternative name: {msg}"),
                Some(n) => format!("Invalid alternative name `{}`: {msg}", self.m.st_ref().names.display(n)),
            };
            self.throw_or_log_error_at(&alt, text)?;
        }
        Ok(())
    }

    /// Lean's `applyPreTac`: run the tactic following `with` on one branch; under `recover` its failure is logged,
    /// the state restored (the messages kept) and the branch admitted (`None`).
    fn run_alt_pre_tactic(&mut self, g: u32, tactic: &Syntax) -> R<Option<Goals>> {
        let mut goals = vec![g];
        if tactic.is_missing() {
            return Ok(Some(goals));
        }
        if !self.tactic_recover {
            self.eval_tactic(tactic, &mut goals)?;
            goals.retain(|&goal| !self.m.is_assigned(goal));
            return Ok(Some(goals));
        }
        let saved = self.save_elab();
        let lctx = self.m.lctx();
        match self.eval_tactic(tactic, &mut goals) {
            Ok(()) => {
                goals.retain(|&goal| !self.m.is_assigned(goal));
                Ok(Some(goals))
            }
            Err(ex) if !ex.is_runtime() => {
                self.log_exception(ex)?;
                let messages = self.messages.clone();
                self.restore_elab(&saved);
                self.messages = messages;
                self.m.set_lctx(lctx);
                self.admit_goal(g, true)?;
                Ok(None)
            }
            Err(ex) => Err(ex),
        }
    }

    /// Lean's `evalAlt`: an explicit alternative's RHS on one goal left by the pre-tactic, under `withCaseRef arrow
    /// rhs`, in the tactic info of the alternative's left-hand side and arrow (`info_stx`, of the tactic `kind`)
    /// with the alternative's infos (`add_info`).
    #[allow(clippy::too_many_arguments)]
    fn eval_alt_rhs(&mut self, g: u32, rhs: &Syntax, arrow: &Syntax, info_stx: &Syntax, kind: Name, out: &mut Goals, add_info: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let mut gs = vec![g];
        let case_ref = Syntax::node(self.k.null, vec![arrow.clone(), rhs.clone()]);
        self.with_ref(&case_ref, |me| {
            if rhs.kind() == me.k.hole || rhs.kind() == me.k.synthetic_hole {
                // Lean's `evalAlt` elaborates these RHSs as terms, leaving the holes as goals.
                me.with_tactic_info(info_stx, kind, &mut gs, |me, gs| {
                    add_info(me)?;
                    let saved = std::mem::replace(&mut me.holes_as_synthetic_opaque, true);
                    let r = me.tac_refine(rhs, gs);
                    me.holes_as_synthetic_opaque = saved;
                    r
                })?;
                for &new in &gs {
                    let d = me.m.mdecl(new);
                    if d.user_name.is_anon() {
                        let tag = me.m.mdecl(g).user_name;
                        me.m.set_mvar_user_name(new, tag);
                    }
                }
                out.extend(gs);
                return Ok(());
            }
            // `closeUsingOrAdmit (withInfo (evalTactic rhs))`.
            me.close_using_or_admit(rhs, &mut gs, |me, gs| me.with_tactic_info(info_stx, kind, gs, |me, gs| {
                add_info(me)?;
                me.eval_tactic(rhs, gs)
            }))
        })
    }

    /// `evalAlts`' `addInfo`: the alternative's constructor at its name (`addConstInfo`), and its variables at the
    /// fields `fields` of the goal `goal` they name (`saveAltVarsInfo`).
    fn alt_add_info(&mut self, lhs: &Syntax, decl: Option<Name>, goal: u32, fields: &[u32], explicit: bool) -> R<()> {
        if !self.info.enabled {
            return Ok(());
        }
        if let Some(d) = decl {
            // `getAltNameStx`.
            let head = lhs.arg(1);
            let name_stx = if head.kind() == self.k.hole { head } else { head.arg(1) };
            let c = self.m.find(d).expect("an alternative's constructor");
            let lparams = c.lparams.clone();
            let us: Vec<_> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let e = self.m.st().cnst(d, &us);
            self.add_term_info(&name_stx, e, None, None, super::info_tree::Elaborator::Anonymous, false);
        }
        let saved = self.m.lctx();
        let r = self.with_save_info_context(|me| {
            me.enter_goal(goal);
            let vars = lhs.arg(2).args().to_vec();
            let mut i = 0;
            for &f in fields {
                if explicit || me.m.fdecl(f).bi == BI::Default {
                    if let Some(v) = vars.get(i) {
                        let x = me.m.st().fvar(f);
                        me.add_local_var_info(v, x);
                        i += 1;
                    }
                }
            }
            Ok(())
        });
        self.m.set_lctx(saved);
        r
    }

    /// An alternative's goal with its fields introduced, the equations unified, the generalized
    /// variables reintroduced and the targets cleared; `None` when unreachable.
    /// First the goal the fields are introduced in, and the fields.
    fn alt_goal(&mut self, alt: &Alt, vars: &[Name], explicit: bool, num_eqs: usize, generalized: usize, to_clear: &[u32]) -> R<((u32, Vec<u32>), Option<u32>)> {
        let (fields, g) = self.intro_n(alt.goal, alt.info.num_fields, vars, !explicit, false)?;
        let introduced = (g, fields);
        let Some((g, fsub)) = self.unify_eqs(num_eqs, g, FVarSubst::default(), None)? else { return Ok((introduced, None)) };
        let mut g = g;
        if alt.info.proves_motive && generalized > 0 {
            g = self.intro_n(g, generalized, &[], false, true)?.1;
        }
        for &x in to_clear {
            let x = match fsub.get(&x).map(|&e| self.m.st_ref().get(e)) {
                Some(E::FVar(y)) => y,
                Some(_) => continue,
                None => x,
            };
            g = self.try_clear(g, x);
        }
        Ok((introduced, Some(g)))
    }

    /// Lean's `elabElimTargets`: the targets of goal `g`, where a target that is not a variable, a
    /// let variable or a named target `h : e` is generalized (`h : e = x`); the targets and the
    /// goal.
    fn elim_targets(&mut self, g: u32, stx: &Syntax) -> R<(Vec<Expr>, u32)> {
        let mut es = Vec::new();
        let mut to_gen: Vec<Option<Option<Name>>> = Vec::new();
        for t in stx.args().iter().filter(|t| t.atom_val().is_none()) {
            self.goal_type(g);
            let h = if t.arg(0).nargs() > 0 {
                // `binderIdent`: an identifier or `_`.
                let hs = t.arg(0).arg(0).arg(0);
                Some(match hs.ident_name() {
                    Some(n) => n,
                    None => {
                        let h = self.m.n("h");
                        self.inaccessible(h)
                    }
                })
            } else {
                None
            };
            let e = self.with_synthesize(|el| el.elab_term(&t.arg(1), None, true, true))?;
            let e = self.m.instantiate_mvars(e);
            let is_var = matches!(self.m.st_ref().get(e), E::FVar(x) if self.m.fdecl(x).visible_value().is_none());
            to_gen.push(if h.is_some() || !is_var { Some(h) } else { None });
            es.push(e);
        }
        if to_gen.iter().all(|a| a.is_none()) {
            return Ok((es, g));
        }
        let args: Vec<(Expr, Option<Name>, Option<Name>)> = es.iter().zip(&to_gen).filter_map(|(&e, a)| a.map(|h| (e, None, h))).collect();
        let (vars, g) = self.generalize(g, &args)?;
        let mut j = 0;
        for (e, a) in es.iter_mut().zip(&to_gen) {
            if a.is_some() {
                *e = self.m.st().fvar(vars[j]);
                j += 1;
            }
        }
        Ok((es, g))
    }

    /// `elabTermForElim`: resolve a bare identifier directly; elaborate other terms without an expected
    /// motive, abstracting their remaining expression metavariables without generalizing universes.
    fn using_elim(&mut self, stx: &Syntax) -> R<Expr> {
        let term = stx.arg(1);
        if let Some(n) = term.ident_name()
            && let Ok(cs) = self.resolve_name(n, term.pre(), &[])
            && let [(e, fields)] = cs.as_slice()
            && fields.is_empty()
        {
            return Ok(*e);
        }
        // `elabTermForElim`: without `errToSorry` and `heedElabAsElim`.
        let saved = std::mem::replace(&mut self.heed_elab_as_elim, false);
        // `synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)`: a stuck instance problem is dropped, its
        // metavariable abstracted with the others.
        let r = self.without_err_to_sorry(|me| me.with_synthesize_stuck_tc(super::Postpone::No, true, |me| me.elab_term(&term, None, true, false)));
        self.heed_elab_as_elim = saved;
        let e = self.m.instantiate_mvars(r?);
        let e = self.eta_elim(e);
        self.abstract_expr_mvars(e)
    }

    /// Lean's head-lambda `Expr.eta` before abstracting an eliminator's metavariables.
    fn eta_elim(&mut self, e: Expr) -> Expr {
        let E::Lam(n, bi, ty, body) = self.m.st_ref().get(e) else { return e };
        let body = self.eta_elim(body);
        if let E::App(f, a) = self.m.st_ref().get(body)
            && self.m.st_ref().get(a) == E::BVar(0)
            && !self.m.st_ref().has_loose_bvar(f, 0)
        {
            return self.m.st().lower_loose(f, 1, 1);
        }
        self.m.st().lam(n, bi, ty, body)
    }

    /// Lean's `getElimNameInfo` without `using`: the custom eliminator for the head constants of the
    /// targets' types (`getCustomEliminator?`), else the default one of a single target.
    fn elim_for(&mut self, g: u32, targets: &[Expr], induction: bool) -> R<Expr> {
        if self.scope_option("tactic.customEliminators").as_deref() != Some("false")
            && let Some(e) = self.custom_eliminator(targets, induction)?
        {
            return Ok(e);
        }
        if targets.len() != 1 {
            use crate::meta::msg_data::MsgData;
            let tac = if induction { "induction" } else { "cases" };
            return self.throw_msg(crate::md![
                "Missing eliminator: An eliminator must be provided when multiple induction targets are specified and no default eliminator has been registered",
                MsgData::Hint(format!("Write `using <eliminator-name>` to specify an eliminator, or register a default eliminator with the attribute `[{tac}_eliminator]`"))]);
        }
        self.default_elim(g, targets[0], induction)
    }

    /// Lean's `induction_eliminator` and `cases_eliminator` attributes (`mkCustomEliminator`): the eliminator `decl`
    /// under the head constants of the types of its explicit targets.
    pub(super) fn custom_eliminator_attr(&mut self, decl: Name, inst: &Syntax, induction: bool) -> R<()> {
        use super::instances::AttrKind;
        use crate::meta::msg_data::MsgData;
        let kind = AttrKind::of(&inst.arg(0));
        if kind != AttrKind::Global {
            return Err(super::lean_meta::unsupported("a local or scoped eliminator attribute"));
        }
        let elim = self.const_fresh(decl);
        let info = self.tac_elim_info(elim)?;
        let ty = self.m.find(decl).expect("a declaration").ty;
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(ty)?;
            let mut type_names = Vec::new();
            for (i, &p) in info.targets_pos.iter().enumerate() {
                let x = self.m.fvar_id(xs[p]);
                let mut implicit = false;
                for &q in &info.targets_pos[i + 1..] {
                    let t = self.m.infer(xs[q])?;
                    if self.depends_on(t, x) {
                        implicit = true;
                        break;
                    }
                }
                if implicit {
                    continue;
                }
                let t = self.m.infer(xs[p])?;
                match self.m.st_ref().const_name(self.m.st_ref().app_fn(t)) {
                    Some(c) => type_names.push(c),
                    None => return self.throw_msg(crate::md!["Unexpected eliminator target type", MsgData::indent_expr(t)]),
                }
            }
            Ok(type_names)
        })();
        self.m.set_lctx(saved);
        let rec = crate::record::Record::CustomEliminator { name: decl, induction, type_names: r?, scope: None };
        self.m.add_entry(&rec);
        self.effects.entries.push(rec);
        Ok(())
    }

    /// Lean's `getCustomEliminator?`: the eliminator registered for the head constants of the targets' types.
    fn custom_eliminator(&mut self, targets: &[Expr], induction: bool) -> R<Option<Expr>> {
        let mut key = Vec::with_capacity(targets.len());
        for &t in targets {
            let ty = self.m.infer(t)?;
            let ty = self.m.instantiate_mvars(ty);
            let ty = self.m.st().head_beta(ty);
            match self.m.st_ref().const_name(self.m.st_ref().app_fn(ty)) {
                Some(c) => key.push(c),
                None => {
                    key.clear();
                    break;
                }
            }
        }
        if key.is_empty() {
            return Ok(None);
        }
        let found = self.active_custom_eliminator(induction, &key)?
            .or_else(|| self.m.info().custom_eliminator(induction, key));
        Ok(found.map(|c| self.const_fresh(c)))
    }

    /// Lean's `mkConstWithFreshMVarLevels`.
    pub(super) fn const_fresh(&mut self, c: Name) -> Expr {
        let n = self.m.find(c).map_or(0, |ci| ci.lparams.len());
        let us = self.fresh_levels(n);
        self.m.st().cnst(c, &us)
    }

    /// The default eliminator: `T.rec` for `induction`, `T.casesOn` for `cases`.
    fn default_elim(&mut self, g: u32, target: Expr, induction: bool) -> R<Expr> {
        let t = self.m.infer(target)?;
        let t = self.m.whnf(t)?;
        let f = self.m.st_ref().app_fn(t);
        let ind = match self.m.st_ref().get(f) {
            E::Const(ind, _) if matches!(self.m.const_kind(ind), Some(crate::env::Kind::Induct { .. })) => {
                // `throwUnsupportedInductionType`.
                let kind = match self.m.const_kind(ind) {
                    Some(crate::env::Kind::Induct { all, .. }) if induction && all.len() != 1 => Some("mutually inductive"),
                    Some(crate::env::Kind::Induct { nnested, .. }) if induction && *nnested > 0 => Some("a nested inductive type"),
                    _ => None,
                };
                {
                    if let Some(kind) = kind {
                        use crate::meta::msg_data::MsgData;
                        return self.throw_msg(crate::md![
                            format!("The `induction` tactic does not support the type `{}` because it is {kind}", self.m.st_ref().names.display(ind)),
                            MsgData::Hint("Consider using the `cases` tactic instead".into())]);
                    }
                }
                ind
            }
            // `getInductiveValFromMajor`.
            _ => {
                use crate::meta::msg_data::MsgData;
                let tactic = if induction { "induction" } else { "cases" };
                let mut hint = format!("\n\nExplanation: the `{tactic}` tactic is for constructor-based reasoning as well as for applying custom {tactic} principles with a 'using' clause or a registered '@[{tactic}_eliminator]' theorem. The above type neither is an inductive type nor has a registered theorem.");
                if let E::Sort(l) = self.m.st_ref().get(t) {
                    if self.m.st_ref().lv.is_zero(l) {
                        hint.push_str("\n\nConsider using the 'by_cases' tactic, which does true/false reasoning for propositions.");
                    } else if matches!(self.m.st_ref().lv.get(l), crate::level::LNode::Succ(_)) {
                        hint.push_str("\n\nType universes are not inductive types, and type-constructor-based reasoning is not possible. This is a strong limitation. According to Lean's underlying theory, the only provable distinguishing feature of types is their cardinalities.");
                    }
                }
                return self.throw_tactic_ex(tactic, g, crate::md!["major premise type is not an inductive type", MsgData::indent_expr(t), hint]);
            }
        };
        let name = self.m.st().names.str(ind, if induction { "rec" } else { "casesOn" });
        Ok(self.const_fresh(name))
    }

    /// `induction x (generalizing ys)? (with alts)?` (Lean's `evalInduction`).
    pub(super) fn tac_induction(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if self.alts_expand(stx, 4) {
            return self.with_tactic_info(stx, stx.kind(), goals, |me, gs| me.tac_induction_expanded(stx, gs));
        }
        self.tac_induction_expanded(stx, goals)
    }

    /// Lean's `expandInduction?` applies: an alternative has several left-hand sides, or none of its own right-hand
    /// side.  Lean then runs the tactic again on the expanded syntax, which stands at the same place: the info
    /// tree has a node for each.
    fn alts_expand(&self, stx: &Syntax, alts_pos: usize) -> bool {
        let opt_alts = stx.arg(alts_pos);
        opt_alts.nargs() > 0 && opt_alts.arg(0).arg(2).args().iter().any(|alt| alt.arg(0).nargs() > 1 || (alt.nargs() > 1 && alt.arg(1).nargs() == 0))
    }

    fn tac_induction_expanded(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        // `focus`: the tactic sees its main goal alone.
        let initial = self.induction_initial_info(stx, 4, &vec![g]);
        self.goal_type(g);
        let (targets, g) = self.elim_targets(g, &stx.arg(1))?;
        goals[0] = g;
        self.goal_type(g);
        let info = self.elim_name_info(g, &stx.arg(2), &targets, true)?;
        let targets = self.add_implicit_targets(&info, &targets)?;
        self.induction_core(stx, 3, info, targets, initial, goals)
    }

    /// Lean's `evalInductionCore`; `at` is the place of `generalizing …` in `stx`, before the alternatives.
    fn induction_core(&mut self, stx: &Syntax, at: usize, info: ElimInfo, targets: Vec<Expr>, initial: Option<(Syntax, super::info_tree::TacticState)>, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        let elim = info.elim;
        // `checkInductionTargets`.
        let mut ids = Vec::new();
        for &t in &targets {
            use crate::meta::msg_data::MsgData;
            let E::FVar(x) = self.m.st_ref().get(t) else {
                return self.throw_msg(crate::md!["Invalid target: Index in target's type is not a variable (consider using the `cases` tactic instead)", MsgData::indent_expr(t)]);
            };
            if ids.contains(&x) {
                return self.throw_msg(crate::md!["Invalid target: Target (or one of its indices) occurs more than once", MsgData::indent_expr(t)]);
            }
            ids.push(x);
        }
        let mut user = Vec::new();
        if stx.arg(at).nargs() > 0 {
            for v in stx.arg(at).arg(1).args() {
                let Some(n) = v.ident_name() else { continue };
                let Some((x, _)) = self.resolve_local(n) else { return err("induction: unknown generalized variable") };
                user.push(self.m.fvar_id(x));
            }
        }
        let (generalized, g) = self.generalize_vars(g, &user, &targets, elim)?;
        self.goal_type(g);
        let tag = self.m.mdecl(g).user_name;
        let app = self.with_ref(&stx.arg(1), |me| me.mk_elim_app(&info, &targets, tag))?;
        self.set_motive_arg(g, &app, &ids)?;
        let opt_alts = stx.arg(at + 1);
        self.check_induction_with_no_alts("induction", &opt_alts)?;
        // `evalInductionCore` runs the alternatives in the generalized goal's context (`mvarId.withContext`), the
        // ambient one of the Lean code they run.
        let lctx = self.m.mdecl(g).lctx;
        self.m.assign(g, app.app);
        goals.remove(0);
        let alts_stx = (opt_alts.nargs() > 0).then(|| opt_alts.arg(0));
        let mut new_goals = Vec::new();
        self.with_tactic_context(lctx, |me| {
            me.eval_alts(app.alts, alts_stx.as_ref(), &stx.arg(0), 0, generalized.len(), &ids, &mut new_goals, initial)
        })?;
        new_goals.extend(app.others);
        goals.splice(0..0, new_goals);
        Ok(())
    }

    /// `cases x (with alts)?` (Lean's `evalCases`).
    pub(super) fn tac_cases(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if self.alts_expand(stx, 3) {
            return self.with_tactic_info(stx, stx.kind(), goals, |me, gs| me.tac_cases_expanded(stx, gs));
        }
        self.tac_cases_expanded(stx, goals)
    }

    fn tac_cases_expanded(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let initial = self.induction_initial_info(stx, 3, &vec![g]);
        self.goal_type(g);
        let (targets, g) = self.elim_targets(g, &stx.arg(1))?;
        goals[0] = g;
        self.goal_type(g);
        let info = self.elim_name_info(g, &stx.arg(2), &targets, false)?;
        let targets = self.add_implicit_targets(&info, &targets)?;
        self.cases_core(stx, 3, info, targets, initial, goals)
    }

    /// Lean's `evalCasesCore`; `at` is the place of the alternatives in `stx`.
    fn cases_core(&mut self, stx: &Syntax, at: usize, info: ElimInfo, targets: Vec<Expr>, initial: Option<(Syntax, super::info_tree::TacticState)>, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        let tag = self.m.mdecl(g).user_name;
        let app = self.with_ref(&stx.arg(1), |me| me.mk_elim_app(&info, &targets, tag))?;
        let ts: Vec<Expr> = info.targets_pos.iter().map(|&i| self.m.instantiate_mvars(app.args[i])).collect();
        let motive_ty = self.m.infer(app.args[info.motive_pos])?;
        let g = self.generalize_targets_eq(g, motive_ty, &ts)?;
        let (news, g) = self.intro_n(g, ts.len(), &[], false, false)?;
        self.set_motive_arg(g, &app, &news)?;
        let opt_alts = stx.arg(at);
        self.check_induction_with_no_alts("case analysis", &opt_alts)?;
        // `evalCasesCore` runs the alternatives in the context of the goal with the targets introduced.
        let lctx = self.m.mdecl(g).lctx;
        self.m.assign(g, app.app);
        goals.remove(0);
        let alts_stx = (opt_alts.nargs() > 0).then(|| opt_alts.arg(0));
        // `focus`: the alternatives leave their goals in front of the others.
        let mut new_goals = Vec::new();
        self.with_tactic_context(lctx, |me| me.eval_alts(app.alts, alts_stx.as_ref(), &stx.arg(0), ts.len(), 0, &news, &mut new_goals, initial))?;
        goals.splice(0..0, new_goals);
        Ok(())
    }

    /// Lean's `evalFunInduction` and `evalFunCases`: by the functional induction or cases principle of the function
    /// called.
    pub(super) fn tac_fun_induction(&mut self, stx: &Syntax, cases: bool, goals: &mut Goals) -> R<()> {
        let alts_pos = if cases { 2 } else { 3 };
        if self.alts_expand(stx, alts_pos) {
            return self.with_tactic_info(stx, stx.kind(), goals, |me, gs| me.fun_induction_expanded(stx, cases, alts_pos, gs));
        }
        self.fun_induction_expanded(stx, cases, alts_pos, goals)
    }

    fn fun_induction_expanded(&mut self, stx: &Syntax, cases: bool, alts_pos: usize, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let initial = self.induction_initial_info(stx, alts_pos, &vec![g]);
        self.enter_goal(g);
        let target = stx.arg(1);
        let (info, targets) = self.with_ref(&target, |me| me.fun_target(g, &target, cases))?;
        // `generalizeTargets`.
        let whole: Vec<bool> = targets.iter().map(|&t| !matches!(self.m.st_ref().get(t), E::FVar(x) if self.m.fdecl(x).val.is_none())).collect();
        let mut targets = targets;
        if whole.contains(&true) {
            let args: Vec<(Expr, Option<Name>, Option<Name>)> = targets.iter().zip(&whole).filter(|t| *t.1).map(|(&e, _)| (e, None, None)).collect();
            let (vars, g) = self.generalize(g, &args)?;
            goals[0] = g;
            let mut vars = vars.into_iter();
            for (t, whole) in targets.iter_mut().zip(whole) {
                if whole && let Some(x) = vars.next() {
                    *t = self.m.st().fvar(x);
                }
            }
        }
        match cases {
            true => self.cases_core(stx, alts_pos, info, targets, initial, goals),
            false => self.induction_core(stx, alts_pos - 1, info, targets, initial, goals),
        }
    }

    /// `getFunIndInfo?`.
    fn fun_ind_info(&mut self, f: Name, cases: bool) -> R<super::predef::fun_ind::FunIndInfo> {
        let unfolding = !self.scope.options.iter().any(|(k, v)| *k == *"tactic.fun_induction.unfolding" && *v == *"false");
        let base = if cases { "fun_cases" } else { "induct" };
        let principle = self.fun_ind_name(f, base, unfolding);
        let is_def = matches!(self.m.const_kind(f), Some(crate::env::Kind::Def { .. }));
        if is_def {
            if self.caught(|me| me.realize_reserved(principle))?.is_some()
                && let Some(info) = self.fun_ind_infos.get(&principle)
            {
                return Ok(info.clone());
            }
            if let Some((fun_name, level_mask, params)) = self.m.info().fun_inds.get(&principle).cloned() {
                let kind = |p: &String| ["param", "target"].into_iter().find(|k| k == p).unwrap_or("dropped");
                let params = params.iter().map(kind).collect();
                return Ok(super::predef::fun_ind::FunIndInfo { fun_name, induct_name: principle, level_mask, params });
            }
            if self.m.find(principle).is_some() {
                return Err(super::lean_meta::unsupported("a functional induction principle whose description is not given"));
            }
        }
        err("No functional induction theorem for the function, or it is mutually recursive")
    }

    /// `elabFunTarget`: the principle at its parameters, and the arguments it is about.
    fn fun_target(&mut self, g: u32, stx: &Syntax, cases: bool) -> R<(ElimInfo, Vec<Expr>)> {
        let call = if stx.is_ident() {
            let f = self.realize_global_const_no_overload_with_info(stx)?;
            let info = self.fun_ind_info(f, cases)?;
            let calls = self.collect_fun_calls(g, &info)?;
            match calls[..] {
                [] => return err("Could not find suitable call of the function in the goal"),
                [one] => one,
                _ => return err("Found more than one suitable call of the function in the goal. Please include the desired arguments."),
            }
        } else {
            self.elab_term(stx, None, true, true)?
        };
        let (f, args) = self.m.st_ref().app_args(call);
        let E::Const(f, us) = self.m.st_ref().get(f) else { return err("Expected application headed by a function constant") };
        let info = self.fun_ind_info(f, cases)?;
        if args.len() != info.params.len() {
            return err("Expected fully applied application of the function");
        }
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let us: Vec<_> = us.into_iter().zip(&info.level_mask).filter(|u| *u.1).map(|u| u.0).collect();
        let of = |kind: &str| -> Vec<Expr> { args.iter().zip(&info.params).filter(|a| *a.1 == kind).map(|a| *a.0).collect() };
        let (params, targets) = (of("param"), of("target"));
        let elim = self.m.st().cnst(info.induct_name, &us);
        let elim = self.m.st().apps(elim, &params);
        let elim = self.tac_elim_info(elim)?;
        if targets.len() != elim.targets_pos.len() {
            return err("the functional induction principle takes another number of targets");
        }
        Ok((elim, targets))
    }

    /// `FunInd.collect`: the calls of the function in the goal whose targets are variables, one for each choice of
    /// the arguments that matter.
    fn collect_fun_calls(&mut self, g: u32, info: &super::predef::fun_ind::FunIndInfo) -> R<Vec<Expr>> {
        let mut places = Vec::new();
        for x in self.m.ctx_fvars(self.m.lctx()) {
            if self.aux_rec_name(x).is_some() {
                continue;
            }
            let d = self.m.fdecl(x);
            places.push(d.val.unwrap_or(d.ty));
        }
        places.push(self.goal_type(g));
        let (mut found, mut keys, mut seen) = (Vec::new(), Vec::new(), rustc_hash::FxHashSet::default());
        for e in places {
            let e = self.m.instantiate_mvars(e);
            let mut stack = vec![e];
            while let Some(e) = stack.pop() {
                if !seen.insert(e) {
                    continue;
                }
                match self.m.st_ref().get(e) {
                    E::Pi(_, _, d, b) | E::Lam(_, _, d, b) => stack.extend([b, d]),
                    E::MData(_, b) | E::Proj(_, _, b) => stack.push(b),
                    E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                    E::App(..) => {
                        let (f, args) = self.m.st_ref().app_args(e);
                        match self.m.st_ref().get(f) {
                            E::Const(c, _) => {
                                if c == info.fun_name && self.m.st_ref().ex.lbr(e) == 0 && args.len() == info.params.len() {
                                    let variables = args.iter().zip(&info.params).all(|(&a, kind)| *kind != "target" || matches!(self.m.st_ref().get(a), E::FVar(_)));
                                    let key: Vec<Expr> = args.iter().zip(&info.params).filter(|a| *a.1 != "dropped").map(|a| *a.0).collect();
                                    if variables && !keys.contains(&key) {
                                        keys.push(key);
                                        found.push(e);
                                    }
                                }
                            }
                            _ => stack.push(f),
                        }
                        stack.extend(args.iter().rev());
                    }
                    _ => {}
                }
            }
        }
        Ok(found)
    }

    /// Lean's `getElimNameInfo`: the eliminator of `using`, elaborated at its term, or the default one of the
    /// targets.
    fn elim_name_info(&mut self, g: u32, using: &Syntax, targets: &[Expr], induction: bool) -> R<ElimInfo> {
        if using.nargs() == 0 {
            let elim = self.elim_for(g, targets, induction)?;
            return self.tac_elim_info(elim);
        }
        let term = using.arg(1);
        let elim = self.with_ref(&term, |me| me.using_elim(using))?;
        self.with_ref(&term, |me| me.tac_elim_info(elim))
    }

    /// Mathlib's `ElimApp.evalNames`: the goals of the alternatives, their fields introduced under the names given.
    fn eval_names(&mut self, alts: &[Alt], with: &Syntax, num_eqs: usize, generalized: usize, to_clear: &[u32]) -> R<Goals> {
        let underscore = self.m.n("_");
        let mut names = with.arg(1).args().iter().map(|b| b.arg(0).ident_name().unwrap_or(underscore)).collect::<Vec<_>>().into_iter();
        let mut out = Vec::new();
        for alt in alts {
            let n = alt.info.num_fields;
            let mut mine: Vec<Name> = names.by_ref().take(n).collect();
            mine.resize(n, underscore);
            let (_, g) = self.intro_n(alt.goal, n, &mine, false, false)?;
            let Some((g, _)) = self.unify_eqs(num_eqs, g, FVarSubst::default(), None)? else { continue };
            let (_, mut g) = self.intro_n(g, generalized, &[], false, true)?;
            for &x in to_clear {
                g = self.try_clear(g, x);
            }
            out.push(g);
        }
        Ok(out)
    }

    /// Mathlib's `induction' x using r with a … generalizing b …` (`Mathlib/Tactic/Cases.lean`).
    pub(super) fn tac_induction_names(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        let (targets, g) = self.elim_targets(g, &stx.arg(1))?;
        goals[0] = g;
        self.goal_type(g);
        let info = self.elim_name_info(g, &stx.arg(2), &targets, true)?;
        let targets = self.add_implicit_targets(&info, &targets)?;
        let mut ids = Vec::new();
        for &t in &targets {
            let E::FVar(x) = self.m.st_ref().get(t) else { return err("Invalid target: Index in target's type is not a variable") };
            if ids.contains(&x) {
                return err("Invalid target: Target (or one of its indices) occurs more than once");
            }
            ids.push(x);
        }
        let mut user = Vec::new();
        for v in stx.arg(4).arg(1).args() {
            let Some((x, _)) = v.ident_name().and_then(|n| self.resolve_local(n)) else { return err("induction: unknown generalized variable") };
            user.push(self.m.fvar_id(x));
        }
        let trivial = self.m.n("True");
        let trivial = self.m.st().cnst(trivial, &[]);
        let (generalized, g) = self.generalize_vars(g, &user, &targets, trivial)?;
        self.goal_type(g);
        let tag = self.m.mdecl(g).user_name;
        let app = self.with_ref(&stx.arg(1), |me| me.mk_elim_app(&info, &targets, tag))?;
        self.set_motive_arg(g, &app, &ids)?;
        self.m.assign(g, app.app);
        let mut new = self.eval_names(&app.alts, &stx.arg(3), 0, generalized.len(), &ids)?;
        new.extend(app.others);
        goals.splice(0..1, new);
        Ok(())
    }

    /// Mathlib's `cases' x using r with a …`.
    pub(super) fn tac_cases_names(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        let (targets, g) = self.elim_targets(g, &stx.arg(1))?;
        goals[0] = g;
        self.goal_type(g);
        let info = self.elim_name_info(g, &stx.arg(2), &targets, false)?;
        let targets = self.add_implicit_targets(&info, &targets)?;
        let tag = self.m.mdecl(g).user_name;
        let app = self.with_ref(&stx.arg(1), |me| me.mk_elim_app(&info, &targets, tag))?;
        let ts: Vec<Expr> = info.targets_pos.iter().map(|&i| self.m.instantiate_mvars(app.args[i])).collect();
        let motive_ty = self.m.infer(app.args[info.motive_pos])?;
        let g = self.generalize_targets_eq(g, motive_ty, &ts)?;
        let (news, g) = self.intro_n(g, ts.len(), &[], false, false)?;
        self.set_motive_arg(g, &app, &news)?;
        self.m.assign(g, app.app);
        let new = self.eval_names(&app.alts, &stx.arg(3), ts.len(), 0, &news)?;
        goals.splice(0..1, new);
        Ok(())
    }

    /// Lean's `checkForInductionWithNoAlts`: `with n` as a Natural Numbers Game proof writes it, where `n` parses as
    /// an unknown tactic.
    fn check_induction_with_no_alts(&mut self, tactic_kind: &str, opt_alts: &Syntax) -> R<()> {
        let [alts] = opt_alts.args() else { return Ok(()) };
        let [with, tacs] = alts.args() else { return Ok(()) };
        if alts.kind() != self.m.n("Lean.Parser.Tactic.inductionAlts") || with.atom_val() != Some("with") || tacs.kind() != self.k.null {
            return Ok(());
        }
        let [unknown] = tacs.args() else { return Ok(()) };
        let [var, missing] = unknown.args() else { return Ok(()) };
        if unknown.kind() != self.m.n("Lean.Parser.Tactic.unknown") || !missing.is_missing() {
            return Ok(());
        }
        use crate::meta::msg_data::MsgData;
        let msg = crate::md![
            format!("Invalid syntax for {tactic_kind} tactic: The `with` keyword must be followed by a tactic or by an alternative (e.g. `| zero =>`), but here it is followed by the identifier `"),
            MsgData::Syntax(var.clone()), "`."];
        self.with_ref(opt_alts, |me| me.throw_named("lean.inductionWithNoAlts", msg))
    }
}

/// Lean's `MessageData.orList`: `a`, `a or b`, `a, b, or c`.
fn or_list(xs: &[String]) -> String {
    match xs {
        [] => "– none –".into(),
        [a] => a.clone(),
        [a, b] => format!("{a} or {b}"),
        [init @ .., last] => format!("{}, or {last}", init.join(", ")),
    }
}
