//! Lean's equation lemmas (`Meta/Eqns`, `Elab/PreDefinition/Eqns`): `f.eq_def : ∀ xs, f xs = body` and
//! `f.eq_1`, `f.eq_2`, …, realized on demand for definitions of earlier declarations with Lean's statements.
use super::super::Elab;
use crate::core::Core;
use crate::env::{Const, Block, Kind};
use crate::expr::{E, Expr};
use crate::meta::msg_data::MsgData;
use crate::meta::{R, Transparency, err};
use crate::name::Name;

/// Reducibility when each definition enabled realizations. Imported declarations share the
/// import environment. Consecutive declarations with the same view share its persistent roots.
#[derive(Clone, Default)]
pub(in crate::elab) struct EquationViews {
    views: Vec<crate::info::Reducibility>,
    definitions: rustc_hash::FxHashMap<Name, usize>,
}

impl EquationViews {
    pub(in crate::elab) fn new_file(&mut self, red: &crate::info::Reducibility) {
        self.views.clear();
        self.definitions.clear();
        self.views.push(red.clone());
    }

    pub(in crate::elab) fn enable(&mut self, name: Name, red: &crate::info::Reducibility) {
        if self.definitions.contains_key(&name) { return; }
        if self.views.last().is_none_or(|v| !v.same_view(red)) {
            self.views.push(red.clone());
        }
        self.definitions.insert(name, self.views.len() - 1);
    }
}

impl<C: Core> Elab<C> {
    /// Equation proofs and attributes use the reducibility saved by `enableRealizationsForConst`.
    /// Nested realizations publish into the current environment: the reducibility of the auxiliary declarations they
    /// made (a splitter's sparse `casesOn`), still registered when `f` ends, carries over to the outer view. The caches
    /// track the reducibility version.
    fn in_equation_view<T>(&mut self, owner: Name, f: impl FnOnce(&mut Self) -> T) -> T {
        let view = self.equation_views.definitions.get(&owner).copied().or_else(|| {
            self.m.module_of(owner).filter(|&m| m != self.module).map(|_| 0)
        }).and_then(|i| self.equation_views.views.get(i));
        if let Some(red) = view.filter(|red| !red.same_view(&self.m.info().red)) {
            let mark = self.aux_restore.len();
            let saved_xcache = self.m.stash_xcache();
            let outer = std::mem::replace(&mut self.m.info_mut().red, red.clone());
            let result = f(self);
            let made: Vec<(Name, crate::info::Red)> = self.aux_restore.get(mark..).unwrap_or_default().iter()
                .filter(|r| r.suspended.is_none())
                .filter_map(|r| match r.restore {
                    crate::elab::decl::AuxRestore::Red(n, _) => self.m.info().red.get(&n).map(|&v| (n, v)),
                    _ => None,
                })
                .collect();
            self.m.info_mut().red = outer;
            self.m.restore_xcache(saved_xcache);
            for (n, v) in made {
                let red_before = self.m.info().red.version();
                self.m.info_mut().red.insert(n, v);
                self.m.note_aux_reducibility(n, red_before);
            }
            result
        } else {
            f(self)
        }
    }

    fn infer_eqn_defeq_attr(&mut self, owner: Name, name: Name, ty: Expr, value: Expr, validated_rfl: bool) -> R<()> {
        self.in_equation_view(owner, |me| me.infer_defeq_attr_ext(name, ty, value, validated_rfl))
    }

    /// Equation statement and proof construction run in their own realization branch. Nested reserved helpers use that
    /// branch, while the equation itself retains the caller's export context.
    /// Lean 4.36 `realizeValue declName key (realizeEqnTypes key)`: computes equation statements in an isolated
    /// non-exporting environment under `c`'s equation options and discards environment mutations (e.g. `congr_simp`).
    fn realize_eqn_types(&mut self, c: Name) -> R<Vec<Expr>> {
        let saved_branch = std::mem::take(&mut self.branch_realized);
        let (types, _) = self.with_fresh_aux_name_base(Name::ANON, |me| {
            me.without_modifying_env(|me| me.with_equation_options(c, |me| {
                let view = me.m.enter_view(false);
                let r = me.without_tactic_hygiene(|me| me.eqn_realization_value(|me| me.eqn_statements_core(c)));
                me.m.leave_view(view);
                r
            }))
        });
        self.branch_realized = saved_branch;
        types
    }

    fn eqn_realization_value<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = std::mem::replace(&mut self.async_branch, true);
        let r = f(self);
        self.async_branch = saved;
        r
    }

    /// Lean's `shouldGenerateEqnThms`: a definition, not a matcher, whose type is not a proposition.
    fn should_generate_eqn_thms(&mut self, c: Name) -> R<bool> {
        let Some(k) = self.m.find(c) else { return Ok(false) };
        let ty = k.ty;
        Ok(matches!(k.kind, Kind::Def { .. }) && !self.m.info().matchers.contains_key(&c) && !self.m.is_prop(ty)?)
    }

    /// Whether `c` is defined by recursion (Lean's `isRecursiveDefinition`).
    pub(in crate::elab) fn is_recursive_definition(&self, c: Name) -> bool {
        self.m.info().recursive.contains(&c)
    }

    /// Lean's `mkEqLikeNameFor`: `c.suffix`, private to the current module unless `c`'s body is public.
    pub(in crate::elab) fn eq_like_name(&mut self, c: Name, suffix: &str) -> Name {
        let n = self.m.st().names.str(c, suffix);
        if self.has_exposed_body(c) { n } else { self.mk_private_name(n) }
    }

    /// Lean's `hasExposedBody`: outside the module system, any definition; in a module file, a definition whose
    /// body is public. Pending auxiliaries carry the export visibility assigned when they were added.
    pub(in super::super) fn has_exposed_body(&self, c: Name) -> bool {
        if !self.module_file {
            return true;
        }
        // After addDecl, attributes may run in a public scope even when importers
        // see the definition as an axiom. Use the export recorded on the constant.
        if c == self.decl_name && !(self.in_file && self.m.env_get(c).is_some()) {
            return self.exporting();
        }
        if let Some(d) = self.aux_decls.iter().rev().find(|d| d.name == c) {
            return d.exported == crate::modules::Exported::AsIs;
        }
        self.m.has_exposed_body(c)
    }

    /// Lean's `getUnfoldEqnFor?`: `c.eq_def`, realized when missing; for a non-recursive definition only when
    /// `non_rec`.
    pub fn unfold_eqn_for(&mut self, c: Name, non_rec: bool) -> R<Option<Name>> {
        let name = self.eq_like_name(c, "eq_def");
        let realizes = self.realizes(name);
        let replay = realizes && self.m.find(name).is_some();
        let start = self.realization_start();
        let info_enabled = std::mem::replace(&mut self.info.enabled, false);
        let hb = self.m.enter_realization_heartbeats();
        let r = self.in_empty_lctx(|me| me.with_exporting(false, |me| {
            me.without_tactic_hygiene(|me| me.unfold_eqn_for_core(c, non_rec))
        }));
        self.m.leave_realization_heartbeats(hb);
        self.info.enabled = info_enabled;
        let r = r?;
        if realizes && r.is_some() {
            if replay {
                // A theorem realized by an earlier async proof is checked again in this proof's environment.
                // Its snapshot task reports the realization's warnings here as well.
                if let Some(made) = self.realization_of(name) {
                    for &n in made.iter() {
                        if let Some(c) = self.m.find(n).cloned() {
                            self.warn_if_realization_uses_sorry(&c)?;
                        }
                        self.note_realized(n);
                        self.replayed.push(n);
                    }
                }
                self.note_realized(name);
                self.aux_name_idx += 1;
            } else {
                self.commit_realization_aux(&start)?;
                self.realized_on_branch(name, start);
            }
        } else if !realizes {
            self.note_replay(name);
        }
        Ok(r)
    }

    /// Each equation proof starts in its owner's realization environment. An unfolding lemma realized on
    /// demand by the caller is available through the memo, and its snapshot must be reported on this branch.
    fn unfold_eqn_for_proof(&mut self, owner: Name) -> R<Option<Name>> {
        let name = self.eq_like_name(owner, "eq_def");
        if self.memoized_realization(name).is_some() && let Some(decl) = self.m.find(name).cloned() {
            self.note_replay(name);
            self.warn_if_realization_uses_sorry(&decl)?;
            Ok(Some(name))
        } else {
            self.unfold_eqn_for(owner, false)
        }
    }

    /// `getConstUnfoldEqnFor?`: the constant equality whose application at each
    /// argument is the pointwise unfolding equation.
    pub(in crate::elab) fn const_unfold_eqn_for(&mut self, c: Name) -> R<Option<Name>> {
        if self.unfold_eqn_for(c, true)?.is_none() { return Ok(None); }
        let name = self.eq_like_name(c, "eq_unfold");
        if self.realizes(name) {
            self.realize_const(c, name, |me| me.with_equation_options(c, |me| {
                let pointwise = me.unfold_eqn_for(c, true)?.expect("unfolding equation in its realization context");
                let info = me.m.find(pointwise).cloned().ok_or_else(|| crate::meta::Ex::error("missing unfolding equation"))?;
                let (ty, value) = me.in_empty_lctx(|me| me.with_new_mctx_depth(|me| {
                    let (xs, eq) = me.m.forall_telescope(info.ty);
                    let unexpected = |me: &mut Self| me.throw_msg::<(Expr, Expr)>(crate::md!["Unexpected unfold theorem type ", info.ty]);
                    let st = me.m.st_ref();
                    let (eq_head, eq_args) = st.app_args(eq);
                    if !st.is_const_of(eq_head, me.m.k().eq) || eq_args.len() != 3 {
                        return unexpected(me);
                    }
                    let (f, args) = st.app_args(eq_args[1]);
                    let rhs = eq_args[2];
                    if st.const_name(f) != Some(c) || args.as_slice() != xs.as_slice() {
                        return unexpected(me);
                    }
                    let rhs = me.m.mk_lambda(&xs, rhs)?;
                    let ty = me.mk_eq(f, rhs)?;
                    let value = if me.try_urefl(f, rhs) {
                        me.mk_eq_refl(f)?
                    } else {
                        let us = info.lparams.iter().map(|&n| me.m.st().lv.param(n)).collect::<Vec<_>>();
                        let theorem = me.m.st().cnst(pointwise, &us);
                        let mut proof = me.m.st().apps(theorem, &xs);
                        for &x in xs.iter().rev() {
                            let lam = me.m.mk_lambda(&[x], proof)?;
                            proof = me.mk_app_m("funext", &[lam])?;
                        }
                        proof
                    };
                    Ok((ty, value))
                }))?;
                me.add_realized_const(c, Const { name, lparams: info.lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })?;
                me.infer_eqn_defeq_attr(c, name, ty, value, false)?;
                Ok(())
            }))?;
        }
        Ok(Some(name))
    }

    /// `f` in the empty local context (`withLCtx {} {}`), as the equation lemmas are made whatever goal asks for
    /// them.
    pub(in crate::elab) fn in_empty_lctx<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.m.lctx();
        self.m.set_lctx(crate::meta::Ctx::default());
        let r = f(self);
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `realizeConst` of `n`, begun at `start`, done: memoized, on the branch, and the caller's generator moves
    /// past a child (`wrapAsyncAsSnapshot`).
    pub(in crate::elab) fn realized_on_branch(&mut self, n: Name, start: crate::elab::RealizationStart) {
        self.memoize_realization(n, start);
        let made = self.realized_by[&n].consts.clone();
        self.bind_native_realization(&made);
        self.merge_realized(n, &made);
        self.aux_name_idx += 1;
    }

    fn unfold_eqn_for_core(&mut self, c: Name, non_rec: bool) -> R<Option<Name>> {
        let name = self.eq_like_name(c, "eq_def");
        if self.m.find(name).is_some() {
            // `env.contains` sees this branch's constants: the `eq_def` of a non-recursive definition that an earlier
            // declaration's asynchronous proof realized is made again here only when asked to (`nonRec`).
            if self.contains_on_branch(name) {
                return Ok(Some(name));
            }
            if non_rec || self.is_recursive_definition(c) {
                self.replay_realization_of(name);
                return Ok(Some(name));
            }
            return Ok(None);
        }
        if !self.should_generate_eqn_thms(c)? {
            return Ok(None);
        }
        if self.is_recursive_definition(c) {
            if self.m.info().structural_rec.contains_key(&c) {
                return self.with_equation_options(c, |me| me.structural_unfold_eqn(c, name));
            }
            // `copyPrivateUnfoldTheorem`: a definition by well-founded recursion of another module that does not
            // expose its body has its eagerly proved `eq_def` private to that module; this module's aliases it.
            if let Some(module) = self.m.module_of(c) {
                let user = self.private_to_user(c);
                let user_eq = self.m.st().names.str(user, "eq_def");
                let p = self.m.k().private_prefix;
                let p = self.m.st().names.append(p, module);
                let p = self.m.st().names.num(p, 0);
                let theirs = self.m.st().names.append(p, user_eq);
                if let Some(k) = self.m.find(theirs).cloned()
                    && matches!(k.kind, Kind::Thm { .. })
                {
                    let us: Vec<crate::level::Level> = k.lparams.iter().map(|&l| self.m.st().lv.param(l)).collect();
                    let value = self.m.st().cnst(theirs, &us);
                    self.add_realized_const(c, Const { name, lparams: k.lparams, ty: k.ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })?;
                    return Ok(Some(name));
                }
            }
            // `PartialFixpoint.getUnfoldFor?`; well-founded recursion proves `c.eq_def` eagerly.
            return Ok(self.pf_unfold_eq(c, name)?.then_some(name));
        }
        if !non_rec {
            return Ok(None);
        }
        self.with_equation_options(c, |me| me.simple_equation(c, name))?;
        Ok(Some(name))
    }

    /// Lean's `prependError prefix x`: an error of `f` as `prefix` followed by it, indented, at its own position.
    pub(in crate::elab) fn prepend_error<T>(&mut self, prefix: MsgData, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        match f(self) {
            // Lean's `tryCatch` lets runtime exceptions (heartbeats, `maxRecDepth`) through.
            Err(e) if e.is_runtime() => Err(e),
            Err(ex) if ex.is_error() => {
                let Ok(e) = ex.into_error() else { unreachable!("an error") };
                let reference = e.reference().cloned();
                let mut m = self.msg(MsgData::Compose(vec![prefix, MsgData::indent_d(MsgData::Captured(e))]));
                if let Some(r) = reference {
                    m.set_ref(&r);
                }
                Err(crate::meta::Ex::error(m))
            }
            r => r,
        }
    }

    fn structural_unfold_eqn(&mut self, c: Name, name: Name) -> R<Option<Name>> {
        // Structural `mkUnfoldEq` uses the registered pre-definition, including unused lets.
        let Some(info) = self.m.structural_info(c).cloned() else { return Ok(None) };
        // `mkUnfoldEq` realizes it for the block's first declaration.
        let owner = info.decl_names.first().copied().unwrap_or(c);
        let lparams = info.lparams;
        let v = self.m.st().strip_mdata(info.value);
        let (ty, rfl) = self.unfold_eq_type(c, &lparams, v, false)?;
        let proof = if self.in_file && !rfl {
            // `Structural.mkProof`, under its `prependError`.
            let prefix = crate::md!["failed to generate equational theorem for `", MsgData::ConstName(c), "`"];
            self.prepend_error(prefix, |me| {
                let proof = me.with_aux_name_base(name, |me| {
                    me.eqn_realization_value(|me| me.as_realization_of(owner, |me| me.structural_unfold_proof(c, ty)))
                })?;
                match proof {
                    Some(proof) => Ok(Some(proof)),
                    None => err("no progress at goal"),
                }
            })?
        } else {
            None
        };
        let ty = self.m.let_to_have(ty)?;
        if let Some(value) = proof {
            self.add_realized_const(owner, Const { name, lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })?;
        } else {
            self.realize_unfold_eqn(owner, name, lparams, ty, rfl)?;
        }
        Ok(Some(name))
    }

    /// Lean's `mkSimpleEqThm`: the unfolded body under its lambda telescope, proved by reflexivity.
    fn simple_equation(&mut self, c: Name, name: Name) -> R<()> {
        let k = self.m.find(c).cloned().unwrap();
        let saved = self.m.lctx();
        let terms = (|| -> R<_> {
            let v = self.m.const_value(&k).unwrap();
            let (xs, rhs) = self.lambda_telescope_clean(v);
            let us: Vec<_> = k.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let head = self.cnst(c, &us);
            let lhs = self.m.st().apps(head, &xs);
            let eq = self.mk_eq(lhs, rhs)?;
            let ty = self.m.mk_forall(&xs, eq)?;
            let ty = self.m.let_to_have(ty)?;
            let proof = self.mk_eq_refl(lhs)?;
            Ok((ty, self.m.mk_lambda(&xs, proof)?))
        })();
        self.m.set_lctx(saved);
        let (ty, proof) = terms?;
        self.publish_equation(c, name, k.lparams, ty, proof)
    }

    /// A realized unfolding equation: in a file build one `Eq.refl` proves a constant of the module.
    fn realize_unfold_eqn(&mut self, for_const: Name, name: Name, lparams: Vec<Name>, ty: Expr, rfl: bool) -> R<()> {
        if self.in_file && rfl {
            return self.add_rfl_eqn(for_const, name, lparams, ty);
        }
        self.realize_eqn(name, lparams, ty, rfl)?;
        Ok(())
    }

    /// `c.eq_def : ∀ xs, c xs = body` for the pre-definition `p` of a recursive function, realized as its statement.
    pub(super) fn realize_unfold_eq_statement(&mut self, p: &super::PreDef) -> R<()> {
        let name = self.eq_like_name(p.name, "eq_def");
        let (ty, rfl) = self.unfold_eq_type(p.name, &p.lparams, p.value, false)?;
        let ty = self.m.let_to_have(ty)?;
        self.realize_eqn(name, p.lparams.clone(), ty, rfl)?;
        Ok(())
    }

    /// Lean's `tryURefl`: `Eq.refl` proves `l = r`, with smart unfolding off.
    fn try_urefl(&mut self, l: Expr, r: Expr) -> bool {
        self.m.with_smart_unfolding(false, |m| m.with_transparency(Transparency::Default, |m| m.is_def_eq(l, r))).unwrap_or(false)
    }

    /// `∀ xs, c xs = body` for the value `fun xs => body` (with `letToHave` left out: realized statements keep
    /// `let`s), and whether `Eq.refl` proves it (Lean's `tryURefl`).
    fn unfold_eq_type(&mut self, c: Name, lparams: &[Name], value: Expr, cleanup: bool) -> R<(Expr, bool)> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = if cleanup { self.lambda_telescope_clean(value) } else { self.lambda_telescope(value) };
            let us: Vec<crate::level::Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let f = self.cnst(c, &us);
            let lhs = self.m.st().apps(f, &xs);
            let eq = self.mk_eq(lhs, body)?;
            let rfl = self.try_urefl(lhs, body);
            Ok((self.m.mk_forall(&xs, eq)?, rfl))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Add a realized equation lemma: visible for the rest of the declaration and not the gate's. It gets
    /// `@[defeq]` when Lean's `inferDefEqAttr` gives it: a `rfl` proof whose sides are definitionally equal at
    /// implicit transparency.
    fn realize_eqn(&mut self, name: Name, lparams: Vec<Name>, ty: Expr, rfl: bool) -> R<()> {
        if rfl {
            let saved = self.m.lctx();
            let (_, body) = self.m.forall_telescope(ty);
            let eq = self.match_eq(body);
            self.m.set_lctx(saved);
            let strict = match eq? {
                Some((_, l, r)) => self.m.with_transparency(Transparency::Implicit, |m| m.is_def_eq(l, r)).unwrap_or(false),
                None => false,
            };
            if strict {
                self.m.info_mut().defeq.insert(name);
            }
            self.m.info_mut().backward_defeq.insert(name);
        }
        self.add_realized(Const { name, lparams, ty, kind: Kind::Axiom, unsafe_: false });
        Ok(())
    }

    /// Lean's `mkEqns`'s `doRealize` in a file build for an equation `tryURefl` proves: the theorem
    /// `fun xs => @Eq.refl α lhs` over the equation's binders (`intros`), its unused hypotheses removed
    /// (`removeUnusedEqnHypotheses`), a constant of the module, tagged `@[defeq]` by `inferDefEqAttr`.
    fn add_rfl_eqn(&mut self, for_const: Name, name: Name, lparams: Vec<Name>, ty: Expr) -> R<()> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.m.forall_telescope(ty);
            let (f, args) = self.m.st_ref().app_args(body);
            let E::Const(_, us) = self.m.st_ref().get(f) else { return err("equation lemma statement is not an equation") };
            let (alpha, lhs) = (args[0], args[1]);
            let eq_refl = self.m.n("Eq.refl");
            let eq_refl = self.m.st().cnst_l(eq_refl, us);
            let proof = self.m.st().apps(eq_refl, &[alpha, lhs]);
            self.m.mk_lambda(&xs, proof)
        })();
        self.m.set_lctx(saved);
        let (ty, value) = self.finish_eqn_proof(ty, r?)?;
        self.publish_equation(for_const, name, lparams, ty, value)
    }

    /// Lean's `mkThmOrUnsafeDef`: a theorem, or an unsafe opaque-hinted definition when its type or value mentions
    /// an unsafe constant.
    pub(in crate::elab) fn thm_or_unsafe_def(&mut self, name: Name, lparams: Vec<Name>, ty: Expr, value: Expr) -> Const {
        let unsafe_ = self.mentions_unsafe(ty) || self.mentions_unsafe(value);
        let kind = if unsafe_ { Kind::Def { value, hints: crate::env::Hints::Opaque, partial: false, all: Block::Alone } } else { Kind::Thm { value: value.into(), all: Block::Alone } };
        Const { name, lparams, ty, kind, unsafe_ }
    }

    /// Publish the equation with the safety inferred by Lean's `mkThmOrUnsafeDef`.
    fn publish_equation(&mut self, owner: Name, name: Name, lparams: Vec<Name>, ty: Expr, value: Expr) -> R<()> {
        self.publish_equation_ext(owner, name, lparams, ty, value, false)
    }

    fn publish_equation_ext(&mut self, owner: Name, name: Name, lparams: Vec<Name>, ty: Expr, value: Expr, validated_rfl: bool) -> R<()> {
        let c = self.thm_or_unsafe_def(name, lparams, ty, value);
        self.add_realized_const(owner, c)?;
        self.infer_eqn_defeq_attr(owner, name, ty, value, validated_rfl)
    }

    /// `mkEqnProof` introduces accessible binder names. `removeUnusedEqnHypotheses` keeps the original
    /// statement when all binders are used; otherwise it rebuilds it from the proof's local context.
    fn finish_eqn_proof(&mut self, ty: Expr, value: Expr) -> R<(Expr, Expr)> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut names = Vec::new();
            let mut xs = Vec::new();
            let mut body = ty;
            let mut proof = value;
            while let E::Lam(n, bi, d, b) = self.m.st_ref().get(proof) {
                let E::Pi(_, _, _, tb) = self.m.st_ref().get(body) else { return err("equation proof has too many binders") };
                let d = self.m.st().instantiate_rev(d, &xs);
                let n = self.unused_name(n, &names);
                names.push(n);
                let x = self.m.push_local(n, d, None, bi, false);
                xs.push(x);
                body = tb;
                proof = b;
            }
            if !xs.is_empty() {
                body = self.m.st().instantiate_rev(body, &xs);
                proof = self.m.st().instantiate_rev(proof, &xs);
            }
            let mut used = self.fvars_of(body);
            used.extend(self.fvars_of(proof));
            let mut kept = Vec::new();
            for &x in xs.iter().rev() {
                let id = self.m.fvar_id(x);
                if used.contains(&id) {
                    used.extend(self.fvars_of(self.m.fdecl(id).ty));
                    kept.push(x);
                }
            }
            kept.reverse();
            let ty = if kept.len() == xs.len() { ty } else { self.m.mk_forall(&kept, body)? };
            Ok((ty, self.m.mk_lambda(&kept, proof)?))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `mkEqns` up to the statements: the unfolding equation split into one equation per case.
    pub fn eqn_statements(&mut self, c: Name) -> R<Vec<Expr>> {
        self.without_tactic_hygiene(|me| me.eqn_statements_core(c))
    }

    /// Compute the type of `c.eq_def` (Lean 4.36's `realizeEqnTypes` inside `realizeValue`) without realizing
    /// `c.eq_def` into the module environment.
    fn unfold_thm_type_only(&mut self, c: Name) -> R<Option<Expr>> {
        self.in_empty_lctx(|me| me.with_exporting(false, |me| me.without_tactic_hygiene(|me| {
            let name = me.eq_like_name(c, "eq_def");
            if let Some(k) = me.m.find(name) {
                if me.contains_on_branch(name) || me.is_recursive_definition(c) {
                    return Ok(Some(k.ty));
                }
                return Ok(None);
            }
            if !me.should_generate_eqn_thms(c)? || !me.is_recursive_definition(c) {
                return Ok(None);
            }
            if let Some(info) = me.m.structural_info(c).cloned() {
                let v = me.m.st().strip_mdata(info.value);
                let (ty, _) = me.with_equation_options(c, |me| me.unfold_eq_type(c, &info.lparams, v, false))?;
                let ty = me.m.let_to_have(ty)?;
                if me.has_sorry(ty) {
                    let c_stub = Const { name, lparams: info.lparams, ty, kind: Kind::Axiom, unsafe_: false };
                    me.warn_if_realization_uses_sorry(&c_stub)?;
                }
                return Ok(Some(ty));
            }
            if let Some(module) = me.m.module_of(c) {
                let user = me.private_to_user(c);
                let user_eq = me.m.st().names.str(user, "eq_def");
                let p = me.m.k().private_prefix;
                let p = me.m.st().names.append(p, module);
                let p = me.m.st().names.num(p, 0);
                let theirs = me.m.st().names.append(p, user_eq);
                if let Some(k) = me.m.find(theirs) && matches!(k.kind, Kind::Thm { .. }) {
                    return Ok(Some(k.ty));
                }
            }
            if let Some(info) = me.pf_eqn_info(c) {
                let idx = info.decl_names.iter().position(|&d| d == c).expect("a clique function");
                let value = me.m.st().strip_mdata(info.values[idx]);
                let saved = me.m.lctx();
                let r = (|| {
                    let (xs, body) = me.lambda_telescope(value);
                    let us: Vec<crate::level::Level> = info.lparams.iter().map(|&p| me.m.st().lv.param(p)).collect();
                    let f = me.cnst(c, &us);
                    let lhs = me.m.st().apps(f, &xs);
                    let eq = me.mk_eq(lhs, body)?;
                    let ty = me.m.mk_forall(&xs, eq)?;
                    me.m.let_to_have(ty)
                })();
                me.m.set_lctx(saved);
                let ty = r?;
                let non_rec_val = if info.fix_eq.is_none() { me.m.find(info.non_rec).and_then(|k| me.m.const_value(k)) } else { None };
                if me.has_sorry(ty) || non_rec_val.is_some_and(|v| me.has_sorry(v)) {
                    let kind = match non_rec_val {
                        Some(v) => Kind::Thm { value: v.into(), all: Block::Alone },
                        None => Kind::Axiom,
                    };
                    let c_stub = Const { name, lparams: info.lparams.clone(), ty, kind, unsafe_: false };
                    me.warn_if_realization_uses_sorry(&c_stub)?;
                }
                return Ok(Some(ty));
            }
            Ok(None)
        })))
    }

    fn eqn_statements_core(&mut self, c: Name) -> R<Vec<Expr>> {
        let target = match self.unfold_thm_type_only(c)? {
            Some(ty) => ty,
            None => {
                let k = self.m.find(c).cloned().unwrap();
                let v = self.m.const_value(&k).unwrap();
                // `unfoldThmType` constructs only the statement; `tryURefl` belongs to proof construction.
                let saved = self.m.lctx();
                let r = (|| {
                    let (xs, body) = self.lambda_telescope_clean(v);
                    let us: Vec<crate::level::Level> = k.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
                    let f = self.cnst(c, &us);
                    let lhs = self.m.st().apps(f, &xs);
                    let eq = self.mk_eq(lhs, body)?;
                    self.m.mk_forall(&xs, eq)
                })();
                self.m.set_lctx(saved);
                r?
            }
        };
        let saved = self.m.lctx();
        let types = self.with_new_mctx_depth(|me| {
            let (_, goal) = me.forall_bounded_clean(target, usize::MAX)?;
            let names = if me.is_recursive_definition(c) {
                let info = me.m.find(c).expect("the owner of the equation");
                info.all().to_vec()
            } else {
                Vec::new()
            };
            let old = me.m.transparency();
            me.m.set_transparency(Transparency::Reducible);
            let types = me.mk_eqn_types(&names, goal);
            me.m.set_transparency(old);
            types
        });
        self.m.set_lctx(saved);
        types
    }

    /// Lean's `getEqnsFor?`: `c.eq_1`, `c.eq_2`, …, the ones in the environment or realized.
    pub fn eqns_for(&mut self, c: Name) -> R<Option<Vec<Name>>> {
        let r = self.in_empty_lctx(|me| me.with_eqn_options(c, |me| me.eqns_for_core(c)))?;
        if let Some(eqs) = &r {
            self.register_eqn_thms(c, eqs);
        }
        Ok(r)
    }

    fn eqns_for_core(&mut self, c: Name) -> R<Option<Vec<Name>>> {
        // getEqnsFor? checks findAsync? in the caller's environment. An unexposed
        // definition is an axiom there when exporting, even with an `import all`.
        // getUnfoldEqnFor?, by contrast, checks the private environment.
        if self.exporting() && !self.has_exposed_body(c) || !self.should_generate_eqn_thms(c)? {
            return Ok(None);
        }
        // `alreadyGenerated?`. Equations an earlier declaration's asynchronous proof realized are not on this branch:
        // `mkEqns` runs again, realizing the unfolding lemma and the matchers' equations here.
        let eq1 = self.eq_like_name(c, "eq_1");
        if self.m.find(eq1).is_some() {
            let mut eqs = vec![eq1];
            loop {
                let n = self.eq_like_name(c, &format!("eq_{}", eqs.len() + 1));
                if self.m.find(n).is_none() {
                    break;
                }
                eqs.push(n);
            }
            if self.realizes(eq1) {
                // A proof branch that realizes the equations again receives the first realization's diagnostics.
                // Its memo includes nested realizations such as the unfolding equation.
                let info_enabled = std::mem::replace(&mut self.info.enabled, false);
                let hb = self.m.enter_realization_heartbeats();
                let r = self.realize_eqn_types(c);
                self.m.leave_realization_heartbeats(hb);
                self.info.enabled = info_enabled;
                r?;
                for &eq in &eqs {
                    if let Some(made) = self.realization_of(eq) {
                        for &n in made.iter() {
                            if !self.branch_realized.contains(&n) && let Some(c) = self.m.find(n).cloned() {
                                self.warn_if_realization_uses_sorry(&c)?;
                            }
                            self.note_realized(n);
                            self.replayed.push(n);
                        }
                    }
                    self.note_realized(eq);
                    self.aux_name_idx += 1;
                }
            } else {
                for &eq in &eqs {
                    // Each numbered equation has its own memo, including any nested realizations.
                    if eq != eq1 && !self.held_realizations.is_empty() {
                        self.replay_realization_of(eq);
                    }
                    self.note_replay(eq);
                }
            }
            return Ok(Some(eqs));
        }
        if let Some(result) = self.registered_eqns(c) {
            return result;
        }
        self.generate_eqns(c)
    }

    /// Lean's default registered getter, run with the definition's equation options.
    pub(in crate::elab) fn generate_eqns(&mut self, c: Name) -> R<Option<Vec<Name>>> {
        let eq1 = self.eq_like_name(c, "eq_1");
        let info_enabled = std::mem::replace(&mut self.info.enabled, false);
        let hb = self.m.enter_realization_heartbeats();
        let result = self.generate_eqns_core(c, eq1);
        self.m.leave_realization_heartbeats(hb);
        self.info.enabled = info_enabled;
        result
    }

    fn finish_generated_eqn(&mut self, n: Name, start: Option<crate::elab::RealizationStart>) {
        if let Some(start) = start {
            self.realized_on_branch(n, start);
        } else {
            self.note_replay(n);
        }
    }

    fn generate_eqns_core(&mut self, c: Name, eq1: Name) -> R<Option<Vec<Name>>> {
        let Some(info) = self.m.find(c) else { return Ok(None) };
        let lparams = info.lparams.clone();
        if !self.m.opts().nonrecursive_eqns && !self.is_recursive_definition(c) {
            // `mkSimpleEqThm`'s `realizeConst`.
            let start = self.realizes(eq1).then(|| self.realization_start());
            self.check_realization_owner(c, None)?;
            let saved_branch = std::mem::take(&mut self.branch_realized);
            let mut r = self.with_equation_options(c, |me| me.simple_equation(c, eq1));
            if r.is_ok() && let Some(s) = &start
                && let Err(x) = self.commit_realization_aux(s)
            {
                r = Err(x);
            }
            self.branch_realized = saved_branch;
            r?;
            self.finish_generated_eqn(eq1, start);
            return Ok(Some(vec![eq1]));
        }
        // `mkEqns`: the statements in the caller's environment, under the options `getEqnsFor?` runs with, the
        // caller's under `withEqnOptions`; each equation's proof in its `realizeConst`, under `c`'s declaration options
        // and in the realization's environment: for a public declaration of the module its exported view, whatever
        // scope asks, where `tryURefl` does not see what the module imports privately.
        let types = self.realize_eqn_types(c)?;
        let mut names = Vec::new();
        for (i, ty) in types.into_iter().enumerate() {
            self.check_realization_owner(c, None)?;
            let n = self.eq_like_name(c, &format!("eq_{}", i + 1));
            let start = self.realizes(n).then(|| self.realization_start());
            let exporting = self.realization_exporting(c, n);
            let saved_branch = std::mem::take(&mut self.branch_realized);
            let mut r = self.with_equation_options(c, |me| me.with_exporting(exporting, |me| me.without_tactic_hygiene(|me| {
                let (value, direct_rfl) = me.eqn_realization_value(|me| {
                    me.with_aux_name_base(n, |me| {
                        me.in_equation_view(c, |me| {
                            let view = me.m.enter_view(exporting);
                            let value = me.as_realization_of(c, |me| me.with_new_mctx_depth(|me| me.mk_eqn_proof(c, ty)));
                            me.m.leave_view(view);
                            value
                        })
                    })
                })?;
                let (ty, value) = me.finish_eqn_proof(ty, value)?;
                let validated_rfl = direct_rfl && (exporting || me.m.st_ref().names.is_private(n));
                me.publish_equation_ext(c, n, lparams.clone(), ty, value, validated_rfl)
            })));
            if r.is_ok() && let Some(s) = &start
                && let Err(x) = self.commit_realization_aux(s)
            {
                r = Err(x);
            }
            self.branch_realized = saved_branch;
            r?;
            self.finish_generated_eqn(n, start);
            names.push(n);
        }
        Ok(Some(names))
    }

    /// Lean's `mkEqnProof`: introduce the binders and try reflexivity, then unfold the
    /// left side with its unfolding theorem or by delta reduction and prove the new goal.
    fn mk_eqn_proof(&mut self, owner: Name, ty: Expr) -> R<(Expr, bool)> {
        let lctx = self.m.lctx();
        let result = (|| {
            let main = self.m.new_mvar(ty, crate::meta::MKind::SyntheticOpaque);
            let g = self.intros(self.mvar_id(main))?;
            let direct_rfl = self.eqn_goal_refl(g)?;
            if !direct_rfl {
                let target = self.goal_type(g);
                let Some((_, lhs, rhs)) = self.match_eq(target)? else { return err("unfoldLHS: expected an equality") };
                let (head, args) = self.m.st_ref().app_args(lhs);
                let E::Const(c, us) = self.m.st_ref().get(head) else { return err("unfoldLHS: expected a constant on the left") };
                if c != owner { return err("unfoldLHS: unexpected left-hand side"); }
                let next = if let Some(unfold) = self.unfold_eqn_for_proof(c)? {
                    let thm = self.m.st().cnst_l(unfold, us);
                    let h = self.m.st().apps(thm, &args);
                    let ht = self.m.infer(h)?;
                    let Some((_, _, body)) = self.match_eq(ht)? else { return err("unfoldLHS: expected an unfolding equality") };
                    let new_target = self.mk_eq(body, rhs)?;
                    let next = self.new_goal_of(g, new_target);
                    let proof = self.mk_eq_trans(h, next)?;
                    self.m.assign(g, proof);
                    self.mvar_id(next)
                } else {
                    let Some(v) = self.m.instantiate_value(c, us) else { return err("deltaLHS: failed to delta reduce lhs") };
                    let body = self.m.st().beta(v, &args);
                    self.replace_equation_target(g, body, rhs)?
                };
                if let Some(failed) = self.eqn_proof_go(next, None)? {
                    return self.throw_msg(crate::md![
                        "failed to generate equational theorem for `", MsgData::ConstName(c), "`\n", MsgData::Goal(failed),
                    ]);
                }
            }
            Ok((self.m.instantiate_mvars(main), direct_rfl))
        })();
        self.m.set_lctx(lctx);
        result
    }

    /// Replace the target of an equation's proof by a definitionally equal equation.
    fn replace_equation_target(&mut self, g: u32, lhs: Expr, rhs: Expr) -> R<u32> {
        let target = self.goal_type(g);
        let t = self.mk_eq(lhs, rhs)?;
        let t = self.m.instantiate_mvars(t);
        if target == t {
            return Ok(g);
        }
        let ng = self.new_goal_of(g, t);
        // `replaceTargetDefEq` keeps an expected-type checkpoint. Equation attribute inference observes it:
        // unfolding an irreducible definition must not turn its equation into a `backward_defeq` lemma.
        let u = self.m.get_level(target)?;
        let proof = self.mk_const_app("id", &[u], &[target, ng]);
        self.m.assign(g, proof);
        Ok(self.mvar_id(ng))
    }

    /// `tryURefl`: the goal's sides definitionally equal, closed by `Eq.refl`.
    fn eqn_goal_refl(&mut self, g: u32) -> R<bool> {
        let target = self.goal_type(g);
        let Some((alpha, l, r)) = self.match_eq(target)? else { return Ok(false) };
        if !self.try_urefl(l, r) {
            return Ok(false);
        }
        let u = self.m.get_level(alpha)?;
        let p = self.mk_const_app("Eq.refl", &[u], &[alpha, l]);
        self.m.assign(g, p);
        Ok(true)
    }

    /// Solve the subgoals of Lean's `mkEqnProof.go` or `Structural.mkProof.go` in source order.
    /// The structural unfolding proof can delta-reduce recursive calls on the right.
    pub(in crate::elab) fn eqn_proof_go(&mut self, root: u32, structural: Option<Name>) -> R<Option<u32>> {
        let mut pending = vec![root];
        while let Some(g) = pending.pop() {
            if !self.m.tick() { return Err(self.m.limit_error("mkEqnProof")); }
            if self.eqn_goal_refl(g)? { continue; }
            if self.contradiction_with_gen_diseq(g, true)? { continue; }
            if structural.is_some() && let Some(next) = self.whnf_equation_goal(g)? {
                pending.push(next);
                continue;
            }
            let next = self.simp_match_target(g)?;
            if next != g { pending.push(next); continue; }
            let ite = self.m.k().ite;
            let dite = self.m.k().dite;
            let gt = self.goal_type(g);
            if self.mentions_any(gt, &[ite, dite]) {
                let next = self.simp_if_goal(g, None, true, true)?;
                if next != g { pending.push(next); continue; }
            }
            if structural.is_none() && let Some(next) = self.whnf_equation_goal(g)? {
                pending.push(next);
                continue;
            }
            let cfg = crate::elab::simp::SimpCfg { dsimp: structural.is_some(), fail_if_unchanged: false, ..Default::default() };
            let mut ctx = crate::elab::simp::SimpCtx::new(Vec::new(), cfg);
            ctx.simprocs = false;
            ctx.user_congr = false;
            for x in self.m.ctx_fvars(self.m.lctx()) {
                let ty = self.m.fdecl(x).ty;
                if self.m.is_prop(ty)? {
                    let h = self.m.st().fvar(x);
                    self.add_hyp_thm_pub(&mut ctx, h)?;
                }
            }
            let saved = self.m.save();
            let Some(next) = self.simp_target(&mut ctx, g)? else { continue };
            if self.m.mdecl(next).ty != self.m.mdecl(g).ty {
                pending.push(next);
                continue;
            }
            self.m.restore(saved);
            let target = self.goal_type(g);
            let eq = self.match_eq(target)?;
            if let Some(owner) = structural && let Some((_, lhs, rhs)) = eq {
                let rhs = self.m.st().strip_mdata(rhs);
                let (head, args) = self.m.st_ref().app_args(rhs);
                if let E::Const(c, levels) = self.m.st_ref().get(head)
                    && c == owner
                    && let Some(value) = self.m.instantiate_value(c, levels)
                {
                    let body = self.m.st().beta(value, &args);
                    let next = self.replace_equation_target(g, lhs, body)?;
                    if next != g {
                        pending.push(next);
                        continue;
                    }
                }
            }
            if let Some(x) = eq.and_then(|(_, lhs, _)| self.stuck_rec_major(lhs)) {
                let saved = self.save_elab();
                match self.meta_cases(g, x, &[], false, None) {
                    Ok(gs) => {
                        pending.extend(gs.into_iter().rev().map(|s| s.g));
                        continue;
                    }
                    Err(_) => self.restore_elab(&saved),
                }
            }
            if let Some(gs) = self.split_target_with(g, true)? {
                pending.extend(gs.into_iter().rev());
            } else {
                return Ok(Some(g));
            }
        }
        Ok(None)
    }

    fn whnf_equation_goal(&mut self, g: u32) -> R<Option<u32>> {
        let target = self.goal_type(g);
        let Some((_, lhs, rhs)) = self.match_eq(target)? else { return Ok(None) };
        let reduced = self.whnf_equation_lhs(lhs)?;
        if reduced == lhs {
            return Ok(None);
        }
        self.replace_equation_target(g, reduced, rhs).map(Some)
    }

    /// `Eqns.whnfAux` also reduces the argument of a projection at the head of an application.
    fn whnf_equation_lhs(&mut self, e: Expr) -> R<Expr> {
        let mut e = self.m.whnf_r(e)?;
        let mut projections = Vec::new();
        loop {
            let (head, args) = self.m.st_ref().app_args(e);
            let E::Proj(name, index, body) = self.m.st_ref().get(head) else { break };
            projections.push((name, index, args));
            e = self.m.whnf_r(body)?;
        }
        for (name, index, args) in projections.into_iter().rev() {
            let proj = self.m.st().mk(E::Proj(name, index, e));
            e = self.m.st().apps(proj, &args);
        }
        Ok(e)
    }

}

#[cfg(test)]
mod equation_finalizer_tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::expr::BI;
    use crate::meta::Meta;

    fn statement(unused: bool) -> (Elab<Meta>, Expr, Expr) {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::from_consts(vec![]), Default::default()));
        let base = e.m.n("x");
        let pn = e.inaccessible(base);
        let hn = e.inaccessible(base);
        let prop = e.m.st.prop();
        let p = e.m.push_local(pn, prop, None, BI::Default, false);
        let h = e.m.push_local(hn, p, None, BI::Default, false);
        let mut xs = vec![p, h];
        if unused {
            let name = e.m.n("unused");
            xs.push(e.m.push_local(name, p, None, BI::Default, false));
        }
        let ty = e.m.mk_forall(&xs, p).unwrap();
        let value = e.m.mk_lambda(&xs, h).unwrap();
        (e, ty, value)
    }

    #[test]
    fn equation_finalizer_preserves_statement_names_without_unused_hypotheses() {
        let (mut e, ty, value) = statement(false);
        let (result, value) = e.finish_eqn_proof(ty, value).unwrap();
        assert_eq!(result, ty);
        assert!(e.m.is_type_correct(value));
    }

    #[test]
    fn equation_finalizer_rebuilds_pruned_statement_with_accessible_names() {
        let (mut e, ty, value) = statement(true);
        let (result, value) = e.finish_eqn_proof(ty, value).unwrap();
        let E::Pi(pn, _, _, body) = e.m.st.get(result) else { panic!("proposition binder") };
        let E::Pi(hn, _, _, body) = e.m.st.get(body) else { panic!("proof binder") };
        assert_eq!(e.m.st.names.display(pn), "x");
        assert_eq!(e.m.st.names.display(hn), "x_1");
        assert!(matches!(e.m.st.get(body), E::BVar(1)));
        assert!(e.m.is_type_correct(value));
    }
}
