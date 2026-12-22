//! Binders, `fun`, `∀`, arrows, `let` and `have` (Lean's `Elab/Binders.lean`).
use crate::core::Core;
use super::Elab;
use crate::expr::{E, Expr, BI};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::{Node, Syntax};

/// One bound variable: its name, binder info and type syntax.
#[derive(Clone)]
pub struct BinderView {
    /// The syntax the binder's info is recorded at (Lean's `BinderView.ref`): its identifier or hole.
    pub stx: Syntax,
    pub id: Name,
    pub bi: BI,
    pub ty: Syntax,
    /// The tactic of a `(x : T := by tac)` binder, whose syntax the binder's elaboration declares
    /// (`expandBinderModifier`); `ty` is `T`.
    pub tactic: Option<Syntax>,
}

impl<C: Core> Elab<C> {
    fn binder_ident_name(&mut self, s: &Syntax) -> Name {
        match s.ident_name() {
            Some(n) => n,
            None => {
                // `_`: an inaccessible fresh name.
                self.macro_scoped("x")
            }
        }
    }

    pub(super) fn hole(&self) -> Syntax {
        Syntax::node(self.k.hole, vec![Syntax::atom("_")])
    }

    /// Lean's `mkHole ref`: a hole whose atom has `reference`'s position (`mkAtomFrom`).
    pub(super) fn hole_from(&self, reference: &Syntax) -> Syntax {
        Syntax::node(self.k.hole, vec![Syntax::with_info(crate::syntax::Node::Atom("_".into()), reference.synth_info())])
    }

    /// The binder views of a bracketed binder or a bare identifier/hole.
    pub fn binder_views(&mut self, b: &Syntax) -> R<Vec<BinderView>> {
        let k = b.kind();
        if b.is_ident() || k == self.k.hole {
            let id = self.binder_ident_name(b);
            return Ok(vec![BinderView { stx: b.clone(), id, bi: BI::Default, ty: self.hole_from(b), tactic: None }]);
        }
        if k == self.k.type_ascription
            && let Some(ids) = self.fun_binder_ids(&b.arg(1))
        {
            // `fun (x y : T) => …`, parsed as an ascription: a binder for each identifier (Lean's `expandFunBinders`).
            let ty = (b.arg(3).nargs() > 0).then(|| b.arg(3).arg(0));
            return Ok(ids.iter().map(|i| {
                let ty = ty.clone().unwrap_or_else(|| self.hole_from(i));
                BinderView { stx: i.clone(), id: self.binder_ident_name(i), bi: BI::Default, ty, tactic: None }
            }).collect());
        }
        if k == self.k.paren
            && let Some(ids) = self.fun_binder_ids(&b.arg(1))
        {
            // `fun (x y) => …`, not a pattern (`expand_fun_binders` decided): binders of unknown types.
            return Ok(ids.iter().map(|i| BinderView { stx: i.clone(), id: self.binder_ident_name(i), bi: BI::Default, ty: self.hole_from(i), tactic: None }).collect());
        }
        let (bi, ids, ty) = if k == self.k.explicit_binder {
            (BI::Default, b.arg(1), b.arg(2))
        } else if k == self.k.implicit_binder {
            (BI::Implicit, b.arg(1), b.arg(2))
        } else if k == self.k.strict_implicit_binder {
            (BI::StrictImplicit, b.arg(1), b.arg(2))
        } else if k == self.k.inst_binder {
            // `[x : C]` or `[C]`.
            let opt = b.arg(1);
            let id = if opt.nargs() > 0 { opt.arg(0).ident_name() } else { None };
            let (id, stx) = match id {
                Some(n) => (n, opt.arg(0)),
                None => {
                    // `expandOptIdent`'s fresh identifier, without a position.
                    let n = self.macro_scoped("inst");
                    (n, Syntax::ident(n))
                }
            };
            return Ok(vec![BinderView { stx, id, bi: BI::Inst, ty: b.arg(2), tactic: None }]);
        } else {
            return err(format!("unsupported binder {}", self.m.st().names.display(k)));
        };
        // `ty` is `null(":" T)` or empty.
        // `expandBinderType id type`: a missing type is a hole at each identifier.
        let ty = (ty.nargs() >= 2).then(|| ty.arg(1));
        let ty_of = |me: &Self, i: &Syntax| ty.clone().unwrap_or_else(|| me.hole_from(i));
        if k == self.k.explicit_binder {
            let dflt = b.arg(3);
            if dflt.nargs() > 0 {
                let d = dflt.arg(0);
                if d.kind() == self.k.binder_tactic {
                    // `(x : T := by tac)`: `autoParam T D._auto_i` once elaborated (`binder_type`).
                    let mut out = Vec::new();
                    for i in ids.args() {
                        let id = self.binder_ident_name(i);
                        out.push(BinderView { stx: i.clone(), id, bi, ty: ty_of(self, i), tactic: Some(d.arg(2)) });
                    }
                    return Ok(out);
                }
                if d.kind() == self.k.binder_default {
                    // `(x : T := v)`: an `optParam`.
                    let v = d.arg(1);
                    let opt = self.m.st().names.of("optParam");
                    let mut out = Vec::new();
                    for i in ids.args() {
                        let id = self.binder_ident_name(i);
                        let ty2 = Syntax::node(
                            self.k.app,
                            vec![Syntax::ident(opt), Syntax::node(self.k.null, vec![ty_of(self, i), v.clone()])],
                        );
                        out.push(BinderView { stx: i.clone(), id, bi, ty: ty2, tactic: None });
                    }
                    return Ok(out);
                }
            }
        }
        let mut out = Vec::new();
        for i in ids.args() {
            let id = self.binder_ident_name(i);
            out.push(BinderView { stx: i.clone(), id, bi, ty: ty_of(self, i), tactic: None });
        }
        Ok(out)
    }

    /// The type syntax of a binder view: `autoParam T D._auto_i` for a tactic default, its syntax declared the first
    /// time (`declared`) for all of the binder's views (`expandBinderModifier`'s `declareTacticSyntax`).
    pub(super) fn binder_type(&mut self, ty: &Syntax, tactic: &Option<Syntax>, declared: &mut Option<Name>) -> R<Syntax> {
        let Some(tac) = tactic else { return Ok(ty.clone()) };
        let name = match *declared {
            Some(n) => n,
            None => {
                let n = self.declare_binder_tactic(tac)?;
                *declared = Some(n);
                n
            }
        };
        let ap = self.m.k().auto_param;
        let c = self.expr_syntax_const(name);
        Ok(Syntax::node(self.k.app, vec![Syntax::ident(ap), Syntax::node(self.k.null, vec![ty.clone(), c])]))
    }

    /// Lean's `ensureAtomicBinderName`.
    fn ensure_atomic_binder_name(&mut self, v: &BinderView) -> R<()> {
        let names = &self.m.st_ref().names;
        let n = names.erase_macro_scopes(v.id);
        if names.prefix(n).is_anon() {
            return Ok(());
        }
        let msg = format!("invalid binder name `{}`, it must be atomic", names.display(n));
        self.with_ref(&v.stx, |_| err(msg))
    }

    /// Lean's `elabBinders`: `k` on the binders' variables, pushed on the local context (see `elab_binders_ex_then`).
    pub fn elab_binders_then<T>(&mut self, bs: &[Syntax], k: impl FnOnce(&mut Self, Vec<Expr>) -> R<T>) -> R<T> {
        self.elab_binders_ex_then(bs, |me, xs| k(me, xs.into_iter().map(|(_, x)| x).collect()))
    }

    /// Lean's `elabBindersEx`: `k` on the binders' variables, pushed on the local context, each with the syntax it is
    /// recorded at, under `universeConstraintsCheckpoint`.
    pub fn elab_binders_ex_then<T>(&mut self, bs: &[Syntax], k: impl FnOnce(&mut Self, Vec<(Syntax, Expr)>) -> R<T>) -> R<T> {
        self.universe_constraints_checkpoint(|me| {
            let xs = me.push_binders(bs)?;
            k(me, xs)
        })
    }

    /// `elabBindersAux`: the binders' variables, pushed on the local context, each with the syntax it is recorded at.
    fn push_binders(&mut self, bs: &[Syntax]) -> R<Vec<(Syntax, Expr)>> {
        let mut xs = Vec::new();
        for b in bs {
            let mut declared = None;
            for v in self.binder_views(b)? {
                self.ensure_atomic_binder_name(&v)?;
                let ty = self.binder_type(&v.ty, &v.tactic, &mut declared)?;
                let t = self.elab_type(&ty)?;
                self.register_level_error(t, &v.stx, crate::meta::LevelErrorSite::Binder(v.id));
                self.register_binder_error(t, &v);
                self.check_binder_annotation(v.bi, t, &ty)?;
                let x = self.m.push_binder(v.id, t, None, v.bi, false);
                self.add_local_var_info(&v.stx, x);
                xs.push((v.stx, x));
            }
        }
        Ok(xs)
    }

    /// The instance-implicit annotation checks of Lean's `elabBinderViews`.
    pub(super) fn check_binder_annotation(&mut self, bi: BI, ty: Expr, reference: &Syntax) -> R<()> {
        if bi != BI::Inst || self.scope_option("checkBinderAnnotations").as_deref() == Some("false") {
            return Ok(());
        }
        self.with_ref(reference, |me| {
            if me.m.is_class(ty)?.is_none() {
                use crate::meta::msg_data::MsgData;
                return me.throw_msg(crate::md![
                    "invalid binder annotation, type is not a class instance",
                    MsgData::indent_expr(ty),
                    MsgData::note("Use the command `set_option checkBinderAnnotations false` to disable the check"),
                ]);
            }
            me.check_local_instance_parameters(ty)
        })
    }

    /// Lean's `checkLocalInstanceParameters`: each non-instance parameter of a local instance's type occurs in what
    /// follows it, else type class resolution could not infer it.
    fn check_local_instance_parameters(&mut self, ty: Expr) -> R<()> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut ty = ty;
            loop {
                let w = self.m.whnf(ty)?;
                let E::Pi(n, bi, d, b) = self.m.st_ref().get(w) else { return Ok(()) };
                if bi != BI::Inst && !self.m.st_ref().has_loose_bvar(b, 0) {
                    return self.throw_msg(crate::md![
                        "invalid parametric local instance, parameter with type",
                        crate::meta::msg_data::MsgData::indent_expr(d),
                        "\ndoes not have forward dependencies, type class resolution cannot use this kind of local instance because it will not be able to infer a value for this parameter.",
                    ]);
                }
                let x = self.m.push_local(n, d, None, bi, false);
                ty = self.m.st().instantiate1(b, x);
            }
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `∀ binders, b`; with a type, `∀ x y : T, b` is `∀ (x : T) (y : T), b` (Lean's `expandForall` and
    /// `expandSimpleBinderWithType`).
    pub fn elab_forall(&mut self, stx: &Syntax) -> R<Expr> {
        let saved = self.m.lctx();
        let r = self.elab_binders_then(stx.arg(1).args(), |me, xs| {
            let body = me.elab_type(&stx.arg(4))?;
            me.m.mk_forall(&xs, body)
        });
        self.m.set_lctx(saved);
        r
    }

    pub fn elab_arrow(&mut self, stx: &Syntax) -> R<Expr> {
        let d = self.elab_type(&stx.arg(0))?;
        let r = self.elab_type(&stx.arg(2))?;
        let n = self.m.st().names.of("a._@._internal._hyg");
        let n = self.m.st().names.num(n, 0);
        Ok(self.m.st().pi(n, BI::Default, d, r))
    }

    pub fn elab_dep_arrow(&mut self, stx: &Syntax) -> R<Expr> {
        let saved = self.m.lctx();
        let r = self.elab_binders_then(&[stx.arg(0)], |me, xs| {
            let body = me.elab_type(&stx.arg(2))?;
            me.m.mk_forall(&xs, body)
        });
        self.m.set_lctx(saved);
        r
    }

    pub fn elab_fun(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let b = stx.arg(1);
        if b.kind() != self.k.basic_fun {
            return err("unsupported fun");
        }
        // `expandFun` handles patterns. Normalize remaining parenthesized variable binders.
        let (binders, body, _) = self.expand_fun_binders(b.arg(0).args(), &b.arg(3))?;
        self.with_fun_binders(&binders, expected, |me, xs, exp| {
            let e = me.elab_ensuring(&body, exp)?;
            me.m.mk_lambda(xs, e)
        })
    }

    /// Elaborate function binders against successive expected domains, then run the body in their telescope.
    pub(super) fn with_fun_binders(
        &mut self, binders: &[Syntax], expected: Option<Expr>,
        body: impl FnOnce(&mut Self, &[Expr], Option<Expr>) -> R<Expr>,
    ) -> R<Expr> {
        let mut views = Vec::new();
        for bd in binders {
            if bd.kind() == self.k.tuple {
                return err("unsupported fun binder pattern");
            }
            let mut vs = self.binder_views(bd)?;
            let mut declared = None;
            for v in vs.iter_mut() {
                v.ty = self.binder_type(&v.ty, &v.tactic, &mut declared)?;
                v.tactic = None;
            }
            views.append(&mut vs);
        }
        let saved = self.m.lctx();
        let r = (|| {
            let mut exp = expected;
            let mut xs = Vec::new();
            for v in views {
                self.ensure_atomic_binder_name(&v)?;
                let t = self.elab_type(&v.ty)?;
                self.register_level_error(t, &v.stx, crate::meta::LevelErrorSite::Binder(v.id));
                self.register_binder_error(t, &v);
                // Unify with the expected domain before adding the variable, so
                // that a class-typed binder becomes a local instance.
                let mut body_ty = None;
                if let Some(et) = exp {
                    // Unfold the expected type before substituting its assigned metavariables.
                    // An assignment may become a beta-redex at an application exposed by unfolding.
                    let et = self.m.whnf_forall(et)?;
                    if let E::Pi(_, _, d, b2) = self.m.st().get(et) {
                        let d = self.cleanup_annotations(d);
                        let _ = self.m.is_def_eq(t, d)?;
                        body_ty = Some(b2);
                    }
                }
                // The declaration keeps the elaborated type, as Lean's: abstracting the binder head-beta-reduces
                // that type before instantiating its metavariables, so an assigned redex domain stays a redex.
                let x = self.m.push_binder(v.id, t, None, v.bi, false);
                self.add_local_var_info(&v.stx, x);
                xs.push(x);
                exp = body_ty.map(|b2| self.m.st().instantiate1(b2, x));
            }
            body(self, &xs, exp)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `expandLetEqnsDecl`: `let f bs : T | alts` (`d`, a `letEqnsDecl`) as the `letIdDecl`
    /// `let f bs : T := fun alts`, the alternatives a `match` on explicit binders.
    pub(super) fn expand_let_eqns_decl(&mut self, d: &Syntax) -> Syntax {
        let val = self.expand_match_alts_into_match(d, &d.arg(3), true);
        let assign = Syntax::with_info(Node::Atom(":=".into()), d.synth_info());
        Syntax::node(self.k.let_id_decl, vec![d.arg(0), d.arg(1), d.arg(2), assign, val])
    }

    /// Lean's `mkLetConfig`: `init` updated by the options of the `letConfig` node `stx`.
    pub(super) fn mk_let_config(&mut self, stx: &Syntax, init: LetConfig) -> LetConfig {
        let mut cfg = init;
        if stx.kind() != self.k.let_config {
            return cfg;
        }
        for item in stx.arg(0).args() {
            if item.kind() == self.k.let_opt_eq {
                let binder = item.arg(3);
                cfg.eq = Some(if binder.is_ident() {
                    binder
                } else {
                    let h = self.m.n("h");
                    let name = self.fresh_binder_name_for_tactic(h);
                    Syntax::with_info(Node::Ident(name, vec![]), binder.synth_info())
                });
                continue;
            }
            let enabled = item.kind() == self.k.let_pos_opt;
            if !enabled && item.kind() != self.k.let_neg_opt {
                continue;
            }
            let key = item.arg(1).arg(0).kind();
            if key == self.k.let_opt_nondep {
                cfg.nondep = enabled;
            } else if key == self.k.let_opt_used_only {
                cfg.used_only = enabled;
            } else if key == self.k.let_opt_zeta {
                cfg.zeta = enabled;
            } else if key == self.k.let_opt_postpone_value {
                cfg.postpone_value = enabled;
            } else if key == self.k.let_opt_generalize {
                cfg.generalize = enabled;
            }
        }
        cfg
    }

    /// Elaborate the identifier, binders, optional type, and value of a `let_id_decl` in the current local context.
    fn elab_let_id_decl_tv(&mut self, d: &Syntax, nondep: bool, postpone_value: bool) -> R<(Name, Syntax, Expr, Expr, Vec<Syntax>, Syntax)> {
        let id_stx = d.arg(0);
        // `let _ := …` gets a fresh inaccessible identifier. A missing name denotes `this` with the hygiene of the
        // declaration (`HygieneInfo.mkIdent`).
        let ident = id_stx.arg(0);
        let id = match ident.ident_name() {
            Some(n) => n,
            None if ident.kind() == self.k.hole => self.macro_scoped("x"),
            None if ident.kind() == self.k.hygiene_info && let Some(n) = ident.arg(0).ident_name() => {
                let (_, scopes) = self.split_macro_scopes(n);
                let this = self.m.n("this");
                self.review(this, scopes)
            }
            None => self.m.n("this"),
        };
        let binders: Vec<Syntax> = d.arg(1).args().to_vec();
        // `expandOptType id optType`.
        let ty_stx = if d.arg(2).nargs() > 0 { d.arg(2).arg(0).arg(1) } else { self.hole_from(&id_stx) };
        let val_stx = d.arg(4);
        let saved = self.m.lctx();
        let r = self.elab_binders_ex_then(&binders, |me, xs| {
            // A grouped binder has one syntax per variable after elaboration.
            let (binder_infos, xs): (Vec<_>, Vec<_>) = if postpone_value {
                xs.into_iter().unzip()
            } else {
                (Vec::new(), xs.into_iter().map(|(_, x)| x).collect())
            };
            let ty = me.with_synthesize_as(super::Postpone::Partial, |me| me.elab_type(&ty_stx))?;
            me.register_level_error(ty, &ty_stx, if nondep { crate::meta::LevelErrorSite::Have } else { crate::meta::LevelErrorSite::Let });
            me.register_let_type_error(ty, &ty_stx, nondep);
            if postpone_value {
                let ty = me.m.mk_forall(&xs, ty)?;
                let val = me.m.new_mvar(ty, crate::meta::MKind::Natural);
                return Ok((ty, val, binder_infos));
            }
            let original = me.m.lctx();
            let clean = me.m.cleanup_lctx_types(original, saved);
            let (body_ty, body_binders) = if clean == original {
                (ty, std::borrow::Cow::Borrowed(xs.as_slice()))
            } else {
                let ty = me.m.fvars_in_context(clean, ty);
                let binders = xs.iter().map(|&x| me.m.fvars_in_context(clean, x)).collect();
                (ty, std::borrow::Cow::Owned(binders))
            };
            me.m.set_lctx(clean);
            let val = me.elab_ensuring(&val_stx, Some(body_ty)).and_then(|val| me.m.mk_lambda(&body_binders, val));
            me.m.set_lctx(original);
            let val = val?;
            let ty = me.m.mk_forall(&xs, ty)?;
            Ok((ty, val, binder_infos))
        });
        self.m.set_lctx(saved);
        let (ty, val, binder_infos) = r?;
        Ok((id, id_stx, ty, val, binder_infos, val_stx))
    }

    /// Lean's `elabLetDeclCore`: a `let`-like declaration under the configuration `init` of its syntax kind (`have`
    /// is nondependent, `let_delayed` postpones the value, `letI` inlines it, ...) updated by its `letConfig`.
    pub fn elab_let(&mut self, stx: &Syntax, expected: Option<Expr>, init: LetConfig) -> R<Expr> {
        let (cfg, decl_idx) = if stx.arg(1).kind() == self.k.let_config {
            (self.mk_let_config(&stx.arg(1), init.clone()), 2)
        } else {
            (init.clone(), 1)
        };
        let (nondep, postpone_value) = (cfg.nondep, cfg.postpone_value);
        let decl = stx.arg(decl_idx);
        let body = stx.arg(decl_idx + 2);
        let d = decl.arg(0);
        if d.kind() == self.k.let_pat_decl {
            let pat = d.arg(0);
            // Lean's `elabLetDeclCore`: `let _ := v` is an identifier declaration; another pattern is
            // `match v with | pat => body`, with `(v : T)` when typed.
            if pat.kind() == self.k.hole {
                let id = Syntax::ident(self.macro_scoped("x"));
                let id_decl = Syntax::node(self.k.let_id_decl, vec![Syntax::node(self.k.let_id, vec![id]), d.arg(1), d.arg(2), d.arg(3), d.arg(4)]);
                let decl = Syntax::node(stx.arg(2).kind(), vec![id_decl]);
                let mut args = stx.args().to_vec();
                args[decl_idx] = decl;
                return self.elab_let(&Syntax::node(stx.kind(), args), expected, init);
            }
            if postpone_value {
                return err("`+deferValue` with patterns is not allowed");
            }
            if cfg.used_only {
                return err("`+usedOnly` with patterns is not allowed");
            }
            if cfg.zeta {
                return err("`+zeta` with patterns is not allowed");
            }
            let val = if d.arg(2).nargs() > 0 {
                let ty = Syntax::node(self.k.null, vec![d.arg(2).arg(0).arg(1)]);
                Syntax::node(self.k.type_ascription, vec![self.hygienic_lparen(), d.arg(4), Syntax::atom(":"), ty, Syntax::atom(")")])
            } else {
                d.arg(4)
            };
            let m = self.mk_match_one(val.clone(), pat, body);
            // `match h : val with | pat => body` with `(eq := h)`.
            let m = match &cfg.eq {
                Some(h) => {
                    let mut args = m.args().to_vec();
                    let name = Syntax::node(self.k.null, vec![h.clone(), Syntax::atom(":")]);
                    args[3] = Syntax::node(self.k.null, vec![Syntax::node(self.k.match_discr, vec![name, val])]);
                    Syntax::node(m.kind(), args)
                }
                None => m,
            };
            return self.elab(&m, expected);
        }
        if d.kind() == self.k.let_eqns_decl {
            let id_decl = self.expand_let_eqns_decl(&d);
            let decl = Syntax::node(decl.kind(), vec![id_decl]);
            let mut args = stx.args().to_vec();
            args[decl_idx] = decl;
            let expanded = Syntax::node(stx.kind(), args);
            return self.with_macro_expansion_info(stx, &expanded, |me| me.elab_let(&expanded, expected, init));
        }
        if d.kind() != self.k.let_id_decl {
            return err("unsupported let declaration");
        }
        if cfg.generalize {
            if postpone_value {
                return err("`+postponeValue` and `+generalize` are incompatible");
            }
            self.try_postpone_if_none_or_mvar(expected)?;
        }
        let saved = self.m.lctx();
        let (id, id_stx, ty, val, binder_infos, val_stx) = self.elab_let_id_decl_tv(&d, nondep, postpone_value)?;
        let saved_scope = self.command_scope;
        let saved_ref = self.reference.clone();
        let saved_depth = self.depth;
        let r = (|| {
            let x = self.m.push_binder(id, ty, Some(val), BI::Default, nondep);
            if id_stx.arg(0).is_ident() {
                self.add_local_var_info(&id_stx.arg(0), x);
            }
            let xid = self.m.fvar_id(x);
            let Some(h) = cfg.eq.clone() else {
                if !postpone_value && !cfg.generalize && !cfg.zeta && !self.in_pattern && !self.trace {
                    // Flatten consecutive synthetic plain `let`/`have` chains into a single `mk_let_fvars`
                    // call and a single `ensure_has_type`/`instantiate_mvars` pass (O(N) instead of O(N^2)).
                    let mut ids: Vec<u32> = vec![xid];
                    let mut cur_body = body;
                    let mut last_checked_et = expected.map(|et| self.m.instantiate_mvars(et));
                    let mut early_body: Option<Expr> = None;
                    loop {
                        let next_init = if cur_body.kind() == self.k.let_ {
                            LetConfig::default()
                        } else if cur_body.kind() == self.k.have_ {
                            LetConfig { nondep: true, ..Default::default() }
                        } else {
                            break;
                        };
                        if self.info.enabled && cur_body.head_pos_canonical().is_some() {
                            break;
                        }
                        let (next_cfg, next_decl_idx) = if cur_body.arg(1).kind() == self.k.let_config {
                            (self.mk_let_config(&cur_body.arg(1), next_init), 2)
                        } else {
                            (next_init, 1)
                        };
                        if next_cfg.postpone_value
                            || next_cfg.generalize
                            || next_cfg.zeta
                            || next_cfg.eq.is_some()
                            || next_cfg.used_only != cfg.used_only
                        {
                            break;
                        }
                        let next_d = cur_body.arg(next_decl_idx).arg(0);
                        if next_d.kind() != self.k.let_id_decl {
                            break;
                        }
                        if self.lean_meta_expand_dependency_macro(&cur_body).is_some() {
                            break;
                        }
                        if let Some(et) = expected
                            && self.m.st_ref().has_mvar(et)
                        {
                            let et_inst = self.m.instantiate_mvars(et);
                            if Some(et_inst) != last_checked_et {
                                if self.annotation(self.m.k().no_implicit_lambda, et_inst).is_none() {
                                    let et_w = self.m.whnf_forall(et_inst)?;
                                    if matches!(self.m.st_ref().get(et_w), E::Pi(_, BI::Implicit | BI::Inst, _, _)) {
                                        break;
                                    }
                                }
                                last_checked_et = Some(et_inst);
                            }
                        }
                        let step_scope = self.fresh_macro_scope();
                        self.command_scope = step_scope;
                        if cur_body.head_pos().is_some() {
                            self.replace_ref(cur_body.clone());
                        }
                        if self.check_deprecated {
                            self.check_deprecated_syntax(&cur_body)?;
                        }
                        self.record_term_macro(&cur_body)?;
                        if !self.m.tick() {
                            return Err(self.m.limit_error("elaborator"));
                        }
                        self.depth += 1;
                        let needs_save = self.may_postpone && (next_d.arg(1).nargs() > 0 || next_d.arg(2).nargs() > 0);
                        let step_saved = needs_save.then(|| self.save_elab());
                        match self.elab_let_id_decl_tv(&next_d, next_cfg.nondep, false) {
                            Ok((nid, nid_stx, nty, nval, _, _)) => {
                                let nx = self.m.push_binder(nid, nty, Some(nval), BI::Default, next_cfg.nondep);
                                if nid_stx.arg(0).is_ident() {
                                    self.add_local_var_info(&nid_stx.arg(0), nx);
                                }
                                ids.push(self.m.fvar_id(nx));
                                cur_body = cur_body.arg(next_decl_idx + 2);
                            }
                            Err(ex) if ex.is_postpone() && self.may_postpone => {
                                if let Some(s) = &step_saved {
                                    self.restore_elab(s);
                                }
                                early_body = Some(self.postpone_elab(&cur_body, expected)?);
                                break;
                            }
                            Err(ex) if (ex.is_error() || ex.is_abort_term()) && self.err_to_sorry => {
                                early_body = Some(self.exception_to_sorry(ex, expected)?);
                                break;
                            }
                            Err(ex) => return Err(ex),
                        }
                    }
                    let b = match early_body {
                        Some(b) => self.m.instantiate_mvars(b),
                        None => {
                            let b = self.elab_ensuring(&cur_body, expected)?;
                            self.m.instantiate_mvars(b)
                        }
                    };
                    return self.m.mk_let_fvars(&ids, b, cfg.used_only);
                }
                let b = self.elab_let_body(&body, expected, &cfg, x, val)?;
                if cfg.zeta {
                    // Shomei: where the body still has a metavariable to be assigned later (a postponed instance
                    // problem), Lean's term keeps the shape of the abstraction over the variable (a `let` under the
                    // metavariable's assignment), which the code below does not reproduce: declined (S2).
                    let b = self.m.instantiate_mvars(b);
                    if self.m.st_ref().ex.has_mvar(b) {
                        return Err(super::lean_meta::unsupported("`letI` or `haveI` whose body leaves a problem for later"));
                    }
                    let b = self.m.elim_mvar_deps(&[xid], b)?;
                    let b = self.m.st().abstract_fvars(b, &[xid]);
                    return Ok(self.m.st().instantiate1(b, val));
                }
                return self.m.mk_let_fvars(&[xid], b, cfg.used_only);
            };
            // `(eq := h)`: `h : x = val := rfl`, nondependent.
            let eq = self.mk_eq(x, val)?;
            let refl = self.mk_eq_refl(x)?;
            let hyp = self.m.push_binder(h.ident_name().expect("an identifier"), eq, Some(refl), BI::Default, true);
            self.add_local_var_info(&h, hyp);
            let ids = [xid, self.m.fvar_id(hyp)];
            let b = self.elab_let_body(&body, expected, &cfg, x, val)?;
            if cfg.zeta || nondep {
                let refl = self.mk_eq_refl(val)?;
                if cfg.zeta {
                    let b = self.m.instantiate_mvars(b);
                    if self.m.st_ref().ex.has_mvar(b) {
                        return Err(super::lean_meta::unsupported("`letI` or `haveI` whose body leaves a problem for later"));
                    }
                    let b = self.m.elim_mvar_deps(&ids, b)?;
                    let b = self.m.st().abstract_fvars(b, &ids);
                    return Ok(self.m.st().instantiate_rev(b, &[val, refl]));
                }
                // `(fun (x : α) (h : x = val) => b) val rfl`: the nondependent lets become lambdas.
                let f = self.m.mk_lambda(&[x, hyp], b)?;
                return Ok(self.m.st().apps(f, &[val, refl]));
            }
            self.m.mk_let_fvars(&ids, b, cfg.used_only)
        })();
        self.m.set_lctx(saved);
        self.command_scope = saved_scope;
        self.reference = saved_ref;
        self.depth = saved_depth;
        let r = r?;
        if postpone_value {
            // The value at the binders (`forallBoundedTelescope` with annotations cleaned up), then unified with the
            // value's metavariable.
            let r2 = (|| {
                let mut t = ty;
                let mut xs = Vec::new();
                for binder in &binder_infos {
                    let tw = self.m.whnf(t)?;
                    let E::Pi(n, bi, d, b) = self.m.st().get(tw) else { return err("let_delayed: binder expected") };
                    let d = self.cleanup_annotations(d);
                    let x = self.m.push_local(n, d, None, bi, false);
                    self.add_local_var_info(binder, x);
                    t = self.m.st().instantiate1(b, x);
                    xs.push(x);
                }
                let v = self.elab_ensuring(&val_stx, Some(t))?;
                let v = self.m.mk_lambda(&xs, v)?;
                if !self.m.is_def_eq(val, v)? {
                    return err("unexpected error when elaborating 'let'");
                }
                Ok(())
            })();
            self.m.set_lctx(saved);
            r2?;
        }
        Ok(r)
    }

    pub(super) fn is_fun_variable_binder(&self, bd: &Syntax) -> bool {
        let k = bd.kind();
        k == self.k.implicit_binder || k == self.k.strict_implicit_binder || k == self.k.inst_binder
            || k == self.k.explicit_binder || k == self.k.hole || bd.is_ident()
    }

    /// `fun p₁ ... pₙ => b` with anonymous-constructor patterns: binders
    /// whose values are destructured with `casesOn`.
    /// Lean's `expandFunBinders`: each binder that is not a variable binder (a pattern, or a parenthesized term
    /// that is not a sequence of fresh identifiers) becomes `(x✝ : _)`, the body then `match x✝ with | p => body`;
    /// The Boolean records whether the expanded body contains a pattern match.
    pub(super) fn expand_fun_binders(&mut self, binders: &[Syntax], body: &Syntax) -> R<(Vec<Syntax>, Syntax, bool)> {
        let mut new_binders = Vec::new();
        let mut matches: Vec<(Syntax, Name)> = Vec::new();
        let hole = |me: &Self| Syntax::node(me.k.hole, vec![Syntax::atom("_")]);
        let explicit = |me: &Self, x: Syntax, t: Syntax| {
            Syntax::node(me.k.explicit_binder, vec![
                Syntax::atom("("),
                Syntax::node(me.k.null, vec![x]),
                Syntax::node(me.k.null, vec![Syntax::atom(":"), t]),
                Syntax::node(me.k.null, vec![]),
                Syntax::atom(")"),
            ])
        };
        for bd in binders {
            let k = bd.kind();
            if self.is_fun_variable_binder(bd) {
                new_binders.push(bd.clone());
                continue;
            }
            if k == self.k.paren
                && let Some(ids) = self.fun_binder_ids(&bd.arg(1))
                && ids.iter().all(|i| !self.resolves_global(i))
            {
                for i in ids {
                    let h = hole(self);
                    new_binders.push(explicit(self, i, h));
                }
                continue;
            }
            if k == self.k.type_ascription
                && let Some(ids) = self.fun_binder_ids(&bd.arg(1))
            {
                let t = if bd.arg(3).nargs() > 0 { bd.arg(3).arg(0) } else { hole(self) };
                for i in ids {
                    new_binders.push(explicit(self, i, t.clone()));
                }
                continue;
            }
            let x = self.macro_scoped("x");
            let h = hole(self);
            new_binders.push(explicit(self, Syntax::ident(x), h));
            matches.push((bd.clone(), x));
        }
        let is_pattern = !matches.is_empty();
        let mut body = body.clone();
        for (p, x) in matches.into_iter().rev() {
            body = self.mk_match_one(Syntax::ident(x), p, body);
        }
        Ok((new_binders, body, is_pattern))
    }

    /// `elabLetDeclAux`'s `elabBody`: the body against the expected type, with `+generalize` the expected type with
    /// the value (`val`) abstracted to the declared variable `x`.
    fn elab_let_body(&mut self, body: &Syntax, expected: Option<Expr>, cfg: &LetConfig, x: Expr, val: Expr) -> R<Expr> {
        let mut expected = expected;
        if cfg.generalize {
            let no_type = "failed to elaborate with `+generalize`, expected type is not available";
            let Some(et) = expected else { return err(no_type) };
            let et = self.m.instantiate_mvars(et);
            if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(et)), E::MVar(_)) {
                return err(no_type);
            }
            let val = self.m.instantiate_mvars(val);
            let motive = self.m.kabstract(et, val, &crate::meta::kabstract::Occurrences::All)?;
            let motive = self.m.st().instantiate1(motive, x);
            // Without `nondep`, the motive is definitionally equal to the expected type.
            if cfg.nondep && !self.m.is_type_correct(motive) {
                use crate::meta::msg_data::MsgData;
                return self.throw_msg(crate::md!["failed to elaborate with `+generalize`, generalized expected type is not type correct:", MsgData::indent_expr(motive)]);
            }
            expected = Some(motive);
        }
        let b = self.elab_ensuring(body, expected)?;
        Ok(self.m.instantiate_mvars(b))
    }

    /// `match d with | p => rhs`.
    pub(super) fn mk_match_one(&mut self, d: Syntax, p: Syntax, rhs: Syntax) -> Syntax {
        let null = |me: &Self, v: Vec<Syntax>| Syntax::node(me.k.null, v);
        let discr = Syntax::node(self.k.match_discr, vec![null(self, vec![]), d]);
        let alt = Syntax::node(self.k.match_alt, vec![Syntax::atom("|"), null(self, vec![null(self, vec![p])]), Syntax::atom("=>"), rhs]);
        let alts = Syntax::node(self.k.match_alts, vec![null(self, vec![alt])]);
        Syntax::node(self.k.match_, vec![Syntax::atom("match"), null(self, vec![]), null(self, vec![]), null(self, vec![discr]), Syntax::atom("with"), alts])
    }

    /// Lean's `getFunBinderIds?`: the identifiers (or holes) of `x`, `_` or `x y z`.
    fn fun_binder_ids(&self, t: &Syntax) -> Option<Vec<Syntax>> {
        if t.is_ident() || t.kind() == self.k.hole {
            return Some(vec![t.clone()]);
        }
        if t.kind() == self.k.app {
            let mut out = vec![t.arg(0)];
            out.extend(t.arg(1).args().iter().cloned());
            if out.iter().all(|a| a.is_ident() || a.kind() == self.k.hole) {
                return Some(out);
            }
        }
        None
    }

    /// Whether an identifier resolves to a global constant (Lean's `Macro.resolveGlobalName` non-empty).
    fn resolves_global(&mut self, id: &Syntax) -> bool {
        let Some(n) = id.ident_name() else { return false };
        self.resolve_name(n, id.pre(), &[]).is_ok_and(|c| c.iter().any(|(f, _)| matches!(self.m.st_ref().get(*f), E::Const(..))))
    }

    /// `show T from e` / `show T by tac`.
    /// Lean's `elabShow`: `show T from e` is `have this : T := e; this` elaborated against the expected type, its
    /// type `T` structurally (as a `simp` or `rw` argument needs) and a coercion to the expected type applied to its
    /// body; `show T by tac` is `show T from by tac`.
    pub fn elab_show(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let from = stx.arg(2);
        let val = if from.kind() == self.k.from_term {
            from.arg(1)
        } else {
            return err("unsupported show");
        };
        let ty = self.with_synthesize_as(super::Postpone::Yes, |el| {
            let t = el.elab_type(&stx.arg(1))?;
            if let Some(x) = expected {
                el.m.is_def_eq(x, t)?;
            }
            Ok(t)
        })?;
        let null = self.k.null;
        let this = Syntax::with_info(crate::syntax::Node::Ident(self.m.n("this"), Vec::new()), stx.synth_info());
        let ty = self.expr_to_syntax(ty)?;
        let ty = Syntax::node(null, vec![Syntax::node(null, vec![Syntax::atom(":"), ty])]);
        let decl = Syntax::node(self.k.let_id_decl, vec![Syntax::node(null, vec![this.clone()]), Syntax::node(null, vec![]), ty, Syntax::atom(":="), val]);
        let have = Syntax::node(self.k.have_, vec![Syntax::atom("have"), self.empty_let_config(), Syntax::node(null, vec![decl]), Syntax::node(null, vec![]), this]);
        self.elab_term(&have, expected, true, true)
    }

    fn expr_syntax_const(&mut self, c: Name) -> Syntax {
        let e = self.m.st().cnst(c, &[]);
        self.embed_expr(e)
    }

}

/// Lean's `LetConfig`: how a `let`-like declaration is elaborated and what it becomes.
#[derive(Clone, Default)]
pub(in crate::elab) struct LetConfig {
    /// A nondependent `let` (`have`).
    pub nondep: bool,
    /// Left out when the body does not use it (`usedLetOnly`).
    pub used_only: bool,
    /// The value inlined into the body.
    pub zeta: bool,
    /// The value elaborated after the body.
    pub postpone_value: bool,
    /// The value abstracted from the expected type before the body is elaborated.
    pub generalize: bool,
    /// `(eq := h)`: a hypothesis `h : x = v` for the body.
    pub eq: Option<Syntax>,
}
