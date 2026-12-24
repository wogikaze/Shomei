//! Lean's `BuiltinDo` elements other than `for`, `match` and `try`: expressions, `let`s and reassignments, `if`,
//! `unless`, the jumps and the debugging elements.
use super::super::Elab;
use super::super::binders::LetConfig;
use super::{DoCont, DoCtx, DoK, MutVar};
use crate::core::Core;
use crate::expr::{BI, Expr};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::{Node, Syntax};
use std::sync::Arc;

/// Lean's `LetOrReassign`.
#[derive(Clone, Copy, PartialEq)]
enum LetKind {
    Let { mutable: bool, erased: bool },
    Have,
    Reassign,
}

impl<C: Core> Elab<C> {
    /// The elaborator of the `do` element `stx` (Lean's `doElemElabAttribute` entries).
    pub(super) fn elab_do_elem_core(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>, catch_postpone: bool) -> R<Expr> {
        if self.do_elem_overrides_builtin(stx.kind())? {
            return self.registered_do_elem(ctx, stx, dec, 0, true, catch_postpone);
        }
        self.elab_native_do_elem(ctx, stx, dec, 0, catch_postpone)
    }

    pub(in crate::elab) fn elab_native_do_elem(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>,
        index: usize, catch_postpone: bool,
    ) -> R<Expr> {
        let k = stx.kind();
        let kk = &self.k;
        if k == kk.do_expr {
            return self.elab_do_expr(ctx, stx, dec);
        }
        if k == kk.do_nested {
            return self.elab_do_seq(ctx, &stx.arg(1), dec, true);
        }
        if k == kk.do_let {
            let mutable = stx.arg(1).nargs() > 0;
            let cfg = self.do_let_config(&stx.arg(2), mutable, false)?;
            return self.elab_do_let_or_reassign(ctx, cfg, LetKind::Let { mutable, erased: false }, &stx.arg(3), &stx.arg(0), dec);
        }
        if k == kk.do_erased {
            let mutable = stx.arg(1).nargs() > 0;
            let id_decl = Syntax::node(self.k.let_id_decl, stx.arg(2).args().to_vec());
            let decl = Syntax::node(self.k.let_decl, vec![id_decl]);
            return self.elab_do_let_or_reassign(ctx, LetConfig::default(), LetKind::Let { mutable, erased: true }, &decl, &stx.arg(0), dec);
        }
        if k == kk.do_have {
            let cfg = self.do_let_config(&stx.arg(1), false, true)?;
            return self.elab_do_let_or_reassign(ctx, cfg, LetKind::Have, &stx.arg(2), &stx.arg(0), dec);
        }
        if k == kk.do_reassign {
            let d = stx.arg(0);
            let (d, reference) = if d.kind() == self.k.let_id_decl_no_binders {
                (Syntax::node(self.k.let_id_decl, d.args().to_vec()), d.arg(3))
            } else {
                (d.clone(), d)
            };
            let decl = Syntax::node(self.k.let_decl, vec![d]);
            return self.elab_do_let_or_reassign(ctx, LetConfig::default(), LetKind::Reassign, &decl, &reference, dec);
        }
        if k == kk.do_let_arrow {
            let cfg = self.do_let_config(&stx.arg(2), stx.arg(1).nargs() > 0, false)?;
            if cfg.nondep || cfg.used_only || cfg.zeta || cfg.eq.is_some() {
                return self.with_ref(&stx.arg(2), |_| err("configuration options are not supported with `←`"));
            }
            return self.elab_do_let_arrow(ctx, stx.arg(1).nargs() > 0, &stx.arg(3), &stx.arg(0), dec);
        }
        if k == kk.do_reassign_arrow {
            return self.elab_do_reassign_arrow(ctx, &stx.arg(0), dec);
        }
        if k == kk.do_let_else {
            return self.elab_do_let_else(ctx, stx, dec);
        }
        if k == kk.do_let_rec {
            return self.elab_do_let_rec(ctx, stx, dec);
        }
        if k == kk.do_if {
            let expanded = matches!(stx.args(), [if_kw, cond, then_kw, _, else_ifs, otherwise]
                if if_kw.atom_val() == Some("if") && then_kw.atom_val() == Some("then")
                    && cond.kind() == kk.do_if_prop && else_ifs.nargs() == 0
                    && matches!(otherwise.args(), [else_kw, _] if else_kw.atom_val() == Some("else")));
            if expanded {
                return self.elab_do_if(ctx, stx, dec);
            }
            return self.registered_do_elem(ctx, stx, dec, index + 1, true, catch_postpone);
        }
        if k == kk.do_unless {
            // `if cond then skip else body`.
            let cond = Syntax::node(self.k.do_if_prop, vec![self.null(vec![]), stx.arg(1)]);
            let token = Syntax::with_info(Node::Atom("skip".into()), stx.arg(0).1);
            let skip = Syntax::node(self.k.do_skip, vec![token]);
            let then = self.do_seq(vec![skip]);
            let els = self.null(vec![Syntax::atom("else"), stx.arg(3)]);
            let s = Syntax::node(self.k.do_if, vec![Syntax::atom("if"), cond, Syntax::atom("then"), then, self.null(vec![]), els]);
            return self.elab_do_elem(ctx, &s, dec, true);
        }
        if k == kk.do_assertion {
            return self.elab_do_assertion(ctx, stx, dec);
        }
        if k == kk.do_skip {
            let dec = self.ensure_unit_at(ctx, dec, &stx.arg(0))?;
            return self.continue_with_unit(ctx, dec);
        }
        if k == kk.do_return {
            let ret = ctx.ci.ret.clone();
            let e = if stx.arg(1).nargs() == 0 {
                let u = self.punit_unit(ctx);
                self.ensure_has_type(Some(ret.ty), u)?
            } else {
                self.elab_ensuring(&stx.arg(1).arg(0), Some(ret.ty))?
            };
            self.elab_as_syntactically_dead(ctx, dec)?;
            return (ret.k)(self, ctx, e);
        }
        if k == kk.do_break {
            let Some(b) = ctx.ci.brk.clone() else { return err("`break` must be nested inside a loop") };
            self.elab_as_syntactically_dead(ctx, dec)?;
            return b(self, ctx);
        }
        if k == kk.do_continue {
            let Some(c) = ctx.ci.cont.clone() else { return err("`continue` must be nested inside a loop") };
            self.elab_as_syntactically_dead(ctx, dec)?;
            return c(self, ctx);
        }
        if k == kk.do_for {
            return self.elab_do_for(ctx, stx, dec);
        }
        if k == kk.do_match {
            return self.elab_do_match(ctx, stx, dec);
        }
        if k == kk.do_try {
            return self.elab_do_try(ctx, stx, dec);
        }
        if k == kk.do_match_expr {
            return self.elab_do_match_expr(ctx, stx, dec);
        }
        if k == kk.do_repeat {
            return self.elab_do_repeat(ctx, stx, dec);
        }
        // `elabDoDbgTrace`, `elabDoAssert`, `elabDoDebugAssert`: the term `dbg_trace msg; body` (`assert! c; body`,
        // `debug_assert! c; body`) at the block's monad, its body the rest of the block with a unit result.
        let term_kind = if k == kk.do_dbg_trace {
            Some((kk.term_dbg_trace, "dbg_trace"))
        } else if k == kk.do_assert {
            Some((kk.term_assert, "assert!"))
        } else if k == kk.do_debug_assert {
            Some((kk.term_debug_assert, "debug_assert!"))
        } else {
            None
        };
        if let Some((tk, kw)) = term_kind {
            let mg = self.monad_app(ctx, ctx.block_ty)?;
            let dec = self.ensure_unit_at(ctx, dec, &stx.arg(0))?;
            return self.with_fixed_scope(|me| {
                let body = me.do_elab_to_syntax(ctx, move |me, ctx, _| me.continue_with_unit(ctx, dec.clone()));
                let term = Syntax::with_info(crate::syntax::Node::Node(tk, vec![Syntax::atom(kw), stx.arg(1), Syntax::atom(";"), body]), stx.synth_info());
                me.elab(&term, Some(mg))
            });
        }
        self.registered_do_elem(ctx, stx, dec, index, false, catch_postpone)
    }

    /// `elabDoExpr`: `e >>= dec`.
    fn elab_do_expr(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let term = stx.arg(0);
        if let Some(arg) = self.match_do_forward(&term) {
            return self.elab_do_forward(ctx, dec, arg);
        }
        let ma = self.monad_app(ctx, dec.ty)?;
        let e = self.elab_ensuring(&term, Some(ma))?;
        self.mk_bind_unless_pure(ctx, dec, e)
    }

    /// `mkLetConfig`, with the restrictions of `getLetConfigAndCheckMut` and `checkLetConfigInDo`.
    fn do_let_config(&mut self, stx: &Syntax, mutable: bool, nondep: bool) -> R<LetConfig> {
        if mutable && stx.arg(0).nargs() != 0 {
            return self.with_ref(stx, |_| err("configuration options are not allowed with `let mut`"));
        }
        let cfg = self.mk_let_config(stx, LetConfig { nondep, ..Default::default() });
        if cfg.postpone_value { return err("`+postponeValue` is not supported in `do` blocks"); }
        if cfg.generalize { return err("`+generalize` is not supported in `do` blocks"); }
        Ok(cfg)
    }

    pub(super) fn find_mut_var(ctx: &DoCtx<C>, n: Name) -> Option<&MutVar> {
        ctx.muts.iter().rev().find(|v| v.name == n)
    }

    /// `checkMutVarsForShadowing`.
    pub(super) fn check_mut_shadowing(&mut self, ctx: &DoCtx<C>, vars: &[Syntax]) -> R<()> {
        for id in vars {
            let x = id.ident_name().expect("pattern variable is an identifier");
            if Self::find_mut_var(ctx, x).is_some() {
                let name = self.m.st_ref().names.erase_macro_scopes(x);
                return self.with_ref(id, |me| err(format!("mutable variable `{}` cannot be shadowed", me.m.st_ref().names.display(name))));
            }
        }
        Ok(())
    }

    /// `throwUnlessMutVarsDeclared`.
    fn check_mut_declared(&mut self, ctx: &DoCtx<C>, vars: &[Syntax]) -> R<()> {
        for id in vars {
            let x = id.ident_name().expect("pattern variable is an identifier");
            if Self::find_mut_var(ctx, x).is_none() {
                let s = self.m.st_ref().names.display(self.m.st_ref().names.erase_macro_scopes(x));
                return self.with_ref(id, |_| err(format!(
                    "Variable `{s}` cannot be mutated. Only variables declared using `let mut` can be mutated.\n      If you did not intend to mutate but define `{s}`, consider using `let {s}` instead"
                )));
            }
        }
        Ok(())
    }

    /// `declareMutVars`: the context with `vars` (just bound) as `mut` variables.
    fn declare_mut_vars(&mut self, ctx: &DoCtx<C>, vars: &[Syntax], erased: bool) -> R<DoCtx<C>> {
        let mut muts = (*ctx.muts).clone();
        for ident in vars {
            let name = ident.ident_name().expect("mutable binder is an identifier");
            let local = self.do_local(name)?;
            muts.push(MutVar { name, ident: ident.clone(), base: self.m.fvar_id(local), erased });
        }
        Ok(DoCtx { muts: Arc::new(muts), ..ctx.clone() })
    }

    /// `elabWithReassignments` then `continueWithUnit`.
    fn continue_with_reassignments(&mut self, ctx: &DoCtx<C>, kind: LetKind, vars: &[Syntax], dec: DoCont<C>) -> R<Expr> {
        let ctx = match kind {
            LetKind::Let { mutable: true, erased } => self.declare_mut_vars(ctx, vars, erased)?,
            _ => ctx.clone(),
        };
        if kind == LetKind::Reassign {
            for id in vars {
                self.register_mut_var_alias(&ctx, id.ident_name().unwrap())?;
            }
        }
        if Self::is_erased_binding(&ctx, kind, vars) {
            self.with_erased_projections(&ctx, vars.iter(), true, |me| me.continue_with_unit(&ctx, dec))
        } else {
            self.continue_with_unit(&ctx, dec)
        }
    }

    fn is_erased_binding(ctx: &DoCtx<C>, kind: LetKind, vars: &[Syntax]) -> bool {
        match kind {
            LetKind::Let { erased, .. } => erased,
            LetKind::Have => false,
            LetKind::Reassign => vars.first().and_then(Syntax::ident_name)
                .and_then(|name| Self::find_mut_var(ctx, name)).is_some_and(|v| v.erased),
        }
    }

    /// `wrapErasedDecl`: check the original ascription before applying `Erased.mk`.
    fn wrap_erased_decl(&mut self, decl: &Syntax) -> R<Syntax> {
        let id = decl.arg(0);
        if id.kind() != self.k.let_id_decl || id.arg(1).nargs() != 0 {
            return err("unsupported syntax");
        }
        let mut args = id.args().to_vec();
        let mut rhs = args[4].clone();
        if args[2].nargs() != 0 {
            let ty = args[2].arg(0).arg(1);
            rhs = self.type_ascription(rhs, ty.clone());
            let erased = self.quoted_global("Erased");
            let wrapped = Syntax::node(self.k.app, vec![erased, self.null(vec![ty])]);
            args[2] = self.null(vec![Syntax::node(self.k.type_spec, vec![Syntax::atom(":"), wrapped])]);
        }
        let mk = self.quoted_global("Erased.mk");
        args[4] = Syntax::node(self.k.app, vec![mk, self.null(vec![rhs])]);
        Ok(Syntax::node(self.k.let_decl, vec![Syntax::node(self.k.let_id_decl, args)]))
    }

    /// `elabDoLetOrReassign`.
    fn elab_do_let_or_reassign(&mut self, ctx: &DoCtx<C>, cfg: LetConfig, kind: LetKind, decl: &Syntax, reference: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let vars = self.do_let_decl_vars(decl)?;
        match kind {
            LetKind::Reassign => {
                self.check_mut_declared(ctx, &vars)?;
                if vars.len() != 1 {
                    for var in &vars {
                        let name = var.ident_name().unwrap();
                        if Self::find_mut_var(ctx, name).is_some_and(|v| v.erased) {
                            let n = self.m.st_ref().names.display(name);
                            return self.with_ref(var, |_| err(format!("an erased variable takes a plain reassignment, as in `{n} := e`")));
                        }
                    }
                }
            }
            _ => self.check_mut_shadowing(ctx, &vars)?,
        }
        let dec = self.ensure_unit_at(ctx, dec, reference)?;
        let decl = if kind == LetKind::Reassign { self.push_type_into_reassignment(decl)? } else { decl.clone() };
        let decl = if Self::is_erased_binding(ctx, kind, &vars) { self.wrap_erased_decl(&decl)? } else { decl };
        let mg = self.monad_app(ctx, ctx.block_ty)?;
        let d = decl.arg(0);
        if d.kind() == self.k.let_eqns_decl {
            let id = self.expand_let_eqns_decl(&d);
            let expanded = Syntax::node(self.k.let_decl, vec![id]);
            return self.with_macro_expansion_info(&decl, &expanded, |me| {
                me.elab_do_let_or_reassign(ctx, cfg, kind, &expanded, reference, dec)
            });
        }
        if d.kind() == self.k.let_pat_decl {
            // `let_mvar% ?m := rhs; wait_if_type_mvar% ?m; match (motive := ∀ _, m γ) ?m with | pattern => body`.
            let rhs = if d.arg(2).nargs() > 0 { self.type_ascription(d.arg(4), d.arg(2).arg(0).arg(1)) } else { d.arg(4) };
            let (vars2, ctx2) = (vars.clone(), ctx.clone());
            return self.with_fixed_scope(|me| {
                let body = me.do_elab_to_syntax(ctx, move |me, _, _| me.continue_with_reassignments(&ctx2, kind, &vars2, dec.clone()));
                let motive = if cfg.eq.is_none() {
                    let mgs = me.expr_to_syntax(mg)?;
                    let hole = Syntax::node(me.k.hole, vec![Syntax::atom("_")]);
                    let ty = Syntax::node(me.k.forall, vec![Syntax::atom("∀"), me.null(vec![hole]), me.null(vec![]), Syntax::atom(","), mgs]);
                    Some(Syntax::node(me.k.motive, vec![Syntax::atom("("), Syntax::atom("motive"), Syntax::atom(":="), ty, Syntax::atom(")")]))
                } else {
                    None
                };
                let pat = d.arg(0);
                let term = me.let_mvar_wait(rhs, |me, m| {
                    let s = me.mk_match_one(m.clone(), pat, body);
                    let mut args = s.args().to_vec();
                    if let Some(h) = cfg.eq {
                        let name = me.null(vec![h, Syntax::atom(":")]);
                        args[3] = me.null(vec![Syntax::node(me.k.match_discr, vec![name, m])]);
                    } else if let Some(motive) = motive {
                        args[2] = me.null(vec![motive]);
                    }
                    Syntax::node(s.kind(), args)
                });
                let term = me.expand_term_macros(&term)?;
                me.elab_ensuring(&term, Some(mg))
            });
        }
        if d.kind() != self.k.let_id_decl {
            return err("unsupported syntax");
        }
        let name = vars.first().and_then(Syntax::ident_name).unwrap_or_else(|| self.macro_scoped("x"));
        let binders: Vec<Syntax> = d.arg(1).args().to_vec();
        let ty_stx = if d.arg(2).nargs() > 0 { d.arg(2).arg(0).arg(1) } else { self.do_hole() };
        let val_stx = d.arg(4);
        let nondep = cfg.nondep || kind == LetKind::Have;
        let lctx = self.m.lctx();
        let tv = self.elab_binders_then(&binders, |me, xs| {
            let ty = me.with_synthesize_as(super::super::Postpone::Partial, |me| me.elab_type(&ty_stx))?;
            me.register_level_error(ty, &ty_stx, if nondep { crate::meta::LevelErrorSite::Have } else { crate::meta::LevelErrorSite::Let });
            me.register_let_type_error(ty, &ty_stx, nondep);
            let original = me.m.lctx();
            let mut replacements = super::super::goal::FVarSubst::default();
            let mut clean_xs = Vec::with_capacity(xs.len());
            me.m.set_lctx(lctx);
            for &x in &xs {
                let id = me.m.fvar_id(x);
                let d = me.m.fdecl(id);
                let (domain, nondep) = (d.ty, d.nondep);
                let domain = me.cleanup_annotations(domain);
                let local = me.push_do_local_decl(original, id, domain, nondep, &mut replacements);
                clean_xs.push(crate::meta::binding::Bound::FVar(me.m.fvar_id(local)));
            }
            let expected = me.fsub_apply(&replacements, ty);
            let val = me.elab_ensuring(&val_stx, Some(expected))?;
            let opts = crate::meta::binding::BindingOpts {
                lambda: true, used_only: false, used_let_only: false,
                eta_reduce: false, generalize_nondep: true, mvar_bi: BI::Implicit,
            };
            let val = me.m.mk_binding_vars(&clean_xs, val, opts, &[])?;
            me.m.set_lctx(original);
            let ty = me.m.mk_forall(&xs, ty)?;
            Ok((ty, val))
        });
        self.m.set_lctx(lctx);
        let (ty, val) = tv?;
        let r = (|| {
            let x = self.m.push_binder(name, ty, Some(val), BI::Default, nondep);
            if let Some(ident) = vars.first() { self.add_local_var_info(ident, x); }
            let id = self.m.fvar_id(x);
            if let Some(h) = &cfg.eq {
                let eq = self.mk_eq(x, val)?;
                let refl = self.mk_eq_refl(x)?;
                let hyp = self.m.push_binder(h.ident_name().unwrap(), eq, Some(refl), BI::Default, true);
                self.add_local_var_info(h, hyp);
                let ids = [id, self.m.fvar_id(hyp)];
                let body = self.continue_with_reassignments(ctx, kind, &vars, dec)?;
                if cfg.zeta || nondep {
                    let refl = self.mk_eq_refl(val)?;
                    if cfg.zeta {
                        let body = self.m.elim_mvar_deps(&ids, body)?;
                        let body = self.m.st().abstract_fvars(body, &ids);
                        return Ok(self.m.st().instantiate_rev(body, &[val, refl]));
                    }
                    let f = self.m.mk_lambda(&[x, hyp], body)?;
                    return Ok(self.m.st().apps(f, &[val, refl]));
                }
                self.m.mk_let_fvars(&ids, body, cfg.used_only)
            } else {
                let body = self.continue_with_reassignments(ctx, kind, &vars, dec)?;
                if cfg.zeta {
                    let body = self.m.elim_mvar_deps(&[id], body)?;
                    let body = self.m.st().abstract_fvars(body, &[id]);
                    return Ok(self.m.st().instantiate1(body, val));
                }
                self.m.mk_let_fvars(&[id], body, cfg.used_only)
            }
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// `pushTypeIntoReassignment`: a reassignment's declaration with the type of the variables it assigns.
    fn push_type_into_reassignment(&mut self, decl: &Syntax) -> R<Syntax> {
        let d = decl.arg(0);
        if d.kind() == self.k.let_id_decl {
            let x = d.arg(0).arg(0);
            let given = if d.arg(2).nargs() > 0 { Some(self.elab_type(&d.arg(2).arg(0).arg(1))?) } else { None };
            self.elab_ensuring(&x, given)?;
            let n = x.ident_name().unwrap();
            let t = self.local_type(n)?;
            let ts = self.expr_to_syntax(t)?;
            let ty = self.null(vec![Syntax::node(self.k.type_spec, vec![Syntax::atom(":"), ts])]);
            let mut args = d.args().to_vec();
            args[2] = ty;
            return Ok(Syntax::node(self.k.let_decl, vec![Syntax::node(d.kind(), args)]));
        }
        let pat = if d.arg(2).nargs() > 0 { self.type_ascription(d.arg(0), d.arg(2).arg(0).arg(1)) } else { d.arg(0) };
        let recover = std::mem::replace(&mut self.err_to_sorry, false);
        let value = self.elab(&pat, None);
        self.err_to_sorry = recover;
        let t = self.m.infer(value?)?;
        let ts = self.expr_to_syntax(t)?;
        let rhs = self.type_ascription(d.arg(4), ts);
        let args = vec![pat, self.null(vec![]), self.null(vec![]), Syntax::atom(":="), rhs];
        Ok(Syntax::node(self.k.let_decl, vec![Syntax::node(self.k.let_pat_decl, args)]))
    }

    /// `elabDoIdDecl`: `rhs` bound to `x`, then `k` in the local context of the element.
    pub(super) fn elab_do_id_decl(&mut self, ctx: &DoCtx<C>, id: Syntax, ty: Option<Syntax>, rhs: &Syntax, k: DoK<C>, dup: bool) -> R<Expr> {
        let x = id.ident_name().expect("do binder is an identifier");
        let ty_stx = ty.unwrap_or_else(|| Syntax::with_info(Node::Node(self.k.hole, vec![Syntax::atom("_")]), id.synth_info()));
        let ty = self.elab_type(&ty_stx)?;
        let lctx = self.m.lctx();
        let muts = ctx.muts.clone();
        let reference = self.get_ref().clone();
        let cont: DoK<C> = Arc::new(move |me, cur| me.with_ref(&reference, |me| {
            me.with_lctx_keeping_mut_var_defs(cur, lctx, muts.clone(), x, |me, ctx| {
                let fvar = me.do_local(x)?;
                me.add_local_var_info(&id, fvar);
                k(me, ctx)
            })
        }));
        self.elab_do_elem(ctx, rhs, DoCont { name: x, ty, k: cont, dup }, true)
    }

    /// `elabDoLetArrow`.
    fn elab_do_let_arrow(&mut self, ctx: &DoCtx<C>, mutable: bool, decl: &Syntax, reference: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let ty = |d: &Syntax| (d.arg(1).nargs() > 0).then(|| d.arg(1).arg(0).arg(1));
        if decl.kind() == self.k.do_id_decl {
            let id = decl.arg(0);
            self.check_mut_shadowing(ctx, std::slice::from_ref(&id))?;
            let dec = self.ensure_unit_at(ctx, dec, reference)?;
            let dup = dec.dup;
            let binding = id.clone();
            let k: DoK<C> = Arc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
                let ctx = if mutable { me.declare_mut_vars(ctx, std::slice::from_ref(&binding), false)? } else { ctx.clone() };
                me.continue_with_unit(&ctx, dec.clone())
            });
            return self.elab_do_id_decl(ctx, id, ty(decl), &decl.arg(3), k, dup);
        }
        let pat = decl.arg(0);
        let x = self.fresh_user_name("__x");
        let id = Syntax::with_info(Node::Ident(x, Vec::new()), pat.synth_info());
        if pat.kind() == self.k.hole {
            let dec = self.ensure_unit_at(ctx, dec, reference)?;
            let dup = dec.dup;
            let k: DoK<C> = Arc::new(move |me: &mut Self, ctx: &DoCtx<C>| me.continue_with_unit(ctx, dec.clone()));
            return self.elab_do_id_decl(ctx, id, ty(decl), &decl.arg(3), k, dup);
        }
        // `let mut? pattern := x | otherwise rest?`, or without the alternative `let mut? pattern := x`.
        let alt = decl.arg(4);
        let mut_tk = if mutable { self.null(vec![Syntax::atom("mut")]) } else { self.null(vec![]) };
        let el = if alt.nargs() > 0 {
            Syntax::node(self.k.do_let_else, vec![
                Syntax::atom("let"),
                mut_tk,
                self.empty_let_config(),
                pat,
                Syntax::atom(":="),
                Syntax::ident(x),
                Syntax::atom("|"),
                alt.arg(1),
                alt.arg(2),
            ])
        } else {
            let d = Syntax::node(self.k.let_pat_decl, vec![pat, self.null(vec![]), self.null(vec![]), Syntax::atom(":="), Syntax::ident(x)]);
            Syntax::node(self.k.do_let, vec![Syntax::atom("let"), mut_tk, self.empty_let_config(), Syntax::node(self.k.let_decl, vec![d])])
        };
        let k: DoK<C> = Arc::new(move |me: &mut Self, ctx: &DoCtx<C>| me.elab_do_elem(ctx, &el, dec.clone(), true));
        self.elab_do_id_decl(ctx, id, ty(decl), &decl.arg(3), k, false)
    }

    /// `elabDoReassignArrow`.
    fn elab_do_reassign_arrow(&mut self, ctx: &DoCtx<C>, decl: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let y = self.fresh_user_name("__x");
        let dup = dec.dup;
        let ty = (decl.arg(1).nargs() > 0).then(|| decl.arg(1).arg(0).arg(1));
        let (lhs, ty) = if decl.kind() == self.k.do_id_decl {
            let x = decl.arg(0);
            self.check_mut_declared(ctx, std::slice::from_ref(&x))?;
            let ty = match ty {
                Some(t) => t,
                None => {
                    let t = self.local_type(x.ident_name().unwrap())?;
                    self.expr_to_syntax(t)?
                }
            };
            let id = Syntax::node(self.k.let_id, vec![x]);
            (Syntax::node(self.k.let_id_decl_no_binders, vec![id, self.null(vec![]), self.null(vec![]), Syntax::atom(":="), Syntax::ident(y)]), Some(ty))
        } else {
            if decl.arg(4).nargs() > 0 {
                return err("reassignment with `|` (i.e., \"else clause\") is not supported");
            }
            (Syntax::node(self.k.let_pat_decl, vec![decl.arg(0), self.null(vec![]), self.null(vec![]), Syntax::atom(":="), Syntax::ident(y)]), ty)
        };
        let el = Syntax::node(self.k.do_reassign, vec![lhs]);
        let k: DoK<C> = Arc::new(move |me: &mut Self, ctx: &DoCtx<C>| me.elab_do_elem(ctx, &el, dec.clone(), true));
        self.elab_do_id_decl(ctx, Syntax::with_info(Node::Ident(y, Vec::new()), decl.arg(0).synth_info()), ty, &decl.arg(3), k, dup)
    }

    /// `elabDoLetElse`: `match rhs with | pattern => body | _ => otherwise`.
    fn elab_do_let_else(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let cfg = self.do_let_config(&stx.arg(2), stx.arg(1).nargs() > 0, false)?;
        let pat = stx.arg(3);
        let vars = self.do_pattern_vars(std::slice::from_ref(&pat))?;
        self.check_mut_shadowing(ctx, &vars)?;
        let mut body = if stx.arg(8).nargs() > 0 {
            stx.arg(8).arg(0)
        } else {
            let unit = self.quoted_global("PUnit.unit");
            // `pure`, as the quotation preresolves it: the export alias of `Pure.pure`.
            let p = {
                let alias = self.macro_scoped("pure");
                let decl = self.m.n("Pure.pure");
                Syntax::of_node(crate::syntax::Node::Ident(alias, vec![crate::syntax::Pre::Decl(decl, Vec::new())]))
            };
            let app = Syntax::node(self.k.app, vec![p, self.null(vec![unit])]);
            self.do_seq(vec![Syntax::node(self.k.do_expr, vec![app])])
        };
        if stx.arg(1).nargs() > 0 {
            for v in &vars {
                // `let mut v := v; do body`.
                let id = Syntax::node(self.k.let_id, vec![v.clone()]);
                let d = Syntax::node(self.k.let_id_decl, vec![id, self.null(vec![]), self.null(vec![]), Syntax::atom(":="), v.clone()]);
                let l = Syntax::node(self.k.do_let, vec![Syntax::atom("let"), self.null(vec![Syntax::atom("mut")]), self.empty_let_config(), Syntax::node(self.k.let_decl, vec![d])]);
                let nested = Syntax::node(self.k.do_nested, vec![Syntax::atom("do"), body]);
                body = self.do_seq(vec![l, nested]);
            }
        }
        let hole = Syntax::node(self.k.hole, vec![Syntax::atom("_")]);
        let alt = |me: &Self, p: Syntax, rhs: Syntax| Syntax::node(me.k.match_alt, vec![Syntax::atom("|"), me.null(vec![me.null(vec![p])]), Syntax::atom("=>"), rhs]);
        let alts = Syntax::node(self.k.match_alts, vec![self.null(vec![alt(self, pat, body), alt(self, hole, stx.arg(7))])]);
        let name = self.null(cfg.eq.map(|h| vec![h, Syntax::atom(":")]).unwrap_or_default());
        let discr = Syntax::node(self.k.match_discr, vec![name, stx.arg(5)]);
        let m = Syntax::node(self.k.do_match, vec![Syntax::atom("match"), self.null(vec![]), self.null(vec![]), self.null(vec![]), self.null(vec![discr]), Syntax::atom("with"), alts]);
        self.elab_do_elem(ctx, &m, dec, true)
    }

    /// `elabDoLetRec`: `let rec decls; body`.
    fn elab_do_let_rec(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let dec = self.ensure_unit_at(ctx, dec, &stx.arg(0).arg(0))?;
        self.do_let_rec_vars(&stx.arg(1))?;
        let mg = self.monad_app(ctx, ctx.block_ty)?;
        self.with_fixed_scope(|me| {
            let body = me.do_elab_to_syntax(ctx, move |me, ctx, _| me.continue_with_unit(ctx, dec.clone()));
            let t = Syntax::node(me.k.letrec, vec![stx.arg(0), stx.arg(1), Syntax::atom(";"), body]);
            me.elab(&t, Some(mg))
        })
    }

    /// `elabDoIf`: elaborate a term `if` whose branches resume the shared continuation.
    fn elab_do_if(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let (cond, then, els) = (stx.arg(1), stx.arg(3), stx.arg(5).arg(1));
        let ref_info = stx.synth_info();
        let ti = self.control_info_seq(&then)?;
        let ei = self.control_info_seq(&els)?;
        let info = ti.alternative(ei);
        let caller = Arc::new(move |me: &mut Self, ctx: &DoCtx<C>, dec: DoCont<C>| {
            let (dt, de) = (dec.clone(), dec);
            let (then2, els2) = (then.clone(), els.clone());
            me.with_fixed_scope(|me| {
                let t = me.do_elab_to_syntax(ctx, move |me, ctx, _| me.elab_do_seq(ctx, &then2, dt.clone(), true));
                let e = me.do_elab_to_syntax(ctx, move |me, ctx, _| me.elab_do_seq(ctx, &els2, de.clone(), true));
                let mg = me.monad_app(ctx, ctx.block_ty)?;
                // `(if $cond then $then_ else $else_)` and `(if $h : $cond then $then_ else $else_)`, elaborated as terms.
                let (h, c) = (cond.arg(0), cond.arg(1));
                let term = if h.nargs() == 0 {
                    Syntax::node(me.k.term_if_then_else, vec![Syntax::atom("if"), c, Syntax::atom("then"), t, Syntax::atom("else"), e])
                } else {
                    // `doIfProp`'s binder is the identifier or hole itself, the term's a `Lean.binderIdent` node.
                    let h = Syntax::node(me.k.binder_ident, vec![h.arg(0)]);
                    let ifs = vec![Syntax::atom("if"), h, Syntax::atom(":"), c, Syntax::atom("then"), t, Syntax::atom("else"), e];
                    Syntax::node(me.k.term_dep_if_then_else, ifs)
                };
                me.elab_ensuring(&Syntax(term.0, ref_info), Some(mg))
            })
        });
        self.with_duplicable_cont(ctx, dec, &info, caller)
    }

    /// `elabDoRepeat`: `for _ in Loop.mk do seq`, then `unreachable!` when the loop has no `break` and the block goes
    /// on with another type than `PUnit`.
    fn elab_do_repeat(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let seq = stx.arg(3);
        let hole = Syntax::node(self.k.hole, vec![Syntax::atom("_")]);
        let lm = self.core_macro_global(self.command_scope, "Lean.Loop.mk");
        let d = Syntax::node(self.k.do_for_decl, vec![self.null(vec![]), hole, Syntax::atom("in"), lm]);
        let mut token = Syntax::atom("for");
        token.1 = stx.arg(0).synth_info();
        let mut expanded = Syntax::node(self.k.do_for, vec![token, self.null(vec![d]), stx.arg(1), stx.arg(2), Syntax::atom("do"), seq.clone()]);
        let info = self.control_info_seq(&seq)?;
        let unit = self.punit(ctx);
        if !info.breaks && !self.do_def_eq_guarded(dec.ty, unit) {
            let mut u_tok = Syntax::atom("unreachable!");
            u_tok.1 = stx.arg(0).synth_info();
            let u = Syntax::node(self.k.unreachable, vec![u_tok]);
            let u = Syntax::node(self.k.do_expr, vec![u]);
            expanded = Syntax::node(self.k.do_nested, vec![Syntax::atom("do"), self.do_seq(vec![expanded, u])]);
        }
        self.with_macro_expansion_info(stx, &expanded, |me| me.elab_do_elem(ctx, &expanded, dec, true))
    }
}
