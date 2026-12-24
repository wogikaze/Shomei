//! Lean's `elabDoFor`: `for x in xs do body` as `forIn xs s₀ (fun x s => body)` over the state tuple `s` of the
//! `mut` variables the body reassigns (and its early return value), then the rest of the block over the final state.
use super::super::Elab;
use super::loop_annotations::ForInApp;
use super::{ContInfo, DoCont, DoCtx, DoK, MutVar, ReturnCont};
use crate::core::Core;
use crate::expr::{BI, Expr};
use crate::meta::{MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;
use std::sync::Arc;

impl<C: Core> Elab<C> {
    /// The state tuple's components (`useLoopMutVars`): the early return value `e` (`none` for none) when the body
    /// returns early, the loop's `mut` variables, `Unit.unit` when there is nothing else.
    fn loop_state(&mut self, ctx: &DoCtx<C>, returns_early: bool, ret_ty: Expr, loop_muts: &[MutVar], e: Option<Expr>) -> R<Vec<Expr>> {
        let mut defs = Vec::new();
        if e.is_some() && !returns_early {
            return err("Early returning but the info said there is no early return");
        }
        if returns_early {
            // `Option.{u}` of `ret_ty : Type u`.
            let u = self.dec_level_of(ret_ty)?;
            defs.push(match e {
                None => self.mk_const_app("Option.none", &[u], &[ret_ty]),
                Some(e) => self.mk_const_app("Option.some", &[u], &[ret_ty, e]),
            });
        }
        for x in loop_muts {
            let local = self.do_local(x.name)?;
            self.add_term_info(&x.ident, local, None, None, super::super::info_tree::Elaborator::Anonymous, false);
            let v = self.mut_state_value(x)?;
            let t = self.m.infer(v)?;
            let u = self.dec_level_of(t)?;
            // Into the universe of the block's result type.
            let (a, b) = (self.m.st().sort(u), self.m.st().sort(ctx.mi.u));
            let _ = self.m.is_def_eq(a, b);
            defs.push(v);
        }
        if returns_early && loop_muts.is_empty() {
            defs.push(self.mk_const_app("Unit.unit", &[], &[]));
        }
        Ok(defs)
    }

    /// `elabDoFor`.
    pub(super) fn elab_do_for(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let invariant = stx.arg(2).args().first().cloned();
        let decreasing = stx.arg(3).args().first().cloned();
        for clause in invariant.iter().chain(&decreasing) {
            self.warn_intrinsic_syntax(&clause.arg(0), "clause")?;
        }
        let decls: Vec<Syntax> = stx.arg(1).args().iter().filter(|d| d.atom_val().is_none()).cloned().collect();
        let [d] = decls.as_slice() else { return err("`for` over several collections not expanded") };
        let Some(x) = d.arg(1).ident_name() else { return err("`for` with a pattern not expanded") };
        let h = (d.arg(0).nargs() > 0).then(|| d.arg(0).arg(0).ident_name().unwrap());
        let body = stx.arg(5);
        let dec = self.ensure_unit_at(ctx, dec, &stx.arg(0))?;
        self.check_mut_shadowing(ctx, &[d.arg(1)])?;
        let mi = ctx.mi;
        let (ua, ur) = (self.m.new_lmvar(), self.m.new_lmvar());
        let (sua, sur) = (self.m.st().lv.succ(ua), self.m.st().lv.succ(ur));
        let (ta, tr) = (self.m.st().sort(sua), self.m.st().sort(sur));
        let alpha_name = self.m.n("α");
        let rho_name = self.m.n("ρ");
        let alpha = self.m.new_mvar_named(ta, MKind::Natural, alpha_name);
        let rho = self.m.new_mvar_named(tr, MKind::Natural, rho_name);
        let xs = self.elab_ensuring(&d.arg(3), Some(rho))?;
        let info = self.control_info_seq(&body)?;
        let old_ret = ctx.ci.ret.clone();
        let ret_name = self.fresh_user_name("__r");
        let loop_muts: Arc<Vec<MutVar>> = Arc::new(ctx.muts.iter().filter(|v| info.reassigns.contains(&v.name)).cloned().collect());
        let mut names: Vec<Name> = Vec::new();
        if info.returns_early {
            names.push(ret_name);
        }
        names.extend(loop_muts.iter().map(|v| v.name));
        let re = info.returns_early;
        let init = self.loop_state(ctx, re, old_ret.ty, &loop_muts, None)?;
        let (pre_s, sigma) = self.mk_prod_mk_n(&init, mi.u)?;
        let (app, mem) = match h {
            None => {
                let cls = self.mk_const_app("ForIn", &[ur, ua, mi.u, mi.v], &[mi.m, rho, alpha]);
                let inst = self.mk_inst_mvar(cls)?;
                (self.mk_const_app("ForIn.forIn", &[ur, ua, mi.u, mi.v], &[mi.m, rho, alpha, inst, sigma, xs, pre_s]), None)
            }
            Some(_) => {
                let mt = self.mk_const_app("Membership", &[ua, ur], &[alpha, rho]);
                let d_name = self.m.n("d");
                let dm = self.m.new_mvar_named(mt, MKind::Natural, d_name);
                let cls = self.mk_const_app("ForIn'", &[ur, ua, mi.u, mi.v], &[mi.m, rho, alpha, dm]);
                let inst = self.mk_inst_mvar(cls)?;
                (self.mk_const_app("ForIn'.forIn'", &[ur, ua, mi.u, mi.v], &[mi.m, rho, alpha, dm, inst, sigma, xs, pre_s]), Some(dm))
            }
        };
        let s = self.fresh_user_name("__s");
        let step_ty = self.mk_const_app("ForInStep", &[mi.u], &[sigma]);
        let lctx = self.m.lctx();
        let body_e = (|| {
            let xv = self.m.push_local(x, alpha, None, BI::Default, false);
            self.add_local_var_info(&d.arg(1), xv);
            let mut bs = vec![xv];
            if let (Some(h), Some(dm)) = (h, mem) {
                let t = self.mk_const_app("Membership.mem", &[ua, ur], &[alpha, rho, dm, xs, xv]);
                let hv = self.m.push_local(h, t, None, BI::Default, false);
                self.add_local_var_info(&d.arg(0).arg(0), hv);
                bs.push(hv);
            }
            let ls = self.m.push_local(s, sigma, None, BI::Default, false);
            self.m.set_local_kind(self.m.fvar_id(ls), crate::meta::LocalKind::ImplDetail);
            bs.push(ls);
            let inner = self.bind_mut_vars_from_tuple(ctx, &names, ls, |me| {
                // A step of the loop: `ForInStep.yield` or `.done` of the state tuple.
                let step = |done: bool, loop_muts: Arc<Vec<MutVar>>, ret_ty: Expr| -> DoK<C> {
                    Arc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
                        let st = me.loop_state(ctx, re, ret_ty, &loop_muts, None)?;
                        let (tuple, _) = me.mk_prod_mk_n(&st, ctx.mi.u)?;
                        let c = if done { "ForInStep.done" } else { "ForInStep.yield" };
                        let v = me.mk_const_app(c, &[ctx.mi.u], &[sigma, tuple]);
                        me.mk_pure_app(ctx, step_ty, v)
                    })
                };
                let cont = step(false, loop_muts.clone(), old_ret.ty);
                let brk = step(true, loop_muts.clone(), old_ret.ty);
                let lm = loop_muts.clone();
                let ret_ty = old_ret.ty;
                let ret = ReturnCont {
                    ty: old_ret.ty,
                    k: Arc::new(move |me: &mut Self, ctx: &DoCtx<C>, e: Expr| {
                        let st = me.loop_state(ctx, re, ret_ty, &lm, Some(e))?;
                        let (tuple, _) = me.mk_prod_mk_n(&st, ctx.mi.u)?;
                        let v = me.mk_const_app("ForInStep.done", &[ctx.mi.u], &[sigma, tuple]);
                        me.mk_pure_app(ctx, step_ty, v)
                    }),
                };
                let ci = ContInfo { ret, brk: Some(brk), cont: Some(cont.clone()) };
                let ctx2 = DoCtx { block_ty: step_ty, ci: Arc::new(ci), ..ctx.clone() };
                me.elab_do_seq(&ctx2, &body, DoCont { k: cont, dup: true, ..dec.clone() }, true)
            })?;
            self.m.mk_lambda(&bs, inner)
        })();
        self.m.set_lctx(lctx);
        let body_e = body_e?;
        let for_in = if invariant.is_some() || decreasing.is_some() {
            let g = ForInApp { xs, init: pre_s, body: body_e, sigma, muts: &loop_muts, early_return: re };
            self.annotated_for_in(ctx, &g, rho, alpha, h.is_some(), invariant.as_ref(), decreasing.as_ref())?
        } else {
            self.m.st().app(app, body_e)
        };
        let gamma = ctx.block_ty;
        let rest = (|| {
            let post = self.m.push_local(s, sigma, None, BI::Default, false);
            let k = self.bind_mut_vars_from_tuple(ctx, &names, post, |me| {
                if !re {
                    return me.continue_with_unit(ctx, dec.clone());
                }
                let mut r = me.do_local(ret_name)?;
                if loop_muts.is_empty() {
                    r = me.prod_fst(r)?;
                }
                let rt = me.m.infer(r)?;
                let mg = me.monad_app(ctx, gamma)?;
                let mg1 = me.m.st().lift_loose(mg, 0, 1);
                let us = me.m.n("_");
                let motive = me.m.st().lam(us, BI::Default, rt, mg1);
                let v1 = me.m.st().lv.succ(ctx.mi.v);
                let app = me.mk_const_app("Break.runK.match_1", &[ctx.mi.u, v1], &[old_ret.ty, motive, r]);
                let none = me.continue_with_unit(ctx, dec.clone())?;
                let unit = me.mk_const_app("Unit", &[], &[]);
                let none1 = me.m.st().lift_loose(none, 0, 1);
                let none = me.m.st().lam(us, BI::Default, unit, none1);
                let rn = me.fresh_user_name("r");
                let saved = me.m.lctx();
                let some = (|| {
                    let rv = me.m.push_local(rn, old_ret.ty, None, BI::Default, false);
                    let b = (old_ret.k)(me, ctx, rv)?;
                    me.m.mk_lambda(&[rv], b)
                })();
                me.m.set_lctx(saved);
                Ok(me.m.st().apps(app, &[some?, none]))
            })?;
            self.m.mk_lambda(&[post], k)
        })();
        self.m.set_lctx(lctx);
        let rest = rest?;
        self.mk_bind_app(ctx, sigma, gamma, for_in, rest)
    }

    /// `Prod.fst p` (Lean's `mkAppM ``Prod.fst #[p]`).
    fn prod_fst(&mut self, p: Expr) -> R<Expr> {
        let t = self.m.infer(p)?;
        let t = self.m.whnf(t)?;
        let (fst, _, _, _) = self.prod_fields(p, t)?;
        Ok(fst)
    }
}
