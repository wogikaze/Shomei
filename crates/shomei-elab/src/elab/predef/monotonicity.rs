//! Lean's `Monotonicity` (`Elab/Tactic/Monotonicity`): the `@[partial_fixpoint_monotone]` attribute (`monotoneExt`)
//! and `solveMono`, which proves a `partial_fixpoint` body monotone in its recursive calls when no `monotonicity`
//! term is given.
use super::super::Elab;
use super::super::instances::AttrKind;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, MKind, R, Transparency, err};
use crate::meta::msg_data::MsgData;
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// The `partial_fixpoint_monotone` attribute on `decl`: its `monotoneExt` entry, the keys of the body of the
    /// function its conclusion `monotone f` is about, as the elaboration-data record stock writes.
    pub(in crate::elab) fn monotone_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        let kind = AttrKind::of(&inst.arg(0));
        if kind == AttrKind::Local {
            return err("local partial_fixpoint_monotone attribute not supported yet");
        }
        let ty = self.m.find(decl).map(|c| c.ty).ok_or_else(|| Ex::error("unknown constant"))?;
        let s = self.m.save();
        let lctx = self.m.lctx();
        let saved_level_depth = self.m.enter_depth();
        let r = (|| {
            // `withReducible <| forallMetaTelescopeReducing`.
            let old = self.m.transparency();
            self.m.set_transparency(Transparency::Reducible);
            let t = self.m.meta_telescope_reducing(ty);
            self.m.set_transparency(old);
            let (_, _, t) = t?;
            let Some([_, _, _, _, f]) = self.monotone_args(t) else {
                return err("`[partial_fixpoint_monotone]` attribute only applies to lemmas proving `Lean.Order.monotone`");
            };
            let f = self.mono_fun(f)?;
            let (_, e) = self.lambda_bounded(f, 1);
            let keys = self.m.with_transparency(Transparency::Reducible, |m| m.dt_path(e, false))?;
            keys.iter().map(|&k| self.key_string(k)).collect::<R<Vec<_>>>()
        })();
        self.m.exit_depth(saved_level_depth);
        self.m.set_lctx(lctx);
        self.m.restore(s);
        let keys = r?;
        let scope = (kind == AttrKind::Scoped).then_some(self.scope.ns);
        let rec = crate::record::Record::PartialFixpointMonotone { name: decl, keys, scope };
        self.pend_entry(rec);
        Ok(())
    }

    /// The arguments `α inst_α β inst_β f` of `Lean.Order.monotone`.
    fn monotone_args(&mut self, t: Expr) -> Option<[Expr; 5]> {
        let (h, args) = self.m.st_ref().app_args(t);
        let mono = self.m.n("Lean.Order.monotone");
        (self.m.st_ref().const_name(h) == Some(mono) && args.len() == 5).then(|| [args[0], args[1], args[2], args[3], args[4]])
    }

    /// `f` head-beta-reduced, eta-expanded unless a lambda, and head-beta-reduced under its lambda
    /// (`headBetaUnderLambda`).
    fn mono_fun(&mut self, f: Expr) -> R<Expr> {
        let f = self.m.st().head_beta(f);
        let f = if matches!(self.m.st_ref().get(f), E::Lam(..)) { f } else { self.eta_expand(f)? };
        let mut f = self.m.st().head_beta(f);
        while let E::Lam(x, bi, d, b) = self.m.st_ref().get(f)
            && self.m.st_ref().is_head_beta_target(b)
        {
            let b = self.m.st().head_beta(b);
            f = self.m.st().lam(x, bi, d, b);
        }
        Ok(f)
    }

    /// Lean's `solveMono`: goal `g` (`monotone F`) solved step by step.
    pub(super) fn solve_mono(
        &mut self, g: u32, fail: impl Fn(&mut Self, Expr, &[Name]) -> R<Vec<u32>>,
    ) -> R<()> {
        let mut todo = vec![g];
        while let Some(g) = todo.pop() {
            let saved = self.m.lctx();
            let new = self.solve_mono_step(g, &fail);
            self.m.set_lctx(saved);
            todo.extend(new?.into_iter().rev());
        }
        Ok(())
    }

    /// `applyConst` without synthesizing instances unification assigned.
    fn mono_apply(&mut self, g: u32, n: Name) -> R<Vec<u32>> {
        let e = self.const_fresh(n);
        let cfg = crate::elab::tactic::ApplyConfig { synth_assigned_instances: false, ..Default::default() };
        self.prepend_error(crate::md!["Could not apply ", MsgData::ConstName(n), ":"], |me| {
            me.apply_core_cfg(g, e, cfg, crate::meta::ApplySubject::Constant)
        })
    }

    /// A synthetic opaque goal of the `monotone α inst_α β inst_β f` goal type `t` with the function `f2` for `f`.
    fn mono_regoal(&mut self, t: Expr, f2: Expr) -> u32 {
        let E::App(head, _) = self.m.st_ref().get(t) else { unreachable!("a `monotone` goal") };
        let ty = self.m.st().app(head, f2);
        let ng = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        self.mvar_id(ng)
    }

    /// Lean's `solveMonoStep`.
    fn solve_mono_step(&mut self, g: u32, fail: &impl Fn(&mut Self, Expr, &[Name]) -> R<Vec<u32>>) -> R<Vec<u32>> {
        let t = self.goal_type(g);
        let t = self.m.instantiate_mvars(t);
        if let E::Pi(x, ..) = self.m.st_ref().get(t) {
            return Ok(vec![self.intro1(g, Some(x))?]);
        }
        let Some([alpha, inst_alpha, _, _, f]) = self.monotone_args(t) else {
            return self.throw_msg(crate::md!["Unexpected goal:", MsgData::Goal(g)]);
        };
        let f = self.m.instantiate_mvars(f);
        let f = self.mono_fun(f)?;
        let E::Lam(fx, fbi, fd, e) = self.m.st_ref().get(f) else { unreachable!() };
        // No recursive calls left.
        if !self.m.st_ref().has_loose_bvar(e, 0) {
            let n = self.m.n("Lean.Order.monotone_const");
            return self.mono_apply(g, n);
        }
        // Through mdata.
        if let E::MData(_, b) = self.m.st_ref().get(e) {
            let f2 = self.m.st().lam(fx, fbi, fd, b);
            let ng = self.mono_regoal(t, f2);
            let v = self.m.st().mvar(ng);
            self.m.assign(g, v);
            return Ok(vec![ng]);
        }
        if let E::Let(n, lt, lv, lb, nondep) = self.m.st_ref().get(e) {
            if self.m.st_ref().has_loose_bvar(lt, 0) || self.m.st_ref().has_loose_bvar(lv, 0) {
                // The let cannot float to the context: zeta-reduce it.
                let b = self.m.st().instantiate1(lb, lv);
                let f2 = self.m.st().lam(fx, fbi, fd, b);
                let ng = self.mono_regoal(t, f2);
                let v = self.m.st().mvar(ng);
                self.m.assign(g, v);
                return Ok(vec![ng]);
            }
            // No recursive call in its type or value: float it out (`withLetDecl`, `mkLetFVars`).
            let saved = self.m.lctx();
            let lt = self.m.st().lower_loose(lt, 0, 1);
            let lv = self.m.st().lower_loose(lv, 0, 1);
            let x = self.m.push_local(n, lt, Some(lv), BI::Default, nondep);
            let b = self.m.st().instantiate1(lb, x);
            let f2 = self.m.st().lam(fx, fbi, fd, b);
            let ng = self.mono_regoal(t, f2);
            let gv = self.m.st().mvar(ng);
            let xid = self.m.fvar_id(x);
            let v = self.m.mk_let_fvars(&[xid], gv, false);
            self.m.set_lctx(saved);
            self.m.assign(g, v?);
            return Ok(vec![ng]);
        }
        // A lambda, its binder's name kept.
        if let E::Lam(x, ..) = self.m.st_ref().get(e) {
            let n = self.m.n("Lean.Order.monotone_of_monotone_apply");
            let gs = self.mono_apply(g, n)?;
            let [ng] = gs[..] else { return err("Unexpected number of goals after `Lean.Order.monotone_of_monotone_apply`.") };
            return Ok(vec![self.intro1(ng, Some(x))?]);
        }
        // A recursive call directly here.
        if matches!(self.m.st_ref().get(e), E::BVar(0)) {
            let n = self.m.n("Lean.Order.monotone_id");
            return self.mono_apply(g, n);
        }
        // A recursive call.
        if let Some(hmono) = self.solve_mono_call(alpha, inst_alpha, e)? {
            let ht = self.m.infer(hmono)?;
            if !self.m.is_def_eq(ht, t)? {
                return fail(self, f, &[]);
            }
            self.m.assign(g, hmono);
            return Ok(Vec::new());
        }
        // A `@[partial_fixpoint_monotone]` theorem.
        let thms = {
            let saved = self.m.lctx();
            let fv = self.m.n("f");
            let x = self.m.push_local(fv, fd, None, BI::Default, false);
            let e1 = self.m.st().instantiate1(e, x);
            let mut trie = crate::meta::discr::Trie::new();
            for (i, (_, keys, _)) in self.m.info().monotone_lemmas.iter().enumerate() {
                trie.insert(keys, i as u32);
            }
            let r = self.m.dt_get_match(&trie, e1);
            self.m.set_lctx(saved);
            let mut hits = r?;
            let info = self.m.info();
            info.entry_rank.sort(&mut hits, |&i| info.monotone_lemmas[i as usize].2);
            hits.into_iter().map(|i| info.monotone_lemmas[i as usize].0).collect::<Vec<_>>()
        };
        for thm in &thms {
            let s = self.save_elab();
            match self.mono_apply(g, *thm) {
                Ok(gs) => return Ok(gs),
                Err(_) => self.restore_elab(&s),
            }
        }
        // A `match` on discriminants without recursive calls.
        if let Some(app) = self.match_matcher_app(e, false)
            && app.discrs.iter().all(|&d| !self.m.st_ref().has_loose_bvar_below(d, u32::MAX))
        {
            return self.split_match(g, e);
        }
        fail(self, f, &thms)
    }

    /// Lean's `solveMonoCall`: a proof of `monotone (fun f => e)` for `e` a recursive call `f.1.2 x y` built from the
    /// inside out (`monotone_id`, projections `PProd.monotone_fst`/`snd`, closed arguments `monotone_apply`).
    fn solve_mono_call(&mut self, alpha: Expr, inst_alpha: Expr, e: Expr) -> R<Option<Expr>> {
        if let E::App(fun, arg) = self.m.st_ref().get(e)
            && !self.m.st_ref().has_loose_bvar_below(arg, u32::MAX)
        {
            let Some(hmono) = self.solve_mono_call(alpha, inst_alpha, fun)? else { return Ok(None) };
            let ht = self.m.infer(hmono)?;
            let Some([_, _, _, inst, _]) = self.monotone_args(ht) else {
                return self.throw_msg(crate::md!["Internal error in `solveMonoCall ", e, "`: unexpected type ", ht]);
            };
            let pi = self.m.n("Lean.Order.instOrderPi");
            let Some(instance) = self.whnf_until_head(inst, pi)? else {
                return self.throw_msg(crate::md!["Internal error in `solveMonoCall ", e, "`: unexpected instance ", inst]);
            };
            let (_, iargs) = self.m.st_ref().app_args(instance);
            let [gamma, delta, inst2] = iargs[..] else {
                return self.throw_msg(crate::md!["Internal error in `solveMonoCall ", e, "`: whnfUntil failed?", MsgData::Indent(instance)]);
            };
            return Ok(Some(self.app_opt_m("Lean.Order.monotone_apply", &[Some(gamma), Some(delta), Some(alpha), Some(inst_alpha), Some(inst2), Some(arg), None, Some(hmono)])?));
        }
        if let E::Proj(_, crate::expr::ProjIndex::Small(i @ 0..=1), b) = self.m.st_ref().get(e) {
            let Some(hmono) = self.solve_mono_call(alpha, inst_alpha, b)? else { return Ok(None) };
            let ht = self.m.infer(hmono)?;
            let Some([_, _, _, inst, _]) = self.monotone_args(ht) else {
                return self.throw_msg(crate::md!["Internal error in `solveMonoCall ", e, "`: unexpected type ", ht]);
            };
            let pp = self.m.n("Lean.Order.instPartialOrderPProd");
            let Some(instance) = self.whnf_until_head(inst, pp)? else {
                return self.throw_msg(crate::md!["Internal error in `solveMonoCall ", e, "`: unexpected instance ", inst]);
            };
            let (_, iargs) = self.m.st_ref().app_args(instance);
            let [beta, gamma, inst_beta, inst_gamma] = iargs[..] else {
                return self.throw_msg(crate::md!["Internal error in `solveMonoCall ", e, "`: whnfUntil failed?", MsgData::Indent(instance)]);
            };
            let n = if i == 0 { "Lean.Order.PProd.monotone_fst" } else { "Lean.Order.PProd.monotone_snd" };
            return Ok(Some(self.app_opt_m(n, &[Some(beta), Some(gamma), Some(alpha), Some(inst_beta), Some(inst_gamma), Some(inst_alpha), None, Some(hmono)])?));
        }
        if matches!(self.m.st_ref().get(e), E::BVar(0)) {
            return Ok(Some(self.app_opt_m("Lean.Order.monotone_id", &[Some(alpha), Some(inst_alpha)])?));
        }
        Ok(None)
    }

    /// Lean's `whnfUntil`: `e` reduced head first (`whnfCore`, then one unfolding) until its head is `c`.
    pub(super) fn whnf_until_head(&mut self, e: Expr, c: Name) -> R<Option<Expr>> {
        let mut e = e;
        loop {
            let w = self.m.whnf_core(e)?;
            if self.m.st_ref().const_name(self.m.st_ref().app_fn(w)) == Some(c) {
                return Ok(Some(w));
            }
            e = crate::or_none!(self.m.unfold_definition(w)?);
        }
    }
}
