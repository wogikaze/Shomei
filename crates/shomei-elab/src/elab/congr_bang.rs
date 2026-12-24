//! Mathlib's `congr!`, `convert` and `convert_to` (`Mathlib/Tactic/CongrExclamation.lean`, `Mathlib/Tactic/Convert.lean`)
//! and the congruence lemmas they apply (`Lean.Meta.mkRichHCongr` of `Mathlib/Lean/Meta/CongrTheorems.lean`).
use super::Elab;
use super::location::Location;
use super::rcases::Pat;
use super::simp::ParamDeps;
use super::stx_tmpl::Bind;
use super::tactic::Goals;
use super::Postpone;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R, Transparency as T, err};
use crate::syntax::Syntax;
use rustc_hash::FxHashSet;
use std::collections::VecDeque;

/// The settings of `Congr!.Config` that the tactics' defaults differ in.
#[derive(Clone, Copy)]
struct Config {
    pre: T,
    post: T,
    same_fun: bool,
}

/// `CongrState`: the goals left, and the patterns for the variables to come.
struct State {
    goals: Goals,
    patterns: VecDeque<Syntax>,
}

/// One pair of arguments of a rich congruence lemma that differs: the simple hypothesis, the richer one, and the
/// proof of the first from the second.
type Pair = Option<(Expr, Expr, Expr)>;

impl<C: Core> Elab<C> {
    pub(super) fn at_transparency<X>(&mut self, t: T, f: impl FnOnce(&mut Self) -> X) -> X {
        let old = self.m.transparency();
        self.m.set_transparency(t);
        let r = f(self);
        self.m.set_transparency(old);
        r
    }

    /// `MVarId.getType'` with reducible definitions unfolded, in the goal's context.
    pub(super) fn target_r(&mut self, g: u32) -> R<Expr> {
        let ty = self.enter_goal(g);
        let ty = self.m.whnf_r(ty)?;
        Ok(self.m.instantiate_mvars(ty))
    }

    fn eq_two_sides(&mut self, t: Expr) -> Option<(Expr, Expr)> {
        let eq = self.m.k().eq;
        self.match_app(t, eq, 3).map(|a| (a[1], a[2]))
    }

    fn heq_sides(&mut self, t: Expr) -> Option<[Expr; 4]> {
        let heq = self.m.k().heq;
        self.match_app(t, heq, 4).map(|a| [a[0], a[1], a[2], a[3]])
    }

    /// `observing?` of `MVarId.apply` with a constant: the goals.
    fn try_apply_const(&mut self, g: u32, name: &str, accept: impl FnOnce(&Goals) -> bool) -> R<Option<Goals>> {
        self.enter_goal(g);
        self.try_congr_const(g, name, accept)
    }

    /// `isDefEq` that assigns no metavariable.
    fn same_term(&mut self, a: Expr, b: Expr) -> R<bool> {
        self.m.new_depth(|m| m.is_def_eq(a, b))
    }

    /// `MVarId.refl`.
    fn close_by_refl(&mut self, g: u32) -> R<bool> {
        Ok(self
            .observing(|me| {
                let ty = me.enter_goal(g);
                let ty = me.m.whnf(ty)?;
                let eq = me.m.k().eq;
                let Some(args) = me.match_app(ty, eq, 3) else { return err("equality expected") };
                let (t, l, r) = (args[0], me.m.instantiate_mvars(args[1]), me.m.instantiate_mvars(args[2]));
                if !me.m.is_def_eq(l, r)? {
                    return err("the sides are not definitionally equal");
                }
                let head = me.m.st_ref().app_fn(ty);
                let E::Const(_, us) = me.m.st_ref().get(head) else { return err("equality expected") };
                let refl = me.m.n("Eq.refl");
                let refl = me.m.st().cnst_l(refl, us);
                let v = me.m.st().apps(refl, &[t, l]);
                me.m.assign(g, v);
                Ok(())
            })?
            .is_some())
    }

    /// `proofIrrelHeq`.
    fn close_by_proof_irrel(&mut self, g: u32) -> R<bool> {
        let ty = self.target_r(g)?;
        let Some([_, l, _, r]) = self.heq_sides(ty) else { return Ok(false) };
        let proof = self.observing(|me| me.mk_app_m("proof_irrel_heq", &[l, r]))?;
        if let Some(p) = proof {
            self.m.assign(g, p);
        }
        Ok(proof.is_some())
    }

    /// `withSubsingletonAsFast`: `f` where the local instances of `Subsingleton` and `IsEmpty` have their fast
    /// counterparts, which are taken out of the term it makes.
    fn with_fast_subsingletons(&mut self, f: impl FnOnce(&mut Self) -> R<Expr>) -> R<Expr> {
        let outer = self.m.lctx();
        let (subsingleton, is_empty) = (self.m.n("Subsingleton"), self.m.n("IsEmpty"));
        let mut instances = Vec::new();
        for (class, make) in [(subsingleton, "FastSubsingleton.mk"), (is_empty, "FastIsEmpty.mk")] {
            for x in self.m.ctx_fvars(outer) {
                let d = self.m.fdecl(x);
                if !d.inst {
                    continue;
                }
                let ty = d.ty;
                let ty = self.m.instantiate_mvars(ty);
                let mut head = ty;
                while let E::Pi(_, _, _, b) | E::MData(_, b) = self.m.st_ref().get(head) {
                    head = b;
                }
                let head = self.m.st_ref().app_fn(head);
                if self.m.st_ref().const_name(head) == Some(class) {
                    instances.push((x, ty, format!("Lean.Meta.{make}")));
                }
            }
        }
        let mut vars = Vec::new();
        for (x, ty, make) in instances {
            let (xs, _) = self.telescope_reducing(ty)?;
            let x = self.m.st().fvar(x);
            let inst = self.m.st().apps(x, &xs);
            let make = self.m.n(&make);
            let value = self.mk_app_opt_m(make, &[None, Some(inst)])?;
            let value = self.m.mk_lambda(&xs, value)?;
            self.m.set_lctx(outer);
            vars.push(value);
        }
        let name = self.m.n("inst");
        let mut pairs = Vec::new();
        for value in vars {
            let ty = self.m.infer(value)?;
            let var = self.m.push_local(name, ty, None, BI::Inst, false);
            pairs.push((var, value));
        }
        let r = f(self);
        self.m.set_lctx(outer);
        let mut r = self.m.instantiate_mvars(r?);
        for (var, value) in pairs {
            if let E::FVar(x) = self.m.st_ref().get(var) {
                r = self.replace_fvar(r, x, value);
            }
        }
        Ok(r)
    }

    /// `fastSubsingletonElim`.
    fn close_by_fast_subsingleton(&mut self, g: u32) -> R<bool> {
        let ty = self.target_r(g)?;
        let Some((l, r)) = self.eq_two_sides(ty) else { return Ok(false) };
        let proof = self.observing(|me| me.with_fast_subsingletons(|me| me.mk_app_m("Lean.Meta.FastSubsingleton.elim", &[l, r])))?;
        self.enter_goal(g);
        if let Some(p) = proof {
            self.m.assign(g, p);
        }
        Ok(proof.is_some())
    }

    /// `MVarId.subsingletonElim`.
    fn close_by_subsingleton(&mut self, g: u32) -> R<bool> {
        let ty = self.target_r(g)?;
        let Some((l, r)) = self.eq_two_sides(ty) else { return Ok(false) };
        let proof = self.observing(|me| me.mk_app_m("Subsingleton.elim", &[l, r]))?;
        self.enter_goal(g);
        if let Some(p) = proof {
            self.m.assign(g, p);
        }
        Ok(proof.is_some())
    }

    fn close_by_assumption(&mut self, g: u32) -> R<bool> {
        self.enter_goal(g);
        Ok(self.observing(|me| me.discarding(|me| me.assumption(g)))?.is_some())
    }

    // The congruence lemmas.

    /// `MVarId.cleanup`: the goal without the variables that have nothing to do with it.
    fn cleanup_goal(&mut self, g: u32) -> R<u32> {
        let target = self.enter_goal(g);
        let target = self.m.instantiate_mvars(target);
        let locals = self.m.ctx_fvars(self.m.lctx());
        let mut used: FxHashSet<u32> = FxHashSet::default();
        let mut todo: Vec<u32> = self.fvars_of(target);
        let close = |me: &mut Self, used: &mut FxHashSet<u32>, todo: &mut Vec<u32>| {
            while let Some(x) = todo.pop() {
                let x = me.m.st_ref().fvar_root(x);
                if !used.insert(x) {
                    continue;
                }
                let d = me.m.fdecl(x);
                let (ty, value) = (d.ty, d.val);
                for e in std::iter::once(ty).chain(value) {
                    let e = me.m.instantiate_mvars(e);
                    todo.extend(me.fvars_of(e));
                }
            }
        };
        close(self, &mut used, &mut todo);
        loop {
            let mut grown = false;
            for &x in &locals {
                if used.contains(&self.m.st_ref().fvar_root(x)) {
                    continue;
                }
                let d = self.m.fdecl(x);
                let (ty, value) = (d.ty, d.visible_value());
                let mentions = |me: &mut Self, e: Expr| {
                    let e = me.m.instantiate_mvars(e);
                    me.fvars_of(e).into_iter().any(|y| used.contains(&me.m.st_ref().fvar_root(y)))
                };
                let relevant = (mentions(self, ty) && self.m.is_prop(ty)?) || value.is_some_and(|v| mentions(self, v));
                if relevant {
                    todo.push(x);
                    close(self, &mut used, &mut todo);
                    grown = true;
                }
            }
            if !grown {
                break;
            }
        }
        let drop: Vec<u32> = locals.into_iter().filter(|&x| !used.contains(&self.m.st_ref().fvar_root(x))).collect();
        if drop.is_empty() {
            return Ok(g);
        }
        let outer = self.m.lctx();
        let c = self.m.ctx_erase(outer, &drop);
        self.m.set_lctx(c);
        let new = self.new_goal_of(g, target);
        self.m.set_lctx(outer);
        self.m.assign(g, new);
        Ok(self.mvar_id(new))
    }

    /// `trySolve` of `mkRichHCongr`: a proof of `ty`, equalities that imply one.
    pub(super) fn solve_congr(&mut self, ty: Expr, all_subsingletons: bool) -> R<Option<Expr>> {
        let ctx = self.m.lctx();
        let r = self.observing(|me| {
            me.at_transparency(T::Reducible, |me| {
                let goal = me.m.new_mvar(ty, MKind::Natural);
                let g = me.mvar_id(goal);
                let g = me.cleanup_goal(g)?;
                let g = me.intros(g)?;
                let g = me.subst_eqs(g)?.unwrap_or(g);
                let closed = me.close_by_refl(g)?
                    || me.try_apply_const(g, "HEq.refl", |gs| gs.is_empty())?.is_some()
                    || me.close_by_proof_irrel(g)?
                    || {
                        me.enter_goal(g);
                        let g = me.heq_of_eq(g)?;
                        me.close_by_fast_subsingleton(g)? || (all_subsingletons && me.close_by_subsingleton(g)?)
                    };
                if closed { Ok(me.m.instantiate_mvars(goal)) } else { err("was not able to solve for proof") }
            })
        });
        self.m.set_lctx(ctx);
        r
    }

    /// `mkEqHEq`, and whether it is an `Eq`.
    fn mk_eq_or_heq(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let (at, bt) = (self.m.infer(a)?, self.m.infer(b)?);
        let u = self.m.get_level(at)?;
        Ok(if self.m.is_def_eq(at, bt)? {
            self.mk_const_app("Eq", &[u], &[at, a, b])
        } else {
            self.mk_const_app("HEq", &[u], &[at, a, bt, b])
        })
    }

    /// `mkRichHCongr` with `forceHEq`: the type and the proof of the congruence lemma for functions of the type `fty`.
    fn mk_rich_hcongr(&mut self, fty: Expr, info: &[ParamDeps], fixed_fun: bool, fixed: &[bool]) -> R<(Expr, Expr)> {
        let outer = self.m.lctx();
        let r = self.rich_hcongr(fty, info, fixed_fun, fixed);
        self.m.set_lctx(outer);
        r
    }

    fn rich_hcongr(&mut self, fty: Expr, info: &[ParamDeps], fixed_fun: bool, fixed: &[bool]) -> R<(Expr, Expr)> {
        // `doubleTelescope`.
        let (mut xs, mut ys, mut same) = (Vec::new(), Vec::new(), Vec::new());
        let (mut tx, mut ty) = (fty, fty);
        for i in 0..info.len() {
            (tx, ty) = self.at_transparency(T::Default, |me| Ok((me.m.whnf(tx)?, me.m.whnf(ty)?)))?;
            let (E::Pi(xn, _, xd, xb), E::Pi(yn, _, yd, yb)) = (self.m.st_ref().get(tx), self.m.st_ref().get(ty)) else {
                return err("doubleTelescope: function doesn't have enough parameters");
            };
            let x = self.m.push_local(xn, xd, None, BI::Default, false);
            tx = self.m.st().instantiate1(xb, x);
            let fix = fixed.get(i).copied().unwrap_or(false) && self.m.st_ref().expr_eqv(xd, yd);
            let y = if fix {
                x
            } else {
                let yn = self.m.st().names.append_after(yn, "'");
                self.m.push_local(yn, yd, None, BI::Default, false)
            };
            ty = self.m.st().instantiate1(yb, y);
            xs.push(x);
            ys.push(y);
            same.push(fix);
        }
        let params_only = self.m.lctx();
        let (f_name, f_name2, e_name) = (self.m.n("f"), self.m.n("f'"), self.m.n("e"));
        let f = self.m.push_local(f_name, fty, None, BI::Default, false);
        let f2 = if fixed_fun { f } else { self.m.push_local(f_name2, fty, None, BI::Default, false) };
        let same_f = self.mk_eq(f, f2)?;
        let fe = self.m.push_local(e_name, same_f, None, BI::Default, false);
        // `withNewEqs`.
        let mut eqs: Vec<Pair> = Vec::new();
        for i in 0..xs.len() {
            if same[i] {
                eqs.push(None);
                continue;
            }
            let deps: Vec<(Expr, Expr, Expr)> = info[i].back.iter().filter_map(|&j| eqs[j]).collect();
            let eq = self.mk_eq_or_heq(xs[i], ys[i])?;
            let before: Vec<Expr> = deps.iter().map(|d| d.0).collect();
            let rich = self.m.mk_forall(&before, eq)?;
            let (n, n2) = (self.m.n(&format!("e_{}", i + 1)), self.m.n(&format!("e'_{}", i + 1)));
            let h = self.m.push_local(n, eq, None, BI::Default, false);
            let h2 = self.m.push_local(n2, rich, None, BI::Default, false);
            let values: Vec<Expr> = deps.iter().map(|d| d.2).collect();
            let v = self.m.st().apps(h2, &values);
            eqs.push(Some((h, h2, v)));
        }
        let f_params = if fixed_fun { vec![f] } else { vec![f, f2, fe] };
        let (mut hs, mut values) = (f_params.clone(), f_params.clone());
        for i in 0..xs.len() {
            hs.push(xs[i]);
            values.push(xs[i]);
            if let Some((h, _, v)) = eqs[i] {
                hs.extend([ys[i], h]);
                values.extend([ys[i], v]);
            }
        }
        let (l, r) = (self.m.st().apps(f, &xs), self.m.st().apps(f2, &ys));
        let (lt, rt) = (self.m.infer(l)?, self.m.infer(r)?);
        let u = self.m.get_level(lt)?;
        let conclusion = self.mk_const_app("HEq", &[u], &[lt, l, rt, r]);
        let statement = self.m.mk_forall(&hs, conclusion)?;
        let all = self.m.lctx();
        self.m.set_lctx(params_only);
        let proof = self.solve_congr(statement, false)?;
        self.m.set_lctx(all);
        let Some(proof) = proof else { return err("internal error when constructing congruence lemma proof") };
        // The hypotheses that can be proved already.
        let (mut params, mut solved, mut proofs) = (Vec::new(), Vec::new(), Vec::new());
        for i in 0..xs.len() {
            params.push(xs[i]);
            if let Some((_, h2, _)) = eqs[i] {
                params.push(ys[i]);
                let ty = self.m.infer(h2)?;
                self.m.set_lctx(params_only);
                let p = self.solve_congr(ty, false)?;
                self.m.set_lctx(all);
                match p {
                    Some(p) => {
                        solved.push(h2);
                        proofs.push(p);
                    }
                    None => params.push(h2),
                }
            }
        }
        let body = self.m.st().beta(proof, &values);
        let body = self.m.mk_lambda(&solved, body)?;
        let mut body = self.m.st().apps(body, &proofs);
        // `mkLambdaFVars (usedOnly := true)`.
        for &x in params.iter().rev() {
            let E::FVar(id) = self.m.st_ref().get(x) else { continue };
            if self.expr_depends_on(body, id) {
                body = self.m.mk_lambda(&[x], body)?;
            }
        }
        let proof = self.m.mk_lambda(&f_params, body)?;
        let ty = self.m.infer(proof)?;
        Ok((ty, proof))
    }

    /// `Congr!.plausiblyEqualTypes`.
    fn plausibly_equal_types(&mut self, a: Expr, b: Expr, depth: u32) -> R<bool> {
        if depth == 0 {
            return Ok(false);
        }
        if self.m.is_prop(a)? && self.m.is_prop(b)? {
            return Ok(true);
        }
        let (ta, tb) = (self.m.infer(a)?, self.m.infer(b)?);
        if !self.same_term(ta, tb)? {
            return Ok(false);
        }
        let (a, b) = self.at_transparency(T::Default, |me| Ok((me.m.whnf(a)?, me.m.whnf(b)?)))?;
        let (fa, xs) = self.m.st_ref().app_args(a);
        let (fb, ys) = self.m.st_ref().app_args(b);
        let (xs, ys) = (xs.to_vec(), ys.to_vec());
        if !self.same_term(fa, fb)? {
            return Ok(false);
        }
        for (x, y) in xs.into_iter().zip(ys) {
            if self.is_type_term(x)? && self.is_type_term(y)? && !self.plausibly_equal_types(x, y, depth - 1)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `isType`.
    fn is_type_term(&mut self, e: Expr) -> R<bool> {
        let ty = self.m.infer(e)?;
        if matches!(self.m.st_ref().get(ty), E::Sort(_)) {
            return Ok(true);
        }
        let ty = self.at_transparency(T::Default, |me| me.m.whnf(ty))?;
        Ok(matches!(self.m.st_ref().get(ty), E::Sort(_)))
    }

    /// `applyCongrThm?` under `observing?`.
    fn try_congr_thm(&mut self, g: u32, ty: Expr, proof: Expr) -> R<Option<Goals>> {
        self.enter_goal(g);
        self.observing(|me| me.at_transparency(T::Reducible, |me| me.discarding(|me| me.apply_congr_thm(g, ty, proof))))
    }

    // The passes of `congrPasses!`.

    /// `userCongr?`.
    fn pass_user_congr(&mut self, g: u32) -> R<Option<Goals>> {
        let ty = self.target_r(g)?;
        let iff = self.m.n("Iff");
        let sides = match self.eq_two_sides(ty) {
            Some(sides) => sides,
            None => match self.match_app(ty, iff, 2) {
                Some(a) => (a[0], a[1]),
                None => return Ok(None),
            },
        };
        for side in [sides.0, sides.1] {
            let side = self.cleanup_annotations(side);
            let (f, args) = self.m.st_ref().app_args(side);
            if args.is_empty() {
                continue;
            }
            let Some(f) = self.m.st_ref().const_name(f) else { continue };
            for thm in self.m.info().congr_theorems(f).unwrap_or_default() {
                let proof = self.const_fresh(thm.name);
                let ty = self.m.infer(proof)?;
                if let Some(goals) = self.try_congr_thm(g, ty, proof)? {
                    return Ok(Some(goals));
                }
            }
        }
        Ok(None)
    }

    /// `smartHCongr?`.
    fn pass_smart_hcongr(&mut self, cfg: Config, g: u32) -> R<Option<Goals>> {
        let saved = self.save_elab();
        let found = self.smart_hcongr(cfg, g)?;
        if found.is_none() {
            self.restore_elab(&saved);
        }
        Ok(found)
    }

    fn smart_hcongr(&mut self, cfg: Config, g: u32) -> R<Option<Goals>> {
        self.enter_goal(g);
        let g = self.eq_of_heq(g)?;
        let ty = self.target_r(g)?;
        let Some([_, lhs, _, rhs]) = self.heq_sides(ty) else { return Ok(None) };
        if let Some(goals) = self.smart_hcongr_loop(cfg, g, lhs, rhs, &mut Vec::new())? {
            return Ok(Some(goals));
        }
        for side in [lhs, rhs] {
            if let Some(goals) = self.smart_hcongr_side(g, side)? {
                return Ok(Some(goals));
            }
        }
        Ok(None)
    }

    /// `loop`: `args` are the arguments taken off both sides, the last one first.
    fn smart_hcongr_loop(&mut self, cfg: Config, g: u32, lhs: Expr, rhs: Expr, args: &mut Vec<(Expr, Expr)>) -> R<Option<Goals>> {
        let (lhs, rhs) = (self.cleanup_annotations(lhs), self.cleanup_annotations(rhs));
        let (E::App(f, a), E::App(f2, b)) = (self.m.st_ref().get(lhs), self.m.st_ref().get(rhs)) else { return Ok(None) };
        args.push((a, b));
        let n = args.len();
        let deeper = self.smart_hcongr_loop(cfg, g, f, f2, args)?;
        args.truncate(n);
        if deeper.is_some() {
            return Ok(deeper);
        }
        self.enter_goal(g);
        let (ft, ft2) = (self.m.infer(f)?, self.m.infer(f2)?);
        if !self.same_term(ft, ft2)? {
            return Ok(None);
        }
        let fixed_fun = self.at_transparency(T::Reducible, |me| me.same_term(f, f2))?;
        if cfg.same_fun && !fixed_fun {
            return Ok(None);
        }
        let info = self.param_deps(f, n)?;
        let mut fixed = Vec::new();
        for (&(l, r), p) in args.iter().rev().zip(info.iter()) {
            if (!p.explicit || p.fwd) && self.is_type_term(l)? && !self.plausibly_equal_types(l, r, 5)? {
                fixed.push(true);
                continue;
            }
            fixed.push(self.at_transparency(T::Reducible, |me| me.same_term(l, r))?);
        }
        let (ty, proof) = self.mk_rich_hcongr(ft, &info, fixed_fun, &fixed)?;
        let fs = if fixed_fun { vec![f] } else { vec![f, f2] };
        let (ty, proof) = self.lemma_at(ty, proof, &fs)?;
        self.try_congr_thm(g, ty, proof)
    }

    /// A lemma with its first arguments given.
    fn lemma_at(&mut self, mut ty: Expr, proof: Expr, args: &[Expr]) -> R<(Expr, Expr)> {
        for &a in args {
            let E::Pi(_, _, _, b) = self.m.st_ref().get(ty) else { return err("a congruence lemma without parameters") };
            ty = self.m.st().instantiate1(b, a);
        }
        Ok((ty, self.m.st().beta(proof, args)))
    }

    /// `forSide`.
    fn smart_hcongr_side(&mut self, g: u32, side: Expr) -> R<Option<Goals>> {
        self.enter_goal(g);
        let side = self.cleanup_annotations(side);
        let (f, args) = self.m.st_ref().app_args(side);
        let args = args.to_vec();
        if args.is_empty() {
            return Ok(None);
        }
        let info = self.param_deps(f, args.len())?;
        let mut fixed = Vec::new();
        for (p, &a) in info.iter().zip(&args) {
            fixed.push(!p.is_prop && self.is_type_term(a)? && (!p.explicit || p.fwd));
        }
        let ft = self.m.infer(f)?;
        let (ty, proof) = self.mk_rich_hcongr(ft, &info, true, &fixed)?;
        let (ty, proof) = self.lemma_at(ty, proof, &[f])?;
        self.try_congr_thm(g, ty, proof)
    }

    /// `subsingletonHelim?`.
    fn pass_subsingleton_helim(&mut self, g: u32) -> R<Option<Goals>> {
        let ty = self.target_r(g)?;
        let Some([a, l, b, r]) = self.heq_sides(ty) else { return Ok(None) };
        self.observing(|me| {
            let types = me.mk_eq(a, b)?;
            let tag = me.m.mdecl(g).user_name;
            let eq = me.m.new_mvar_named(types, MKind::SyntheticOpaque, tag);
            let helim = "Lean.Meta.FastSubsingleton.helim";
            let mut proof = me.observing(|me| me.with_fast_subsingletons(|me| me.mk_app_m(helim, &[eq, l, r])))?;
            if proof.is_none() {
                let symm = me.mk_app_m("Eq.symm", &[eq])?;
                proof = me.observing(|me| {
                    me.with_fast_subsingletons(|me| {
                        let p = me.mk_app_m(helim, &[symm, r, l])?;
                        me.mk_app_m("HEq.symm", &[p])
                    })
                })?;
            }
            let Some(proof) = proof else { return err("no subsingleton") };
            me.enter_goal(g);
            me.m.assign(g, proof);
            Ok(vec![me.mvar_id(eq)])
        })
    }

    /// `obviousFunext?` and `obviousHfunext?`.
    fn pass_funext(&mut self, g: u32, heterogeneous: bool) -> R<Option<Goals>> {
        let ty = self.target_r(g)?;
        let sides = if heterogeneous { self.heq_sides(ty).map(|a| (a[1], a[3])) } else { self.eq_two_sides(ty) };
        let Some((l, r)) = sides else { return Ok(None) };
        let (l, r) = (self.cleanup_annotations(l), self.cleanup_annotations(r));
        let lambda = |me: &Self, e: Expr| matches!(me.m.st_ref().get(e), E::Lam(..));
        if !lambda(self, l) && !lambda(self, r) {
            return Ok(None);
        }
        self.try_apply_const(g, if heterogeneous { "Function.hfunext" } else { "funext" }, |_| true)
    }

    /// The name of the private declaration `name` of a module of Mathlib.
    fn library_private(&mut self, module: &str, name: &str) -> crate::name::Name {
        let names = &mut self.m.st().names;
        let private = names.of("_private");
        let mut at = private;
        for part in module.split('.') {
            at = names.str(at, part);
        }
        at = names.num(at, 0);
        for part in name.split('.') {
            at = names.str(at, part);
        }
        at
    }

    fn try_apply_private(&mut self, g: u32, name: &str, accept: impl FnOnce(&Goals) -> bool) -> R<Option<Goals>> {
        let name = self.library_private("Mathlib.Tactic.CongrExclamation", name);
        self.enter_goal(g);
        self.observing(|me| {
            let e = me.const_fresh(name);
            let goals = me.discarding(|me| me.apply_core(g, e))?;
            if accept(&goals) { Ok(goals) } else { err("unexpected number of goals") }
        })
    }

    /// `congrCore!`.
    fn congr_core_bang(&mut self, cfg: Config, g: u32) -> R<Option<Goals>> {
        let saved = self.save_elab();
        let g = self.lift_refl_to_eq(g)?;
        for pass in 0..8 {
            let found = match pass {
                0 => self.pass_user_congr(g)?,
                1 => self.pass_smart_hcongr(cfg, g)?,
                2 => self.pass_subsingleton_helim(g)?,
                3 => self.at_transparency(T::Reducible, |me| me.try_apply_const(g, "lawful_beq_subsingleton", |_| true))?,
                4 => self.pass_funext(g, false)?,
                5 => self.pass_funext(g, true)?,
                6 => self.try_apply_private(g, "implies_congr'", |gs| gs.len() == 2)?,
                _ => self.at_transparency(T::Reducible, |me| me.try_apply_const(g, "pi_congr", |_| true))?,
            };
            if found.is_some() {
                return Ok(found);
            }
        }
        self.restore_elab(&saved);
        Ok(None)
    }

    /// `liftReflToEq`: an equality for a goal of a reflexive relation.
    pub(super) fn lift_refl_to_eq(&mut self, g: u32) -> R<u32> {
        let ty = self.target_r(g)?;
        let E::App(f, _) = self.m.st_ref().get(ty) else { return Ok(g) };
        let E::App(rel, _) = self.m.st_ref().get(f) else { return Ok(g) };
        let head = self.m.st_ref().app_fn(rel);
        if self.m.st_ref().is_const_of(head, self.m.k().eq) {
            return Ok(g);
        }
        for lemma in self.matching_refl_lemmas(rel)? {
            let found = self.observing(|me| {
                let name = me.m.n("Mathlib.Tactic.rel_of_eq_and_refl");
                let e = me.const_fresh(name);
                let goals = me.discarding(|me| me.apply_core(g, e))?;
                let [eq, refl] = goals[..] else { return err("unexpected number of goals") };
                let e = me.const_fresh(lemma);
                if !me.discarding(|me| me.apply_core(refl, e))?.is_empty() {
                    return err("unexpected number of goals");
                }
                Ok(eq)
            })?;
            if let Some(eq) = found {
                return Ok(eq);
            }
        }
        Ok(g)
    }

    /// `introsClean`.
    fn intros_clean(&mut self, st: &mut State, g: u32) -> R<Goals> {
        let ty = self.target_r(g)?;
        if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
            return Ok(vec![g]);
        }
        let mut g = g;
        for lemma in ["heq_imp_of_eq_imp", "eq_imp_of_iff_imp"] {
            if let Some(goals) = self.at_transparency(T::Reducible, |me| me.try_apply_private(g, lemma, |gs| gs.len() == 1))? {
                g = goals[0];
            }
        }
        let ty = self.target_r(g)?;
        if let E::Pi(_, _, dom, body) = self.m.st_ref().get(ty)
            && !self.m.st_ref().has_loose_bvar(body, 0)
            && (self.is_trivial_hyp(dom)? || self.is_known_hyp(dom))
        {
            let new = self.new_goal_of(g, body);
            let v = self.m.st().lam(crate::name::Name::ANON, BI::Default, dom, new);
            self.m.assign(g, v);
            let new = self.mvar_id(new);
            return self.intros_clean(st, new);
        }
        if let Some(pattern) = st.patterns.pop_front() {
            let pats: Vec<Pat> = self.expand_rintro_patterns(&[pattern], None)?;
            let mut out = Vec::new();
            for g in self.rintro(g, &pats)? {
                out.extend(self.intros_clean(st, g)?);
            }
            return Ok(out);
        }
        let g = self.intro1(g, None)?;
        self.intros_clean(st, g)
    }

    fn is_known_hyp(&mut self, dom: Expr) -> bool {
        self.m.ctx_fvars(self.m.lctx()).into_iter().any(|x| {
            let ty = self.m.fdecl(x).ty;
            let ty = self.m.instantiate_mvars(ty);
            self.m.st_ref().expr_eqv(ty, dom)
        })
    }

    /// `isTrivialType`.
    fn is_trivial_hyp(&mut self, ty: Expr) -> R<bool> {
        if !self.m.is_prop(ty)? {
            return Ok(false);
        }
        let ty = self.m.instantiate_mvars(ty);
        let iff = self.m.n("Iff");
        let pairs: Vec<(Expr, Expr)> = if let Some(s) = self.eq_two_sides(ty) {
            vec![s]
        } else if let Some(a) = self.match_app(ty, iff, 2) {
            vec![(a[0], a[1])]
        } else if let Some([a, l, b, r]) = self.heq_sides(ty) {
            vec![(a, b), (l, r)]
        } else {
            return Ok(false);
        };
        Ok(pairs.into_iter().all(|(a, b)| {
            let (a, b) = (self.cleanup_annotations(a), self.cleanup_annotations(b));
            self.m.st_ref().expr_eqv(a, b)
        }))
    }

    /// `preCongr!`: the goal, an equation where it can be one, none when it closed.
    fn pre_congr_bang(&mut self, g: u32) -> R<Option<u32>> {
        self.enter_goal(g);
        let g = self.heq_of_eq(g)?;
        if self.close_by_assumption(g)? {
            return Ok(None);
        }
        let g = self.try_apply_const(g, "iff_of_eq", |gs| gs.len() == 1)?.map_or(g, |gs| gs[0]);
        let old = std::mem::replace(&mut self.m.cfg_mut().assign_synthetic_opaque, true);
        let closed = self.close_by_refl(g);
        self.m.cfg_mut().assign_synthetic_opaque = old;
        if closed? || self.close_by_fast_subsingleton(g)? || self.close_by_proof_irrel(g)? {
            return Ok(None);
        }
        Ok(Some(g))
    }

    /// `postCongr!`.
    fn post_congr_bang(&mut self, cfg: Config, g: u32) -> R<Option<u32>> {
        self.at_transparency(cfg.post, |me| {
            let Some(g) = me.pre_congr_bang(g)? else { return Ok(None) };
            let ty = me.target_r(g)?;
            let mut g = g;
            if let Some((l, _)) = me.eq_two_sides(ty)
                && me.m.is_prop(l)?
                && let Some(goals) = me.try_apply_const(g, "propext", |gs| gs.len() == 1)?
            {
                g = goals[0];
            }
            Ok(if me.close_by_assumption(g)? { None } else { Some(g) })
        })
    }

    fn congr_bang_post(&mut self, cfg: Config, st: &mut State, g: u32) -> R<()> {
        for g in self.intros_clean(st, g)? {
            if let Some(g) = self.post_congr_bang(cfg, g)? {
                st.goals.push(g);
            }
        }
        Ok(())
    }

    fn congr_bang_go(&mut self, cfg: Config, st: &mut State, n: u64, g: u32) -> R<()> {
        for g in self.intros_clean(st, g)? {
            let Some(g) = self.at_transparency(cfg.pre, |me| me.pre_congr_bang(g))? else { continue };
            if n == 0 {
                self.congr_bang_post(cfg, st, g)?;
            } else if let Some(goals) = self.congr_core_bang(cfg, g)? {
                for g in goals {
                    self.with_inc_rec_depth(|me| me.congr_bang_go(cfg, st, n - 1, g))?;
                }
            } else {
                self.congr_bang_post(cfg, st, g)?;
            }
        }
        Ok(())
    }

    /// `congrN!`.  Without a depth Lean takes a bound that grows with the goal, which only a search without end
    /// would reach.
    fn congr_bang(&mut self, cfg: Config, g: u32, depth: Option<u64>, patterns: &[Syntax]) -> R<Goals> {
        let mut st = State { goals: Vec::new(), patterns: patterns.iter().cloned().collect() };
        self.congr_bang_go(cfg, &mut st, depth.unwrap_or(8 * 256), g)?;
        Ok(st.goals)
    }

    /// `MVarId.iffOfEq`.
    pub(super) fn iff_of_eq_goal(&mut self, g: u32) -> R<u32> {
        Ok(self.try_apply_const(g, "iff_of_eq", |gs| gs.len() == 1)?.map_or(g, |gs| gs[0]))
    }

    /// `MVarId.congrN!` as it is without a configuration.
    pub(super) fn congr_n_bang(&mut self, g: u32) -> R<Goals> {
        self.congr_bang(Config { pre: T::Reducible, post: T::Default, same_fun: false }, g, None, &[])
    }

    /// `" using " num` or a numeral alone, the last of the node's parts.
    fn congr_depth(&mut self, stx: &Syntax) -> R<Option<u64>> {
        let Some(num) = stx.args().last() else { return Ok(None) };
        match self.syntax_nat_lit(num) {
            Some(n) => Ok(Some(u64::try_from(n).unwrap_or(u64::MAX))),
            None => err("a numeral expected"),
        }
    }

    /// `congr! cfg n? (with pats)?`.
    pub(in crate::elab) fn tac_congr_bang(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.native_flags(&stx.arg(1), "congr!", [])?;
        let depth = self.congr_depth(&stx.arg(2))?;
        let patterns = stx.arg(3).arg(1);
        let g = self.main_goal_pub(goals)?;
        let cfg = Config { pre: T::Reducible, post: T::Default, same_fun: false };
        let new = self.congr_bang(cfg, g, depth, patterns.args())?;
        goals.splice(0..1, new);
        Ok(())
    }

    /// `elabTermForConvert`: the term, its holes and stuck metavariables as goals.
    fn elab_for_convert(&mut self, g: u32, stx: &Syntax, ty: Expr) -> R<(Expr, Goals)> {
        let mark = self.m.num_mvars() as u32;
        let holes = std::mem::replace(&mut self.holes_as_synthetic_opaque, true);
        let assign = std::mem::replace(&mut self.m.cfg_mut().assign_synthetic_opaque, true);
        let failures = std::mem::replace(&mut self.ignore_tc_failures, true);
        let result = (|| {
            let e = self.with_synthesize_stuck_tc(Postpone::No, true, |me| {
                let e = me.elab_tactic_term(stx, Some(ty), Postpone::Yes)?;
                let et = me.m.infer(e)?;
                if me.m.is_def_eq(et, ty)? { Ok(e) } else { me.throw_type_mismatch("", ty, et, e) }
            })?;
            Ok(self.m.instantiate_mvars(e))
        })();
        self.ignore_tc_failures = failures;
        self.m.cfg_mut().assign_synthetic_opaque = assign;
        self.holes_as_synthetic_opaque = holes;
        let e = result?;
        let parent = self.m.mdecl(g).user_name;
        let suffix = self.m.n("convert");
        let new = self.collect_goal_holes(e, mark, parent, suffix, true)?;
        Ok((e, new))
    }

    /// `MVarId.convert`.
    fn convert_goal(&mut self, g: u32, e: Expr, symm: bool, depth: Option<u64>, cfg: Config, patterns: &[Syntax]) -> R<Goals> {
        let target = self.enter_goal(g);
        let source = self.m.infer(e)?;
        let eq = if symm { self.mk_app_m("Eq", &[source, target])? } else { self.mk_app_m("Eq", &[target, source])? };
        let v = self.m.new_mvar(eq, MKind::Natural);
        let value = self.mk_app_m(if symm { "Eq.mp" } else { "Eq.mpr" }, &[v, e])?;
        self.m.assign(g, value);
        let v = self.mvar_id(v);
        self.congr_bang(cfg, v, depth, patterns)
    }

    fn convert_config(&mut self, stx: &Syntax) -> R<Config> {
        self.native_flags(&stx.arg(2), "convert", [])?;
        let expensive = stx.arg(1).nargs() > 0;
        Ok(Config { pre: T::Instances, post: if expensive { T::Default } else { T::Reducible }, same_fun: !expensive })
    }

    /// The expected type of the term of `convert`: any of the universe of the target.
    fn convert_expected(&mut self, target: Expr) -> R<Expr> {
        let u = self.m.get_level(target)?;
        let sort = self.m.st().sort(u);
        Ok(self.m.new_mvar(sort, MKind::Natural))
    }

    /// `convert !? cfg ←? e (using n)? (with pats)?`.
    pub(in crate::elab) fn tac_convert(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let cfg = self.convert_config(stx)?;
        let depth = self.congr_depth(&stx.arg(5))?;
        let patterns = stx.arg(6).arg(1);
        let g = self.main_goal_pub(goals)?;
        let target = self.enter_goal(g);
        let ty = self.convert_expected(target)?;
        let (e, holes) = self.elab_for_convert(g, &stx.arg(4), ty)?;
        let mut new = self.convert_goal(g, e, stx.arg(3).nargs() > 0, depth, cfg, patterns.args())?;
        new.extend(holes);
        self.prune(&mut new);
        goals.splice(0..1, new);
        Ok(())
    }

    /// `convert_to !? cfg ←? t (using n)? (with pats)? (at loc)?`.
    pub(in crate::elab) fn tac_convert_to(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let cfg = self.convert_config(stx)?;
        let depth = Some(self.congr_depth(&stx.arg(5))?.unwrap_or(1));
        let patterns = stx.arg(6).arg(1);
        let symm = stx.arg(3).nargs() > 0;
        let term = stx.arg(4);
        let loc = if stx.arg(7).nargs() > 0 { self.expand_location(&stx.arg(7)) } else { Location::Targets(Vec::new(), true) };
        self.with_location(
            &loc,
            goals,
            |me, x, goals| {
                let g = me.main_goal_pub(goals)?;
                let target = me.enter_goal(g);
                let Some(x) = x else {
                    let ty = me.convert_expected(target)?;
                    let (id, lparen) = (me.quoted_global("id"), me.hygienic_lparen());
                    let term = me.stx(
                        r#"(Lean.Parser.Term.typeAscription $l (Lean.Parser.Term.app $id (null (Lean.Parser.Term.syntheticHole "?" (Lean.Parser.Term.hole "_")))) ":" (null $t) ")")"#,
                        &[("l", Bind::One(lparen)), ("id", Bind::One(id)), ("t", Bind::One(term.clone()))],
                    );
                    let (e, holes) = me.elab_for_convert(g, &term, ty)?;
                    let mut new = me.convert_goal(g, e, symm, depth, cfg, patterns.args())?;
                    new.extend(holes);
                    me.prune(&mut new);
                    goals.splice(0..1, new);
                    return Ok(());
                };
                let old = me.m.fdecl(x).ty;
                let sort = me.m.infer(old)?;
                let (new_ty, holes) = me.elab_for_convert(g, &term, sort)?;
                let eq = if symm { me.mk_app_m("Eq", &[new_ty, old])? } else { me.mk_app_m("Eq", &[old, new_ty])? };
                let v = me.m.new_mvar(eq, MKind::Natural);
                let proof = if symm { me.mk_app_m("Eq.symm", &[v])? } else { v };
                me.replace_hyp_eq(g, x, new_ty, proof, holes, goals)?;
                let v = me.mvar_id(v);
                let sides = me.congr_bang(cfg, v, depth, patterns.args())?;
                goals.splice(0..0, sides);
                Ok(())
            },
            |_, _| err("convert_to failed"),
        )
    }
}
