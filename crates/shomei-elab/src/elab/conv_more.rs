//! More conv tactics of Lean (`reduce`, `zeta`, `clear`, `delta`, `dsimp`, `norm_cast`) and of Mathlib
//! (`push`, `push_neg`).
use super::Elab;
use super::simp_args::SimpKind;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{R, err};
use crate::syntax::Syntax;
use rustc_hash::FxHashMap;

impl<C: Core> Elab<C> {
    /// The conv tactic `kind` (without its namespace), when it is one of this file.
    pub(super) fn conv_more(&mut self, kind: &str, stx: &Syntax, goals: &mut Goals) -> Option<R<()>> {
        Some(match kind {
            "reduce" => self.conv_change(goals, |me, e| me.meta_reduce(e, &mut FxHashMap::default())),
            "zeta" => self.conv_change(goals, |me, e| me.meta_zeta_reduce(e, &mut FxHashMap::default())),
            "delta" => self.conv_delta(stx, goals),
            "dsimp" => self.conv_dsimp(stx, goals),
            "clear" => self.conv_clear(stx, goals),
            "normCast" => self.conv_norm_cast(goals),
            _ => return None,
        })
    }

    /// `push cfg (disch := …)? head` as a conv tactic.
    pub(super) fn conv_push(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (lhs, _) = self.conv_sides(g)?;
        let r = self.push_term(&stx.arg(1), &stx.arg(2), Some(&stx.arg(3)), lhs)?;
        self.conv_apply_simp(r, goals)
    }

    /// `push_neg cfg` as a conv tactic.
    pub(super) fn conv_push_neg(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (lhs, _) = self.conv_sides(g)?;
        let none = Syntax::node(self.k.null, vec![]);
        let r = self.push_term(&stx.arg(1), &none, None, lhs)?;
        self.conv_apply_simp(r, goals)
    }

    /// `withMainContext (changeLhs (← f (← getLhs)))`.
    fn conv_change(&mut self, goals: &mut Goals, f: impl FnOnce(&mut Self, Expr) -> R<Expr>) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (lhs, _) = self.conv_sides(g)?;
        let lhs = f(self, lhs)?;
        self.conv_change_lhs(lhs, goals)
    }

    fn conv_delta(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let mut cs = Vec::new();
        for id in stx.arg(1).args() {
            cs.push(self.realize_global_const_no_overload_with_info(id)?);
        }
        self.conv_change(goals, |me, e| Ok(me.delta_expand(e, &cs, &mut FxHashMap::default())))
    }

    fn conv_dsimp(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.main_goal(goals)?;
        let only = stx.arg(3).nargs() > 0;
        if stx.arg(2).nargs() > 0 {
            return err("Tactic `dsimp` does not support the `discharger` option");
        }
        let mut ctx = self.simp_ctx(only, &stx.arg(1), &stx.arg(4), SimpKind::DSimp, goals)?;
        self.conv_change(goals, |me, e| me.dsimp(&mut ctx, e))
    }

    fn conv_norm_cast(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (lhs, _) = self.conv_sides(g)?;
        let r = self.norm_cast_derive(lhs, Self::norm_cast_default_cfg())?;
        self.conv_apply_simp(r, goals)
    }

    /// `clear h…`: the locals out of the context of the goal, and of that of its `?rhs`.
    fn conv_clear(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let xs = self.local_ids(&stx.arg(1))?;
        let order = self.m.ctx_fvars(self.m.lctx());
        let xs: Vec<u32> = order.into_iter().filter(|x| xs.contains(x)).collect();
        for x in xs.into_iter().rev() {
            let g = goals[0];
            self.enter_goal(g);
            let (lhs, rhs) = self.conv_sides(g)?;
            let rhs = self.m.instantiate_mvars(rhs);
            let E::MVar(r) = self.m.st_ref().get(rhs) else {
                goals[0] = self.clear(g, x)?;
                continue;
            };
            let kind = self.m.mdecl(r).kind;
            let r = self.clear(r, x)?;
            self.m.set_mvar_kind(r, kind);
            self.enter_goal(g);
            let rhs = self.m.st().mvar(r);
            let eq = self.mk_eq(lhs, rhs)?;
            let mark = self.m.n("_lhsGoal");
            let eq = self.mk_annotation(mark, eq);
            let g = self.replace_target_def_eq(g, eq)?;
            goals[0] = self.clear(g, x)?;
        }
        Ok(())
    }

    /// `Lean.Meta.reduce`: weak head normal forms all the way down, but for types, proofs and implicit arguments.
    fn meta_reduce(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let r = self.with_inc_rec_depth(|me| {
            if me.m.is_type(e)? || me.m.is_proof(e)? {
                return Ok(e);
            }
            let e = me.m.whnf(e)?;
            match me.m.st_ref().get(e) {
                E::App(..) => {
                    let (f, mut args) = me.m.st_ref().app_args(e);
                    let f = me.meta_reduce(f, cache)?;
                    let explicit = me.m.fun_info(f, args.len())?.iter().map(|p| p.bi == BI::Default).collect::<Vec<bool>>();
                    for (i, a) in args.iter_mut().enumerate() {
                        if explicit.get(i).copied().unwrap_or(true) {
                            *a = me.meta_reduce(*a, cache)?;
                        }
                    }
                    let succ = me.m.n("Nat.succ");
                    if let ([n], true) = (&args[..], me.m.st_ref().is_const_of(f, succ))
                        && let Some(n) = me.raw_nat_lit(*n)
                    {
                        return Ok(me.m.mk_nat_big(n + 1u32));
                    }
                    Ok(me.m.st().apps(f, &args))
                }
                E::Lam(..) | E::Pi(..) => {
                    let lctx = me.m.lctx();
                    let lambda = matches!(me.m.st_ref().get(e), E::Lam(..));
                    let (mut b, mut xs) = (e, Vec::new());
                    while let (E::Lam(n, bi, t, inner), true) | (E::Pi(n, bi, t, inner), false) = (me.m.st_ref().get(b), lambda) {
                        let t = me.m.st().instantiate_rev(t, &xs);
                        xs.push(me.m.push_local(n, t, None, bi, false));
                        b = inner;
                    }
                    b = me.m.st().instantiate_rev(b, &xs);
                    let b = me.meta_reduce(b, cache);
                    let r = b.and_then(|b| if lambda { me.m.mk_lambda(&xs, b) } else { me.m.mk_forall(&xs, b) });
                    me.m.set_lctx(lctx);
                    r
                }
                E::Proj(s, i, b) => {
                    let b = me.meta_reduce(b, cache)?;
                    Ok(me.m.st().mk(E::Proj(s, i, b)))
                }
                _ => Ok(e),
            }
        })?;
        cache.insert(e, r);
        Ok(r)
    }

    /// `Lean.Meta.zetaReduce`: no `let`s, and the local definitions by their values.
    fn meta_zeta_reduce(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let r = self.with_inc_rec_depth(|me| {
            let (f, args) = me.m.st_ref().app_args(e);
            if let E::FVar(x) = me.m.st_ref().get(f)
                && let Some(v) = me.m.fdecl(x).visible_value()
            {
                let v = me.m.instantiate_mvars(v);
                let e = me.m.st().beta(v, &args);
                return me.meta_zeta_reduce(e, cache);
            }
            let lctx = me.m.lctx();
            match me.m.st_ref().get(e) {
                E::App(..) => {
                    let f = me.meta_zeta_reduce(f, cache)?;
                    let args = args.iter().map(|&a| me.meta_zeta_reduce(a, cache)).collect::<R<Vec<_>>>()?;
                    Ok(me.m.st().apps(f, &args))
                }
                E::MData(d, b) => {
                    let b = me.meta_zeta_reduce(b, cache)?;
                    Ok(me.m.st().mk(E::MData(d, b)))
                }
                E::Proj(s, i, b) => {
                    let b = me.meta_zeta_reduce(b, cache)?;
                    Ok(me.m.st().mk(E::Proj(s, i, b)))
                }
                node @ (E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b)) => {
                    let t = me.meta_zeta_reduce(t, cache)?;
                    let x = me.m.push_local(n, t, None, bi, false);
                    let b = me.m.st().instantiate1(b, x);
                    let r = me.meta_zeta_reduce(b, cache);
                    let r = r.and_then(|b| if matches!(node, E::Lam(..)) { me.m.mk_lambda(&[x], b) } else { me.m.mk_forall(&[x], b) });
                    me.m.set_lctx(lctx);
                    r
                }
                E::Let(n, t, v, b, _) => {
                    let t = me.meta_zeta_reduce(t, cache)?;
                    let v = me.meta_zeta_reduce(v, cache)?;
                    // The values of the `have`s that the traversal passes are seen too.
                    let x = me.m.push_local(n, t, Some(v), BI::Default, false);
                    let id = me.m.fvar_id(x);
                    let b = me.m.st().instantiate1(b, x);
                    let r = me.meta_zeta_reduce(b, cache).and_then(|b| me.m.mk_let_fvars(&[id], b, true));
                    me.m.set_lctx(lctx);
                    r
                }
                _ => Ok(e),
            }
        })?;
        cache.insert(e, r);
        Ok(r)
    }
}
