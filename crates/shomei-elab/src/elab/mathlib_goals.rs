//! Tactics that reshape the goal or run others in another form: `wlog` (`Mathlib/Tactic/WLOG.lean`), `lift`
//! (`Mathlib/Tactic/Lift.lean`), `nth_rw` and `nth_rewrite` (`Mathlib/Tactic/NthRewrite.lean`), Lean's
//! `false_or_by_contra` and `fail_if_success`, and Batteries' `exacts`.
use super::Elab;
use super::Postpone;
use super::rcases::Pat;
use super::stx_tmpl::Bind;
use super::tactic::{ApplyConfig, Goals};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{ApplySubject, MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// `fail_if_success tac`.
    pub(super) fn tac_fail_if_success(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let mut failed = false;
        let run = self.backtracking(goals, |me, goals| {
            let (done, lctx, saved) = (me.save_elab(), me.m.lctx(), goals.clone());
            let r = me.without_recover(|me| me.without_err_to_sorry(|me| me.discarding(|me| me.eval_tactic(&stx.arg(1), goals))));
            if let Err(ex) = r {
                ex.into_caught().map_err(crate::meta::Runtime::raise)?;
                failed = true;
                me.restore_elab(&done);
                me.m.set_lctx(lctx);
                *goals = saved;
            }
            Ok(())
        })?;
        run.map_err(crate::meta::Caught::raise)?;
        if failed { Ok(()) } else { err("The tactic provided to `fail_if_success` succeeded but was expected to fail") }
    }

    /// `exacts [e, …]`.
    pub(super) fn tac_exacts(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        for e in stx.arg(2).args().iter().step_by(2) {
            let exact = self.stx(r#"(Lean.Parser.Tactic.exact "exact" $e)"#, &[("e", Bind::One(e.clone()))]);
            self.eval_tactic(&exact, goals)?;
        }
        self.prune(goals);
        if goals.is_empty() { Ok(()) } else { err("unsolved goals") }
    }

    /// Mathlib's `letI` and `haveI`, which run Lean's own and look at the goal for a linter.
    pub(super) fn tac_let_i(&mut self, stx: &Syntax, kind: &'static str, goals: &mut Goals) -> R<()> {
        let kind = self.m.st().names.of(kind);
        let args = vec![stx.arg(0).clone().quoted_at(stx.synth_info()), stx.arg(1), stx.arg(2)];
        self.eval_tactic(&Syntax::node(kind, args).quoted_at(stx.synth_info()), goals)
    }

    /// `apply t at h` (`Mathlib/Tactic/ApplyAt.lean`): `h` replaced by what `t` makes of it.
    pub(super) fn tac_apply_at(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let new = self.with_synthesize(|me| {
            me.enter_goal(g);
            let f = me.elab_term_for_apply(&stx.arg(1), Postpone::Yes)?;
            let name = stx.arg(3).ident_name();
            let lctx = me.m.lctx();
            let found = me.m.ctx_fvars(lctx).into_iter().rev().find(|&x| Some(me.m.local_name(lctx, x)) == name);
            let Some(h) = found else { return err("Identifier not found") };
            let hx = me.m.st().fvar(h);
            let want = me.m.infer(hx)?;
            // `forallMetaTelescopeReducingUntilDefEq`.
            let mut out = me.m.infer(f)?;
            let (mut mvs, mut bis) = (Vec::new(), Vec::new());
            loop {
                let (ms, bs, rest) = me.meta_telescope(out, 1)?;
                let &[mv] = &ms[..] else { return err("no parameter of the type of the hypothesis") };
                mvs.push(mv);
                bis.extend(bs);
                out = rest;
                let ty = me.m.infer(mv)?;
                if me.m.is_def_eq(ty, want)? {
                    break;
                }
            }
            for (&mv, &bi) in mvs.iter().zip(&bis) {
                let id = me.mvar_id(mv);
                if bi != BI::Inst || me.m.is_assigned(id) {
                    continue;
                }
                let ty = me.m.infer(mv)?;
                match me.m.synth_instance(ty) {
                    Ok(Some(inst)) => me.m.assign(id, inst),
                    Ok(None) => {}
                    Err(ex) => drop(ex.into_caught().map_err(crate::meta::Runtime::raise)?),
                }
            }
            mvs.pop();
            let args: Vec<Option<Expr>> = mvs.iter().copied().chain([hx]).map(Some).collect();
            let proof = me.mk_app_opt_m_term(f, &args)?;
            let ty = me.m.infer(proof)?;
            let user = me.m.local_name(lctx, h);
            let g = me.assert_hyp(g, user, ty, proof)?;
            let (_, g) = me.intro_n(g, 1, &[], false, true)?;
            me.enter_goal(g);
            let g = me.try_clear(g, h);
            let mut new = vec![g];
            new.extend(mvs.iter().map(|&m| me.mvar_id(m)));
            Ok(new)
        })?;
        goals.splice(0..1, new);
        self.prune(goals);
        Ok(())
    }

    /// `nth_rw cfg n… rules loc` and `nth_rewrite`: `rw cfg (occs := .pos [n, …]) rules loc`.
    pub(super) fn tac_nth_rewrite(&mut self, stx: &Syntax, rfl: bool, goals: &mut Goals) -> R<()> {
        let n = stx.nargs();
        let (nums, rules, loc) = (stx.arg(n - 3), stx.arg(n - 2), stx.arg(n - 1));
        let mut list = Vec::new();
        for num in nums.args() {
            if !list.is_empty() {
                list.push(Syntax::atom(","));
            }
            list.push(num.clone());
        }
        let (occs, pos) = (self.m.n("occs"), self.m.n("pos"));
        let occs = self.stx(
            r#"(Lean.Parser.Tactic.configItem (Lean.Parser.Tactic.valConfigItem "(" $occs ":=" (Lean.Parser.Term.app (Lean.Parser.Term.dotIdent "." $pos) (null (term[_] "[" (null $list*) "]"))) ")"))"#,
            &[("occs", Bind::One(Syntax::ident(occs))), ("pos", Bind::One(Syntax::ident(pos))), ("list", Bind::Many(list))],
        );
        let mut items = stx.arg(1).arg(0).args().to_vec();
        items.push(occs);
        let template = if rfl {
            r#"(Lean.Parser.Tactic.rwSeq "rw" (Lean.Parser.Tactic.optConfig (null $items*)) $rules $loc)"#
        } else {
            r#"(Lean.Parser.Tactic.rewriteSeq "rewrite" (Lean.Parser.Tactic.optConfig (null $items*)) $rules $loc)"#
        };
        let rw = self.stx(template, &[("items", Bind::Many(items)), ("rules", Bind::One(rules)), ("loc", Bind::One(loc))]);
        self.eval_tactic(&rw, goals)
    }

    /// `falseOrByContra` without a choice of the instance.
    pub(super) fn tac_false_or_by_contra(&mut self, goals: &mut Goals) -> R<()> {
        let mut g = self.main_goal(goals)?;
        let left = loop {
            let ty = self.enter_goal(g);
            let ty = self.m.whnf_r(ty)?;
            let f = self.m.st_ref().app_fn(ty);
            let head = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c).to_string());
            if head.as_deref() == Some("False") {
                break Some(g);
            }
            if head.as_deref() == Some("Not") || matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                g = self.at_transparency(T::Default, |me| me.intro_n(g, 1, &[], false, true))?.1;
                continue;
            }
            let apply = |me: &mut Self, name: &str| {
                let c = me.m.n(name);
                let c = me.const_fresh(c);
                me.apply_core_cfg(g, c, ApplyConfig::default(), ApplySubject::Term)
            };
            if self.m.is_prop(ty)? {
                let new = match self.caught(|me| apply(me, "Decidable.byContradiction"))? {
                    Some(new) => new,
                    None => apply(self, "Classical.byContradiction")?,
                };
                break match new.first() {
                    Some(&g) => Some(self.intro_n(g, 1, &[], false, false)?.1),
                    None => None,
                };
            }
            break apply(self, "False.elim")?.first().copied();
        };
        goals.splice(0..1, left);
        Ok(())
    }

    // `wlog`.

    /// `MVarId.wlog`: the goal with `¬p`, its hypothesis of that type, and the goal with `p`.
    fn wlog(&mut self, g: u32, h: Option<Name>, p: Expr, xs: Option<&[Syntax]>, name: Name) -> R<(u32, u32, u32)> {
        self.enter_goal(g);
        let lctx = self.m.lctx();
        let xs = match xs {
            None => self.local_hyps(),
            Some(xs) => xs.iter().map(|x| self.location_fvar(x)).collect::<R<_>>()?,
        };
        let given = h;
        let h = h.unwrap_or_else(|| self.m.n("h"));
        let target = self.m.mdecl(g).ty;
        // The goal `∀ xs, p → target` in the context without `xs`, which is also what proves `name`.
        let claim = self.m.st().pi(h, BI::Default, p, target);
        let claim = self.m.new_mvar(claim, MKind::SyntheticOpaque);
        let claim = self.mvar_id(claim);
        let (reverted, with_p) = self.revert(claim, &xs, false)?;
        self.m.set_lctx(lctx);
        let claim_ty = self.m.mdecl(with_p).ty;
        let proof = self.m.st().mvar(with_p);
        let reduction = self.assert_hyp(g, name, claim_ty, proof)?;
        let (claim, reduction) = self.intro_n(reduction, 1, &[], false, true)?;
        let (_, with_p) = self.intro_n(with_p, reverted.len(), &[], false, true)?;
        let (_, with_p) = self.intro_n(with_p, 1, &[], false, given.is_some())?;
        // `byCases`.
        self.enter_goal(reduction);
        let h = if given.is_some() { h } else { self.inaccessible(h) };
        let target = self.m.mdecl(reduction).ty;
        if !self.m.is_prop(target)? {
            return err("Goal is not a proposition");
        }
        let tag = self.m.mdecl(reduction).user_name;
        let not = self.mk_const_app("Not", &[], &[p]);
        let mut parts = Vec::new();
        for (prop, case) in [(p, "isTrue"), (not, "isFalse")] {
            let ty = self.m.st().pi(h, BI::Default, prop, target);
            let case = self.m.n(case);
            let tag = self.m.st_ref().names.append(tag, case);
            parts.push(self.m.new_mvar_named(ty, MKind::SyntheticOpaque, tag));
        }
        let cases = self.mk_const_app("Classical.byCases", &[], &[p, target, parts[0], parts[1]]);
        self.m.assign(reduction, cases);
        let (easy, hard) = (self.mvar_id(parts[0]), self.mvar_id(parts[1]));
        let (hp, easy) = self.intro_n(easy, 1, &[], false, true)?;
        let (not_p, hard) = self.intro_n(hard, 1, &[], false, true)?;
        self.enter_goal(easy);
        let mut proof = self.m.st().fvar(claim[0]);
        for x in reverted {
            if self.m.fdecl(x).visible_value().is_none() {
                let x = self.m.st().fvar(x);
                proof = self.m.st().app(proof, x);
            }
        }
        let hp = self.m.st().fvar(hp[0]);
        let proof = self.m.st().app(proof, hp);
        let proof = self.m.instantiate_mvars(proof);
        self.m.assign(easy, proof);
        Ok((hard, not_p[0], with_p))
    }

    /// `wlog h : p (generalizing xs)? (with H)?`, and `wlog!`, which has a configuration first.
    pub(super) fn tac_wlog(&mut self, stx: &Syntax, push: bool, goals: &mut Goals) -> R<()> {
        let at = 1 + usize::from(push);
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let ident = |x: &Syntax| if x.is_ident() { x.ident_name() } else { x.arg(0).ident_name() };
        let h = ident(&stx.arg(at));
        let name = if stx.arg(at + 4).nargs() > 0 { ident(&stx.arg(at + 4).arg(1)) } else { None };
        if stx.arg(at + 4).nargs() > 0 && name.is_none() {
            return err("unsupported syntax");
        }
        let name = name.unwrap_or_else(|| self.m.n("this"));
        let p = self.elab_type(&stx.arg(at + 2))?;
        let general = stx.arg(at + 3);
        let xs: Option<Vec<Syntax>> = (general.nargs() > 0).then(|| general.arg(1).args().to_vec());
        let (reduction, not_p, with_p) = self.wlog(g, h, p, xs.as_deref(), name)?;
        goals.splice(0..1, [reduction, with_p]);
        if push {
            self.enter_goal(reduction);
            let lctx = self.m.lctx();
            let not_p = self.m.local_name(lctx, not_p);
            let loc = self.stx(
                r#"(null (Lean.Parser.Tactic.location "at" (Lean.Parser.Tactic.locationHyp (null $h))))"#,
                &[("h", Bind::One(Syntax::ident(not_p)))],
            );
            self.tac_push_neg(&stx.arg(1), &loc, true, goals)?;
        }
        Ok(())
    }

    // `lift`.

    /// `simp -failIfUnchanged only [← h] (at x)?`.
    pub(super) fn lift_simp(&mut self, h: &Syntax, x: Option<Name>, goals: &mut Goals) -> R<()> {
        let loc = match x {
            None => Syntax::node(self.k.null, vec![]),
            Some(x) => self.stx(
                r#"(null (Lean.Parser.Tactic.location "at" (Lean.Parser.Tactic.locationHyp (null $x))))"#,
                &[("x", Bind::One(Syntax::ident(x)))],
            ),
        };
        let field = self.m.n("failIfUnchanged");
        let simp = self.stx(
            r#"(Lean.Parser.Tactic.simp "simp" (Lean.Parser.Tactic.optConfig (null (Lean.Parser.Tactic.configItem (Lean.Parser.Tactic.negConfigItem "-" $field))))
              (null) (null "only") (null "[" (null (Lean.Parser.Tactic.simpLemma (null) (null "←") $h)) "]") $loc)"#,
            &[("field", Bind::One(Syntax::ident(field))), ("h", Bind::One(h.clone())), ("loc", Bind::One(loc))],
        );
        self.eval_tactic(&simp, goals)
    }

    /// `lift e to t (using h)? (with x (hx)? (hp)?)?`.
    pub(super) fn tac_lift(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let using = (stx.arg(4).nargs() > 0).then(|| stx.arg(4).arg(1));
        let with = stx.arg(5);
        let var = (with.nargs() > 0).then(|| with.arg(1).ident_name()).flatten();
        let optional = |i: usize| {
            let x = with.arg(i);
            if x.is_ident() { Some(x) } else if x.nargs() > 0 { Some(x.arg(x.nargs() - 1)) } else { None }
        };
        let (eq, kept) = if with.nargs() > 0 { (optional(2), optional(3)) } else { (None, None) };
        let rfl = self.m.n("rfl");
        let eq = eq.and_then(|x| x.ident_name()).unwrap_or(rfl);
        let keep = match (&using, &kept) {
            (Some(h), Some(k)) => h.is_ident() && h.ident_name() == k.ident_name(),
            _ => false,
        };
        let e = self.elab_tactic_term(&stx.arg(1), None, Postpone::No)?;
        let target = self.enter_goal(g);
        if !self.m.is_prop(target)? {
            return err("lift tactic failed. Tactic is only applicable when the target is a proposition.");
        }
        let name = match (var, self.m.st_ref().get(e)) {
            (Some(name), _) => name,
            (None, E::FVar(x)) => self.m.local_name(self.m.lctx(), x),
            _ => return err("lift tactic failed. When lifting an expression, a new variable name must be given"),
        };
        let new_ty = self.elab_type(&stx.arg(3))?;
        // `Lift.getInst`.
        let old_ty = self.m.infer(e)?;
        let a = self.m.n("a");
        let prop = self.m.st().sort(crate::level::LevelStore::ZERO);
        let coe_ty = self.m.st().pi(a, BI::Default, new_ty, old_ty);
        let cond_ty = self.m.st().pi(a, BI::Default, old_ty, prop);
        let (coe, cond) = (self.m.new_mvar(coe_ty, MKind::Natural), self.m.new_mvar(cond_ty, MKind::Natural));
        let class = self.mk_app_m("CanLift", &[old_ty, new_ty, coe, cond])?;
        let Some(inst) = self.m.synth_instance(class)? else { return err("failed to synthesize a `CanLift` instance") };
        let [cond, coe, inst] = [cond, coe, inst].map(|e| self.m.instantiate_mvars(e));
        let side = self.m.st().beta(cond, &[e]);
        let proof = match &using {
            Some(h) => self.elab_term_ensuring(h, side)?,
            None => self.m.new_mvar(side, MKind::Natural),
        };
        let lemma = self.m.n("CanLift.prf");
        let lifted = self.mk_app_opt_m(lemma, &[None, Some(new_ty), Some(coe), Some(cond), Some(inst), Some(e), Some(proof)])?;
        let lifted = self.m.instantiate_mvars(lifted);
        let lifted = self.expr_to_syntax(lifted)?;
        let hidden = var.is_some() && eq == rfl;
        let eq = if hidden {
            let tmp = self.m.n("tmpVar");
            let lctx = self.m.lctx();
            let used: Vec<Name> = self.m.ctx_fvars(lctx).into_iter().map(|x| self.m.local_name(lctx, x)).collect();
            self.unused_name(tmp, &used)
        } else {
            eq
        };
        let names: Vec<Name> = {
            let lctx = self.m.lctx();
            self.m.ctx_fvars(lctx).into_iter().map(|x| self.m.local_name(lctx, x)).collect()
        };
        let new = self.rcases_targets(g, &[(None, lifted)], Pat::Tuple(vec![Pat::One(name), Pat::One(eq)]))?;
        goals.splice(0..1, new);
        let h = Syntax::ident(eq);
        if var.is_some() {
            for x in names.into_iter().filter(|&x| x != eq) {
                self.lift_simp(&h, Some(x), goals)?;
            }
            self.lift_simp(&h, None, goals)?;
        }
        if hidden {
            let clear = self.stx(r#"(Lean.Parser.Tactic.clear "clear" (null $h))"#, &[("h", Bind::One(h))]);
            self.eval_tactic(&clear, goals)?;
        }
        if let Some(h) = &using
            && !keep
            && matches!(self.m.st_ref().get(proof), E::FVar(_))
        {
            let clear = self.stx(r#"(Lean.Parser.Tactic.clear "clear" (null $h))"#, &[("h", Bind::One(h.clone()))]);
            self.try_tactic(&clear, goals)?;
        }
        if using.is_none() {
            goals.insert(0, self.mvar_id(proof));
        }
        Ok(())
    }
}
