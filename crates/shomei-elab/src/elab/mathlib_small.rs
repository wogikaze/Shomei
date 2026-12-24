//! Small tactics: Lean's `injections`, `clear_value` and `constructor!`, Batteries' `map_tacs`, and of Mathlib `apply_fun`,
//! `nontriviality`, `congrm`, `borelize`, `beta_reduce`, `clear * -`, `inhabit`, and the `simp`s that move casts (`zify`,
//! `qify`, `rify`).
use super::Elab;
use super::Postpone;
use super::app::Arg;
use super::search::{Assumptions, SearchConfig};
use super::stx_tmpl::Bind;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::{Node, Syntax};

impl<C: Core> Elab<C> {
    /// `injections xs*`.
    pub(super) fn tac_injections(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let _ = target;
        let names: Vec<Option<Name>> = stx.arg(1).args().iter().map(|a| a.ident_name()).collect();
        let locals = self.m.ctx_fvars(self.m.lctx());
        let (new, left) = self.injections_go(5, locals, g, names, &mut Vec::new())?;
        if !left.is_empty() {
            return err("too many identifiers provided");
        }
        match new {
            None => {
                goals.remove(0);
            }
            Some(g) => {
                let mut one = vec![g];
                let _ = self.backtracking(&mut one, |me, gs| me.tac_assumption_pub(gs))?;
                goals.splice(0..1, one);
            }
        }
        Ok(())
    }

    fn injections_go(&mut self, depth: usize, locals: Vec<u32>, g: u32, names: Vec<Option<Name>>, done: &mut Vec<u32>) -> R<(Option<u32>, Vec<Option<Name>>)> {
        if depth == 0 {
            return err("injections: recursion depth exceeded");
        }
        for (i, &x) in locals.iter().enumerate() {
            if done.contains(&x) {
                continue;
            }
            self.enter_goal(g);
            let ty = self.m.fdecl(x).ty;
            let sides = match self.match_eq(ty)? {
                Some((_, l, r)) => Some((l, r)),
                None => self.match_heq(ty)?.map(|(_, l, _, r)| (l, r)),
            };
            let Some((l, r)) = sides else { continue };
            let (l, r) = (self.m.whnf(l)?, self.m.whnf(r)?);
            let raw = |me: &Self, e: Expr| matches!(me.m.st_ref().get(e), E::Nat(_) | E::BigNat(_));
            if raw(self, l) && raw(self, r) {
                continue;
            }
            let rest = &locals[i + 1..];
            let mut one = vec![g];
            let mut result = None;
            let run = self.backtracking(&mut one, |me, _| {
                let Some((g, eqs, left)) = me.injection_named(g, x, names.clone())? else {
                    result = Some((None, names.clone()));
                    return Ok(());
                };
                let mut next = eqs;
                next.extend_from_slice(rest);
                let mut inner = done.clone();
                inner.push(x);
                result = Some(me.injections_go(depth - 1, next, g, left, &mut inner)?);
                Ok(())
            })?;
            if run.is_ok()
                && let Some(r) = result
            {
                return Ok(r);
            }
        }
        Ok((Some(g), names))
    }

    /// `clear_value x… (h : x = v)… *`.
    pub(super) fn tac_clear_value(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (mut xs, mut star, mut hyps) = (Vec::new(), false, Vec::new());
        for arg in stx.arg(1).args() {
            let mut arg = arg.clone();
            if self.last_kind(&arg) == "clearValueArg" {
                arg = arg.arg(0);
            }
            let kind = self.last_kind(&arg);
            if kind == "clearValueStar" {
                if star {
                    return err("Multiple `*` arguments provided.");
                }
                star = true;
                continue;
            }
            let hyp = kind == "clearValueHyp";
            let id = if hyp { arg.arg(3) } else { arg.clone() };
            let x = self.location_fvar(&id)?;
            let Some(value) = self.m.fdecl(x).val else { return err("clear_value: the hypothesis is not a local definition") };
            if xs.contains(&x) {
                return err("clear_value: the hypothesis appears multiple times");
            }
            xs.push(x);
            if hyp {
                let ty = self.m.fdecl(x).ty;
                let mark = self.m.num_mvars() as u32;
                let v = self.elab_term_ensuring(&arg.arg(5), ty)?;
                let old = std::mem::replace(&mut self.m.cfg_mut().assign_synthetic_opaque, true);
                let same = self.m.is_def_eq(value, v);
                self.m.cfg_mut().assign_synthetic_opaque = old;
                if !same? {
                    return err("clear_value: the provided term is not definitionally equal to the value");
                }
                let v = self.m.instantiate_mvars(v);
                if !self.fresh_term_mvars(v, mark).is_empty() {
                    return err("clear_value: don't know how to synthesize a placeholder");
                }
                let name = match arg.arg(1).arg(0).ident_name() {
                    Some(n) => n,
                    None => {
                        let h = self.m.n("h");
                        self.fresh_binder_name_for_tactic(h)
                    }
                };
                let xe = self.m.st().fvar(x);
                let eq = self.mk_eq(xe, v)?;
                let refl = self.mk_eq_refl(xe)?;
                let hint = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[eq, refl]);
                hyps.push((name, eq, hint));
            }
        }
        let mut g = g;
        for (name, eq, value) in hyps {
            self.enter_goal(g);
            g = self.assert_hyp(g, name, eq, value)?;
            g = self.intro_n(g, 1, &[], false, true)?.1;
        }
        self.enter_goal(g);
        let order = self.m.ctx_fvars(self.m.lctx());
        let clear: Vec<u32> = if star { order } else { order.into_iter().filter(|x| xs.contains(x)).collect() };
        let mut cleared = false;
        for x in clear.into_iter().rev() {
            self.enter_goal(g);
            match self.caught(|me| me.clear_value(g, x))? {
                Some(new) => {
                    g = new;
                    cleared = true;
                }
                None if xs.contains(&x) => return err("Tactic `clear_value` failed, the value cannot be cleared."),
                None => {}
            }
        }
        if !cleared {
            return err("Tactic `clear_value` failed to clear any values.");
        }
        goals[0] = g;
        Ok(())
    }

    /// `constructor! cfg`: `constructor cfg +first`.
    pub(super) fn tac_constructor_bang(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let mut items = stx.arg(1).arg(0).args().to_vec();
        let first = Syntax::ident(self.m.n("first"));
        items.push(self.stx(r#"(Lean.Parser.Tactic.configItem (Lean.Parser.Tactic.posConfigItem "+" $first))"#, &[("first", Bind::One(first))]));
        let tac = self.stx(r#"(Lean.Parser.Tactic.constructor "constructor" (Lean.Parser.Tactic.optConfig (null $items*)))"#, &[("items", Bind::Many(items))]);
        self.eval_tactic(&tac, goals)
    }

    /// `map_tacs [t; …]`.
    pub(super) fn tac_map_tacs(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.prune(goals);
        let tacs: Vec<Syntax> = stx.arg(2).args().iter().step_by(2).cloned().collect();
        if tacs.len() != goals.len() {
            return err(if tacs.len() < goals.len() { "not enough tactics" } else { "too many tactics" });
        }
        let mut out = Vec::new();
        for (t, g) in tacs.iter().zip(std::mem::take(goals)) {
            if self.m.is_assigned(g) {
                continue;
            }
            let mut one = vec![g];
            self.eval_tactic(t, &mut one)?;
            self.prune(&mut one);
            out.extend(one);
        }
        *goals = out;
        Ok(())
    }

    /// `beta_reduce (at loc)?`.
    pub(super) fn tac_beta_reduce(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let loc = self.expand_location(&stx.arg(1));
        self.with_location(
            &loc,
            goals,
            |me, x, goals| {
                let g = goals[0];
                goals[0] = match x {
                    Some(x) => {
                        let ty = me.m.fdecl(x).ty;
                        let ty = me.m.instantiate_mvars(ty);
                        let new = me.beta_reduce_all(ty);
                        if new == ty { g } else { me.change_local_decl(g, x, new)? }
                    }
                    None => {
                        let ty = me.goal_type(g);
                        let new = me.beta_reduce_all(ty);
                        me.replace_target_def_eq(g, new)?
                    }
                };
                Ok(())
            },
            |_, _| err("beta_reduce failed"),
        )
    }

    /// `clear * - h…`.
    pub(super) fn tac_clear_except(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let mut g = self.main_goal(goals)?;
        self.enter_goal(g);
        let keep = self.local_ids(&stx.arg(3))?;
        let mut clear = Vec::new();
        for x in self.m.ctx_fvars(self.m.lctx()) {
            let ty = self.m.fdecl(x).ty;
            if !keep.contains(&x) && self.aux_rec_name(x).is_none() && self.m.is_class(ty)?.is_none() {
                clear.push(x);
            }
        }
        for x in clear.into_iter().rev() {
            g = self.try_clear(g, x);
        }
        goals[0] = g;
        Ok(())
    }

    /// `inhabit (h :)? α`.
    pub(super) fn tac_inhabit(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let ty = self.elab_tactic_term(&stx.arg(2), None, Postpone::No)?;
        let u = self.m.get_level(ty)?;
        let (inhabited, nonempty) = (self.mk_const_app("Inhabited", &[u], &[ty]), self.mk_const_app("Nonempty", &[u], &[ty]));
        let Some(pf) = self.m.synth_instance(nonempty)? else { return err("inhabit: failed to synthesize `Nonempty`") };
        let name = stx.arg(1).arg(0).ident_name().unwrap_or_else(|| self.m.n("inhabited_h"));
        let lemma = if self.m.is_prop(ty)? { "Lean.Elab.Tactic.nonempty_prop_to_inhabited" } else { "Lean.Elab.Tactic.nonempty_to_inhabited" };
        let value = self.mk_app_m(lemma, &[ty, pf])?;
        let g = self.assert_hyp(g, name, inhabited, value)?;
        goals[0] = self.intro_n(g, 1, &[], false, true)?.1;
        Ok(())
    }

    // `simp`s of casts.

    /// `zify`, `qify`, `rify`: `simp -decide only [sets…, args…] (at loc)?`.
    pub(super) fn tac_cast_simp(&mut self, stx: &Syntax, sets: &[&str], goals: &mut Goals) -> R<()> {
        let mut args = Vec::new();
        for set in sets {
            let id = Syntax::ident(self.m.n(set));
            args.push(self.stx(r#"(Lean.Parser.Tactic.simpLemma (null) (null) $id)"#, &[("id", Bind::One(id))]));
        }
        args.extend(stx.arg(1).arg(0).arg(1).args().iter().step_by(2).cloned());
        let mut list = Vec::new();
        for a in args {
            if !list.is_empty() {
                list.push(Syntax::atom(","));
            }
            list.push(a);
        }
        let decide = Syntax::ident(self.m.n("decide"));
        let simp = self.stx(
            r#"(Lean.Parser.Tactic.simp "simp" (Lean.Parser.Tactic.optConfig (null (Lean.Parser.Tactic.configItem (Lean.Parser.Tactic.negConfigItem "-" $decide))))
              (null) (null "only") (null "[" (null $list*) "]") $loc)"#,
            &[("decide", Bind::One(decide)), ("list", Bind::Many(list)), ("loc", Bind::One(stx.arg(2)))],
        );
        self.eval_tactic(&simp, goals)
    }

    /// `rw_mod_cast cfg [r, …] (at loc)?`: before each rewriting, `norm_cast at *`.
    pub(super) fn tac_rw_mod_cast(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        for rule in stx.arg(2).arg(1).args().iter().step_by(2) {
            let cast = self.stx(
                r#"(Lean.Parser.Tactic.tacticNorm_cast__ "norm_cast" (Lean.Parser.Tactic.optConfig (null)) (null (Lean.Parser.Tactic.location "at" (Lean.Parser.Tactic.locationWildcard "*"))))"#,
                &[],
            );
            self.eval_tactic(&cast, goals)?;
            let rw = self.stx(
                r#"(Lean.Parser.Tactic.rwSeq "rw" $cfg (Lean.Parser.Tactic.rwRuleSeq "[" (null $rule) "]") $loc)"#,
                &[("cfg", Bind::One(stx.arg(1))), ("rule", Bind::One(rule.clone())), ("loc", Bind::One(stx.arg(3)))],
            );
            self.eval_tactic(&rw, goals)?;
        }
        Ok(())
    }

    // `apply_fun`.

    /// `apply_fun f (at h)? (using P)?`.
    pub(super) fn tac_apply_fun(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let f = stx.arg(1);
        let loc = self.expand_location(&stx.arg(2));
        let using = (stx.arg(3).nargs() > 0).then(|| stx.arg(3).arg(1));
        self.with_location(
            &loc,
            goals,
            |me, x, goals| {
                let g = goals[0];
                let new = match x {
                    Some(x) => me.apply_fun_hyp(&f, using.as_ref(), x, g)?,
                    None => me.apply_fun_target(&f, using.as_ref(), g)?,
                };
                goals.splice(0..1, new);
                me.prune(goals);
                Ok(())
            },
            |_, _| err("apply_fun failed"),
        )
    }

    /// `withCollectingNewGoalsFrom (withoutRecover (runTermElab f)) tag apply_fun`.
    fn apply_fun_term(&mut self, g: u32, f: impl FnOnce(&mut Self) -> R<Expr>) -> R<(Expr, Goals)> {
        let mark = self.m.num_mvars() as u32;
        let e = self.without_recover(|me| me.with_synthesize(f))?;
        let e = self.m.instantiate_mvars(e);
        let (parent, suffix) = (self.m.mdecl(g).user_name, self.m.n("apply_fun"));
        let new = self.collect_goal_holes(e, mark, parent, suffix, false)?;
        Ok((self.m.instantiate_mvars(e), new))
    }

    fn apply_fun_hyp(&mut self, f: &Syntax, using: Option<&Syntax>, h: u32, g: u32) -> R<Goals> {
        let using = match using {
            Some(u) => Some(self.elab_tactic_term(u, None, Postpone::No)?),
            None => None,
        };
        let (name, ty) = {
            let d = self.m.fdecl(h);
            (d.name, d.ty)
        };
        let hx = self.m.st().fvar(h);
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.m.whnf_r(ty)?;
        let (head, args) = self.m.st_ref().app_args(ty);
        let head = self.m.st_ref().const_name(head).map(|c| self.m.st_ref().names.display(c).to_string()).unwrap_or_default();
        // The side condition on `f`: the one given, or a new goal.
        let side = |me: &mut Self, class: &str| -> R<(Expr, Goals)> {
            if let Some(u) = using {
                return Ok((u, vec![]));
            }
            let f = me.elab_term_for_apply(f, Postpone::No)?;
            let ty = me.mk_app_m(class, &[f])?;
            let m = me.m.new_mvar(ty, MKind::Natural);
            Ok((m, vec![me.mvar_id(m)]))
        };
        let (proof, new) = match (head.as_str(), args.len()) {
            ("Eq", 3) => {
                let (eq, new) = self.apply_fun_term(g, |me| {
                    let f = me.elab_term(f, None, true, true)?;
                    let l = me.elab_app_args(f, vec![], vec![Arg::Expr(args[1])], None, false, false, false)?;
                    let r = me.elab_app_args(f, vec![], vec![Arg::Expr(args[2])], None, false, false, false)?;
                    let (lt, rt) = (me.m.infer(l)?, me.m.infer(r)?);
                    if !me.m.is_def_eq(lt, rt)? {
                        return err("In generated equality, right-hand side has another type than expected");
                    }
                    let (l, r) = (me.m.st().head_beta(l), me.m.st().head_beta(r));
                    let eq = me.mk_eq(l, r)?;
                    me.synthesize_using_defaults()?;
                    Ok(me.m.instantiate_mvars(eq))
                })?;
                let m = self.m.new_mvar(eq, MKind::Natural);
                let id = self.mvar_id(m);
                if !self.congr_n_bang(id)?.is_empty() {
                    return err("`apply_fun` could not construct congruence");
                }
                (m, new)
            }
            ("Not", 1) => {
                let p = self.m.whnf_r(args[0])?;
                if self.eq_args(p).is_none() {
                    return err("apply_fun can only handle negations of equality.");
                }
                let (inj, new) = side(self, "Function.Injective")?;
                let ne = self.mk_app_m("Function.Injective.ne", &[inj])?;
                (self.mk_app_m_fn(ne, &[hx])?, new)
            }
            ("LT.lt", _) => {
                let (mono, new) = side(self, "StrictMono")?;
                (self.mk_app_m_fn(mono, &[hx])?, new)
            }
            ("LE.le", _) => {
                let (mono, new) = side(self, "Monotone")?;
                (self.mk_app_m_fn(mono, &[hx])?, new)
            }
            _ => return err("apply_fun can only handle hypotheses of the form `a = b`, `a ≠ b`, `a ≤ b`, `a < b`."),
        };
        let g = self.clear(g, h)?;
        self.enter_goal(g);
        let ty = self.m.infer(proof)?;
        let ty = self.m.instantiate_mvars(ty);
        let g = self.assert_hyp(g, name, ty, proof)?;
        let g = self.intro_n(g, 1, &[], false, true)?.1;
        let mut out = vec![g];
        out.extend(new);
        Ok(out)
    }

    fn apply_fun_target(&mut self, f: &Syntax, using: Option<&Syntax>, g: u32) -> R<Goals> {
        let target = self.enter_goal(g);
        let ty = self.m.whnf_r(target)?;
        let (head, args) = self.m.st_ref().app_args(ty);
        let head = self.m.st_ref().const_name(head).map(|c| self.m.st_ref().names.display(c).to_string()).unwrap_or_default();
        let lemma = match head.as_str() {
            "Not" if args.len() == 1 && self.eq_args(args[0]).is_some() => "ne_of_apply_ne",
            "LE.le" | "GE.ge" => "Mathlib.Tactic.ApplyFun.le_of_le",
            "LT.lt" | "GT.gt" => "Mathlib.Tactic.ApplyFun.lt_of_lt",
            "Eq" if args.len() == 3 => return self.apply_fun_eq(f, using, g),
            _ => return err("`apply_fun` could not apply the function to the main goal."),
        };
        let ty = self.m.new_type_mvar();
        let hole = self.m.new_mvar(ty, MKind::Natural);
        let (proof, new) = self.apply_fun_term(g, |me| {
            let (lemma, h) = (me.quoted_global(lemma), me.expr_to_syntax(hole)?);
            let app = me.app_stx(lemma, vec![f.clone(), h]);
            let e = me.elab_term(&app, Some(target), true, true)?;
            let e = me.ensure_has_type(Some(target), e)?;
            me.synthesize_using_defaults()?;
            Ok(e)
        })?;
        self.m.assign(g, proof);
        let mut out = vec![self.mvar_id(hole)];
        out.extend(new);
        Ok(out)
    }

    fn apply_fun_eq(&mut self, f: &Syntax, using: Option<&Syntax>, g: u32) -> R<Goals> {
        let target = self.goal_type(g);
        let tag = self.m.mdecl(g).user_name;
        let (ty1, ty2) = (self.m.new_type_mvar(), self.m.new_type_mvar());
        let (goal, inj) = (self.m.new_mvar(ty1, MKind::SyntheticOpaque), self.m.new_mvar(ty2, MKind::SyntheticOpaque));
        let (goal_id, inj_id) = (self.mvar_id(goal), self.mvar_id(inj));
        self.m.set_mvar_user_name(goal_id, tag);
        let suffix = self.m.n("inj");
        let inj_tag = super::hygiene::append_tag(&mut self.m.st().names, tag, suffix);
        self.m.set_mvar_user_name(inj_id, inj_tag);
        let later = self.m.new_mvar(target, MKind::Natural);
        let (_, new) = self.apply_fun_term(g, |me| {
            let injective = me.quoted_global("Function.Injective");
            let app = me.app_stx(injective, vec![f.clone()]);
            let class = me.elab_term(&app, None, true, true)?;
            let _ = me.m.is_def_eq(ty2, class)?;
            let proof = me.elab_app_args(inj, vec![], vec![Arg::Expr(goal)], Some(target), false, false, false)?;
            let proof = me.ensure_has_type(Some(target), proof)?;
            let using = match using {
                Some(u) => Some(me.elab_term(u, Some(class), true, true)?),
                None => None,
            };
            let old = std::mem::replace(&mut me.m.cfg_mut().assign_synthetic_opaque, true);
            let r = me.apply_fun_injective(inj, using);
            me.m.cfg_mut().assign_synthetic_opaque = old;
            r?;
            me.synthesize_using_defaults()?;
            let later = me.mvar_id(later);
            me.m.assign(later, proof);
            Ok(class)
        })?;
        self.m.assign(g, later);
        let mut out = vec![goal_id, inj_id];
        out.extend(new);
        Ok(out)
    }

    /// `maybeProveInjective`.
    fn apply_fun_injective(&mut self, inj: Expr, using: Option<Expr>) -> R<()> {
        let id = self.mvar_id(inj);
        if let Some(u) = using {
            if !self.m.is_def_eq(inj, u)? {
                return err("Using clause has another type than expected");
            }
            if !self.m.is_assigned(id) {
                self.m.assign(id, u);
            }
            return Ok(());
        }
        let mut one = vec![id];
        if self.backtracking(&mut one, |me, gs| me.tac_assumption_pub(gs))?.is_ok() {
            return Ok(());
        }
        let _ = self.backtracking(&mut one, |me, _| {
            let lemma = me.m.n("Equiv.injective");
            let lemma = me.const_fresh(lemma);
            if me.apply_core(id, lemma)?.is_empty() { Ok(()) } else { err("apply_fun: goals left") }
        })?;
        Ok(())
    }

    // `nontriviality`.

    /// `nontriviality α (using args)?` (`Mathlib/Tactic/Nontriviality/Core.lean`).
    pub(super) fn tac_nontriviality(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let ty = if stx.arg(1).nargs() > 0 {
            self.elab_type(&stx.arg(1).arg(0))?
        } else {
            let mut t = self.m.whnf_r(target)?;
            let not = self.m.n("Not");
            if let Some(a) = self.match_app(t, not, 1) {
                t = self.m.whnf_r(a[0])?;
            }
            let (f, a) = self.m.st_ref().app_args(t);
            let head = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c).to_string()).unwrap_or_default();
            match (head.as_str(), a.len()) {
                ("Eq", 3) | ("LE.le" | "LT.lt", 4) => a[0],
                _ => return err("The goal is not an (in)equality, so you'll need to specify the desired `Nontrivial α` instance."),
            }
        };
        let u = self.m.get_level(ty)?;
        let Some(v) = self.m.dec_level(u) else { return err("nontriviality: not a type") };
        let nontrivial = self.mk_const_app("Nontrivial", &[v], &[ty]);
        let mut found = None;
        let mut one = vec![g];
        let direct = self.backtracking(&mut one, |me, _| {
            let m = me.m.new_mvar(nontrivial, MKind::Natural);
            let id = me.mvar_id(m);
            let instance = me.caught(|me| me.m.synth_instance(nontrivial))?.flatten();
            match instance {
                Some(i) => me.m.assign(id, i),
                None => {
                    let mut with = Assumptions { locals: true, ..Default::default() };
                    for lemma in ["nontrivial_of_ne", "nontrivial_of_lt", "rfl", "trivial", "congrFun", "congrArg"] {
                        let lemma = me.quoted_global(lemma);
                        with.add.push(lemma);
                    }
                    if !me.solve_by_elim(&SearchConfig::default(), &with, id)?.is_empty() {
                        return err("nontriviality: goals left");
                    }
                    me.enter_goal(g);
                }
            }
            found = Some(me.m.instantiate_mvars(m));
            Ok(())
        })?;
        let inst = self.m.n("inst");
        let g = match (direct, found) {
            (Ok(()), Some(proof)) => self.assert_hyp(g, inst, nontrivial, proof)?,
            _ => {
                self.enter_goal(g);
                if !self.m.is_prop(target)? {
                    return err("nontriviality: the goal is not a proposition");
                }
                let subsingleton = self.mk_const_app("Subsingleton", &[u], &[ty]);
                let a = self.m.n("a");
                let (t1, t2) = (self.m.st().pi(a, BI::Default, subsingleton, target), self.m.st().pi(a, BI::Default, nontrivial, target));
                let g1 = self.m.new_mvar(t1, MKind::Natural);
                let id = self.mvar_id(g1);
                let (_, id) = self.intro_n(id, 1, &[], false, false)?;
                self.nontriviality_subsingleton(id, stx)?;
                self.enter_goal(g);
                let g2 = self.m.new_mvar(t2, MKind::Natural);
                let value = self.mk_const_app("Mathlib.Tactic.Nontriviality.subsingleton_or_nontrivial_elim", &[v], &[target, ty, g1, g2]);
                self.m.assign(g, value);
                self.mvar_id(g2)
            }
        };
        goals[0] = self.intro_n(g, 1, &[], false, false)?.1;
        Ok(())
    }

    /// The goal when the type is a subsingleton.
    fn nontriviality_subsingleton(&mut self, g: u32, stx: &Syntax) -> R<()> {
        let target = self.enter_goal(g);
        if let Some(i) = self.caught(|me| me.m.synth_instance(target))?.flatten() {
            self.m.assign(g, i);
            return Ok(());
        }
        let mut list = Vec::new();
        for a in stx.arg(2).arg(1).args().iter().step_by(2) {
            list.push(a.clone());
            list.push(Syntax::atom(","));
        }
        let set = Syntax::ident(self.m.n("nontriviality"));
        list.push(self.stx(r#"(Lean.Parser.Tactic.simpLemma (null) (null) $id)"#, &[("id", Bind::One(set))]));
        let simp = self.stx(
            r#"(Lean.Parser.Tactic.simp "simp" (Lean.Parser.Tactic.optConfig (null)) (null) (null) (null "[" (null $list*) "]") (null))"#,
            &[("list", Bind::Many(list))],
        );
        let mut one = vec![g];
        self.eval_tactic(&simp, &mut one)?;
        self.prune(&mut one);
        if one.is_empty() { Ok(()) } else { err("Could not prove goal assuming `Subsingleton`") }
    }

    // `congrm`.

    /// `congrm e`: `refine congr(e')`, the holes `?m` of `e` quoted in `e'`.
    pub(super) fn tac_congr_m(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let pattern = self.quote_holes(&stx.arg(1));
        let g = self.main_goal(goals)?;
        let g = self.iff_of_eq_goal(g)?;
        let g = self.lift_refl_to_eq(g)?;
        goals[0] = g;
        let target = self.enter_goal(g);
        let (target, lparen) = (self.expr_to_syntax(target)?, self.hygienic_lparen());
        let term = self.stx(
            r#"(Lean.Parser.Term.typeAscription $l (Mathlib.Tactic.TermCongr.termCongr "congr(" $p ")") ":" (null $t) ")")"#,
            &[("l", Bind::One(lparen)), ("p", Bind::One(pattern)), ("t", Bind::One(target))],
        );
        let refine = self.stx(r#"(Lean.Parser.Tactic.refine "refine" $e)"#, &[("e", Bind::One(term))]);
        self.eval_tactic(&refine, goals)
    }

    /// The syntax with each `?m` as the antiquotation `$(?m)`; what is quoted already stays.
    fn quote_holes(&mut self, stx: &Syntax) -> Syntax {
        let Node::Node(kind, args) = &*stx.0 else { return stx.clone() };
        let shown = self.m.st_ref().names.display(*kind).to_string();
        if shown == "Lean.Parser.Term.syntheticHole" {
            return self.stx(r#"(term.antiquot "$" (null) (antiquotNestedExpr "(" $e ")") (null))"#, &[("e", Bind::One(stx.clone()))]);
        }
        if shown.ends_with(".antiquot") {
            return stx.clone();
        }
        let args = args.iter().map(|a| self.quote_holes(a)).collect();
        Syntax::with_info(Node::Node(*kind, args), stx.1)
    }

    // `borelize`.

    /// `borelize α …`.
    pub(super) fn tac_borelize(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        for t in stx.arg(1).args() {
            let g = self.main_goal(goals)?;
            self.enter_goal(g);
            let u = self.m.new_lmvar();
            let u = self.m.st().lv.succ(u);
            let sort = self.m.st().sort(u);
            let e = self.without_recover(|me| me.elab_term_ensuring(t, sort))?;
            let class = self.m.n("MeasurableSpace");
            let class = self.mk_app_opt_m(class, &[Some(e)])?;
            let mut found = None;
            for x in self.m.ctx_fvars(self.m.lctx()).into_iter().rev() {
                let ty = self.m.fdecl(x).ty;
                if self.aux_rec_name(x).is_none() && self.m.is_def_eq(ty, class)? {
                    found = Some(x);
                    break;
                }
            }
            let te = self.expr_to_syntax(e)?;
            let (space, borel) = (self.quoted_global("MeasurableSpace"), self.quoted_global("borel"));
            let hole = self.stx(r#"(Lean.Parser.Term.syntheticHole "?" "_")"#, &[]);
            let mut rest = hole;
            match found {
                None => {
                    let (class, rfl) = (self.quoted_global("BorelSpace"), self.quoted_global("rfl"));
                    let this = self.have_this();
                    rest = self.stx(
                        r#"(Lean.Parser.Term.haveI "haveI" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $this) (null) (null (Lean.Parser.Term.typeSpec ":" (Lean.Parser.Term.app $c (null $t)))) ":=" (Lean.Parser.Term.anonymousCtor "⟨" (null $rfl) "⟩"))) (null) $rest)"#,
                        &[("this", Bind::One(this)), ("c", Bind::One(class)), ("t", Bind::One(te.clone())), ("rfl", Bind::One(rfl)), ("rest", Bind::One(rest))],
                    );
                }
                Some(x) => {
                    let lemma = self.quoted_global("BorelSpace.measurable_eq");
                    let this = self.have_this();
                    let have = self.stx(
                        r#"(Lean.Parser.Tactic.tacticHave__ "have" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $this) (null) (null) ":=" (Lean.Parser.Term.app (Lean.Parser.Term.explicit "@" $lemma) (null $t (Lean.Parser.Term.hole "_") (Lean.Parser.Term.hole "_") (Lean.Parser.Term.hole "_"))))))"#,
                        &[("this", Bind::One(this)), ("lemma", Bind::One(lemma)), ("t", Bind::One(te.clone()))],
                    );
                    self.eval_tactic(&have, goals)?;
                    let g = self.main_goal(goals)?;
                    self.enter_goal(g);
                    let Some(new) = self.caught(|me| me.subst(g, x))? else { return err("`borelize` isn't available") };
                    goals[0] = new;
                }
            }
            let this = self.have_this();
            let term = self.stx(
                r#"(Lean.Parser.Term.letI "letI" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $this) (null) (null (Lean.Parser.Term.typeSpec ":" (Lean.Parser.Term.app $c (null $t)))) ":=" (Lean.Parser.Term.app $b (null $t)))) (null) $rest)"#,
                &[("this", Bind::One(this)), ("c", Bind::One(space)), ("b", Bind::One(borel)), ("t", Bind::One(te)), ("rest", Bind::One(rest))],
            );
            self.refine_lift(term, goals)?;
        }
        Ok(())
    }

    /// The name of a `have` that is given none.
    fn have_this(&mut self) -> Syntax {
        let scope = self.fresh_macro_scope();
        let name = self.add_scope(crate::name::Name::ANON, scope);
        Syntax::node(self.k.hygiene_info, vec![Syntax::ident(name)])
    }
}
