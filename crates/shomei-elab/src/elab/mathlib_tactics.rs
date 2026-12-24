//! The small tactics of Mathlib and Batteries whose definitions are Lean code: `pick_goal`, `on_goal`, `use`, `set`,
//! `contrapose` and `by_contra!`, and Lean's `symm`, as Shomei's own.
use super::location::Location;
use super::rcases::Pat;
use super::stx_tmpl::Bind;
use super::tactic::Goals;
use super::{Elab, Postpone};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R, Transparency, err};
use crate::name::Name;
use crate::syntax::Syntax;

pub(super) const SYMM_EXT: &str = "Lean.Meta.Symm.symmExt";

impl<C: Core> Elab<C> {
    /// `elabGoalNum`: the index in the goals of the one that `n` (from the front) or `-n` (from the back) names.
    fn goal_num(&mut self, stx: &Syntax, goals: &Goals) -> R<usize> {
        let Some(nth) = self.syntax_nat_lit(&stx.arg(1)) else { return err("unsupported syntax") };
        let nth = usize::try_from(nth).unwrap_or(usize::MAX);
        if nth == 0 {
            return err("goals are 1-indexed");
        }
        if nth > goals.len() {
            return err(format!("goal index `{nth}` is out of bounds"));
        }
        Ok(if stx.arg(0).nargs() == 0 { nth - 1 } else { goals.len() - nth })
    }

    /// `pick_goal n`.
    pub(in crate::elab) fn tac_pick_goal(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.prune(goals);
        let n = self.goal_num(&stx.arg(1), goals)?;
        let g = goals.remove(n);
        goals.insert(0, g);
        Ok(())
    }

    /// `on_goal n₁ … nᵢ => tacSeq`.
    pub(in crate::elab) fn tac_on_goal(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.prune(goals);
        let ns: Vec<usize> = stx.arg(1).args().iter().map(|n| self.goal_num(n, goals)).collect::<R<_>>()?;
        let mut out = Vec::new();
        for (i, g) in goals.clone().into_iter().enumerate() {
            if ns.contains(&i) {
                let mut own = vec![g];
                self.eval_tactic(&stx.arg(3), &mut own)?;
                self.prune(&mut own);
                out.extend(own);
            } else {
                out.push(g);
            }
        }
        *goals = out;
        Ok(())
    }

    /// `applyTheConstructor`: the only constructor of the target's type applied to new metavariables; the ones for
    /// explicit arguments that are no parameters, the others, and those of the others for instances.
    fn apply_the_constructor(&mut self, g: u32) -> R<(Goals, Goals, Goals)> {
        self.enter_goal(g);
        let target = self.m.mdecl(g).ty;
        let target = self.m.whnf(target)?;
        let target = self.m.instantiate_mvars(target);
        let f = self.m.st_ref().app_fn(target);
        let E::Const(ind, us) = self.m.st_ref().get(f) else { return err("target is not an inductive datatype") };
        let Some(crate::env::Kind::Induct { ctors, nparams, .. }) = self.m.const_kind(ind).cloned() else {
            return err("target is not an inductive datatype");
        };
        let [ctor] = ctors[..] else { return err("target inductive type does not have exactly one constructor") };
        let c = self.m.st().cnst_l(ctor, us);
        let ty = self.m.infer(c)?;
        let (args, infos, _) = self.meta_telescope(ty, usize::MAX)?;
        let (mut explicit, mut implicit, mut insts) = (Vec::new(), Vec::new(), Vec::new());
        for (i, (&arg, &info)) in args.iter().zip(&infos).enumerate() {
            let m = self.mvar_id(arg);
            if nparams as usize <= i && info == BI::Default {
                explicit.push(m);
            } else {
                implicit.push(m);
                if info == BI::Inst {
                    insts.push(m);
                }
            }
        }
        let e = self.m.st().apps(c, &args);
        let ty = self.m.infer(e)?;
        let old = std::mem::replace(&mut self.m.cfg_mut().assign_synthetic_opaque, true);
        let same = self.m.is_def_eq(ty, target);
        self.m.cfg_mut().assign_synthetic_opaque = old;
        if !same? {
            return err("type mismatch");
        }
        self.m.assign(g, e);
        Ok((explicit, implicit, insts))
    }

    /// `refine (arg : type of g)` on the goal `g`: the goals it leaves.
    fn refine_with(&mut self, g: u32, arg: &Syntax) -> R<Goals> {
        let ty = self.enter_goal(g);
        let ty = self.expr_to_syntax(ty)?;
        let lparen = self.hygienic_lparen();
        let refine = self.stx(
            r#"(Lean.Parser.Tactic.refine "refine" (Lean.Parser.Term.typeAscription $l $e ":" (null $t) ")"))"#,
            &[("l", Bind::One(lparen)), ("e", Bind::One(arg.clone())), ("t", Bind::One(ty))],
        );
        let mut goals = vec![g];
        self.eval_tactic(&refine, &mut goals)?;
        self.prune(&mut goals);
        Ok(goals)
    }

    /// `useLoop`: the goals `gs` refined with `args` in turn; the explicit goals left, those other than them, and
    /// the instances among these.
    fn use_loop(&mut self, eager: bool, mut gs: Goals, args: &[Syntax]) -> R<(Goals, Goals, Goals)> {
        let (mut acc, mut insts) = (Vec::new(), Vec::new());
        let mut i = 0;
        while i < args.len() {
            let arg = &args[i];
            let Some(&g) = gs.first() else { return err("too many arguments supplied to `use`") };
            self.enter_goal(g);
            if self.m.is_assigned(g) {
                let ty = self.m.mdecl(g).ty;
                let e = self.elab_term_ensuring(arg, ty)?;
                let known = self.m.st().mvar(g);
                if !self.m.is_def_eq(e, known)? {
                    return err("argument is not definitionally equal to inferred value");
                }
                gs.remove(0);
                i += 1;
                continue;
            }
            if eager {
                let tried = self.backtracking(&mut Vec::new(), |me, _| me.without_recover(|me| me.refine_with(g, arg)))?;
                if let Ok(new) = tried {
                    gs.remove(0);
                    acc.extend(new);
                    i += 1;
                    continue;
                }
                self.enter_goal(g);
            }
            if eager || gs.len() == 1 {
                let tried = self.backtracking(&mut Vec::new(), |me, _| me.apply_the_constructor(g))?;
                if let Ok((explicit, implicit, new)) = tried {
                    gs.splice(0..1, explicit);
                    acc.extend(implicit);
                    insts.extend(new);
                    continue;
                }
                self.enter_goal(g);
            }
            let new = self.refine_with(g, arg)?;
            gs.remove(0);
            acc.extend(new);
            i += 1;
        }
        Ok((gs, acc, insts))
    }

    /// `use e₁, …, eₙ` and `use! e₁, …, eₙ` (`runUse`).
    pub(in crate::elab) fn tac_use(&mut self, stx: &Syntax, eager: bool, goals: &mut Goals) -> R<()> {
        let args: Vec<Syntax> = stx.args().last().map(|a| a.args().iter().step_by(2).cloned().collect()).unwrap_or_default();
        let discharger = if stx.arg(1).nargs() > 0 {
            stx.arg(1).arg(0).arg(3)
        } else {
            self.stx(
                r#"(Lean.Parser.Tactic.tacticTry_ "try" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Lean.Parser.Tactic.withReducible "with_reducible" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Mathlib.Tactic.tacticUse_discharger "use_discharger"))))))))) "#,
                &[],
            )
        };
        let g = self.main_goal(goals)?;
        let (explicit, others, insts) = self.use_loop(eager, vec![g], &args)?;
        for m in insts {
            if !self.m.is_assigned(m) {
                self.enter_goal(m);
                self.observing(|me| {
                    let ty = me.m.mdecl(m).ty;
                    let ty = me.m.instantiate_mvars(ty);
                    match me.m.synth_instance(ty)? {
                        Some(inst) => {
                            me.m.assign(m, inst);
                            Ok(())
                        }
                        None => err("failed to synthesize"),
                    }
                })?;
            }
        }
        let mut left = explicit.clone();
        left.extend(others);
        self.prune(&mut left);
        goals.splice(0..1, left);
        for g in explicit {
            if self.m.is_assigned(g) {
                continue;
            }
            self.enter_goal(g);
            let ty = self.m.mdecl(g).ty;
            if self.m.is_prop(ty)? {
                // The goals that the discharger leaves are dropped, as in Lean.
                self.eval_tactic(&discharger, &mut vec![g])?;
            }
        }
        self.prune(goals);
        Ok(())
    }

    /// `elabTermEnsuringType` in a tactic.
    pub(super) fn elab_term_ensuring(&mut self, stx: &Syntax, ty: Expr) -> R<Expr> {
        let e = self.elab_tactic_term(stx, Some(ty), Postpone::No)?;
        let et = self.m.infer(e)?;
        if !self.m.is_def_eq(et, ty)? {
            return self.throw_type_mismatch("", ty, et, e);
        }
        Ok(e)
    }

    /// `filter_upwards [h₁, …] with a₁ … using e` (`Mathlib/Order/Filter/Defs.lean`).
    pub(in crate::elab) fn tac_filter_upwards(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let rest = {
            self.main_goal(goals)?;
            goals.split_off(1)
        };
        let args: Vec<Syntax> = stx.arg(1).arg(1).args().iter().step_by(2).cloned().collect();
        for e in args.iter().rev() {
            let g = self.main_goal(goals)?;
            let target = self.enter_goal(g);
            let ty = self.m.new_type_mvar();
            let m = self.m.new_mvar(ty, crate::meta::MKind::Natural);
            let (f, hole) = (self.quoted_global("Filter.mp_mem"), self.expr_to_syntax(m)?);
            let app = self.app_stx(f, vec![e.clone(), hole]);
            let lemma = self.elab_term_ensuring(&app, target)?;
            self.m.assign(g, lemma);
            goals[0] = self.mvar_id(m);
        }
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let lemma = self.m.n("Filter.univ_mem'");
        let lemma = self.const_fresh(lemma);
        let cfg = super::tactic::ApplyConfig { new_goals: super::tactic::ApplyNewGoals::NonDependentOnly, ..Default::default() };
        let new = self.apply_core_cfg(g, lemma, cfg, crate::meta::ApplySubject::Term)?;
        goals.splice(0..1, new);
        let zeta = Syntax::ident(self.m.n("zeta"));
        let lemma = self.quoted_global("Set.mem_ofPred_eq");
        let dsimp = self.stx(
            r#"(Lean.Parser.Tactic.tacticTry_ "try" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
                (Lean.Parser.Tactic.dsimp "dsimp" (Lean.Parser.Tactic.optConfig (null (Lean.Parser.Tactic.configItem (Lean.Parser.Tactic.negConfigItem "-" $zeta))))
                  (null) (null "only") (null "[" (null (Lean.Parser.Tactic.simpLemma (null) (null) $lemma)) "]") (null))))))"#,
            &[("zeta", Bind::One(zeta)), ("lemma", Bind::One(lemma))],
        );
        self.eval_tactic(&dsimp, goals)?;
        if stx.arg(2).nargs() > 0 {
            let names = stx.arg(2).arg(1).args().to_vec();
            let intro = self.stx(r#"(Lean.Parser.Tactic.intro "intro" (null $xs*))"#, &[("xs", Bind::Many(names))]);
            self.eval_tactic(&intro, goals)?;
        }
        if stx.arg(3).nargs() > 0 {
            let exact = self.stx(r#"(Lean.Parser.Tactic.exact "exact" $e)"#, &[("e", Bind::One(stx.arg(3).arg(1)))]);
            self.eval_tactic(&exact, goals)?;
        }
        self.prune(goals);
        goals.extend(rest);
        Ok(())
    }

    /// `set!? a (: ty)? := val (with ←? h)?`.
    pub(in crate::elab) fn tac_set(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let rest = stx.arg(2);
        let named = |me: &mut Self, binder: &Syntax, default: &str| -> Syntax {
            let x = binder.arg(0);
            if x.ident_name().is_some() { x } else { Syntax::ident(me.macro_scoped(default)) }
        };
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let a = named(self, &rest.arg(0), "a");
        let with = rest.arg(4);
        let h = (with.nargs() > 0).then(|| (named(self, &with.arg(2), "h"), with.arg(1).nargs() > 0));
        let (ty, val) = if rest.arg(1).nargs() > 0 {
            let stx = rest.arg(1).arg(1);
            let ty = self.elab_type(&stx)?;
            let val = self.elab_term_ensuring(&rest.arg(3), ty)?;
            (self.m.instantiate_mvars(ty), val)
        } else {
            let val = self.elab_tactic_term(&rest.arg(3), None, Postpone::No)?;
            (self.m.infer(val)?, val)
        };
        // `goal.define`, then the introduction under the same name.
        let name = a.ident_name().unwrap_or(Name::ANON);
        let target = self.m.mdecl(g).ty;
        let defined = self.m.st().mk(E::Let(name, ty, val, target, false));
        let new = self.new_goal_of(g, defined);
        self.m.assign(g, new);
        let new = self.mvar_id(new);
        let (_, new) = self.intro_n(new, 1, &[], false, true)?;
        goals.splice(0..1, [new]);
        if stx.arg(1).nargs() == 0 {
            self.enter_goal(new);
            let (v, rfl) = (self.expr_to_syntax(val)?, self.quoted_global("rfl"));
            let rewrite = self.stx(
                r#"(Lean.Parser.Tactic.tacticTry_ "try" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Lean.Parser.Tactic.rewriteSeq "rewrite" (Lean.Parser.Tactic.optConfig (null)) (Lean.Parser.Tactic.rwRuleSeq "[" (null (Lean.Parser.Tactic.rwRule (null) (Lean.Parser.Term.show "show" (term_=_ $v "=" $a) (Lean.Parser.Term.fromTerm "from" $rfl)))) "]") (null (Lean.Parser.Tactic.location "at" (Lean.Parser.Tactic.locationWildcard "*"))))))))"#,
                &[("v", Bind::One(v)), ("a", Bind::One(a.clone())), ("rfl", Bind::One(rfl))],
            );
            self.eval_tactic(&rewrite, goals)?;
        }
        if let Some((h, reversed)) = h {
            let g = self.main_goal(goals)?;
            self.enter_goal(g);
            let (v, t, rfl) = (self.expr_to_syntax(val)?, self.expr_to_syntax(ty)?, self.quoted_global("rfl"));
            let lparen = self.hygienic_lparen();
            let v = self.stx(
                r#"(Lean.Parser.Term.typeAscription $l $v ":" (null $t) ")")"#,
                &[("l", Bind::One(lparen)), ("v", Bind::One(v)), ("t", Bind::One(t))],
            );
            let (l, r) = if reversed { (v, a) } else { (a, v) };
            let have = self.stx(
                r#"(Lean.Parser.Tactic.tacticHave__ "have" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $h) (null) (null (Lean.Parser.Term.typeSpec ":" (term_=_ $l "=" $r))) ":=" $rfl)))"#,
                &[("h", Bind::One(h)), ("l", Bind::One(l)), ("r", Bind::One(r)), ("rfl", Bind::One(rfl))],
            );
            self.eval_tactic(&have, goals)?;
        }
        Ok(())
    }

    /// `Expr.not?` of the weak head normal form at reducible transparency.
    fn whnf_not(&mut self, p: Expr) -> R<Option<Expr>> {
        let p = self.m.whnf_r(p)?;
        let not = self.m.n("Not");
        Ok(self.match_app(p, not, 1).map(|args| args[0]))
    }

    /// `contrapose` without arguments.
    pub(in crate::elab) fn tac_contrapose(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let old = self.m.transparency();
        self.m.set_transparency(Transparency::Reducible);
        let result = self.contrapose_goal(g);
        self.m.set_transparency(old);
        goals.splice(0..1, result?);
        Ok(())
    }

    fn contrapose_goal(&mut self, g: u32) -> R<Goals> {
        let target = self.m.mdecl(g).ty;
        let target = self.m.whnf(target)?;
        let target = self.m.instantiate_mvars(target);
        let iff = self.m.n("Iff");
        let (p, q, stem) = if let Some(args) = self.match_app(target, iff, 2) {
            if self.scope.options.iter().any(|(k, v)| k == "contrapose.negate_iff" && v == "false") {
                return err("contraposing `↔` relations has been disabled");
            }
            (args[0], args[1], "contrapose_iff")
        } else if let E::Pi(_, _, p, q) = self.m.st_ref().get(target) {
            if self.m.st_ref().has_loose_bvar(q, 0) {
                return err("the goal is a dependent arrow");
            }
            if !self.m.is_prop(p)? {
                return err("the hypothesis is not a proposition");
            }
            if !self.m.is_prop(q)? {
                return err("the conclusion is not a proposition");
            }
            (p, q, "contrapose")
        } else {
            return err("the goal is not of the form `_ → _` or `_ ↔ _`");
        };
        let (np, nq) = (self.whnf_not(p)?, self.whnf_not(q)?);
        let which = match (np, nq) {
            (None, None) => "₁",
            (Some(_), None) => "₂",
            (None, Some(_)) => "₃",
            (Some(_), Some(_)) => "₄",
        };
        let name = format!("Mathlib.Tactic.Contrapose.{stem}{which}");
        let e = self.mk_const_app(&name, &[], &[np.unwrap_or(p), nq.unwrap_or(q)]);
        self.apply_core(g, e)
    }

    /// `by_cases! cfg (h :)? p`: `by_cases h : p`, and `push Not at h` in the second goal, `h` as it was when nothing
    /// changes.
    pub(in crate::elab) fn tac_by_cases_push(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let distrib = self.push_distrib(&stx.arg(1))?;
        let h = if stx.arg(2).nargs() > 0 { stx.arg(2).arg(0) } else { Syntax::ident(self.macro_scoped("h")) };
        let cases = self.stx(
            r#"(tacticBy_cases_:_ "by_cases" (null $h ":") $p)"#,
            &[("h", Bind::One(h)), ("p", Bind::One(stx.arg(3)))],
        );
        self.eval_tactic(&cases, goals)?;
        let Some(&g) = goals.get(1) else { return err("not enough goals") };
        self.enter_goal(g);
        let Some(x) = self.local_hyps().last().copied() else { return err("no hypothesis") };
        let not = super::push::Head::not(self);
        match self.push_at(not, distrib, g, Some(x))? {
            Some(new) => goals[1] = new,
            None => {
                goals.remove(1);
            }
        }
        Ok(())
    }

    /// `by_contra! cfg pat? (: ty)?`: `by_contra h`, `push Not at h`, `h` replaced by the type given, and `rintro`
    /// with the pattern.
    pub(in crate::elab) fn tac_by_contra_push(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let h = self.macro_scoped("h");
        let distrib = self.push_distrib(&stx.arg(1))?;
        self.by_contra_with(Pat::One(h), None, goals)?;
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let last = |me: &Self| me.local_hyps().last().copied();
        let Some(x) = last(self) else { return err("no hypothesis") };
        let not = super::push::Head::not(self);
        let next = self.push_at(not, distrib, g, Some(x))?;
        let Some(mut g) = next else {
            goals.remove(0);
            return Ok(());
        };
        self.enter_goal(g);
        let Some(mut x) = last(self) else { return err("no hypothesis") };
        if stx.arg(3).nargs() > 0 {
            let ty = stx.arg(3).arg(1);
            let ty = self.with_synthesize(|me| me.elab_type(&ty))?;
            let ty = self.m.instantiate_mvars(ty);
            let proof = self.m.new_mvar(ty, MKind::SyntheticOpaque);
            let new = self.mvar_id(proof);
            if let Some(new) = self.push_at(not, distrib, new, None)? {
                self.enter_goal(new);
                let (target, given) = (self.m.mdecl(new).ty, self.m.fdecl(x).ty);
                if !self.m.is_def_eq(given, target)? {
                    return err("the normalized hypothesis is not of the normalized type given");
                }
                let given = self.m.st().fvar(x);
                self.m.assign(new, given);
            }
            self.enter_goal(g);
            let proof = self.m.instantiate_mvars(proof);
            let with = self.assert_hyp(g, h, ty, proof)?;
            let (xs, with) = self.intro_n(with, 1, &[h], false, false)?;
            g = self.try_clear(with, x);
            x = xs[0];
        }
        self.enter_goal(g);
        let (_, g) = self.revert(g, &[x], false)?;
        let pat = match stx.arg(2).nargs() {
            0 => Pat::One(self.m.n("this")),
            _ => self.parse_pat(&stx.arg(2).arg(0))?,
        };
        let gs = self.rintro(g, &[Pat::Paren(Box::new(pat))])?;
        goals.splice(0..1, gs);
        Ok(())
    }

    /// `Expr.getSymmLems`: the `@[symm]` lemmas of the relation of `tgt`.
    fn symm_lemmas(&mut self, tgt: Expr) -> R<Vec<Name>> {
        let rel = match self.m.st_ref().get(tgt) {
            E::App(f, _) => match self.m.st_ref().get(f) {
                E::App(rel, _) => rel,
                _ => return err("Symmetry lemmas only apply to binary relations"),
            },
            _ => return err("Symmetry lemmas only apply to binary relations"),
        };
        let table = self.lib_table(SYMM_EXT);
        let found = self.m.dt_get_match(&table.tree, rel)?;
        let info = self.m.info();
        Ok(found.into_iter().map(|i| info.lib_entries[table.entries[i as usize]].name).collect())
    }

    /// The lemma `lem` applied to new metavariables, and the type of the result.
    fn symm_instance(&mut self, lem: Name) -> R<(Vec<Expr>, Expr, Expr)> {
        let lem = self.const_fresh(lem);
        let ty = self.m.infer(lem)?;
        let old = self.m.transparency();
        self.m.set_transparency(Transparency::Reducible);
        let telescope = self.meta_telescope(ty, usize::MAX);
        self.m.set_transparency(old);
        let (args, _, body) = telescope?;
        if args.is_empty() {
            return err("not a symmetry lemma");
        }
        let e = self.m.st().apps(lem, &args);
        Ok((args, body, e))
    }

    /// `MVarId.applySymm`: the goal left.
    fn apply_symm(&mut self, g: u32) -> R<u32> {
        let ty = self.m.mdecl(g).ty;
        let target = self.m.instantiate_mvars(ty);
        let target = self.cleanup_annotations(target);
        for lem in self.symm_lemmas(target)? {
            let found = self.observing(|me| {
                let (args, body, e) = me.symm_instance(lem)?;
                if !me.m.is_def_eq(ty, body)? {
                    return err("the lemma does not apply");
                }
                me.m.assign(g, e);
                let new = me.mvar_id(args[args.len() - 1]);
                let tag = me.m.mdecl(g).user_name;
                me.m.set_mvar_user_name(new, tag);
                Ok(new)
            })?;
            if let Some(new) = found {
                return Ok(new);
            }
        }
        err("No applicable symmetry lemma found")
    }

    /// `Expr.applySymm`: the proof `e` of `a ~ b` made one of `b ~ a`, with its type.
    pub(super) fn symm_proof(&mut self, e: Expr) -> R<(Expr, Expr)> {
        let ty = self.m.infer(e)?;
        let ty = self.m.instantiate_mvars(ty);
        for lem in self.symm_lemmas(ty)? {
            let found = self.observing(|me| {
                let (args, body, r) = me.symm_instance(lem)?;
                if !me.m.is_def_eq(args[args.len() - 1], e)? {
                    return err("the lemma does not apply");
                }
                let (r, body) = (me.m.instantiate_mvars(r), me.m.instantiate_mvars(body));
                let u = me.m.get_level(body)?;
                Ok((me.mk_const_app("id", &[u], &[body, r]), body))
            })?;
            if let Some(found) = found {
                return Ok(found);
            }
        }
        err("No applicable symmetry lemma found")
    }

    /// `symm (at loc)?`.
    pub(in crate::elab) fn tac_symm(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let loc = if stx.arg(1).nargs() > 0 { self.expand_location(&stx.arg(1)) } else { Location::Targets(Vec::new(), true) };
        self.with_location(
            &loc,
            goals,
            |me, x, goals| {
                let g = me.main_goal(goals)?;
                me.enter_goal(g);
                let new = match x {
                    None => me.apply_symm(g)?,
                    Some(x) => {
                        let h = me.m.st().fvar(x);
                        let (proof, ty) = me.symm_proof(h)?;
                        let name = me.m.fdecl(x).name;
                        me.replace_hyp(g, x, name, ty, proof)?.1
                    }
                };
                goals.splice(0..1, [new]);
                Ok(())
            },
            |_, _| err("`symm` made no progress"),
        )
    }
}
