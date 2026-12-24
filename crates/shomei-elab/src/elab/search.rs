//! Lean's `solve_by_elim`, `apply_rules` and `apply_assumption` (`Meta/Tactic/{SolveByElim,Backtrack}.lean`), and
//! Mathlib's `casesm`, `constructorm` (`Mathlib/Tactic/CasesM.lean`) and `tauto` (`Mathlib/Tactic/Tauto.lean`).
use super::Elab;
use super::lean_meta::unsupported;
use super::stx_tmpl::Bind;
use super::tactic::{ApplyConfig, ApplyNewGoals, Goals};
use super::tactic_config::CfgVal;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::Levels;
use crate::meta::{ApplySubject, R, Transparency as T, err};
use crate::syntax::Syntax;
use std::collections::VecDeque;

/// `SolveByElimConfig`, without the hooks, which no syntax sets.
#[derive(Clone, Copy)]
pub(super) struct SearchConfig {
    pub max_depth: usize,
    pub backtracking: bool,
    pub symm: bool,
    pub exfalso: bool,
    pub intro: bool,
    pub constructor: bool,
    pub transparency: T,
    pub apply: ApplyConfig,
}

impl Default for SearchConfig {
    fn default() -> Self {
        Self {
            max_depth: 6,
            backtracking: true,
            symm: true,
            exfalso: true,
            intro: true,
            constructor: true,
            transparency: T::Default,
            apply: ApplyConfig::default(),
        }
    }
}

/// `mkAssumptionSet`: the terms, elaborated anew for every goal, and which of the hypotheses go with them.
#[derive(Clone, Default)]
pub(super) struct Assumptions {
    pub locals: bool,
    pub add: Vec<Syntax>,
    pub remove: Vec<Syntax>,
}

/// A pattern of `casesm`: a term as a function of what its holes stand for, and its universe parameters.
#[derive(Clone, Copy)]
pub(super) struct Pattern {
    term: Expr,
    levels: Levels,
}

/// The propositions `tauto` takes apart.
#[derive(Clone, Copy)]
enum Shapes {
    /// `casesMatcher`.
    Cases,
    /// `coreConstructorMatcher`.
    Core,
    /// `finishingConstructorMatcher`.
    Finish,
}

impl<C: Core> Elab<C> {
    /// `try some <$> f catch _ => none` of `MetaM`, which leaves the state as the failure left it.
    pub(super) fn caught<X>(&mut self, f: impl FnOnce(&mut Self) -> R<X>) -> R<Option<X>> {
        let lctx = self.m.lctx();
        match f(self) {
            Ok(x) => Ok(Some(x)),
            Err(ex) => {
                ex.into_caught().map_err(crate::meta::Runtime::raise)?;
                self.m.set_lctx(lctx);
                Ok(None)
            }
        }
    }

    // `solve_by_elim`.

    /// `elabContextLemmas`: what to apply to the goal `g`.
    fn search_lemmas(&mut self, cfg: &SearchConfig, with: &Assumptions, g: u32) -> R<Vec<Expr>> {
        self.enter_goal(g);
        let mut out = Vec::new();
        if with.locals {
            let removed: Vec<Expr> = with.remove.iter().map(|t| self.search_term(t)).collect::<R<_>>()?;
            for x in self.local_hyps() {
                let x = self.m.st().fvar(x);
                if !removed.contains(&x) {
                    out.push(x);
                }
            }
            if cfg.symm {
                for x in out.clone() {
                    if let Some((proof, _)) = self.caught(|me| me.symm_proof(x))? {
                        out.push(proof);
                    }
                }
            }
        }
        for t in &with.add {
            let e = self.search_term(t)?;
            out.push(e);
        }
        Ok(out)
    }

    /// `elabTerm t none` under `TermElabM.run'`: what is left to synthesize is forgotten.
    fn search_term(&mut self, t: &Syntax) -> R<Expr> {
        let pending = std::mem::take(&mut self.pending);
        let to_sorry = std::mem::replace(&mut self.err_to_sorry, true);
        let r = self.with_ref(t, |me| me.elab_term(t, None, true, true));
        self.err_to_sorry = to_sorry;
        self.pending = pending;
        r
    }

    /// `applyTactics` with one of the lemmas: the new goals that `inferInstance` does not close.
    fn search_apply(&mut self, cfg: &SearchConfig, g: u32, e: Expr) -> R<Goals> {
        let new = self.at_transparency(cfg.transparency, |me| me.apply_core_cfg(g, e, cfg.apply, ApplySubject::Term))?;
        let mut out = Vec::new();
        for h in new {
            let closed = self.caught(|me| {
                let ty = me.enter_goal(h);
                if me.m.is_assigned(h) {
                    return err("the goal has been assigned");
                }
                let Some(inst) = me.m.synth_instance(ty)? else { return err("no instance") };
                let goal = me.m.st().mvar(h);
                if me.m.is_def_eq(goal, inst)? { Ok(()) } else { err("the instance does not fit") }
            })?;
            if closed.is_none() {
                out.push(h);
            }
        }
        Ok(out)
    }

    /// `Backtrack.run` with `n` steps left, on goals none of which is given back.
    fn search_run(&mut self, cfg: &SearchConfig, with: &Assumptions, n: usize, goals: &[u32]) -> R<()> {
        if n == 0 {
            return err("Backtrack exceeded the recursion limit");
        }
        let Some((&g, rest)) = goals.split_first() else { return Ok(()) };
        if self.m.is_assigned(g) {
            return self.search_run(cfg, with, n, rest);
        }
        let found = self.caught(|me| {
            let lemmas = me.search_lemmas(cfg, with, g)?;
            for e in lemmas {
                let done = me.observing(|me| {
                    let mut next = me.search_apply(cfg, g, e)?;
                    next.extend_from_slice(rest);
                    me.search_run(cfg, with, n - 1, &next)
                })?;
                if done.is_some() {
                    return Ok(());
                }
            }
            err("no lemma applies")
        })?;
        if found.is_some() {
            return Ok(());
        }
        // `cfg.discharge`: `constructor`, else `intro`.
        let mut next = None;
        if cfg.constructor {
            next = self.caught(|me| me.constructor_core(g, ApplyConfig { new_goals: ApplyNewGoals::All, ..Default::default() }))?;
        }
        if next.is_none() && cfg.intro {
            next = self.caught(|me| Ok(vec![me.intro_n(g, 1, &[], false, true)?.1]))?;
        }
        let Some(mut next) = next else { return err("no lemma applies to the goal") };
        next.extend_from_slice(rest);
        self.search_run(cfg, with, n - 1, &next)
    }

    /// `backtrack` on one goal.
    fn search_backtrack(&mut self, cfg: &SearchConfig, with: &Assumptions, g: u32) -> R<()> {
        // A goal that does not depend on metavariables is independent of the others: the search's failure is undone.
        let ty = self.enter_goal(g);
        if self.m.st_ref().has_mvar(ty) {
            return self.search_run(cfg, with, cfg.max_depth, &[g]);
        }
        match self.observing(|me| me.search_run(cfg, with, cfg.max_depth, &[g]))? {
            Some(()) => Ok(()),
            None => err("failed"),
        }
    }

    /// `repeat1'` of `applyFirstLemma`.
    fn search_repeat(&mut self, cfg: &SearchConfig, with: &Assumptions, g: u32) -> R<Goals> {
        let mut todo = VecDeque::from([g]);
        let (mut left, mut n, mut progress) = (Vec::new(), cfg.max_depth, false);
        while let Some(g) = todo.pop_front() {
            if self.m.is_assigned(g) {
                continue;
            }
            if n == 0 {
                left.push(g);
                left.extend(todo);
                break;
            }
            n -= 1;
            let new = self.observing(|me| {
                for e in me.search_lemmas(cfg, with, g)? {
                    if let Some(new) = me.observing(|me| me.search_apply(cfg, g, e))? {
                        return Ok(new);
                    }
                }
                err("no lemma applies")
            })?;
            match new {
                Some(new) => {
                    progress = true;
                    for h in new.into_iter().rev() {
                        todo.push_front(h);
                    }
                }
                None => left.push(g),
            }
        }
        if !progress {
            return err("`repeat1'` made no progress");
        }
        left.retain(|&g| !self.m.is_assigned(g));
        Ok(left)
    }

    /// `solveByElim` on one goal: what it leaves, nothing when it backtracks.
    pub(super) fn solve_by_elim(&mut self, cfg: &SearchConfig, with: &Assumptions, g: u32) -> R<Goals> {
        let run = |me: &mut Self, g: u32| {
            if cfg.backtracking { me.search_backtrack(cfg, with, g).map(|()| Vec::new()) } else { me.search_repeat(cfg, with, g) }
        };
        if !cfg.exfalso {
            return run(self, g);
        }
        match self.caught(|me| run(me, g))? {
            Some(left) => Ok(left),
            None => {
                if self.m.is_assigned(g) {
                    return err("the goal has already been assigned");
                }
                let g = self.exfalso_goal(g)?;
                run(self, g)
            }
        }
    }

    /// The arguments of the three tactics: `only`, `[…]` and `using …`, from the index `at` on.
    fn search_assumptions(&mut self, stx: &Syntax, at: usize) -> R<Assumptions> {
        let only = stx.arg(at).nargs() > 0;
        if stx.arg(at + 2).nargs() > 0 {
            return Err(unsupported("`using` in `solve_by_elim`"));
        }
        let mut with = Assumptions::default();
        let mut star = false;
        if stx.arg(at + 1).nargs() > 0 {
            for arg in stx.arg(at + 1).arg(0).arg(1).args().iter().step_by(2) {
                let arg = arg.arg(0);
                match self.last_kind(&arg).as_str() {
                    "star" => star = true,
                    "erase" => with.remove.push(arg.arg(1)),
                    _ => with.add.push(arg),
                }
            }
        }
        if star && !only {
            return err("It doesn't make sense to use `*` without `only`.");
        }
        if !with.remove.is_empty() && only && !star {
            return err("It doesn't make sense to remove local hypotheses when using `only` without `*`.");
        }
        if !only {
            for name in ["rfl", "trivial", "congrFun", "congrArg"] {
                let lemma = self.quoted_global(name);
                with.add.push(lemma);
            }
        }
        with.locals = !only || star;
        Ok(with)
    }

    fn search_config(&mut self, stx: &Syntax, default: SearchConfig) -> R<SearchConfig> {
        let mut cfg = default;
        for item in self.config_items(stx, "solve_by_elim")? {
            let Some((field, value)) = item else {
                cfg = default;
                continue;
            };
            match (field.as_str(), value) {
                ("maxDepth", CfgVal::Nat(n)) => cfg.max_depth = usize::try_from(n).unwrap_or(usize::MAX),
                ("backtracking", CfgVal::Bool(b)) => cfg.backtracking = b,
                ("symm", CfgVal::Bool(b)) => cfg.symm = b,
                ("exfalso", CfgVal::Bool(b)) => cfg.exfalso = b,
                ("intro", CfgVal::Bool(b)) => cfg.intro = b,
                ("constructor", CfgVal::Bool(b)) => cfg.constructor = b,
                ("suggestions" | "commitIndependentGoals", CfgVal::Bool(false)) => {}
                ("allowSynthFailures", CfgVal::Bool(b)) => cfg.apply.allow_synth_failures = b,
                ("synthAssignedInstances", CfgVal::Bool(b)) => cfg.apply.synth_assigned_instances = b,
                ("approx", CfgVal::Bool(b)) => cfg.apply.approx = b,
                ("transparency", CfgVal::Ctor(name, args)) if args.is_empty() => {
                    cfg.transparency = match name.rsplit('.').next().unwrap_or_default() {
                        "default" => T::Default,
                        "reducible" => T::Reducible,
                        "instances" => T::Instances,
                        "all" => T::All,
                        _ => return Err(unsupported("a transparency of `solve_by_elim`")),
                    }
                }
                (field, _) => return Err(unsupported(format!("the setting `{field}` of `solve_by_elim`"))),
            }
        }
        Ok(cfg)
    }

    pub(super) fn tac_solve_by_elim(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if stx.arg(1).nargs() > 0 {
            return Err(unsupported("`solve_by_elim*`"));
        }
        let with = self.search_assumptions(stx, 3)?;
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let cfg = self.search_config(&stx.arg(2), SearchConfig::default())?;
        if !self.solve_by_elim(&cfg, &with, g)?.is_empty() {
            return err("Internal error: `solve_by_elim` unexpectedly returned subgoals");
        }
        self.prune(goals);
        Ok(())
    }

    /// `apply_rules`, and `apply_assumption`, which is one step of it.
    pub(super) fn tac_apply_rules(&mut self, stx: &Syntax, one: bool, goals: &mut Goals) -> R<()> {
        let with = self.search_assumptions(stx, 2)?;
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let mut cfg = self.search_config(&stx.arg(1), SearchConfig { max_depth: 50, ..Default::default() })?;
        cfg.backtracking = false;
        if one {
            cfg.max_depth = 1;
        }
        let new = self.solve_by_elim(&cfg, &with, g)?;
        goals.splice(0..1, new);
        self.prune(goals);
        Ok(())
    }

    // `casesm`, `constructorm`.

    /// `MVarId.constructor`.
    pub(super) fn constructor_core(&mut self, g: u32, cfg: ApplyConfig) -> R<Goals> {
        if self.m.is_assigned(g) {
            return err("the goal has already been assigned");
        }
        let t = self.enter_goal(g);
        let t = self.m.whnf(t)?;
        let f = self.m.st_ref().app_fn(t);
        let E::Const(ind, us) = self.m.st_ref().get(f) else { return err("target is not an inductive datatype") };
        let Some(crate::env::Kind::Induct { ctors, .. }) = self.m.const_kind(ind).cloned() else {
            return err("target is not an inductive datatype");
        };
        for c in ctors {
            let e = self.m.st().cnst_l(c, us);
            if let Some(new) = self.observing(|me| me.apply_core_cfg(g, e, cfg, ApplySubject::Term))? {
                return Ok(new);
            }
        }
        err("no applicable constructor found")
    }

    /// `casesMatching`: `cases` on the first hypothesis that `matcher` takes, and on those of the new goals when
    /// `recursive`.
    pub(super) fn cases_matching(&mut self, g: u32, recursive: bool, matcher: &mut dyn FnMut(&mut Self, Expr) -> R<bool>, out: &mut Goals) -> R<()> {
        self.enter_goal(g);
        for x in self.local_hyps() {
            let decl = self.m.fdecl(x);
            let ty = decl.ty;
            if !matcher(self, ty)? {
                continue;
            }
            let lctx = self.m.lctx();
            let name = self.m.local_name(lctx, x);
            for case in self.meta_cases(g, x, &[], false, None)? {
                let g = match case.fields.as_slice() {
                    &[field] if let E::FVar(y) = self.m.st_ref().get(field) => self.rename_goal_local(case.g, y, name)?,
                    _ => case.g,
                };
                if recursive {
                    self.cases_matching(g, true, matcher, out)?;
                } else {
                    out.push(g);
                }
            }
            return Ok(());
        }
        out.push(g);
        Ok(())
    }

    /// `constructorMatching` with `recursive`.
    fn constructor_matching(&mut self, g: u32, matcher: &mut dyn FnMut(&mut Self, Expr) -> R<bool>, out: &mut Goals) -> R<()> {
        let target = self.enter_goal(g);
        if !matcher(self, target)? {
            out.push(g);
            return Ok(());
        }
        for h in self.constructor_core(g, ApplyConfig::default())? {
            self.constructor_matching(h, matcher, out)?;
        }
        Ok(())
    }

    /// `elabPatterns`.
    fn cases_patterns(&mut self, stxs: &Syntax) -> R<Vec<Pattern>> {
        let mut out = Vec::new();
        for p in stxs.args().iter().step_by(2) {
            out.push(self.elab_pattern(p)?);
        }
        Ok(out)
    }

    /// A pattern elaborated for its shape alone.
    pub(super) fn elab_pattern(&mut self, p: &Syntax) -> R<Pattern> {
        let saved = self.m.save();
        let pending = std::mem::take(&mut self.pending);
        let ignore = std::mem::replace(&mut self.ignore_tc_failures, true);
        let to_sorry = std::mem::replace(&mut self.err_to_sorry, false);
        let r = self.with_ref(p, |me| me.elab_term(p, None, true, true)).and_then(|e| self.abstract_term_mvars(e));
        self.err_to_sorry = to_sorry;
        self.ignore_tc_failures = ignore;
        self.pending = pending;
        self.m.restore(saved);
        let (term, levels) = r?;
        Ok(Pattern { term, levels })
    }

    /// `openAbstractMVarsResult`: the pattern with new metavariables for its holes.
    pub(super) fn open_pattern(&mut self, p: Pattern) -> Expr {
        let us: Vec<_> = self.m.st_ref().lv.list_get(p.levels).to_vec();
        let names: Vec<crate::name::Name> = us.iter().filter_map(|&u| if let crate::level::LNode::Param(n) = self.m.st_ref().lv.get(u) { Some(n) } else { None }).collect();
        let fresh: Vec<_> = us.iter().map(|_| self.m.new_lmvar()).collect();
        let mut p = self.m.st().instantiate_lparams(p.term, &names, &fresh);
        while let E::Lam(_, _, ty, body) = self.m.st_ref().get(p) {
            let x = self.m.new_mvar(ty, crate::meta::MKind::Natural);
            p = self.m.st().instantiate1(body, x);
        }
        p
    }

    /// `matchPatterns`.
    fn matches_patterns(&mut self, patterns: &[Pattern], e: Expr) -> R<bool> {
        let e = self.m.instantiate_mvars(e);
        for p in patterns {
            let found = self.with_new_mctx_depth(|me| {
                me.at_transparency(T::Reducible, |me| {
                    let p = me.open_pattern(*p);
                    let heads = [p, e].map(|t| {
                        let f = me.m.st_ref().app_fn(t);
                        match me.m.st_ref().get(f) {
                            E::Const(c, _) => Some(Some(c)),
                            E::Pi(..) => Some(None),
                            _ => None,
                        }
                    });
                    match heads {
                        [None, _] => Err(unsupported("a pattern whose head is no constant")),
                        [a, b] if a != b => Ok(false),
                        _ => me.caught(|me| me.m.is_def_eq(p, e)).map(|r| r == Some(true)),
                    }
                })
            })?;
            if found {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `casesm *? p, …` and `constructorm *? p, …`.
    pub(super) fn tac_cases_matching(&mut self, stx: &Syntax, constructor: bool, goals: &mut Goals) -> R<()> {
        let recursive = stx.arg(1).nargs() > 0;
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let patterns = self.cases_patterns(&stx.arg(stx.nargs() - 1))?;
        let mut matcher = |me: &mut Self, e: Expr| me.matches_patterns(&patterns, e);
        let mut new = Vec::new();
        if !constructor {
            self.cases_matching(g, recursive, &mut matcher, &mut new)?;
        } else if recursive {
            self.constructor_matching(g, &mut matcher, &mut new)?;
        } else {
            let target = self.enter_goal(g);
            new = if matcher(self, target)? { self.constructor_core(g, ApplyConfig::default())? } else { vec![g] };
        }
        if new == [g] {
            return err("no match");
        }
        goals.splice(0..1, new);
        Ok(())
    }

    // `tauto`.

    /// The matchers of `tauto`: the head of `e` with reducible definitions unfolded.
    fn tauto_matches(&mut self, shapes: Shapes, e: Expr) -> R<bool> {
        let e = self.m.instantiate_mvars(e);
        let e = self.m.whnf_r(e)?;
        let (f, args) = self.m.st_ref().app_args(e);
        let Some(name) = self.m.st_ref().const_name(f) else { return Ok(false) };
        let n = args.len();
        Ok(match (self.m.st_ref().names.display(name).to_string().as_str(), shapes) {
            ("And", _) => n == 2,
            ("Or" , Shapes::Cases) => n == 2,
            ("False", Shapes::Cases) => n == 0,
            ("Exists", Shapes::Cases | Shapes::Finish) => n == 2,
            ("Iff", Shapes::Core | Shapes::Finish) => n == 2,
            ("True", Shapes::Core | Shapes::Finish) => n == 0,
            _ => false,
        })
    }

    /// `¬a`: `a`.
    fn tauto_not(&mut self, e: Expr) -> R<Option<Expr>> {
        Ok(self.tauto_app(e, "Not", 1)?.map(|args| args[0]))
    }

    fn tauto_app(&mut self, e: Expr, name: &str, n: usize) -> R<Option<Vec<Expr>>> {
        let e = self.m.whnf_r(e)?;
        let (f, args) = self.m.st_ref().app_args(e);
        let head = self.m.st_ref().const_name(f).is_some_and(|c| self.m.st_ref().names.display(c).to_string() == name);
        Ok((head && args.len() == n).then(|| args.to_vec()))
    }

    /// `(a : Prop) = b`.
    fn tauto_prop_eq(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let Some(args) = self.tauto_app(e, "Eq", 3)? else { return Ok(None) };
        let ty = self.m.whnf_r(args[0])?;
        let prop = self.m.st().sort(crate::level::LevelStore::ZERO);
        Ok((ty == prop).then_some((args[1], args[2])))
    }

    /// `(a : Prop) → b`.
    fn tauto_arrow(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let e = self.m.whnf_r(e)?;
        let E::Pi(_, _, a, b) = self.m.st_ref().get(e) else { return Ok(None) };
        Ok((!self.m.st_ref().has_loose_bvar(b, 0) && self.m.is_prop(a)?).then_some((a, b)))
    }

    fn tauto_decidable(&mut self, p: Expr) -> R<Expr> {
        let ty = self.mk_const_app("Decidable", &[], &[p]);
        match self.m.synth_instance(ty)? {
            Some(inst) => Ok(inst),
            None => err("no `Decidable` instance"),
        }
    }

    /// The proof `distribNotOnceAt` replaces the hypothesis `h : e` by.
    fn distrib_not_proof(&mut self, h: Expr, e: Expr) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        if !self.m.is_prop(e)? {
            return err("not a proposition");
        }
        if let Some(p) = self.tauto_not(e)? {
            if let Some((a, b)) = self.tauto_prop_eq(p)? {
                let iff = self.mk_const_app("Iff", &[], &[a, b]);
                let propext = self.mk_const_app("propext", &[], &[a, b]);
                return Ok(self.mk_const_app("mt", &[], &[iff, p, propext, h]));
            }
            let by = |me: &mut Self, name: &str, (a, b): (Expr, Expr), on: Expr, not: bool| -> R<Expr> {
                // `name.mp h`, whose sides are read off the lemma's type.
                let inst = if on == p { None } else { Some(me.tauto_decidable(on)?) };
                let mut args = if not { vec![b, a] } else { vec![a, b] };
                args.extend(inst);
                let iff = me.mk_const_app(name, &[], &args);
                me.iff_mp(iff, h)
            };
            if let Some(args) = self.tauto_app(p, "And", 2)? {
                return by(self, "Decidable.not_and_iff_not_or_not'", (args[0], args[1]), args[1], true);
            }
            if let Some(args) = self.tauto_app(p, "Or", 2)? {
                return by(self, "not_or", (args[0], args[1]), p, false);
            }
            // `¬(a ≠ b)` and `¬¬a`.
            if let Some(q) = self.tauto_not(p)? {
                let inst = self.tauto_decidable(q)?;
                return Ok(self.mk_const_app("Decidable.of_not_not", &[], &[q, inst, h]));
            }
            if let Some((a, b)) = self.tauto_arrow(p)? {
                return by(self, "Decidable.not_imp_iff_and_not", (a, b), a, false);
            }
            if let Some(args) = self.tauto_app(p, "Iff", 2)? {
                return by(self, "Decidable.not_iff", (args[0], args[1]), args[1], true);
            }
            return err("distribNot found nothing to work on");
        }
        if let Some((a, b)) = self.tauto_prop_eq(e)? {
            return Ok(self.mk_const_app("Eq.to_iff", &[], &[a, b, h]));
        }
        if let Some(args) = self.tauto_app(e, "Iff", 2)? {
            let inst = self.tauto_decidable(args[1])?;
            let iff = self.mk_const_app("Decidable.iff_iff_and_or_not_and_not", &[], &[args[0], args[1], inst]);
            return self.iff_mp(iff, h);
        }
        if let Some((a, b)) = self.tauto_arrow(e)? {
            if self.tauto_app(b, "False", 0)?.is_some() {
                return err("distribNot found nothing to work on with negation");
            }
            let inst = self.tauto_decidable(a)?;
            return Ok(self.mk_const_app("Decidable.not_or_of_imp", &[], &[a, b, inst, h]));
        }
        err("distribNot found nothing to work on")
    }

    /// `iff.mp h`.
    fn iff_mp(&mut self, iff: Expr, h: Expr) -> R<Expr> {
        let ty = self.m.infer(iff)?;
        let (_, args) = self.m.st_ref().app_args(ty);
        let (a, b) = (args[0], args[1]);
        Ok(self.mk_const_app("Iff.mp", &[], &[a, b, iff, h]))
    }

    /// `distribNot`: each hypothesis, the last first, up to three times.
    fn distrib_not(&mut self, mut g: u32) -> R<u32> {
        self.enter_goal(g);
        for mut x in self.local_hyps().into_iter().rev() {
            for _ in 0..3 {
                let step = self.observing(|me| {
                    me.enter_goal(g);
                    let ty = me.m.fdecl(x).ty;
                    let h = me.m.st().fvar(x);
                    let proof = me.distrib_not_proof(h, ty)?;
                    let ty = me.m.infer(proof)?;
                    let lctx = me.m.lctx();
                    let name = me.m.local_name(lctx, x);
                    let (new, next) = me.replace_hyp(g, x, name, ty, proof)?;
                    let lctx = me.m.mdecl(next).lctx;
                    if me.m.ctx_contains(lctx, x) {
                        return err("the hypothesis cannot be cleared");
                    }
                    Ok((new, next))
                })?;
                let Some((new, next)) = step else { break };
                (x, g) = (new, next);
            }
        }
        self.enter_goal(g);
        Ok(g)
    }

    /// `tac <;> …` over the goals: `f` on each goal not assigned yet, the new goals in order.
    pub(super) fn each_goal(&mut self, goals: &mut Goals, f: &mut dyn FnMut(&mut Self, &mut Goals) -> R<()>) -> R<()> {
        let mut out = Vec::new();
        for g in std::mem::take(goals) {
            if self.m.is_assigned(g) {
                continue;
            }
            let mut one = vec![g];
            f(self, &mut one)?;
            self.prune(&mut one);
            out.extend(one);
        }
        *goals = out;
        Ok(())
    }

    /// `tryTactic`: whether it succeeded.
    pub(super) fn try_tactic(&mut self, tac: &Syntax, goals: &mut Goals) -> R<bool> {
        Ok(self.backtracking(goals, |me, goals| me.eval_tactic(tac, goals))?.is_ok())
    }

    /// `liftMetaTactic (fun m => do pure [(← m.intros!).2])`: at most one binder, which is what `intros!` introduces.
    fn intros_bang(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        if let Some((_, new)) = self.caught(|me| me.intro_n(g, 1, &[], false, false))? {
            goals[0] = new;
        }
        Ok(())
    }

    /// `tautoCore` and the finishing stage.
    fn tautology(&mut self, goals: &mut Goals) -> R<()> {
        let contradiction = self.stx(r#"(Lean.Parser.Tactic.contradiction "contradiction")"#, &[]);
        let assumption = self.stx(r#"(Lean.Parser.Tactic.assumption "assumption")"#, &[]);
        let rfl = self.stx(r#"(Lean.Parser.Tactic.tacticRfl "rfl")"#, &[]);
        let (lemma, mpr) = (self.quoted_global("Classical.or_iff_not_imp_left"), Syntax::ident(self.m.n("mpr")));
        let or_imp = self.stx(
            r#"(Lean.Parser.Tactic.refine "refine" (Lean.Parser.Term.app (Lean.Parser.Term.proj $lemma "." $mpr) (null (Lean.Parser.Term.syntheticHole "?" "_"))))"#,
            &[("lemma", Bind::One(lemma)), ("mpr", Bind::One(mpr))],
        );
        self.try_tactic(&contradiction, goals)?;
        self.try_tactic(&assumption, goals)?;
        loop {
            let step = self.backtracking(goals, |me, goals| {
                me.prune(goals);
                let before = goals.clone();
                me.each_goal(goals, &mut |me, goals| {
                    me.intros_bang(goals)?;
                    let g = me.main_goal(goals)?;
                    let g = me.distrib_not(g)?;
                    goals.clear();
                    me.cases_matching(g, true, &mut |me, e| me.tauto_matches(Shapes::Cases, e), goals)?;
                    me.each_goal(goals, &mut |me, goals| me.try_tactic(&contradiction, goals).map(drop))?;
                    me.each_goal(goals, &mut |me, goals| me.try_tactic(&or_imp, goals).map(drop))?;
                    me.each_goal(goals, &mut |me, goals| me.intros_bang(goals))?;
                    me.each_goal(goals, &mut |me, goals| {
                        let g = me.main_goal(goals)?;
                        goals.clear();
                        me.constructor_matching(g, &mut |me, e| me.tauto_matches(Shapes::Core, e), goals)
                    })?;
                    me.each_goal(goals, &mut |me, goals| me.try_tactic(&assumption, goals).map(drop))
                })?;
                me.prune(goals);
                if *goals == before { err("no progress") } else { Ok(()) }
            })?;
            if step.is_err() {
                break;
            }
        }
        self.each_goal(goals, &mut |me, goals| {
            loop {
                if me.try_tactic(&rfl, goals)? {
                    continue;
                }
                let searched = me.backtracking(goals, |me, goals| {
                    let g = me.main_goal(goals)?;
                    let with = Assumptions {
                        locals: true,
                        add: ["rfl", "trivial", "congrFun", "congrArg"].map(|n| me.quoted_global(n)).to_vec(),
                        remove: Vec::new(),
                    };
                    me.solve_by_elim(&SearchConfig::default(), &with, g)?;
                    me.prune(goals);
                    Ok(())
                })?;
                if searched.is_ok() {
                    continue;
                }
                let split = me.backtracking(goals, |me, goals| {
                    let g = me.main_goal(goals)?;
                    let target = me.enter_goal(g);
                    if !me.tauto_matches(Shapes::Finish, target)? {
                        return err("no match");
                    }
                    let new = me.constructor_core(g, ApplyConfig::default())?;
                    goals.splice(0..1, new);
                    Ok(())
                })?;
                if split.is_err() {
                    return Ok(());
                }
            }
        })
    }

    pub(super) fn tac_tauto(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        // `Config` has no fields: a setting is an error.
        if !self.config_items(&stx.arg(1), "tauto")?.is_empty() {
            return Err(unsupported("a configuration of `tauto`"));
        }
        let g = self.main_goal(goals)?;
        let mut inner = vec![g];
        self.with_classical(|me| me.tautology(&mut inner))?;
        self.prune(&mut inner);
        if !inner.is_empty() {
            return self.throw_tactic_ex("tauto", g, "failed".into());
        }
        goals.remove(0);
        Ok(())
    }
}
