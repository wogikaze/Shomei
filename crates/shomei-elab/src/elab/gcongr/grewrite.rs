//! Mathlib's `grewrite`, `grw`, `apply_rw` and their kin (`Mathlib/Tactic/GRewrite/`): rewriting with any relation,
//! by the lemmas of `gcongr`.

use super::{Lemma, Run};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::lean_meta::unsupported;
use crate::elab::tactic::{Goals, RewriteConfig};
use crate::elab::tactic_config::CfgVal;
use crate::expr::{BI, E, Expr};
use crate::meta::kabstract::Occurrences;
use crate::meta::{Ctx, Ex, MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::FxHashSet;
use std::collections::VecDeque;

/// `GRewrite.Config`.
struct Config {
    rw: RewriteConfig,
    use_rewrite: bool,
    implication: bool,
    kabstract: bool,
}

/// What the tactics have besides their configuration.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::elab) enum Form {
    Plain,
    /// `apply_rw`, `apply_rewrite`: `+implicationHyp`.
    Apply,
    /// `nth_grw`, `nth_grewrite`: `+useKAbstract (occs := .pos [n, …])`.
    Nth,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Progress {
    NoMatch,
    Matched,
    OutOfScope,
}

/// `GRewriteLemma`, and the state of the congruence loop.
struct Rule<'a> {
    symm: bool,
    proof: Expr,
    ty: Expr,
    pattern: Expr,
    mvars: Vec<u32>,
    cfg: &'a Config,
    /// The terms with nothing to rewrite, by relation and direction.
    cache: FxHashSet<(Option<Expr>, Expr, bool)>,
    progress: Progress,
}

impl<C: Core> Elab<C> {
    /// `getRel'`.
    fn relation_parts(&mut self, e: Expr) -> Option<(Name, Option<Expr>, Expr, Expr)> {
        let (name, lhs, rhs) = self.relation_of(e)?;
        let rel = match self.m.st_ref().get(e) {
            E::App(f, _) => match self.m.st_ref().get(f) {
                E::App(rel, _) => Some(rel),
                _ => return None,
            },
            _ => None,
        };
        Some((name, rel, lhs, rhs))
    }

    /// `makeGCongrGoal`: what `e` becomes, and the goal that says so.
    fn grw_goal(&mut self, rel: Option<Expr>, e: Expr, forward: bool) -> R<(Expr, Expr)> {
        let (new, ty) = match rel {
            Some(rel) => {
                let ty = self.m.infer(rel)?;
                let ty = self.m.whnf(ty)?;
                let E::Pi(_, _, d1, rest) = self.m.st_ref().get(ty) else { return err("not a relation") };
                let E::Pi(_, _, d2, _) = self.m.st_ref().get(rest) else { return err("not a relation") };
                if self.m.st_ref().has_loose_bvar(d2, 0) {
                    return err("grw: a dependent relation");
                }
                let new = self.m.new_mvar(if forward { d2 } else { d1 }, MKind::Natural);
                let sides = if forward { [e, new] } else { [new, e] };
                (new, self.m.st().apps(rel, &sides))
            }
            None => {
                let new = self.m.new_type_mvar();
                let (d, b) = if forward { (e, new) } else { (new, e) };
                (new, self.grw_arrow(d, b))
            }
        };
        Ok((new, self.m.new_mvar(ty, MKind::Natural)))
    }

    fn grw_arrow(&mut self, d: Expr, b: Expr) -> Expr {
        let a = self.m.n("_a");
        self.m.st().mk(E::Pi(a, BI::Default, d, b))
    }

    /// `GRewriteLemma.apply`.
    fn grw_apply(&mut self, rule: &Rule, goal: Expr, symm: bool) -> R<bool> {
        let (proof, ty) = if symm {
            match self.observing(|me| me.symm_proof(rule.proof))? {
                Some(found) => found,
                None => return Ok(false),
            }
        } else {
            (rule.proof, rule.ty)
        };
        let g = self.mvar_id(goal);
        let offset = std::mem::replace(&mut self.m.cfg_mut().no_offset, !rule.cfg.rw.offset_constraints);
        let r = self.at_transparency(rule.cfg.rw.transparency, |me| {
            let target = me.m.mdecl(g).ty;
            if me.m.is_def_eq(target, ty)? {
                me.m.assign(g, proof);
                return Ok(true);
            }
            let table = me.lib_table(super::FORWARD);
            let extensions: Vec<String> =
                table.entries.iter().rev().map(|&i| me.m.st_ref().names.display(me.m.info().lib_entries[i].name).to_string()).collect();
            for ext in extensions {
                if matches!(ext.as_str(), "Mathlib.Tactic.GCongr.exact" | "Mathlib.Tactic.GCongr.exactRefl") {
                    continue;
                }
                if me.observing(|me| me.forward(&ext, proof, g))?.is_some() {
                    return Ok(true);
                }
            }
            Ok(false)
        });
        self.m.cfg_mut().no_offset = offset;
        r
    }

    /// `findGCongrLemmas?'`: the lemmas for `head` on the side that is rewritten.
    fn grw_lemmas(&mut self, rel: Name, head: Name, forward: bool, arity: usize) -> Vec<Lemma> {
        let key = (rel, head, arity);
        let table = self.lib_table(super::LEMMAS);
        let mut found: Vec<Lemma> = Vec::new();
        for &i in &table.entries {
            let entry = &self.m.info().lib_entries[i];
            if !entry.names.contains(&head) {
                continue;
            }
            let lemma = Lemma::of_entry(entry);
            if !lemma.keys.contains(&key) {
                continue;
            }
            let at = found.iter().position(|l| l.prio_le(&lemma)).unwrap_or(found.len());
            found.insert(at, lemma);
        }
        found.retain(|l| (if forward { l.keys.first() } else { l.keys.last() }).is_some_and(|k| k.1 == head));
        found
    }

    /// `processGCongrHypothesisAux`.
    fn grw_main_goal(&mut self, run: &mut Run, rule: &mut Rule, g: u32, forward: bool) -> R<bool> {
        let ty = self.m.mdecl(g).ty;
        let ty = self.m.whnf(ty)?;
        let Some((name, rel, lhs, rhs)) = self.relation_parts(ty) else { return err("internal `grewrite` error: invalid `gcongr` goal") };
        let (target, new) = if forward { (lhs, rhs) } else { (rhs, lhs) };
        let Some((result, proof)) = self.grw_core(run, rule, name, rel, target, forward)? else { return Ok(false) };
        let (f, xs) = {
            let (f, xs) = self.m.st_ref().app_args(new);
            (f, xs.to_vec())
        };
        let E::MVar(m) = self.m.st_ref().get(f) else { return Err(unsupported("a side of a `gcongr` goal that is known before `grw`")) };
        let value = self.m.mk_lambda(&xs, result)?;
        self.m.assign(m, value);
        self.m.assign(g, proof);
        Ok(true)
    }

    /// `processGCongrHypothesis`: under the variables that the lemma introduced, the metavariables of the rule may
    /// stand for terms with them.
    fn grw_hypothesis(&mut self, run: &mut Run, rule: &mut Rule, g: u32, forward: bool) -> R<bool> {
        let (outer, inner) = (self.m.lctx(), self.m.mdecl(g).lctx);
        if inner == outer {
            return self.grw_main_goal(run, rule, g, forward);
        }
        self.m.set_lctx(inner);
        let r = self.grw_under(run, rule, g, forward, outer, inner);
        self.m.set_lctx(outer);
        r
    }

    fn grw_under(&mut self, run: &mut Run, rule: &mut Rule, g: u32, forward: bool, outer: Ctx, inner: Ctx) -> R<bool> {
        if rule.progress != Progress::NoMatch {
            return self.grw_main_goal(run, rule, g, forward);
        }
        let saved = self.m.save();
        for &m in &rule.mvars {
            self.m.set_mvar_lctx(m, inner);
        }
        let r = self.grw_main_goal(run, rule, g, forward)?;
        if rule.progress == Progress::NoMatch {
            self.m.restore(saved);
            return Ok(r);
        }
        let known = self.m.ctx_fvars(outer);
        for m in rule.mvars.clone() {
            let assigned = self.m.is_assigned(m);
            let e = self.m.st().mvar(m);
            let value = self.m.instantiate_mvars(e);
            if !assigned || !self.fvars_of(value).iter().all(|x| known.contains(x)) {
                rule.progress = Progress::OutOfScope;
                break;
            }
        }
        Ok(r)
    }

    /// `processGCongrLemma`.
    fn grw_by_lemma(&mut self, run: &mut Run, rule: &mut Rule, goal: Expr, lemma: &Lemma, forward: bool) -> R<bool> {
        let g = self.mvar_id(goal);
        let here = self.m.lctx();
        let applied = self.observing(|me| me.apply_gcongr_lemma(run, g, lemma))?;
        self.m.set_lctx(here);
        let Some((main, side)) = applied else { return Ok(false) };
        let mut any = false;
        for (g, contra) in main {
            if rule.progress != Progress::OutOfScope && self.grw_hypothesis(run, rule, g, forward != contra)? {
                any = true;
                continue;
            }
            let closed = self.refl_or_id(g, T::Instances)?;
            self.m.set_lctx(here);
            if !closed {
                return Ok(false);
            }
        }
        if !any {
            return Ok(false);
        }
        for m in side {
            let ty = self.m.mdecl(m).ty;
            let ty = self.m.instantiate_mvars(ty);
            if self.m.is_class(ty)?.is_some() {
                if let Some(inst) = self.nn_synth_ty(ty)? {
                    self.m.assign(m, inst);
                }
            } else {
                self.close_side_goal(run, m)?;
                self.m.set_lctx(here);
            }
        }
        Ok(true)
    }

    /// `grewriteCore`: what `e` becomes, with the proof that it is so related to `e`.
    fn grw_core(&mut self, run: &mut Run, rule: &mut Rule, name: Name, rel: Option<Expr>, e: Expr, forward: bool) -> R<Option<(Expr, Expr)>> {
        if !self.m.tick() {
            return Err(self.m.limit_error("grewrite"));
        }
        self.with_inc_rec_depth(|me| me.grw_step(run, rule, name, rel, e, forward))
    }

    fn grw_step(&mut self, run: &mut Run, rule: &mut Rule, name: Name, rel: Option<Expr>, e: Expr, forward: bool) -> R<Option<(Expr, Expr)>> {
        let e = self.m.instantiate_mvars(e);
        let rel = rel.map(|r| self.m.instantiate_mvars(r));
        let key = (rel, e, forward);
        if rule.cache.contains(&key) {
            return Ok(None);
        }
        let (new, goal) = self.grw_goal(rel, e, forward)?;
        if self.m.same_head(e, rule.pattern) && self.grw_apply(rule, goal, forward == rule.symm)? {
            rule.progress = Progress::Matched;
            return Ok(Some((new, goal)));
        }
        if let Some((head, arity)) = self.congr_head(e) {
            let mut lemmas = self.grw_lemmas(name, head, forward, arity);
            if name == self.m.n("_Implies") {
                lemmas.extend(self.rel_imp_rel(arity));
            }
            let goals = run.goals.len();
            for lemma in lemmas.iter().filter(|l| l.for_grw) {
                let saved = self.m.save();
                if self.grw_by_lemma(run, rule, goal, lemma, forward)? {
                    let result = self.m.instantiate_mvars(new);
                    // The name and the kind of the variable are those of the term that was rewritten.
                    let result = match (self.m.st_ref().get(e), self.m.st_ref().get(result)) {
                        (E::Pi(x, bi, ..), E::Pi(_, _, d, b)) => self.m.st().mk(E::Pi(x, bi, d, b)),
                        _ => result,
                    };
                    return Ok(Some((result, goal)));
                }
                if run.goals.len() != goals {
                    return Err(unsupported("side goals of a lemma that `grw` gave up"));
                }
                self.m.restore(saved);
            }
        }
        rule.cache.insert(key);
        Ok(None)
    }

    /// `grewriteUsingKAbstract`.
    fn grw_kabstract(&mut self, e: Expr, hrel: Expr, [pattern, replacement]: [Expr; 2], forward: bool, cfg: &Config) -> R<(Expr, Expr, Goals)> {
        let abst = self.m.with_transparency(cfg.rw.transparency, |m| {
            let old = std::mem::replace(&mut m.cfg_mut().no_offset, !cfg.rw.offset_constraints);
            let r = m.kabstract(e, pattern, &cfg.rw.occurrences);
            m.cfg_mut().no_offset = old;
            r
        })?;
        if self.m.st_ref().ex.lbr(abst) == 0 {
            return err("did not find instance of the pattern in the target expression");
        }
        let new = self.m.st().instantiate1(abst, replacement);
        let new = self.m.instantiate_mvars(new);
        self.m.check(new)?;
        let hint = self.m.n("binderNameHint");
        let new = if self.mentions_any(replacement, &[hint]) { self.resolve_binder_name_hint(new) } else { new };
        let marked = self.hole_mark(pattern);
        let old = self.m.st().instantiate1(abst, marked);
        let imp = if forward { self.grw_arrow(old, new) } else { self.grw_arrow(new, old) };
        let goal = self.m.new_mvar(imp, MKind::Natural);
        let g = self.mvar_id(goal);
        let mut run = Run { goals: Vec::new(), patterns: VecDeque::new(), terms: Some(vec![hrel]), must_close: true };
        let here = self.m.lctx();
        self.gcongr_go(&mut run, g, Some(forward), 1_000_000)?;
        self.m.set_lctx(here);
        Ok((new, goal, run.goals))
    }

    /// `MVarId.grewrite`: what `e` becomes, the proof of the implication, and the new goals.
    fn grewrite(&mut self, g: u32, e: Expr, given: Expr, mut mvars: Vec<u32>, forward: bool, symm: bool, cfg: &Config) -> R<(Expr, Expr, Goals)> {
        self.enter_goal(g);
        let ty = self.m.infer(given)?;
        let ty = self.m.instantiate_mvars(ty);
        let most = if cfg.implication {
            let mut n = 0usize;
            let mut t = ty;
            while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                (n, t) = (n + 1, b);
            }
            let Some(n) = n.checked_sub(1) else { return err("invalid implication") };
            n
        } else {
            usize::MAX
        };
        let (ms, bis, ty) = self.at_transparency(T::Reducible, |me| me.meta_telescope(ty, most))?;
        let ty = self.cleanup_annotations(ty);
        let (head, args) = self.head_name_args(ty);
        if cfg.use_rewrite && matches!((head.as_str(), args.len()), ("Iff", 2) | ("Eq", 3)) {
            let (new, proof, goals) = self.rewrite_core(g, e, given, symm, &cfg.rw)?;
            let u = self.m.get_level(e)?;
            let proof = self.mk_const_app(if forward { "Eq.mp" } else { "Eq.mpr" }, &[u], &[e, new, proof]);
            return Ok((new, proof, goals));
        }
        let hrel = self.m.st().apps(given, &ms);
        let Some((_, lhs, rhs)) = self.relation_of(ty) else { return err("`grewrite`: not a relation") };
        let (pattern, replacement) = if symm { (rhs, lhs) } else { (lhs, rhs) };
        if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(pattern)), E::MVar(_)) {
            return err("`grewrite`: the pattern is a metavariable");
        }
        let e = self.m.instantiate_mvars(e);
        let (new, proof, side) = if cfg.kabstract {
            self.grw_kabstract(e, hrel, [pattern, replacement], forward, cfg)?
        } else {
            self.at_transparency(T::Reducible, |me| {
                let normal = me.m.whnf(ty)?;
                let Some((_, l, r)) = me.relation_of(normal) else { return err("`grewrite`: not a valid relation") };
                // Relations that swap their sides, as `≥`.
                let symm = if (l, r) == (lhs, rhs) {
                    symm
                } else if (l, r) == (rhs, lhs) {
                    !symm
                } else {
                    return err("`grewrite`: not a valid relation");
                };
                mvars.extend(ms.iter().map(|&m| me.mvar_id(m)));
                let mut rule = Rule { symm, proof: hrel, ty, pattern, mvars, cfg, cache: FxHashSet::default(), progress: Progress::NoMatch };
                let mut run = Run { goals: Vec::new(), patterns: VecDeque::new(), terms: None, must_close: false };
                let implies = me.m.n("_Implies");
                match me.grw_core(&mut run, &mut rule, implies, None, e, forward)? {
                    Some((new, proof)) => Ok((new, proof, run.goals)),
                    None => err("`grewrite` did not find a rewrite in the target expression"),
                }
            })?
        };
        self.synth_app_instances(&ms, &bis, !self.m.opts().skip_assigned_instances, false, |_| Ex::error("`grewrite` failed: failed to assign synthesized instance"))?;
        self.append_parent_tag(g, &ms, &bis);
        let mut goals: Goals = side;
        goals.extend(ms.iter().map(|&m| self.mvar_id(m)));
        goals.retain(|&m| !self.m.is_assigned(m));
        for m in self.mvars_no_delayed(given) {
            if !goals.contains(&m) {
                goals.push(m);
            }
        }
        Ok((new, proof, goals))
    }

    /// `elabGRewrite`.
    fn elab_grewrite(&mut self, g: u32, e: Expr, term: &Syntax, forward: bool, symm: bool, cfg: &Config) -> R<(Expr, Expr, Goals)> {
        let (new, proof, goals) = self.with_synthesize(|me| {
            let mark = me.m.num_mvars() as u32;
            let given = me.elab_tactic_term(term, None, crate::elab::Postpone::Yes)?;
            if me.has_synthetic_sorry(given) {
                return Err(Ex::abort_tactic());
            }
            if me.m.occurs_mvar(g, given) {
                return err("Occurs check failed: the rule contains the goal");
            }
            let mut mvars = me.mvars_no_delayed(given);
            mvars.retain(|&m| m >= mark);
            let here = me.m.lctx();
            for &m in &mvars {
                let ctx = me.m.mdecl(m).lctx;
                if ctx != here {
                    let known = me.m.ctx_fvars(here);
                    if me.m.ctx_fvars(ctx).iter().any(|x| !known.contains(x)) {
                        return Err(unsupported("a rule of `grw` with a hole under a binder"));
                    }
                }
            }
            let (new, proof, mut goals) = me.grewrite(g, e, given, mvars, forward, symm, cfg)?;
            goals.retain(|&m| m >= mark);
            Ok((new, proof, goals))
        })?;
        Ok((new, proof, self.finish_rewrite_goals(goals)?))
    }

    /// One rule at the target or at the hypothesis `x`.
    fn grewrite_at(&mut self, term: &Syntax, symm: bool, x: Option<u32>, cfg: &Config, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (next, new) = match x {
            None => {
                let target = self.m.mdecl(g).ty;
                let (new, proof, side) = self.elab_grewrite(g, target, term, false, symm, cfg)?;
                let next = self.new_goal_of(g, new);
                let value = self.m.st().apps(proof, &[next]);
                self.m.assign(g, value);
                (self.mvar_id(next), side)
            }
            Some(x) => {
                let ty = self.m.fdecl(x).ty;
                let (new, proof, side) = self.elab_grewrite(g, ty, term, true, symm, cfg)?;
                let xe = self.m.st().fvar(x);
                let value = self.m.st().apps(proof, &[xe]);
                let name = self.m.local_name(self.m.mdecl(g).lctx, x);
                (self.replace_hyp(g, x, name, new, value)?.1, side)
            }
        };
        goals.splice(0..1, std::iter::once(next).chain(new));
        Ok(())
    }

    /// `elabGRewriteConfig`, with what the form of the tactic adds.
    fn grw_config(&mut self, stx: &Syntax, form: Form, nums: &Syntax) -> R<Config> {
        let new = || Config { rw: RewriteConfig::default(), use_rewrite: true, implication: false, kabstract: false };
        let mut cfg = new();
        for item in self.config_items(stx, "grewrite")? {
            match item {
                None => cfg = new(),
                Some((field, CfgVal::Bool(b))) if field == "useRewrite" => cfg.use_rewrite = b,
                Some((field, CfgVal::Bool(b))) if field == "implicationHyp" => cfg.implication = b,
                Some((field, CfgVal::Bool(b))) if field == "useKAbstract" => cfg.kabstract = b,
                Some((field, value)) => Self::rw_setting(&mut cfg.rw, &field, &value)?,
            }
        }
        match form {
            Form::Plain => {}
            Form::Apply => cfg.implication = true,
            Form::Nth => {
                cfg.kabstract = true;
                if nums.args().is_empty() {
                    return Err(unsupported("`nth_grw` with no number"));
                }
                let nums: Option<Vec<u64>> = nums.args().iter().map(|n| n.arg(0).atom_val().and_then(|n| n.parse().ok())).collect();
                cfg.rw.occurrences = Occurrences::Pos(nums.ok_or_else(|| unsupported("a numeral of `nth_grw`"))?);
            }
        }
        Ok(cfg)
    }

    /// The tactics of the family: `tac cfg n…? rules loc`, with `rfl` after the ones that are named `rw`.
    pub(in crate::elab) fn tac_grewrite(&mut self, stx: &Syntax, form: Form, rfl: bool, goals: &mut Goals) -> R<()> {
        let n = stx.nargs();
        let (rules, loc) = (stx.arg(n - 2), stx.arg(n - 1));
        // `nth_grw`'s numbers come before the rules (after what the `ppSpace` of a `macro` leaves).
        let cfg = self.grw_config(&stx.arg(1), form, &stx.arg(n - 3))?;
        let plain = self.m.n("Mathlib.Tactic.GRewrite.grewriteSeq");
        let tactic = if stx.kind() == plain {
            stx.clone()
        } else {
            let token = Syntax::atom("grewrite").quoted_at(stx.synth_info());
            Syntax::node(plain, vec![token, stx.arg(1), rules.clone(), loc.clone()])
        };
        self.with_rw_rules(&tactic, &rules, goals, |me, term, symm, goals| {
            let loc = me.expand_location(&loc);
            me.with_location(
                &loc,
                goals,
                |me, x, goals| me.grewrite_at(term, symm, x, &cfg, goals),
                |_, _| err("did not find instance of the pattern in the current goal"),
            )
        })?;
        if rfl {
            self.annotated_rfl(&rules.arg(2), goals)?;
        }
        Ok(())
    }
}
