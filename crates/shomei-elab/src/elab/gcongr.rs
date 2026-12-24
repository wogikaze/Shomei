//! Mathlib's `gcongr`, `gconvert` and `rel` (`Mathlib/Tactic/GCongr/Core.lean`).
pub(super) mod grewrite;

use super::Elab;
use super::Postpone;
use super::lean_meta::unsupported;
use super::rcases::Pat;
use super::stx_tmpl::Bind;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr, KVal};
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::{Node, Syntax};
use std::collections::VecDeque;

const LEMMAS: &str = "Mathlib.Tactic.GCongr.gcongrExt";
const FORWARD: &str = "Mathlib.Tactic.GCongr.forwardExt";
const HOLE: &str = "gcongrHole";

/// `GCongrHyp`: the positions of a main hypothesis and its sides among the lemma's hypotheses, whether the sides are
/// swapped, and for each variable it binds its place among the arguments of the sides.
#[derive(Clone, Debug)]
struct MainHyp {
    lhs: usize,
    rhs: usize,
    hyp: usize,
    contra: bool,
    places: Vec<Option<usize>>,
}

#[derive(Clone, Debug)]
struct Lemma {
    name: Name,
    /// The relation, the head function of a side and its number of arguments: one for both sides, or one for each.
    keys: Vec<(Name, Name, usize)>,
    hyps: usize,
    prio: u32,
    varying: u32,
    main: Vec<MainHyp>,
    /// Whether `grw` uses it.
    for_grw: bool,
}

impl Lemma {
    fn of_entry(entry: &crate::info::LibEntry) -> Lemma {
        let mut nums = entry.nums.iter().map(|&n| n as usize);
        let mut next = || nums.next().unwrap_or(0);
        let (hyps, prio, varying, for_grw) = (next(), next() as u32, next() as u32, next() == 1);
        let nkeys = next();
        let keys = (0..nkeys).map(|i| (entry.names[2 * i], entry.names[2 * i + 1], next())).collect();
        let n = next();
        let main = (0..n)
            .map(|_| {
                let (lhs, rhs, hyp, contra, m) = (next(), next(), next(), next() == 1, next());
                MainHyp { lhs, rhs, hyp, contra, places: (0..m).map(|_| next().checked_sub(1)).collect() }
            })
            .collect();
        Lemma { name: entry.name, keys, hyps, prio, varying, main, for_grw }
    }

    /// `GCongrLemma.prioLE`.
    fn prio_le(&self, other: &Lemma) -> bool {
        self.prio.cmp(&other.prio).then(other.varying.cmp(&self.varying)).is_le()
    }
}

/// The state and the context of a run: the goals left, the patterns to introduce with, and what closes main goals.
struct Run {
    goals: Goals,
    patterns: VecDeque<Syntax>,
    /// The terms `rel` was given, or the hypotheses when there are none.
    terms: Option<Vec<Expr>>,
    /// Whether a main goal that is not closed is a failure.
    must_close: bool,
}

impl<C: Core> Elab<C> {
    /// `getRel`: the relation's name and its sides, for an application or an arrow.
    fn relation_of(&mut self, e: Expr) -> Option<(Name, Expr, Expr)> {
        match self.m.st_ref().get(e) {
            E::App(f, rhs) => {
                let E::App(rel, lhs) = self.m.st_ref().get(f) else { return None };
                match self.m.st_ref().get(self.m.st_ref().app_fn(rel)) {
                    E::Const(n, _) => Some((n, lhs, rhs)),
                    _ => None,
                }
            }
            E::Pi(_, _, lhs, rhs) if !self.m.st_ref().has_loose_bvar(rhs, 0) => Some((self.m.n("_Implies"), lhs, rhs)),
            _ => None,
        }
    }

    /// `updateRel` for the left-hand (`left`) or the right-hand side.
    fn with_side(&mut self, rel: Expr, e: Expr, left: bool) -> Expr {
        match self.m.st_ref().get(rel) {
            E::Pi(x, bi, d, b) => {
                let (d, b) = if left { (e, b) } else { (d, e) };
                self.m.st().mk(E::Pi(x, bi, d, b))
            }
            E::App(f, rhs) => {
                let E::App(r, lhs) = self.m.st_ref().get(f) else { return rel };
                let (lhs, rhs) = if left { (e, rhs) } else { (lhs, e) };
                self.m.st().apps(r, &[lhs, rhs])
            }
            _ => rel,
        }
    }

    /// `getCongrAppFnArgs`: the head function of a side and the number of its arguments.
    fn congr_head(&mut self, e: Expr) -> Option<(Name, usize)> {
        let e = self.cleanup_annotations(e);
        if let E::Pi(_, _, _, b) = self.m.st_ref().get(e) {
            return Some(if self.m.st_ref().has_loose_bvar(b, 0) { (self.m.n("_Forall"), 1) } else { (self.m.n("_Implies"), 2) });
        }
        let (f, args) = self.m.st_ref().app_args(e);
        match self.m.st_ref().get(f) {
            E::Const(n, _) => Some((n, args.len())),
            _ => None,
        }
    }

    /// `findGCongrLemmas?`: by priority, then the lemmas in which fewer arguments vary, then the newest.
    fn gcongr_lemmas(&mut self, rel: Name, lhs: Name, rhs: Name, arity: usize) -> Vec<Lemma> {
        let keys = if lhs == rhs { vec![(rel, lhs, arity)] } else { vec![(rel, lhs, arity), (rel, rhs, arity)] };
        let table = self.lib_table(LEMMAS);
        let mut found: Vec<Lemma> = Vec::new();
        for &i in &table.entries {
            let entry = &self.m.info().lib_entries[i];
            if entry.names.len() != 2 * keys.len() || !keys.iter().enumerate().all(|(k, key)| entry.names[2 * k] == key.0 && entry.names[2 * k + 1] == key.1) {
                continue;
            }
            let lemma = Lemma::of_entry(entry);
            if lemma.keys != keys {
                continue;
            }
            let at = found.iter().position(|l| l.prio_le(&lemma)).unwrap_or(found.len());
            found.insert(at, lemma);
        }
        found
    }

    fn hole_mark(&mut self, e: Expr) -> Expr {
        let k = self.m.n(HOLE);
        let kv = self.m.st().kv(&[(k, KVal::Bool(true))]);
        self.m.st().mdata(kv, e)
    }

    /// The term under the annotation of a pattern's hole, if `e` has it.
    fn marked_hole(&mut self, e: Expr) -> Option<Expr> {
        let E::MData(kv, b) = self.m.st_ref().get(e) else { return None };
        let k = self.m.n(HOLE);
        matches!(self.m.st_ref().kv_entries(kv), [(n, KVal::Bool(true))] if *n == k).then_some(b)
    }

    fn has_marked_hole(&mut self, e: Expr) -> bool {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            if self.marked_hole(e).is_some() {
                return true;
            }
            match self.m.st_ref().get(e) {
                E::App(a, b) | E::Lam(_, _, a, b) | E::Pi(_, _, a, b) => todo.extend([a, b]),
                E::Let(_, a, b, c, _) => todo.extend([a, b, c]),
                E::MData(_, a) | E::Proj(_, _, a) => todo.push(a),
                _ => {}
            }
        }
        false
    }

    /// `gcongrHole% e`.
    pub(super) fn elab_gcongr_hole(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let e = self.elab(&stx.arg(1), expected)?;
        Ok(self.hole_mark(e))
    }

    /// `MVarId.assignIfDefEq`.
    fn assign_if_def_eq(&mut self, g: u32, e: Expr) -> R<()> {
        let ty = self.enter_goal(g);
        let given = self.m.infer(e)?;
        if self.m.is_assigned(g) || !self.m.is_def_eq(ty, given)? {
            return err("the types do not agree");
        }
        self.m.assign(g, e);
        Ok(())
    }

    /// `MVarId.applyRflOrId`, whether it closed the goal.
    fn refl_or_id(&mut self, g: u32, t: T) -> R<bool> {
        let closed = self.observing(|me| {
            me.at_transparency(t, |me| {
                let ty = me.enter_goal(g);
                let ty = me.m.whnf_r(ty)?;
                if let E::Pi(x, bi, lhs, rhs) = me.m.st_ref().get(ty) {
                    if me.m.st_ref().has_loose_bvar(rhs, 0) || !me.m.is_def_eq(lhs, rhs)? {
                        return err("not of the form `p → p`");
                    }
                    let b = me.m.st().bvar(0);
                    let id = me.m.st().lam(x, bi, lhs, b);
                    me.m.assign(g, id);
                    return Ok(());
                }
                me.tac_apply_rfl(&mut vec![g])
            })
        })?;
        self.enter_goal(g);
        Ok(closed.is_some())
    }

    /// One `@[gcongr_forward]` extension on the proof `h` and the goal `g`.
    fn forward(&mut self, ext: &str, h: Expr, g: u32) -> R<()> {
        self.enter_goal(g);
        match ext {
            "Mathlib.Tactic.GCongr.exact" => self.assign_if_def_eq(g, h),
            // `mkAppOptM ``Eq.subst #[h, m]` gives the first two of six arguments, which is no application.
            "Mathlib.Tactic.GCongr.exactRefl" => err("failed to create an application of `Eq.subst`"),
            "Mathlib.Tactic.GCongr.exactLeOfLt" => {
                let c = self.m.n("le_of_lt");
                let c = self.const_fresh(c);
                let ty = self.m.infer(c)?;
                let (ms, ..) = self.meta_telescope(ty, usize::MAX)?;
                if ms.len() <= 4 {
                    return err("`le_of_lt` is not as expected");
                }
                let m = self.mvar_id(ms[4]);
                self.assign_if_def_eq(m, h)?;
                let e = self.m.st().apps(c, &ms);
                self.assign_if_def_eq(g, e)
            }
            "Mathlib.Tactic.GCongr.exactAntisymmRelLeft" => {
                let e = self.mk_app_m("AntisymmRel.left", &[h])?;
                self.assign_if_def_eq(g, e)
            }
            _ => Err(unsupported(format!("the `gcongr_forward` extension `{ext}`"))),
        }
    }

    /// The extensions of `gcongr_forward`, the newest first, by name.
    fn forward_extensions(&self, table: &super::norm_num::LibTable) -> R<Vec<String>> {
        let of = |&i: &usize| {
            let name = self.m.info().lib_entries[i].name;
            let shown = self.m.st_ref().names.display(name).to_string();
            self.builtin_known(name, || format!("the `gcongr_forward` extension `{shown}`"))?;
            Ok(shown)
        };
        table.entries.iter().rev().map(of).collect()
    }

    /// `MVarId.gcongrForward`.
    fn gcongr_forward(&mut self, hs: &[Expr], g: u32) -> R<bool> {
        self.at_transparency(T::Reducible, |me| {
            let table = me.lib_table(FORWARD);
            let extensions = me.forward_extensions(&table)?;
            for &h in hs {
                for ext in &extensions {
                    if me.observing(|me| me.forward(ext, h, g))?.is_some() {
                        return Ok(true);
                    }
                }
                me.enter_goal(g);
                let Some((h, _)) = me.observing(|me| me.symm_proof(h))? else { continue };
                for ext in &extensions {
                    if me.observing(|me| me.forward(ext, h, g))?.is_some() {
                        return Ok(true);
                    }
                }
            }
            Ok(false)
        })
    }

    fn close_main_goal(&mut self, run: &Run, g: u32) -> R<bool> {
        self.enter_goal(g);
        let hs = match &run.terms {
            Some(terms) => terms.clone(),
            None => self.local_hyps().into_iter().map(|x| self.m.st().fvar(x)).collect(),
        };
        let r = self.gcongr_forward(&hs, g);
        self.enter_goal(g);
        let closed = r?;
        if run.must_close && !closed { err("`grewrite`: could not discharge a goal") } else { Ok(closed) }
    }

    /// `dischargeSide`: `gcongr_discharger` on the goal, which is left when that does not close it.
    fn close_side_goal(&mut self, run: &mut Run, g: u32) -> R<()> {
        let tactic = self.stx("(Mathlib.Tactic.GCongr.tacticGcongr_discharger \"gcongr_discharger\")", &[]);
        let closed = self.backtracking(&mut Vec::new(), |me, _| {
            let g = me.intros(g)?;
            me.enter_goal(g);
            let mut goals = vec![g];
            me.eval_tactic(&tactic, &mut goals)?;
            me.prune(&mut goals);
            if goals.is_empty() { Ok(()) } else { err("the discharger left goals") }
        })?;
        if closed.is_err() {
            run.goals.push(g);
        }
        Ok(())
    }

    /// `preprocess` of `applyGCongrLemma`: no eta redexes among the arguments of either side.
    fn normal_relation(&mut self, e: Expr) -> R<Expr> {
        let e = self.m.whnf(e)?;
        let mut normal = |me: &mut Self, x: Expr| {
            let x = me.m.st().head_beta(x);
            let (f, args) = {
                let (f, args) = me.m.st_ref().app_args(x);
                (f, args.to_vec())
            };
            let args: Vec<Expr> = args.into_iter().map(|a| me.expr_eta(a)).collect();
            me.m.st().apps(f, &args)
        };
        match self.m.st_ref().get(e) {
            E::Pi(x, bi, l, r) => {
                let (l, r) = (normal(self, l), normal(self, r));
                Ok(self.m.st().mk(E::Pi(x, bi, l, r)))
            }
            E::App(f, r) => {
                let E::App(rel, l) = self.m.st_ref().get(f) else { return err("expected a relation") };
                let (l, r) = (normal(self, l), normal(self, r));
                Ok(self.m.st().apps(rel, &[l, r]))
            }
            _ => err("expected a relation"),
        }
    }

    /// `applyGCongrLemma`: the main goals, with whether their sides are swapped, and the side goals.
    fn apply_gcongr_lemma(&mut self, run: &mut Run, g: u32, lemma: &Lemma) -> R<(Vec<(u32, bool)>, Goals)> {
        let target = self.enter_goal(g);
        let c = self.const_fresh(lemma.name);
        let ty = self.m.infer(c)?;
        let (ms, infos, ty) = self.at_transparency(T::Default, |me| me.meta_telescope(ty, lemma.hyps))?;
        let ty = self.normal_relation(ty)?;
        if !self.approx_def_eq(target, ty)? {
            return err("the lemma does not apply");
        }
        let e = self.m.st().apps(c, &ms);
        self.m.assign(g, e);
        let mut side = Vec::new();
        for (i, &m) in ms.iter().enumerate() {
            let id = self.mvar_id(m);
            if self.m.is_assigned(id) || lemma.main.iter().any(|h| h.lhs == i || h.rhs == i || h.hyp == i) {
                continue;
            }
            if infos.get(i) == Some(&BI::Inst) {
                let ty = self.m.mdecl(id).ty;
                let ty = self.m.instantiate_mvars(ty);
                match self.m.synth_instance(ty) {
                    Ok(Some(inst)) => {
                        self.m.assign(id, inst);
                        continue;
                    }
                    Ok(None) => return err("failed to synthesize an instance"),
                    Err(ex) if ex.is_stuck() => {}
                    Err(ex) => return Err(ex),
                }
            }
            side.push(id);
        }
        let mut main = Vec::new();
        for h in &lemma.main {
            let id = self.mvar_id(ms[h.hyp]);
            let n = h.places.len();
            if !run.patterns.is_empty() {
                main.extend(self.gcongr_intro(run, id, n)?.into_iter().map(|g| (g, h.contra)));
                continue;
            }
            let (l, r) = (self.lambda_names(ms[h.lhs]), self.lambda_names(ms[h.rhs]));
            let from = if l.len() >= r.len() { l } else { r };
            let hole = self.m.n("_");
            let names: Vec<Name> = h.places.iter().map(|p| p.and_then(|p| from.get(p).copied()).unwrap_or(hole)).collect();
            let (_, g) = self.intro_n(id, n, &names, false, false)?;
            main.push((g, h.contra));
        }
        Ok((main, side))
    }

    fn lambda_names(&mut self, e: Expr) -> Vec<Name> {
        let mut e = self.m.instantiate_mvars(e);
        let mut names = Vec::new();
        while let E::Lam(x, _, _, b) = self.m.st_ref().get(e) {
            names.push(x);
            e = b;
        }
        names
    }

    /// `rintroWithPats`: `n` variables introduced with the patterns next in line, then with `_`.
    fn gcongr_intro(&mut self, run: &mut Run, g: u32, n: usize) -> R<Goals> {
        if n == 0 {
            return Ok(vec![g]);
        }
        let hole = self.m.n("_");
        let mut pats = Vec::new();
        for _ in 0..n {
            pats.push(match run.patterns.pop_front() {
                Some(p) => self.gcongr_pattern(&p)?,
                None => Pat::One(hole),
            });
        }
        self.enter_goal(g);
        self.rintro(g, &pats)
    }

    fn gcongr_pattern(&mut self, p: &Syntax) -> R<Pat> {
        let kind = self.m.st_ref().names.display(p.kind()).to_string();
        if kind != "Lean.Parser.Tactic.rintroPat.one" {
            return Err(unsupported("a `rintro` pattern with a binder in `gcongr`"));
        }
        self.parse_pat(&p.arg(0))
    }

    /// `MVarId.gcongr`: whether it made progress.  `side` says on which side of the relation the pattern is.
    fn gcongr_go(&mut self, run: &mut Run, g: u32, side: Option<bool>, depth: u64) -> R<bool> {
        self.with_inc_rec_depth(|me| me.gcongr_step(run, g, side, depth))
    }

    fn gcongr_step(&mut self, run: &mut Run, g: u32, side: Option<bool>, depth: u64) -> R<bool> {
        self.enter_goal(g);
        if side.is_none() && (self.refl_or_id(g, T::Reducible)? || self.close_main_goal(run, g)?) {
            return Ok(true);
        }
        let Some(depth) = depth.checked_sub(1) else {
            run.goals.push(g);
            return Ok(false);
        };
        let rel = self.at_transparency(T::Reducible, |me| me.target_r(g))?;
        let Some((name, lhs, rhs)) = self.relation_of(rel) else { return err("gcongr: the goal is not a relation") };
        if let Some(left) = side {
            let pattern = if left { lhs } else { rhs };
            if let Some(e) = self.marked_hole(pattern) {
                if self.close_main_goal(run, g)? {
                    return Ok(true);
                }
                let ty = self.with_side(rel, e, left);
                let new = self.replace_target_def_eq(g, ty)?;
                run.goals.push(new);
                return Ok(false);
            }
            if !self.has_marked_hole(pattern) {
                if self.refl_or_id(g, T::Default)? {
                    return Ok(true);
                }
                return err("gcongr: subgoal is not allowed by the provided pattern and is not closed by `rfl`");
            }
        }
        let implies = self.m.n("_Implies");
        let (lhs, rhs) = if name == implies { (self.m.whnf_r(lhs)?, self.m.whnf_r(rhs)?) } else { (lhs, rhs) };
        let heads = (self.congr_head(lhs), self.congr_head(rhs));
        let (Some((lh, ln)), Some((rh, rn))) = heads else {
            return self.gcongr_stuck(run, g, side, "gcongr: the head of a side is not a constant");
        };
        if ln != rn {
            return self.gcongr_stuck(run, g, side, "gcongr: the sides have a different number of arguments");
        }
        let mut lemmas = self.gcongr_lemmas(name, lh, rh, ln);
        if name == implies && ln >= 2 {
            lemmas.extend(self.rel_imp_rel(ln));
        }
        for lemma in &lemmas {
            let patterns = run.patterns.clone();
            let applied = self.observing(|me| me.at_transparency(T::Reducible, |me| me.apply_gcongr_lemma(run, g, lemma)))?;
            let Some((main, sides)) = applied else {
                run.patterns = patterns;
                self.enter_goal(g);
                continue;
            };
            for m in sides {
                self.close_side_goal(run, m)?;
            }
            for (m, contra) in main {
                self.gcongr_go(run, m, side.map(|left| left != contra), depth)?;
            }
            return Ok(true);
        }
        self.gcongr_stuck(run, g, side, "gcongr: no `@[gcongr]` lemma applies")
    }

    /// `relImpRelLemma`.
    fn rel_imp_rel(&mut self, arity: usize) -> Option<Lemma> {
        let main = |lhs, rhs, hyp, contra| MainHyp { lhs, rhs, hyp, contra, places: Vec::new() };
        let name = self.m.n("Mathlib.Tactic.GCongr.rel_imp_rel");
        let main = vec![main(5, 3, 7, true), main(4, 6, 8, false)];
        (arity >= 2).then(|| Lemma { name, keys: Vec::new(), hyps: 9, prio: 0, varying: 0, main, for_grw: true })
    }

    /// The goal is left when there is no pattern; with one, that is a failure.
    fn gcongr_stuck(&mut self, run: &mut Run, g: u32, side: Option<bool>, message: &str) -> R<bool> {
        if side.is_some() {
            return Err(crate::meta::Ex::error(message));
        }
        run.goals.push(g);
        Ok(false)
    }

    /// The pattern's holes `?_` marked.
    fn gcongr_template(&mut self, t: &Syntax) -> Syntax {
        let Node::Node(kind, args) = &*t.0 else { return t.clone() };
        if self.m.st_ref().names.display(*kind) == "Lean.Parser.Term.syntheticHole" {
            return self.stx("(Mathlib.Tactic.GCongr.gcongrHoleExpand \"gcongrHole%\" (Lean.Parser.Term.hole \"_\"))", &[]);
        }
        let args = args.iter().map(|a| self.gcongr_template(a)).collect();
        Syntax::with_info(Node::Node(*kind, args), t.1)
    }

    /// `runGCongr`.
    fn run_gcongr(&mut self, g: u32, template: Option<&Syntax>, patterns: &[Syntax]) -> R<Run> {
        let mut run = Run { goals: Vec::new(), patterns: patterns.iter().cloned().collect(), terms: None, must_close: false };
        let ty = self.at_transparency(T::Reducible, |me| me.target_r(g))?;
        let Some((_, lhs, _)) = self.relation_of(ty) else { return err("gcongr failed, not a relation") };
        let progress = match template {
            None => self.gcongr_go(&mut run, g, None, 1_000_000)?,
            Some(t) if self.m.st_ref().names.display(t.kind()) == "num" => {
                let Some(depth) = t.arg(0).atom_val().and_then(|n| n.parse().ok()) else { return err("number expected") };
                self.gcongr_go(&mut run, g, None, depth)?
            }
            Some(t) => {
                let t = self.gcongr_template(t);
                let lhs_ty = self.m.infer(lhs)?;
                let old = std::mem::replace(&mut self.ignore_tc_failures, true);
                let pattern = self.without_err_to_sorry(|me| me.elab(&t, Some(lhs_ty)));
                self.ignore_tc_failures = old;
                let pattern = pattern?;
                if !self.has_marked_hole(pattern) {
                    return err("invalid pattern, it doesn't contain any `?_`");
                }
                if !self.at_transparency(T::Reducible, |me| me.m.is_def_eq(pattern, lhs))? {
                    return err("invalid pattern, it does not match with the left-hand side");
                }
                let pattern = self.m.instantiate_mvars(pattern);
                let ty = self.with_side(ty, pattern, true);
                let g = self.replace_target_def_eq(g, ty)?;
                self.gcongr_go(&mut run, g, Some(true), 1_000_000)?
            }
        };
        if !progress {
            return err("`gcongr` did not make progress.");
        }
        Ok(run)
    }

    /// `gcongr template? (with pats)?`.
    pub(in crate::elab) fn tac_gcongr(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let template = (stx.arg(1).nargs() > 0).then(|| stx.arg(1).arg(0));
        let patterns = stx.arg(2).arg(1);
        let run = self.with_synthesize(|me| me.run_gcongr(g, template.as_ref(), patterns.args()))?;
        goals.splice(0..1, run.goals);
        Ok(())
    }

    /// `gconvert e (using template)? (with pats)?`.
    pub(in crate::elab) fn tac_gconvert(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        // The `ppSpace` of the syntax makes no child.
        let (e, using, with) = (stx.arg(1), stx.arg(2), stx.arg(3));
        let e = self.elab_tactic_term(&e, None, Postpone::No)?;
        self.enter_goal(g);
        let ty = self.m.infer(e)?;
        let name = self.m.n("_a");
        let imp = self.m.st().mk(E::Pi(name, BI::Default, ty, target));
        let new = self.m.new_mvar(imp, MKind::SyntheticOpaque);
        let app = self.m.st().app(new, e);
        self.m.assign(g, app);
        let new = self.mvar_id(new);
        let template = (using.nargs() > 0).then(|| using.arg(1));
        let mut run = self.with_synthesize(|me| me.run_gcongr(new, template.as_ref(), with.arg(1).args()))?;
        let mut left = Vec::new();
        for g in std::mem::take(&mut run.goals) {
            self.enter_goal(g);
            let ty = self.m.mdecl(g).ty;
            let ty = self.m.instantiate_mvars(ty);
            if matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                let pat = match run.patterns.pop_front() {
                    Some(p) => self.gcongr_pattern(&p)?,
                    None => Pat::One(self.m.n("this")),
                };
                left.extend(self.rintro(g, &[pat])?);
            } else {
                left.push(g);
            }
        }
        goals.splice(0..1, left);
        Ok(())
    }

    /// `rel [h₁, …, hₙ]`.
    pub(in crate::elab) fn tac_rel(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let mut terms = Vec::new();
        for h in stx.arg(2).args().iter().step_by(2) {
            terms.push(self.elab_tactic_term(h, None, Postpone::No)?);
        }
        let ty = self.at_transparency(T::Reducible, |me| me.target_r(g))?;
        let Some((_, lhs, rhs)) = self.relation_of(ty) else { return err("rel failed, goal not a relation") };
        let (lt, rt) = (self.m.infer(lhs)?, self.m.infer(rhs)?);
        if !self.m.is_def_eq(lt, rt)? {
            return err("rel failed, goal not a relation");
        }
        let mut run = Run { goals: Vec::new(), patterns: VecDeque::new(), terms: Some(terms), must_close: false };
        self.gcongr_go(&mut run, g, None, 1_000_000)?;
        if !run.goals.is_empty() {
            return err("rel failed, cannot prove goal by 'substituting' the listed relationships.");
        }
        goals.remove(0);
        Ok(())
    }
}
