//! The search: Lean's `Intro.lean`, `Split.lean`, `Cases.lean`, `CasesMatch.lean`, `Action.lean` and `Finish.lean`. The
//! actions of the default run are always followed by one another in the same way, so they are the phases of a loop here,
//! and only a case split recurses.
use super::solvers::Checked;
use super::{Grind, SplitInfo};
use crate::core::Core;
use crate::elab::Elab;
use crate::env::Kind;
use crate::expr::{BI, E, Expr};
use crate::level::LevelStore;
use crate::meta::{MKind, R, err};
use crate::name::Name;

/// What is done next on a branch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    /// The goal's hypotheses are introduced, of the given generation.
    Intros(u32),
    /// The new facts are asserted.
    Assert,
    /// A solver, E-matching or a case split.
    Step,
}

/// `maxIterationsDefault`.
const MAX_ITERATIONS: u32 = 10_000;

/// Lean's `SplitStatus`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Status {
    Resolved,
    NotReady,
    Ready { cases: u32, rec: bool, postpone: bool },
}

const TWO: Status = Status::Ready { cases: 2, rec: false, postpone: false };

/// A candidate to be split: the number of its cases, and whether its type is recursive.
#[derive(Clone, Copy, Debug)]
struct Split {
    info: SplitInfo,
    cases: u32,
    rec: bool,
    postpone: bool,
}

/// What `introNext` did.
enum Intro {
    Done,
    Hyp(u32),
    Local(u32),
}

impl<C: Core> Elab<C> {
    /// `solve`: whether the goal is closed.
    pub(super) fn gr_solve(&mut self, g: &mut Grind) -> R<bool> {
        self.gr_run(g, Phase::Intros(0), 0)
    }

    fn gr_run(&mut self, g: &mut Grind, mut phase: Phase, mut steps: u32) -> R<bool> {
        self.m.check_system();
        loop {
            self.goal_type(g.g.mvar);
            if g.g.inconsistent {
                return Ok(true);
            }
            match phase {
                Phase::Intros(gen_) => {
                    let target = self.goal_type(g.g.mvar);
                    if self.is_false(target) {
                        phase = Phase::Assert;
                    } else if let Some(r) = self.gr_intro(g, target, gen_, steps)? {
                        return Ok(r);
                    }
                }
                Phase::Assert => {
                    let Some(f) = g.g.new_facts.pop_front() else {
                        phase = Phase::Step;
                        continue;
                    };
                    if self.gr_is_eager_cases(g, f.prop) {
                        let h = self.m.n("h");
                        let name = self.inaccessible(h);
                        g.g.mvar = self.assert_hyp(g.g.mvar, name, f.prop, f.proof)?;
                        phase = Phase::Intros(f.generation);
                        continue;
                    }
                    let r = self.gr_preprocess(g, f.prop)?;
                    let h = match r.proof {
                        Some(h) => h,
                        None => self.mk_eq_refl(r.expr)?,
                    };
                    let proof = self.mk_const_app("Eq.mp", &[LevelStore::ZERO], &[f.prop, r.expr, h, f.proof]);
                    self.gr_add(g, r.expr, proof, f.generation)?;
                }
                Phase::Step => {
                    if steps >= MAX_ITERATIONS {
                        return Ok(false);
                    }
                    steps += 1;
                    if self.gr_solvers_step(g)? || self.gr_ematch(g, &[])? {
                        phase = Phase::Assert;
                        continue;
                    }
                    if let Some(s) = self.gr_next_split(g)? {
                        return self.gr_split(g, s, steps);
                    }
                    if !self.gr_solvers_mbtc(g)? {
                        return Ok(false);
                    }
                }
            }
        }
    }

    /// The solvers' actions, each run whatever the others did: whether one was applicable.
    fn gr_solvers_step(&mut self, g: &mut Grind) -> R<bool> {
        let mut any = false;
        for s in super::SOLVERS {
            match self.gr_solver_check(g, s)? {
                Checked::None => {}
                Checked::Progress => any = true,
                Checked::Propagated => {
                    any = true;
                    self.gr_process(g)?;
                }
                Checked::Closed => return Ok(true),
            }
            if g.g.inconsistent {
                return Ok(true);
            }
        }
        Ok(any)
    }

    // Introductions.

    /// One step of `intro`; the answer when it had to branch.
    fn gr_intro(&mut self, g: &mut Grind, target: Expr, gen_: u32, steps: u32) -> R<Option<bool>> {
        match self.gr_intro_next(g, target)? {
            Intro::Done => {
                if !self.m.is_prop(target)? {
                    g.g.mvar = self.exfalso_goal(g.g.mvar)?;
                }
                let target = self.goal_type(g.g.mvar);
                let r = self.gr_simp(g, target)?;
                if r.expr != target {
                    g.g.mvar = match r.proof {
                        Some(h) => {
                            let ng = self.new_goal_of(g.g.mvar, r.expr);
                            let v = self.mk_const_app("Eq.mpr", &[LevelStore::ZERO], &[target, r.expr, h, ng]);
                            self.m.assign(g.g.mvar, v);
                            self.mvar_id(ng)
                        }
                        None => self.replace_target_def_eq(g.g.mvar, r.expr)?,
                    };
                }
                let target = self.goal_type(g.g.mvar);
                if !matches!(self.m.st_ref().get(target), E::Pi(..) | E::Let(..)) && !self.is_false(target) {
                    // `byContra?`.
                    let f = g.sym.shared.false_;
                    let not = self.mk_const_app("Not", &[], &[target]);
                    let a = self.m.n("a");
                    let t = self.m.st().pi(a, BI::Default, not, f);
                    let ng = self.new_goal_of(g.g.mvar, t);
                    let v = self.mk_const_app("Classical.byContradiction", &[], &[target, ng]);
                    self.m.assign(g.g.mvar, v);
                    g.g.mvar = self.mvar_id(ng);
                }
                Ok(None)
            }
            Intro::Local(x) => self.gr_apply_cases(g, x, gen_, steps),
            Intro::Hyp(x) => {
                if self.gr_injection(g, x)? {
                    return Ok(None);
                }
                if let Some(r) = self.gr_apply_cases(g, x, gen_, steps)? {
                    return Ok(Some(r));
                }
                if !g.g.inconsistent {
                    self.gr_add_hypothesis(g, x, gen_)?;
                }
                Ok(None)
            }
        }
    }

    fn gr_add_hypothesis(&mut self, g: &mut Grind, x: u32, gen_: u32) -> R<()> {
        self.goal_type(g.g.mvar);
        let ty = self.m.fdecl(x).ty;
        let e = self.m.st().fvar(x);
        self.gr_add(g, ty, e, gen_)
    }

    /// `preprocessHypothesis`.
    pub(super) fn gr_preprocess_hyp(&mut self, g: &mut Grind, e: Expr) -> R<super::super::simp::SRes> {
        if self.gr_match_cond_candidate(g, e) {
            let c = self.m.st().cnst(g.n.pre_match_cond, &[]);
            let e = self.m.st().app(c, e);
            return self.gr_preprocess(g, e);
        }
        if let Some(a) = self.gr_args(e, g.n.already_norm, 1) {
            let c = self.gr_canon(g, a[0])?;
            let c = self.gr_share(g, c)?;
            return Ok(super::super::simp::SRes::new(c, None));
        }
        self.gr_preprocess(g, e)
    }

    /// `introNext`.
    fn gr_intro_next(&mut self, g: &mut Grind, target: Expr) -> R<Intro> {
        let goal = g.g.mvar;
        match self.m.st_ref().get(target) {
            E::Pi(name, bi, p, q) => {
                if !self.m.is_prop(p)? {
                    let (xs, ng) = self.intro_n(goal, 1, &[], false, true)?;
                    g.g.mvar = ng;
                    return Ok(Intro::Local(xs[0]));
                }
                let r = self.gr_preprocess_hyp(g, p)?;
                self.goal_type(goal);
                let saved = self.m.lctx();
                let x = self.m.push_local(name, r.expr, None, bi, false);
                let dep = self.m.st_ref().has_loose_bvar(q, 0);
                let q2 = match r.proof {
                    _ if !dep => q,
                    Some(he) => {
                        let h = self.mk_const_app("Lean.Grind.Eq.mpr_prop", &[], &[p, r.expr, he, x]);
                        self.m.st().instantiate1(q, h)
                    }
                    None => self.m.st().instantiate1(q, x),
                };
                let u = match r.proof {
                    Some(_) => self.m.get_level(q2)?,
                    None => LevelStore::ZERO,
                };
                let mvar = self.m.new_mvar(q2, MKind::SyntheticOpaque);
                let h = self.m.mk_lambda(&[x], mvar)?;
                self.m.set_lctx(saved);
                let v = match r.proof {
                    None => h,
                    Some(he) if dep => {
                        let ql = self.m.st().lam(name, bi, p, q);
                        self.mk_const_app("Lean.Grind.intro_with_eq'", &[u], &[p, r.expr, ql, he, h])
                    }
                    Some(he) => self.mk_const_app("Lean.Grind.intro_with_eq", &[u], &[p, r.expr, q, he, h]),
                };
                self.m.assign(goal, v);
                g.g.mvar = self.mvar_id(mvar);
                Ok(Intro::Hyp(self.m.fvar_id(x)))
            }
            E::Let(..) => {
                if !g.cfg.zeta_delta {
                    return Err(crate::elab::lean_meta::unsupported("grind -zetaDelta"));
                }
                // `expandLet`.
                let mut t = target;
                while let E::Let(_, _, v, b, _) = self.m.st_ref().get(t) {
                    t = self.m.st().instantiate1(b, v);
                }
                let ng = self.new_goal_of(goal, t);
                self.m.assign(goal, ng);
                g.g.mvar = self.mvar_id(ng);
                self.gr_intro_next(g, t)
            }
            _ => Ok(Intro::Done),
        }
    }

    /// `isEagerCasesCandidate`.
    fn gr_is_eager_cases(&self, g: &Grind, ty: Expr) -> bool {
        self.m.st_ref().head_const(ty).is_some_and(|c| g.exts.cases_eager.contains(&c))
    }

    fn gr_builtin_eager(&self, g: &Grind, c: Name) -> bool {
        let n = &g.n;
        c == n.and || c == n.exists || c == n.true_ || c == n.false_ || c == n.unit || c == n.empty
    }

    /// `applyInjection?`: `h : c a = c b` replaced by the equalities of the fields.
    fn gr_injection(&mut self, g: &mut Grind, x: u32) -> R<bool> {
        let target = self.goal_type(g.g.mvar);
        let ty = self.m.fdecl(x).ty;
        let Some((_, a, b)) = self.eq_args(ty) else { return Ok(false) };
        let (Some(c), Some(d)) = (self.gr_ctor_core(a), self.gr_ctor_core(b)) else { return Ok(false) };
        if c != d {
            return Ok(false);
        }
        let h = self.m.st().fvar(x);
        let val = self.mk_no_confusion(target, h)?;
        let ty = self.m.infer(val)?;
        let ty = self.gr_whnf_d(ty)?;
        let E::Pi(_, _, t, _) = self.m.st_ref().get(ty) else { return Ok(false) };
        let t = self.m.st().head_beta(t);
        let ng = self.new_goal_of(g.g.mvar, t);
        let v = self.m.st().app(val, ng);
        self.m.assign(g.g.mvar, v);
        g.g.mvar = self.try_clear(self.mvar_id(ng), x);
        Ok(true)
    }

    /// `applyCases?`: the variable `x` split at once when its type asks for it.
    fn gr_apply_cases(&mut self, g: &mut Grind, x: u32, gen_: u32, steps: u32) -> R<Option<bool>> {
        self.goal_type(g.g.mvar);
        let raw = self.m.fdecl(x).ty;
        let ty = self.m.whnf(raw)?;
        if !self.gr_is_eager_cases(g, ty) {
            return Ok(None);
        }
        let Some(c) = self.m.st_ref().head_const(ty) else { return Ok(None) };
        if g.cheap_cases && !matches!(self.m.const_kind(c), Some(Kind::Induct { ctors, .. }) if ctors.len() <= 1) {
            return Ok(None);
        }
        if !self.gr_builtin_eager(g, c) && self.m.is_prop(ty)? {
            self.gr_add_hypothesis(g, x, gen_)?;
            g.g.split.resolved.insert(raw);
        }
        if g.g.inconsistent {
            return Ok(Some(true));
        }
        let e = self.m.st().fvar(x);
        let goals = self.gr_cases(g.g.mvar, e)?;
        self.gr_branches(g, &goals, gen_, steps, |g, _| g.g.ematch.num = 0).map(Some)
    }

    /// The goals `goals` in turn from their introductions on, whether they are all closed.
    fn gr_branches(&mut self, g: &mut Grind, goals: &[u32], gen_: u32, steps: u32, set: impl Fn(&mut Grind, usize)) -> R<bool> {
        let base = std::mem::take(&mut g.g);
        for (i, &m) in goals.iter().enumerate() {
            g.g = base.clone();
            g.g.mvar = m;
            set(g, i);
            if !self.gr_run(g, Phase::Intros(gen_), steps)? {
                return Ok(false);
            }
        }
        g.g = base;
        Ok(true)
    }

    // Cases.

    /// `cases`: the goal split by the `casesOn` of the type of `e`.
    pub(super) fn gr_cases(&mut self, goal: u32, e: Expr) -> R<Vec<u32>> {
        self.goal_type(goal);
        let ty = self.m.infer(e)?;
        let ty = self.m.whnf(ty)?;
        let Some(Kind::Induct { nindices, .. }) = self.m.st_ref().head_const(ty).and_then(|c| self.m.const_kind(c)).cloned() else {
            return err("`grind` failed, (non-recursive) inductive type expected");
        };
        if nindices > 0 {
            let x = self.m.n("x");
            let s = self.generalize_indices_of(goal, e, ty, x)?;
            return self.gr_cases_at(s.g, s.fvar, &s.indices);
        }
        if let E::FVar(x) = self.m.st_ref().get(e) {
            let last = self.m.ctx_fvars(self.m.lctx()).last() == Some(&x);
            let t = self.m.fdecl(x).ty;
            if last || self.m.is_prop(t)? {
                return self.gr_cases_at(goal, x, &[]);
            }
        }
        let x = self.m.n("x");
        let name = self.inaccessible(x);
        let goal = if self.m.is_proof(e)? { self.assert_hyp(goal, name, ty, e)? } else { self.assert_ext(goal, name, ty, e)? };
        let (xs, goal) = self.intro_n(goal, 1, &[], false, true)?;
        self.gr_cases_at(goal, xs[0], &[])
    }

    fn gr_cases_at(&mut self, goal: u32, x: u32, indices: &[u32]) -> R<Vec<u32>> {
        let target = self.goal_type(goal);
        let ty = self.m.fdecl(x).ty;
        let ty = self.m.whnf(ty)?;
        let (f, args) = self.m.st_ref().app_args(ty);
        let E::Const(ind, us) = self.m.st_ref().get(f) else { return err("`grind` failed, inductive type expected") };
        let Some(Kind::Induct { nparams, ctors, .. }) = self.m.const_kind(ind).cloned() else {
            return err("`grind` failed, inductive type expected");
        };
        let mut us = self.m.st_ref().lv.list_get(us).to_vec();
        let cases_on = self.m.st().names.str(ind, "casesOn");
        let Some(c) = self.m.find(cases_on) else { return err("`grind` failed, unexpected recursor type") };
        let large = c.lparams.len() > us.len();
        let u = self.m.get_level(target)?;
        if large {
            us.insert(0, u);
        } else if !self.m.is_level_def_eq(u, LevelStore::ZERO)? {
            return err("`grind` failed, the recursor can only eliminate into `Prop`");
        }
        let mut xs: Vec<Expr> = indices.iter().map(|&i| self.m.st().fvar(i)).collect();
        xs.push(self.m.st().fvar(x));
        let motive = self.m.mk_lambda(&xs, target)?;
        let r = self.m.st().cnst(cases_on, &us);
        let r = self.m.st().apps(r, &args[..nparams as usize]);
        let r = self.m.st().app(r, motive);
        let mut r = self.m.st().apps(r, &xs);
        let mut ty = self.m.infer(r)?;
        let mut goals = Vec::new();
        for _ in 0..ctors.len() {
            ty = self.m.whnf(ty)?;
            let E::Pi(_, _, d, b) = self.m.st_ref().get(ty) else { return err("`grind` failed, unexpected recursor type") };
            let d = self.m.st().head_beta(d);
            let ng = self.new_goal_of(goal, d);
            r = self.m.st().app(r, ng);
            goals.push(self.mvar_id(ng));
            ty = self.m.st().instantiate1(b, ng);
        }
        self.m.assign(goal, r);
        Ok(goals)
    }

    /// `casesMatch`: the goal split by the splitter of the `match` expression `e`.
    fn gr_cases_match(&mut self, g: &mut Grind, goal: u32, e: Expr) -> R<Vec<u32>> {
        let target = self.goal_type(goal);
        let Some(app) = self.match_matcher_app(e, false) else { return err("`match`-expression expected") };
        let eqns = self.match_eqns(app.matcher_name)?;
        // The motive: the target under equations of the discriminants.
        let f = self.m.st().cnst(app.matcher_name, &app.matcher_levels);
        let f = self.m.st().apps(f, &app.params);
        let dummy = self.m.st().sort(LevelStore::ZERO);
        let aux = self.m.st().app(f, dummy);
        let aux_ty = self.m.infer(aux)?;
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.forall_bounded(aux_ty, app.discrs.len())?;
            let mut eqs = Vec::new();
            let mut refls = Vec::new();
            let h = self.m.n("h");
            for (&d, &x) in app.discrs.iter().zip(&xs) {
                let (t, rf) = self.eq_and_proof(d, x)?;
                eqs.push(self.m.push_local(h, t, None, BI::Default, false));
                refls.push(rf);
            }
            let t = self.m.mk_forall(&eqs, target)?;
            Ok((self.m.mk_lambda(&xs, t)?, refls))
        })();
        self.m.set_lctx(saved);
        let (motive, refls) = r?;
        let mut us = app.matcher_levels.clone();
        if let Some(i) = app.uelim_pos {
            us[i] = self.m.get_level(target)?;
        }
        let s = self.m.st().cnst(eqns.splitter, &us);
        let s = self.m.st().apps(s, &app.params);
        let s = self.m.st().app(s, motive);
        let mut s = self.m.st().apps(s, &app.discrs);
        let mut ty = self.m.infer(s)?;
        let mut goals = Vec::new();
        for _ in 0..app.alts.len() {
            if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                ty = self.m.whnf(ty)?;
            }
            let E::Pi(_, _, alt, b) = self.m.st_ref().get(ty) else { return err("`grind` failed, unexpected splitter type") };
            let alt = self.gr_mark_alt(g, alt);
            let ng = self.new_goal_of(goal, alt);
            s = self.m.st().app(s, ng);
            goals.push(self.mvar_id(ng));
            ty = self.m.st().instantiate1(b, ng);
        }
        let v = self.m.st().apps(s, &refls);
        self.m.assign(goal, v);
        Ok(goals)
    }

    /// `addMatchCondsToAlt`.
    fn gr_mark_alt(&mut self, g: &Grind, alt: Expr) -> Expr {
        let E::Pi(n, bi, d, b) = self.m.st_ref().get(alt) else { return alt };
        let d = if self.gr_match_cond_candidate(g, d) {
            let c = self.m.st().cnst(g.n.pre_match_cond, &[]);
            self.m.st().app(c, d)
        } else {
            d
        };
        let b = self.gr_mark_alt(g, b);
        self.m.st().pi(n, bi, d, b)
    }

    // The choice of a split.

    fn gr_split_generation(&self, g: &Grind, s: SplitInfo) -> u32 {
        match s {
            SplitInfo::Arg { a, b, .. } => g.g.generation(a).max(g.g.generation(b)),
            _ => g.g.generation(self.gr_split_expr(s)),
        }
    }

    /// `selectNextSplit?`.
    fn gr_next_split(&mut self, g: &mut Grind) -> R<Option<Split>> {
        if g.g.inconsistent || g.g.split.num >= g.cfg.splits {
            return Ok(None);
        }
        let mut best: Option<Split> = None;
        let mut kept: Vec<SplitInfo> = Vec::new();
        let candidates = std::mem::take(&mut g.g.split.candidates);
        for &c in candidates.iter().rev() {
            let (cases, rec, postpone) = match self.gr_split_status(g, c)? {
                Status::NotReady => {
                    kept.push(c);
                    continue;
                }
                Status::Resolved => continue,
                Status::Ready { cases, rec, postpone } => (cases, rec, postpone),
            };
            if g.cheap_cases && cases > 1 {
                kept.push(c);
                continue;
            }
            let new = Split { info: c, cases, rec, postpone };
            let Some(old) = best else {
                best = Some(new);
                continue;
            };
            let better = if old.postpone != postpone {
                old.postpone
            } else {
                cases == 1 && !rec && old.cases > 1
                    || self.gr_split_generation(g, c) < self.gr_split_generation(g, old.info)
                    || cases < old.cases
            };
            if better {
                kept.push(old.info);
                best = Some(new);
            } else {
                kept.push(c);
            }
        }
        kept.reverse();
        g.g.split.candidates = kept;
        if best.is_some() {
            g.g.ematch.num = 0;
        }
        Ok(best)
    }

    /// `checkSplitStatus`.
    fn gr_split_status(&mut self, g: &mut Grind, s: SplitInfo) -> R<Status> {
        let e = match s {
            SplitInfo::Default(e) => e,
            SplitInfo::Imp(e) => {
                let E::Pi(_, _, p, q) = self.m.st_ref().get(e) else { return Ok(Status::Resolved) };
                if self.gr_is_true(g, e) {
                    if self.gr_decided(g, p) || !self.has_loose(q) && self.gr_decided(g, q) {
                        return Ok(Status::Resolved);
                    }
                    return Ok(TWO);
                }
                return Ok(if self.gr_is_false(g, e) { Status::Resolved } else { Status::NotReady });
            }
            SplitInfo::Arg { a, b, eq, .. } => return Ok(self.gr_arg_status(g, a, b, eq)),
        };
        let n = &g.n;
        let (or, and) = (n.or, n.and);
        let when = |b: bool| if b { Status::Resolved } else { TWO };
        if let Some(a) = self.gr_args(e, or, 2) {
            return Ok(if self.gr_is_true(g, e) {
                when(self.gr_is_true(g, a[0]) || self.gr_is_true(g, a[1]))
            } else if self.gr_is_false(g, e) {
                Status::Resolved
            } else {
                Status::NotReady
            });
        }
        if let Some(a) = self.gr_args(e, and, 2) {
            return Ok(if self.gr_is_true(g, e) {
                Status::Resolved
            } else if self.gr_is_false(g, e) {
                when(self.gr_is_false(g, a[0]) || self.gr_is_false(g, a[1]))
            } else {
                Status::NotReady
            });
        }
        if let Some((t, a, b)) = self.eq_args(e) {
            if !self.is_prop_sort(t) {
                return Ok(TWO);
            }
            let (ta, tb, fa, fb) = (self.gr_is_true(g, a), self.gr_is_true(g, b), self.gr_is_false(g, a), self.gr_is_false(g, b));
            return Ok(if self.gr_is_true(g, e) {
                when(ta && tb || fa && fb)
            } else if self.gr_is_false(g, e) {
                when(ta && fb || fa && tb)
            } else {
                Status::NotReady
            });
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f);
        if args.len() >= 5 && (c == Some(g.n.ite) || c == Some(g.n.dite)) {
            return Ok(when(self.gr_decided(g, args[1])));
        }
        if g.g.split.resolved.contains(&e) {
            return Ok(Status::Resolved);
        }
        if !args.is_empty() {
            let earlier: Vec<Expr> = g.g.split.resolved.iter().copied().collect();
            for d in earlier {
                if matches!(self.m.st_ref().get(d), E::App(..)) && self.gr_key(g, e) == self.gr_key(g, d) {
                    return Ok(Status::Resolved);
                }
            }
        }
        if let Some(app) = self.match_matcher_app(e, false) {
            return Ok(Status::Ready { cases: app.alts.len() as u32, rec: false, postpone: false });
        }
        if let Some(c) = c
            && let Some(Kind::Induct { ctors, is_rec, .. }) = self.m.const_kind(c).cloned()
            && self.is_inductive_predicate_name(c)?
            && self.gr_is_true(g, e)
        {
            return Ok(Status::Ready { cases: ctors.len() as u32, rec: is_rec, postpone: false });
        }
        if let E::FVar(_) = self.m.st_ref().get(e) {
            let t = self.gr_infer(g, e)?;
            let t = self.gr_whnf_d(t)?;
            let k = self.m.st_ref().head_const(t).and_then(|c| self.m.const_kind(c));
            return Ok(match k {
                Some(Kind::Induct { ctors, is_rec, .. }) => Status::Ready { cases: ctors.len() as u32, rec: *is_rec, postpone: false },
                _ => Status::Resolved,
            });
        }
        Ok(Status::NotReady)
    }

    fn gr_decided(&self, g: &Grind, e: Expr) -> bool {
        self.gr_is_true(g, e) || self.gr_is_false(g, e)
    }

    /// `checkSplitInfoArgStatus`.
    fn gr_arg_status(&self, g: &Grind, mut a: Expr, mut b: Expr, eq: Expr) -> Status {
        if self.gr_decided(g, eq) {
            return Status::Resolved;
        }
        let none = Vec::new();
        let is = g.g.split.arg_pos.get(&(a, b)).unwrap_or(&none);
        let mut j = self.m.st_ref().app_head(a).1;
        while let (E::App(f, x), E::App(h, y)) = (self.m.st_ref().get(a), self.m.st_ref().get(b)) {
            j -= 1;
            if !is.contains(&j) && !g.g.eqv(x, y) {
                return Status::Ready { cases: 2, rec: false, postpone: true };
            }
            (a, b) = (f, h);
        }
        TWO
    }

    /// `mkCasesMajor`.
    fn gr_cases_major(&mut self, g: &mut Grind, c: Expr) -> R<Expr> {
        let em = |me: &mut Self, e: Expr| me.mk_const_app("Lean.Grind.em", &[], &[e]);
        if let Some(a) = self.gr_args(c, g.n.and, 2) {
            let h = self.gr_false_proof(g, c)?;
            return Ok(self.mk_const_app("Lean.Grind.or_of_and_eq_false", &[], &[a[0], a[1], h]));
        }
        if let Some((t, a, b)) = self.eq_args(c) {
            if !self.is_prop_sort(t) {
                return Ok(em(self, c));
            }
            return Ok(if self.gr_is_true(g, c) {
                let h = self.gr_true_proof(g, c)?;
                self.mk_const_app("Lean.Grind.of_eq_eq_true", &[], &[a, b, h])
            } else {
                let h = self.gr_false_proof(g, c)?;
                self.mk_const_app("Lean.Grind.of_eq_eq_false", &[], &[a, b, h])
            });
        }
        if let Some(a) = self.gr_args(c, g.n.not, 1) {
            return Ok(em(self, a[0]));
        }
        let (f, args) = self.m.st_ref().app_args(c);
        let h = self.m.st_ref().const_name(f);
        if args.len() >= 5 && (h == Some(g.n.ite) || h == Some(g.n.dite)) {
            return Ok(em(self, args[1]));
        }
        if self.gr_is_true(g, c) {
            return self.gr_of_true(g, c);
        }
        Ok(c)
    }

    /// `getFalseProof?`: a proof of `False` that the closed goal `m` has without its own hypotheses.
    fn gr_unneeded_case(&mut self, m: u32) -> Option<Expr> {
        let e = self.m.st().mvar(m);
        let mut e = self.m.instantiate_mvars(e);
        loop {
            let (f, args) = self.m.st_ref().app_args(e);
            if let Some(c) = self.m.st_ref().const_name(f)
                && args.len() == 2
            {
                let k = self.m.st_ref();
                let is = |s: &str| k.names.display(c) == s;
                let ok = is("False.elim") || is("False.casesOn") || is("id") && self.is_false(args[0]);
                return ok.then_some(args[1]);
            }
            let E::Lam(_, _, _, b) = self.m.st_ref().get(e) else { return None };
            if self.has_loose(b) {
                return None;
            }
            e = b;
        }
    }

    /// `splitCore`, and the branches.
    fn gr_split(&mut self, g: &mut Grind, s: Split, steps: u32) -> R<bool> {
        let goal = g.g.mvar;
        let target = self.goal_type(goal);
        let aux = self.new_goal_of(goal, target);
        let aux = self.mvar_id(aux);
        let e = self.gr_split_expr(s.info);
        let gen_ = g.g.generation(e);
        let gen_ = if s.cases > 1 || s.rec { gen_ + 1 } else { gen_ };
        g.g.split.resolved.insert(e);
        let goals = if let SplitInfo::Imp(_) = s.info {
            let em = self.mk_const_app("Lean.Grind.em", &[], &[e]);
            self.gr_cases(aux, em)?
        } else if self.match_matcher_app(e, false).is_some() {
            self.gr_cases_match(g, aux, e)?
        } else {
            let major = self.gr_cases_major(g, e)?;
            self.gr_cases(aux, major)?
        };
        let base = std::mem::take(&mut g.g);
        for (i, &m) in goals.iter().enumerate() {
            g.g = base.clone();
            g.g.mvar = m;
            if i > 0 || s.rec {
                g.g.split.num += 1;
            }
            if !self.gr_run(g, Phase::Intros(gen_), steps)? {
                return Ok(false);
            }
            if i + 1 < goals.len()
                && let Some(p) = self.gr_unneeded_case(m)
            {
                // The branch did not need its case: its proof is one of the goal.
                g.g = base;
                g.g.mvar = goal;
                self.goal_type(goal);
                self.gr_close(g, p)?;
                return Ok(true);
            }
        }
        g.g = base;
        let v = self.m.st().mvar(aux);
        let v = if self.is_false(target) {
            let f = g.sym.shared.false_;
            self.mk_const_app("id", &[LevelStore::ZERO], &[f, v])
        } else {
            v
        };
        self.m.assign(goal, v);
        g.g.inconsistent = true;
        Ok(true)
    }
}
