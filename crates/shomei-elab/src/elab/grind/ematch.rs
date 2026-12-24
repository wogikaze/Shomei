//! E-matching (`Grind/EMatch.lean`): the instances of the active theorems whose patterns match terms modulo what is
//! known to be equal.
#![forbid(unsafe_code)]
use super::{Cnstr, Delayed, Grind, Head, Origin, SplitInfo, Thm};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{R, Transparency as T, catch};
use num_bigint::BigUint;
use rustc_hash::FxHashSet;
use std::sync::Arc;

/// What a pattern variable stands for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Val {
    None,
    /// The proof of a generalized pattern's equation, made when the theorem is instantiated.
    DelayedEq,
    Is(Expr),
}

/// `GenPatternInfo`, without whether the equation is heterogeneous.
#[derive(Clone, Copy, Debug)]
struct Gen {
    h: u32,
    x: u32,
}

/// `EMatch.Cnstr`.
#[derive(Clone, Debug)]
enum Todo {
    Match(Option<Gen>, Expr, Expr),
    Offset(Option<Gen>, Expr, BigUint, Expr),
    Continue(Expr),
}

/// `EMatch.Choice`; the next constraint is the last one.
#[derive(Clone, Debug)]
struct Choice {
    todo: Vec<Todo>,
    gen_: u32,
    vals: Vec<Val>,
}

/// `EMatch.Context`.
struct Cx {
    thm: Arc<Thm>,
    use_mt: bool,
    max_gen: u32,
    init: Expr,
}

impl<C: Core> Elab<C> {
    fn em_assign(&self, g: &Grind, c: &mut Choice, i: u32, e: Expr) -> bool {
        match c.vals.get(i as usize) {
            Some(Val::None) => {
                c.vals[i as usize] = Val::Is(e);
                true
            }
            Some(&Val::Is(v)) => g.g.eqv(v, e),
            _ => false,
        }
    }

    fn em_assign_gen(&self, g: &Grind, c: &mut Choice, info: Option<Gen>, e: Expr) -> bool {
        let Some(info) = info else { return true };
        if !self.em_assign(g, c, info.x, e) {
            return false;
        }
        if let Some(v @ Val::None) = c.vals.get_mut(info.h as usize) {
            *v = Val::DelayedEq;
        }
        true
    }

    /// `matchGroundPattern`.
    fn em_ground(&mut self, g: &Grind, p: Expr, e: Expr) -> R<bool> {
        if self.m.st_ref().ex.has_lmvar(p) {
            let saved = self.m.save();
            let r = self.at_transparency(T::Instances, |me| me.m.is_def_eq(p, e));
            self.m.restore(saved);
            return r;
        }
        if g.g.eqv(p, e) {
            return Ok(true);
        }
        self.at_transparency(T::Instances, |me| me.m.is_def_eq(p, e))
    }

    /// `isGenPattern?`.
    fn em_gen_pattern(&mut self, g: &Grind, p: Expr) -> Option<(Gen, Expr)> {
        let (h, x, p) = if let Some(a) = self.gr_args(p, g.n.gen_pattern, 4) {
            (a[1], a[2], a[3])
        } else {
            let a = self.gr_args(p, g.n.gen_heq_pattern, 5)?;
            (a[2], a[3], a[4])
        };
        match (self.m.st_ref().get(h), self.m.st_ref().get(x)) {
            (E::BVar(h), E::BVar(x)) => Some((Gen { h, x }, p)),
            _ => None,
        }
    }

    /// `matchArg?`.
    fn em_arg(&mut self, g: &mut Grind, c: &mut Choice, p: Expr, e: Expr) -> R<bool> {
        if self.gr_is_dont_care(p) {
            return Ok(true);
        }
        let (info, p) = match self.em_gen_pattern(g, p) {
            Some((i, p)) => (Some(i), p),
            None => (None, p),
        };
        if let E::BVar(i) = self.m.st_ref().get(p) {
            return Ok(self.em_assign(g, c, i, e) && self.em_assign_gen(g, c, info, e));
        }
        if let Some(p) = self.gr_ground_pattern(p) {
            return Ok(self.em_ground(g, p, e)? && self.em_assign_gen(g, c, info, e));
        }
        c.todo.push(match self.gr_offset_pattern(g, p) {
            Some((p, k)) => Todo::Offset(info, p, k, e),
            None => Todo::Match(info, p, e),
        });
        Ok(true)
    }

    /// `matchArgs?`, from the last argument to the first, and `matchArgsPrefix?` when `e` has more of them.
    fn em_args(&mut self, g: &mut Grind, c: &mut Choice, p: Expr, e: Expr) -> R<bool> {
        let ps = self.m.st_ref().app_args(p).1;
        let es = self.m.st_ref().app_args(e).1;
        if ps.len() > es.len() {
            return Ok(false);
        }
        for i in (0..ps.len()).rev() {
            if !self.em_arg(g, c, ps[i], es[i])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `eqvFunctions`.
    fn em_same_fn(&self, p: Expr, e: Expr) -> bool {
        match (self.m.st_ref().get(p), self.m.st_ref().get(e)) {
            (E::FVar(a), E::FVar(b)) => a == b,
            (E::Const(a, _), E::Const(b, _)) => a == b,
            _ => false,
        }
    }

    /// `processMatch`.
    fn em_match(&mut self, g: &mut Grind, cx: &Cx, stack: &mut Vec<Choice>, c: &Choice, info: Option<Gen>, p: Expr, e: Expr) -> R<()> {
        let (pf, pn) = self.m.st_ref().app_head(p);
        for cur in g.g.eqc(e) {
            let n = g.g.n(cur);
            let (f, k) = self.m.st_ref().app_head(cur);
            if n.generation >= cx.max_gen || !(n.heq_proofs || n.congr == cur) || k != pn || !self.em_same_fn(pf, f) {
                continue;
            }
            let mut c = c.clone();
            if self.em_assign_gen(g, &mut c, info, e) && self.em_args(g, &mut c, p, cur)? {
                c.gen_ = c.gen_.max(n.generation);
                stack.push(c);
            }
        }
        Ok(())
    }

    /// `processOffset`.
    #[allow(clippy::too_many_arguments)]
    fn em_offset(&mut self, g: &mut Grind, cx: &Cx, stack: &mut Vec<Choice>, c: &Choice, info: Option<Gen>, p: Expr, k: &BigUint, e: Expr) -> R<()> {
        let mut cur = e;
        loop {
            let n = g.g.n(cur);
            if n.generation < cx.max_gen {
                let mut c = c.clone();
                let arg = if let Some((arg, k2)) = self.gr_is_offset(g, cur) {
                    if !self.em_assign_gen(g, &mut c, info, e) {
                        None
                    } else if k2 < *k {
                        c.gen_ = c.gen_.max(n.generation);
                        c.todo.push(Todo::Offset(None, p, k - &k2, arg));
                        stack.push(c.clone());
                        None
                    } else if k2 == *k {
                        Some(arg)
                    } else {
                        let d = self.sym_mk_nat_lit(k2 - k);
                        let a = self.sym_mk_nat_add(arg, d);
                        Some(self.em_new_term(g, a, n.generation + 1)?)
                    }
                } else if let Some(k2) = self.gr_eval_nat(g, cur)
                    && self.em_assign_gen(g, &mut c, info, e)
                    && k2 >= *k
                {
                    let a = self.sym_mk_nat_lit(k2 - k);
                    Some(self.em_new_term(g, a, n.generation + 1)?)
                } else {
                    None
                };
                if let Some(arg) = arg
                    && self.em_arg(g, &mut c, p, arg)?
                {
                    c.gen_ = c.gen_.max(n.generation);
                    stack.push(c);
                }
            }
            cur = g.g.n(cur).next;
            if cur == e {
                return Ok(());
            }
        }
    }

    fn em_new_term(&mut self, g: &mut Grind, e: Expr, gen_: u32) -> R<Expr> {
        let e = self.gr_canon(g, e)?;
        let e = self.gr_share(g, e)?;
        self.gr_internalize(g, e, gen_, None)?;
        Ok(e)
    }

    /// `getAppsOf`, the newest first.
    fn em_apps_of(&mut self, g: &Grind, p: Expr) -> Vec<Expr> {
        if matches!(self.m.st_ref().get(p), E::Const(..)) {
            return if g.g.has(p) { vec![p] } else { Vec::new() };
        }
        let h = self.gr_head(p);
        g.g.apps_of(h).iter().rev().copied().collect()
    }

    fn em_exceeded(&self, g: &Grind) -> bool {
        g.g.ematch.num_instances >= g.cfg.instances
    }

    /// `processChoices`.
    fn em_choices(&mut self, g: &mut Grind, cx: &Cx, first: Choice) -> R<()> {
        let mut stack = vec![first];
        while let Some(mut c) = stack.pop() {
            if !self.m.check_system() {
                return Err(self.m.limit_error("ematch"));
            }
            if self.em_exceeded(g) {
                return Ok(());
            }
            if c.gen_ >= cx.max_gen {
                continue;
            }
            match c.todo.pop() {
                None => self.em_instantiate(g, cx, c)?,
                Some(Todo::Match(i, p, e)) => self.em_match(g, cx, &mut stack, &c, i, p, e)?,
                Some(Todo::Offset(i, p, k, e)) => self.em_offset(g, cx, &mut stack, &c, i, p, &k, e)?,
                Some(Todo::Continue(p)) => {
                    for app in self.em_apps_of(g, p) {
                        let n = g.g.n(app);
                        if n.generation < cx.max_gen && (n.heq_proofs || n.congr == app) {
                            let mut c = c.clone();
                            if self.em_args(g, &mut c, p, app)? {
                                c.gen_ = c.gen_.max(n.generation);
                                stack.push(c);
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// `main`: `p` first, then `rest`, whose next is the last.
    fn em_main(&mut self, g: &mut Grind, cx: &mut Cx, p: Expr, rest: &[Todo]) -> R<()> {
        let gmt = g.g.ematch.gmt;
        for app in self.em_apps_of(g, p) {
            if self.em_exceeded(g) {
                return Ok(());
            }
            let n = g.g.n(app);
            if (n.heq_proofs || n.congr == app) && (!cx.use_mt || n.mt == gmt) {
                cx.init = app;
                let mut c = Choice { todo: rest.to_vec(), gen_: n.generation, vals: vec![Val::None; cx.thm.num_params as usize] };
                if self.em_args(g, &mut c, p, app)? {
                    self.em_choices(g, cx, c)?;
                }
            }
        }
        Ok(())
    }

    /// `matchEqBwdPat`.
    fn em_eq_bwd(&mut self, g: &mut Grind, cx: &mut Cx, pat: &[Expr]) -> R<()> {
        let gmt = g.g.ematch.gmt;
        let f = g.sym.shared.false_;
        let mut cur = f;
        loop {
            if self.em_exceeded(g) {
                return Ok(());
            }
            let n = g.g.n(cur);
            if (n.heq_proofs || n.congr == cur) && (!cx.use_mt || n.mt == gmt)
                && let Some((alpha, l, r)) = self.eq_args(cur)
            {
                let mut c0 = Choice { todo: Vec::new(), gen_: n.generation, vals: vec![Val::None; cx.thm.num_params as usize] };
                if self.em_arg(g, &mut c0, pat[0], alpha)? {
                    for (l, r) in [(l, r), (r, l)] {
                        let mut c = c0.clone();
                        if self.em_arg(g, &mut c, pat[1], l)? && self.em_arg(g, &mut c, pat[2], r)? {
                            self.em_choices(g, cx, c)?;
                        }
                    }
                }
            }
            if n.next == f {
                return Ok(());
            }
            cur = n.next;
        }
    }

    /// `ematchTheorem`.
    fn em_theorem(&mut self, g: &mut Grind, thm: &Arc<Thm>, use_mt: bool) -> R<()> {
        if self.em_exceeded(g) {
            return Ok(());
        }
        let max_gen = if matches!(thm.origin, Origin::Decl(_) | Origin::Stx(_)) { g.cfg.gen_ } else { g.cfg.gen_local };
        let mut cx = Cx { thm: thm.clone(), use_mt, max_gen, init: thm.proof };
        if thm.num_params == 0 {
            // `instantiateGroundTheorem`.
            if g.g.ematch.pre_instances.insert((thm.proof, Box::default())) {
                let proof = self.em_fresh_proof(thm);
                self.em_add_instance(g, &cx, proof, 0, Vec::new())?;
            }
            return Ok(());
        }
        let ps = &thm.patterns;
        if let [p] = ps[..] {
            return match self.gr_args(p, g.n.eq_bwd_pattern, 3) {
                Some(pat) => self.em_eq_bwd(g, &mut cx, &pat.to_vec()),
                None => self.em_main(g, &mut cx, p, &[]),
            };
        }
        let rest = |i: usize| -> Vec<Todo> {
            let before = ps[..i].iter();
            let after = ps[i + 1..].iter();
            before.chain(after).rev().map(|&p| Todo::Continue(p)).collect()
        };
        for i in 0..if use_mt { ps.len() } else { 1 } {
            self.em_main(g, &mut cx, ps[i], &rest(i))?;
        }
        Ok(())
    }

    /// `ematch`: whether there are new instances.
    pub(super) fn gr_ematch(&mut self, g: &mut Grind, extra: &[Arc<Thm>]) -> R<bool> {
        let before = (g.g.ematch.num_instances, g.g.ematch.num_delayed);
        if !self.em_exceeded(g) && g.g.ematch.num < g.cfg.ematch {
            let (old, new) = (g.g.ematch.thms.clone(), g.g.ematch.new_thms.clone());
            let r = self.at_transparency(T::Default, |me| {
                for t in &old {
                    me.em_theorem(g, t, true)?;
                }
                for t in new.iter().chain(extra) {
                    me.em_theorem(g, t, false)?;
                }
                Ok(())
            });
            r?;
            let em = &mut g.g.ematch;
            em.thms.extend(std::mem::take(&mut em.new_thms).into_iter().filter(|t| t.num_params > 0));
            em.gmt += 1;
            em.num += 1;
        }
        let progress = before != (g.g.ematch.num_instances, g.g.ematch.num_delayed);
        self.gr_process(g)?;
        Ok(progress)
    }

    // Instances.

    /// `getProofWithFreshMVarLevels`.
    fn em_fresh_proof(&mut self, thm: &Thm) -> Expr {
        if thm.level_params.is_empty() {
            return match self.m.st_ref().const_name(thm.proof) {
                Some(c) => self.const_fresh(c),
                None => thm.proof,
            };
        }
        let us: Vec<Level> = thm.level_params.iter().map(|_| self.m.new_lmvar()).collect();
        self.m.st().instantiate_lparams(thm.proof, &thm.level_params, &us)
    }

    /// `instantiateTheorem`.
    fn em_instantiate(&mut self, g: &mut Grind, cx: &Cx, c: Choice) -> R<()> {
        let none = self.gr_mk_ground_pattern(cx.thm.proof);
        let key: Box<[Expr]> = c.vals.iter().map(|v| match v {
            Val::Is(e) => *e,
            // No term of the branch is one of these.
            Val::None => none,
            Val::DelayedEq => cx.thm.proof,
        }).collect();
        if !g.g.ematch.pre_instances.insert((cx.thm.proof, key)) {
            return Ok(());
        }
        let depth = self.m.enter_depth();
        let r = self.at_transparency(T::Default, |me| me.em_instantiate_core(g, cx, c));
        self.m.exit_depth(depth);
        r
    }

    fn em_instantiate_core(&mut self, g: &mut Grind, cx: &Cx, mut c: Choice) -> R<()> {
        let thm = &cx.thm;
        let proof = self.em_fresh_proof(thm);
        let ty = self.m.infer(proof)?;
        let n = thm.num_params as usize;
        let (ms, bis, _) = self.meta_telescope(ty, n)?;
        if ms.len() != n {
            return Ok(());
        }
        // `applyAssignment`.
        for i in 0..n {
            match c.vals[n - i - 1] {
                Val::None => {}
                Val::DelayedEq => {
                    if !self.em_delayed(g, &c, ms[i])? {
                        return Ok(());
                    }
                }
                Val::Is(v) => match self.em_assigned(g, ms[i], v)? {
                    Some(true) => {}
                    Some(false) => c.vals[n - i - 1] = Val::None,
                    None => return Ok(()),
                },
            }
        }
        for (&m, &bi) in ms.iter().zip(&bis) {
            let id = self.mvar_id(m);
            if bi == BI::Inst && !self.m.is_assigned(id) {
                let ty = self.m.infer(m)?;
                let ty = self.m.instantiate_mvars(ty);
                let Some(v) = self.gr_synth(g, ty)? else { return Ok(()) };
                if !self.m.is_def_eq(m, v)? {
                    return Ok(());
                }
            }
        }
        if !self.em_constraints(g, thm, c.gen_, proof, &ms)? {
            return Ok(());
        }
        let guards = self.em_guards(thm, proof, &ms)?;
        let mut proof = self.m.st().apps(proof, &ms);
        let open: Vec<Expr> = ms.iter().copied().filter(|&m| !self.m.is_assigned(self.mvar_id(m))).collect();
        if !open.is_empty() {
            proof = self.m.instantiate_mvars(proof);
            proof = self.gr_abstract_mvars(&open, proof, false)?;
        }
        self.em_add_instance(g, cx, proof, c.gen_, guards)
    }

    /// `processUnassigned`: whether `m` was assigned; `None` when the instance is given up.
    fn em_assigned(&mut self, g: &mut Grind, m: Expr, v: Expr) -> R<Option<bool>> {
        let id = self.mvar_id(m);
        let want = self.m.mdecl(id).ty;
        let ty = self.m.infer(v)?;
        if self.is_def_eq_d(want, ty)? {
            if self.m.checked_assign(id, v)? {
                return Ok(Some(true));
            }
        } else {
            let want = self.m.instantiate_mvars(want);
            if !self.m.st_ref().has_mvar(want)
                && let Some(h) = self.gr_prove_eq(g, ty, want, true)?
            {
                let eq = self.mk_app_m("Eq", &[ty, want])?;
                let h = self.mk_const_app("Lean.Grind.nestedProof", &[], &[eq, h]);
                let v = self.mk_app_m("cast", &[h, v])?;
                if self.m.checked_assign(id, v)? {
                    return Ok(Some(true));
                }
            }
        }
        Ok(self.m.is_prop(ty)?.then_some(false))
    }

    /// `processDelayed`.
    fn em_delayed(&mut self, g: &mut Grind, c: &Choice, m: Expr) -> R<bool> {
        let id = self.mvar_id(m);
        let ty = self.m.mdecl(id).ty;
        let ty = self.m.instantiate_mvars(ty);
        let (l, r, heq) = match self.eq_args(ty) {
            Some((_, l, r)) => (l, r, false),
            None => match self.gr_args(ty, g.n.heq, 4) {
                Some(a) => (a[1], a[3], true),
                None => return Ok(false),
            },
        };
        let l = if g.g.has(l) {
            l
        } else {
            // The same term, not shared.
            let s = self.gr_share(g, l)?;
            if !g.g.has(s) || !c.vals.contains(&Val::Is(s)) {
                return Ok(false);
            }
            s
        };
        let mut ctx = std::mem::take(&mut g.simp);
        let r = self.dsimp(&mut ctx, r);
        g.simp = ctx;
        let r = self.gr_preprocess_light(g, r?)?;
        let h = self.gr_aside(g, |me, g| {
            let gen_ = g.g.generation(l);
            me.gr_internalize(g, r, gen_, None)?;
            me.gr_process(g)?;
            if !g.g.eqv(l, r) {
                return Ok(None);
            }
            if heq { me.gr_heq_proof(g, l, r).map(Some) } else { me.gr_eq_proof(g, l, r).map(Some) }
        })?;
        match h {
            Some(h) => self.m.checked_assign(id, h),
            None => Ok(false),
        }
    }

    /// `addNewInstance`.
    fn em_add_instance(&mut self, g: &mut Grind, cx: &Cx, proof: Expr, gen_: u32, guards: Vec<(Expr, bool)>) -> R<()> {
        let proof = self.m.instantiate_mvars(proof);
        let prop = self.m.infer(proof)?;
        let prop = self.m.instantiate_mvars(prop);
        if self.m.st_ref().ex.has_lmvar(prop) {
            for (proof, prop) in self.em_level_mvars(g, proof, prop)? {
                self.em_add_core(g, cx, proof, prop, gen_, guards.clone())?;
            }
            return Ok(());
        }
        self.em_add_core(g, cx, proof, prop, gen_, guards)
    }

    fn em_add_core(&mut self, g: &mut Grind, cx: &Cx, mut proof: Expr, mut prop: Expr, gen_: u32, guards: Vec<(Expr, bool)>) -> R<()> {
        if let Origin::Decl(c) = cx.thm.origin {
            let init = if self.is_match_congr_eq(c) || self.is_match_eqn_theorem(c) {
                Some(Some(cx.init))
            } else if self.is_eqn_thm(c).is_some() {
                Some(None)
            } else {
                None
            };
            if let Some(init) = init {
                let lctx = self.m.lctx();
                let r = self.em_annotate(g, prop, init);
                self.m.set_lctx(lctx);
                prop = r?;
                proof = self.mk_const_app("id", &[LevelStore::ZERO], &[prop, proof]);
            }
        }
        let t = if g.cfg.reducible { T::Reducible } else { T::Default };
        self.at_transparency(t, |me| me.gr_add_instance(g, cx.thm.clone(), proof, prop, gen_ + 1, guards))
    }

    /// `annotateEqnTypeConds`, and with `init` `annotateMatchEqnType`.
    fn em_annotate(&mut self, g: &mut Grind, prop: Expr, init: Option<Expr>) -> R<Expr> {
        if let E::Pi(n, bi, d, b) = self.m.st_ref().get(prop) {
            let d = if self.gr_match_cond_candidate(g, d) { self.mk_const_app("Lean.Grind.PreMatchCond", &[], &[d]) } else { d };
            let x = self.m.push_local(n, d, None, bi, false);
            let b = self.m.st().instantiate1(b, x);
            let b = self.em_annotate(g, b, init)?;
            return self.m.mk_forall(&[x], b);
        }
        let Some(init) = init else { return Ok(prop) };
        let Some((alpha, l, r)) = self.eq_args(prop) else { return Ok(prop) };
        let f = self.m.st_ref().app_fn(prop);
        let us = self.const_levels(f);
        let l = self.mk_app_m("Lean.Grind.simpMatchDiscrsOnly", &[l])?;
        Ok(self.mk_const_app("Lean.Grind.EqMatch", &us, &[alpha, l, r, init]))
    }

    /// `isMatchCondCandidate`.
    pub(super) fn gr_match_cond_candidate(&self, g: &Grind, e: Expr) -> bool {
        let st = self.m.st_ref();
        let mut e = e;
        if !matches!(st.get(e), E::Pi(..)) {
            return false;
        }
        while let E::Pi(_, _, d, b) = st.get(e) {
            let lhs = self.eq_args(d).map(|a| a.1).or_else(|| self.gr_args(d, g.n.heq, 4).map(|a| a[1]));
            let ok = match lhs {
                Some(l) => !self.has_loose(l),
                None => st.has_loose_bvar(b, 0),
            };
            if !ok {
                return false;
            }
            e = b;
        }
        st.is_const_of(e, g.n.false_)
    }

    /// `assignUnassignedLevelMVars`: the universes of the constants in `prop` as other applications of them have them.
    fn em_level_mvars(&mut self, g: &Grind, proof: Expr, prop: Expr) -> R<Vec<(Expr, Expr)>> {
        let mut consts: Vec<Expr> = Vec::new();
        let mut seen = FxHashSet::default();
        let mut stack = vec![prop];
        while let Some(x) = stack.pop() {
            if !self.m.st_ref().ex.has_lmvar(x) || !seen.insert(x) {
                continue;
            }
            match self.m.st_ref().get(x) {
                E::Const(..) => consts.push(x),
                E::App(f, a) => stack.extend([a, f]),
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => stack.extend([b, d]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::MData(_, b) | E::Proj(_, _, b) => stack.push(b),
                _ => {}
            }
        }
        let mut cands: Vec<(Expr, Vec<Expr>)> = Vec::new();
        for c in consts {
            let n = self.m.st_ref().const_name(c).expect("a constant");
            let apps = g.g.apps_of(Head::Const(n));
            if !apps.is_empty() {
                let mut heads: Vec<Expr> = Vec::new();
                for &a in apps.iter().rev() {
                    let h = self.m.st_ref().app_fn(a);
                    if !heads.contains(&h) {
                        heads.push(h);
                    }
                }
                cands.push((c, heads));
            }
        }
        cands.sort_by_key(|(_, cs)| cs.len());
        let mut out = Vec::new();
        self.em_level_search(&cands, proof, prop, &mut out)?;
        Ok(out)
    }

    fn em_level_search(&mut self, cands: &[(Expr, Vec<Expr>)], proof: Expr, prop: Expr, out: &mut Vec<(Expr, Expr)>) -> R<()> {
        let Some(((c, cs), rest)) = cands.split_first() else { return Ok(()) };
        for &c2 in cs {
            let saved = self.m.save();
            let r = (|| {
                if self.m.is_def_eq(*c, c2)? {
                    let p = self.m.instantiate_mvars(prop);
                    if self.m.st_ref().ex.has_lmvar(p) {
                        self.em_level_search(rest, proof, prop, out)?;
                    } else {
                        let h = self.m.instantiate_mvars(proof);
                        out.push((h, p));
                        return Ok(true);
                    }
                }
                Ok(false)
            })();
            self.m.restore(saved);
            if r? {
                return Ok(());
            }
        }
        Ok(())
    }

    // Constraints.

    /// `checkConstraints`.
    fn em_constraints(&mut self, g: &mut Grind, thm: &Thm, gen_: u32, proof: Expr, args: &[Expr]) -> R<bool> {
        let E::Const(decl, us) = self.m.st_ref().get(proof) else { return Ok(true) };
        for c in &thm.cnstrs {
            let lhs = |me: &mut Self, i: u32| -> R<Expr> {
                match args.len().checked_sub(i as usize + 1) {
                    Some(i) => Ok(me.m.instantiate_mvars(args[i])),
                    None => crate::meta::err("`grind` internal error, invalid variable in `grind_pattern` constraint"),
                }
            };
            let ok = match *c {
                Cnstr::DefEq(i, holes, n, e) | Cnstr::NotDefEq(i, holes, n, e) => {
                    let l = lhs(self, i)?;
                    let e = self.em_subst(e, decl, us, args);
                    let depth = self.m.enter_depth();
                    let r = (|| {
                        let mut e = e;
                        let holes: Vec<_> = {
                            let st = self.m.st_ref();
                            let holes = st.lv.list_get(holes).to_vec();
                            holes.iter().filter_map(|&u| if let crate::level::LNode::Param(n) = st.lv.get(u) { Some(n) } else { None }).collect()
                        };
                        if !holes.is_empty() {
                            let us: Vec<_> = holes.iter().map(|_| self.m.new_lmvar()).collect();
                            e = self.m.st().instantiate_lparams(e, &holes, &us);
                        }
                        for _ in 0..n {
                            let E::Lam(_, _, d, b) = self.m.st_ref().get(e) else { break };
                            let m = self.m.new_mvar(d, crate::meta::MKind::Natural);
                            e = self.m.st().instantiate1(b, m);
                        }
                        self.m.is_def_eq(l, e)
                    })();
                    self.m.exit_depth(depth);
                    catch(r, |_| Ok(false))? == matches!(c, Cnstr::DefEq(..))
                }
                Cnstr::DepthLt(i, n) => {
                    let l = lhs(self, i)?;
                    self.em_depth(l) < n
                }
                Cnstr::SizeLt(i, n) => {
                    let l = lhs(self, i)?;
                    let mut left = n;
                    self.em_size(l, &mut left)?
                }
                Cnstr::IsGround(i) => {
                    let l = lhs(self, i)?;
                    !self.m.st_ref().has_fvar(l) && !self.m.st_ref().has_mvar(l)
                }
                Cnstr::IsValue(i, strict) => {
                    let l = lhs(self, i)?;
                    self.em_value(g, l, strict)?
                }
                Cnstr::NotValue(i, strict) => {
                    let l = lhs(self, i)?;
                    !self.em_value(g, l, strict)?
                }
                Cnstr::GenLt(n) => gen_ < n,
                Cnstr::MaxInsts(n) => g.memo.thm_counts.get(&thm.origin).copied().unwrap_or(0) + 1 < n,
                Cnstr::Check(_) | Cnstr::Guard(_) => true,
            };
            if !ok {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn em_subst(&mut self, e: Expr, decl: crate::name::Name, us: crate::level::Levels, args: &[Expr]) -> Expr {
        let ps = self.m.find(decl).map(|c| c.lparams.to_vec()).unwrap_or_default();
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let st = self.m.st();
        let e = st.instantiate_rev(e, args);
        st.instantiate_lparams(e, &ps, &us)
    }

    /// `Expr.approxDepth`.
    fn em_depth(&self, e: Expr) -> u32 {
        let mut memo = rustc_hash::FxHashMap::default();
        fn go<C: Core>(me: &Elab<C>, e: Expr, memo: &mut rustc_hash::FxHashMap<Expr, u32>) -> u32 {
            if let Some(&d) = memo.get(&e) {
                return d;
            }
            let d = match me.m.st_ref().get(e) {
                E::App(a, b) | E::Lam(_, _, a, b) | E::Pi(_, _, a, b) => go(me, a, memo).max(go(me, b, memo)) + 1,
                E::Let(_, a, b, c, _) => go(me, a, memo).max(go(me, b, memo)).max(go(me, c, memo)) + 1,
                E::MData(_, a) | E::Proj(_, _, a) => go(me, a, memo) + 1,
                _ => 0,
            }
            .min(255);
            memo.insert(e, d);
            d
        }
        go(self, e, &mut memo)
    }

    /// `checkSize`: whether `e` has fewer than `left` parts, proofs and implicit arguments aside.
    fn em_size(&mut self, e: Expr, left: &mut u32) -> R<bool> {
        if *left == 0 {
            return Ok(false);
        }
        *left -= 1;
        Ok(match self.m.st_ref().get(e) {
            E::Pi(_, _, d, b) => self.em_size(d, left)? && self.em_size(b, left)?,
            E::Lam(_, _, _, b) | E::MData(_, b) | E::Proj(_, _, b) => self.em_size(b, left)?,
            E::Let(_, _, v, b, _) => self.em_size(v, left)? && self.em_size(b, left)?,
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let args = args.to_vec();
                let loose = self.has_loose(f);
                if loose && !self.em_size(f, left)? {
                    return Ok(false);
                }
                let infos = if loose { None } else { Some(self.m.fun_info(f, args.len())?) };
                for (i, &a) in args.iter().enumerate() {
                    let counts = infos.as_ref().and_then(|p| p.get(i)).is_none_or(|p| p.bi == BI::Default && !p.is_prop);
                    if counts && !self.em_size(a, left)? {
                        return Ok(false);
                    }
                }
                true
            }
            _ => true,
        })
    }

    /// `isValue`.
    fn em_value(&mut self, g: &Grind, e: Expr, strict: bool) -> R<bool> {
        if let Some(a) = self.gr_args(e, g.n.neg, 3) {
            return self.em_value(g, a[2], strict);
        }
        if let Some(a) = self.gr_args(e, g.n.of_nat, 3) {
            return Ok(self.nat_value(a[1])?.is_some());
        }
        if let Some(a) = self.gr_args(e, g.n.hdiv, 6) {
            return Ok(self.em_value(g, a[4], strict)? && self.em_value(g, a[5], strict)?);
        }
        if matches!(self.m.st_ref().get(e), E::Lam(..)) && !strict || self.is_match_value(e)? {
            return Ok(true);
        }
        let Some((c, args)) = self.constructor_app(e)? else { return Ok(false) };
        let Some(&crate::env::Kind::Ctor { nparams, .. }) = self.m.const_kind(c) else { return Ok(false) };
        for &a in &args[nparams as usize..] {
            if !self.em_value(g, a, strict)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `collectGuards`: each with whether it is to be checked.
    fn em_guards(&mut self, thm: &Thm, proof: Expr, args: &[Expr]) -> R<Vec<(Expr, bool)>> {
        let E::Const(decl, us) = self.m.st_ref().get(proof) else { return Ok(Vec::new()) };
        let mut out = Vec::new();
        for c in &thm.cnstrs {
            let (e, check) = match *c {
                Cnstr::Check(e) => (e, true),
                Cnstr::Guard(e) => (e, false),
                _ => continue,
            };
            let e = self.em_subst(e, decl, us, args);
            let e = self.m.instantiate_mvars(e);
            if !self.m.st_ref().has_mvar(e) {
                out.push((e, check));
            }
        }
        Ok(out)
    }

    /// `addTheoremInstance`, with `activateNextGuard`.
    pub(super) fn gr_add_instance(&mut self, g: &mut Grind, thm: Arc<Thm>, proof: Expr, prop: Expr, generation: u32, mut guards: Vec<(Expr, bool)>) -> R<()> {
        while !guards.is_empty() {
            let (e, check) = guards.remove(0);
            let e = self.gr_preprocess(g, e)?.expr;
            self.gr_internalize(g, e, generation, None)?;
            if !self.gr_is_true(g, e) {
                if check {
                    self.gr_add_split(g, SplitInfo::Default(e));
                }
                g.g.ematch.delayed.entry(e).or_default().insert(0, Delayed { thm, proof, prop, generation, guards });
                g.g.ematch.num_delayed += 1;
                g.g.ematch.num_instances += 1;
                return Ok(());
            }
        }
        *g.memo.thm_counts.entry(thm.origin).or_insert(0) += 1;
        self.gr_new_fact(g, proof, prop, generation);
        g.g.ematch.num_instances += 1;
        Ok(())
    }

    // Theorems of the branch.

    /// `addLocalEMatchTheorems`: the theorems that `e : ∀ x, p x`, known to be true, gives.
    pub(super) fn gr_local_theorems(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        let proof = self.gr_of_true(g, e)?;
        // `getOrigin`.
        let mut p = proof;
        while let Some(a) = self.gr_args(p, g.n.eq_mp, 4) {
            p = a[3];
        }
        let origin = match self.m.st_ref().get(p) {
            E::FVar(x) => Origin::FVar(x),
            _ => {
                g.g.ematch.next_thm += 1;
                Origin::Local(g.g.ematch.next_thm - 1)
            }
        };
        let size = g.g.ematch.new_thms.len();
        let gen_ = g.g.generation(e);
        let mut known: Vec<Vec<Expr>> = Vec::new();
        for thm in self.gr_singleton_thms(g, origin, proof, 1000)? {
            if !known.contains(&thm.patterns) {
                self.gr_activate(g, &thm, gen_)?;
                known.push(thm.patterns);
            }
        }
        for kind in [super::pattern::Kind::LeftRight, super::pattern::Kind::RightLeft, super::pattern::Kind::Default(false)] {
            if matches!(kind, super::pattern::Kind::Default(_)) && g.g.ematch.new_thms.len() != size {
                break;
            }
            let r = self.gr_mk_thm_with_kind(g, origin, &[], proof, kind, false, true);
            if let Some(thm) = crate::meta::none_on_error(r)?
                && !known.contains(&thm.patterns)
            {
                self.gr_activate(g, &thm, gen_)?;
                known.push(thm.patterns);
            }
        }
        Ok(())
    }
}
