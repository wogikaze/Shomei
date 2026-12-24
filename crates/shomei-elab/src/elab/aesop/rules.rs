//! What the rules of Aesop do to a goal (`Aesop/RuleTac`, `Aesop/BuiltinRules`).

use super::search::Call;
use super::{Rule, RuleSet, Tac, Term};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::norm_num::How;
use crate::elab::simp::{SRes, SimpCfg, SimpCtx, ToolStep};
use crate::elab::lean_meta::unsupported;
use crate::elab::tactic::{ApplyConfig, Goals};
use crate::expr::{BI, E, Expr};
use crate::meta::{ApplySubject, R, Transparency as T, err};
use crate::name::Name;
use rustc_hash::FxHashSet;

/// `Subgoal`.
pub(super) struct Subgoal {
    pub g: u32,
    /// The hypotheses added and removed, when the rule says so itself.
    pub diff: Option<(Vec<u32>, Vec<u32>)>,
}

/// `RuleApplication`.
pub(super) struct Application<P> {
    pub goals: Vec<Subgoal>,
    pub point: P,
    pub prob: Option<f64>,
}

type Apps<C> = Vec<Application<<C as Core>::Point>>;

impl<C: Core> Elab<C> {
    /// The state now, with the goals `gs`, as an application.
    fn application(&mut self, gs: Goals) -> Application<C::Point> {
        let goals = gs.into_iter().map(|g| Subgoal { g, diff: None }).collect();
        Application { goals, point: self.m.point(), prob: None }
    }

    /// `f` tried, its application kept, the state left as it was.
    fn apply_attempt(&mut self, out: &mut Apps<C>, f: impl FnOnce(&mut Self) -> R<Goals>) -> R<()> {
        let saved = self.save_elab();
        if let Some(gs) = self.caught(f)? {
            out.push(self.application(gs));
        }
        self.restore_elab(&saved);
        Ok(())
    }

    /// `rule.tac.run` in the goal `g`.
    pub(super) fn rule_tac(&mut self, call: &Call, g: u32, rule: &Rule, hyps: &[u32]) -> R<Apps<C>> {
        let goals = match &rule.tac {
            Tac::Apply(term, md) => {
                let e = match term {
                    Term::Const(c) => self.const_fresh(*c),
                    Term::Stx(stx) => self.aesop_term(g, stx)?,
                };
                self.apply_at(g, e, *md)?
            }
            Tac::Constructors(ctors, md) => {
                let mut out = Vec::new();
                for &c in ctors {
                    self.apply_attempt(&mut out, |me| {
                        let e = me.const_fresh(c);
                        me.apply_at(g, e, *md)
                    })?;
                }
                if out.is_empty() {
                    return err("failed to apply any of these declarations");
                }
                return Ok(out);
            }
            Tac::Cases { ind, md, rec } => {
                let mut out = Vec::new();
                if !self.cases_rule(g, *ind, *md, *rec, &[], &mut out)? {
                    return err("No matching hypothesis found.");
                }
                out
            }
            Tac::Decl(name) => {
                let shown = self.m.st_ref().names.display(*name).to_string();
                self.builtin_known(*name, || format!("the rule `{shown}` of `aesop`, whose definition is code"))?;
                let name = shown;
                match name.as_str() {
                    "Aesop.BuiltinRules.applyHyps" => {
                        let mut out = Vec::new();
                        for x in self.local_hyps() {
                            self.apply_attempt(&mut out, |me| {
                                let e = me.m.st().fvar(x);
                                me.apply_at(g, e, call.options.apply_hyps)
                            })?;
                        }
                        return Ok(out);
                    }
                    "Aesop.BuiltinRules.assumption" => return self.assumption_rule(g, call.options.assumption),
                    "Aesop.BuiltinRules.intros" => vec![self.intros_rule(g, call.options.intros)?],
                    "Aesop.BuiltinRules.rfl" => {
                        let stx = self.stx(r#"(Lean.Parser.Tactic.tacticRfl "rfl")"#, &[]);
                        self.isolated_tactic(g, false, |me, goals| me.eval_tactic(&stx, goals))?
                    }
                    "Aesop.BuiltinRules.splitTarget" => match self.split_target(g)? {
                        Some(gs) => gs.into_iter().map(|g| self.rename_inaccessible(g)).collect::<R<_>>()?,
                        None => return err("nothing to split in target"),
                    },
                    "Aesop.BuiltinRules.splitHypotheses" => {
                        let mut out = Vec::new();
                        if !self.split_hypotheses(g, &mut out)? {
                            return err("no splittable hypothesis found");
                        }
                        out
                    }
                    "Aesop.BuiltinRules.destructProducts" => vec![self.destruct_products(g)?],
                    "Aesop.BuiltinRules.ext" => self.ext_rule(g)?,
                    "Aesop.BuiltinRules.subst" => vec![self.subst_rule(g, hyps)?],
                    "Mathlib.Tactic.Bound.boundNormNum" => {
                        let stx = self.stx(
                            r#"(Mathlib.Tactic.normNum "norm_num" (Lean.Parser.Tactic.optConfig (null)) (null) (null) (null))"#,
                            &[],
                        );
                        if !self.isolated_tactic(g, true, |me, goals| me.tac_norm_num(&stx, goals))?.is_empty() {
                            return err("failed");
                        }
                        return Ok(vec![Application { prob: Some(1.0), ..self.application(Vec::new()) }]);
                    }
                    "Mathlib.Tactic.Bound.boundLinarith" => {
                        self.linarith_default(g)?;
                        return Ok(vec![Application { prob: Some(1.0), ..self.application(Vec::new()) }]);
                    }
                    _ => return Err(unsupported(format!("the rule `{name}` of `aesop`, whose definition is code"))),
                }
            }
            Tac::Text(text) => {
                let text = self.m.st_ref().names.display(*text).to_string();
                let text: String = text.replace(['«', '»'], "").split_whitespace().collect::<Vec<_>>().join(" ");
                let stx = match text.as_str() {
                    "positivity" => self.stx(r#"(Mathlib.Tactic.Positivity.positivity "positivity" (null))"#, &[]),
                    "fun_prop (disch := measurability)" => self.stx(
                        r#"(Mathlib.Meta.FunProp.funPropTacStx "fun_prop" (Lean.Parser.Tactic.optConfig (null)) (null (Lean.Parser.Tactic.discharger "(" (patternIgnore (token.disch "disch")) ":=" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Mathlib.Tactic.measurability "measurability")))) ")")) (null))"#,
                        &[],
                    ),
                    _ => return Err(unsupported(format!("the tactic `{text}` as a rule of `aesop`"))),
                };
                self.isolated_tactic(g, false, |me, goals| me.eval_tactic(&stx, goals))?
            }
            Tac::Stx(stx) => self.isolated_tactic(g, false, |me, goals| me.eval_tactic(stx, goals))?,
            Tac::Matches(ms) => {
                let (mut goal, mut added, mut removed) = (g, Vec::new(), Vec::new());
                for m in ms {
                    if let Some((next, x, used)) = self.apply_fmatch(goal, m)? {
                        goal = next;
                        added.push(x);
                        removed.extend(used);
                    }
                }
                if added.is_empty() {
                    return err("failed to add hyps for any of the forward rule matches");
                }
                let goals = vec![Subgoal { g: goal, diff: Some((added, removed)) }];
                return Ok(vec![Application { goals, point: self.m.point(), prob: None }]);
            }
            Tac::Preprocess => vec![self.rename_inaccessible(g)?],
            Tac::Unknown => {
                let name = self.m.st_ref().names.display(rule.name.name).to_string();
                return Err(unsupported(format!("the rule `{name}` of `aesop`")));
            }
        };
        Ok(vec![self.application(goals)])
    }

    fn apply_at(&mut self, g: u32, e: Expr, md: T) -> R<Goals> {
        self.at_transparency(md, |me| me.apply_core_cfg(g, e, ApplyConfig::default(), ApplySubject::Term))
    }

    /// `assumption`.
    fn assumption_rule(&mut self, g: u32, md: T) -> R<Apps<C>> {
        let tgt = self.m.mdecl(g).ty;
        let tgt = self.m.instantiate_mvars(tgt);
        let open = self.has_mvar(tgt);
        let mut out = Vec::new();
        for x in self.local_hyps() {
            let raw = self.m.fdecl(x).ty;
            let saved = self.save_elab();
            if self.at_transparency(md, |me| me.m.is_def_eq(raw, tgt))? {
                let e = self.m.st().fvar(x);
                self.m.assign(g, e);
                let app = self.application(Vec::new());
                self.restore_elab(&saved);
                if !open && !self.has_mvar(raw) {
                    return Ok(vec![app]);
                }
                out.push(app);
            } else {
                self.restore_elab(&saved);
            }
        }
        if out.is_empty() { err("no matching assumption found") } else { Ok(out) }
    }

    /// `Expr.hasMVar`.
    fn has_mvar(&self, e: Expr) -> bool {
        let st = self.m.st_ref();
        st.has_mvar(e) || st.ex.has_lmvar(e)
    }

    /// `intros`, with the target unfolded at `md` when given.
    fn intros_rule(&mut self, g: u32, md: Option<T>) -> R<u32> {
        let next = self.without_tactic_hygiene(|me| {
            let Some(md) = md else { return me.intros(g) };
            me.at_transparency(md, |me| {
                let mut g = g;
                loop {
                    let ty = me.enter_goal(g);
                    let mut ty = me.m.whnf(ty)?;
                    let mut n = 0;
                    loop {
                        match me.m.st_ref().get(ty) {
                            E::Pi(_, _, _, b) | E::Let(_, _, _, b, _) => (n, ty) = (n + 1, b),
                            E::MData(_, e) => ty = e,
                            _ => break,
                        }
                    }
                    if n == 0 {
                        return Ok(g);
                    }
                    g = me.intro_n(g, n, &[], false, false)?.1;
                }
            })
        })?;
        if next == g { err("nothing to introduce") } else { Ok(next) }
    }

    /// `renameInaccessibleFVars`.
    fn rename_inaccessible(&mut self, g: u32) -> R<u32> {
        self.enter_goal(g);
        let hyps: FxHashSet<u32> = self.local_hyps().into_iter().collect();
        let mut named: Vec<(u32, Name)> = self.m.ctx_named(self.m.lctx());
        let order = self.m.ctx_fvars(self.m.lctx());
        named.sort_by_key(|n| order.iter().position(|&x| x == n.0));
        let mut hidden = Vec::new();
        for (i, &(x, n)) in named.iter().enumerate() {
            let shadowed = named[i + 1..].iter().any(|&(y, m)| m == n && hyps.contains(&y));
            if hyps.contains(&x) && (self.m.st_ref().names.has_macro_scopes(n) || shadowed) {
                hidden.push(i);
            }
        }
        let mut goal = g;
        for i in hidden {
            let used: Vec<Name> = named.iter().map(|n| n.1).collect();
            named[i].1 = self.unused_name(named[i].1, &used);
            goal = self.rename_goal_local(goal, named[i].0, named[i].1)?;
        }
        Ok(goal)
    }

    /// `splitHypothesesCore`: whether there was a hypothesis to split.
    fn split_hypotheses(&mut self, g: u32, out: &mut Goals) -> R<bool> {
        self.enter_goal(g);
        for x in self.local_hyps() {
            self.enter_goal(g);
            let Some(gs) = self.split_local(g, x)? else { continue };
            for g in gs {
                let g = self.rename_inaccessible(g)?;
                if !self.with_inc_rec_depth(|me| me.split_hypotheses(g, out))? {
                    out.push(g);
                }
            }
            return Ok(true);
        }
        Ok(false)
    }

    /// `destructProductsCore`.
    fn destruct_products(&mut self, g: u32) -> R<u32> {
        let (mut goal, mut i) = (g, 0);
        loop {
            self.enter_goal(goal);
            let Some(&x) = self.local_hyps().get(i) else { break };
            match self.destruct_product(goal, x)? {
                Some(next) => goal = next,
                None => i += 1,
            }
        }
        if goal == g { err("destructProducts: found no hypothesis with a product-like type") } else { Ok(goal) }
    }

    /// `destructProductHyp?`.
    fn destruct_product(&mut self, g: u32, x: u32) -> R<Option<u32>> {
        let hyp = self.m.fdecl(x).ty;
        let (mut f, mut args) = (hyp, Vec::new());
        self.at_transparency(T::Reducible, |me| -> R<()> {
            while let E::App(h, a) = me.m.whnf(f).map(|e| me.m.st_ref().get(e))? {
                args.insert(0, a);
                f = h;
            }
            Ok(())
        })?;
        let (&[alpha, beta], E::Const(c, us)) = (&args[..], self.m.st_ref().get(f)) else { return Ok(None) };
        let name = self.m.st_ref().names.display(c).to_string();
        let (l, r, large) = match name.as_str() {
            "And" => ("left", "right", true),
            "Prod" | "PProd" | "MProd" | "Sigma" | "PSigma" => ("fst", "snd", true),
            "Exists" => ("w", "h", false),
            "Subtype" => ("val", "property", true),
            _ => return Ok(None),
        };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let (reverted, goal) = self.revert(g, &[x], true)?;
        let (xs, goal) = self.intro_n(goal, 1, &[], false, true)?;
        let tgt = self.goal_type(goal);
        let mut levels = if large { vec![self.m.get_level(tgt)?] } else { Vec::new() };
        levels.extend(us);
        let body = self.m.st().abstract_fvars(tgt, &xs);
        let h = self.m.n("h");
        let motive = self.m.st().lam(h, BI::Default, hyp, body);
        let xe = self.m.st().fvar(xs[0]);
        let proof = self.mk_const_app(&format!("{name}.casesOn"), &levels, &[alpha, beta, motive, xe]);
        let goals = self.apply_core_cfg(goal, proof, ApplyConfig::default(), ApplySubject::Term)?;
        let [goal] = goals[..] else { return err("destructProducts: apply did not return exactly one goal") };
        let goal = self.clear(goal, xs[0])?;
        self.enter_goal(goal);
        let used: Vec<Name> = self.m.ctx_named(self.m.lctx()).into_iter().map(|n| n.1).collect();
        let names = [l, r].map(|n| {
            let n = self.m.n(n);
            self.unused_name(n, &used)
        });
        let (_, goal) = self.intro_n(goal, 2, &names, false, false)?;
        let (_, goal) = self.intro_n(goal, reverted.len() - 1, &[], false, true)?;
        Ok(Some(goal))
    }

    /// `extCore`.
    fn ext_rule(&mut self, g: u32) -> R<Goals> {
        let (depth, mut todo) = self.straight_line_ext(g)?;
        if depth == 0 {
            return err("found no applicable ext lemma");
        }
        todo.reverse();
        let mut out = Vec::new();
        while let Some(g) = todo.pop() {
            let (depth, goals) = self.straight_line_ext(g)?;
            if depth == 0 { out.push(g) } else { todo.extend(goals.into_iter().rev()) }
        }
        Ok(out)
    }

    /// `straightLineExt`.
    fn straight_line_ext(&mut self, g: u32) -> R<(usize, Goals)> {
        self.without_tactic_hygiene(|me| {
            let (mut goal, mut depth) = (g, 0);
            loop {
                let Some(goals) = me.observing(|me| me.apply_ext_theorem_at(goal))? else { return Ok((depth, vec![goal])) };
                depth += 1;
                let goals: Goals = goals.into_iter().map(|g| me.intros(g)).collect::<R<_>>()?;
                let [one] = goals[..] else { return Ok((depth, goals)) };
                goal = one;
            }
        })
    }

    /// `substEqsAndIffs?`.
    fn subst_rule(&mut self, g: u32, hyps: &[u32]) -> R<u32> {
        let (mut goal, mut xs) = (g, Vec::new());
        for &x in hyps {
            self.enter_goal(goal);
            let saved = self.m.save();
            match self.prepare_iff(goal, x)? {
                Some((next, y)) => {
                    goal = next;
                    xs.push(y);
                }
                None => {
                    self.m.restore(saved);
                    xs.push(x);
                }
            }
        }
        self.enter_goal(goal);
        let names: Vec<Name> = xs.iter().map(|&x| self.m.local_name(self.m.lctx(), x)).collect();
        let before = goal;
        for n in names {
            self.enter_goal(goal);
            let lctx = self.m.lctx();
            let order = self.m.ctx_fvars(lctx);
            let last = self.m.ctx_named(lctx).into_iter().filter(|x| x.1 == n).max_by_key(|x| order.iter().position(|&y| y == x.0));
            let Some((x, _)) = last else { return err("unknown local declaration") };
            if let Some(next) = self.observing(|me| me.subst(goal, x))? {
                goal = next;
            }
        }
        if goal == before { err("no suitable hypothesis found") } else { Ok(goal) }
    }

    /// `prepareIff?`: an equivalence with a variable on a side made an equation.
    fn prepare_iff(&mut self, g: u32, x: u32) -> R<Option<(u32, u32)>> {
        let ty = self.m.fdecl(x).ty;
        let mut ty = self.m.instantiate_mvars(ty);
        let is_var = |me: &Self, e: Expr| matches!(me.m.st_ref().get(e), E::FVar(_));
        let mut sides = None;
        for _ in 0..2 {
            let (head, args) = self.head_name_args(ty);
            if let ("Iff", &[a, b]) = (head.as_str(), &args[..]) {
                if is_var(self, a) || is_var(self, b) {
                    sides = Some((a, b));
                    break;
                }
            }
            ty = self.m.whnf_r(ty)?;
        }
        let Some((a, b)) = sides else { return Ok(None) };
        let xe = self.m.st().fvar(x);
        let proof = self.mk_const_app("propext", &[], &[a, b, xe]);
        let eq = self.mk_eq(a, b)?;
        let name = self.m.local_name(self.m.lctx(), x);
        let asserted = self.assert_hyp(g, name, eq, proof)?;
        let cleared = self.try_clear(asserted, x);
        if cleared == asserted {
            return Ok(None);
        }
        let (xs, goal) = self.intro_n(cleared, 1, &[], false, true)?;
        Ok(Some((goal, xs[0])))
    }

    /// `cases`: whether there was a hypothesis to split.
    fn cases_rule(&mut self, g: u32, ind: Name, md: T, rec: bool, excluded: &[u32], out: &mut Goals) -> R<bool> {
        self.enter_goal(g);
        let before = self.local_hyps();
        let mut found = None;
        for &x in before.iter().filter(|x| !excluded.contains(x)) {
            let ty = self.m.fdecl(x).ty;
            let saved = self.m.save();
            let is = self.at_transparency(md, |me| {
                let c = me.const_fresh(ind);
                let ty0 = me.m.infer(c)?;
                let (ms, _, _) = me.open_premises(ty0)?;
                let app = me.m.st().apps(c, &ms);
                me.m.is_def_eq(app, ty)
            });
            self.m.restore(saved);
            if is? {
                found = Some(x);
                break;
            }
        }
        let Some(x) = found else { return Ok(false) };
        let names = self.ctor_names(ind);
        let Some(goals) = self.observing(|me| me.meta_cases(g, x, &names, true, None))? else { return Ok(false) };
        let roots: FxHashSet<u32> = before.iter().map(|&x| self.m.st_ref().fvar_root(x)).collect();
        for s in goals {
            let mut excluded = excluded.to_vec();
            if rec {
                for x in &mut excluded {
                    if let Some(&e) = s.subst.get(x) {
                        if let E::FVar(y) = self.m.st_ref().get(e) {
                            *x = y;
                        }
                    }
                }
                self.enter_goal(s.g);
                let new = self.local_hyps();
                excluded.extend(new.into_iter().filter(|&y| !roots.contains(&self.m.st_ref().fvar_root(y))));
            }
            if !self.with_inc_rec_depth(|me| me.cases_rule(s.g, ind, md, rec, &excluded, out))? {
                out.push(s.g);
            }
        }
        Ok(true)
    }

    /// `mkCtorNames` and `getUnusedCtorNames`: names for the fields of the constructors that the context does not have.
    fn ctor_names(&mut self, ind: Name) -> Vec<(bool, Vec<Name>)> {
        use crate::env::Kind;
        let mut used: Vec<Name> = self.m.ctx_named(self.m.lctx()).into_iter().map(|n| n.1).collect();
        let Some(Kind::Induct { ctors, .. }) = self.m.find(ind).map(|c| c.kind.clone()) else { return Vec::new() };
        let mut out = Vec::new();
        for c in ctors {
            let Some((ty, Kind::Ctor { nparams, nfields, .. })) = self.m.find(c).map(|c| (c.ty, c.kind.clone())) else { continue };
            let (mut names, mut t) = (Vec::new(), ty);
            while let E::Pi(n, _, _, b) = self.m.st_ref().get(t) {
                names.push(n);
                t = b;
            }
            let fields = names.into_iter().skip(nparams as usize).take(nfields as usize).collect::<Vec<_>>();
            let names = fields.into_iter().map(|n| {
                let n = self.unused_name(n, &used);
                used.push(n);
                n
            }).collect();
            out.push((true, names));
        }
        out
    }

    // Unfolding.

    /// `unfoldMany`: the result when it changes `e`.
    pub(super) fn unfold_many(&mut self, set: &RuleSet, e: Expr) -> R<Option<SRes>> {
        let mut ctx = SimpCtx::new(Vec::new(), SimpCfg::neutral());
        ctx.set_tool(ToolStep::Unfold(set.unfold.clone()));
        let r = self.simp_main(&mut ctx, e)?;
        Ok((!self.m.st_ref().expr_eqv(r.expr, e)).then_some(r))
    }

    pub(super) fn apply_simp_to_target_pub(&mut self, g: u32, t: Expr, r: SRes) -> R<Option<u32>> {
        self.enter_goal(g);
        self.apply_simp_to_target(&mut SimpCtx::default(), g, t, r)
    }

    /// `applySimpResultToLocalDecl` that does not close the goal.
    pub(super) fn apply_simp_to_hyp(&mut self, g: u32, x: u32, r: SRes) -> R<u32> {
        let how = How { what: "unfold", error_if_unchanged: false, close_from_hyp: false, nondep_props: false };
        let mut r = Some(r);
        let next = self.transform_hyp(&how, g, x, &mut |_, _, e| Ok(r.take().unwrap_or_else(|| SRes::same(e))))?;
        next.map_or_else(|| err("aesop: internal error: a hypothesis closed the goal"), Ok)
    }
}
