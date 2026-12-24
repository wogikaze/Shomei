//! More small tactics: Lean's `simp!` and its kin, `norm_cast0`; Batteries' `case … : t` and the conv tactic `equals`; of
//! Mathlib `mod_cases`, `whnf`, `eta_reduce`, `eta_expand`, `refold_let`, `arith_mult`, the simprocs `field`.
use super::Elab;
use super::Postpone;
use super::stx_tmpl::Bind;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::kabstract::Occurrences;
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::{Node, Syntax};
use num_traits::ToPrimitive;

/// What `arith_mult` runs: `aesop (config := { … }) (rule_sets := [$set])`.
const ARITH_MULT: &str = r#"(Aesop.Frontend.Parser.aesopTactic "aesop" (null
  (Aesop.Frontend.Parser.«tactic_clause(Config:=_)» "(" "config" ":=" (Lean.Parser.Term.structInst "{" (null) (Lean.Parser.Term.structInstFields (null
    (Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal `destructProductsTransparency (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) (Lean.Parser.Term.dotIdent "." `reducible)))) ","
    (Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal `applyHypsTransparency (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) (Lean.Parser.Term.dotIdent "." `default)))) ","
    (Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal `introsTransparency? (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) (Lean.Parser.Term.app `some (null (Lean.Parser.Term.dotIdent "." `reducible)))))) ","
    (Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal `enableSimp (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) `false)))))
    (Lean.Parser.Term.optEllipsis (null)) (null) "}") ")")
  (Aesop.Frontend.Parser.«tactic_clause(Rule_sets:=[_])» "(" "rule_sets" ":=" "[" (null (Aesop.Frontend.Parser.ruleSetSpec (null) $set)) "]" ")")))"#;

impl<C: Core> Elab<C> {
    /// `simp!`, `simp_all!` and `dsimp!` (`declare_simp_like_tactic`): the tactic `kind` with `autoUnfold := true`.
    pub(super) fn tac_auto_unfold(&mut self, stx: &Syntax, kind: &str, token: &str, goals: &mut Goals) -> R<()> {
        let field = Syntax::ident(self.m.n("autoUnfold"));
        let item = self.stx(r#"(Lean.Parser.Tactic.configItem (Lean.Parser.Tactic.posConfigItem "+" $field))"#, &[("field", Bind::One(field))]);
        let config = stx.arg(1);
        let mut items = config.arg(0).args().to_vec();
        items.push(item);
        let config = Syntax::node(config.kind(), vec![Syntax::node(self.k.null, items)]);
        let mut args = stx.args().to_vec();
        args[0] = Syntax::atom(token);
        args[1] = config;
        let kind = self.m.n(kind);
        self.eval_tactic(&Syntax::node(kind, args), goals)
    }

    /// `ArithmeticFunction.arith_mult`.
    pub(super) fn tac_arith_mult(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if stx.arg(1).nargs() > 0 {
            return Err(super::lean_meta::unsupported("clauses of `arith_mult`"));
        }
        let set = Syntax::ident(self.m.n("IsMultiplicative"));
        let stx = self.stx(ARITH_MULT, &[("set", Bind::One(set))]);
        self.eval_tactic(&stx, goals)
    }

    /// `norm_cast0 cfg loc?`.
    pub(super) fn tac_norm_cast0(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.norm_cast_with(stx, false, goals)
    }

    /// `mod_cases h : e % n`.
    pub(super) fn tac_mod_cases(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let count = match self.syntax_nat_lit(&stx.arg(4)) {
            Some(n) => match n.to_u64() {
                Some(0) | None => return err("mod_cases: a positive numeral expected"),
                Some(n) => n,
            },
            None => return err("mod_cases: a numeral expected"),
        };
        let h = stx.arg(1);
        // `(atomic(binderIdent ":"))?`.
        let name = h.args().iter().find_map(|a| if a.is_ident() { a.ident_name() } else { a.args().iter().find_map(|a| a.ident_name()) });
        let name = name.unwrap_or_else(|| self.m.n("H"));
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let e = self.elab_tactic_term(&stx.arg(2), None, Postpone::No)?;
        let ty = self.m.infer(e)?;
        let ty = self.m.whnf_r(ty)?;
        let space = match self.m.st_ref().const_name(ty).map(|c| self.m.st_ref().names.display(c)).as_deref() {
            Some("Int") => "Mathlib.Tactic.ModCases.IntMod",
            Some("Nat") => "Mathlib.Tactic.ModCases.NatMod",
            _ => return err("mod_cases only works with Int and Nat"),
        };
        let p = self.goal_type(g);
        let u = self.m.get_level(p)?;
        let n = self.m.st().nat_lit(count);
        // From the last case to the first: the goals in order, then the proofs around each other.
        let mut cases = Vec::new();
        for b in 0..count {
            let b = self.m.st().nat_lit(b);
            let step = self.mk_const_app(&format!("{space}.onModCases_succ"), &[u], &[p, n, e, b]);
            let ty = self.m.infer(step)?;
            let E::Pi(_, _, case, _) = self.m.st_ref().get(ty) else { return err("mod_cases: a function type expected") };
            let case = self.m.new_mvar(case, MKind::Natural);
            cases.push((step, case));
        }
        let mut proof = self.mk_const_app(&format!("{space}.onModCases_stop"), &[u], &[p, n, e]);
        for &(step, case) in cases.iter().rev() {
            proof = self.m.st().apps(step, &[case, proof]);
        }
        let mut new = Vec::new();
        for (_, case) in cases {
            let case = self.mvar_id(case);
            new.push(self.intro_n(case, 1, &[name], false, false)?.1);
        }
        let positive = self.refl_bool(true);
        let proof = self.mk_const_app(&format!("{space}.onModCases_start"), &[u], &[p, e, n, positive, proof]);
        self.m.assign(g, proof);
        goals.splice(0..1, new);
        Ok(())
    }

    /// `runDefEqTactic` with the conversion `f`.
    fn def_eq_tactic(&mut self, loc: &Syntax, what: &'static str, check: bool, goals: &mut Goals, f: impl Fn(&mut Self, Option<u32>, Expr) -> R<Expr>) -> R<()> {
        let loc = self.expand_location(loc);
        self.with_location(
            &loc,
            goals,
            |me, x, goals| {
                let g = goals[0];
                let ty = match x {
                    Some(x) => me.m.fdecl(x).ty,
                    None => me.goal_type(g),
                };
                let ty = me.m.instantiate_mvars(ty);
                let new = f(me, x, ty)?;
                if check && !me.m.is_def_eq(new, ty)? {
                    return err(format!("{what}: the result is not the same by definition"));
                }
                goals[0] = match x {
                    Some(_) if new == ty => g,
                    Some(x) => me.change_local_decl(g, x, new)?,
                    None => me.replace_target_def_eq(g, new)?,
                };
                Ok(())
            },
            |_, _| err(format!("{what} failed")),
        )
    }

    /// Mathlib's `whnf`, `eta_reduce`, `eta_expand` and `refold_let`.
    pub(super) fn tac_def_eq(&mut self, stx: &Syntax, which: &'static str, goals: &mut Goals) -> R<()> {
        match which {
            "whnf" => self.def_eq_tactic(&stx.arg(1), which, false, goals, |me, _, e| me.m.whnf(e)),
            "eta_reduce" => self.def_eq_tactic(&stx.arg(1), which, true, goals, |me, _, e| Ok(me.eta_reduce_all(e))),
            "eta_expand" => self.def_eq_tactic(&stx.arg(1), which, true, goals, |me, _, e| me.eta_expand_all(e)),
            _ => {
                let g = self.main_goal(goals)?;
                self.enter_goal(g);
                let xs = stx.arg(1).args().iter().map(|h| self.location_fvar(h)).collect::<R<Vec<u32>>>()?;
                self.def_eq_tactic(&stx.arg(2), which, true, goals, |me, at, e| me.refold_locals(&xs, at, e))
            }
        }
    }

    /// The same for a conversion's left side.
    pub(super) fn conv_def_eq(&mut self, stx: &Syntax, which: &str, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (lhs, _) = self.conv_sides(g)?;
        let lhs = self.m.instantiate_mvars(lhs);
        let new = match which {
            "eta_reduce" => self.eta_reduce_all(lhs),
            "eta_expand" => self.eta_expand_all(lhs)?,
            _ => {
                let xs = stx.arg(1).args().iter().map(|h| self.location_fvar(h)).collect::<R<Vec<u32>>>()?;
                self.refold_locals(&xs, None, lhs)?
            }
        };
        self.conv_change_lhs(new, goals)
    }

    /// `refoldFVars`: the values of `xs` in `e` replaced by the locals.
    fn refold_locals(&mut self, xs: &[u32], at: Option<u32>, e: Expr) -> R<Expr> {
        let order = self.m.ctx_fvars(self.m.lctx());
        let place = |x: u32| order.iter().position(|&y| y == x);
        let mut e = e;
        for &x in xs {
            if at.is_some_and(|at| place(x) >= place(at)) {
                continue;
            }
            let Some(v) = self.m.fdecl(x).val else { return err("refold_let: the local variable has no value to refold") };
            let body = self.m.kabstract(e, v, &Occurrences::All)?;
            let x = self.m.st().fvar(x);
            e = self.m.st().instantiate1(body, x);
        }
        Ok(e)
    }

    /// `etaExpandAll`.
    fn eta_expand_all(&mut self, e: Expr) -> R<Expr> {
        if matches!(self.m.st_ref().get(e), E::Lam(..)) {
            return self.eta_expand_parts(e);
        }
        let ty = self.m.infer(e)?;
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(ty)?;
            let e = self.m.st().apps(e, &xs);
            let e = self.eta_expand_parts(e)?;
            self.m.mk_lambda(&xs, e)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `etaExpandAll.expandSubterms`.
    fn eta_expand_parts(&mut self, e: Expr) -> R<Expr> {
        let node = self.m.st_ref().get(e);
        match node {
            E::Pi(n, bi, t, b) | E::Lam(n, bi, t, b) => {
                let t2 = self.eta_expand_all(t)?;
                let b = self.eta_expand_under(n, bi, t, None, b)?;
                Ok(match node {
                    E::Pi(..) => self.m.st().pi(n, bi, t2, b),
                    _ => self.m.st().lam(n, bi, t2, b),
                })
            }
            E::Let(n, t, v, b, nondep) => {
                let (t2, v2) = (self.eta_expand_all(t)?, self.eta_expand_all(v)?);
                let b = self.eta_expand_under(n, crate::expr::BI::Default, t, Some((v, nondep)), b)?;
                Ok(self.m.st().mk(E::Let(n, t2, v2, b, nondep)))
            }
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                if super::instances::eta_expanded_strict(self.m.st_ref(), f).is_some() {
                    let e = self.m.st().beta(f, &args);
                    return self.eta_expand_parts(e);
                }
                let f = self.eta_expand_parts(f)?;
                let args = args.iter().map(|&a| self.eta_expand_all(a)).collect::<R<Vec<_>>>()?;
                Ok(self.m.st().apps(f, &args))
            }
            E::MData(d, b) => {
                let b = self.eta_expand_all(b)?;
                Ok(self.m.st().mk(E::MData(d, b)))
            }
            E::Proj(s, i, b) => {
                let b = self.eta_expand_all(b)?;
                Ok(self.m.st().mk(E::Proj(s, i, b)))
            }
            _ => Ok(e),
        }
    }

    fn eta_expand_under(&mut self, n: Name, bi: crate::expr::BI, t: Expr, value: Option<(Expr, bool)>, b: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let x = self.m.push_local(n, t, value.map(|v| v.0), bi, value.is_some_and(|v| v.1));
        let id = self.m.fvar_id(x);
        let b = self.m.st().instantiate1(b, x);
        let r = self.eta_expand_all(b);
        self.m.set_lctx(saved);
        let r = r?;
        Ok(self.m.st().abstract_fvars(r, &[id]))
    }

    /// Batteries' `conv` tactic `equals t => tac`.
    pub(super) fn conv_equals(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (_, rhs) = self.conv_sides(g)?;
        let ty = self.m.infer(rhs)?;
        let e = self.with_synthesize(|me| me.elab_term_ensuring(&stx.arg(1), ty))?;
        if !self.m.is_def_eq(rhs, e)? {
            return err("failed to resolve the right side of the conversion");
        }
        let tactic = self.stx(
            r#"(Lean.Parser.Tactic.Conv.nestedTactic "tactic" "=>" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Lean.cdot (Lean.cdotTk (patternIgnore (token.«· » "·"))) $tac)))))"#,
            &[("tac", Bind::One(stx.arg(3)))],
        );
        self.eval_conv(&tactic, goals)
    }

    /// Batteries' `case tag hs* : t => tac` (and `| …`, `:= e`, and without a body), or `case'`.
    pub(super) fn tac_case_patt(&mut self, stx: &Syntax, close: bool, goals: &mut Goals) -> R<()> {
        let mut body = stx.arg(2);
        while matches!(self.last_kind(&body).as_str(), "null" | "casePattBody") && body.nargs() > 0 {
            body = body.arg(0);
        }
        let hole = self.stx(r#"(Lean.Parser.Term.syntheticHole "?" (Lean.Parser.Term.hole "_"))"#, &[]);
        // The hole to put the goal under, or the tactics.
        let (hole, tactic) = match self.last_kind(&body).as_str() {
            "casePattExpr" => {
                let exact = self.stx(
                    r#"(Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Lean.Parser.Tactic.exact "exact" $e))))"#,
                    &[("e", Bind::One(body.arg(1)))],
                );
                match self.last_kind(&body.arg(1)).as_str() {
                    "hole" => (Some(hole), None),
                    "syntheticHole" => (Some(body.arg(1)), None),
                    _ => (None, Some(exact)),
                }
            }
            "casePattTac" => match self.last_kind(&body.arg(1)).as_str() {
                "hole" => (Some(hole), None),
                "syntheticHole" => (Some(body.arg(1)), None),
                _ => (None, Some(body.arg(1))),
            },
            _ => (Some(hole), None),
        };
        let (mut out, mut from_patterns) = (Vec::new(), Vec::new());
        for arg in stx.arg(1).args().to_vec() {
            if arg.atom_val().is_some() {
                continue;
            }
            self.prune(goals);
            let case = arg.arg(0);
            let (tag, names) = (case.arg(0), case.arg(1));
            let pattern = (arg.arg(1).nargs() > 0).then(|| {
                let p = arg.arg(1);
                p.arg(p.nargs() - 1)
            });
            let tag = tag.arg(0).ident_name();
            let (g, new) = self.goal_of_pattern(goals, tag, pattern.as_ref(), names.args())?;
            from_patterns.extend(new);
            let mut inner = vec![g];
            match (&hole, &tactic) {
                (Some(hole), _) => {
                    self.enter_goal(g);
                    let refine = Syntax::node(self.k.tactic_refine, vec![Syntax::atom("refine"), hole.clone()]);
                    self.eval_tactic(&refine, &mut inner)?;
                    out.extend(inner);
                }
                (None, Some(tactic)) if close => {
                    if tag.is_some() {
                        self.m.set_mvar_user_name(g, Name::ANON);
                    }
                    self.with_ref(tactic, |me| me.close_using_or_admit(tactic, &mut inner, |me, gs| me.with_tactic_info(stx, stx.kind(), gs, |me, gs| me.eval_tactic(tactic, gs))))?;
                }
                (None, Some(tactic)) => {
                    let tag = self.m.mdecl(g).user_name;
                    self.eval_tactic(tactic, &mut inner)?;
                    self.prune(&mut inner);
                    if let [one] = inner[..] {
                        self.m.set_mvar_user_name(one, tag);
                    }
                    out.extend(inner);
                }
                (None, None) => return err("case: a body expected"),
            }
        }
        self.prune(goals);
        out.extend(from_patterns);
        goals.splice(0..0, out);
        Ok(())
    }

    /// `findGoalOfPatt`: the first goal under `tag` that the pattern fits, taken out of `goals`, with the goals the
    /// pattern makes.
    fn goal_of_pattern(&mut self, goals: &mut Goals, tag: Option<Name>, pattern: Option<&Syntax>, names: &[Syntax]) -> R<(u32, Goals)> {
        let mut order: Vec<u32> = goals.clone();
        if let Some(tag) = tag {
            let mut ranked = Vec::new();
            for &g in goals.iter() {
                let names = &self.m.st_ref().names;
                let name = self.m.mdecl(g).user_name;
                let rank = if name == tag {
                    0
                } else if self.name_is_suffix_of(tag, name) {
                    1
                } else if names.is_prefix_of(tag, name) {
                    2
                } else {
                    continue;
                };
                ranked.push((rank, g));
            }
            ranked.sort_by_key(|r| r.0);
            order = ranked.into_iter().map(|r| r.1).collect();
        }
        for g in order {
            let Some(pattern) = pattern else {
                goals.retain(|&h| h != g);
                return Ok((self.rename_inaccessibles(g, names)?, Vec::new()));
            };
            let mut one = vec![g];
            let tried = self.backtracking(&mut one, |me, gs| {
                let g = me.rename_inaccessibles(g, names)?;
                let ty = me.enter_goal(g);
                let copy = me.new_goal_of(g, ty);
                let copy_id = me.mvar_id(copy);
                let mut inner = vec![copy_id];
                me.without_recover(|me| me.show_from_hole(pattern, &mut inner))?;
                let Some(&found) = inner.first() else { return err("No goals to be solved") };
                me.enter_goal(g);
                let (a, b) = (me.m.mdecl(g).ty, me.m.mdecl(found).ty);
                let same = me.with_transparency(T::Reducible, |me| me.m.is_def_eq(a, b))?;
                let value = if same { me.m.st().mvar(found) } else { copy };
                me.m.assign(g, value);
                *gs = inner;
                Ok(())
            })?;
            if tried.is_ok() {
                goals.retain(|&h| h != g);
                let found = one.remove(0);
                return Ok((found, one));
            }
        }
        err("No goals with the tag unify with the term, or too many names provided for renaming inaccessible variables.")
    }

    /// `show t from ?_`, as the tactic `refine_lift` runs it.
    fn show_from_hole(&mut self, ty: &Syntax, goals: &mut Goals) -> R<()> {
        let kind = self.m.n("Lean.Parser.Tactic.show");
        let show = Syntax::of_node(Node::Node(kind, vec![Syntax::atom("show"), ty.clone()]));
        self.eval_tactic(&show, goals)
    }
}
