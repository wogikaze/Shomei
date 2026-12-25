//! `split` on an `if` (Lean's `Elab/Tactic/Split.lean` and `Meta/Tactic/SplitIf.lean`): cases on
//! the condition of the first `if` in the target or a hypothesis, each case's `if`s on that
//! condition reduced by `if_pos`/`if_neg`/`dif_pos`/`dif_neg`.
use super::Elab;
use super::lean_meta::traces::Part as TracePart;
use crate::meta::trace::Class as TraceClass;
use super::location::Location;
use super::simp::{SRes, SimpCfg, SimpCtx, Step, UnfoldPre};
use super::split_match::SplitMatchError;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{Ex, HintSuggestion, R, err, msg_data::MsgData};
use crate::name::Name;
use crate::syntax::Syntax;

/// The first splittable application in `e`.
pub(super) enum Split {
    If { app: Expr, cond: Expr, inst: Expr },
    /// A matcher application.
    Match(Expr),
}

impl<C: Core> Elab<C> {
    /// `byCasesDec`'s goal tags: the goal's tag with `isTrue` and with `isFalse` appended before macro scopes.
    pub(super) fn by_cases_dec_tags(&mut self, g: u32) -> (Name, Name) {
        let tag = self.m.mdecl(g).user_name;
        let is_true = self.m.n("isTrue");
        let is_false = self.m.n("isFalse");
        let names = &mut self.m.st().names;
        (super::hygiene::append_tag(names, tag, is_true), super::hygiene::append_tag(names, tag, is_false))
    }

    /// Lean's `evalSplit`: split the target, a hypothesis, or the first available location.
    pub(super) fn tac_split(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        self.enter_goal(g);
        let loc = stx.arg(2);
        if stx.arg(1).nargs() > 0 {
            let term = stx.arg(1).arg(0);
            return self.with_ref(&term, |el| el.unsupported_split_term(stx, &term, loc.nargs() != 0));
        }
        let new_goals = match self.expand_location(&loc) {
            Location::Targets(hyps, target) if hyps.len() > 1 || target && !hyps.is_empty() => {
                let goal = if target { "the goal and " } else { "" };
                let plural = if hyps.len() == 1 { "hypothesis " } else { "hypotheses " };
                let names = MsgData::and_list(hyps.into_iter().map(|h| crate::md!["`", MsgData::Syntax(h), "`"]).collect());
                let msg = crate::md![
                    "Tactic `split` failed: Specifying multiple targets (", goal, plural, names, ") is not supported",
                    MsgData::Hint("Specify a single target to split, or use `split at *` to split the first target that can be automatically split".into()),
                ];
                return self.with_ref(&loc, |el| el.throw_msg(msg));
            }
            Location::Targets(_, true) => match self.split_target(g)? {
                Some(gs) => gs,
                None => {
                    let target = self.goal_type(g);
                    let cases_hint = self.split_cases_hint(target);
                    return self.throw_tactic_ex("split", g, crate::md![
                        "Could not split an `if` or `match` expression in the goal",
                        cases_hint, self.split_trace_hint(),
                    ]);
                }
            },
            Location::Targets(hyps, false) => {
                let x = self.location_fvar(&hyps[0])?;
                match self.split_local(g, x)? {
                    Some(gs) => gs,
                    None => {
                        let ty = self.m.fdecl(x).ty;
                        let e = self.m.st().fvar(x);
                        let cases_hint = self.split_cases_hint(ty);
                        return self.throw_tactic_ex("split", g, crate::md![
                            "Could not split an `if` or `match` expression in the type", MsgData::InlineExpr(ty),
                            "of `", e, "`", cases_hint, self.split_trace_hint(),
                        ]);
                    }
                }
            }
            Location::Wildcard => {
                let hyps = self.nondep_prop_hyps(g)?;
                for &x in &hyps {
                    if let Some(gs) = self.split_local(g, x)? {
                        goals.splice(0..1, gs);
                        return Ok(());
                    }
                }
                match self.split_target(g)? {
                    Some(gs) => gs,
                    None => return self.could_not_split_wildcard(g, &hyps),
                }
            }
        };
        goals.splice(0..1, new_goals);
        Ok(())
    }

    fn unsupported_split_term(&mut self, stx: &Syntax, term: &Syntax, at_location: bool) -> R<()> {
        let mut message = crate::meta::ErrMsg::from("Tactic `split` failed: Specifying a term to split is not supported yet");
        message.set_ref(term);
        if !at_location
            && let Some(n) = term.ident_name()
            && self.m.st_ref().names.last_str(n).is_some()
            && let Some((e, _)) = self.resolve_local(n)
        {
            let hint = crate::md!["To apply `split` at the hypothesis `", e, "`, use `split at ", e, "`:"];
            let terms = Syntax::node(self.k.null, vec![Syntax::ident(n)]);
            let hyp = Syntax::node(self.m.n("Lean.Parser.Tactic.locationHyp"), vec![terms]);
            let loc = Syntax::node(self.m.n("Lean.Parser.Tactic.location"), vec![Syntax::atom("at"), hyp]);
            let replacement = Syntax::node(stx.kind(), vec![
                Syntax::atom("split"), Syntax::node(self.k.null, vec![]), Syntax::node(self.k.null, vec![loc]),
            ]);
            let suggestion = HintSuggestion::syntax(self.m.n("tactic"), replacement);
            message = self.with_message_hint(message, stx.clone(), hint, vec![suggestion]);
        }
        Err(Ex::error(message))
    }

    fn split_trace_hint(&self) -> MsgData {
        if self.m.opts().trace_meta.enabled(TraceClass::SplitFailure) {
            "".into()
        } else {
            MsgData::Hint("Use `set_option trace.split.failure true` to display additional diagnostic information".into())
        }
    }

    fn split_cases_hint(&mut self, ty: Expr) -> MsgData {
        let Some(head) = self.m.st_ref().const_name(self.m.st_ref().app_fn(ty)) else { return "".into() };
        let kind = if head == self.m.n("And") {
            "conjunction"
        } else if head == self.m.n("Prod") {
            "pair"
        } else if self.m.info().structures.get(&head).is_some_and(|info| !info.fields_is_empty()) {
            "structure"
        } else {
            return "".into();
        };
        MsgData::Hint(format!("If you meant to destruct this {kind}, use the `cases` tactic instead"))
    }

    fn could_not_split_wildcard(&mut self, g: u32, hyps: &[u32]) -> R<()> {
        let msg = if hyps.is_empty() {
            MsgData::from("Could not split the goal, and no hypotheses that could be automatically split were found")
        } else {
            let mut parts = vec![MsgData::from("Could not split the goal or any of the following hypotheses: ")];
            for (i, &x) in hyps.iter().enumerate() {
                if i != 0 {
                    parts.push(", ".into());
                }
                parts.push(crate::md!["`", self.m.st().fvar(x), "`"]);
            }
            MsgData::Compose(parts)
        };
        self.throw_tactic_ex("split", g, crate::md![msg, MsgData::note(
            "`split at *` does not attempt to split at non-propositional hypotheses or those on which other hypotheses depend. It may still be possible to manually split a hypothesis using `split at`"
        ), self.split_trace_hint()])
    }

    /// Lean's `splitTarget?`: when a match cannot be generalized in the target,
    /// try the remaining candidates in the same traversal order.
    pub(super) fn split_target(&mut self, g: u32) -> R<Option<Goals>> {
        self.split_target_with(g, false)
    }

    pub(super) fn split_target_with(&mut self, g: u32, use_new_semantics: bool) -> R<Option<Goals>> {
        self.commit_split(|el| el.split_target_core(g, use_new_semantics))
    }

    fn split_target_core(&mut self, g: u32, use_new_semantics: bool) -> R<Option<Goals>> {
        let target = self.goal_type(g);
        let mut excluded = Vec::new();
        while let Some(candidate) = self.find_split_kind(target, true, &excluded)? {
            match candidate {
                Split::If { .. } => return self.split_if_at(g, None, use_new_semantics),
                Split::Match(m) => {
                    let saved = self.save_elab();
                    match self.split_match_core(g, m) {
                        Ok(goals) => return Ok(Some(goals)),
                        Err(SplitMatchError::Elaboration(ex)) if ex.is_runtime() => return Err(ex),
                        Err(ex) => {
                            self.restore_elab(&saved);
                            self.goal_type(g);
                            if self.m.opts().trace_meta.enabled(TraceClass::SplitFailure) {
                                match &ex {
                                    SplitMatchError::DiscrGeneralization => {
                                        let ex = Ex::error(self.msg(Self::split_discr_error(m)));
                                        self.capture_trace("split.failure", &[TracePart::Exception(&ex)])?;
                                    }
                                    SplitMatchError::Elaboration(ex) => self.capture_trace("split.failure", &[
                                        TracePart::Text("`split` tactic failed at"), TracePart::Indent(m),
                                        TracePart::Text("\n"), TracePart::Exception(ex),
                                    ])?,
                                }
                            }
                            excluded.push(m);
                        }
                    }
                }
            }
        }
        if self.m.opts().trace_meta.enabled(TraceClass::SplitDebug) {
            self.capture_trace("split.debug", &[TracePart::Text("did not find term to split\n"), TracePart::Goal(g)])?;
        }
        Ok(None)
    }

    /// Lean's `splitIfTarget?`.
    pub(super) fn split_if_target(&mut self, g: u32, use_new_semantics: bool) -> R<Option<Goals>> {
        self.commit_split(|el| el.split_if_at(g, None, use_new_semantics))
    }

    fn split_if_at(&mut self, g: u32, hyp: Option<u32>, use_new_semantics: bool) -> R<Option<Goals>> {
        let target = self.goal_type(g);
        let ty = hyp.map_or(target, |x| self.m.fdecl(x).ty);
        let Some(Split::If { cond, inst, .. }) = self.find_split_kind(ty, false, &[])? else {
            if self.m.opts().trace_meta.enabled(TraceClass::SplitIf) {
                self.capture_trace("Meta.Tactic.splitIf", &[TracePart::Text("could not find if to split:"), TracePart::Indent(ty)])?;
            }
            return Ok(None);
        };
        let h = self.m.n("h");
        let h = self.inaccessible(h);
        let tags = self.by_cases_dec_tags(g);
        if self.m.opts().trace_meta.enabled(TraceClass::SplitIf) {
            self.capture_trace("Meta.Tactic.splitIf", &[TracePart::Text("splitting on "), TracePart::Expr(inst)])?;
        }
        let target = self.goal_type(g);
        let u = self.m.get_level(target)?;
        let (gp, gn) = self.by_cases_dec(g, cond, inst, u, h, tags)?;
        let new_gp = self.simp_if_goal(gp, hyp, false, use_new_semantics)?;
        let new_gn = self.simp_if_goal(gn, hyp, false, use_new_semantics)?;
        if new_gp == gp && new_gn == gn {
            if self.m.opts().trace_meta.enabled(TraceClass::SplitFailure) {
                self.capture_trace("split.failure", &[
                    TracePart::Text("`split` tactic failed to simplify target using new hypotheses Goals:\n"),
                    TracePart::Goal(gp), TracePart::Text("\n"), TracePart::Goal(gn),
                ])?;
            }
            return Ok(None);
        }
        Ok(Some(vec![new_gp, new_gn]))
    }

    /// Lean's `splitLocalDecl?`: after failed discriminant generalization, an asserted copy keeps
    /// the selected hypothesis available to the goal and its dependent hypotheses.
    pub(super) fn split_local(&mut self, g: u32, x: u32) -> R<Option<Goals>> {
        self.commit_split(|el| el.split_local_core(g, x))
    }

    fn split_local_core(&mut self, g: u32, x: u32) -> R<Option<Goals>> {
        let target = self.goal_type(g);
        let ty = self.m.fdecl(x).ty;
        match self.find_split(ty)? {
            None => Ok(None),
            Some(Split::If { .. }) => self.split_if_at(g, Some(x), false),
            Some(Split::Match(m)) => {
                let saved = self.save_elab();
                let (xs, reverted) = self.revert(g, &[x], false)?;
                let (goals, count) = match self.split_match_core(reverted, m) {
                    Ok(goals) => (goals, xs.len()),
                    Err(SplitMatchError::Elaboration(ex)) => return Err(ex),
                    Err(SplitMatchError::DiscrGeneralization) => {
                        self.restore_elab(&saved);
                        self.goal_type(g);
                        let needs_copy = self.m.fdecl(x).val.is_some()
                            || self.expr_depends_on(target, x)
                            || self.collect_forward_deps(&[x], false).len() > 1;
                        if !needs_copy {
                            return self.throw_msg(Self::split_discr_error(m));
                        }
                        let name = self.m.local_name(self.m.lctx(), x);
                        let e = self.m.st().fvar(x);
                        let copied = self.assert_hyp(g, name, ty, e)?;
                        (self.split_match(copied, m)?, 1)
                    }
                };
                goals.into_iter().map(|sg| self.intro_n(sg, count, &[], false, true).map(|(_, g)| g))
                    .collect::<R<Goals>>().map(Some)
            }
        }
    }

    /// Lean's `commitWhenSome?`, which leaves a declined split's metavariables and environment where they were.
    fn commit_split(&mut self, run: impl FnOnce(&mut Self) -> R<Option<Goals>>) -> R<Option<Goals>> {
        let saved = self.save_elab();
        let result = run(self);
        match &result {
            Ok(Some(_)) => {}
            Err(ex) if ex.is_runtime() => {}
            Ok(None) | Err(_) => self.restore_elab(&saved),
        }
        result
    }

    /// Lean's `findSplit?` prefers a split inside the condition of a candidate conditional.
    pub(super) fn find_split(&mut self, e: Expr) -> R<Option<Split>> {
        self.find_split_kind(e, true, &[])
    }

    fn find_split_kind(&mut self, e: Expr, matchers: bool, excluded: &[Expr]) -> R<Option<Split>> {
        let e = self.m.instantiate_mvars(e);
        let Some(candidate) = self.split_candidate(e, matchers, excluded, &mut Default::default())? else {
            return Ok(None);
        };
        if self.m.opts().trace_meta.enabled(TraceClass::SplitDebug) {
            let e = match candidate { Split::If { app, .. } | Split::Match(app) => app };
            self.capture_trace("split.debug", &[TracePart::Text("candidate:"), TracePart::Indent(e)])?;
        }
        Ok(match candidate {
            Split::If { cond, .. } => self.find_split_kind(cond, matchers, excluded)?.or(Some(candidate)),
            Split::Match(_) => Some(candidate),
        })
    }

    fn split_candidate(&mut self, e: Expr, matchers: bool, excluded: &[Expr], seen: &mut rustc_hash::FxHashSet<Expr>) -> R<Option<Split>> {
        if !seen.insert(e) {
            return Ok(None);
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if let Some(c) = self.m.st_ref().const_name(f) {
            if (c == self.m.k().ite || c == self.m.k().dite) && args.len() >= 5 && self.m.st_ref().ex.lbr(args[1]) == 0 {
                let (cond, inst) = (args[1], args[2]);
                let app = if args.len() == 5 { e } else { self.m.st().apps(f, &args[..5]) };
                return Ok(Some(Split::If { app, cond, inst }));
            }
            if matchers && let Some(mi) = self.m.info().matchers.get(&c) {
                let start = mi.num_params as usize + 1;
                let end = start + mi.num_discrs as usize;
                let arity = end + mi.alt_num_params.len();
                if args.len() >= arity && args[start..end].iter().all(|&d| self.m.st_ref().ex.lbr(d) == 0) {
                    let app = self.m.st().apps(f, &args[..arity]);
                    if !excluded.iter().any(|&other| self.alpha_eq(app, other)) {
                        return Ok(Some(Split::Match(app)));
                    }
                }
            }
        }
        if self.m.st_ref().ex.lbr(e) == 0 && self.m.is_proof(e)? {
            return Ok(None);
        }
        let mut visit = |me: &mut Self, x| me.split_candidate(x, matchers, excluded, seen);
        match self.m.st_ref().get(e) {
            E::App(..) => {
                // FindSplitImpl.visitApp? searches explicit, non-proof arguments before the head.
                let info = if self.m.st_ref().ex.lbr(f) == 0 { Some(self.m.fun_info(f, args.len())?) } else { None };
                for (i, arg) in args.into_iter().enumerate() {
                    if info.as_ref().and_then(|ps| ps.get(i)).is_some_and(|p| !p.bi.is_explicit() || p.is_prop) {
                        continue;
                    }
                    if let Some(found) = visit(self, arg)? {
                        return Ok(Some(found));
                    }
                }
                visit(self, f)
            }
            E::Pi(_, _, t, b) | E::Let(_, _, t, b, _) => match visit(self, t)? {
                Some(found) => Ok(Some(found)),
                None => visit(self, b),
            },
            E::Lam(_, _, _, b) | E::Proj(_, _, b) | E::MData(_, b) => visit(self, b),
            _ => Ok(None),
        }
    }

    /// Simplify the selected conditional using the hypotheses present before entering the target.
    pub(super) fn simp_if_goal(&mut self, g: u32, hyp: Option<u32>, use_decide: bool, use_new_semantics: bool) -> R<u32> {
        self.goal_type(g);
        let cfg = SimpCfg { dsimp: false, fail_if_unchanged: false, let_to_have: true, ..SimpCfg::neutral() };
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.may_close_goal = false;
        ctx.split_disch = Some((self.m.ctx_fvars(self.m.lctx()), false));
        if use_new_semantics || !self.m.opts().backward_split {
            ctx.unfold_pre = Some(UnfoldPre::Conditionals { use_decide });
        } else {
            ctx.split_disch_discharges = true;
            for c in ["ite_eq_left", "ite_eq_right", "dite_eq_left", "dite_eq_right"] {
                let c = self.m.n(c);
                self.add_local_thm_pub(&mut ctx, c)?;
            }
        }
        let next = if let Some(x) = hyp {
            self.simp_hyp_open(&mut ctx, g, x)?
        } else {
            self.simp_target(&mut ctx, g)?
        };
        Ok(next.expect("simpIf keeps its goal open"))
    }

    /// Lean's SplitIf.reduceIte' and reduceDIte'. If the truth value is unknown, recurse
    /// only into the condition. The branches of a dependent conditional are transported.
    pub(super) fn split_conditional_pre(&mut self, ctx: &mut SimpCtx, e: Expr, use_decide: bool) -> R<Step> {
        let (f, args) = self.m.st_ref().app_args(e);
        let E::Const(n, us) = self.m.st_ref().get(f) else { return Ok(Step::Continue(None)) };
        let dependent = n == self.m.k().dite;
        if !dependent && n != self.m.k().ite { return Ok(Step::Continue(None)); }
        let [alpha, cond, inst, yes, no] = args[..] else { return Ok(Step::Continue(None)) };
        // Lean's `simprocCore` records the simproc it applied, whatever it returns: `recordSimpUses` makes its
        // module, `Lean.Meta.Tactic.SplitIf`, a dependency when the private declaration is in the environment.
        let simproc = self.split_if_simproc(if dependent { "reduceDIte'" } else { "reduceIte'" });
        self.record_simp_theorem(ctx, super::simp_stats::Origin::Decl { name: simproc, post: false, inv: false });
        let u = self.m.st_ref().lv.list_get(us)[0];
        let neg = self.mk_const_app("Not", &[], &[cond]);
        for (prop, branch, lemma) in [
            (cond, yes, if dependent { "dite_eq_left" } else { "ite_eq_left" }),
            (neg, no, if dependent { "dite_eq_right" } else { "ite_eq_right" }),
        ] {
            if let Some(h) = self.discharge_split_cond(ctx, prop, use_decide)? {
                let expr = if dependent { self.m.st().beta(branch, &[h]) } else { branch };
                let proof = self.mk_const_app(lemma, &[u], &[cond, inst, h, alpha, yes, no]);
                return Ok(Step::Done(SRes::new(expr, Some(proof))));
            }
        }
        let r = self.simp(ctx, cond)?;
        let new_cond = r.expr;
        if new_cond == cond { return Ok(Step::Done(SRes::same(e))); }
        let dec = self.mk_const_app("Decidable", &[], &[new_cond]);
        let Some(new_inst) = self.m.synth_instance(dec)? else { return Ok(Step::Done(SRes::same(e))) };
        let h = self.get_proof(r)?;
        let (lemma, new_yes, new_no) = if dependent {
            let new_neg = self.mk_const_app("Not", &[], &[new_cond]);
            let mut transport = |branch, domain, cast| {
                let name = match self.m.st_ref().get(branch) {
                    E::Lam(name, ..) => name,
                    _ => { let h = self.m.n("h"); self.inaccessible(h) }
                };
                let b = self.m.st().bvar(0);
                let arg = self.mk_const_app(cast, &[], &[cond, new_cond, h, b]);
                let body = self.m.st().beta(branch, &[arg]);
                self.m.st().lam(name, crate::expr::BI::Default, domain, body)
            };
            ("dite_cond_congr", transport(yes, new_cond, "Eq.mpr_prop"), transport(no, new_neg, "Eq.mpr_not"))
        } else {
            ("ite_cond_congr", yes, no)
        };
        let expr = self.m.st().apps(f, &[alpha, new_cond, new_inst, new_yes, new_no]);
        let proof = self.mk_const_app(lemma, &[u], &[alpha, cond, new_cond, inst, new_inst, yes, no, h]);
        Ok(Step::Done(SRes::new(expr, Some(proof))))
    }

    /// `SplitIf`'s private simproc `name`: `_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.SplitIf.<name>`.
    fn split_if_simproc(&mut self, name: &str) -> crate::name::Name {
        let names = &mut self.m.st().names;
        let module = names.of("_private.Lean.Meta.Tactic.SplitIf");
        let private = names.num(module, 0);
        let decl = names.str(private, "Lean");
        let decl = names.str(decl, "Meta");
        let decl = names.str(decl, "SplitIf");
        names.str(decl, name)
    }

    fn discharge_split_cond(&mut self, ctx: &mut SimpCtx, prop: Expr, use_decide: bool) -> R<Option<Expr>> {
        let prop = self.m.instantiate_mvars(prop);
        if use_decide && !self.m.st_ref().has_fvar(prop) && !self.m.st_ref().has_mvar(prop) {
            let dec = self.mk_const_app("Decidable", &[], &[prop]);
            let Some(inst) = self.m.synth_instance(dec)? else { return err("failed to synthesize Decidable instance") };
            let d = self.mk_const_app("Decidable.decide", &[], &[prop, inst]);
            let value = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(d))?;
            let tr = self.mk_const_app("Bool.true", &[], &[]);
            if value == tr {
                let rfl = self.mk_eq_refl(tr)?;
                return Ok(Some(self.mk_const_app("of_decide_eq_true", &[], &[prop, inst, rfl])));
            }
        }
        self.discharge_proof(ctx, prop)
    }
}
