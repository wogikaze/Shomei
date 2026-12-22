//! Lean.Elab.Tactic.Simpa
use super::{Elab, Postpone, app::ElabSaved, info_tree::{Elaborator, Info, Tree}, simp::SimpCtx, simp_stats::SimpStats, tactic::Goals};
use crate::{core::Core, expr::E, name::Name, meta::{ErrMsg, Ex, HintSuggestion, LeanThrow, Msg, R, Transparency}, syntax::Syntax};

impl<C: Core> Elab<C> {
    pub(super) fn tac_simpa(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.prune(goals);
        let g = self.main_goal(goals)?;
        let tail = goals.split_off(1);
        let initial = self.save_elab();
        let rest = stx.arg(3);
        let reducible = stx.kind() == self.k.tactic_simpa;
        let using = if reducible {
            let clause = rest.arg(4);
            (clause.nargs() != 0).then(|| (clause.arg(0), clause.arg(1)))
        } else {
            Some((rest.arg(4), rest.arg(5)))
        };
        let args = rest.arg(3).arg(0);
        let lctx = self.m.lctx();
        self.enter_goal(g);
        let result = (|| {
            let mut ctx = self.simp_ctx(rest.arg(2).nargs() != 0, &rest.arg(0), &args, super::simp_args::SimpKind::Simp, goals)?;
            ctx.disch = self.discharger(&rest.arg(1));
            ctx.cfg.auto_unfold |= stx.arg(2).nargs() != 0;
            ctx.cfg.fail_if_unchanged = false;
            self.simpa_goal(stx, &initial, &mut ctx, g, using.as_ref(), reducible, goals)
        })();
        self.m.set_lctx(lctx);
        let stats = result?;
        if self.m.opts().simp_trace || stx.arg(1).nargs() != 0 {
            let simp = self.plain_simp(&rest, self.k.tactic_simp, "simp", Syntax::node(self.k.null, vec![]));
            let only = self.mk_simp_only(&simp.unset_trailing(), &stats.used)?;
            let replacement = self.simpa_only(stx, &only, using.as_ref().map(|(_, arg)| arg));
            self.add_tactic_suggestion(&stx.arg(0), stx, &replacement)?;
        }
        self.report_simp_diag(&stats.diag)?;
        self.prune(goals);
        goals.extend(tail);
        Ok(())
    }

    fn simpa_goal(&mut self, stx: &Syntax, initial: &ElabSaved<C>, ctx: &mut SimpCtx, g: u32, using: Option<&(Syntax, Syntax)>, reducible: bool, goals: &mut Goals) -> R<SimpStats> {
        // The nested tactic spans the keyword through `using`, and displays just the target simplification.
        let info = using.filter(|_| self.info.enabled).map(|(using_tk, _)| {
            // `simpa … using! e` runs as `simpa … using e`, whose `using` the elaborator's quotation makes: it has
            // the place of the whole tactic and none of its own.
            let using_tk = if stx.kind() == self.k.tactic_simpa_using_bang { Syntax::atom("using").quoted_at(stx.synth_info()) } else { using_tk.clone() };
            let span = Syntax::node(self.k.null, vec![stx.arg(0), using_tk]);
            let before = crate::tactic_dump::selected(&span).then(|| crate::tactic_dump::goals(self, &[g]));
            let state = super::info_tree::TacticState::capture(&mut self.m, vec![g]);
            (span, state, before)
        });
        let initial_goal = g;
        let (target, stats) = self.simp_goal(ctx, g, true, &[], SimpStats::default())?;
        let Some((_, g)) = target else {
            self.log_unnecessary_simpa(initial, initial_goal, stx, None)?;
            return Ok(SimpStats::default());
        };
        goals[0] = g;
        if let Some((span, before, dump_before)) = info {
            let step = crate::tactic_dump::step(self, &span, &[g], false);
            let info = Info::Tactic {
                elaborator: Elaborator::TacticKind(stx.kind()), stx: span,
                before, after: super::info_tree::TacticState::capture(&mut self.m, vec![g]), step,
            };
            if let Some(before) = dump_before {
                let after = crate::tactic_dump::goals(self, &[g]);
                crate::tactic_dump::record(self, &info, before, after, None);
            }
            let children = std::mem::take(&mut self.info.trees);
            self.info.trees.push(Tree::Node(info, children));
        }
        let target = self.enter_goal(g);
        let Some((_, arg)) = using else {
            let this = self.m.n("this");
            if let Some(h) = self.m.ctx_find_name(self.m.lctx(), this) {
                let (result, stats) = self.simp_goal(ctx, g, false, &[h], stats)?;
                if let Some((_, next)) = result {
                    self.assumption(next)?;
                }
                return Ok(stats);
            } else {
                self.assumption(g)?;
            }
            return Ok(stats);
        };

        let mark = self.m.num_mvars() as u32;
        let term = self.elab_tactic_term(arg, None, Postpone::Yes)?;
        if self.m.occurs_mvar(g, term) {
            let goal = self.m.st().mvar(g);
            let text = "Occurs check failed: Expression contains the goal".into();
            return Err(Ex::error(self.structured_message(text, Msg::Throw { lean: LeanThrow::SimpaOccurs, args: vec![term, goal] })));
        }
        let copy = self.new_goal_of(g, target);
        let h = self.m.n("h");
        let ty = self.m.infer(term)?;
        let noted = self.assert_hyp(self.mvar_id(copy), h, ty, term)?;
        let (xs, noted) = self.intro_n(noted, 1, &[], false, true)?;
        let (result, stats) = self.simp_goal(ctx, noted, false, &xs, stats)?;
        if let Some((simplified, next)) = result {
            let hyp = simplified.first().copied().unwrap_or(xs[0]);
            let name = self.inaccessible(h);
            let next = self.rename_goal_local(next, hyp, name)?;
            let target = self.enter_goal(next);
            let proof = self.elab(&Syntax::ident(name), Some(target))?;
            self.synthesize(Postpone::No)?;
            let actual = self.m.infer(proof)?;
            let assign = std::mem::replace(&mut self.m.cfg_mut().assign_synthetic_opaque, true);
            let compatible = if reducible {
                self.m.with_transparency(Transparency::Reducible, |m| m.is_def_eq(target, actual))
            } else { self.m.is_def_eq(target, actual) };
            self.m.cfg_mut().assign_synthetic_opaque = assign;
            if !compatible? {
                let text = "Type mismatch after simplification".into();
                let msg = Msg::Throw { lean: LeanThrow::SimpaMismatch, args: vec![term, target, actual, proof] };
                return Err(Ex::error(self.structured_message(text, msg)));
            }
            let mut pending = self.m.get_mvars(term);
            pending.retain(|&id| id >= mark);
            self.log_unassigned_and_abort(&pending)?;
            goals.insert(0, next);
            if !self.m.checked_assign(next, proof)? {
                let text = "Tactic `simpa` failed: occurs check".into();
                let msg = Msg::Throw { lean: LeanThrow::SimpaClose, args: vec![proof, self.m.st().mvar(next)] };
                return Err(Ex::error(self.structured_message(text, msg)));
            }
            goals.remove(0);
        } else if let E::FVar(h) = self.m.st_ref().get(term) {
            let lctx = self.m.mdecl(g).lctx;
            let name = self.m.local_name(lctx, h);
            if self.m.ctx_find_name(lctx, name) == Some(h) {
                self.log_unnecessary_simpa(initial, initial_goal, stx, Some(name))?;
            }
        }
        self.m.assign(g, copy);
        Ok(stats)
    }

    fn log_unnecessary_simpa(&mut self, initial: &ElabSaved<C>, g: u32, stx: &Syntax, at: Option<Name>) -> R<()> {
        // With a true default, enabled linter sets cannot change the value of this option.
        if !self.default_on_linter_enabled("linter.unnecessarySimpa")? { return Ok(()); }
        let replacement = self.simp_replacement(stx, at);
        let valid = self.with_saved_tactic_state(initial, |el| {
            let sorry = std::mem::replace(&mut el.err_to_sorry, false);
            let result = el.without_recover(|el| el.eval_tactic(&replacement, &mut vec![g]));
            el.err_to_sorry = sorry;
            result.is_ok()
        });
        let mut msg = ErrMsg::from("`simp` already closes the goal");
        if valid {
            let suggestion = HintSuggestion::syntax(self.m.n("tactic"), replacement).without_diff();
            msg = self.with_message_hint(msg, stx.clone(), "Use `simp` instead of `simpa`:".into(), vec![suggestion]);
        }
        let option = self.m.n("linter.unnecessarySimpa");
        self.log_lint(option, stx, msg)
    }

    fn simp_replacement(&mut self, stx: &Syntax, at: Option<Name>) -> Syntax {
        let rest = stx.arg(3);
        let null = self.k.null;
        let location = at.map(|n| {
            let names = Syntax::node(null, vec![Syntax::ident(n)]);
            let hyp = Syntax::node(self.m.n("Lean.Parser.Tactic.locationHyp"), vec![names]);
            Syntax::node(self.m.n("Lean.Parser.Tactic.location"), vec![Syntax::atom("at"), hyp])
        });
        let loc = Syntax::node(null, location.into_iter().collect());
        let unfold = stx.arg(2).nargs() != 0;
        if stx.arg(1).nargs() != 0 {
            let args = Syntax::node(self.m.n("Lean.Parser.Tactic.simpTraceArgsRest"),
                vec![rest.arg(0), rest.arg(1), rest.arg(2), rest.arg(3), loc]);
            return if unfold {
                Syntax::node(self.m.n("Lean.Parser.Tactic.tacticSimp?!_"), vec![Syntax::atom("simp?!"), args])
            } else {
                Syntax::node(self.m.n("Lean.Parser.Tactic.simpTrace"), vec![Syntax::atom("simp?"), Syntax::node(null, vec![]), args])
            };
        }
        let (kind, token) = if unfold { (self.m.n("Lean.Parser.Tactic.simpAutoUnfold"), "simp!") } else { (self.k.tactic_simp, "simp") };
        self.plain_simp(&rest, kind, token, loc)
    }

    fn plain_simp(&self, rest: &Syntax, kind: Name, token: &str, loc: Syntax) -> Syntax {
        // In simp the optional bracketed list is anonymous. simpa wraps it in a named simpArgs node.
        let args = Syntax::node(self.k.null, rest.arg(3).arg(0).args().to_vec());
        Syntax::node(kind, vec![Syntax::atom(token), rest.arg(0), rest.arg(1), rest.arg(2), args, loc])
    }

    fn simpa_only(&mut self, stx: &Syntax, simp: &Syntax, using: Option<&Syntax>) -> Syntax {
        let null = self.k.null;
        let args = simp.arg(4);
        let args = (args.nargs() > 0).then(|| Syntax::node(self.m.n("Lean.Parser.Tactic.simpArgs"), args.args().to_vec()));
        let mut fields = vec![simp.arg(1), simp.arg(2), simp.arg(3), Syntax::node(null, args.into_iter().collect())];
        let bang = stx.arg(2).nargs() != 0;
        let none = Syntax::node(null, vec![]);
        if stx.kind() == self.k.tactic_simpa_using_bang {
            fields.push(Syntax::atom("using!"));
            fields.push(using.expect("using! has a term").unset_trailing());
            let rest = Syntax::node(self.m.n("Lean.Parser.Tactic.simpaUsingBangArgsRest"), fields);
            let unfold = Syntax::node(null, bang.then(|| Syntax::atom("!")).into_iter().collect());
            Syntax::node(stx.kind(), vec![Syntax::atom("simpa"), none, unfold, rest])
        } else {
            let clause = using.map(|arg| vec![Syntax::atom("using"), arg.unset_trailing()]).unwrap_or_default();
            fields.push(Syntax::node(null, clause));
            let rest = Syntax::node(self.m.n("Lean.Parser.Tactic.simpaArgsRest"), fields);
            if bang {
                Syntax::node(self.m.n("Lean.Parser.Tactic.tacticSimpa!_"), vec![Syntax::atom("simpa!"), rest])
            } else {
                Syntax::node(stx.kind(), vec![Syntax::atom("simpa"), none.clone(), none, rest])
            }
        }
    }
}
