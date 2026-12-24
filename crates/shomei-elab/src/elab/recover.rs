//! Lean's error recovery. In term elaboration (`Lean/Elab/Term/TermElabM.lean`), under `errToSorry` an elaborator's
//! error is logged and the term becomes a synthetic `sorry` (`exceptionToSorry`). In tactics
//! (`Lean/Elab/Tactic/Basic.lean`), under `recover` a focused block's failure is logged and its goal admitted
//! (`closeUsingOrAdmit`), and unsolved goals are reported and admitted (`reportUnsolvedGoals`).
use super::Elab;
use super::tactic::Goals;
use crate::meta::msg_data::MsgData;
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::{Ex, R, err};
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// Lean's `mkSyntheticSorryFor`: a synthetic, non-unique labeled `sorry` of the expected type, else of a fresh
    /// type.
    pub(crate) fn mk_synthetic_sorry_for(&mut self, expected: Option<Expr>) -> R<Expr> {
        let ty = match expected {
            Some(t) => t,
            None => self.m.new_type_mvar(),
        };
        self.mk_labeled_sorry(ty, true, false)
    }

    /// Lean's `exceptionToSorry`: `ex` logged, a synthetic `sorry` for the failed elaboration step.
    pub(crate) fn exception_to_sorry(&mut self, ex: Ex, expected: Option<Expr>) -> R<Expr> {
        self.log_exception(ex)?;
        self.mk_synthetic_sorry_for(expected)
    }

    /// `elabUsingElabFnsAux`'s recovery of an elaborator's result: under `errToSorry`, an error or a term abort is
    /// logged and the term is a `sorry`.
    pub(crate) fn recover_elab_fn(&mut self, r: R<Expr>, expected: Option<Expr>) -> R<Expr> {
        match r {
            Err(ex) if (ex.is_error() || ex.is_abort_term()) && self.err_to_sorry => self.exception_to_sorry(ex, expected),
            r => r,
        }
    }

    /// Lean's `withoutErrToSorry`: `f` with errors propagating instead of becoming `sorry`.
    pub(crate) fn without_err_to_sorry<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.with_err_to_sorry(false, f)
    }

    /// `f` with `errToSorry` at `on` and the caller's: it can be turned off, never back on.
    pub(crate) fn with_err_to_sorry<T>(&mut self, on: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.err_to_sorry;
        self.err_to_sorry = outer && on;
        let r = f(self);
        self.err_to_sorry = outer;
        r
    }

    /// `elabTermEnsuringType`: `stx` elaborated at `expected`, coerced to it if needed; under `errToSorry` a failed
    /// coercion is logged and the term is a `sorry`.
    pub fn elab_ensuring(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let e = self.elab_term(stx, expected, true, true)?;
        let r = self.with_ref(stx, |me| me.ensure_has_type(expected, e));
        self.recover_ensuring(stx, r, expected)
    }

    /// `elabTermEnsuringType`'s recovery of `ensureHasType`'s result `r`.
    pub(crate) fn recover_ensuring(&mut self, stx: &Syntax, r: R<Expr>, expected: Option<Expr>) -> R<Expr> {
        match r {
            Err(ex) if ex.is_error() && self.err_to_sorry => self.with_ref(stx, |me| me.exception_to_sorry(ex, expected)),
            r => r,
        }
    }

    /// Lean's `admitGoal`: `g` assigned a labeled `sorry` of its type (unique).
    pub(crate) fn admit_goal(&mut self, g: u32, synthetic: bool) -> R<()> {
        let saved = self.m.lctx();
        let d = self.m.mdecl(g);
        let (ty, lctx) = (d.ty, d.lctx);
        self.m.set_lctx(lctx);
        let r = self.mk_labeled_sorry(ty, synthetic, true);
        self.m.set_lctx(saved);
        self.m.set_assignment(g, r?);
        Ok(())
    }

    /// Lean's `Term.reportUnsolvedGoals`: an `unsolved goals` error listing `goals`, which are admitted.
    pub(crate) fn report_unsolved_goals(&mut self, goals: &[u32]) -> R<()> {
        // `MessageData.tagged `Tactic.unsolvedGoals m!"unsolved goals\n{goalsToMessageData goals}"`.
        let mut parts = vec![MsgData::from("unsolved goals\n")];
        for (i, &g) in goals.iter().enumerate() {
            if i > 0 {
                parts.push(MsgData::from("\n\n"));
            }
            parts.push(MsgData::Goal(g));
        }
        let tag = self.m.n("Tactic.unsolvedGoals");
        let msg = self.msg(MsgData::Tagged(tag, Box::new(MsgData::Compose(parts))));
        let r = self.get_ref().clone();
        self.log_at(&r, super::log::Severity::Error, msg)?;
        for &g in goals {
            self.admit_goal(g, true)?;
        }
        Ok(())
    }

    /// Lean's `done`: the goals left reported (`reportUnsolvedGoals`), and the tactic aborted.
    pub(crate) fn tactic_done(&mut self, goals: &mut Goals) -> R<()> {
        self.prune(goals);
        if goals.is_empty() {
            return Ok(());
        }
        self.report_unsolved_goals(goals)?;
        Err(Ex::abort_tactic())
    }

    /// Lean's `closeUsingOrAdmit`: `f` on the main goal alone, which it must close (`focusAndDone`); under `recover`,
    /// its failure is logged and the goal admitted, and the other goals remain.
    pub(crate) fn close_using_or_admit(&mut self, site: &Syntax, goals: &mut Goals, f: impl FnOnce(&mut Self, &mut Goals) -> R<()>) -> R<()> {
        self.prune(goals);
        let Some(&g) = goals.first() else { return err("No goals to be solved") };
        let f = |me: &mut Self, g: u32| {
            let mut inner = vec![g];
            f(me, &mut inner).and_then(|()| me.tactic_done(&mut inner))
        };
        // Where a failure is not recovered from, what comes after depends on it.
        let attempt = if self.tactic_recover { self.sub_proof(site, g, f) } else { Err(f) };
        let f = match attempt {
            Ok(r) => {
                r?;
                goals.remove(0);
                return Ok(());
            }
            Err(f) => f,
        };
        match f(self, g) {
            Ok(()) => {
                goals.remove(0);
                Ok(())
            }
            // `tryCatchRuntimeEx`; the native stack guard's failure is not Lean's.
            Err(ex) if self.tactic_recover && !crate::stack::exceeded() => {
                let handled = ex.catch_runtime()?;
                self.log_caught(handled.report())?;
                self.admit_goal(g, true)?;
                goals.remove(0);
                Ok(())
            }
            Err(ex) => Err(ex),
        }
    }

    /// Lean's `withoutRecover`, and `runTermElab`'s `withoutErrToSorry` for the terms the tactics in `f` elaborate:
    /// `f` with failures propagating.
    pub(crate) fn without_recover<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.tactic_recover, false);
        let r = self.without_err_to_sorry(f);
        self.tactic_recover = outer;
        r
    }

    /// Lean's `throwOrLogErrorAt`: under `recover` the error is logged at `r`, otherwise thrown there.
    pub(crate) fn throw_or_log_error_at(&mut self, r: &Syntax, msg: String) -> R<()> {
        if self.tactic_recover {
            self.log_at(r, super::log::Severity::Error, msg.into())
        } else {
            self.with_ref(r, |_| err(msg))
        }
    }

    /// Lean's `throwOrLogErrorAt` of a structured message.
    pub(crate) fn throw_or_log_msg_at(&mut self, r: &Syntax, msg: MsgData) -> R<()> {
        let msg = self.msg(msg);
        if self.tactic_recover {
            self.log_at(r, super::log::Severity::Error, msg)
        } else {
            self.with_ref(r, |_| Err(crate::meta::Ex::error(msg)))
        }
    }

    /// Lean's `throwTacticEx tactic g msg`: `Tactic `tactic` failed: msg` with the goal.
    pub(crate) fn throw_tactic_ex<T>(&mut self, tactic: &str, g: u32, msg: MsgData) -> R<T> {
        self.throw_msg(MsgData::tactic_ex(tactic, g, msg))
    }
}
