//! Lean's tactic locations (Lean.Elab.Tactic.Location).
use super::tactic::Goals;
use super::{Elab, Postpone};
use crate::core::Core;
use crate::expr::E;
use crate::meta::{R, err};
use crate::syntax::Syntax;

pub(super) enum Location {
    Wildcard,
    Targets(Vec<Syntax>, bool),
}

impl<C: Core> Elab<C> {
    pub(super) fn expand_location(&self, opt: &Syntax) -> Location {
        if opt.nargs() == 0 {
            return Location::Targets(Vec::new(), true);
        }
        let location = opt.arg(0).arg(1);
        if location.kind() == self.k.tactic_location_wildcard {
            return Location::Wildcard;
        }
        let items = location.arg(0);
        let items = items.args();
        let hyps: Vec<_> = items.iter().filter(|h| h.kind() != self.k.tactic_location_type).cloned().collect();
        let target = hyps.len() != items.len();
        Location::Targets(hyps, target)
    }

    /// Lean's getFVarId elaborates a reference without inserting implicit arguments.
    pub(super) fn location_fvar(&mut self, hyp: &Syntax) -> R<u32> {
        self.with_ref(hyp, |el| {
            let e = el.without_recover(|el| el.elab_term_for_apply(hyp, Postpone::No))?;
            match el.m.st_ref().get(e) {
                E::FVar(x) => Ok(x),
                _ => el.throw_msg(crate::md!["Unexpected term `", e, "`; expected single reference to variable"]),
            }
        })
    }

    /// Lean's `getLocalHyps`: the current context's variables less implementation details (a recursive declaration's
    /// own auxiliary declaration among them).
    pub(super) fn local_hyps(&self) -> Vec<u32> {
        self.m.ctx_fvars(self.m.lctx()).into_iter().filter(|&x| !self.m.fdecl(x).is_implementation_detail()).collect()
    }

    /// Lean's `getNondepPropHyps` of goal `g`: the propositions without a visible value that no later
    /// declaration's type or visible value and not the target mention. Implementation details take no
    /// part, and a `have`'s value is not visible (`LocalDecl.value?` without `allowNondep`).
    pub(super) fn nondep_prop_hyps(&mut self, g: u32) -> R<Vec<u32>> {
        let target = self.goal_type(g);
        let locals = self.local_hyps();
        let mut candidates = rustc_hash::FxHashSet::default();
        let remove_deps = |el: &mut Self, expr, candidates: &mut rustc_hash::FxHashSet<u32>| {
            if candidates.is_empty() { return; }
            for id in el.fvars_of(expr) {
                candidates.remove(&el.m.st_ref().fvar_root(id));
            }
        };
        for &x in &locals {
            let d = self.m.fdecl(x);
            let (ty, value) = (d.ty, d.visible_value());
            remove_deps(self, ty, &mut candidates);
            if let Some(value) = value {
                remove_deps(self, value, &mut candidates);
            } else if self.m.is_prop(ty)? {
                candidates.insert(self.m.st_ref().fvar_root(x));
            }
        }
        remove_deps(self, target, &mut candidates);
        Ok(locals.into_iter().filter(|&x| candidates.contains(&self.m.st_ref().fvar_root(x))).collect())
    }

    /// The hypotheses and target for tactics that transform a selection in one operation (simpGoal).
    pub(super) fn simp_location_targets(&mut self, loc: &Location, g: u32) -> R<(Vec<u32>, bool)> {
        self.enter_goal(g);
        match loc {
            Location::Wildcard => Ok((self.nondep_prop_hyps(g)?, true)),
            Location::Targets(hyps, target) => Ok((hyps.iter().map(|h| self.location_fvar(h)).collect::<R<_>>()?, *target)),
        }
    }

    /// withLocation executes each action in the current main goal's context. A wildcard tries the target
    /// and then the visible locals backwards, restoring the tactic state after each unsuccessful attempt.
    pub(super) fn with_location(
        &mut self, loc: &Location, goals: &mut Goals,
        mut apply: impl FnMut(&mut Self, Option<u32>, &mut Goals) -> R<()>,
        failed: impl FnOnce(&mut Self, u32) -> R<()>,
    ) -> R<()> {
        match loc {
            Location::Targets(hyps, target) => {
                for h in hyps {
                    let g = self.main_goal(goals)?;
                    self.enter_goal(g);
                    let x = self.location_fvar(h)?;
                    apply(self, Some(x), goals)?;
                }
                if *target {
                    let g = self.main_goal(goals)?;
                    self.enter_goal(g);
                    apply(self, None, goals)?;
                }
            }
            Location::Wildcard => {
                let mut attempt = |el: &mut Self, x: Option<u32>, gs: &mut Goals| -> R<bool> {
                    Ok(el.backtracking(gs, |el, gs| el.with_save_info_context(|el| {
                        let g = el.main_goal(gs)?;
                        el.enter_goal(g);
                        if x.is_some_and(|id| !el.m.ctx_contains(el.m.lctx(), id)) {
                            return err("hypothesis is no longer in the goal");
                        }
                        apply(el, x, gs)
                    }))?.is_ok())
                };
                let mut worked = attempt(self, None, goals)?;
                let Ok(g) = self.main_goal(goals) else { return Ok(()) };
                self.enter_goal(g);
                for x in self.local_hyps().into_iter().rev() {
                    worked |= attempt(self, Some(x), goals)?;
                }
                if !worked {
                    let g = self.main_goal(goals)?;
                    return failed(self, g);
                }
            }
        }
        Ok(())
    }
}
