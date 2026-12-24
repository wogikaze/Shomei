//! What the search and the congruence closure ask of the solvers (Lean's `SolverExtension`s).
#![forbid(unsafe_code)]
use super::{Grind, Solver};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::Expr;
use crate::meta::R;

/// Lean's `CheckResult`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub(super) enum Checked {
    None,
    Progress,
    Propagated,
    Closed,
}

impl Checked {
    /// `CheckResult.join`.
    pub fn join(self, o: Checked) -> Checked {
        self.max(o)
    }
    pub fn progress(b: bool) -> Checked {
        if b { Checked::Progress } else { Checked::None }
    }
}

impl<C: Core> Elab<C> {
    /// `Solvers.internalize`.
    pub(super) fn gr_solvers_internalize(&mut self, g: &mut Grind, e: Expr, parent: Option<Expr>) -> R<()> {
        self.ring_internalize(g, e, parent)?;
        self.cutsat_internalize(g, e, parent)?;
        self.lin_internalize(g, e, parent)?;
        self.ac_internalize(g, e, parent)?;
        self.order_internalize(g, e, parent)?;
        self.hom_internalize(g, e)
    }

    /// `Solvers.newEq`.
    pub(super) fn gr_solver_eq(&mut self, g: &mut Grind, s: Solver, a: Expr, b: Expr) -> R<()> {
        match s {
            Solver::Ring => self.ring_new_eq(g, a, b),
            Solver::Cutsat => self.cutsat_new_eq(g, a, b),
            Solver::Linear => self.lin_new_eq(g, a, b),
            Solver::Ac => self.ac_new_eq(g, a, b),
            Solver::Order => self.order_new_eq(g, a, b),
            Solver::Hom => self.hom_new_eq(g, a, b),
        }
    }

    /// `Solvers.newDiseq`.
    pub(super) fn gr_solver_diseq(&mut self, g: &mut Grind, s: Solver, a: Expr, b: Expr) -> R<()> {
        match s {
            Solver::Ring => self.ring_new_diseq(g, a, b),
            Solver::Cutsat => self.cutsat_new_diseq(g, a, b),
            Solver::Linear => self.lin_new_diseq(g, a, b),
            Solver::Ac => self.ac_new_diseq(g, a, b),
            Solver::Order => Ok(()),
            Solver::Hom => self.hom_new_diseq(g, a, b),
        }
    }

    /// The solver's `check`, as its action runs it.
    pub(super) fn gr_solver_check(&mut self, g: &mut Grind, s: Solver) -> R<Checked> {
        match s {
            Solver::Ring => self.ring_check(g),
            Solver::Cutsat => self.cutsat_check(g),
            Solver::Linear => self.lin_check(g),
            Solver::Ac => self.ac_check(g),
            Solver::Order | Solver::Hom => Ok(Checked::None),
        }
    }

    /// `Solvers.mbtc`: whether a solver's model gave new case splits.
    pub(super) fn gr_solvers_mbtc(&mut self, g: &mut Grind) -> R<bool> {
        let mut r = false;
        for s in [Solver::Cutsat, Solver::Linear] {
            r |= self.gr_mbtc(g, s)?;
        }
        Ok(r)
    }

    /// `Arith.isSupportedType`.
    pub(super) fn gr_arith_type(&mut self, g: &mut Grind, ty: Expr) -> R<bool> {
        Ok(self.cutsat_type(g, ty)? || self.lin_struct(g, ty)?.is_some())
    }
}
