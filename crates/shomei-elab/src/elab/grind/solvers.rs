//! What the search and the congruence closure ask of the solvers (Lean's `SolverExtension`s).
use super::{Grind, Solver};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::Expr;
use crate::meta::R;

/// Lean's `CheckResult`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Checked {
    None,
    Progress,
    Propagated,
    Closed,
}

impl<C: Core> Elab<C> {
    /// `Solvers.internalize`.
    pub(super) fn gr_solvers_internalize(&mut self, _g: &mut Grind, _e: Expr, _parent: Option<Expr>) -> R<()> {
        Ok(())
    }

    /// `Solvers.newEq`.
    pub(super) fn gr_solver_eq(&mut self, _g: &mut Grind, s: Solver, _a: Expr, _b: Expr) -> R<()> {
        match s {
            Solver::Ring | Solver::Cutsat | Solver::Linear | Solver::Ac | Solver::Order => Ok(()),
        }
    }

    /// `Solvers.newDiseq`.
    pub(super) fn gr_solver_diseq(&mut self, _g: &mut Grind, s: Solver, _a: Expr, _b: Expr) -> R<()> {
        match s {
            Solver::Ring | Solver::Cutsat | Solver::Linear | Solver::Ac | Solver::Order => Ok(()),
        }
    }

    /// The solver's `check`, as its action runs it.
    pub(super) fn gr_solver_check(&mut self, _g: &mut Grind, s: Solver) -> R<Checked> {
        match s {
            Solver::Ring | Solver::Cutsat | Solver::Linear | Solver::Ac | Solver::Order => Ok(Checked::None),
        }
    }

    /// `Solvers.mbtc`: whether a solver's model gave new case splits.
    pub(super) fn gr_solvers_mbtc(&mut self, _g: &mut Grind) -> R<bool> {
        Ok(false)
    }

    /// `Arith.isSupportedType`.
    pub(super) fn gr_arith_type(&mut self, _g: &mut Grind, _ty: Expr) -> R<bool> {
        Ok(false)
    }
}
