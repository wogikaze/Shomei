//! Diagnostic events recorded by native Meta operations, independently of metavariable backtracking.
use super::Meta;
use crate::expr::Expr;
use crate::name::Name;
use rustc_hash::FxHashMap;

#[derive(Default)]
pub struct Reduction {
    pub(crate) unfolded: FxHashMap<Name, u64>,
    pub(crate) axioms: FxHashMap<Name, u64>,
    pub(crate) heuristics: FxHashMap<Name, u64>,
    pub(crate) instances: FxHashMap<Name, u64>,
    pub(crate) pending: Vec<PendingFailure>,
}

pub(crate) enum PendingFailure {
    Native(Expr, super::ErrMsg),
    Lean(crate::lean_rt::obj::Obj<crate::lean_rt::views::Expr>, crate::lean_rt::obj::Obj<crate::lean_rt::views::MessageData>),
}

impl Reduction {
    pub(crate) fn is_empty(&self) -> bool {
        self.unfolded.is_empty() && self.axioms.is_empty() && self.heuristics.is_empty()
            && self.instances.is_empty() && self.pending.is_empty()
    }
}

impl Meta {
    #[inline]
    pub(super) fn record_unfold(&mut self, name: Name) {
        if self.opts.diagnostics {
            *self.reduction_diagnostics.unfolded.entry(name).or_default() += 1;
        }
    }

    #[inline]
    pub(super) fn record_unfold_axiom(&mut self, name: Name) {
        if self.opts.diagnostics {
            *self.reduction_diagnostics.axioms.entry(name).or_default() += 1;
        }
    }

    #[inline]
    pub(super) fn record_defeq_heuristic(&mut self, name: Name) {
        if self.opts.diagnostics {
            *self.reduction_diagnostics.heuristics.entry(name).or_default() += 1;
        }
    }

    #[inline]
    pub(super) fn record_instance(&mut self, name: Name) {
        if self.opts.diagnostics {
            *self.reduction_diagnostics.instances.entry(name).or_default() += 1;
        }
    }

    pub(super) fn record_synth_pending_failure(&mut self, ty: Expr) {
        if !self.opts.diagnostics || self.reduction_diagnostics.pending.iter().any(|failure| {
            matches!(failure, PendingFailure::Native(key, _) if *key == ty)
        }) {
            return;
        }
        let message = self.message_from_parts(vec![ty.into()]);
        self.reduction_diagnostics.pending.push(PendingFailure::Native(ty, message));
    }
}
