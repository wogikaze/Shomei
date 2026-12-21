//! leap-elab's recorder of tactic steps for comparison with Lean's.  Shomei records none: every question about it
//! is answered "no".
use crate::{core::Core, elab::Elab, syntax::Syntax};

pub fn enabled() -> bool {
    false
}

pub fn done(_pos: u32) -> bool {
    false
}

pub fn selected(_stx: &Syntax) -> bool {
    false
}

pub fn options<C: Core>(_e: &mut Elab<C>) {}

pub fn do_term<C: Core>(_e: &Elab<C>, _stx: &Syntax, _expected: crate::expr::Expr, _value: crate::expr::Expr) {}

pub fn terms<C: Core>(_e: &Elab<C>) {}

pub fn enter_command<C: Core>(_e: &mut Elab<C>, _stx: &Syntax) {}

pub fn goals<C: Core>(_e: &mut Elab<C>, _goals: &[u32]) -> String {
    String::new()
}

pub fn record<C: Core>(_e: &Elab<C>, _info: &crate::elab::info_tree::Info, _before: String, _after: String, _error: Option<String>) {}
