//! Native expansions of macros, by the declaration Lean's `macro_rules` gives each one: the tactic-macro loop
//! (Lean's `expandEval`) asks this table first and expands the others with the meta layer's interpreter.
use super::Elab;
use crate::core::Core;
use crate::meta::R;
use crate::name::Name;
use crate::syntax::Syntax;

/// A macro's expansion of the syntax it is applied to; `Ok(None)` is `Macro.Exception.unsupportedSyntax`.
pub type NativeMacro<C> = fn(&mut Elab<C>, &Syntax) -> R<Option<Syntax>>;

impl<C: Core> Elab<C> {
    /// The native expansion of the macro declared as `decl`, if there is one.
    pub fn native_macro(&self, decl: Name) -> Option<NativeMacro<C>> {
        super::predef::decreasing::native_macro(self, decl)
    }
}
