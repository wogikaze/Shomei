//! `checkDeprecatedSyntax` (`Lean.Elab.DeprecatedSyntax`): the `linter.deprecated.syntax` warning for a syntax kind
//! `deprecated_syntax` deprecates, at the syntax when the user wrote it, else at the macro that produced it.
use super::Elab;
use crate::core::Core;
use crate::meta::R;
use crate::syntax::{Info, Syntax};

impl<C: Core> Elab<C> {
    /// `checkDeprecatedSyntax stx macroStack`, the elaboration step of `stx` under the current macro stack.
    pub(super) fn check_deprecated_syntax(&mut self, stx: &Syntax) -> R<()> {
        let kind = stx.kind();
        let Some(text) = self.deprecated_syntax_of(kind)? else { return Ok(()) };
        let extra = text.map_or(String::new(), |t| format!(": {t}"));
        // Syntax the user wrote is reported at itself, even inside an expansion that passed it through.
        let original = matches!(stx.head_info(), Some(Info::Orig { .. }));
        let befores = if original { Vec::new() } else { self.latest_macro_befores(2)? };
        let names = &self.m.st_ref().names;
        let show = |n| crate::pretty::names::to_string(names, n);
        let (reference, msg) = match &befores[..] {
            [macro_stx, caller] => {
                let expanded_from = if caller.kind() != macro_stx.kind() {
                    format!(" (expanded from '{}')", show(caller.kind()))
                } else {
                    String::new()
                };
                (macro_stx.clone(), format!("macro '{}'{expanded_from} produces deprecated syntax '{}'{extra}", show(macro_stx.kind()), show(kind)))
            }
            [macro_stx] => (macro_stx.clone(), format!("macro '{}' produces deprecated syntax '{}'{extra}", show(macro_stx.kind()), show(kind))),
            _ => (stx.clone(), format!("syntax '{}' has been deprecated{extra}", show(kind))),
        };
        if self.default_on_linter_enabled("linter.deprecated.syntax")? {
            let linter = self.m.n("linter.deprecated.syntax");
            self.log_lint(linter, &reference, msg.into())?;
        }
        Ok(())
    }
}
