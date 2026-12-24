//! The configurations of `ring_nf`, `ring1_nf` and `abel_nf` (`RingNF.Config`, `AbelNF.Config`, both on
//! `AtomM.Recurse.Config`), read as those of Lean's tactics are (`tactic_config`).

use super::Elab;
use super::lean_meta::unsupported;
use super::tactic_config::CfgVal;
use crate::core::Core;
use crate::meta::{R, Transparency};
use crate::syntax::Syntax;

/// `AtomM.Recurse.Config`, and what the two tactics add to it.
#[derive(Clone, Copy, Debug)]
pub(in crate::elab) struct AtomConfig {
    /// The transparency at which atoms are compared.
    pub red: Transparency,
    pub zeta_delta: bool,
    pub contextual: bool,
    /// `ifUnchanged := .error` (`ring_nf` alone has a choice).
    pub error_if_unchanged: bool,
    /// `mode := .raw`: the result as the evaluation leaves it.  Only `abel_nf`'s: that of `ring_nf` shows instances
    /// that Shomei's evaluation reaches by other ways than Mathlib's.
    pub raw: bool,
}

const DEFAULT: AtomConfig = AtomConfig { red: Transparency::Reducible, zeta_delta: false, contextual: false, error_if_unchanged: true, raw: false };

impl<C: Core> Elab<C> {
    /// The configuration `cfg` of the tactic `of`, with what its `!` overrides.
    pub(in crate::elab) fn atom_config(&mut self, cfg: &Syntax, of: &str, bang: bool) -> R<AtomConfig> {
        let ring = of != "abel_nf";
        let mut out = DEFAULT;
        for item in self.config_items(cfg, of)? {
            let Some((field, value)) = item else {
                out = DEFAULT;
                continue;
            };
            match (field.as_str(), value) {
                ("zetaDelta", CfgVal::Bool(b)) => out.zeta_delta = b,
                ("contextual", CfgVal::Bool(b)) => out.contextual = b,
                (field, CfgVal::Ctor(value, args)) if args.is_empty() => match (field, value.as_str()) {
                    ("red", "all") => out.red = Transparency::All,
                    ("red", "default") => out.red = Transparency::Default,
                    ("red", "reducible") => out.red = Transparency::Reducible,
                    ("red", "instances") => out.red = Transparency::Instances,
                    ("ifUnchanged", "error") if ring => out.error_if_unchanged = true,
                    ("ifUnchanged", "silent" | "warning") if ring => out.error_if_unchanged = false,
                    ("mode", "raw") if !ring => out.raw = true,
                    ("mode", "SOP") if ring => out.raw = false,
                    ("mode", "term") if !ring => out.raw = false,
                    _ => return Err(unsupported(format!("a setting of `{of}` that is not read here"))),
                },
                _ => return Err(unsupported(format!("a setting of `{of}` that is not read here"))),
            }
        }
        if bang {
            (out.red, out.zeta_delta) = (Transparency::Default, true);
        }
        Ok(out)
    }
}
