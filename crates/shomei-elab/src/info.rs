//! What the elaborator knows about constants besides their declarations
//! (leap-elab's `Info`).  For now only what name resolution reads.

use crate::name::Name;
use rustc_hash::FxHashSet;

#[derive(Default)]
pub struct Info {
    /// The `protected` declarations.
    pub protected: FxHashSet<Name>,
}

impl Info {
    /// The `export` alias targets of `n`.
    pub fn alias_targets(&self, _n: Name) -> Vec<Name> {
        Vec::new()
    }
}
