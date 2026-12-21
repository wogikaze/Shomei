//! leap-elab's build driver, of which the meta layer names two things.  Shomei's driver is `shomei-build`.

pub mod recovery {
    /// Whether this thread is a lane of leap's build (a forked worker).  Shomei has none.
    pub fn in_lane() -> bool {
        false
    }
}

pub mod artifacts {
    use crate::kernel::worker::WireName;

    /// The exported partial axioms module `k` sees as axioms.  They are a kernel worker's; there is none.
    pub(crate) fn module_partial_axioms(_all: &[(u32, WireName)], _modules: &crate::modules::Modules, _k: u32) -> Vec<(u32, WireName)> {
        Vec::new()
    }

    /// The exported partial axioms a module of view `view` sees as axioms.
    pub(crate) fn seen_as_axioms(_all: &[(u32, WireName)], _modules: &crate::modules::Modules, _view: &crate::modules::ModuleSet) -> Vec<(u32, WireName)> {
        Vec::new()
    }
}
