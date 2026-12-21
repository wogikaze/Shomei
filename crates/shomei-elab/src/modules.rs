//! How a module's constants appear to its importers.

/// How a constant of a `module` file appears in its module's exported part, which importers that do not see the
/// module's private part see.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum Exported {
    AsIs,
    /// As an axiom: a definition whose body it does not expose, or a theorem.
    Axiom,
    /// Not at all: a private declaration.
    Absent,
}
