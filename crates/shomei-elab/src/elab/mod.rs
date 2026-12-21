//! The elaborator.  For now only what the parser needs of it.
pub mod hygiene;
pub mod lean_meta;
pub mod resolve;
pub mod syntax_cmds;

use crate::name::Name;

/// An `open` declaration in scope (Lean's `OpenDecl`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpenDecl {
    /// `open ns` (hiding the given names).
    Simple(Name, Vec<Name>),
    /// `open ns (id)`: the opened name and the declaration it stands for.
    Explicit(Name, Name),
}
