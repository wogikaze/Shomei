//! leap-elab's boundary to interpreted Lean code, of which the ported meta layer names a few things.  Shomei runs no
//! Lean code (D6): what would cross the boundary does not exist, and messages keep their native form.
use std::rc::Rc;

/// A message with what is needed to format it later: the reader of the context it was made in.
#[derive(Clone)]
pub(crate) struct StructuredMessage(Rc<(Rc<crate::meta::projection::DiagnosticReader>, crate::meta::Msg)>);

impl StructuredMessage {
    pub(crate) fn native(reader: crate::meta::projection::DiagnosticReader, message: crate::meta::Msg) -> Self {
        StructuredMessage(Rc::new((Rc::new(reader), message)))
    }
    pub(crate) fn reader(&self) -> &Rc<crate::meta::projection::DiagnosticReader> {
        &self.0.0
    }
    pub(crate) fn message(&self) -> &crate::meta::Msg {
        &self.0.1
    }
}

/// An internal exception of Lean code (`Exception.internal`).  None is ever made.
#[derive(Clone)]
pub struct InternalException {
    never: std::convert::Infallible,
    pub(crate) name: String,
}

impl std::fmt::Debug for InternalException {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.name)
    }
}

/// Note a record for the states of Lean code.  There are none.
pub fn note_record(_names: &crate::name::Names, _r: &crate::record::Record) {}

/// Log a record of a module for the states of Lean code.  There are none.
pub fn log_record(_module: impl FnOnce() -> String, _r: &crate::record::Record, _layer: crate::record::RecordLayer) {}
