//! The meta layer.  For now only the error types that the commands
//! extending syntax use; the rest comes with the elaborator.

/// An error message: its text and the syntax it was raised at.
#[derive(Clone)]
pub struct ErrMsg {
    reference: Option<crate::syntax::Syntax>,
    text: String,
}

impl ErrMsg {
    pub(crate) fn reference(&self) -> Option<&crate::syntax::Syntax> {
        self.reference.as_ref()
    }
    pub(crate) fn set_ref(&mut self, reference: &crate::syntax::Syntax) {
        if self.reference.is_none() && reference.head_pos().is_some() {
            self.reference = Some(reference.clone());
        }
    }
    pub fn formatted(&self) -> Option<&str> {
        Some(&self.text)
    }
    pub fn native_text(&self) -> &str {
        &self.text
    }
}

impl From<String> for ErrMsg {
    fn from(text: String) -> ErrMsg {
        ErrMsg { reference: None, text }
    }
}

impl From<&str> for ErrMsg {
    fn from(text: &str) -> ErrMsg {
        ErrMsg::from(text.to_string())
    }
}

impl std::fmt::Debug for ErrMsg {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.text, f)
    }
}

/// An exception of the elaborator.
#[derive(Debug)]
pub struct Ex(ErrMsg);

impl Ex {
    pub fn error(message: impl Into<ErrMsg>) -> Ex {
        Ex(message.into())
    }
    /// The message of an error; or the exception.
    pub fn report_message(self) -> Result<ErrMsg, Ex> {
        Ok(self.0)
    }
}

pub type R<T> = Result<T, Ex>;
