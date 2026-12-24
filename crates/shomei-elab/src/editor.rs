//! The elaborator of a file as an editor uses it: elaboration goes back to a command and on from there, the messages
//! have places, and what is shown of a declaration (goals, types) is recorded when it is asked for.
use crate::driver::{FileElab, Saved, Syntax};
use crate::elab::app::CommandElabSnapshot;
use crate::elab::display_info::{Recorded, Recorder};
use crate::elab::log::{Message, Severity};
use crate::parse::stx::Stx;
use crate::record::Record;
use std::sync::Arc;

/// How much a message matters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Weight {
    Error,
    Warning,
    Information,
}

/// A message with its place: line (from 1) and column (in code points).
#[derive(Clone, Debug, PartialEq)]
pub struct Said {
    pub weight: Weight,
    pub start: (usize, usize),
    pub end: Option<(usize, usize)>,
    pub text: String,
}

impl Said {
    pub(crate) fn of(message: &Message) -> Said {
        let weight = match message.severity {
            Severity::Error => Weight::Error,
            Severity::Warning => Weight::Warning,
            Severity::Information => Weight::Information,
        };
        Said { weight, start: (message.line, message.column), end: message.end, text: message.text.get().cloned().unwrap_or_default() }
    }
}

/// The state between two commands, the scope included: a point to go back to ([`FileElab::return_to`]) as long as no
/// earlier one was gone back to.
pub struct Point {
    saved: Saved,
    scope: Box<CommandElabSnapshot>,
}

impl FileElab {
    /// The elaborator is given commands of the text `text` from now on: their places are places in it.
    pub fn enter_text(&mut self, text: &Arc<str>) {
        if Arc::ptr_eq(&self.src, text) {
            return;
        }
        self.src = text.clone();
        self.e.file_text = text.clone();
        self.e.file_lines = std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i as u32 + 1)).collect();
        crate::elab::lean_meta::set_file_source(text.clone());
    }

    /// Where the elaborator is now.
    pub fn point(&mut self) -> Point {
        let saved = self.checkpoint();
        Point { saved, scope: Box::new(self.e.save_command_snapshot()) }
    }

    /// Go back to where the elaborator was: nothing of the commands since stays, their scopes neither.
    pub fn return_to(&mut self, point: &Point) {
        self.e.reset();
        self.e.restore_command_snapshot(&point.scope);
        self.restore(&point.saved);
    }

    /// The messages of the command elaborated last.
    pub fn said(&mut self) -> Vec<Said> {
        std::mem::take(&mut self.e.said)
    }

    /// How many records the commands so far left, and the ones after the first `from`.
    pub fn records(&self) -> usize {
        self.e.module_records.len()
    }

    pub fn records_since(&self, from: usize) -> &[Record] {
        &self.e.module_records[from..]
    }

    /// What the command `stx` shows: it is elaborated once more, with the goals of its tactics and the types of its identifiers recorded.  What it
    /// declares stays for the caller to give up ([`FileElab::return_to`]).
    pub fn record(&mut self, stx: &Stx, syntax: Syntax, notations: rustc_hash::FxHashMap<crate::name::Name, crate::display::Notation>) -> Recorded {
        let enabled = std::mem::replace(&mut self.e.info.enabled, true);
        self.e.display = Some(Box::new(Recorder::new(notations)));
        self.command(stx, syntax);
        self.e.reset();
        self.e.info.enabled = enabled;
        self.e.display.take().map(|recorder| recorder.finish()).unwrap_or_default()
    }

    /// The type of the constant named `name` as a text, and its kind.
    pub fn described(&mut self, name: &str, notations: &rustc_hash::FxHashMap<crate::name::Name, crate::display::Notation>) -> Option<(&'static str, String)> {
        let (kind, _, ty) = self.constant(name)?;
        Some((kind, self.readable(ty, notations)))
    }

    /// The namespace the next command is in.
    pub fn namespace(&self) -> String {
        self.e.m.st.names.display(self.e.scope.ns).to_string()
    }

    /// The names of the imported constants a source can write, sorted.
    pub fn imported_names(&self) -> Vec<String> {
        let m = &self.e.m;
        let mut found = Vec::new();
        for i in 0..m.env.imported_len() {
            let name = m.env.name_at(i);
            if !m.st.names.is_private(name) && !m.st.names.is_internal(name) && m.sees_name_in_view(name) {
                found.push(m.st.names.display(name).to_string());
            }
        }
        found.sort_unstable();
        found.dedup();
        found
    }
}
