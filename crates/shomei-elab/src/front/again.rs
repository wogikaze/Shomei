//! Reading a text again after an edit: the commands before the edit and the ones after it are taken from the reading
//! before, as far as nothing they are read with has changed.
//!
//! A reading ([`Reading`]) keeps, for each command, the state of the reader before it: the parsers, macros, scopes and
//! names in force.  The next reading starts at the last command but one that ends before the edit (a command ends
//! where the next one is seen to begin, so the command right before the edit is read again), and stops as soon as it
//! comes to the beginning of a command after the edit in the state that command was read in.  The commands from there
//! on stand as they were read, at other places: [`Reading::commands`] tells by how much each has moved.
//!
//! What comes out is what a reading of the whole text gives.
use super::macros::Macros;
use super::{Command, FileState, Frame, Interface, Note, ParsedFile};
use crate::name::Name;
use crate::parse::module::{Frontend, Mark, Saved};
use rustc_hash::FxHashSet;
use shomei_store::env::View;
use std::collections::BTreeSet;
use std::sync::Arc;

/// The state of the reader between two commands.
#[derive(Clone)]
pub(super) struct ReadState {
    mark: Mark,
    parsers: Saved,
    frames: Vec<Frame>,
    macros: Macros,
    /// The next macro scope.
    next: u64,
    exporting: bool,
    namespaces: Arc<FxHashSet<Name>>,
    interface: Arc<Interface>,
    tried: Arc<BTreeSet<u32>>,
}

/// A command as read, with the state it was read in.
pub struct ReadCommand {
    /// None in a reading that keeps no states.
    before: Option<ReadState>,
    pub command: Command,
    pub notes: Vec<Note>,
}

/// A text as read.
#[derive(Clone)]
pub struct Reading {
    pub(super) module: Name,
    pub(super) text: Arc<str>,
    pub(super) is_module: bool,
    pub(super) header: crate::parse::stx::Stx,
    /// The modules the session knew beside the environment's when the text was read.
    pub(super) known: usize,
    pub(super) view: View,
    /// What was found about the header.
    pub(super) header_notes: Vec<Note>,
    /// Where the header ends, and the state there.
    header_end: u32,
    begins: Option<ReadState>,
    /// The commands, each with how far it has moved since it was read.
    commands: Vec<(Arc<ReadCommand>, i64)>,
    pub(super) interface: Arc<Interface>,
    /// What stands after the last command.
    tail: (Vec<Note>, i64),
    /// How many commands the last reading read itself.
    pub read: usize,
}

impl ReadCommand {
    /// Whether the command was read without anything against it.
    pub fn reads(&self) -> bool {
        !self.notes.iter().any(|n| matches!(n, Note::ParseError { .. }))
    }
}

impl Reading {
    /// The commands, each with how far it stands from where its syntax says.
    pub fn commands(&self) -> &[(Arc<ReadCommand>, i64)] {
        &self.commands
    }

    /// The modules the text imports.
    pub fn imports(&self) -> &[crate::parse::state::Import] {
        &self.interface.imports
    }

    pub fn is_module(&self) -> bool {
        self.is_module
    }

    /// Where the `i`-th command stands in the text.
    pub fn range(&self, i: usize) -> std::ops::Range<usize> {
        let (c, shift) = &self.commands[i];
        (c.command.start as i64 + shift) as usize..(c.command.end as i64 + shift) as usize
    }

    /// The parse errors, with their places in the text: of the header, of the commands from the `from`-th on, and of
    /// what stands after them.
    pub fn parse_errors(&self, from: usize) -> Vec<(u32, String)> {
        let of = |notes: &[Note], shift: i64| -> Vec<(u32, String)> {
            notes
                .iter()
                .filter_map(|n| match n {
                    Note::ParseError { pos, message } => Some(((*pos as i64 + shift) as u32, message.clone())),
                    _ => None,
                })
                .collect()
        };
        let mut out = if from == 0 { of(&self.header_notes, 0) } else { Vec::new() };
        for (c, shift) in self.commands.iter().skip(from) {
            out.extend(of(&c.notes, *shift));
        }
        out.extend(of(&self.tail.0, self.tail.1));
        out
    }

    /// The reading as [`super::Session::read`] gives it, of a text whose commands stand where they were read.
    pub(super) fn into_file(self) -> ParsedFile {
        let mut notes = self.header_notes;
        let mut commands = Vec::with_capacity(self.commands.len());
        for (c, _) in &self.commands {
            let first = notes.len();
            notes.extend(c.notes.iter().cloned());
            commands.push(Command { notes: first..notes.len(), ..c.command.clone() });
        }
        notes.extend(self.tail.0);
        ParsedFile { module: self.module, is_module: self.is_module, header: self.header, commands, notes, interface: (*self.interface).clone(), recorded: None }
    }
}

/// How a text differs from the one read before.
struct Edit {
    /// The bytes at the beginning that are the same.
    same: usize,
    /// Where the part at the end that is the same begins, in the text before.
    rest: usize,
    /// How far that part has moved.
    shift: i64,
}

impl Edit {
    fn between(old: &str, new: &str) -> Edit {
        let (a, b) = (old.as_bytes(), new.as_bytes());
        let least = a.len().min(b.len());
        let same = (0..least).find(|&i| a[i] != b[i]).unwrap_or(least);
        let after = (0..least - same).find(|&i| a[a.len() - 1 - i] != b[b.len() - 1 - i]).unwrap_or(least - same);
        Edit { same, rest: a.len() - after, shift: b.len() as i64 - a.len() as i64 }
    }
}

/// A reading in progress that keeps its states.
pub(super) struct Again<'a> {
    previous: Option<(&'a Reading, Edit)>,
    commands: Vec<(Arc<ReadCommand>, i64)>,
    read: usize,
    namespaces: Arc<FxHashSet<Name>>,
    interface: Arc<Interface>,
    /// The commands after the edit were taken over: what stands after them was too.
    tail: Option<(Vec<Note>, i64)>,
    before: Option<ReadState>,
    header_end: u32,
    begins: Option<ReadState>,
}

impl<'a> Again<'a> {
    /// `known`: how many modules the session knows.
    pub(super) fn new(previous: Option<&'a Reading>, module: Name, text: &str, known: usize) -> Again<'a> {
        let previous = previous.filter(|p| p.module == module && p.known == known && p.begins.is_some()).map(|p| (p, Edit::between(&p.text, text)));
        Again { previous, commands: Vec::new(), read: 0, namespaces: Default::default(), interface: Default::default(), tail: None, before: None, header_end: 0, begins: None }
    }

    /// The header was read, to `end`: the reading before is of use when its header is the same.
    pub(super) fn header(&mut self, end: u32, imports: &[crate::parse::state::Import], is_module: bool) {
        self.header_end = end;
        self.previous = self.previous.take().filter(|(p, edit)| p.header_end == end && end as usize <= edit.same && p.is_module == is_module && p.interface.imports == imports);
    }

    pub(super) fn previous(&self) -> Option<&'a Reading> {
        self.previous.as_ref().map(|(p, _)| *p)
    }

    /// Put the reader where the reading is to begin.  Without a reading before, it is at the first command.
    pub(super) fn begin(&mut self, fs: &mut FileState, fe: &mut Frontend, tried: &mut BTreeSet<u32>) {
        let Some((previous, edit)) = &self.previous else { return };
        let ended = previous.commands.iter().enumerate().take_while(|(i, _)| previous.range(*i).end < edit.same).count();
        let from = ended.saturating_sub(1);
        self.commands = previous.commands[..from].to_vec();
        let (state, shift) = match previous.commands.get(from) {
            Some((first, shift)) if from > 0 => (first.before.as_ref().expect("a reading that keeps its states"), *shift),
            _ => (previous.begins.as_ref().expect("a reading that keeps its states"), 0),
        };
        fe.file.rewind(state.mark.moved(shift));
        fe.restore(&state.parsers);
        fs.frames = state.frames.clone();
        fs.macros = state.macros.clone();
        fs.scopes.next = state.next;
        fs.exporting = state.exporting;
        fs.namespaces = (*state.namespaces).clone();
        fs.interface = (*state.interface).clone();
        for c in &state.interface.consts {
            fs.made.push(c.name);
            fs.env.add(c.clone());
        }
        *tried = (*state.tried).clone();
        (self.namespaces, self.interface) = (state.namespaces.clone(), state.interface.clone());
    }

    /// The reader is before a command, or at the end.  Whether what is left is taken from the reading before.
    pub(super) fn before(&mut self, fs: &FileState, fe: &Frontend, tried: &BTreeSet<u32>) -> bool {
        // What only grows is shared with the state before while it has not.
        if self.namespaces.len() != fs.namespaces.len() {
            self.namespaces = Arc::new(fs.namespaces.clone());
        }
        if !self.interface.as_long_as(&fs.interface) {
            self.interface = Arc::new(fs.interface.clone());
        }
        let tried = match &self.before {
            Some(state) if state.tried.len() == tried.len() => state.tried.clone(),
            _ => match self.commands.last() {
                Some((c, _)) if c.before.as_ref().is_some_and(|b| b.tried.len() == tried.len()) => c.before.as_ref().expect("a state").tried.clone(),
                _ => Arc::new(tried.clone()),
            },
        };
        let state = ReadState {
            mark: fe.file.mark(),
            parsers: fe.save(),
            frames: fs.frames.clone(),
            macros: fs.macros.clone(),
            next: fs.scopes.next,
            exporting: fs.exporting,
            namespaces: self.namespaces.clone(),
            interface: self.interface.clone(),
            tried,
        };
        if self.begins.is_none() {
            self.begins = match &self.previous {
                Some((previous, _)) => previous.begins.clone(),
                None => Some(state.clone()),
            };
        }
        if let Some((previous, edit)) = &self.previous {
            let at = state.mark.at() as i64 - edit.shift;
            if at >= edit.rest as i64
                && let Ok(i) = previous.commands.binary_search_by_key(&at, |(c, shift)| c.command.start as i64 + shift)
                && previous.commands[i].0.before.as_ref().is_some_and(|before| state.same(before))
            {
                self.commands.extend(previous.commands[i..].iter().map(|(c, shift)| (c.clone(), shift + edit.shift)));
                self.tail = Some((previous.tail.0.clone(), previous.tail.1 + edit.shift));
                self.interface = previous.interface.clone();
                return true;
            }
        }
        self.before = Some(state);
        false
    }

    /// The command read from the state [`Again::before`] saw.
    pub(super) fn read(&mut self, mut command: Command, notes: Vec<Note>) {
        command.notes = 0..notes.len();
        self.read += 1;
        let before = self.before.take();
        // A command before the edit that reads as it did is the one it was.
        if let Some((previous, edit)) = &self.previous
            && let Some((then, 0)) = previous.commands.get(self.commands.len())
            && (then.command.end as usize) < edit.same
            && (then.command.start, then.command.end) == (command.start, command.end)
            && then.notes.len() == notes.len()
            && then.command.stx == command.stx
        {
            self.commands.push((then.clone(), 0));
            return;
        }
        self.commands.push((Arc::new(ReadCommand { before, command, notes }), 0));
    }

    pub(super) fn finish(self, reading: ReadingOf, fs: &FileState, tail: Vec<Note>) -> Reading {
        let interface = if self.tail.is_some() || self.interface.as_long_as(&fs.interface) { self.interface } else { Arc::new(fs.interface.clone()) };
        let ReadingOf { module, text, is_module, header, known, view, header_notes } = reading;
        Reading { module, text, is_module, header, known, view, header_notes, header_end: self.header_end, begins: self.begins, commands: self.commands, interface, tail: self.tail.unwrap_or((tail, 0)), read: self.read }
    }
}

/// What a reading is of.
pub(super) struct ReadingOf {
    pub module: Name,
    pub text: Arc<str>,
    pub is_module: bool,
    pub header: crate::parse::stx::Stx,
    pub known: usize,
    pub view: View,
    pub header_notes: Vec<Note>,
}

impl Interface {
    /// Whether nothing was added to one that is not in the other.
    fn as_long_as(&self, other: &Interface) -> bool {
        let lengths = |i: &Interface| (i.imports.len(), i.entries.len(), i.consts.len(), i.macros.len(), i.elabs.len(), i.aliases.len(), i.namespaces.len());
        lengths(self) == lengths(other)
    }
}

impl ReadState {
    /// Whether a command read in one of the states is read the same in the other: the two come from one reading, and
    /// what they are made of is shared where it is the same.
    fn same(&self, other: &ReadState) -> bool {
        self.mark.same_but_for_place(&other.mark)
            && self.parsers.same(&other.parsers)
            && self.frames.len() == other.frames.len()
            && self.frames.iter().zip(&other.frames).all(|(a, b)| a.header == b.header && a.ns == b.ns && a.hygiene == b.hygiene && a.public == b.public && (Arc::ptr_eq(&a.opens, &b.opens) || a.opens == b.opens))
            && self.macros.same(&other.macros)
            && self.next == other.next
            && self.exporting == other.exporting
            && (Arc::ptr_eq(&self.namespaces, &other.namespaces) || self.namespaces == other.namespaces)
            && Arc::ptr_eq(&self.interface, &other.interface)
            && (Arc::ptr_eq(&self.tried, &other.tried) || self.tried == other.tried)
    }
}
