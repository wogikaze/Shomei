//! What an elaboration read of the environment (`architecture/pipeline.md`, the read set).
//!
//! A declaration that is elaborated before the declarations ahead of it are all there (one of them is still with
//! the host) stands when what it read is not what arrives later: the names it looked up, found or not; the classes
//! it searched instances of; the namespaces it asked about.  The record is kept for the thread while it is asked
//! for ([`begin`], [`take`]); the lookups note what they are asked ([`name`], [`class`], [`namespace`]).
use crate::name::Name;
use rustc_hash::FxHashSet;
use std::cell::{Cell, RefCell};

/// What one elaboration read.
#[derive(Clone, Debug, Default)]
pub struct ReadSet {
    /// The names of constants looked up, found or not.
    pub names: FxHashSet<Name>,
    /// The classes instances were searched of.
    pub classes: FxHashSet<Name>,
    /// The classes behind the answers taken from an earlier search, as the two bits of each
    /// ([`class_bits_of`]): all bits when an answer does not say.
    pub class_bits: u64,
    /// The names asked whether they are namespaces.
    pub namespaces: FxHashSet<Name>,
}

/// What arrived in the environment: constants, with what is registered about them.
#[derive(Clone, Debug, Default)]
pub struct Arrived {
    pub names: FxHashSet<Name>,
    pub classes: FxHashSet<Name>,
    /// The bits of `classes`, each class's two.
    pub class_bits: Vec<u64>,
    pub namespaces: FxHashSet<Name>,
    /// Something arrived whose reach is not told by a name or a class (a unification hint, an instance of a class
    /// that is not known): everything read may be about it.
    pub everything: bool,
}

impl Arrived {
    pub fn is_empty(&self) -> bool {
        !self.everything && self.names.is_empty() && self.classes.is_empty() && self.namespaces.is_empty()
    }
}

impl ReadSet {
    fn add(&mut self, other: &ReadSet) {
        self.names.extend(other.names.iter().copied());
        self.classes.extend(other.classes.iter().copied());
        self.class_bits |= other.class_bits;
        self.namespaces.extend(other.namespaces.iter().copied());
    }

    /// Whether what was read may be about what arrived.
    pub fn meets(&self, arrived: &Arrived) -> bool {
        arrived.everything
            || self.names.iter().any(|n| arrived.names.contains(n))
            || self.classes.iter().any(|c| arrived.classes.contains(c))
            || arrived.class_bits.iter().any(|&bits| self.class_bits & bits == bits)
            || self.namespaces.iter().any(|n| arrived.namespaces.contains(n))
    }
}

/// The two bits that stand for a class in a mask of classes, from the hash Lean gives its name (the mask the
/// instance search keeps of the classes behind an answer).
pub fn class_bits_of(lean_hash: u64) -> u64 {
    let h = lean_hash.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (1u64 << (h >> 58)) | (1u64 << ((h >> 52) & 63))
}

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static READS: RefCell<ReadSet> = RefCell::new(ReadSet::default());
    /// What was read before the last [`cut`].
    static BEFORE: RefCell<ReadSet> = RefCell::new(ReadSet::default());
}

/// Start recording what is read on this thread, from nothing.
pub fn begin() {
    READS.with(|r| *r.borrow_mut() = ReadSet::default());
    BEFORE.with(|r| *r.borrow_mut() = ReadSet::default());
    ON.with(|on| on.set(true));
}

/// Stop recording: what was read since [`begin`].
pub fn take() -> ReadSet {
    ON.with(|on| on.set(false));
    let mut all = BEFORE.with(|r| std::mem::take(&mut *r.borrow_mut()));
    READS.with(|r| all.add(&std::mem::take(&mut *r.borrow_mut())));
    all
}

/// What was read since the last cut (or [`begin`]), for a part of the elaboration that may be taken over by a later
/// one: whoever takes it over notes the same ([`note_all`]).  It stays among what is recorded.
pub fn cut() -> ReadSet {
    let part = READS.with(|r| std::mem::take(&mut *r.borrow_mut()));
    BEFORE.with(|r| r.borrow_mut().add(&part));
    part
}

/// All of `reads` was read, in an elaboration that is taken over.
pub fn note_all(reads: &ReadSet) {
    note(|r| r.add(reads));
}

#[inline]
fn note(f: impl FnOnce(&mut ReadSet)) {
    if ON.with(Cell::get) {
        READS.with(|r| f(&mut r.borrow_mut()));
    }
}

/// A constant was looked up by name.
#[inline]
pub fn name(n: Name) {
    note(|r| {
        r.names.insert(n);
    });
}

/// Instances of a class were searched.
#[inline]
pub fn class(n: Name) {
    note(|r| {
        r.classes.insert(n);
    });
}

/// An answer of an earlier search was taken: the classes behind it, as a mask.
#[inline]
pub fn class_bits(bits: u64) {
    note(|r| r.class_bits |= bits);
}

/// A name was asked whether it is a namespace.
#[inline]
pub fn namespace(n: Name) {
    note(|r| {
        r.namespaces.insert(n);
    });
}
