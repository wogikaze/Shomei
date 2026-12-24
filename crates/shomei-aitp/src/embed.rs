//! Embedding the kernel in a process that grows an environment one
//! declaration at a time.
//!
//! - A [`Base`] is a frozen environment (the dependencies), shared by all
//!   threads.
//! - A [`Snapshot`] is a base plus an immutable list of accepted
//!   declarations.  Cloning or extending one never changes another: any
//!   number of continuations can branch from the same snapshot in constant
//!   time.
//! - A [`Session`] is a kernel positioned at a snapshot.  It checks a
//!   declaration against that snapshot and, when asked to, moves on to the
//!   snapshot extended by it.  A session follows its snapshot cheaply when
//!   the target extends the current position, and rebuilds itself from the
//!   base otherwise.
//!
//! Declarations travel as [`Bundle`]s: self-contained lean4export records
//! (the names, levels and terms a declaration needs, then the declaration).
//!
//! A session belongs to the thread that created it (the kernel's name and
//! level tables are thread-local layers over the base's), and a thread works
//! with sessions of one base at a time.  Checking recurses deeply on large
//! terms: run sessions on threads with a large stack ([`STACK_SIZE`]).

use crate::{
    error::{Error, Result},
    kernel::{Kernel, Seed},
    reader::{
        export::Export,
        json::{self, Value},
    },
};
use std::{io::BufRead, sync::Arc};

/// The stack size the kernel expects of a thread that checks declarations.
pub const STACK_SIZE: usize = 1 << 30;

/// Run `f` on a new thread with the stack the kernel expects.
pub fn with_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(STACK_SIZE)
            .spawn_scoped(scope, f)
            .expect("spawn a kernel thread")
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

fn meta() -> Value {
    json::from_slice(br#"{"format":{"version":"3.1.0"}}"#).expect("the header is well formed")
}

/// Feed the records of `bytes` to `kernel` through `export`.
/// Returns the number of declarations added before the first error.
fn feed(kernel: &mut Kernel, export: &mut Export, bytes: &[u8]) -> (usize, Result<()>) {
    let mut added = 0;
    for line in bytes.split(|&b| b == b'\n') {
        let line = line.trim_ascii();
        if line.is_empty() {
            continue;
        }
        let outcome = match export.scan_and_apply(kernel, line) {
            Some(outcome) => outcome,
            None => match json::from_slice(line) {
                Ok(value) if value.get("meta").is_some() => continue,
                Ok(value) => export.record(kernel, value),
                Err(e) => Err(Error::new(format!("invalid export record: {e}"))),
            },
        };
        match outcome {
            Ok(true) => added += 1,
            Ok(false) => {}
            Err(e) => return (added, Err(e)),
        }
    }
    (added, Ok(()))
}

/// A frozen environment that snapshots and sessions build on.
pub struct Base {
    seed: Seed,
    next_order: u32,
    declarations: usize,
}

// SAFETY: a `Seed` is what the kernel's own checker threads share: frozen
// tables and an arena that is never written again.
unsafe impl Send for Base {}
unsafe impl Sync for Base {}

/// Whether the declarations of an input are checked or taken as checked
/// before.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Trust {
    /// Check every declaration.
    Check,
    /// Register the declarations without checking them.
    Trusted,
}

impl Base {
    /// The empty environment.
    pub fn empty() -> Arc<Self> {
        let mut kernel = Kernel::default();
        let (seed, next_order) = kernel.embed_seed();
        Arc::new(Self { seed, next_order, declarations: 0 })
    }

    /// The environment of a lean4export stream.
    ///
    /// Must be called on a thread with a large stack ([`with_stack`]).
    pub fn from_ndjson(mut input: impl BufRead, trust: Trust) -> Result<Arc<Self>> {
        let mut kernel = Kernel::default();
        kernel.set_trusted(trust == Trust::Trusted);
        let mut export: Option<Export> = None;
        let mut line = Vec::new();
        let mut declarations = 0;
        loop {
            line.clear();
            let n = input.read_until(b'\n', &mut line).map_err(|e| Error::new(e.to_string()))?;
            if n == 0 {
                break;
            }
            let text = line.trim_ascii();
            if text.is_empty() {
                continue;
            }
            let Some(export) = export.as_mut() else {
                let value: Value =
                    json::from_slice(text).map_err(|e| Error::new(format!("invalid export header: {e}")))?;
                let Some(m) = value.get("meta") else {
                    return Err(Error::new("the export does not start with a header".into()));
                };
                export = Some(Export::new(m, false)?);
                continue;
            };
            let (added, outcome) = feed(&mut kernel, export, text);
            outcome?;
            declarations += added;
        }
        if export.is_none() {
            return Err(Error::new("the export is empty".into()));
        }
        kernel.set_trusted(false);
        let (seed, next_order) = kernel.embed_seed();
        Ok(Arc::new(Self { seed, next_order, declarations }))
    }

    /// The number of declaration records the base was built from.
    pub fn declarations(&self) -> usize {
        self.declarations
    }
}

/// A source of the records that register an accepted bundle again, without
/// checking it, in a session that has not seen it.
///
/// A snapshot keeps this for each of its bundles instead of the records that
/// were checked.  The source may leave out what later declarations cannot
/// observe (a theorem's proof: registering the statement as an axiom is
/// enough), and may produce the records on demand from a more compact form.
pub trait Replay: Send + Sync {
    fn records(&self) -> Vec<u8>;
}

impl Replay for Arc<[u8]> {
    fn records(&self) -> Vec<u8> {
        self.to_vec()
    }
}

/// One or more declarations as self-contained lean4export records, without
/// a header.
#[derive(Clone)]
pub struct Bundle {
    records: Arc<[u8]>,
    replay: Arc<dyn Replay>,
}

impl Bundle {
    /// A bundle that is registered again from the records it is checked from.
    pub fn new(records: impl Into<Arc<[u8]>>) -> Self {
        let records: Arc<[u8]> = records.into();
        Self { replay: Arc::new(records.clone()), records }
    }

    /// A bundle with its own source for registering it again.
    pub fn with_replay(records: impl Into<Arc<[u8]>>, replay: Arc<dyn Replay>) -> Self {
        Self { records: records.into(), replay }
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.records
    }

    /// Whether the bundle holds exactly one declaration that a dry run can
    /// check without registering anything: a theorem, an axiom or an opaque
    /// constant.
    fn dry_runnable(&self) -> bool {
        let mut plain = 0;
        for line in self.records.split(|&b| b == b'\n') {
            let line = line.trim_ascii();
            if [&b"{\"thm\":"[..], b"{\"axiom\":", b"{\"opaque\":"].iter().any(|p| line.starts_with(p)) {
                plain += 1;
            } else if [&b"{\"def\":"[..], b"{\"quot\":", b"{\"inductive\":"].iter().any(|p| line.starts_with(p)) {
                return false;
            }
        }
        plain == 1
    }
}

struct Link {
    parent: Option<Arc<Link>>,
    replay: Arc<dyn Replay>,
    len: usize,
}

/// An immutable environment: a base and the declarations accepted on top of
/// it, oldest first.
#[derive(Clone)]
pub struct Snapshot {
    base: Arc<Base>,
    tail: Option<Arc<Link>>,
}

impl Snapshot {
    pub fn new(base: Arc<Base>) -> Self {
        Self { base, tail: None }
    }

    pub fn base(&self) -> &Arc<Base> {
        &self.base
    }

    /// The number of bundles on top of the base.
    pub fn len(&self) -> usize {
        self.tail.as_ref().map_or(0, |l| l.len)
    }

    pub fn is_empty(&self) -> bool {
        self.tail.is_none()
    }

    /// The snapshot extended by a bundle that was accepted on it.
    ///
    /// [`Session::check`] does this after checking.  Calling it directly
    /// records a bundle as accepted without checking it here, which is only
    /// sound for a bundle another session accepted on the same snapshot.
    pub fn extended(&self, bundle: &Bundle) -> Snapshot {
        Snapshot {
            base: self.base.clone(),
            tail: Some(Arc::new(Link {
                parent: self.tail.clone(),
                replay: bundle.replay.clone(),
                len: self.len() + 1,
            })),
        }
    }

    /// The replay sources of the bundles after the first `skip`, oldest first.
    fn replays_after(&self, skip: usize) -> Vec<Arc<dyn Replay>> {
        let mut out = Vec::with_capacity(self.len().saturating_sub(skip));
        let mut link = self.tail.as_deref();
        while let Some(l) = link {
            if l.len <= skip {
                break;
            }
            out.push(l.replay.clone());
            link = l.parent.as_deref();
        }
        out.reverse();
        out
    }

    /// The link of the prefix of this snapshot that has `len` bundles.
    fn link_at(&self, len: usize) -> Option<&Arc<Link>> {
        let mut link = self.tail.as_ref();
        while let Some(l) = link {
            if l.len == len {
                return Some(l);
            }
            link = l.parent.as_ref();
        }
        None
    }

    fn same_position(&self, other: &Snapshot) -> bool {
        Arc::ptr_eq(&self.base, &other.base)
            && match (&self.tail, &other.tail) {
                (None, None) => true,
                (Some(a), Some(b)) => Arc::ptr_eq(a, b),
                _ => false,
            }
    }

    /// Whether `other` is this snapshot extended by zero or more bundles.
    pub fn is_prefix_of(&self, other: &Snapshot) -> bool {
        if !Arc::ptr_eq(&self.base, &other.base) || self.len() > other.len() {
            return false;
        }
        match &self.tail {
            None => true,
            Some(mine) => other.link_at(mine.len).is_some_and(|theirs| Arc::ptr_eq(mine, theirs)),
        }
    }
}

/// The kernel's answer for a bundle.
#[derive(Debug, Clone)]
pub enum Verdict {
    /// Every declaration of the bundle type checks.
    Accepted,
    /// A declaration does not type check.
    Rejected(Error),
    /// The kernel used up its budget before reaching an answer.
    Undecided(Error),
}

impl Verdict {
    pub fn is_accepted(&self) -> bool {
        matches!(self, Verdict::Accepted)
    }
}

/// A kernel positioned at a snapshot.
pub struct Session {
    kernel: Kernel,
    at: Snapshot,
    /// The kernel holds declarations that are not part of `at`.
    stale: bool,
    fuel: Option<usize>,
    rebuilds: usize,
    /// The kernel's node count when its caches were last dropped.
    trimmed_at: usize,
}

impl Session {
    /// A session at `at`.
    pub fn new(at: &Snapshot) -> Result<Self> {
        let base = at.base.clone();
        let mut session = Self {
            kernel: Kernel::from_embed_seed(&base.seed, base.next_order),
            at: Snapshot::new(base),
            stale: false,
            fuel: None,
            rebuilds: 0,
            trimmed_at: 0,
        };
        session.goto(at)?;
        Ok(session)
    }

    /// The snapshot the session is positioned at.
    pub fn at(&self) -> &Snapshot {
        &self.at
    }

    /// Limit the work of one declaration check (in kernel steps); `None` is
    /// the kernel's default.
    pub fn set_fuel(&mut self, fuel: Option<usize>) {
        self.fuel = fuel;
        self.kernel.set_fuel_limit(fuel);
    }

    /// Drop the kernel's caches (see [`Session::check`] for when this
    /// happens on its own).
    pub fn trim(&mut self) {
        self.kernel.embed_trim();
        self.trimmed_at = self.kernel.node_count();
    }

    /// How many times the session rebuilt its kernel from the base.
    pub fn rebuilds(&self) -> usize {
        self.rebuilds
    }

    fn rebuild(&mut self) {
        let base = self.at.base.clone();
        self.kernel = Kernel::from_embed_seed(&base.seed, base.next_order);
        self.kernel.set_fuel_limit(self.fuel);
        self.at = Snapshot::new(base);
        self.stale = false;
        self.rebuilds += 1;
        self.trimmed_at = 0;
    }

    /// Position the session at `target`.
    ///
    /// The bundles of `target` that the session has not seen are registered
    /// without being checked again: a snapshot only holds accepted bundles.
    pub fn goto(&mut self, target: &Snapshot) -> Result<()> {
        if !Arc::ptr_eq(&self.at.base, &target.base) {
            return Err(Error::new("a session cannot move to a snapshot of another base".into()));
        }
        if !self.stale && self.at.same_position(target) {
            return Ok(());
        }
        if self.stale || !self.at.is_prefix_of(target) {
            self.rebuild();
        }
        let pending = target.replays_after(self.at.len());
        self.kernel.set_trusted(true);
        let mut outcome = Ok(());
        for replay in &pending {
            let mut export = Export::new(&meta(), false)?;
            let (_, fed) = feed(&mut self.kernel, &mut export, &replay.records());
            if fed.is_err() {
                outcome = fed;
                break;
            }
        }
        self.kernel.set_trusted(false);
        match outcome {
            Ok(()) => {
                self.at = target.clone();
                Ok(())
            }
            Err(e) => {
                self.stale = true;
                Err(e)
            }
        }
    }

    /// Check `bundle` against the session's snapshot.
    ///
    /// With `commit`, an accepted bundle extends the snapshot the session is
    /// at ([`Session::at`]).  Without it the session stays where it is: the
    /// answer is all that remains of the bundle.
    pub fn check(&mut self, bundle: &Bundle, commit: bool) -> Verdict {
        if self.stale {
            let at = self.at.clone();
            if let Err(e) = self.goto(&at) {
                return Verdict::Rejected(e);
            }
        }
        let mut export = match Export::new(&meta(), false) {
            Ok(export) => export,
            Err(e) => return Verdict::Rejected(e),
        };
        let dry = !commit && bundle.dry_runnable();
        self.kernel.set_dry_run(dry);
        self.kernel.begin_budget();
        let (_, outcome) = feed(&mut self.kernel, &mut export, bundle.as_bytes());
        self.kernel.set_dry_run(false);
        match outcome {
            Ok(()) => {
                if commit {
                    self.at = self.at.extended(bundle);
                } else if !dry {
                    self.stale = true;
                }
                Verdict::Accepted
            }
            Err(e) => {
                // A declaration that fails part way may have registered
                // constants: return to the snapshot before the next use.
                self.stale = true;
                // A check that ran out of budget may surface as any error
                // (a comparison that could not finish reads as a mismatch):
                // the budget, not the message, tells them apart.
                if self.kernel.budget_exhausted()
                    || e.message.contains("kernel resource limit")
                    || e.message.contains("kernel recursion limit")
                {
                    Verdict::Undecided(e)
                } else {
                    Verdict::Rejected(e)
                }
            }
        }
    }
}
