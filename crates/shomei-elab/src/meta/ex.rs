//! The elaborator's exceptions. An exception is opaque: the catchable ones (`Caught`) are read by taking the
//! exception apart with [`Ex::into_caught`], which hands back a runtime exception ([`Runtime`]: a resource limit or an
//! interrupt) as a value of its own, as Lean's `try … catch` lets those through. A runtime exception is armed until one
//! of the places that end it consumes it ([`Runtime::into_parts`] at the boundary into Lean code, [`Runtime::report`]
//! in the command's error log, [`Ex::catch_runtime`] in a native `tryCatchRuntimeEx`); one dropped otherwise is
//! a swallow, which the next limit check or the command's end raises again and [`take_swallowed`] counts. A step that
//! cannot fail leaves one to the next limit check deliberately ([`Runtime::defer`]).
use super::ErrMsg;
use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicU64, Ordering};

/// A catchable exception: what Lean's `try … catch` catches.
#[derive(Debug, Clone)]
pub enum Caught {
    Error(ErrMsg),
    /// Elaboration must wait for more information (Lean's `postpone`).
    Postpone,
    /// Unification is stuck on an unassigned metavariable (`isDefEqStuck`).
    Stuck,
    /// An unbound identifier to bind as an implicit argument (Lean's `autoBoundImplicitLocal`).
    AutoBound(crate::name::Name),
    /// The command stopped after logging its errors (Lean's `throwAbortCommand`), which fail it at its end.
    Abort,
    /// A term's elaboration stopped after logging its errors (Lean's `throwAbortTerm`): `sorry` under `errToSorry`.
    AbortTerm,
    /// Stop the current tactic sequence after logging errors (Lean’s `throwAbortTactic`).
    AbortTactic,
    /// No native elaborator of a term's kind applies (Lean's `throwUnsupportedSyntax` from its builtin
    /// elaborators): the term goes on to its macros and Lean's elaborators, outside `errToSorry`.
    UnsupportedSyntax,
    Internal(crate::elab::lean_meta::InternalException),
}

/// The limit of a runtime exception.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuntimeLimit {
    /// `maxRecDepth` (`throwMaxRecDepthAt`).
    RecDepth,
    /// `maxHeartbeats` or `synthInstance.maxHeartbeats` (`throwMaxHeartbeat`).
    Heartbeats,
    /// A cancellation (`throwInterruptException`).
    Interrupt,
}

impl RuntimeLimit {
    /// The tag of a limit's message (`Exception.isMaxRecDepth`, `isMaxHeartbeat`); an interrupt is an internal
    /// exception.
    pub fn tag(self) -> Option<&'static str> {
        match self {
            RuntimeLimit::RecDepth => Some("runtime.maxRecDepth"),
            RuntimeLimit::Heartbeats => Some("runtime.maxHeartbeats"),
            RuntimeLimit::Interrupt => None,
        }
    }
}

/// What a runtime exception holds: a limit's message, or an interrupt's Lean exception.
#[derive(Debug)]
pub enum RuntimeParts {
    Limit(RuntimeLimit, ErrMsg),
    Interrupt(crate::elab::lean_meta::InternalException),
}

impl RuntimeParts {
    fn limit(&self) -> RuntimeLimit {
        match self {
            RuntimeParts::Limit(limit, _) => *limit,
            RuntimeParts::Interrupt(_) => RuntimeLimit::Interrupt,
        }
    }
}

impl Caught {
    /// The exception, to raise.
    pub fn raise(self) -> Ex {
        Ex(Repr::Caught(self))
    }
}

/// A runtime exception: armed until consumed. Not `Clone`: there is one of it, and it ends once.
pub struct Runtime {
    parts: Option<RuntimeParts>,
}

thread_local! {
    /// The runtime exception the running fiber dropped without consuming it, which its next limit check raises again.
    /// A fiber switch exchanges it with the next fiber's ([`swap_pending`]).
    static PENDING: RefCell<Option<RuntimeParts>> = const { RefCell::new(None) };
    /// Whether `PENDING` holds one: what the limit checks read.
    static HAS_PENDING: Cell<bool> = const { Cell::new(false) };
}

/// A suspended fiber's swallowed runtime exception, to raise when it runs again.
#[derive(Default)]
pub struct Pending(Option<RuntimeParts>);

/// Exchange the running fiber's swallowed runtime exception with `other`'s: at a switch between fibers, so that a
/// swallow is raised in the fiber that made it.
pub fn swap_pending(other: &mut Pending) {
    PENDING.with(|p| std::mem::swap(&mut *p.borrow_mut(), &mut other.0));
    HAS_PENDING.with(|h| h.set(PENDING.with(|p| p.borrow().is_some())));
}

fn take_parts() -> Option<RuntimeParts> {
    if !has_pending() {
        return None;
    }
    HAS_PENDING.with(|h| h.set(false));
    PENDING.with(|p| p.borrow_mut().take())
}

/// The runtime exceptions dropped without being consumed since [`take_swallowed`], on any thread: a module's row reads
/// them after its elaboration, so swallows of work that outlives the module (a task still running) count in a later
/// module's.
static SWALLOWED: AtomicU64 = AtomicU64::new(0);

/// The runtime exceptions deferred since [`take_deferred`].
static DEFERRED: AtomicU64 = AtomicU64::new(0);

impl Runtime {
    /// The exception of a limit, with its message.
    pub fn limit(limit: RuntimeLimit, msg: impl Into<ErrMsg>) -> Self {
        debug_assert!(limit != RuntimeLimit::Interrupt, "an interrupt is Lean's internal exception");
        Runtime { parts: Some(RuntimeParts::Limit(limit, msg.into())) }
    }
    /// An interrupt, Lean's exception.
    pub fn interrupt(ex: crate::elab::lean_meta::InternalException) -> Self {
        Runtime { parts: Some(RuntimeParts::Interrupt(ex)) }
    }
    fn parts(&self) -> &RuntimeParts {
        self.parts.as_ref().expect("an armed runtime exception")
    }
    pub fn kind(&self) -> RuntimeLimit {
        self.parts().limit()
    }
    /// The exception, to raise (armed still).
    pub fn raise(self) -> Ex {
        Ex(Repr::Runtime(self))
    }
    /// A limit's message (an interrupt's is Lean's).
    pub fn message(&self) -> Option<&ErrMsg> {
        match self.parts() {
            RuntimeParts::Limit(_, msg) => Some(msg),
            RuntimeParts::Interrupt(_) => None,
        }
    }
    fn disarm(mut self) -> RuntimeParts {
        self.parts.take().expect("an armed runtime exception")
    }
    /// Consumed at the boundary, which raises it into Lean code as Lean's exception.
    pub(crate) fn into_parts(self) -> RuntimeParts {
        self.disarm()
    }
    /// Consumed by a report of the exception (the command's error log, Lean's `logException`; a failure's text): a
    /// limit as its error, an interrupt as Lean's internal exception.
    pub fn report(self) -> Caught {
        match self.disarm() {
            RuntimeParts::Limit(_, msg) => Caught::Error(msg),
            RuntimeParts::Interrupt(ex) => Caught::Internal(ex),
        }
    }
    /// Consumed by a step that cannot fail, which leaves it to the next limit check as the engine leaves a spent
    /// budget (`hb.timeout`): raised there, counted apart from swallows ([`take_deferred`]). Its one use is
    /// `Meta::local_instance_class`, under the infallible `push_local`.
    pub(crate) fn defer(self) {
        DEFERRED.fetch_add(1, Ordering::Relaxed);
        let parts = self.disarm();
        PENDING.with(|p| {
            let mut p = p.borrow_mut();
            if p.is_none() {
                *p = Some(parts);
            }
        });
        HAS_PENDING.with(|h| h.set(true));
    }
    /// Consumed by a native `tryCatchRuntimeEx`, whose handler takes a limit: handled when dropped, the same exception
    /// when rethrown. An interrupt goes on, as Lean's does.
    pub fn catch_runtime(self) -> Result<Disarmed, Runtime> {
        match self.parts() {
            RuntimeParts::Interrupt(_) => Err(self),
            RuntimeParts::Limit(..) => match self.disarm() {
                RuntimeParts::Limit(limit, msg) => Ok(Disarmed(limit, msg)),
                RuntimeParts::Interrupt(_) => unreachable!("a limit"),
            },
        }
    }
}

/// A runtime limit a native `tryCatchRuntimeEx` caught: dropped, it is handled; [`Disarmed::rethrow`] raises it again
/// as the runtime exception it was, as Lean's handler's `throw e` does.
#[derive(Debug)]
pub struct Disarmed(RuntimeLimit, ErrMsg);

impl Disarmed {
    pub fn kind(&self) -> RuntimeLimit {
        self.0
    }
    pub fn message(&self) -> &ErrMsg {
        &self.1
    }
    pub fn rethrow(self) -> Ex {
        Runtime { parts: Some(RuntimeParts::Limit(self.0, self.1)) }.raise()
    }
}

/// What a native `tryCatchRuntimeEx` caught: a catchable exception or a runtime limit.
#[derive(Debug)]
pub enum Handled {
    Caught(Caught),
    Limit(Disarmed),
}

impl Handled {
    /// The exception raised again as it was: a limit still a runtime exception.
    pub fn rethrow(self) -> Ex {
        match self {
            Handled::Caught(c) => c.raise(),
            Handled::Limit(d) => d.rethrow(),
        }
    }
    /// The exception as its report (Lean's `logException`) reads it: a limit as its error.
    pub fn report(self) -> Caught {
        match self {
            Handled::Caught(c) => c,
            Handled::Limit(d) => Caught::Error(d.1),
        }
    }
}

impl Drop for Runtime {
    fn drop(&mut self) {
        let Some(parts) = self.parts.take() else { return };
        // A swallow: raised again at the next limit check, and counted.
        SWALLOWED.fetch_add(1, Ordering::Relaxed);
        PENDING.with(|p| {
            let mut p = p.borrow_mut();
            if p.is_none() {
                *p = Some(parts);
            }
        });
        HAS_PENDING.with(|h| h.set(true));
        if cfg!(any(test, debug_assertions)) && !std::thread::panicking() {
            panic!("a runtime exception was dropped without being propagated or consumed");
        }
    }
}

impl std::fmt::Debug for Runtime {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.parts {
            Some(parts) => write!(f, "Runtime({parts:?})"),
            None => f.write_str("Runtime(consumed)"),
        }
    }
}

/// The runtime exception a swallow left pending, armed again: the limit checks raise it.
pub fn take_pending() -> Option<Runtime> {
    take_parts().map(|parts| Runtime { parts: Some(parts) })
}

/// Whether a swallowed runtime exception waits to be raised again.
pub fn has_pending() -> bool {
    HAS_PENDING.with(Cell::get)
}

/// `r`, ended as a runtime exception swallowed while computing it would have ended it: the region's end (a command's)
/// raises a pending swallow again. A runtime exception `r` ends with already stands for it.
pub fn raise_pending<T>(r: R<T>) -> R<T> {
    let Some(parts) = take_parts() else { return r };
    match r {
        Err(ex) if ex.is_runtime() => Err(ex),
        _ => Err(Runtime { parts: Some(parts) }.raise()),
    }
}

/// The runtime exceptions deferred ([`Runtime::defer`]) since the last call.
pub fn take_deferred() -> u64 {
    DEFERRED.swap(0, Ordering::Relaxed)
}

/// The runtime exceptions swallowed since the last call.
pub fn take_swallowed() -> u64 {
    SWALLOWED.swap(0, Ordering::Relaxed)
}

enum Repr {
    Caught(Caught),
    Runtime(Runtime),
}

/// An exception. Opaque: [`Ex::into_caught`] takes it apart, the queries read it.
pub struct Ex(Repr);

pub type R<T> = Result<T, Ex>;

impl Ex {
    pub fn error(msg: impl Into<ErrMsg>) -> Ex { Ex(Repr::Caught(Caught::Error(msg.into()))) }
    pub fn postpone() -> Ex { Ex(Repr::Caught(Caught::Postpone)) }
    pub fn stuck() -> Ex { Ex(Repr::Caught(Caught::Stuck)) }
    pub fn auto_bound(n: crate::name::Name) -> Ex { Ex(Repr::Caught(Caught::AutoBound(n))) }
    pub fn abort() -> Ex { Ex(Repr::Caught(Caught::Abort)) }
    pub fn abort_term() -> Ex { Ex(Repr::Caught(Caught::AbortTerm)) }
    pub fn abort_tactic() -> Ex { Ex(Repr::Caught(Caught::AbortTactic)) }
    pub fn unsupported_syntax() -> Ex { Ex(Repr::Caught(Caught::UnsupportedSyntax)) }
    pub fn internal(e: crate::elab::lean_meta::InternalException) -> Ex { Ex(Repr::Caught(Caught::Internal(e))) }

    /// A failure of the Lean runtime as an error, for `map_err`.
    pub fn trap(crate::lean_rt::interp::Trap(text): crate::lean_rt::interp::Trap) -> Ex {
        Ex::error(text)
    }

    /// The catchable exception, or the runtime exception to propagate or consume.
    pub fn into_caught(self) -> Result<Caught, Runtime> {
        match self.0 {
            Repr::Caught(c) => Ok(c),
            Repr::Runtime(r) => Err(r),
        }
    }

    /// Lean's `tryCatchRuntimeEx`: the exception, a runtime limit included, for the handler; an interrupt goes on.
    pub fn catch_runtime(self) -> Result<Handled, Ex> {
        match self.0 {
            Repr::Caught(c) => Ok(Handled::Caught(c)),
            Repr::Runtime(r) => r.catch_runtime().map(Handled::Limit).map_err(Runtime::raise),
        }
    }

    /// The catchable exception, read.
    pub fn caught(&self) -> Option<&Caught> {
        match &self.0 {
            Repr::Caught(c) => Some(c),
            Repr::Runtime(_) => None,
        }
    }

    /// Lean's `Exception.isRuntime` or `isInterrupt`: what `try … catch` lets through.
    pub fn is_runtime(&self) -> bool {
        matches!(self.0, Repr::Runtime(_))
    }
    pub fn runtime_kind(&self) -> Option<RuntimeLimit> {
        match &self.0 {
            Repr::Runtime(r) => Some(r.kind()),
            Repr::Caught(_) => None,
        }
    }
    /// The message of an error, or of a runtime limit.
    pub fn message(&self) -> Option<&ErrMsg> {
        match &self.0 {
            Repr::Caught(Caught::Error(msg)) => Some(msg),
            Repr::Runtime(r) => r.message(),
            Repr::Caught(_) => None,
        }
    }
    /// A copy of the exception, to show (a trace): a runtime exception as what reporting it gives.
    pub fn shown(&self) -> Caught {
        match &self.0 {
            Repr::Caught(c) => c.clone(),
            Repr::Runtime(r) => match r.parts() {
                RuntimeParts::Limit(_, msg) => Caught::Error(msg.clone()),
                RuntimeParts::Interrupt(ex) => Caught::Internal(ex.clone()),
            },
        }
    }
    /// The message of an error or of a runtime limit, to change.
    pub(crate) fn message_mut(&mut self) -> Option<&mut ErrMsg> {
        match &mut self.0 {
            Repr::Caught(Caught::Error(msg)) => Some(msg),
            Repr::Runtime(Runtime { parts: Some(RuntimeParts::Limit(_, msg)) }) => Some(msg),
            _ => None,
        }
    }
    /// The message of a catchable error.
    pub fn error_msg(&self) -> Option<&ErrMsg> {
        match &self.0 {
            Repr::Caught(Caught::Error(msg)) => Some(msg),
            _ => None,
        }
    }
    /// The message of an error, or of a runtime limit consumed as a report of it ([`Runtime::report`]); or the
    /// exception.
    pub fn report_message(self) -> Result<ErrMsg, Ex> {
        match self.0 {
            Repr::Caught(Caught::Error(msg)) => Ok(msg),
            Repr::Runtime(r) if r.kind() != RuntimeLimit::Interrupt => match r.report() {
                Caught::Error(msg) => Ok(msg),
                _ => unreachable!("a limit's report is its error"),
            },
            repr => Err(Ex(repr)),
        }
    }
    /// The message of a catchable error, or the exception.
    pub fn into_error(self) -> Result<ErrMsg, Ex> {
        match self.0 {
            Repr::Caught(Caught::Error(msg)) => Ok(msg),
            repr => Err(Ex(repr)),
        }
    }
    pub fn is_error(&self) -> bool { matches!(self.0, Repr::Caught(Caught::Error(_))) }
    pub fn is_postpone(&self) -> bool { matches!(self.0, Repr::Caught(Caught::Postpone)) }
    pub fn is_stuck(&self) -> bool { matches!(self.0, Repr::Caught(Caught::Stuck)) }
    pub fn is_abort(&self) -> bool { matches!(self.0, Repr::Caught(Caught::Abort)) }
    pub fn is_abort_term(&self) -> bool { matches!(self.0, Repr::Caught(Caught::AbortTerm)) }
    pub fn is_abort_tactic(&self) -> bool { matches!(self.0, Repr::Caught(Caught::AbortTactic)) }
    pub fn is_unsupported_syntax(&self) -> bool { matches!(self.0, Repr::Caught(Caught::UnsupportedSyntax)) }
    pub fn is_auto_bound(&self) -> bool { matches!(self.0, Repr::Caught(Caught::AutoBound(_))) }
    /// The identifier of an auto-bound exception.
    pub fn auto_bound_name(&self) -> Option<crate::name::Name> {
        match &self.0 {
            Repr::Caught(Caught::AutoBound(n)) => Some(*n),
            _ => None,
        }
    }
    pub fn is_interrupt(&self) -> bool { self.runtime_kind() == Some(RuntimeLimit::Interrupt) }
    pub fn is_internal(&self) -> bool { matches!(self.0, Repr::Caught(Caught::Internal(_))) }
}

impl std::fmt::Debug for Ex {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.0 {
            Repr::Caught(c) => std::fmt::Debug::fmt(c, f),
            Repr::Runtime(r) => std::fmt::Debug::fmt(r, f),
        }
    }
}

/// Lean's `try x catch e => h e`: `h` takes a catchable exception; a runtime exception goes through.
pub fn catch<T>(r: R<T>, h: impl FnOnce(Caught) -> R<T>) -> R<T> {
    match r {
        Ok(v) => Ok(v),
        Err(ex) => h(ex.into_caught().map_err(Runtime::raise)?),
    }
}

/// Lean's `try x catch _ => return none`: a catchable exception is none, and a runtime exception goes through.
pub fn none_on_error<T>(r: R<Option<T>>) -> R<Option<T>> {
    catch(r, |_| Ok(None))
}

#[cfg(test)]
mod tests {
    use super::*;

    // Both counter reads drain the process-wide totals.
    static COUNTERS: std::sync::Mutex<()> = std::sync::Mutex::new(());

    fn limit() -> Runtime {
        Runtime::limit(RuntimeLimit::Heartbeats, "(deterministic) timeout")
    }

    #[test]
    fn catch_takes_a_catchable_exception_and_lets_a_runtime_one_through() {
        assert!(catch::<()>(Err(Ex::stuck()), |c| { assert!(matches!(c, Caught::Stuck)); Ok(()) }).is_ok());
        let through = catch::<()>(Err(limit().raise()), |_| panic!("a runtime exception is not caught"));
        let Ok(Handled::Limit(caught)) = through.unwrap_err().catch_runtime() else { panic!("a limit") };
        assert_eq!(caught.kind(), RuntimeLimit::Heartbeats);
        assert!(none_on_error::<()>(Err(Ex::error("no"))).unwrap().is_none());
    }

    #[test]
    fn a_caught_runtime_exception_rethrown_is_still_one() {
        let rethrown = limit().catch_runtime().unwrap().rethrow();
        assert_eq!(rethrown.runtime_kind(), Some(RuntimeLimit::Heartbeats));
        assert!(matches!(rethrown.into_caught().unwrap_err().report(), Caught::Error(_)));
    }

    #[test]
    fn a_fiber_switch_keeps_each_fibers_swallow() {
        let mut other = Pending(Some(RuntimeParts::Limit(RuntimeLimit::RecDepth, "deep".into())));
        swap_pending(&mut other);
        assert!(has_pending() && other.0.is_none());
        swap_pending(&mut other);
        assert!(!has_pending() && other.0.is_some());
    }

    #[test]
    fn a_swallowed_runtime_exception_fails_a_test_and_is_raised_again() {
        let _guard = COUNTERS.lock().unwrap();
        take_swallowed();
        assert!(std::panic::catch_unwind(|| drop(limit().raise())).is_err());
        assert_eq!(take_swallowed(), 1);
        assert!(has_pending());
        let raised = raise_pending(Ok(())).unwrap_err();
        assert!(!has_pending());
        assert_eq!(raised.runtime_kind(), Some(RuntimeLimit::Heartbeats));
        raised.catch_runtime().unwrap();
        // A runtime exception the region ends with already stands for the one swallowed.
        assert!(std::panic::catch_unwind(|| drop(Runtime::limit(RuntimeLimit::RecDepth, "deep"))).is_err());
        let ended = raise_pending::<()>(Err(limit().raise())).unwrap_err();
        assert!(!has_pending());
        assert_eq!(ended.into_caught().unwrap_err().catch_runtime().unwrap().kind(), RuntimeLimit::Heartbeats);
        take_swallowed();
    }

    #[test]
    fn a_deferred_runtime_exception_is_raised_at_the_next_check_and_not_a_swallow() {
        let _guard = COUNTERS.lock().unwrap();
        take_swallowed();
        take_deferred();
        limit().defer();
        assert_eq!((take_swallowed(), take_deferred()), (0, 1));
        let raised = take_pending().expect("the deferred exception").raise();
        assert_eq!(raised.runtime_kind(), Some(RuntimeLimit::Heartbeats));
        assert!(!has_pending());
        raised.into_caught().unwrap_err().catch_runtime().unwrap();
    }
}
