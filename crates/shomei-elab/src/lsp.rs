//! Cancellation of an elaboration from outside: a time it has to end by, and a flag another thread may raise.
//! The elaborator asks ([`is_cancelled`]) where it checks its step budget; what it was doing then ends like a
//! computation that ran out of budget.

use std::cell::{Cell, RefCell};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

thread_local! {
    static UNTIL: Cell<Option<Instant>> = const { Cell::new(None) };
    static FLAG: RefCell<Option<Arc<AtomicBool>>> = const { RefCell::new(None) };
    static CUT: Cell<bool> = const { Cell::new(false) };
}

/// Whether the elaboration on this thread is to stop.
pub fn is_cancelled() -> bool {
    let cancelled = UNTIL.with(|until| until.get().is_some_and(|t| Instant::now() >= t)) || FLAG.with(|flag| flag.borrow().as_ref().is_some_and(|f| f.load(Ordering::Relaxed)));
    if cancelled {
        CUT.with(|cut| cut.set(true));
    }
    cancelled
}

/// What the elaborations on this thread stop by from now on: at `until`, or when `flag` is raised.
pub fn set_limits(until: Option<Instant>, flag: Option<Arc<AtomicBool>>) {
    UNTIL.with(|u| u.set(until));
    FLAG.with(|f| *f.borrow_mut() = flag);
    CUT.with(|cut| cut.set(false));
}

/// Whether an elaboration on this thread was told to stop since the limits were set.
pub fn was_cut() -> bool {
    CUT.with(Cell::get)
}
