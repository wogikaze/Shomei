//! The stack every command runs on, and the limit that turns recursion past it into the failure of
//! the declaration being elaborated rather than an abort of the process.
use std::cell::Cell;

/// The stack of the thread every command runs on, as leap-kernel's workers have.
pub const STACK_BYTES: usize = 1 << 30;
/// The stack an elaboration may use; the rest is headroom for the recursion between two checks.
const LIMIT: usize = STACK_BYTES - (128 << 20);

thread_local! {
    static BASE: Cell<usize> = const { Cell::new(0) };
    /// The thread's own stack's base, for when its own fiber runs again.
    static THREAD_BASE: Cell<usize> = const { Cell::new(0) };
    static EXCEEDED: Cell<bool> = const { Cell::new(false) };
}

fn here() -> usize {
    let x = 0u8;
    std::hint::black_box(&x) as *const u8 as usize
}

/// Runs `f` on a thread with a `STACK_BYTES` stack, whose start is the base the limit counts from.
pub fn run<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(STACK_BYTES)
        .spawn(move || {
            BASE.with(|b| b.set(here()));
            THREAD_BASE.with(|b| b.set(here()));
            f()
        })
        .expect("worker thread")
        .join()
        .unwrap_or_else(|_| std::process::exit(101))
}

/// Whether the stack is within the limit; past it, records that it was exceeded.
pub fn ok() -> bool {
    let base = BASE.with(|b| b.get());
    if base == 0 || base.saturating_sub(here()) <= LIMIT {
        return true;
    }
    EXCEEDED.with(|e| e.set(true));
    false
}

/// Whether the limit was exceeded since the last `take_exceeded`.
pub fn exceeded() -> bool {
    EXCEEDED.with(|e| e.get())
}

/// Whether the limit was exceeded since the last call, which clears the record.
pub fn take_exceeded() -> bool {
    EXCEEDED.with(|e| e.replace(false))
}

/// Count the limit from the stack whose highest address is `top`, a task's fiber's, or (`None`) the thread's own.
pub fn switch(top: Option<usize>) {
    let base = top.unwrap_or_else(|| THREAD_BASE.with(|b| b.get()));
    BASE.with(|b| b.set(base));
}
