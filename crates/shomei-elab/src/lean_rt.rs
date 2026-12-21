//! What leap-elab's meta layer names of its runtime for interpreted Lean code.  Shomei runs no Lean code (D6):
//! objects of that runtime do not exist here, and the heartbeat counter is the only state.

pub mod obj {
    use std::cell::Cell;
    use std::marker::PhantomData;

    /// A Lean object.  None exists.
    pub struct Obj<T = ()>(std::convert::Infallible, PhantomData<T>);

    impl<T> Clone for Obj<T> {
        fn clone(&self) -> Self {
            match self.0 {}
        }
    }

    thread_local! {
        static HEARTBEATS: Cell<u64> = const { Cell::new(0) };
    }

    pub fn heartbeats() -> u64 {
        HEARTBEATS.get()
    }

    pub fn add_heartbeats(n: u64) {
        HEARTBEATS.set(HEARTBEATS.get().wrapping_add(n));
    }

    pub fn set_heartbeats(n: u64) {
        HEARTBEATS.set(n);
    }
}

pub mod views {
    pub struct Expr;
    pub struct MessageData;
    pub struct Syntax;
    pub struct DefEqContext;
}

pub mod view {
    pub struct Opt<T>(std::marker::PhantomData<T>);
}

pub mod interp {
    /// An interpreter's trap, with its text.
    pub struct Trap(pub String);
}

pub mod prims {
    pub mod sys {
        /// Monotonic time in nanoseconds.
        pub fn nanos() -> u64 {
            use std::sync::OnceLock;
            use std::time::Instant;
            static START: OnceLock<Instant> = OnceLock::new();
            START.get_or_init(Instant::now).elapsed().as_nanos() as u64
        }
    }
}
