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

    impl<T> Obj<T> {
        pub fn borrow(&self) -> Ref<'_, T> {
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

    /// A borrowed Lean object.  None exists.
    pub struct Ref<'a, T = ()>(std::convert::Infallible, PhantomData<&'a T>);

    impl<T> Ref<'_, T> {
        pub fn array_size(&self) -> usize {
            match self.0 {}
        }
        pub fn addr(&self) -> usize {
            match self.0 {}
        }
        pub fn to_owned(&self) -> Obj<T> {
            match self.0 {}
        }
    }

    /// Give the runtime's unused small objects back to the allocator; how many.  There is no runtime.
    pub fn release_unused_small_objects() -> usize {
        0
    }
}

pub mod views {
    pub struct Expr;
    pub struct MessageData;
    pub struct Syntax;
    pub struct DefEqContext;
    pub struct Name;
    pub struct Options;
    pub struct OpenDecl;
    pub struct InfoTree;
}

pub mod view {
    pub struct Opt<T>(std::marker::PhantomData<T>);
    pub struct List<T>(std::marker::PhantomData<T>);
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

pub mod name {
    //! Lean's hashes of strings and of pairs.

    pub fn string_hash(s: &[u8]) -> u64 {
        murmur_hash_64a(s, 11)
    }

    pub fn murmur_hash_64a(key: &[u8], seed: u64) -> u64 {
        let m: u64 = 0xc6a4a7935bd1e995;
        let r = 47;
        let len = key.len();
        let mut h: u64 = seed ^ (len as u64).wrapping_mul(m);
        let nblocks = len / 8;
        for i in 0..nblocks {
            let mut k = u64::from_le_bytes(key[i * 8..i * 8 + 8].try_into().unwrap());
            k = k.wrapping_mul(m);
            k ^= k >> r;
            k = k.wrapping_mul(m);
            h ^= k;
            h = h.wrapping_mul(m);
        }
        let tail = &key[nblocks * 8..];
        let rem = len & 7;
        if rem >= 7 { h ^= (tail[6] as u64) << 48; }
        if rem >= 6 { h ^= (tail[5] as u64) << 40; }
        if rem >= 5 { h ^= (tail[4] as u64) << 32; }
        if rem >= 4 { h ^= (tail[3] as u64) << 24; }
        if rem >= 3 { h ^= (tail[2] as u64) << 16; }
        if rem >= 2 { h ^= (tail[1] as u64) << 8; }
        if rem >= 1 {
            h ^= tail[0] as u64;
            h = h.wrapping_mul(m);
        }
        h ^= h >> r;
        h = h.wrapping_mul(m);
        h ^= h >> r;
        h
    }

    /// Lean's `mixHash` (`lean_uint64_mix_hash`, `hash(u64, u64)` of `runtime/hash.h`).
    pub fn mix_hash(mut h: u64, mut k: u64) -> u64 {
        let m: u64 = 0xc6a4a7935bd1e995;
        let r = 47;
        k = k.wrapping_mul(m);
        k ^= k >> r;
        k ^= m;
        h ^= k;
        h = h.wrapping_mul(m);
        h
    }
}
