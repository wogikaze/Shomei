//! Append-only storage shared between threads.
//!
//! `SharedVec` never moves an element once written, so readers index it
//! without taking a lock while other threads append.
//! `Slab` is the same storage with an immutable prefix (the part mapped from
//! an environment pack) in front of it.

use std::{
    alloc::{self, Layout},
    marker::PhantomData,
    ptr,
    sync::{
        Arc,
        atomic::{AtomicPtr, AtomicU32, Ordering},
    },
};

const BASE_BITS: u32 = 10;
const BASE: usize = 1 << BASE_BITS;
const CHUNKS: usize = 32 - BASE_BITS as usize + 1;

/// An append-only vector of `Copy` values with lock-free reads.
///
/// Elements live in chunks of doubling size that are never reallocated.
/// An index returned by [`SharedVec::push`] may be read from any thread that
/// learned the index through a synchronizing operation (a lock, a channel, a
/// thread join), which is how every index in this crate travels.
pub struct SharedVec<T> {
    chunks: [AtomicPtr<T>; CHUNKS],
    len: AtomicU32,
    _own: PhantomData<T>,
}

// SAFETY: elements are plain `Copy` data, written once before their index is
// published and never mutated afterwards.
unsafe impl<T: Copy + Send + Sync> Send for SharedVec<T> {}
unsafe impl<T: Copy + Send + Sync> Sync for SharedVec<T> {}

#[inline(always)]
fn locate(index: usize) -> (usize, usize) {
    let i = index + BASE;
    let k = (usize::BITS - 1 - i.leading_zeros()) as usize - BASE_BITS as usize;
    (k, i - (BASE << k))
}

#[inline(always)]
fn chunk_capacity(k: usize) -> usize {
    BASE << k
}

impl<T: Copy> Default for SharedVec<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Copy> SharedVec<T> {
    pub fn new() -> Self {
        Self {
            chunks: [const { AtomicPtr::new(ptr::null_mut()) }; CHUNKS],
            len: AtomicU32::new(0),
            _own: PhantomData,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len.load(Ordering::Acquire) as usize
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn chunk(&self, k: usize) -> *mut T {
        let p = self.chunks[k].load(Ordering::Acquire);
        if !p.is_null() {
            return p;
        }
        let layout = Layout::array::<T>(chunk_capacity(k)).expect("chunk layout");
        // SAFETY: the layout has non-zero size for every `T` stored here
        // (zero-sized types are rejected below).
        assert!(layout.size() != 0, "SharedVec does not store zero-sized types");
        let fresh = unsafe { alloc::alloc_zeroed(layout) } as *mut T;
        if fresh.is_null() {
            alloc::handle_alloc_error(layout);
        }
        match self.chunks[k].compare_exchange(
            ptr::null_mut(),
            fresh,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => fresh,
            Err(existing) => {
                // SAFETY: `fresh` was allocated above with `layout` and lost the race.
                unsafe { alloc::dealloc(fresh as *mut u8, layout) };
                existing
            }
        }
    }

    /// Append a value and return its index.
    pub fn push(&self, value: T) -> u32 {
        let index = self.len.fetch_add(1, Ordering::AcqRel);
        assert!(index != u32::MAX, "SharedVec is full");
        let (k, off) = locate(index as usize);
        let chunk = self.chunk(k);
        // SAFETY: `off < chunk_capacity(k)` by `locate`, and this slot was
        // reserved for this call alone by the `fetch_add`.
        unsafe { chunk.add(off).write(value) };
        index
    }

    /// Read the element at `index`.
    ///
    /// The index must have been returned by `push` (see the type's
    /// documentation for how it may reach another thread).
    #[inline(always)]
    pub fn get(&self, index: u32) -> T {
        let (k, off) = locate(index as usize);
        let chunk = self.chunks[k].load(Ordering::Relaxed);
        debug_assert!(!chunk.is_null(), "SharedVec index {index} was never pushed");
        debug_assert!((index as usize) < self.len());
        // SAFETY: the index came from `push`, which allocated chunk `k` and
        // wrote the slot before returning.
        unsafe { chunk.add(off).read() }
    }

    /// A reference to the element at `index`, under the contract of [`SharedVec::get`].
    #[inline(always)]
    pub fn get_ref(&self, index: u32) -> &T {
        let (k, off) = locate(index as usize);
        let chunk = self.chunks[k].load(Ordering::Relaxed);
        debug_assert!(!chunk.is_null(), "SharedVec index {index} was never pushed");
        // SAFETY: as in `get`; the slot is never written again.
        unsafe { &*chunk.add(off) }
    }
}

impl<T> Drop for SharedVec<T> {
    fn drop(&mut self) {
        for (k, slot) in self.chunks.iter_mut().enumerate() {
            let p = *slot.get_mut();
            if !p.is_null() {
                let layout = Layout::array::<T>(chunk_capacity(k)).expect("chunk layout");
                // SAFETY: allocated in `chunk` with the same layout.
                unsafe { alloc::dealloc(p as *mut u8, layout) };
            }
        }
    }
}

/// The owner of a read-only memory range that a [`Frozen`] slice points into.
pub trait Backing: Send + Sync + 'static {}
impl<T: Send + Sync + 'static> Backing for T {}

/// An immutable slice kept alive by its backing (a memory map or a `Vec`).
pub struct Frozen<T> {
    ptr: *const T,
    len: usize,
    _keep: Option<Arc<dyn Backing>>,
}

// SAFETY: the range is immutable for as long as `_keep` lives.
unsafe impl<T: Sync> Send for Frozen<T> {}
unsafe impl<T: Sync> Sync for Frozen<T> {}

impl<T> Default for Frozen<T> {
    fn default() -> Self {
        Self {
            ptr: ptr::NonNull::dangling().as_ptr(),
            len: 0,
            _keep: None,
        }
    }
}

impl<T: Send + Sync + 'static> Frozen<T> {
    pub fn from_vec(v: Vec<T>) -> Self {
        let keep = Arc::new(v);
        Self {
            ptr: keep.as_ptr(),
            len: keep.len(),
            _keep: Some(keep),
        }
    }
}

impl<T> Frozen<T> {
    /// A slice inside `keep`.
    ///
    /// # Safety
    /// `ptr..ptr + len` must be valid, aligned, initialized `T`s that stay
    /// unchanged while `keep` is alive.
    pub unsafe fn from_raw(ptr: *const T, len: usize, keep: Arc<dyn Backing>) -> Self {
        Self {
            ptr,
            len,
            _keep: Some(keep),
        }
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        // SAFETY: guaranteed by the constructors.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// An immutable prefix followed by a shared append-only tail.
pub struct Slab<T> {
    base: Frozen<T>,
    tail: SharedVec<T>,
}

impl<T: Copy> Default for Slab<T> {
    fn default() -> Self {
        Self {
            base: Frozen::default(),
            tail: SharedVec::new(),
        }
    }
}

impl<T: Copy> Slab<T> {
    pub fn with_base(base: Frozen<T>) -> Self {
        assert!(base.len() < u32::MAX as usize / 2);
        Self {
            base,
            tail: SharedVec::new(),
        }
    }

    #[inline(always)]
    pub fn base_len(&self) -> u32 {
        self.base.len() as u32
    }

    #[inline(always)]
    pub fn base(&self) -> &[T] {
        self.base.as_slice()
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.base.len() + self.tail.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn push(&self, value: T) -> u32 {
        self.base_len() + self.tail.push(value)
    }

    #[inline(always)]
    pub fn get(&self, index: u32) -> T {
        let base = self.base.as_slice();
        if (index as usize) < base.len() {
            base[index as usize]
        } else {
            self.tail.get(index - base.len() as u32)
        }
    }

    #[inline(always)]
    pub fn get_ref(&self, index: u32) -> &T {
        let base = self.base.as_slice();
        if (index as usize) < base.len() {
            &base[index as usize]
        } else {
            self.tail.get_ref(index - base.len() as u32)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn locate_covers_every_index_once() {
        let mut expected = (0usize, 0usize);
        for i in 0..(BASE * 9) {
            assert_eq!(locate(i), expected, "index {i}");
            expected.1 += 1;
            if expected.1 == chunk_capacity(expected.0) {
                expected = (expected.0 + 1, 0);
            }
        }
        let (k, off) = locate(u32::MAX as usize - 1);
        assert!(k < CHUNKS && off < chunk_capacity(k));
    }

    #[test]
    fn concurrent_pushes_are_all_readable() {
        let v = Arc::new(SharedVec::<u64>::new());
        let threads: Vec<_> = (0..8u64)
            .map(|t| {
                let v = v.clone();
                std::thread::spawn(move || {
                    (0..20_000u64)
                        .map(|i| (v.push(t * 1_000_000 + i), t * 1_000_000 + i))
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        let mut seen = vec![false; 160_000];
        for th in threads {
            for (index, value) in th.join().unwrap() {
                assert_eq!(v.get(index), value);
                assert!(!std::mem::replace(&mut seen[index as usize], true));
            }
        }
        assert_eq!(v.len(), 160_000);
        assert!(seen.iter().all(|&s| s));
    }

    #[test]
    fn slab_reads_base_then_tail() {
        let slab = Slab::with_base(Frozen::from_vec(vec![10u32, 11, 12]));
        assert_eq!(slab.push(13), 3);
        assert_eq!(slab.push(14), 4);
        assert_eq!((0..5).map(|i| slab.get(i)).collect::<Vec<_>>(), [10, 11, 12, 13, 14]);
        assert_eq!(slab.base(), [10, 11, 12]);
    }
}
