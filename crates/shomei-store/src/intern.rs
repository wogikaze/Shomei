//! Hash-consing tables shared between threads.
//!
//! An interner owns a [`Slab`] of items and finds an item's index from its
//! contents.
//! The immutable prefix (mapped from an environment pack) is indexed by an
//! open-addressing table stored in the pack; items added afterwards are
//! indexed by sharded hash tables.

use crate::{
    hash,
    shared::{Frozen, SharedVec, Slab},
};
use hashbrown::HashTable;
use parking_lot::Mutex;

const SHARD_BITS: u32 = 6;
const SHARDS: usize = 1 << SHARD_BITS;

/// An item stored by an [`Interner`]: fixed size, with an identity that may
/// cover only part of its fields (the rest being data derived from them).
pub trait Item: Copy + Send + Sync + 'static {
    /// A well-mixed hash of the identity.
    fn table_hash(&self) -> u64;
    /// Whether two items have the same identity.
    fn same(&self, other: &Self) -> bool;
}

/// The capacity of the open-addressing table for `len` items.
pub fn base_table_capacity(len: usize) -> usize {
    if len == 0 { 0 } else { (len * 2).next_power_of_two().max(16) }
}

#[inline(always)]
fn base_slot(hash: u64, capacity: usize) -> usize {
    (hash::finish(hash) >> 20) as usize & (capacity - 1)
}

/// Build the table a pack stores for its items: `slot = index + 1`, 0 is empty.
pub fn build_base_table(hashes: impl ExactSizeIterator<Item = u64>) -> Vec<u32> {
    let capacity = base_table_capacity(hashes.len());
    let mut table = vec![0u32; capacity];
    for (index, h) in hashes.enumerate() {
        let mut slot = base_slot(h, capacity);
        while table[slot] != 0 {
            slot = (slot + 1) & (capacity - 1);
        }
        table[slot] = index as u32 + 1;
    }
    table
}

#[inline(always)]
fn probe_base<'a>(
    table: &'a [u32],
    hash: u64,
) -> impl Iterator<Item = u32> + 'a {
    let capacity = table.len();
    let mut slot = if capacity == 0 { 0 } else { base_slot(hash, capacity) };
    let mut live = capacity != 0;
    std::iter::from_fn(move || {
        if !live {
            return None;
        }
        let entry = table[slot];
        if entry == 0 {
            live = false;
            return None;
        }
        slot = (slot + 1) & (capacity - 1);
        Some(entry - 1)
    })
}

struct Shards {
    tables: Box<[Mutex<HashTable<u32>>]>,
}

impl Shards {
    fn new() -> Self {
        Self {
            tables: (0..SHARDS).map(|_| Mutex::new(HashTable::new())).collect(),
        }
    }

    #[inline(always)]
    fn of(&self, hash: u64) -> &Mutex<HashTable<u32>> {
        // hashbrown reads the top 7 and the low bits of the hash; take others.
        &self.tables[(hash >> 32) as usize & (SHARDS - 1)]
    }
}

/// A shared hash-consing table of fixed-size items.
pub struct Interner<T: Item> {
    slab: Slab<T>,
    base_table: Frozen<u32>,
    shards: Shards,
}

impl<T: Item> Default for Interner<T> {
    fn default() -> Self {
        Self {
            slab: Slab::default(),
            base_table: Frozen::default(),
            shards: Shards::new(),
        }
    }
}

impl<T: Item> Interner<T> {
    /// An interner over a pack's items and the table built by [`build_base_table`].
    pub fn with_base(items: Frozen<T>, table: Frozen<u32>) -> Self {
        assert_eq!(table.len(), base_table_capacity(items.len()));
        Self {
            slab: Slab::with_base(items),
            base_table: table,
            shards: Shards::new(),
        }
    }

    #[inline(always)]
    pub fn get(&self, index: u32) -> T {
        self.slab.get(index)
    }

    #[inline(always)]
    pub fn get_ref(&self, index: u32) -> &T {
        self.slab.get_ref(index)
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.slab.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.slab.is_empty()
    }

    #[inline(always)]
    pub fn base_len(&self) -> u32 {
        self.slab.base_len()
    }

    pub fn base(&self) -> &[T] {
        self.slab.base()
    }

    #[inline]
    fn find_base(&self, item: &T, hash: u64) -> Option<u32> {
        let base = self.slab.base();
        probe_base(self.base_table.as_slice(), hash).find(|&i| base[i as usize].same(item))
    }

    /// The index of an item with the identity of `item`, if one is stored.
    pub fn find(&self, item: &T) -> Option<u32> {
        let hash = item.table_hash();
        if let Some(i) = self.find_base(item, hash) {
            return Some(i);
        }
        let shard = self.shards.of(hash).lock();
        shard.find(hash, |&i| self.slab.get_ref(i).same(item)).copied()
    }

    /// The index of `item`, storing it if no item has its identity.
    pub fn intern(&self, item: T) -> u32 {
        let hash = item.table_hash();
        if let Some(i) = self.find_base(&item, hash) {
            return i;
        }
        let mut shard = self.shards.of(hash).lock();
        if let Some(&i) = shard.find(hash, |&i| self.slab.get_ref(i).same(&item)) {
            return i;
        }
        let index = self.slab.push(item);
        shard.insert_unique(hash, index, |&i| self.slab.get_ref(i).table_hash());
        index
    }
}

/// A slice owned by a [`Blobs`] table.
#[derive(Clone, Copy)]
struct RawSlice<E> {
    ptr: *const E,
    len: u32,
}

// SAFETY: points at an immutable boxed slice owned by the table.
unsafe impl<E: Sync> Send for RawSlice<E> {}
unsafe impl<E: Sync> Sync for RawSlice<E> {}

/// Elements a [`Blobs`] table can hold.
pub trait Element: Copy + Eq + Send + Sync + 'static {
    fn hash_slice(slice: &[Self]) -> u64;
}

impl Element for u8 {
    fn hash_slice(slice: &[u8]) -> u64 {
        hash::string(slice)
    }
}

impl Element for u32 {
    fn hash_slice(slice: &[u32]) -> u64 {
        hash::finish(
            slice
                .iter()
                .fold(0x243f_6a88_85a3_08d3 ^ slice.len() as u64, |h, &v| hash::fx(h, u64::from(v))),
        )
    }
}

/// A shared hash-consing table of variable-length slices (strings, lists of
/// universe levels, big numbers).
pub struct Blobs<E: Element> {
    base_data: Frozen<E>,
    /// `base_ends[i]` is the end offset of blob `i` in `base_data`.
    base_ends: Frozen<u32>,
    base_table: Frozen<u32>,
    tail: SharedVec<RawSlice<E>>,
    shards: Shards,
}

impl<E: Element> Default for Blobs<E> {
    fn default() -> Self {
        Self {
            base_data: Frozen::default(),
            base_ends: Frozen::default(),
            base_table: Frozen::default(),
            tail: SharedVec::new(),
            shards: Shards::new(),
        }
    }
}

impl<E: Element> Blobs<E> {
    pub fn with_base(data: Frozen<E>, ends: Frozen<u32>, table: Frozen<u32>) -> Self {
        assert_eq!(table.len(), base_table_capacity(ends.len()));
        assert!(ends.as_slice().last().is_none_or(|&e| e as usize == data.len()));
        Self {
            base_data: data,
            base_ends: ends,
            base_table: table,
            tail: SharedVec::new(),
            shards: Shards::new(),
        }
    }

    #[inline(always)]
    pub fn base_len(&self) -> u32 {
        self.base_ends.len() as u32
    }

    pub fn len(&self) -> usize {
        self.base_ends.len() + self.tail.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    fn base_blob(&self, index: u32) -> &[E] {
        let ends = self.base_ends.as_slice();
        let start = if index == 0 { 0 } else { ends[index as usize - 1] as usize };
        &self.base_data.as_slice()[start..ends[index as usize] as usize]
    }

    #[inline]
    pub fn get(&self, index: u32) -> &[E] {
        if index < self.base_len() {
            self.base_blob(index)
        } else {
            let raw = self.tail.get(index - self.base_len());
            // SAFETY: `raw` describes a boxed slice leaked in `intern` and
            // freed only when the table is dropped.
            unsafe { std::slice::from_raw_parts(raw.ptr, raw.len as usize) }
        }
    }

    fn find_base(&self, slice: &[E], hash: u64) -> Option<u32> {
        probe_base(self.base_table.as_slice(), hash).find(|&i| self.base_blob(i) == slice)
    }

    pub fn find(&self, slice: &[E]) -> Option<u32> {
        let hash = E::hash_slice(slice);
        if let Some(i) = self.find_base(slice, hash) {
            return Some(i);
        }
        let shard = self.shards.of(hash).lock();
        shard.find(hash, |&i| self.get(i) == slice).copied()
    }

    pub fn intern(&self, slice: &[E]) -> u32 {
        let hash = E::hash_slice(slice);
        if let Some(i) = self.find_base(slice, hash) {
            return i;
        }
        let mut shard = self.shards.of(hash).lock();
        if let Some(&i) = shard.find(hash, |&i| self.get(i) == slice) {
            return i;
        }
        let boxed: Box<[E]> = slice.into();
        let raw = RawSlice {
            len: u32::try_from(boxed.len()).expect("blob too long"),
            ptr: Box::into_raw(boxed) as *const E,
        };
        let index = self.base_len() + self.tail.push(raw);
        shard.insert_unique(hash, index, |&i| E::hash_slice(self.get(i)));
        index
    }

    /// The hashes of all blobs in index order, for [`build_base_table`].
    pub fn hashes(&self) -> impl ExactSizeIterator<Item = u64> + '_ {
        (0..self.len() as u32).map(|i| E::hash_slice(self.get(i)))
    }
}

impl<E: Element> Drop for Blobs<E> {
    fn drop(&mut self) {
        for i in 0..self.tail.len() as u32 {
            let raw = self.tail.get(i);
            // SAFETY: created by `Box::into_raw` in `intern`, dropped once here.
            unsafe {
                drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(
                    raw.ptr as *mut E,
                    raw.len as usize,
                )))
            };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Pair {
        key: u32,
        derived: u32,
    }

    impl Item for Pair {
        fn table_hash(&self) -> u64 {
            hash::finish(u64::from(self.key))
        }
        fn same(&self, other: &Self) -> bool {
            self.key == other.key
        }
    }

    #[test]
    fn interning_is_by_identity_and_shared_across_threads() {
        let t = Arc::new(Interner::<Pair>::default());
        let threads: Vec<_> = (0..8)
            .map(|_| {
                let t = t.clone();
                std::thread::spawn(move || {
                    (0..5000u32).map(|k| t.intern(Pair { key: k, derived: k * 2 })).collect::<Vec<_>>()
                })
            })
            .collect();
        let results: Vec<Vec<u32>> = threads.into_iter().map(|h| h.join().unwrap()).collect();
        for r in &results[1..] {
            assert_eq!(r, &results[0]);
        }
        assert_eq!(t.len(), 5000);
        for (k, &i) in results[0].iter().enumerate() {
            assert_eq!(t.get(i), Pair { key: k as u32, derived: k as u32 * 2 });
        }
        // The identity ignores derived data.
        assert_eq!(t.intern(Pair { key: 7, derived: 999 }), results[0][7]);
        assert_eq!(t.find(&Pair { key: 5000, derived: 0 }), None);
    }

    #[test]
    fn base_items_are_found_through_the_stored_table() {
        let items: Vec<Pair> = (0..1000).map(|k| Pair { key: k * 3, derived: k }).collect();
        let table = build_base_table(items.iter().map(Item::table_hash));
        let t = Interner::with_base(Frozen::from_vec(items), Frozen::from_vec(table));
        assert_eq!(t.intern(Pair { key: 30, derived: 0 }), 10);
        assert_eq!(t.find(&Pair { key: 31, derived: 0 }), None);
        assert_eq!(t.intern(Pair { key: 31, derived: 5 }), 1000);
        assert_eq!(t.intern(Pair { key: 31, derived: 6 }), 1000);
        assert_eq!(t.get(1000).derived, 5);
    }

    #[test]
    fn blobs_intern_slices() {
        let b = Blobs::<u8>::default();
        let empty = b.intern(b"");
        let nat = b.intern(b"Nat");
        assert_eq!(b.intern(b"Nat"), nat);
        assert_ne!(b.intern(b"Int"), nat);
        assert_eq!(b.get(nat), b"Nat");
        assert_eq!(b.get(empty), b"");
        assert_eq!(b.find(b"Bool"), None);

        // Rebuild as a base and look the same strings up again.
        let mut data = Vec::new();
        let mut ends = Vec::new();
        for i in 0..b.len() as u32 {
            data.extend_from_slice(b.get(i));
            ends.push(data.len() as u32);
        }
        let table = build_base_table(b.hashes());
        let c = Blobs::with_base(Frozen::from_vec(data), Frozen::from_vec(ends), Frozen::from_vec(table));
        assert_eq!(c.intern(b"Nat"), nat);
        assert_eq!(c.intern(b""), empty);
        let fresh = c.intern(b"Bool");
        assert_eq!(fresh, 3);
        assert_eq!(c.get(fresh), b"Bool");
    }
}
