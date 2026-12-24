//! Copy-on-write data in immutable environment snapshots.
use std::{ops::{Deref, DerefMut}, sync::Arc};

#[derive(Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(transparent)]
pub struct Shared<T>(std::sync::Arc<T>);

impl<T> Clone for Shared<T> {
    fn clone(&self) -> Self { Self(self.0.clone()) }
}
impl<T: Default> Default for Shared<T> {
    fn default() -> Self { Self(Arc::new(T::default())) }
}
impl<T> From<T> for Shared<T> {
    fn from(value: T) -> Self { Self(Arc::new(value)) }
}
impl<T> Shared<T> {
    /// Whether `a` and `b` are the same value, not copies: no change made through either since one was cloned from
    /// the other.
    pub fn ptr_eq(a: &Self, b: &Self) -> bool { Arc::ptr_eq(&a.0, &b.0) }
    /// The identity of this value, which does not keep it: a change made through the value's only owner makes it
    /// another value, as a clone does.
    pub fn identity(this: &Self) -> Identity<T> { Identity(Arc::downgrade(&this.0)) }
}

/// A value's identity ([`Shared::identity`]): its allocation stays reserved, so no other value takes its address.
pub struct Identity<T>(std::sync::Weak<T>);

impl<T> Identity<T> {
    /// Whether `value` is the value this identifies.
    pub fn is(&self, value: &Shared<T>) -> bool { std::ptr::eq(self.0.as_ptr(), Arc::as_ptr(&value.0)) }
}
impl<T> Deref for Shared<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.0 }
}
impl<T: Clone> DerefMut for Shared<T> {
    fn deref_mut(&mut self) -> &mut T { Arc::make_mut(&mut self.0) }
}
impl<'a, T: 'a> IntoIterator for &'a Shared<T> where &'a T: IntoIterator {
    type Item = <&'a T as IntoIterator>::Item;
    type IntoIter = <&'a T as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter { (&**self).into_iter() }
}
impl<'a, T: Clone + 'a> IntoIterator for &'a mut Shared<T> where &'a mut T: IntoIterator {
    type Item = <&'a mut T as IntoIterator>::Item;
    type IntoIter = <&'a mut T as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter { (&mut **self).into_iter() }
}

impl<T, A> FromIterator<A> for Shared<T> where T: FromIterator<A> {
    fn from_iter<I: IntoIterator<Item = A>>(iter: I) -> Self { T::from_iter(iter).into() }
}

const APPEND_CHUNK_SHIFT: usize = 10;
const APPEND_CHUNK_LEN: usize = 1 << APPEND_CHUNK_SHIFT;
const APPEND_CHUNK_MASK: usize = APPEND_CHUNK_LEN - 1;

/// A flat immutable prefix plus fixed-size 1024-element copy-on-write chunks and an open tail for O(1) indexing and
/// O(1) declaration-time environment snapshots without RRB tree traversal.
#[derive(Clone)]
pub struct AppendVec<T: Clone> {
    base: Shared<Vec<T>>,
    /// Frozen full chunks of exactly `APPEND_CHUNK_LEN` elements each.
    chunks: Shared<Vec<Shared<Vec<T>>>>,
    /// Open tail with `tail.len() < APPEND_CHUNK_LEN`.
    tail: Shared<Vec<T>>,
}

impl<T: Clone> Default for AppendVec<T> {
    fn default() -> Self { Vec::new().into() }
}

impl<T: Clone> From<Vec<T>> for AppendVec<T> {
    fn from(base: Vec<T>) -> Self {
        Self { base: base.into(), chunks: Vec::new().into(), tail: Vec::new().into() }
    }
}
impl<T: Clone> AppendVec<T> {
    #[inline]
    pub fn len(&self) -> usize {
        self.base.len() + (self.chunks.len() << APPEND_CHUNK_SHIFT) + self.tail.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.base.is_empty() && self.chunks.is_empty() && self.tail.is_empty()
    }
    #[inline]
    pub fn get(&self, i: usize) -> Option<&T> {
        let b = self.base.len();
        if i < b {
            return self.base.get(i);
        }
        let j = i - b;
        let c = j >> APPEND_CHUNK_SHIFT;
        let n = self.chunks.len();
        if c < n {
            self.chunks[c].get(j & APPEND_CHUNK_MASK)
        } else if c == n {
            self.tail.get(j & APPEND_CHUNK_MASK)
        } else {
            None
        }
    }
    #[inline]
    pub fn push(&mut self, value: T) {
        self.tail.push(value);
        if self.tail.len() == APPEND_CHUNK_LEN {
            let full = std::mem::take(&mut self.tail);
            self.chunks.push(full);
        }
    }
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.base.iter().chain(self.chunks.iter().flat_map(|c| c.iter())).chain(self.tail.iter())
    }
    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut T> {
        self.base.iter_mut().chain(self.chunks.iter_mut().flat_map(|c| c.iter_mut())).chain(self.tail.iter_mut())
    }
    pub fn pop(&mut self) -> Option<T> {
        if let Some(v) = self.tail.pop() {
            return Some(v);
        }
        if let Some(mut last) = self.chunks.pop() {
            let v = last.pop();
            self.tail = last;
            return v;
        }
        self.base.pop()
    }
    pub fn truncate(&mut self, len: usize) {
        if len >= self.len() { return; }
        let b = self.base.len();
        if len < b {
            self.base.truncate(len);
            self.chunks.clear();
            self.tail.clear();
        } else if len == b {
            self.chunks.clear();
            self.tail.clear();
        } else {
            let rem = len - b;
            let full = rem >> APPEND_CHUNK_SHIFT;
            let tail_len = rem & APPEND_CHUNK_MASK;
            if full < self.chunks.len() {
                if tail_len == 0 {
                    self.chunks.truncate(full);
                    self.tail.clear();
                } else {
                    let mut new_tail = self.chunks[full].clone();
                    new_tail.truncate(tail_len);
                    self.chunks.truncate(full);
                    self.tail = new_tail;
                }
            } else {
                self.tail.truncate(tail_len);
            }
        }
    }
}
impl<T: Clone> std::ops::Index<usize> for AppendVec<T> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T { self.get(i).expect("environment vector index") }
}
impl<T: Clone> std::ops::IndexMut<usize> for AppendVec<T> {
    #[inline]
    fn index_mut(&mut self, i: usize) -> &mut T {
        let b = self.base.len();
        if i < b {
            return &mut self.base[i];
        }
        let j = i - b;
        let c = j >> APPEND_CHUNK_SHIFT;
        if c < self.chunks.len() {
            &mut self.chunks[c][j & APPEND_CHUNK_MASK]
        } else {
            &mut self.tail[j & APPEND_CHUNK_MASK]
        }
    }
}
impl<T: Clone + serde::Serialize> serde::Serialize for AppendVec<T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.len()))?;
        for item in self.iter() {
            seq.serialize_element(item)?;
        }
        seq.end()
    }
}
impl<'de, T: Clone + serde::Deserialize<'de>> serde::Deserialize<'de> for AppendVec<T> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::<T>::deserialize(deserializer).map(Self::from)
    }
}

/// A map that a lane forked from the zygote holds in two layers: the entries the zygote had at the fork, read and never
/// written, so the lane does not copy their pages, and its own, which it inserts into. Outside a lane, one layer.
pub struct LaneMap<K, V> {
    zygote: rustc_hash::FxHashMap<K, V>,
    own: rustc_hash::FxHashMap<K, V>,
    /// True once `own` has inserted a key that also exists in `zygote`, so `get` must check `own` first.
    /// Otherwise `zygote` is checked first (one hash lookup instead of two on the common zygote hit).
    shadowed: bool,
}

impl<K, V> Default for LaneMap<K, V> {
    fn default() -> Self { Self { zygote: Default::default(), own: Default::default(), shadowed: false } }
}

impl<K: Eq + std::hash::Hash, V> LaneMap<K, V> {
    #[inline]
    pub fn get<Q: Eq + std::hash::Hash + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        if !self.shadowed {
            if !self.zygote.is_empty() && let Some(v) = self.zygote.get(key) {
                return Some(v);
            }
            if !self.own.is_empty() {
                return self.own.get(key);
            }
            return None;
        }
        if !self.own.is_empty() && let Some(v) = self.own.get(key) {
            return Some(v);
        }
        self.zygote.get(key)
    }
    pub fn insert(&mut self, key: K, value: V) {
        if !self.shadowed && !self.zygote.is_empty() && self.zygote.contains_key(&key) {
            self.shadowed = true;
        }
        self.own.insert(key, value);
    }
    pub fn remove_own(&mut self, key: &K) -> Option<V> {
        self.own.remove(key)
    }
    pub fn len(&self) -> usize { self.zygote.len() + self.own.len() }
    pub fn keys(&self) -> impl Iterator<Item = &K> { self.zygote.keys().chain(self.own.keys()) }
    /// In a lane just forked from the zygote: the entries so far become the zygote's layer.
    pub fn layer_for_lane(&mut self) {
        assert!(self.zygote.is_empty(), "a lane forked from a lane");
        self.zygote = std::mem::take(&mut self.own);
        self.shadowed = false;
    }
}

/// Immutable imported metadata with persistent overrides for saved declaration environments.
#[derive(Clone)]
pub struct LayeredMap<K, V> {
    base: Arc<rustc_hash::FxHashMap<K, V>>,
    changes: im::HashMap<K, Option<Arc<V>>, rustc_hash::FxBuildHasher>,
    /// 64-bit two-bit Bloom filter over keys in `changes`, avoiding `im::HashMap` lookups on the
    /// common miss path when a frozen lane records a handful of local updates.
    bloom: u64,
    len: usize,
    /// Set in a forked lane so updates always go into `changes` instead of mutating `base` in place.
    frozen: bool,
}

#[inline]
fn bloom_mask<K: std::hash::Hash>(key: &K) -> u64 {
    use std::hash::Hasher;
    let mut h = rustc_hash::FxHasher::default();
    key.hash(&mut h);
    let x = h.finish();
    (1u64 << (x & 63)) | (1u64 << ((x >> 6) & 63))
}

impl<K: Clone + Eq + std::hash::Hash, V: Clone> Default for LayeredMap<K, V> {
    fn default() -> Self { Self::from(rustc_hash::FxHashMap::default()) }
}

impl<K: Clone + Eq + std::hash::Hash, V: Clone> From<rustc_hash::FxHashMap<K, V>> for LayeredMap<K, V> {
    fn from(base: rustc_hash::FxHashMap<K, V>) -> Self {
        Self { len: base.len(), base: Arc::new(base), changes: Default::default(), bloom: 0, frozen: false }
    }
}

impl<K: Clone + Eq + std::hash::Hash, V: Clone> LayeredMap<K, V> {
    /// The structure census's entries: the base's (a lane's inherited) and the changes' (a lane's own); and the bytes
    /// of an entry of each.
    pub fn census_layers(&self) -> ([usize; 2], [usize; 2]) {
        ([self.base.len(), self.changes.len()], [std::mem::size_of::<(K, V)>(), std::mem::size_of::<(K, Option<Arc<V>>)>()])
    }

    /// Freeze `base` for a forked lane so writes go into `changes` without touching inherited zygote pages.
    pub fn freeze_for_lane(&mut self) {
        self.frozen = true;
    }

    #[inline]
    pub fn get(&self, key: &K) -> Option<&V> {
        if self.bloom == 0 { return self.base.get(key); }
        let mask = bloom_mask(key);
        if (self.bloom & mask) != mask { return self.base.get(key); }
        if let Some(value) = self.changes.get(key) { value.as_deref() }
        else { self.base.get(key) }
    }

    #[inline]
    pub fn contains_key(&self, key: &K) -> bool { self.get(key).is_some() }

    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        if !self.frozen && self.changes.is_empty() {
            if self.base.is_empty() && Arc::strong_count(&self.base) > 1 {
                self.base = Arc::new(rustc_hash::FxHashMap::default());
            }
            if let Some(base) = Arc::get_mut(&mut self.base) {
                let old = base.insert(key, value);
                self.len += usize::from(old.is_none());
                return old;
            }
        }
        let old = self.get(&key).cloned();
        self.len += usize::from(old.is_none());
        self.bloom |= bloom_mask(&key);
        self.changes.insert(key, Some(Arc::new(value)));
        old
    }

    pub fn remove(&mut self, key: &K) -> Option<V> {
        if !self.frozen && self.changes.is_empty() && let Some(base) = Arc::get_mut(&mut self.base) {
            let old = base.remove(key);
            self.len -= usize::from(old.is_some());
            return old;
        }
        let old = self.get(key)?.clone();
        if self.base.contains_key(key) {
            self.bloom |= bloom_mask(key);
            self.changes.insert(key.clone(), None);
        } else {
            self.changes.remove(key);
        }
        self.len -= 1;
        Some(old)
    }

    pub fn is_empty(&self) -> bool { self.len == 0 }

    fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.base.iter().filter(|(key, _)| !self.changes.contains_key(*key))
            .chain(self.changes.iter().filter_map(|(key, value)| value.as_deref().map(|value| (key, value))))
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> { self.iter().map(|(key, _)| key) }

    pub fn len(&self) -> usize { self.len }
}

impl<K: Clone + Eq + std::hash::Hash, V: Clone> std::ops::Index<&K> for LayeredMap<K, V> {
    type Output = V;
    fn index(&self, key: &K) -> &V { self.get(key).expect("environment metadata key") }
}

impl<K: Clone + Eq + std::hash::Hash + serde::Serialize, V: Clone + serde::Serialize> serde::Serialize for LayeredMap<K, V> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(self.len))?;
        for (key, value) in self.iter() { map.serialize_entry(key, value)?; }
        map.end()
    }
}

impl<'de, K: Clone + Eq + std::hash::Hash + serde::Deserialize<'de>, V: Clone + serde::Deserialize<'de>> serde::Deserialize<'de> for LayeredMap<K, V> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        rustc_hash::FxHashMap::<K, V>::deserialize(deserializer).map(Self::from)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn metadata_branches_share_imports_and_isolate_replacements_and_removals() {
        let mut current = LayeredMap::from([(1, vec![10]), (2, vec![20])].into_iter().collect::<rustc_hash::FxHashMap<_, _>>());
        let saved = current.clone();
        assert_eq!(current.insert(1, vec![11]), Some(vec![10]));
        assert_eq!(current.insert(3, vec![30]), None);
        assert_eq!(current.remove(&2), Some(vec![20]));
        assert_eq!(current.remove(&2), None);
        assert_eq!(current.remove(&3), Some(vec![30]));
        assert_eq!(current.insert(2, vec![21]), None);
        assert!(Arc::ptr_eq(&current.base, &saved.base));
        assert_eq!(saved[&1], vec![10]);
        assert_eq!(saved[&2], vec![20]);
        assert!(!saved.contains_key(&3));
        let restored: LayeredMap<i32, Vec<i32>> = bincode::deserialize(&bincode::serialize(&current).unwrap()).unwrap();
        assert_eq!(restored.len, 2);
        assert_eq!(restored[&1], vec![11]);
        assert_eq!(restored[&2], vec![21]);
        let decoded: rustc_hash::FxHashMap<i32, Vec<i32>> = bincode::deserialize(&bincode::serialize(&current).unwrap()).unwrap();
        assert_eq!(decoded, [(1, vec![11]), (2, vec![21])].into_iter().collect());
    }

    #[test]
    fn frozen_layered_map_isolates_writes_when_unshared() {
        let mut map = LayeredMap::from([(1, 10), (2, 20)].into_iter().collect::<rustc_hash::FxHashMap<_, _>>());
        let base_ptr = Arc::as_ptr(&map.base);
        map.freeze_for_lane();
        assert_eq!(map.insert(1, 11), Some(10));
        assert_eq!(map.insert(3, 30), None);
        assert_eq!(map.remove(&2), Some(20));
        assert_eq!(Arc::as_ptr(&map.base), base_ptr);
        assert_eq!(map.base.get(&1), Some(&10));
        assert_eq!(map.base.get(&2), Some(&20));
        assert_eq!(map.base.get(&3), None);
        assert_eq!(map.get(&1), Some(&11));
        assert_eq!(map.get(&2), None);
        assert_eq!(map.get(&3), Some(&30));
    }

    #[test]
    fn environment_vector_branches_share_prefix_and_isolate_updates() {
        let mut current = AppendVec::from(vec![1u32, 2, 3]);
        current.push(4);
        let saved = current.clone();
        current.push(5);
        current[3] = 40;
        assert!(Arc::ptr_eq(&current.base.0, &saved.base.0));
        assert_eq!(saved.len(), 4);
        assert_eq!(saved[3], 4);
        assert_eq!(current[3], 40);
        current[0] = 10;
        assert_eq!(saved[0], 1);
        let bytes = bincode::serialize(&current).unwrap();
        assert_eq!(bytes, bincode::serialize(&vec![10u32, 2, 3, 40, 5]).unwrap());
        let restored: AppendVec<u32> = bincode::deserialize(&bytes).unwrap();
        assert_eq!(restored.len(), 5);
        assert_eq!(restored[4], 5);
    }

    #[test]
    fn scoped_vector_changes_preserve_saved_environments_and_the_flat_encoding() {
        let mut current = AppendVec::from((0..4096u32).collect::<Vec<_>>());
        current.push(4096);
        current.push(4097);
        let saved = current.clone();
        assert_eq!(current.pop(), Some(4097));
        current.truncate(4096);
        assert!(Arc::ptr_eq(&current.base.0, &saved.base.0));
        current.push(99);
        current.truncate(3);
        current.push(10);
        for value in current.iter_mut() { *value += 1; }
        assert_eq!(current.iter().copied().collect::<Vec<_>>(), vec![1, 2, 3, 11]);
        assert_eq!(bincode::serialize(&current).unwrap(), bincode::serialize(&vec![1u32, 2, 3, 11]).unwrap());
        assert_eq!(saved.len(), 4098);
        assert_eq!(saved[4097], 4097);
    }

    /// An identity does not own its value: the owner changes it without a copy, and the changed value is another.
    #[test]
    fn identity_does_not_keep_the_value() {
        let mut elements = Vec::with_capacity(4);
        elements.extend([1, 2]);
        let mut value: Shared<Vec<u32>> = elements.into();
        let identity = Shared::identity(&value);
        assert!(identity.is(&value));
        let buffer = value.as_ptr();
        value.push(3);
        assert_eq!(value.as_ptr(), buffer, "no copy of the vector's elements");
        assert!(!identity.is(&value));
        let copy = value.clone();
        let identity = Shared::identity(&copy);
        assert!(identity.is(&value));
    }

    #[test]
    fn lane_map_own_shadows_zygote() {
        let mut map = LaneMap::default();
        map.insert(1u32, "z1");
        map.insert(2u32, "z2");
        map.layer_for_lane();
        assert_eq!(map.get(&1), Some(&"z1"));
        map.insert(1u32, "lane1");
        map.insert(3u32, "lane3");
        assert_eq!(map.get(&1), Some(&"lane1"));
        assert_eq!(map.get(&2), Some(&"z2"));
        assert_eq!(map.get(&3), Some(&"lane3"));
    }

    #[test]
    fn append_vec_chunk_boundaries_preserve_snapshots() {
        let mut v = AppendVec::from(vec![0u32, 1, 2]);
        for x in 3..2500u32 {
            v.push(x);
        }
        let snap = v.clone();
        assert_eq!(v.len(), 2500);
        assert_eq!(v.get(2500), None);
        assert_eq!(v.get(3500), None);
        for i in 0..2500usize {
            assert_eq!(v[i], i as u32);
        }
        v[1027] = 9999;
        assert_eq!(v[1027], 9999);
        assert_eq!(snap[1027], 1027);
        v.truncate(1027);
        assert_eq!(v.len(), 1027);
        assert_eq!(v.pop(), Some(1026));
        assert_eq!(v.len(), 1026);
        v.truncate(3);
        assert!(Arc::ptr_eq(&v.base.0, &snap.base.0));
        assert_eq!(snap.len(), 2500);
        assert_eq!(snap.iter().copied().collect::<Vec<_>>(), (0..2500u32).collect::<Vec<_>>());
        let encoded = bincode::serialize(&snap).expect("bincode serialize AppendVec");
        let decoded: AppendVec<u32> = bincode::deserialize(&encoded).expect("bincode deserialize AppendVec");
        assert_eq!(decoded.iter().copied().collect::<Vec<_>>(), (0..2500u32).collect::<Vec<_>>());
    }
}

/// Scratch tables retain ordinary declaration-sized storage; unusually large declarations release theirs
/// when their entries are discarded. This bounds retained capacity without limiting a live computation.
pub(crate) fn clear_map<K, V>(map: &mut rustc_hash::FxHashMap<K, V>) {
    if map.capacity() > 1 << 16 { *map = Default::default(); }
    else { map.clear(); }
}

pub(crate) fn clear_vec<T>(values: &mut Vec<T>) {
    if values.capacity() > 1 << 16 { *values = Vec::new(); }
    else { values.clear(); }
}

pub(crate) fn clear_set<T>(values: &mut rustc_hash::FxHashSet<T>) {
    if values.capacity() > 1 << 16 { *values = Default::default(); }
    else { values.clear(); }
}
