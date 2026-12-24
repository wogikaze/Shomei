//! Lean's `Std.HashMap` (`DHashMap.Internal`), kept as Lean keeps it so that iterating it visits its entries in
//! Lean's order.

/// A key's Lean `hash`.
pub trait LeanHash {
    fn lean_hash(&self) -> u64;
}

/// Buckets of association lists, a power of two of them (16 for `∅`), the entry of hash `h` in bucket
/// `scrambleHash h &&& (buckets - 1)`, a new key consed onto its bucket's head, and the buckets doubled once
/// `size * 4 / 3` exceeds their number, their entries reinserted bucket by bucket from each head. Iteration (`fold`,
/// `for in`) visits the buckets in order, each from its head. A bucket's head is its `Vec`'s last element.
#[derive(Clone, Debug)]
pub struct LeanMap<K, V> {
    size: usize,
    buckets: Vec<Vec<(K, V)>>,
}

impl<K, V> Default for LeanMap<K, V> {
    fn default() -> Self {
        LeanMap { size: 0, buckets: (0..16).map(|_| Vec::new()).collect() }
    }
}

impl<K: LeanHash + Eq, V> LeanMap<K, V> {
    fn index(&self, x: &K) -> usize {
        let h = x.lean_hash();
        let f = h ^ (h >> 32);
        ((f ^ (f >> 16)) as usize) & (self.buckets.len() - 1)
    }
    pub fn get(&self, x: &K) -> Option<&V> {
        self.buckets[self.index(x)].iter().find(|(k, _)| k == x).map(|(_, v)| v)
    }
    pub fn contains(&self, x: &K) -> bool {
        self.get(x).is_some()
    }
    pub fn is_empty(&self) -> bool {
        self.size == 0
    }
    /// `insert`: a present key's value replaced in place, a new key consed onto its bucket.
    pub fn insert(&mut self, x: K, v: V) {
        let i = self.index(&x);
        if let Some(e) = self.buckets[i].iter_mut().find(|(k, _)| *k == x) {
            *e = (x, v);
            return;
        }
        self.buckets[i].push((x, v));
        self.size += 1;
        if self.size * 4 / 3 > self.buckets.len() {
            let n = self.buckets.len() * 2;
            let old = std::mem::replace(&mut self.buckets, (0..n).map(|_| Vec::new()).collect());
            for bucket in old {
                for (k, v) in bucket.into_iter().rev() {
                    let j = self.index(&k);
                    self.buckets[j].push((k, v));
                }
            }
        }
    }
    /// `HashSet.insert` (`insertIfNew`): a present key left as it is.
    pub fn insert_if_new(&mut self, x: K, v: V) {
        if !self.contains(&x) {
            self.insert(x, v);
        }
    }
    /// `erase`.
    pub fn remove(&mut self, x: &K) {
        let i = self.index(x);
        let before = self.buckets[i].len();
        self.buckets[i].retain(|(k, _)| k != x);
        self.size -= before - self.buckets[i].len();
    }
    /// The entries in Lean's iteration order.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.buckets.iter().flat_map(|b| b.iter().rev().map(|(k, v)| (k, v)))
    }
}
