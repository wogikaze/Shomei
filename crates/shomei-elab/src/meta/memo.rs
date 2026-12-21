//! Exact memos keyed by a term (and optional small tag), by linear probing. Whether a memo holds an entry
//! depends on the keys put since it was last emptied alone, not on term numbering or on what the process did before, as
//! a direct-mapped table's collisions would (ideas/heartbeats.md, rule 6): it grows at half load, and once it holds
//! [`MAX_ENTRIES`] it forgets them all, both by its count of entries.

/// The bits of a new [`IdMemo`].
const MIN_BITS: u32 = 10;
/// The bits an [`IdMemo`] keeps when it is cleared; a larger one goes back to [`MIN_BITS`].
const KEEP_BITS: u32 = 12;
/// The bits of a new [`ImvMemo`].
const IMV_MIN_BITS: u32 = 10;
/// The bits an [`ImvMemo`] keeps when it is cleared; a larger one goes back to [`IMV_MIN_BITS`].
const IMV_KEEP_BITS: u32 = 13;
/// The entries at which a memo forgets them all rather than grow.
const MAX_ENTRIES: usize = 1 << 19;

#[derive(Clone)]
pub(crate) struct IdMemo<V: Copy> {
    slots: Box<[(u64, u32, V)]>,
    shift: u32,
    generation: u32,
    len: usize,
}

impl<V: Copy + Default> Default for IdMemo<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V: Copy + Default> IdMemo<V> {
    pub(crate) fn new() -> Self {
        IdMemo { slots: Box::new([]), shift: 64, generation: 1, len: 0 }
    }
    #[inline]
    pub(crate) fn len(&self) -> usize { self.len }
    #[cfg(test)]
    pub(crate) fn slots_ptr(&self) -> *const () {
        self.slots.as_ptr().cast()
    }
    fn with_bits(bits: u32) -> Self {
        IdMemo { slots: vec![(0, 0, V::default()); 1 << bits].into_boxed_slice(), shift: 64 - bits, generation: 1, len: 0 }
    }
    /// Forget every entry.
    #[inline]
    pub(crate) fn clear(&mut self) {
        if self.slots.len() > 1 << KEEP_BITS {
            *self = Self::new();
        } else if !self.slots.is_empty() && self.len > 0 {
            self.forget();
        }
    }
    fn forget(&mut self) {
        self.len = 0;
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill((0, 0, V::default()));
            self.generation = 1;
        }
    }
    #[inline(always)]
    fn slot(&self, key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }
    #[inline]
    pub(crate) fn get(&self, key: u64) -> Option<V> {
        if self.slots.is_empty() {
            return None;
        }
        let i = self.slot(key);
        let (k, g, v) = self.slots[i];
        if g != self.generation {
            return None;
        }
        if k == key {
            return Some(v);
        }
        self.get_after(i, key)
    }
    #[inline(never)]
    fn get_after(&self, mut i: usize, key: u64) -> Option<V> {
        let mask = self.slots.len() - 1;
        loop {
            i = (i + 1) & mask;
            let (k, g, v) = self.slots[i];
            if g != self.generation {
                return None;
            }
            if k == key {
                return Some(v);
            }
        }
    }
    /// Set `key`'s entry, replacing the one it has.
    #[inline]
    pub(crate) fn put(&mut self, key: u64, v: V) {
        if self.slots.is_empty() {
            *self = Self::with_bits(MIN_BITS);
        }
        let i = self.slot(key);
        let (k, g, _) = self.slots[i];
        if g != self.generation {
            if 2 * (self.len + 1) > self.slots.len() {
                self.make_room_and_put(key, v);
                return;
            }
            self.slots[i] = (key, self.generation, v);
            self.len += 1;
        } else if k == key {
            self.slots[i] = (key, self.generation, v);
        } else {
            self.put_after(i, key, v);
        }
    }
    #[inline(never)]
    fn put_after(&mut self, mut i: usize, key: u64, v: V) {
        let mask = self.slots.len() - 1;
        loop {
            i = (i + 1) & mask;
            let (k, g, _) = self.slots[i];
            if g != self.generation {
                break;
            }
            if k == key {
                self.slots[i] = (key, self.generation, v);
                return;
            }
        }
        if 2 * (self.len + 1) > self.slots.len() {
            self.make_room_and_put(key, v);
            return;
        }
        self.slots[i] = (key, self.generation, v);
        self.len += 1;
    }
    #[inline(never)]
    fn make_room_and_put(&mut self, key: u64, v: V) {
        if self.len >= MAX_ENTRIES {
            self.forget();
            let i = self.slot(key);
            self.slots[i] = (key, self.generation, v);
            self.len = 1;
            return;
        }
        let bits = 64 - self.shift + 1;
        let old = std::mem::replace(self, Self::with_bits(bits));
        let mask = self.slots.len() - 1;
        let cur_gen = self.generation;
        for (k, g, val) in old.slots.iter().copied() {
            if g == old.generation {
                let mut i = self.slot(k);
                while self.slots[i].1 == cur_gen {
                    i = (i + 1) & mask;
                }
                self.slots[i] = (k, cur_gen, val);
                self.len += 1;
            }
        }
        let mut i = self.slot(key);
        while self.slots[i].1 == cur_gen {
            i = (i + 1) & mask;
        }
        self.slots[i] = (key, cur_gen, v);
        self.len += 1;
    }
}

/// High bit of `ImvSlot::uep`: the memoized instantiation required pass 2 (delayed-assignment resolution),
/// so pass 1 must not reuse it as a direct-only normalization.
const IMV_DELAYED_BIT: u32 = 1 << 31;
const IMV_UEP_MASK: u32 = IMV_DELAYED_BIT - 1;

/// A compact 16-byte entry of [`ImvMemo`]: `ep < min_ep` marks an empty slot.
#[derive(Clone, Copy, Default)]
struct ImvSlot {
    k: u32,
    v: u32,
    ep: u32,
    uep: u32,
}

/// Exact linear-probing memo for `instantiate_mvars`, storing 16-byte `(expr, value, assign_epoch, undo_epoch)` slots
/// with relative `u32` epochs so four entries fit in a cache line and `clear` invalidates in O(1) when `assign_epoch`
/// advances.
pub(crate) struct ImvMemo {
    slots: Box<[ImvSlot]>,
    shift: u32,
    len: usize,
    base_ep: u64,
    base_uep: u64,
    min_ep: u32,
    max_ep: u32,
}

impl ImvMemo {
    pub(crate) fn new() -> Self {
        ImvMemo {
            slots: Box::new([]),
            shift: 32,
            len: 0,
            base_ep: 0,
            base_uep: 0,
            min_ep: 1,
            max_ep: 0,
        }
    }
    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.len
    }
    #[cfg(test)]
    pub(crate) fn slots_ptr(&self) -> *const () {
        self.slots.as_ptr().cast()
    }
    fn alloc_slots(&mut self, bits: u32) {
        self.slots = vec![ImvSlot::default(); 1 << bits].into_boxed_slice();
        self.shift = 32 - bits;
    }
    /// Forget every entry, invalidating in O(1) when `assign_epoch` advanced past every stored entry.
    #[inline]
    pub(crate) fn clear(&mut self, assign_epoch: u64, undo_epoch: u64) {
        if self.slots.len() > 1 << IMV_KEEP_BITS {
            self.slots = Box::new([]);
            self.shift = 32;
            self.len = 0;
            self.base_ep = assign_epoch.saturating_sub(1);
            self.base_uep = undo_epoch;
            self.min_ep = 1;
            self.max_ep = 0;
            return;
        }
        if self.slots.is_empty() {
            self.base_ep = assign_epoch.saturating_sub(1);
            self.base_uep = undo_epoch;
            self.min_ep = 1;
            self.max_ep = 0;
            return;
        }
        if self.len == 0 {
            return;
        }
        self.len = 0;
        if let Some(cur) = assign_epoch.checked_sub(self.base_ep)
            && cur > self.max_ep as u64
            && cur < (1u64 << 28)
            && undo_epoch >= self.base_uep
            && (undo_epoch - self.base_uep) < (1u64 << 28)
        {
            self.min_ep = cur as u32;
        } else {
            self.slots.fill(ImvSlot::default());
            self.base_ep = assign_epoch.saturating_sub(1);
            self.base_uep = undo_epoch;
            self.min_ep = 1;
            self.max_ep = 0;
        }
    }
    #[inline(always)]
    fn slot(&self, k: u32) -> usize {
        (k.wrapping_mul(0x9E37_79B9) >> self.shift) as usize
    }
    #[inline]
    pub(crate) fn get(&self, k: u32) -> Option<(u32, u64, u64, bool)> {
        if self.slots.is_empty() {
            return None;
        }
        let i = self.slot(k);
        let s = self.slots[i];
        if s.ep < self.min_ep {
            return None;
        }
        if s.k == k {
            return Some((
                s.v,
                self.base_ep + s.ep as u64,
                self.base_uep + (s.uep & IMV_UEP_MASK) as u64,
                (s.uep & IMV_DELAYED_BIT) != 0,
            ));
        }
        self.get_after(i, k)
    }
    #[inline(never)]
    fn get_after(&self, mut i: usize, k: u32) -> Option<(u32, u64, u64, bool)> {
        let mask = self.slots.len() - 1;
        let min_ep = self.min_ep;
        loop {
            i = (i + 1) & mask;
            let s = self.slots[i];
            if s.ep < min_ep {
                return None;
            }
            if s.k == k {
                return Some((
                    s.v,
                    self.base_ep + s.ep as u64,
                    self.base_uep + (s.uep & IMV_UEP_MASK) as u64,
                    (s.uep & IMV_DELAYED_BIT) != 0,
                ));
            }
        }
    }
    #[inline(never)]
    fn reset_base(&mut self, assign_epoch: u64, undo_epoch: u64) {
        if !self.slots.is_empty() && self.len > 0 {
            self.slots.fill(ImvSlot::default());
        }
        self.len = 0;
        self.base_ep = assign_epoch.saturating_sub(1);
        self.base_uep = undo_epoch;
        self.min_ep = 1;
        self.max_ep = 0;
    }
    #[inline]
    pub(crate) fn put(&mut self, k: u32, v: u32, assign_epoch: u64, undo_epoch: u64, used_delayed: bool) {
        let Some(ep_off) = assign_epoch.checked_sub(self.base_ep) else {
            self.reset_base(assign_epoch, undo_epoch);
            return self.put(k, v, assign_epoch, undo_epoch, used_delayed);
        };
        let Some(uep_off) = undo_epoch.checked_sub(self.base_uep) else {
            self.reset_base(assign_epoch, undo_epoch);
            return self.put(k, v, assign_epoch, undo_epoch, used_delayed);
        };
        if ep_off < self.min_ep as u64 || ep_off >= u32::MAX as u64 || uep_off >= IMV_DELAYED_BIT as u64 {
            self.reset_base(assign_epoch, undo_epoch);
            return self.put(k, v, assign_epoch, undo_epoch, used_delayed);
        }
        if self.slots.is_empty() {
            self.alloc_slots(IMV_MIN_BITS);
        }
        let ep = ep_off as u32;
        let uep = (uep_off as u32) | if used_delayed { IMV_DELAYED_BIT } else { 0 };
        let i = self.slot(k);
        let s = self.slots[i];
        if s.ep < self.min_ep {
            if 2 * (self.len + 1) > self.slots.len() {
                self.make_room_and_put(k, v, ep, uep);
                return;
            }
            self.slots[i] = ImvSlot { k, v, ep, uep };
            self.len += 1;
            if ep > self.max_ep {
                self.max_ep = ep;
            }
        } else if s.k == k {
            self.slots[i] = ImvSlot { k, v, ep, uep };
            if ep > self.max_ep {
                self.max_ep = ep;
            }
        } else {
            self.put_after(i, k, v, ep, uep);
        }
    }
    #[inline(never)]
    fn put_after(&mut self, mut i: usize, k: u32, v: u32, ep: u32, uep: u32) {
        let mask = self.slots.len() - 1;
        let min_ep = self.min_ep;
        loop {
            i = (i + 1) & mask;
            let s = self.slots[i];
            if s.ep < min_ep {
                break;
            }
            if s.k == k {
                self.slots[i] = ImvSlot { k, v, ep, uep };
                if ep > self.max_ep {
                    self.max_ep = ep;
                }
                return;
            }
        }
        if 2 * (self.len + 1) > self.slots.len() {
            self.make_room_and_put(k, v, ep, uep);
            return;
        }
        self.slots[i] = ImvSlot { k, v, ep, uep };
        self.len += 1;
        if ep > self.max_ep {
            self.max_ep = ep;
        }
    }
    #[inline(never)]
    fn make_room_and_put(&mut self, k: u32, v: u32, ep: u32, uep: u32) {
        if self.len >= MAX_ENTRIES {
            self.slots.fill(ImvSlot::default());
            self.len = 1;
            self.max_ep = ep;
            let i = self.slot(k);
            self.slots[i] = ImvSlot { k, v, ep, uep };
            return;
        }
        let bits = 32 - self.shift + 1;
        let min_ep = self.min_ep;
        let old = std::mem::replace(&mut self.slots, vec![ImvSlot::default(); 1 << bits].into_boxed_slice());
        self.shift = 32 - bits;
        self.len = 0;
        let mask = self.slots.len() - 1;
        for s in old.iter().copied() {
            if s.ep >= min_ep {
                let mut i = self.slot(s.k);
                while self.slots[i].ep >= min_ep {
                    i = (i + 1) & mask;
                }
                self.slots[i] = s;
                self.len += 1;
            }
        }
        let mut i = self.slot(k);
        while self.slots[i].ep >= min_ep {
            i = (i + 1) & mask;
        }
        self.slots[i] = ImvSlot { k, v, ep, uep };
        self.len += 1;
        if ep > self.max_ep {
            self.max_ep = ep;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{IdMemo, ImvMemo, MAX_ENTRIES};

    #[test]
    fn keeps_every_entry_until_cleared() {
        let mut m: IdMemo<u32> = IdMemo::new();
        for k in 0..100_000u64 {
            m.put(k * 7, k as u32);
        }
        assert!((0..100_000u64).all(|k| m.get(k * 7) == Some(k as u32)));
        m.put(7, 5);
        assert_eq!(m.get(7), Some(5));
        m.clear();
        assert_eq!(m.get(7), None);
    }

    #[test]
    fn forgets_everything_at_its_bound_and_shrinks_when_cleared() {
        let mut m: IdMemo<u32> = IdMemo::new();
        for k in 0..MAX_ENTRIES as u64 {
            m.put(k, 1);
        }
        assert_eq!(m.get(0), Some(1));
        m.put(u64::MAX, 2);
        assert_eq!((m.get(0), m.get(u64::MAX)), (None, Some(2)));
        assert_eq!(m.slots.len(), 2 * MAX_ENTRIES);
        m.clear();
        assert_eq!(m.slots.len(), 0);
    }

    #[test]
    fn imv_memo_keeps_clears_and_bounds() {
        let mut m = ImvMemo::new();
        for k in 0..500u32 {
            m.put(k * 7, k + 1, 10, 3, k % 2 == 1);
        }
        assert!((0..500u32).all(|k| m.get(k * 7) == Some((k + 1, 10, 3, k % 2 == 1))));
        let ptr = m.slots_ptr();
        m.clear(11, 4);
        assert_eq!(m.slots_ptr(), ptr);
        assert_eq!(m.get(0), None);
        m.put(0, 99, 11, 4, true);
        assert_eq!(m.get(0), Some((99, 11, 4, true)));
        // Same-epoch clear falls back to zeroing slots.
        m.clear(11, 4);
        assert_eq!(m.get(0), None);
        for k in 0..MAX_ENTRIES as u32 {
            m.put(k, k, 12, 4, false);
        }
        assert_eq!(m.get(0), Some((0, 12, 4, false)));
        m.put(u32::MAX, 42, 12, 4, true);
        assert_eq!((m.get(0), m.get(u32::MAX)), (None, Some((42, 12, 4, true))));
        assert_eq!(m.slots.len(), 2 * MAX_ENTRIES);
        m.clear(13, 5);
        assert_eq!(m.slots.len(), 0);
    }
}
