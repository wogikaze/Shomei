//! Hash maps and sets lent to traversals that need an exact memo, so that each traversal does not grow its table
//! from empty. A table that grew large is dropped rather than kept, as clearing costs its capacity.
use super::Meta;
use crate::expr::Expr;
use rustc_hash::FxHashMap;

const SET_MIN_BITS: u32 = 7;
const SET_KEEP_BITS: u32 = 12;

/// Generation-tagged open-addressed `Expr` set (8 bytes/slot), cleared in O(1) when returned to `MemoPool`.
pub(crate) struct ExprSet {
    slots: Box<[(u32, u32)]>,
    shift: u32,
    epoch: u32,
    len: usize,
}

impl Default for ExprSet {
    fn default() -> Self {
        Self::new()
    }
}

impl ExprSet {
    pub(crate) fn new() -> Self {
        Self { slots: vec![(0, 0); 1 << SET_MIN_BITS].into_boxed_slice(), shift: 32 - SET_MIN_BITS, epoch: 1, len: 0 }
    }

    #[inline(always)]
    fn home(&self, id: u32) -> usize {
        (id.wrapping_mul(0x9E37_79B9) >> self.shift) as usize
    }

    #[inline]
    pub(crate) fn contains(&self, e: &Expr) -> bool {
        let id = e.0;
        let g = self.epoch;
        let mask = self.slots.len() - 1;
        let mut i = self.home(id);
        loop {
            let (k, s) = self.slots[i];
            if s != g { return false; }
            if k == id { return true; }
            i = (i + 1) & mask;
        }
    }

    #[inline]
    pub(crate) fn insert(&mut self, e: Expr) -> bool {
        let id = e.0;
        let g = self.epoch;
        let mask = self.slots.len() - 1;
        let mut i = self.home(id);
        loop {
            let (k, s) = self.slots[i];
            if s != g {
                self.slots[i] = (id, g);
                self.len += 1;
                if self.len * 2 > self.slots.len() {
                    self.grow();
                }
                return true;
            }
            if k == id {
                return false;
            }
            i = (i + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let next_bits = (32 - self.shift) + 1;
        let next_shift = 32 - next_bits;
        let mask = (1usize << next_bits) - 1;
        let mut next = vec![(0u32, 0u32); 1 << next_bits].into_boxed_slice();
        let g = self.epoch;
        for &(k, s) in self.slots.iter() {
            if s == g {
                let mut i = (k.wrapping_mul(0x9E37_79B9) >> next_shift) as usize;
                while next[i].1 == 1 {
                    i = (i + 1) & mask;
                }
                next[i] = (k, 1);
            }
        }
        self.slots = next;
        self.shift = next_shift;
        self.epoch = 1;
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        if self.len == 0 {
            return;
        }
        self.len = 0;
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.slots.fill((0, 0));
            self.epoch = 1;
        }
    }
}

#[derive(Default)]
pub struct MemoPool {
    maps: Vec<FxHashMap<Expr, Expr>>,
    sets: Vec<ExprSet>,
}

/// The largest capacity a returned table may have to be kept.
const KEEP: usize = 1 << 12;

impl Meta {
    pub(crate) fn take_map(&mut self) -> FxHashMap<Expr, Expr> {
        self.memo_pool.maps.pop().unwrap_or_default()
    }
    pub(crate) fn give_map(&mut self, mut m: FxHashMap<Expr, Expr>) {
        if m.capacity() <= KEEP {
            m.clear();
            self.memo_pool.maps.push(m);
        }
    }
    pub(crate) fn take_set(&mut self) -> ExprSet {
        self.memo_pool.sets.pop().unwrap_or_default()
    }
    pub(crate) fn give_set(&mut self, mut s: ExprSet) {
        if s.slots.len() <= (1 << SET_KEEP_BITS) {
            s.clear();
            self.memo_pool.sets.push(s);
        }
    }
}
