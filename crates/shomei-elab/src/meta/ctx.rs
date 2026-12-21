use super::Ctx;
use std::cell::Cell;

const BITS: u32 = 14;

/// Membership in immutable context nodes, discarded when their declaration ends. The table is made on the first
/// answer it keeps.
pub(super) struct Membership {
    entries: std::cell::OnceCell<Box<[Cell<(u64, u32)>; 1 << BITS]>>,
    epoch: u32,
}

impl Default for Membership {
    fn default() -> Self {
        Self { entries: std::cell::OnceCell::new(), epoch: 2 }
    }
}

impl Membership {
    fn key(c: Ctx, x: u32) -> u64 {
        c.0 as u64 | (x as u64) << 32
    }

    fn slot(key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - BITS)) as usize
    }

    pub(super) fn get(&self, c: Ctx, x: u32) -> Option<bool> {
        let key = Self::key(c, x);
        let (k, tag) = self.entries.get()?[Self::slot(key)].get();
        (k == key && tag & !1 == self.epoch).then_some(tag & 1 != 0)
    }

    pub(super) fn put(&self, c: Ctx, x: u32, value: bool) {
        let key = Self::key(c, x);
        let entries = self.entries.get_or_init(|| vec![Cell::new((0, 0)); 1 << BITS].into_boxed_slice().try_into().unwrap());
        entries[Self::slot(key)].set((key, self.epoch | value as u32));
    }

    pub(super) fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(2);
        if self.epoch == 0 {
            if let Some(entries) = self.entries.get_mut() {
                entries.fill(Cell::new((0, 0)));
            }
            self.epoch = 2;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::expr::BI;
    use crate::meta::Meta;
    use crate::name::Name;

    #[test]
    fn membership_distinguishes_erased_and_branched_contexts_and_reset() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(vec![]), Default::default());
        let prop = m.st.prop();
        let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let ca = m.lctx;
        let b = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let cb = m.lctx;
        let (a, b) = (m.fvar_id(a), m.fvar_id(b));
        let erased = m.ctx_erase(cb, &[a]);
        for _ in 0..2 {
            assert!(m.ctx_contains(cb, a));
            assert!(m.ctx_contains(cb, b));
            assert!(!m.ctx_contains(ca, b));
            assert!(!m.ctx_contains(erased, a));
            assert!(m.ctx_contains(erased, b));
        }
        m.clear_ctx_membership();
        assert!(m.ctx_contains(cb, a));
        m.reset();
        let prop = m.st.prop();
        let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let x = m.fvar_id(x);
        assert!(m.ctx_contains(m.lctx, x));
        assert!(!m.ctx_contains(Ctx(0), x));
        m.lctx = Ctx(0);
        let y = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        assert_eq!(m.lctx, cb);
        assert!(!m.ctx_contains(m.lctx, x));
        assert!(m.ctx_contains(m.lctx, m.fvar_id(y)));
    }

    #[test]
    fn membership_epoch_wrap_cannot_reuse_entries() {
        let mut m = Membership::default();
        m.epoch = u32::MAX - 1;
        m.put(Ctx(1), 2, false);
        assert_eq!(m.get(Ctx(1), 2), Some(false));
        m.clear();
        assert_eq!(m.get(Ctx(1), 2), None);
    }

    #[test]
    fn membership_preserves_long_shared_erased_and_reordered_contexts() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(vec![]), Default::default());
        let prop = m.st.prop();
        let mut xs = Vec::new();
        let mut contexts = Vec::new();
        for _ in 0..160 {
            let e = m.push_local_raw(Name::ANON, prop, None, BI::Default);
            xs.push(m.fvar_id(e));
            contexts.push(m.lctx);
        }
        let original = m.lctx;
        for &x in &xs { contexts.push(m.ctx_erase(original, &[x])); }
        let mut reversed = Ctx(0);
        for &x in xs.iter().rev().chain(xs.iter()) {
            reversed = m.push_node_pub(reversed, x);
            contexts.push(reversed);
        }
        for c in contexts.into_iter().rev() {
            let expected = m.ctx_fvars(c);
            for &x in &xs {
                assert_eq!(m.ctx_contains(c, x), expected.contains(&x));
                assert_eq!(m.ctx_contains(c, x), expected.contains(&x));
            }
        }
        m.clear_ctx_membership();
        for &x in &xs { assert!(m.ctx_contains(reversed, x)); }
    }
    #[test]
    fn name_index_preserves_shadowing_erasure_branches_and_reset() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(vec![]), Default::default());
        let prop = m.st.prop();
        let name = m.n("x");
        let missing = m.n("missing");
        let mut contexts = vec![Ctx(0)];
        for i in 0..32 {
            let name = if i % 3 == 0 { name } else { m.n(&format!("x{i}")) };
            m.push_local_raw(name, prop, None, BI::Default);
            contexts.push(m.lctx);
        }
        let last = *contexts.last().unwrap();
        for x in m.ctx_fvars(last) { contexts.push(m.ctx_erase(last, &[x])); }
        for c in contexts {
            for query in [name, missing] {
                let expected = m.ctx_fvars(c).into_iter().rev().find(|&x| m.fdecl(x).name == query);
                assert_eq!(m.ctx_find_name(c, query), expected);
                assert_eq!(m.ctx_find_name(c, query), expected);
            }
        }
        m.reset();
        assert_eq!(m.ctx_find_name(Ctx(0), name), None);
        let prop = m.st.prop();
        let v = m.push_local_raw(name, prop, None, BI::Default);
        assert_eq!(m.ctx_find_name(m.lctx, name), Some(m.fvar_id(v)));
    }

}
