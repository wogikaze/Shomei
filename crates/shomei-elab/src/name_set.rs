//! Persistent sets of interned names, sharing fixed-size bit pages between environment views.
use super::Name;
use rustc_hash::FxBuildHasher;
use std::rc::Rc;
use std::sync::Arc;

const PAGE_BITS: u32 = 12;
const WORDS: usize = (1 << PAGE_BITS) / 64;

#[derive(Clone)]
struct MappedBits {
    backing: Arc<memmap2::Mmap>,
    off: usize,
    len: usize,
}

impl MappedBits {
    #[inline]
    fn words(&self) -> &[u64] {
        bytemuck::cast_slice(&self.backing[self.off..self.off + self.len])
    }

    #[inline(always)]
    fn contains(&self, name: Name) -> bool {
        let idx = name.0 as usize;
        let b = idx >> 3;
        b < self.len && (self.backing[self.off + b] & (1u8 << (idx & 7))) != 0
    }
}

#[derive(Clone, Default, serde::Deserialize)]
pub struct NameSet {
    pages: im::HashMap<u32, Rc<Vec<u64>>, FxBuildHasher>,
    #[serde(skip)]
    base: Option<MappedBits>,
}

impl serde::Serialize for NameSet {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        debug_assert!(self.base.is_none(), "mapped NameSet must be encoded explicitly rather than serialized directly");
        let mut s = serializer.serialize_struct("NameSet", 1)?;
        s.serialize_field("pages", &self.pages)?;
        s.end()
    }
}

impl std::fmt::Debug for NameSet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NameSet").field("pages", &self.pages.len()).field("mapped", &self.base.is_some()).finish()
    }
}

impl PartialEq for NameSet {
    fn eq(&self, other: &Self) -> bool {
        if self.base.is_none() && other.base.is_none() {
            return self.pages == other.pages;
        }
        let mut a = self.to_vec();
        let mut b = other.to_vec();
        a.sort_unstable_by_key(|n| n.0);
        b.sort_unstable_by_key(|n| n.0);
        a == b
    }
}

impl Eq for NameSet {}

impl NameSet {
    pub(crate) fn from_mapped_bits(backing: Arc<memmap2::Mmap>, off: usize, len: usize) -> Self {
        Self { pages: Default::default(), base: Some(MappedBits { backing, off, len }) }
    }

    #[inline(always)]
    pub fn contains(&self, name: &Name) -> bool {
        if !self.pages.is_empty() {
            let bit = name.0 & ((1 << PAGE_BITS) - 1);
            if self.pages.get(&(name.0 >> PAGE_BITS)).is_some_and(|page| page[bit as usize / 64] & (1 << (bit % 64)) != 0) {
                return true;
            }
        }
        self.base.as_ref().is_some_and(|b| b.contains(*name))
    }

    pub fn insert(&mut self, name: Name) -> bool {
        if self.contains(&name) { return false; }
        let bit = name.0 & ((1 << PAGE_BITS) - 1);
        let page = self.pages.entry(name.0 >> PAGE_BITS).or_insert_with(|| Rc::new(vec![0; WORDS]));
        Rc::make_mut(page)[bit as usize / 64] |= 1 << (bit % 64);
        true
    }

    pub fn clear(&mut self) {
        self.pages.clear();
        self.base = None;
    }

    pub(crate) fn to_vec(&self) -> Vec<Name> {
        let mut out = Vec::new();
        if let Some(base) = &self.base {
            for (wi, &w) in base.words().iter().enumerate() {
                let mut x = w;
                let lo = (wi as u32) << 6;
                while x != 0 {
                    let b = x.trailing_zeros();
                    out.push(Name(lo | b));
                    x &= x - 1;
                }
            }
        }
        for (&page_idx, words) in &self.pages {
            let page_base = page_idx << PAGE_BITS;
            for (wi, &w) in words.iter().enumerate() {
                let mut x = w;
                let lo = page_base | ((wi as u32) << 6);
                while x != 0 {
                    let b = x.trailing_zeros();
                    let n = Name(lo | b);
                    if !self.base.as_ref().is_some_and(|base| base.contains(n)) {
                        out.push(n);
                    }
                    x &= x - 1;
                }
            }
        }
        out
    }
}

impl FromIterator<Name> for NameSet {
    fn from_iter<T: IntoIterator<Item = Name>>(names: T) -> Self {
        let mut set = Self::default();
        for name in names { set.insert(name); }
        set
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pages_isolate_environment_branches_and_round_trip() {
        let mut current: NameSet = [Name(0), Name(63), Name(64), Name(4095), Name(u32::MAX)].into_iter().collect();
        let mut saved = current.clone();
        let shared = current.pages.get(&0).unwrap().clone();
        assert!(Rc::ptr_eq(&shared, saved.pages.get(&0).unwrap()));
        assert!(!current.insert(Name(63)));
        assert!(Rc::ptr_eq(&shared, current.pages.get(&0).unwrap()));
        current.insert(Name(65));
        saved.insert(Name(4096));
        for value in [0, 63, 64, 4095, u32::MAX] {
            assert!(current.contains(&Name(value)));
            assert!(saved.contains(&Name(value)));
        }
        assert!(!saved.contains(&Name(65)));
        assert!(!current.contains(&Name(4096)));
        let bytes = bincode::serialize(&saved).unwrap();
        let restored: NameSet = bincode::deserialize(&bytes).unwrap();
        for value in [0, 63, 64, 65, 4095, 4096, u32::MAX] {
            assert_eq!(restored.contains(&Name(value)), saved.contains(&Name(value)));
        }
        current.clear();
        assert!(!current.contains(&Name(0)));
        assert!(saved.contains(&Name(0)));
    }
}
