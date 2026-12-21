//! Hierarchical names with maximal sharing.
//!
//! A name is an index into a table shared by the whole session.
//! Names are few compared with terms and are never discarded, so they have a
//! single tier.

use crate::{
    hash,
    intern::{Blobs, Interner, Item},
};
use bytemuck::{Pod, Zeroable};
use std::{cmp::Ordering, fmt::Write as _};

/// A name. `NameId::ANON` is the anonymous name.
///
/// The numeric value depends on the order in which names were first seen and
/// carries no meaning: order names with [`Names::cmp`], never by index.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, Pod, Zeroable)]
pub struct NameId(pub u32);

impl NameId {
    pub const ANON: NameId = NameId(0);

    #[inline(always)]
    pub const fn is_anon(self) -> bool {
        self.0 == 0
    }
}

/// An interned string.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, Pod, Zeroable)]
pub struct StrId(pub u32);

impl StrId {
    /// The empty string.
    pub const EMPTY: StrId = StrId(0);
}

const KIND_STR: u32 = 0;
const KIND_NUM: u32 = 1;
const KIND_ANON: u32 = 2;

/// A stored name: its prefix and last component, with Lean's `Name.hash`.
#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
pub struct NameNode {
    prefix: u32,
    kind: u32,
    /// A [`StrId`] or the number.
    val: u64,
    hash: u64,
}

impl Item for NameNode {
    #[inline]
    fn table_hash(&self) -> u64 {
        hash::finish(hash::fx(hash::fx(u64::from(self.prefix), u64::from(self.kind)), self.val))
    }

    #[inline]
    fn same(&self, other: &Self) -> bool {
        self.prefix == other.prefix && self.kind == other.kind && self.val == other.val
    }
}

/// The last component of a name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part<'a> {
    Str(&'a str),
    Num(u64),
}

/// The table of names and strings.
pub struct Names {
    nodes: Interner<NameNode>,
    strs: Blobs<u8>,
}

impl Default for Names {
    fn default() -> Self {
        Self::new()
    }
}

impl Names {
    pub fn new() -> Self {
        let names = Self {
            nodes: Interner::default(),
            strs: Blobs::default(),
        };
        names.seed();
        names
    }

    /// A table over the names and strings of an environment pack.
    pub fn with_base(nodes: Interner<NameNode>, strs: Blobs<u8>) -> Self {
        let names = Self { nodes, strs };
        names.seed();
        names
    }

    fn seed(&self) {
        let empty = self.strs.intern(b"");
        assert_eq!(empty, StrId::EMPTY.0);
        let anon = self.nodes.intern(NameNode {
            prefix: u32::MAX,
            kind: KIND_ANON,
            val: 0,
            hash: 1723,
        });
        assert_eq!(anon, NameId::ANON.0);
    }

    pub fn nodes(&self) -> &Interner<NameNode> {
        &self.nodes
    }

    pub fn strings(&self) -> &Blobs<u8> {
        &self.strs
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        false
    }

    #[inline]
    pub fn intern_str(&self, s: &str) -> StrId {
        StrId(self.strs.intern(s.as_bytes()))
    }

    #[inline]
    pub fn string(&self, id: StrId) -> &str {
        // SAFETY: every blob was interned from a `&str`, or comes from a pack
        // whose strings were written from this table.
        unsafe { std::str::from_utf8_unchecked(self.strs.get(id.0)) }
    }

    /// `Name.str prefix s`.
    pub fn str(&self, prefix: NameId, s: &str) -> NameId {
        let sid = self.intern_str(s);
        self.str_id(prefix, sid)
    }

    /// `Name.str prefix s` for an interned string.
    pub fn str_id(&self, prefix: NameId, s: StrId) -> NameId {
        let key = NameNode {
            prefix: prefix.0,
            kind: KIND_STR,
            val: u64::from(s.0),
            hash: 0,
        };
        if let Some(found) = self.nodes.find(&key) {
            return NameId(found);
        }
        let hash = hash::mix(self.hash(prefix), hash::string(self.strs.get(s.0)));
        NameId(self.nodes.intern(NameNode { hash, ..key }))
    }

    /// The interned string `s`, if there is one.
    pub fn find_str_id(&self, s: &str) -> Option<StrId> {
        self.strs.find(s.as_bytes()).map(StrId)
    }

    /// `Name.str prefix s` if that name was made before.
    pub fn find_str(&self, prefix: NameId, s: &str) -> Option<NameId> {
        let sid = self.find_str_id(s)?;
        let key = NameNode { prefix: prefix.0, kind: KIND_STR, val: u64::from(sid.0), hash: 0 };
        self.nodes.find(&key).map(NameId)
    }

    /// `Name.num prefix n` if that name was made before.
    pub fn find_num(&self, prefix: NameId, n: u64) -> Option<NameId> {
        let key = NameNode { prefix: prefix.0, kind: KIND_NUM, val: n, hash: 0 };
        self.nodes.find(&key).map(NameId)
    }

    /// `Name.num prefix n`.
    pub fn num(&self, prefix: NameId, n: u64) -> NameId {
        let key = NameNode {
            prefix: prefix.0,
            kind: KIND_NUM,
            val: n,
            hash: 0,
        };
        if let Some(found) = self.nodes.find(&key) {
            return NameId(found);
        }
        let hash = hash::mix(self.hash(prefix), n);
        NameId(self.nodes.intern(NameNode { hash, ..key }))
    }

    /// The name with these string components and no escaping: `a.b.c`.
    pub fn dotted(&self, s: &str) -> NameId {
        if s.is_empty() {
            return NameId::ANON;
        }
        s.split('.').fold(NameId::ANON, |p, part| match part.parse::<u64>() {
            Ok(n) if !part.is_empty() => self.num(p, n),
            _ => self.str(p, part),
        })
    }

    /// The name with these string components, if every one of them exists.
    pub fn find_dotted(&self, s: &str) -> Option<NameId> {
        if s.is_empty() {
            return Some(NameId::ANON);
        }
        s.split('.').try_fold(NameId::ANON, |p, part| {
            let key = match part.parse::<u64>() {
                Ok(n) => NameNode { prefix: p.0, kind: KIND_NUM, val: n, hash: 0 },
                Err(_) => NameNode {
                    prefix: p.0,
                    kind: KIND_STR,
                    val: u64::from(self.strs.find(part.as_bytes())?),
                    hash: 0,
                },
            };
            self.nodes.find(&key).map(NameId)
        })
    }

    /// Lean's `Name.hash`.
    #[inline]
    pub fn hash(&self, n: NameId) -> u64 {
        self.nodes.get_ref(n.0).hash
    }

    /// The prefix of a name; the anonymous name is its own prefix.
    #[inline]
    pub fn prefix(&self, n: NameId) -> NameId {
        if n.is_anon() { n } else { NameId(self.nodes.get_ref(n.0).prefix) }
    }

    /// The prefix and last component, or `None` for the anonymous name.
    #[inline]
    pub fn split(&self, n: NameId) -> Option<(NameId, Part<'_>)> {
        let node = self.nodes.get_ref(n.0);
        match node.kind {
            KIND_STR => Some((NameId(node.prefix), Part::Str(self.string(StrId(node.val as u32))))),
            KIND_NUM => Some((NameId(node.prefix), Part::Num(node.val))),
            _ => None,
        }
    }

    /// The last component when it is a string.
    pub fn last_str(&self, n: NameId) -> Option<&str> {
        match self.split(n)? {
            (_, Part::Str(s)) => Some(s),
            _ => None,
        }
    }

    pub fn last_str_id(&self, n: NameId) -> Option<StrId> {
        let node = self.nodes.get_ref(n.0);
        (node.kind == KIND_STR).then_some(StrId(node.val as u32))
    }

    pub fn is_str(&self, n: NameId) -> bool {
        self.nodes.get_ref(n.0).kind == KIND_STR
    }

    pub fn is_num(&self, n: NameId) -> bool {
        self.nodes.get_ref(n.0).kind == KIND_NUM
    }

    /// The number of components.
    pub fn depth(&self, mut n: NameId) -> usize {
        let mut d = 0;
        while !n.is_anon() {
            d += 1;
            n = self.prefix(n);
        }
        d
    }

    /// The components from the root.
    pub fn parts(&self, mut n: NameId) -> Vec<Part<'_>> {
        let mut out = Vec::new();
        while let Some((p, part)) = self.split(n) {
            out.push(part);
            n = p;
        }
        out.reverse();
        out
    }

    /// `Name.isPrefixOf`: whether `p` is `n` or one of its prefixes.
    pub fn is_prefix_of(&self, p: NameId, mut n: NameId) -> bool {
        loop {
            if p == n {
                return true;
            }
            if n.is_anon() {
                return false;
            }
            n = self.prefix(n);
        }
    }

    /// `Name.append`: the components of `b` after those of `a`.
    pub fn append(&self, a: NameId, b: NameId) -> NameId {
        if a.is_anon() {
            return b;
        }
        let node = *self.nodes.get_ref(b.0);
        match node.kind {
            KIND_STR => {
                let p = self.append(a, NameId(node.prefix));
                self.str_id(p, StrId(node.val as u32))
            }
            KIND_NUM => {
                let p = self.append(a, NameId(node.prefix));
                self.num(p, node.val)
            }
            _ => a,
        }
    }

    /// `Name.replacePrefix`: `n` with its prefix `from` replaced by `to`.
    pub fn replace_prefix(&self, n: NameId, from: NameId, to: NameId) -> NameId {
        if n == from {
            return to;
        }
        let node = *self.nodes.get_ref(n.0);
        match node.kind {
            KIND_STR => {
                let p = self.replace_prefix(NameId(node.prefix), from, to);
                self.str_id(p, StrId(node.val as u32))
            }
            KIND_NUM => {
                let p = self.replace_prefix(NameId(node.prefix), from, to);
                self.num(p, node.val)
            }
            _ => n,
        }
    }

    /// Lean's `Name.hasMacroScopes`: whether the name was made hygienic by
    /// a macro expansion (`x._@.Module._hyg.42`).
    pub fn has_macro_scopes(&self, mut n: NameId) -> bool {
        loop {
            match self.split(n) {
                Some((_, Part::Str(s))) => return s == "_hyg",
                Some((prefix, Part::Num(_))) => n = prefix,
                None => return false,
            }
        }
    }

    /// Lean's `Name.eraseMacroScopes`: the name a hygienic name was made
    /// from; the name itself when it has no macro scopes.
    pub fn erase_macro_scopes(&self, n: NameId) -> NameId {
        if !self.has_macro_scopes(n) {
            return n;
        }
        let mut m = n;
        while let Some((prefix, part)) = self.split(m) {
            if matches!(part, Part::Str("_@")) {
                return prefix;
            }
            m = prefix;
        }
        NameId::ANON
    }

    /// The first component, as a name of one component.
    pub fn root(&self, mut n: NameId) -> NameId {
        loop {
            let p = self.prefix(n);
            if p.is_anon() {
                return n;
            }
            n = p;
        }
    }

    /// `Name.cmp`: the structural order Lean uses for names.
    pub fn cmp(&self, a: NameId, b: NameId) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        let (na, nb) = (self.nodes.get_ref(a.0), self.nodes.get_ref(b.0));
        match (na.kind, nb.kind) {
            (KIND_ANON, KIND_ANON) => Ordering::Equal,
            (KIND_ANON, _) => Ordering::Less,
            (_, KIND_ANON) => Ordering::Greater,
            (KIND_NUM, KIND_STR) => Ordering::Less,
            (KIND_STR, KIND_NUM) => Ordering::Greater,
            (KIND_NUM, _) => self
                .cmp(NameId(na.prefix), NameId(nb.prefix))
                .then_with(|| na.val.cmp(&nb.val)),
            _ => self.cmp(NameId(na.prefix), NameId(nb.prefix)).then_with(|| {
                self.strs.get(na.val as u32).cmp(self.strs.get(nb.val as u32))
            }),
        }
    }

    /// `Name.quickCmp`: by hash, then structurally.
    pub fn quick_cmp(&self, a: NameId, b: NameId) -> Ordering {
        self.hash(a).cmp(&self.hash(b)).then_with(|| self.cmp(a, b))
    }

    /// Write the components separated by dots, without escaping.
    pub fn write(&self, n: NameId, out: &mut String) {
        match self.split(n) {
            None => out.push_str("[anonymous]"),
            Some((p, part)) => {
                if !p.is_anon() {
                    self.write(p, out);
                    out.push('.');
                }
                match part {
                    Part::Str(s) => out.push_str(s),
                    Part::Num(k) => {
                        let _ = write!(out, "{k}");
                    }
                }
            }
        }
    }

    /// The components separated by dots, without escaping.
    pub fn display(&self, n: NameId) -> String {
        let mut s = String::new();
        self.write(n, &mut s);
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_shared_and_hash_like_lean() {
        let names = Names::new();
        let nat = names.str(NameId::ANON, "Nat");
        let add = names.str(nat, "add");
        assert_eq!(names.dotted("Nat.add"), add);
        assert_eq!(names.find_dotted("Nat.add"), Some(add));
        assert_eq!(names.find_dotted("Nat.sub"), None);
        // Values printed by Lean 4.36.0.
        assert_eq!(names.hash(NameId::ANON), 1723);
        assert_eq!(names.hash(nat), 11442535297760353691);
        assert_eq!(names.hash(add), 17073733886952259026);
        assert_eq!(names.hash(names.num(names.dotted("a"), 1)), 1053470090344463766);
        assert_eq!(names.hash(names.dotted("_uniq.231")), 3538185139018537777);
        assert_eq!(names.display(add), "Nat.add");
        assert_eq!(names.display(names.dotted("_uniq.231")), "_uniq.231");
        assert_eq!(names.parts(add), [Part::Str("Nat"), Part::Str("add")]);
    }

    #[test]
    fn structural_operations() {
        let names = Names::new();
        let a = names.dotted("A.B");
        let c = names.dotted("C.D");
        assert_eq!(names.display(names.append(a, c)), "A.B.C.D");
        assert_eq!(names.append(NameId::ANON, c), c);
        assert!(names.is_prefix_of(names.dotted("A"), a));
        assert!(names.is_prefix_of(a, a));
        assert!(!names.is_prefix_of(a, names.dotted("A")));
        assert!(names.is_prefix_of(NameId::ANON, a));
        let r = names.replace_prefix(names.dotted("A.B.x"), a, c);
        assert_eq!(names.display(r), "C.D.x");
        assert_eq!(names.root(names.dotted("A.B.x")), names.dotted("A"));
        assert_eq!(names.depth(r), 3);
    }

    #[test]
    fn order_is_lean_name_cmp() {
        let names = Names::new();
        let n = |s: &str| names.dotted(s);
        assert_eq!(names.cmp(NameId::ANON, n("a")), Ordering::Less);
        assert_eq!(names.cmp(n("a"), n("b")), Ordering::Less);
        assert_eq!(names.cmp(n("a.z"), n("b.a")), Ordering::Less);
        assert_eq!(names.cmp(n("a.b"), n("a")), Ordering::Greater);
        // A numeric component sorts before a string component.
        assert_eq!(names.cmp(names.num(n("a"), 5), n("a.b")), Ordering::Less);
        assert_eq!(names.cmp(names.num(n("a"), 5), names.num(n("a"), 7)), Ordering::Less);
        assert_eq!(names.cmp(n("a.b"), n("a.b")), Ordering::Equal);
    }
}
