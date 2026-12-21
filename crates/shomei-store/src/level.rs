//! Universe levels with maximal sharing.
//!
//! Like names, levels live in a single table shared by the session.
//! A level metavariable is identified by a number that is only meaningful
//! inside the declaration being elaborated; the node itself is shared.

use crate::{
    hash,
    intern::{Blobs, Interner, Item},
    name::{NameId, Names},
};
use bytemuck::{Pod, Zeroable};

/// A universe level. `LevelId::ZERO` is `0`.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, Pod, Zeroable)]
pub struct LevelId(pub u32);

impl LevelId {
    pub const ZERO: LevelId = LevelId(0);
    /// `1`, the level of `Type`.
    pub const ONE: LevelId = LevelId(1);
}

/// A list of universe levels (the arguments of a constant).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, Pod, Zeroable)]
pub struct LevelsId(pub u32);

impl LevelsId {
    /// The empty list.
    pub const NIL: LevelsId = LevelsId(0);
}

/// A universe level metavariable of the declaration being elaborated.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct LMVarId(pub u32);

const TAG_ZERO: u8 = 0;
const TAG_SUCC: u8 = 1;
const TAG_MAX: u8 = 2;
const TAG_IMAX: u8 = 3;
const TAG_PARAM: u8 = 4;
const TAG_MVAR: u8 = 5;

const HAS_MVAR: u8 = 1;
const HAS_PARAM: u8 = 2;

/// A stored level with Lean's `Level.Data` (hash, depth, flags).
#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
pub struct LevelNode {
    tag: u8,
    flags: u8,
    _pad: u16,
    a: u32,
    b: u32,
    hash: u32,
    depth: u32,
}

impl Item for LevelNode {
    #[inline]
    fn table_hash(&self) -> u64 {
        hash::finish(hash::fx(hash::fx(u64::from(self.tag), u64::from(self.a)), u64::from(self.b)))
    }

    #[inline]
    fn same(&self, other: &Self) -> bool {
        self.tag == other.tag && self.a == other.a && self.b == other.b
    }
}

/// The view of a level.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum L {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
    MVar(LMVarId),
}

/// The table of universe levels and level lists.
pub struct Levels {
    nodes: Interner<LevelNode>,
    lists: Blobs<u32>,
}

impl Default for Levels {
    fn default() -> Self {
        Self::new()
    }
}

impl Levels {
    pub fn new() -> Self {
        let levels = Self {
            nodes: Interner::default(),
            lists: Blobs::default(),
        };
        levels.seed();
        levels
    }

    /// A table over the levels of an environment pack.
    pub fn with_base(nodes: Interner<LevelNode>, lists: Blobs<u32>) -> Self {
        let levels = Self { nodes, lists };
        levels.seed();
        levels
    }

    fn seed(&self) {
        assert_eq!(self.lists.intern(&[]), LevelsId::NIL.0);
        let zero = self.nodes.intern(LevelNode {
            tag: TAG_ZERO,
            flags: 0,
            _pad: 0,
            a: 0,
            b: 0,
            hash: 2221,
            depth: 0,
        });
        assert_eq!(zero, LevelId::ZERO.0);
        assert_eq!(self.succ(LevelId::ZERO), LevelId::ONE);
    }

    pub fn nodes(&self) -> &Interner<LevelNode> {
        &self.nodes
    }

    pub fn lists(&self) -> &Blobs<u32> {
        &self.lists
    }

    fn mk(&self, tag: u8, a: u32, b: u32, data: impl FnOnce() -> (u64, u32, u8)) -> LevelId {
        let key = LevelNode { tag, flags: 0, _pad: 0, a, b, hash: 0, depth: 0 };
        if let Some(found) = self.nodes.find(&key) {
            return LevelId(found);
        }
        let (hash, depth, flags) = data();
        LevelId(self.nodes.intern(LevelNode {
            flags,
            hash: hash as u32,
            depth: depth.min(0xff_ffff),
            ..key
        }))
    }

    pub fn succ(&self, u: LevelId) -> LevelId {
        self.mk(TAG_SUCC, u.0, 0, || {
            let n = self.nodes.get_ref(u.0);
            (hash::mix(2243, u64::from(n.hash)), n.depth + 1, n.flags)
        })
    }

    fn binary(&self, tag: u8, seed: u64, u: LevelId, v: LevelId) -> LevelId {
        self.mk(tag, u.0, v.0, || {
            let (a, b) = (self.nodes.get_ref(u.0), self.nodes.get_ref(v.0));
            (
                hash::mix(seed, hash::mix(u64::from(a.hash), u64::from(b.hash))),
                a.depth.max(b.depth) + 1,
                a.flags | b.flags,
            )
        })
    }

    /// `Level.max u v`, without simplification.
    pub fn max(&self, u: LevelId, v: LevelId) -> LevelId {
        self.binary(TAG_MAX, 2251, u, v)
    }

    /// `Level.imax u v`, without simplification.
    pub fn imax(&self, u: LevelId, v: LevelId) -> LevelId {
        self.binary(TAG_IMAX, 2267, u, v)
    }

    pub fn param(&self, names: &Names, name: NameId) -> LevelId {
        self.mk(TAG_PARAM, name.0, 0, || (hash::mix(2239, names.hash(name)), 0, HAS_PARAM))
    }

    pub fn mvar(&self, id: LMVarId) -> LevelId {
        self.mk(TAG_MVAR, id.0, 0, || (hash::mix(2237, u64::from(id.0)), 0, HAS_MVAR))
    }

    /// The level `n`.
    pub fn of_nat(&self, n: u32) -> LevelId {
        (0..n).fold(LevelId::ZERO, |u, _| self.succ(u))
    }

    #[inline]
    pub fn view(&self, u: LevelId) -> L {
        let n = self.nodes.get_ref(u.0);
        match n.tag {
            TAG_ZERO => L::Zero,
            TAG_SUCC => L::Succ(LevelId(n.a)),
            TAG_MAX => L::Max(LevelId(n.a), LevelId(n.b)),
            TAG_IMAX => L::IMax(LevelId(n.a), LevelId(n.b)),
            TAG_PARAM => L::Param(NameId(n.a)),
            _ => L::MVar(LMVarId(n.a)),
        }
    }

    /// Lean's `Level.hash`.
    #[inline]
    pub fn hash(&self, u: LevelId) -> u64 {
        u64::from(self.nodes.get_ref(u.0).hash)
    }

    #[inline]
    pub fn depth(&self, u: LevelId) -> u32 {
        self.nodes.get_ref(u.0).depth
    }

    #[inline]
    pub fn has_mvar(&self, u: LevelId) -> bool {
        self.nodes.get_ref(u.0).flags & HAS_MVAR != 0
    }

    #[inline]
    pub fn has_param(&self, u: LevelId) -> bool {
        self.nodes.get_ref(u.0).flags & HAS_PARAM != 0
    }

    /// Intern a list of levels.
    pub fn list(&self, levels: &[LevelId]) -> LevelsId {
        LevelsId(self.lists.intern(bytemuck::cast_slice(levels)))
    }

    #[inline]
    pub fn list_items(&self, list: LevelsId) -> &[LevelId] {
        bytemuck::cast_slice(self.lists.get(list.0))
    }

    /// `(any hasMVar, any hasParam)` over a list.
    pub fn list_flags(&self, list: LevelsId) -> (bool, bool) {
        self.list_items(list)
            .iter()
            .fold((false, false), |(m, p), &u| (m | self.has_mvar(u), p | self.has_param(u)))
    }

    /// Lean's `hash (us : List Level)`.
    pub fn list_hash(&self, list: LevelsId) -> u64 {
        self.list_items(list).iter().fold(7, |h, &u| hash::mix(h, self.hash(u)))
    }

    /// Replace level parameters: `subst(name)` is the level for a parameter,
    /// or `None` to keep it.
    pub fn replace_params(
        &self,
        names: &Names,
        u: LevelId,
        subst: &mut impl FnMut(NameId) -> Option<LevelId>,
    ) -> LevelId {
        if !self.has_param(u) {
            return u;
        }
        match self.view(u) {
            L::Zero | L::MVar(_) => u,
            L::Param(n) => subst(n).unwrap_or(u),
            L::Succ(a) => {
                let a2 = self.replace_params(names, a, subst);
                if a2 == a { u } else { self.succ(a2) }
            }
            L::Max(a, b) => {
                let (a2, b2) = (self.replace_params(names, a, subst), self.replace_params(names, b, subst));
                if a2 == a && b2 == b { u } else { self.max(a2, b2) }
            }
            L::IMax(a, b) => {
                let (a2, b2) = (self.replace_params(names, a, subst), self.replace_params(names, b, subst));
                if a2 == a && b2 == b { u } else { self.imax(a2, b2) }
            }
        }
    }

    /// `Level.instantiateParams`: substitute `params[i] := args[i]`.
    pub fn instantiate_params(
        &self,
        names: &Names,
        u: LevelId,
        params: &[NameId],
        args: &[LevelId],
    ) -> LevelId {
        self.replace_params(names, u, &mut |n| {
            params.iter().position(|&p| p == n).and_then(|i| args.get(i).copied())
        })
    }

    /// Write a level the way Lean prints it (`max u (v+1)`).
    pub fn write(&self, names: &Names, u: LevelId, out: &mut String) {
        self.write_prec(names, u, false, out);
    }

    fn write_prec(&self, names: &Names, u: LevelId, parens: bool, out: &mut String) {
        use std::fmt::Write as _;
        let (mut base, mut offset) = (u, 0u32);
        while let L::Succ(a) = self.view(base) {
            base = a;
            offset += 1;
        }
        let view = self.view(base);
        if view == L::Zero {
            let _ = write!(out, "{offset}");
            return;
        }
        let compound = matches!(view, L::Max(..) | L::IMax(..));
        let wrap = (parens && (offset > 0 || compound)) || (offset > 0 && compound);
        if wrap {
            out.push('(');
        }
        // `(max a b)+1` keeps its inner parentheses when wrapped again.
        let inner = wrap && offset > 0 && compound && parens;
        if inner {
            out.push('(');
        }
        match view {
            L::Param(n) => names.write(n, out),
            L::MVar(m) => {
                let _ = write!(out, "?u.{}", m.0);
            }
            L::Max(a, b) | L::IMax(a, b) => {
                out.push_str(if matches!(view, L::Max(..)) { "max " } else { "imax " });
                self.write_prec(names, a, true, out);
                out.push(' ');
                self.write_prec(names, b, true, out);
            }
            L::Zero | L::Succ(_) => unreachable!(),
        }
        if inner {
            out.push(')');
        }
        if offset > 0 && compound && !parens {
            out.push(')');
        }
        if offset > 0 {
            let _ = write!(out, "+{offset}");
        }
        if wrap && !(offset > 0 && compound && !parens) {
            out.push(')');
        }
    }

    pub fn display(&self, names: &Names, u: LevelId) -> String {
        let mut s = String::new();
        self.write(names, u, &mut s);
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn levels_are_shared_and_hash_like_lean() {
        let names = Names::new();
        let levels = Levels::new();
        let u = levels.param(&names, names.dotted("u"));
        let v = levels.param(&names, names.dotted("v"));
        assert_eq!(levels.succ(LevelId::ZERO), LevelId::ONE);
        assert_eq!(levels.max(u, LevelId::ONE), levels.max(u, LevelId::ONE));
        assert_ne!(levels.max(u, v), levels.max(v, u));
        // Values printed by Lean 4.36.0.
        assert_eq!(levels.hash(LevelId::ZERO), 2221);
        assert_eq!(levels.hash(LevelId::ONE), 1521422772);
        assert_eq!(levels.hash(u), 2600233236);
        assert_eq!(levels.hash(levels.max(u, LevelId::ONE)), 1754578037);
        assert_eq!(levels.hash(levels.imax(u, v)), 1471102244);
        assert!(levels.has_param(levels.imax(u, v)));
        assert!(!levels.has_mvar(levels.imax(u, v)));
        assert!(levels.has_mvar(levels.max(u, levels.mvar(LMVarId(3)))));
        assert_eq!(levels.depth(levels.succ(levels.max(u, LevelId::ONE))), 3);
    }

    #[test]
    fn lists_and_instantiation() {
        let names = Names::new();
        let levels = Levels::new();
        let (nu, nv) = (names.dotted("u"), names.dotted("v"));
        let u = levels.param(&names, nu);
        let v = levels.param(&names, nv);
        let l = levels.list(&[u, v]);
        assert_eq!(levels.list(&[u, v]), l);
        assert_eq!(levels.list_items(l), [u, v]);
        assert_eq!(levels.list(&[]), LevelsId::NIL);
        assert_eq!(levels.list_flags(l), (false, true));

        let body = levels.max(levels.succ(u), levels.imax(v, u));
        let two = levels.of_nat(2);
        let inst = levels.instantiate_params(&names, body, &[nu, nv], &[two, LevelId::ZERO]);
        assert_eq!(inst, levels.max(levels.succ(two), levels.imax(LevelId::ZERO, two)));
        assert_eq!(levels.display(&names, body), "max (u+1) (imax v u)");
        assert_eq!(levels.display(&names, levels.succ(body)), "(max (u+1) (imax v u))+1");
        assert_eq!(levels.display(&names, two), "2");
    }
}
