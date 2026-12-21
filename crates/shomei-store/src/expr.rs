//! Term nodes.
//!
//! A term is a 32 bit index.
//! The node it names holds the children and the data Lean caches for an
//! `Expr` (`Expr.Data`): the hash, the approximate depth, the range of loose
//! bound variables and the flags for free variables, metavariables, level
//! metavariables and level parameters.
//! The hash is the one Lean computes, so two terms that Lean hashes alike are
//! hashed alike here.
//!
//! An index never encodes a source position or any diagnostic information:
//! the same structure always has the same index within a tier.

use crate::{
    hash,
    intern::Item,
    level::{LevelId, LevelsId},
    name::{NameId, StrId},
};
use bytemuck::{Pod, Zeroable};

/// A term.
///
/// The top bit selects the tier: clear for the persistent tier shared by the
/// session, set for the scratch tier of the declaration being elaborated.
/// Two different indices may name structurally equal terms (one in each
/// tier); equal indices always name the same term.
/// The numeric value carries no meaning beyond identity.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Pod, Zeroable)]
pub struct ExprId(pub u32);

impl ExprId {
    pub(crate) const SCRATCH: u32 = 1 << 31;

    #[inline(always)]
    pub const fn is_scratch(self) -> bool {
        self.0 & Self::SCRATCH != 0
    }

    #[inline(always)]
    pub const fn is_persistent(self) -> bool {
        !self.is_scratch()
    }

    #[inline(always)]
    pub(crate) const fn scratch(index: u32) -> Self {
        Self(index | Self::SCRATCH)
    }

    #[inline(always)]
    pub(crate) const fn index(self) -> u32 {
        self.0 & !Self::SCRATCH
    }
}

/// A free variable.
///
/// The upper half identifies the declaration (or partial proof) that created
/// the variable and the lower half counts within it, so identifiers are
/// unique in a session and do not depend on the order in which declarations
/// are processed.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct FVarId(pub u64);

/// A term metavariable of the declaration being elaborated.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct MVarId(pub u32);

/// An interned big natural number (little-endian bytes).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BigNatId(pub u32);

/// An interned metadata map.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct KVId(pub u32);

#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub enum BinderInfo {
    #[default]
    Default = 0,
    Implicit = 1,
    StrictImplicit = 2,
    InstImplicit = 3,
}

impl BinderInfo {
    #[inline(always)]
    pub const fn from_code(c: u8) -> Self {
        match c {
            0 => Self::Default,
            1 => Self::Implicit,
            2 => Self::StrictImplicit,
            _ => Self::InstImplicit,
        }
    }

    #[inline(always)]
    pub const fn is_explicit(self) -> bool {
        matches!(self, Self::Default)
    }

    #[inline(always)]
    pub const fn is_inst_implicit(self) -> bool {
        matches!(self, Self::InstImplicit)
    }
}

/// A natural number literal.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NatLit {
    Small(u64),
    Big(BigNatId),
}

/// Node tags, in the order of Lean's `Expr` constructors.
pub mod tag {
    pub const BVAR: u8 = 0;
    pub const FVAR: u8 = 1;
    pub const MVAR: u8 = 2;
    pub const SORT: u8 = 3;
    pub const CONST: u8 = 4;
    pub const APP: u8 = 5;
    pub const LAM: u8 = 6;
    pub const PI: u8 = 7;
    pub const LET: u8 = 8;
    pub const LIT_NAT: u8 = 9;
    pub const LIT_STR: u8 = 10;
    pub const MDATA: u8 = 11;
    pub const PROJ: u8 = 12;
}

pub const HAS_FVAR: u8 = 1;
pub const HAS_MVAR: u8 = 2;
pub const HAS_LMVAR: u8 = 4;
pub const HAS_LPARAM: u8 = 8;

/// A stored term node: children and cached data, 32 bytes.
#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug)]
pub struct Node {
    pub tag: u8,
    /// Binder info (`lam`, `pi`), the non-dependent flag (`let`), or 1 for a
    /// big natural literal.
    pub aux: u8,
    /// Lean's `approxDepth`.
    pub depth: u8,
    pub flags: u8,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
    /// Lean's `Expr.hash` (32 bits).
    pub hash: u32,
    /// The loose bound variable range: 0 for a term without loose bound
    /// variables, otherwise one more than the largest loose index.
    pub lbr: u32,
    _spare: u32,
}

const _: () = assert!(std::mem::size_of::<Node>() == 32);

impl Item for Node {
    #[inline]
    fn table_hash(&self) -> u64 {
        let h = u64::from(self.tag) | u64::from(self.aux) << 8;
        let h = hash::fx(h, u64::from(self.a) | u64::from(self.b) << 32);
        hash::finish(hash::fx(h, u64::from(self.c) | u64::from(self.d) << 32))
    }

    #[inline]
    fn same(&self, other: &Self) -> bool {
        self.tag == other.tag
            && self.aux == other.aux
            && self.a == other.a
            && self.b == other.b
            && self.c == other.c
            && self.d == other.d
    }
}

/// The view of a term node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum E {
    BVar(u32),
    FVar(FVarId),
    MVar(MVarId),
    Sort(LevelId),
    Const(NameId, LevelsId),
    App(ExprId, ExprId),
    Lam(NameId, BinderInfo, ExprId, ExprId),
    Pi(NameId, BinderInfo, ExprId, ExprId),
    /// Name, type, value, body, and whether the body does not depend on the
    /// value definitionally (`have`).
    Let(NameId, ExprId, ExprId, ExprId, bool),
    Nat(NatLit),
    Str(StrId),
    MData(KVId, ExprId),
    Proj(NameId, u32, ExprId),
}

impl Node {
    /// A node holding only the identity of `e`; its data is filled in by the store.
    #[inline]
    pub(crate) fn key(e: E) -> Node {
        let (tag, aux, a, b, c, d) = match e {
            E::BVar(i) => (tag::BVAR, 0, i, 0, 0, 0),
            E::FVar(f) => (tag::FVAR, 0, f.0 as u32, (f.0 >> 32) as u32, 0, 0),
            E::MVar(m) => (tag::MVAR, 0, m.0, 0, 0, 0),
            E::Sort(u) => (tag::SORT, 0, u.0, 0, 0, 0),
            E::Const(n, us) => (tag::CONST, 0, n.0, us.0, 0, 0),
            E::App(f, x) => (tag::APP, 0, f.0, x.0, 0, 0),
            E::Lam(n, bi, t, body) => (tag::LAM, bi as u8, n.0, t.0, body.0, 0),
            E::Pi(n, bi, t, body) => (tag::PI, bi as u8, n.0, t.0, body.0, 0),
            E::Let(n, t, v, body, nondep) => (tag::LET, nondep as u8, n.0, t.0, v.0, body.0),
            E::Nat(NatLit::Small(v)) => (tag::LIT_NAT, 0, v as u32, (v >> 32) as u32, 0, 0),
            E::Nat(NatLit::Big(id)) => (tag::LIT_NAT, 1, id.0, 0, 0, 0),
            E::Str(s) => (tag::LIT_STR, 0, s.0, 0, 0, 0),
            E::MData(kv, e) => (tag::MDATA, 0, kv.0, e.0, 0, 0),
            E::Proj(s, i, e) => (tag::PROJ, 0, s.0, i, e.0, 0),
        };
        Node { tag, aux, depth: 0, flags: 0, a, b, c, d, hash: 0, lbr: 0, _spare: 0 }
    }

    #[inline]
    pub fn view(&self) -> E {
        match self.tag {
            tag::BVAR => E::BVar(self.a),
            tag::FVAR => E::FVar(FVarId(u64::from(self.a) | u64::from(self.b) << 32)),
            tag::MVAR => E::MVar(MVarId(self.a)),
            tag::SORT => E::Sort(LevelId(self.a)),
            tag::CONST => E::Const(NameId(self.a), LevelsId(self.b)),
            tag::APP => E::App(ExprId(self.a), ExprId(self.b)),
            tag::LAM => E::Lam(NameId(self.a), BinderInfo::from_code(self.aux), ExprId(self.b), ExprId(self.c)),
            tag::PI => E::Pi(NameId(self.a), BinderInfo::from_code(self.aux), ExprId(self.b), ExprId(self.c)),
            tag::LET => E::Let(NameId(self.a), ExprId(self.b), ExprId(self.c), ExprId(self.d), self.aux != 0),
            tag::LIT_NAT if self.aux == 0 => E::Nat(NatLit::Small(u64::from(self.a) | u64::from(self.b) << 32)),
            tag::LIT_NAT => E::Nat(NatLit::Big(BigNatId(self.a))),
            tag::LIT_STR => E::Str(StrId(self.a)),
            tag::MDATA => E::MData(KVId(self.a), ExprId(self.b)),
            _ => E::Proj(NameId(self.a), self.b, ExprId(self.c)),
        }
    }

    /// The term children, in order.
    #[inline]
    pub fn children(&self) -> ([ExprId; 3], usize) {
        match self.tag {
            tag::APP => ([ExprId(self.a), ExprId(self.b), ExprId(0)], 2),
            tag::LAM | tag::PI => ([ExprId(self.b), ExprId(self.c), ExprId(0)], 2),
            tag::LET => ([ExprId(self.b), ExprId(self.c), ExprId(self.d)], 3),
            tag::MDATA => ([ExprId(self.b), ExprId(0), ExprId(0)], 1),
            tag::PROJ => ([ExprId(self.c), ExprId(0), ExprId(0)], 1),
            _ => ([ExprId(0); 3], 0),
        }
    }

    /// Lean's `Expr.Data` word.
    #[inline(always)]
    pub fn data(&self) -> u64 {
        u64::from(self.hash)
            | u64::from(self.depth) << 32
            | u64::from(self.flags) << 40
            | u64::from(self.lbr.min((1 << 20) - 1)) << 44
    }

    #[inline(always)]
    pub fn has_fvar(&self) -> bool {
        self.flags & HAS_FVAR != 0
    }

    #[inline(always)]
    pub fn has_expr_mvar(&self) -> bool {
        self.flags & HAS_MVAR != 0
    }

    #[inline(always)]
    pub fn has_level_mvar(&self) -> bool {
        self.flags & HAS_LMVAR != 0
    }

    #[inline(always)]
    pub fn has_mvar(&self) -> bool {
        self.flags & (HAS_MVAR | HAS_LMVAR) != 0
    }

    #[inline(always)]
    pub fn has_level_param(&self) -> bool {
        self.flags & HAS_LPARAM != 0
    }

    #[inline(always)]
    pub fn has_loose_bvars(&self) -> bool {
        self.lbr != 0
    }

    /// Whether the term may be stored in the persistent tier: no free
    /// variables and no metavariables of either kind.
    #[inline(always)]
    pub fn is_persistable(&self) -> bool {
        self.flags & (HAS_FVAR | HAS_MVAR | HAS_LMVAR) == 0
    }

    #[inline(always)]
    pub(crate) fn set_data(&mut self, hash: u64, depth: u32, flags: u8, lbr: u32) {
        self.hash = hash as u32;
        self.depth = depth.min(255) as u8;
        self.flags = flags;
        self.lbr = lbr;
    }
}

/// `Expr.mkAppData`-style data for a node with the given children.
#[inline]
pub(crate) fn binder_data(node: &mut Node, t: &Node, body: &Node) {
    let d = u32::from(t.depth.max(body.depth)) + 1;
    node.set_data(
        hash::mix(u64::from(d), hash::mix(u64::from(t.hash), u64::from(body.hash))),
        d,
        t.flags | body.flags,
        t.lbr.max(body.lbr.saturating_sub(1)),
    );
}

#[inline]
pub(crate) fn app_data(node: &mut Node, f: &Node, x: &Node) {
    node.set_data(
        hash::mix(f.data(), x.data()),
        u32::from(f.depth.max(x.depth)) + 1,
        f.flags | x.flags,
        f.lbr.max(x.lbr),
    );
}

#[inline]
pub(crate) fn let_data(node: &mut Node, t: &Node, v: &Node, body: &Node) {
    let d = u32::from(t.depth.max(v.depth).max(body.depth)) + 1;
    node.set_data(
        hash::mix(
            u64::from(d),
            hash::mix(u64::from(t.hash), hash::mix(u64::from(v.hash), u64::from(body.hash))),
        ),
        d,
        t.flags | v.flags | body.flags,
        t.lbr.max(v.lbr).max(body.lbr.saturating_sub(1)),
    );
}
