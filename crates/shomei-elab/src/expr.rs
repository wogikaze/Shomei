//! Terms, in the shape the ported elaborator code uses them.
//!
//! The terms are the store's ([`shomei_store`]): maximally shared, the
//! pack and everything promoted since in the persistent tier, the terms of
//! the declaration being elaborated in a scratch tier that is dropped
//! afterwards.  This module gives them the interface of leap-elab's `expr`
//! module (`Expr`, `E`, `Node`, `Exprs`), so that code ported from there
//! reads the same:
//!
//! - a term of the persistent tier is what leap-elab calls a term of the
//!   base or a persisted one, a term of the scratch tier a local one;
//! - a [`Node`] is leap-elab's encoding of a term in five words.  The
//!   store has its own; nodes are converted on the way in and out.

pub(crate) mod syntax_value;

use crate::{
    level::{Level, LevelStore, Levels},
    name::Name,
};
use num_bigint::BigUint;
use rustc_hash::FxHashMap;
use shomei_store::{
    env::Env,
    expr::{BigNatId, BinderInfo, E as StoreE, ExprId, FVarId, KVId, MVarId, NatLit},
    name::StrId,
    store::{Mark, Terms},
};
use std::sync::Arc;

/// A term: the store's identifier, with the mark of the scratch tier moved (see the conversions).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Expr(pub u32);

/// The bit of the store's identifiers of the scratch tier.
const STORE_SCRATCH: u32 = 1 << 31;

// The store marks the scratch tier with the top bit.  Here the mark is the bit below it: the ported code packs a
// flag into the top bit of an identifier, and keeps the identifiers from `0xF000_0000` for other uses.  The lasting
// tiers therefore hold at most 2^30 terms, as leap-elab's do.
impl From<ExprId> for Expr {
    #[inline]
    fn from(e: ExprId) -> Self {
        if e.0 & STORE_SCRATCH != 0 {
            debug_assert!(e.0 & SCRATCH == 0, "the scratch tier is full");
            Expr((e.0 & !STORE_SCRATCH) | SCRATCH)
        } else {
            debug_assert!(e.0 & SCRATCH == 0, "the lasting tiers are full");
            Expr(e.0)
        }
    }
}

impl From<Expr> for ExprId {
    #[inline]
    fn from(e: Expr) -> Self {
        if e.0 & SCRATCH != 0 { ExprId((e.0 & !SCRATCH) | STORE_SCRATCH) } else { ExprId(e.0) }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum BI {
    Default,
    Implicit,
    StrictImplicit,
    Inst,
}

impl BI {
    pub fn code(self) -> u8 {
        self as u8
    }

    #[inline]
    pub fn of_code(c: u8) -> BI {
        match c {
            0 => BI::Default,
            1 => BI::Implicit,
            2 => BI::StrictImplicit,
            _ => BI::Inst,
        }
    }

    pub fn is_explicit(self) -> bool {
        self == BI::Default
    }
}

impl From<BinderInfo> for BI {
    fn from(bi: BinderInfo) -> Self {
        BI::of_code(bi as u8)
    }
}

impl From<BI> for BinderInfo {
    fn from(bi: BI) -> Self {
        match bi {
            BI::Default => BinderInfo::Default,
            BI::Implicit => BinderInfo::Implicit,
            BI::StrictImplicit => BinderInfo::StrictImplicit,
            BI::Inst => BinderInfo::InstImplicit,
        }
    }
}

/// A projection index.  The store keeps indices in a word, so every index
/// is [`ProjIndex::Small`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ProjIndex {
    Small(u32),
    Big(u32),
}

impl ProjIndex {
    #[inline]
    pub fn small(self) -> Option<u32> {
        match self {
            Self::Small(i) => Some(i),
            Self::Big(_) => None,
        }
    }
}

/// A metadata map: an index into the store's table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct KV(pub u32);

/// Lean's `DataValue`.
#[derive(Clone, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum KVal {
    Str(Box<str>),
    Bool(bool),
    Name(Name),
    Nat(BigUint),
    Int(num_bigint::BigInt),
    /// Syntax: only terms the elaborator makes for itself carry it (a pattern's reference), never a declaration's.
    Syntax(std::sync::Arc<syntax_value::SyntaxValue>),
}

/// The view of a term.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum E {
    BVar(u32),
    FVar(u32),
    MVar(u32),
    Sort(Level),
    Const(Name, Levels),
    App(Expr, Expr),
    Lam(Name, BI, Expr, Expr),
    Pi(Name, BI, Expr, Expr),
    /// A let: name, type, value, body, and whether it is non-dependent.
    Let(Name, Expr, Expr, Expr, bool),
    /// A natural number literal that fits in 64 bits.
    Nat(u64),
    /// A larger natural number literal, an index into the store's big numbers.
    BigNat(u32),
    Str(u32),
    Proj(Name, ProjIndex, Expr),
    /// A term annotated with metadata.
    MData(KV, Expr),
}

impl From<StoreE> for E {
    fn from(e: StoreE) -> Self {
        match e {
            StoreE::BVar(i) => E::BVar(i),
            // Free variables are numbered per declaration, from a small count.
            StoreE::FVar(x) => E::FVar(x.0 as u32),
            StoreE::MVar(m) => E::MVar(m.0),
            StoreE::Sort(u) => E::Sort(u.into()),
            StoreE::Const(n, us) => E::Const(n.into(), us.into()),
            StoreE::App(f, a) => E::App(f.into(), a.into()),
            StoreE::Lam(n, bi, t, b) => E::Lam(n.into(), bi.into(), t.into(), b.into()),
            StoreE::Pi(n, bi, t, b) => E::Pi(n.into(), bi.into(), t.into(), b.into()),
            StoreE::Let(n, t, v, b, nondep) => E::Let(n.into(), t.into(), v.into(), b.into(), nondep),
            StoreE::Nat(NatLit::Small(k)) => E::Nat(k),
            StoreE::Nat(NatLit::Big(i)) => E::BigNat(i.0),
            StoreE::Str(s) => E::Str(s.0),
            StoreE::MData(kv, e) => E::MData(KV(kv.0), e.into()),
            StoreE::Proj(s, i, e) => E::Proj(s.into(), ProjIndex::Small(i), e.into()),
        }
    }
}

impl From<E> for StoreE {
    fn from(e: E) -> Self {
        match e {
            E::BVar(i) => StoreE::BVar(i),
            E::FVar(x) => StoreE::FVar(FVarId(u64::from(x))),
            E::MVar(m) => StoreE::MVar(MVarId(m)),
            E::Sort(u) => StoreE::Sort(u.into()),
            E::Const(n, us) => StoreE::Const(n.into(), us.into()),
            E::App(f, a) => StoreE::App(f.into(), a.into()),
            E::Lam(n, bi, t, b) => StoreE::Lam(n.into(), bi.into(), t.into(), b.into()),
            E::Pi(n, bi, t, b) => StoreE::Pi(n.into(), bi.into(), t.into(), b.into()),
            E::Let(n, t, v, b, nondep) => StoreE::Let(n.into(), t.into(), v.into(), b.into(), nondep),
            E::Nat(k) => StoreE::Nat(NatLit::Small(k)),
            E::BigNat(i) => StoreE::Nat(NatLit::Big(BigNatId(i))),
            E::Str(s) => StoreE::Str(StrId(s)),
            E::MData(kv, e) => StoreE::MData(KVId(kv.0), e.into()),
            E::Proj(s, ProjIndex::Small(i) | ProjIndex::Big(i), e) => StoreE::Proj(s.into(), i, e.into()),
        }
    }
}

/// leap-elab's encoding of a term.
#[derive(Clone, Copy, Eq, Hash, Debug)]
#[repr(C)]
pub struct Node {
    pub tag: u32,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
}

impl PartialEq for Node {
    #[inline(always)]
    fn eq(&self, o: &Node) -> bool {
        (self.tag, self.a, self.b, self.c, self.d) == (o.tag, o.a, o.b, o.c, o.d)
    }
}

pub(crate) const T_BVAR: u32 = 0;
pub(crate) const T_FVAR: u32 = 1;
pub(crate) const T_MVAR: u32 = 2;
pub(crate) const T_SORT: u32 = 3;
pub(crate) const T_CONST: u32 = 4;
pub(crate) const T_APP: u32 = 5;
pub(crate) const T_LAM: u32 = 6;
pub(crate) const T_PI: u32 = 7;
pub(crate) const T_LET: u32 = 8;
pub(crate) const T_NAT: u32 = 9;
pub(crate) const T_BIGNAT: u32 = 10;
pub(crate) const T_STR: u32 = 11;
pub(crate) const T_PROJ: u32 = 12;
pub(crate) const T_MDATA: u32 = 13;

impl Node {
    #[inline(always)]
    pub fn of(e: E) -> Node {
        let n = |tag, a, b, c, d| Node { tag, a, b, c, d };
        match e {
            E::BVar(i) => n(T_BVAR, i, 0, 0, 0),
            E::FVar(i) => n(T_FVAR, i, 0, 0, 0),
            E::MVar(i) => n(T_MVAR, i, 0, 0, 0),
            E::Sort(l) => n(T_SORT, l.0, 0, 0, 0),
            E::Const(c, us) => n(T_CONST, c.0, us.0, 0, 0),
            E::App(f, a) => n(T_APP, f.0, a.0, 0, 0),
            E::Lam(x, bi, t, b) => n(T_LAM | (bi.code() as u32) << 8, x.0, t.0, b.0, 0),
            E::Pi(x, bi, t, b) => n(T_PI | (bi.code() as u32) << 8, x.0, t.0, b.0, 0),
            E::Let(x, t, v, b, nd) => n(T_LET | (nd as u32) << 8, x.0, t.0, v.0, b.0),
            E::Nat(k) => n(T_NAT, k as u32, (k >> 32) as u32, 0, 0),
            E::BigNat(i) => n(T_BIGNAT, i, 0, 0, 0),
            E::Str(i) => n(T_STR, i, 0, 0, 0),
            E::Proj(s, ProjIndex::Small(i), x) => n(T_PROJ, s.0, i, x.0, 0),
            E::Proj(s, ProjIndex::Big(i), x) => n(T_PROJ, s.0, i, x.0, 1),
            E::MData(kv, x) => n(T_MDATA, kv.0, x.0, 0, 0),
        }
    }

    #[inline(always)]
    pub fn view(&self) -> E {
        let bi = || BI::of_code((self.tag >> 8) as u8);
        match self.tag & 0xff {
            T_BVAR => E::BVar(self.a),
            T_FVAR => E::FVar(self.a),
            T_MVAR => E::MVar(self.a),
            T_SORT => E::Sort(Level(self.a)),
            T_CONST => E::Const(Name(self.a), Levels(self.b)),
            T_APP => E::App(Expr(self.a), Expr(self.b)),
            T_LAM => E::Lam(Name(self.a), bi(), Expr(self.b), Expr(self.c)),
            T_PI => E::Pi(Name(self.a), bi(), Expr(self.b), Expr(self.c)),
            T_LET => E::Let(Name(self.a), Expr(self.b), Expr(self.c), Expr(self.d), (self.tag >> 8) != 0),
            T_NAT => E::Nat(self.a as u64 | (self.b as u64) << 32),
            T_BIGNAT => E::BigNat(self.a),
            T_STR => E::Str(self.a),
            T_PROJ => {
                let index = if self.d == 0 { ProjIndex::Small(self.b) } else { ProjIndex::Big(self.b) };
                E::Proj(Name(self.a), index, Expr(self.c))
            }
            T_MDATA => E::MData(KV(self.a), Expr(self.b)),
            _ => unreachable!("bad node tag"),
        }
    }
}

pub const F_FVAR: u32 = 1;
pub const F_MVAR: u32 = 2;
pub const F_LMVAR: u32 = 4;
pub const F_LPARAM: u32 = 8;
pub const F_LET: u32 = 16;
pub const F_PROJ: u32 = 32;
pub const F_MDATA: u32 = 64;
/// Loose bound variable ranges at or above this are not exact.
pub const LBR_SATURATED: u32 = 0xff_ffff;

/// Flags and loose bound variable range used by term traversals.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Properties(u32);

impl Properties {
    pub fn lbr(self) -> u32 {
        self.0 >> 8
    }

    pub fn flags(self) -> u32 {
        self.0 & 0xff
    }
}

/// The values the store keeps by index, as leap-elab's pools give them: a
/// value read from the store is kept, so that a reference to it lives as
/// long as the pool.
struct Read<T: ?Sized>(std::cell::RefCell<FxHashMap<u32, Box<T>>>);

impl<T: ?Sized> Default for Read<T> {
    fn default() -> Self {
        Self(Default::default())
    }
}

impl<T: ?Sized> Read<T> {
    fn get(&self, i: u32, read: impl FnOnce() -> Box<T>) -> &T {
        let mut kept = self.0.borrow_mut();
        let value: *const T = &**kept.entry(i).or_insert_with(read);
        // SAFETY: the box is owned by the map, which only grows, and the
        // box's contents do not move when the map does.
        unsafe { &*value }
    }
}

/// The string literals of the store ([`E::Str`]).
pub struct StrPool {
    env: Arc<Env>,
    read: Read<Box<str>>,
}

impl StrPool {
    pub fn intern(&mut self, s: Box<str>) -> u32 {
        self.env.store.names.intern_str(&s).0
    }
    pub fn len(&self) -> usize {
        self.env.store.names.strings().len()
    }
}

impl std::ops::Index<usize> for StrPool {
    type Output = Box<str>;
    fn index(&self, i: usize) -> &Box<str> {
        self.read.get(i as u32, || Box::new(self.env.store.names.string(StrId(i as u32)).into()))
    }
}

/// The big number literals of the store ([`E::BigNat`]).
pub struct NatPool {
    env: Arc<Env>,
    read: Read<BigUint>,
}

impl NatPool {
    pub fn intern(&mut self, n: BigUint) -> u32 {
        self.env.store.bignats().intern(&n.to_bytes_le())
    }
    pub fn len(&self) -> usize {
        self.env.store.bignats().len()
    }
}

impl std::ops::Index<usize> for NatPool {
    type Output = BigUint;
    fn index(&self, i: usize) -> &BigUint {
        self.read.get(i as u32, || Box::new(self.env.store.nat_value(NatLit::Big(BigNatId(i as u32)))))
    }
}

/// The metadata maps of the store.
pub struct KvPool {
    env: Arc<Env>,
    read: Read<Box<[(Name, KVal)]>>,
}

impl KvPool {
    pub fn intern(&mut self, entries: Box<[(Name, KVal)]>) -> u32 {
        let encoded = bincode::serialize(&entries).expect("metadata");
        let id = self.env.store.intern_kv(&encoded).0;
        self.read.get(id, || Box::new(entries));
        id
    }
    pub fn len(&self) -> usize {
        self.env.store.kvs().len()
    }
}

impl std::ops::Index<usize> for KvPool {
    type Output = Box<[(Name, KVal)]>;
    fn index(&self, i: usize) -> &Box<[(Name, KVal)]> {
        self.read.get(i as u32, || {
            let decoded: Vec<(Name, KVal)> =
                bincode::deserialize(self.env.store.kv(KVId(i as u32))).unwrap_or_default();
            Box::new(decoded.into())
        })
    }
}

/// The bit of an identifier of the scratch tier.
const SCRATCH: u32 = 1 << 30;

/// The identifiers from here on are no terms: the ported code keeps them for marks.
const RESERVED: u32 = 0xF000_0000;

/// The terms of an environment and of the declaration being elaborated.
pub struct Exprs {
    // Declared before `env`: the terms borrow the environment's store.
    terms: Terms<'static>,
    env: Arc<Env>,
    /// The scratch tier as it was at the checkpoint ([`Exprs::set_checkpoint`]).
    checkpoint: Mark,
    /// The free variables that have a term, with it.
    fvars: FxHashMap<u32, Expr>,
    /// The metadata maps, by their index in the store.
    pub kvs: KvPool,
    /// The big numbers, by their index in the store.
    pub bignats: NatPool,
    /// The string literals, by their index in the store.
    pub strs: StrPool,
    /// Instantiations of one loose variable, kept until the next rewind.
    inst1: FxHashMap<(Expr, Expr), Expr>,
}

impl Exprs {
    pub fn new(env: Arc<Env>) -> Self {
        let terms = Terms::new(&env.store);
        // SAFETY: `terms` borrows `env.store`, which the `Arc` kept next to
        // it keeps alive and in place; `terms` is declared first, so it is
        // dropped first.
        let terms: Terms<'static> = unsafe { std::mem::transmute(terms) };
        let checkpoint = terms.mark();
        Self {
            terms,
            checkpoint,
            fvars: FxHashMap::default(),
            kvs: KvPool { env: env.clone(), read: Default::default() },
            bignats: NatPool { env: env.clone(), read: Default::default() },
            strs: StrPool { env: env.clone(), read: Default::default() },
            env,
            inst1: FxHashMap::default(),
        }
    }

    /// The store's own view of the terms, for what has no counterpart here.
    pub fn terms(&mut self) -> &mut Terms<'static> {
        &mut self.terms
    }

    /// The view of a term.
    #[inline]
    pub fn get(&self, e: Expr) -> E {
        self.terms.view(e.into()).into()
    }

    #[inline]
    pub fn node(&self, e: Expr) -> Node {
        Node::of(self.get(e))
    }

    /// The term with this node.
    #[inline]
    pub fn intern(&mut self, _lv: &LevelStore, n: Node) -> Expr {
        let view = n.view();
        let e: Expr = self.terms.mk(view.into()).into();
        if let E::FVar(x) = view {
            self.fvars.insert(x, e);
        }
        e
    }

    #[inline]
    pub(crate) fn app_children(&self, e: Expr) -> Option<(Expr, Expr)> {
        match self.get(e) {
            E::App(f, a) => Some((f, a)),
            _ => None,
        }
    }

    /// The head of an application spine and the number of arguments.
    pub fn app_head(&self, mut e: Expr) -> (Expr, u32) {
        let mut n = 0;
        while let E::App(f, _) = self.get(e) {
            e = f;
            n += 1;
        }
        (e, n)
    }

    /// The store's node of a term; none for the identifiers the ported code keeps for marks that are no terms
    /// (`meta::LAZY_TY_BASE` and above), which it reads as terms without free variables or metavariables.
    #[inline]
    fn store_node(&self, e: Expr) -> Option<&shomei_store::expr::Node> {
        (e.0 < RESERVED).then(|| self.terms.node(e.into()))
    }

    #[inline]
    pub fn properties(&self, e: Expr) -> Properties {
        let Some(node) = self.store_node(e) else { return Properties(0) };
        let mut flags = F_LET | F_PROJ | F_MDATA;
        if node.has_fvar() {
            flags |= F_FVAR;
        }
        if node.has_expr_mvar() {
            flags |= F_MVAR;
        }
        if node.has_level_mvar() {
            flags |= F_LMVAR;
        }
        if node.has_level_param() {
            flags |= F_LPARAM;
        }
        Properties(node.lbr.min(LBR_SATURATED) << 8 | flags)
    }

    #[inline]
    pub fn lbr(&self, e: Expr) -> u32 {
        self.store_node(e).map_or(0, |node| node.lbr.min(LBR_SATURATED))
    }

    /// The flags of a term.  The store does not record whether a term
    /// contains a `let`, a projection or metadata: these three are always
    /// set, which the traversals that read them take as "look inside".
    #[inline]
    pub fn flags(&self, e: Expr) -> u32 {
        self.properties(e).flags()
    }

    /// Projection indices fit in a word here.
    pub fn has_wide_projection(&self, _e: Expr) -> bool {
        false
    }

    pub fn has_fvar(&self, e: Expr) -> bool {
        self.store_node(e).is_some_and(|node| node.has_fvar())
    }

    pub fn has_mvar(&self, e: Expr) -> bool {
        self.store_node(e).is_some_and(|node| node.has_expr_mvar())
    }

    pub fn has_lmvar(&self, e: Expr) -> bool {
        self.store_node(e).is_some_and(|node| node.has_level_mvar())
    }

    pub fn has_any_mvar(&self, e: Expr) -> bool {
        self.store_node(e).is_some_and(|node| node.has_mvar())
    }

    pub fn has_lparam(&self, e: Expr) -> bool {
        self.store_node(e).is_some_and(|node| node.has_level_param())
    }

    /// No loose bound variable.
    pub fn closed(&self, e: Expr) -> bool {
        self.terms.node(e.into()).lbr == 0
    }

    /// The term of a free variable, if one was made.
    #[inline]
    pub fn find_fvar(&self, id: u32) -> Option<Expr> {
        self.fvars.get(&id).copied()
    }

    /// The identifier the next term of the scratch tier would get: every
    /// term made from now on that is not of the persistent tier has this
    /// identifier or a larger one.
    #[inline]
    pub fn next_local_id(&self) -> u32 {
        SCRATCH | self.terms.scratch().len() as u32
    }

    /// The number of terms of the scratch tier.
    pub fn local_len(&self) -> usize {
        self.terms.scratch().len()
    }

    /// Whether the term is of the environment's pack.
    pub fn is_base(&self, e: Expr) -> bool {
        e.0 & SCRATCH == 0 && (e.0 as usize) < self.env.store.exprs().base_len() as usize
    }

    /// Whether the term is of the persistent tier.
    pub(crate) fn is_persisted(&self, e: Expr) -> bool {
        e.0 & SCRATCH == 0
    }

    /// Whether the term outlives the declaration: it is of the persistent
    /// tier, or was made before the checkpoint.
    pub fn is_lasting(&self, e: Expr) -> bool {
        self.is_before_checkpoint(e)
    }

    pub fn is_before_checkpoint(&self, e: Expr) -> bool {
        e.0 & SCRATCH == 0 || ((e.0 & !SCRATCH) as usize) < self.checkpoint_len()
    }

    /// Give the pages of forgotten terms back to the system.  The store keeps its scratch tier.
    pub fn release_unused_pages(&mut self) {}

    /// The first term id made after the checkpoint (leap-elab's signature also counts big numbers and strings at
    /// it, which the store does not forget).
    pub fn checkpoint_lens(&self) -> (u32, u32, u32) {
        (SCRATCH | self.checkpoint_len() as u32, 0, 0)
    }

    fn checkpoint_len(&self) -> usize {
        self.checkpoint.len()
    }

    /// Take the terms made so far as lasting: [`Exprs::rewind`] forgets
    /// the ones made after this.
    pub fn set_checkpoint(&mut self) {
        self.checkpoint = self.terms.mark();
    }

    /// Forget the terms made since the checkpoint.
    pub fn rewind(&mut self) {
        self.terms.truncate(self.checkpoint);
        let kept = self.checkpoint_len();
        self.fvars.retain(|_, e| ((e.0 & !SCRATCH) as usize) < kept);
        // Instantiations never cross a rewind: their terms may be gone.
        self.inst1.clear();
    }

    /// Closed terms need no special place here: the store shares a term
    /// of the persistent tier with whoever makes it again.
    pub fn persist_closed(&mut self) {}

    /// The result of instantiating the loose variable of `e` with `v`, if
    /// it was computed since the last rewind.
    pub fn inst1_get(&self, e: Expr, v: Expr) -> Option<Expr> {
        self.inst1.get(&(e, v)).copied()
    }

    pub fn inst1_put(&mut self, e: Expr, v: Expr, r: Expr) {
        self.inst1.insert((e, v), r);
    }

    /// The same term in the persistent tier (leap-elab's persisted
    /// segment).  The term has to be free of free variables and
    /// metavariables.
    pub fn promote(&mut self, e: Expr) -> Expr {
        self.terms.promote(e.into()).into()
    }

    /// The text of a string literal ([`E::Str`]).
    pub fn str_lit(&self, s: u32) -> &str {
        self.env.store.names.string(StrId(s))
    }

    /// The string literal with this text.
    pub fn str_index(&self, s: &str) -> u32 {
        self.env.store.names.intern_str(s).0
    }

    /// The value of a big number literal ([`E::BigNat`]).
    pub fn bignat(&self, i: u32) -> &BigUint {
        &self.bignats[i as usize]
    }

    /// The literal of a natural number: a word, or a big number of the store.
    pub fn nat_node(&self, value: &BigUint) -> E {
        match self.env.store.nat_lit(value) {
            NatLit::Small(k) => E::Nat(k),
            NatLit::Big(i) => E::BigNat(i.0),
        }
    }

    /// The metadata map with these entries.
    pub fn kv(&mut self, entries: &[(Name, KVal)]) -> KV {
        KV(self.kvs.intern(entries.into()))
    }

    /// The entries of a metadata map.
    pub fn kv_entries(&self, kv: KV) -> &[(Name, KVal)] {
        &self.kvs[kv.0 as usize]
    }

    /// The index of a projection.
    pub fn proj_index(&mut self, index: BigUint) -> ProjIndex {
        ProjIndex::Small(u32::try_from(&index).expect("a projection index fits in a word"))
    }

    pub fn proj_index_value(&self, index: ProjIndex) -> std::borrow::Cow<'_, BigUint> {
        match index {
            ProjIndex::Small(i) | ProjIndex::Big(i) => std::borrow::Cow::Owned(i.into()),
        }
    }

    pub fn proj_index_hash(&self, index: ProjIndex) -> u64 {
        match index {
            ProjIndex::Small(i) | ProjIndex::Big(i) => u64::from(i),
        }
    }

    pub fn proj_index_cmp(&self, left: ProjIndex, right: ProjIndex) -> std::cmp::Ordering {
        let value = |i: ProjIndex| match i {
            ProjIndex::Small(i) | ProjIndex::Big(i) => i,
        };
        value(left).cmp(&value(right))
    }

    pub fn proj_index_eq(&self, left: ProjIndex, right: ProjIndex) -> bool {
        self.proj_index_cmp(left, right) == std::cmp::Ordering::Equal
    }
}

const CHUNK_SLOTS: usize = 26;

/// Append-only fixed-address arena allowing `&self` appends without invalidating `&T` references to earlier elements.
pub(crate) struct ChunkedArena<T, const BASE: usize = 64> {
    chunks: [std::cell::OnceCell<Box<[std::cell::OnceCell<T>]>>; CHUNK_SLOTS],
    len: std::cell::Cell<usize>,
}

impl<T, const BASE: usize> Default for ChunkedArena<T, BASE> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const BASE: usize> ChunkedArena<T, BASE> {
    pub(crate) fn new() -> Self {
        const { assert!(BASE.is_power_of_two()) };
        Self {
            chunks: [const { std::cell::OnceCell::new() }; CHUNK_SLOTS],
            len: std::cell::Cell::new(0),
        }
    }
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len.get()
    }
    #[inline]
    fn chunk_pos(idx: usize) -> (usize, usize) {
        let shifted = idx + BASE;
        let c = (usize::BITS - 1 - shifted.leading_zeros()) as usize - BASE.trailing_zeros() as usize;
        let off = shifted - (BASE << c);
        (c, off)
    }
    pub(crate) fn push_shared(&self, val: T) -> usize {
        let idx = self.len.get();
        let (c, off) = Self::chunk_pos(idx);
        let chunk = self.chunks[c].get_or_init(|| {
            let cap = BASE << c;
            (0..cap).map(|_| std::cell::OnceCell::new()).collect()
        });
        assert!(chunk[off].set(val).is_ok(), "arena slot already initialized");
        self.len.set(idx + 1);
        idx
    }
    #[inline]
    pub(crate) fn get(&self, idx: usize) -> &T {
        assert!(idx < self.len.get(), "persisted pool index out of bounds");
        let (c, off) = Self::chunk_pos(idx);
        self.chunks[c].get().expect("arena chunk")[off].get().expect("arena slot")
    }
}

