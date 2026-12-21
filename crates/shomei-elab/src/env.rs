//! Constants, in the shape the ported elaborator code uses them.
//!
//! The constants are the environment's ([`shomei_store::env::Env`]) as one
//! file sees them (a [`View`]): a constant another module declared is seen
//! as that module shows it.  This module gives them the interface of
//! leap-elab's `env` module (`Const`, `Kind`, `Env`).

use crate::{expr::Expr, name::Name};
use rustc_hash::FxHashMap;
use shomei_store::{
    Decl,
    decl::{Hints as StoreHints, QuotKind, Safety},
    env::{Env as StoreEnv, View},
    name::NameId,
};
use std::{cell::RefCell, sync::Arc};

/// `ReducibilityHints`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

/// The declarations a definition was made together with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Block {
    Alone,
    Mutual(Vec<Name>),
}

#[derive(Clone, Debug)]
pub struct RecRule {
    pub ctor: Name,
    pub nfields: u32,
    pub rhs: Expr,
}

/// A theorem's proof term, when the environment holds it.  A pack holds
/// statements only: the proofs of its theorems are absent.
#[derive(Clone, Debug)]
pub struct LazyExpr(Option<Expr>);

impl From<Expr> for LazyExpr {
    #[inline]
    fn from(e: Expr) -> Self {
        Self::ready(e)
    }
}

impl LazyExpr {
    #[inline]
    pub fn ready(e: Expr) -> Self {
        Self(Some(e))
    }
    #[inline]
    pub fn absent() -> Self {
        Self(None)
    }
    #[inline]
    pub fn get_ready(&self) -> Option<Expr> {
        self.0
    }
    #[inline]
    pub fn expect_ready(&self) -> Expr {
        self.0.expect("the environment does not hold this theorem's proof")
    }
    /// Identity for caching.
    #[inline]
    pub fn identity(&self) -> (u32, u32) {
        match self.0 {
            Some(e) => (e.0, u32::MAX),
            None => (u32::MAX, 0),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Kind {
    Axiom,
    /// `partial`: Lean's `DefinitionSafety.partial` (the constant is then not `unsafe_`).
    Def { value: Expr, hints: Hints, all: Block, partial: bool },
    Thm { value: LazyExpr, all: Block },
    Opaque { value: Expr, all: Block },
    /// 0 type, 1 ctor, 2 lift, 3 ind
    Quot(u8),
    Induct { nparams: u32, nindices: u32, all: Vec<Name>, ctors: Vec<Name>, is_rec: bool, reflexive: bool, nnested: u32 },
    Ctor { induct: Name, cidx: u32, nparams: u32, nfields: u32 },
    Rec { all: Vec<Name>, nparams: u32, nindices: u32, nmotives: u32, nminors: u32, rules: Vec<RecRule>, k: bool },
}

#[derive(Clone, Debug)]
pub struct Const {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub kind: Kind,
    pub unsafe_: bool,
}

impl Kind {
    pub const AXIOM: u8 = 0;
    pub const DEFINITION: u8 = 1;
    pub const THEOREM: u8 = 2;
    pub const OPAQUE: u8 = 3;
    pub const QUOT: u8 = 4;
    pub const INDUCT: u8 = 5;
    pub const CTOR: u8 = 6;
    pub const RECURSOR: u8 = 7;
    /// 0 axiom, 1 definition, 2 theorem, 3 opaque, 4 quotient,
    /// 5 inductive, 6 constructor, 7 recursor.
    pub fn tag(&self) -> u8 {
        match self {
            Kind::Axiom => 0,
            Kind::Def { .. } => 1,
            Kind::Thm { .. } => 2,
            Kind::Opaque { .. } => 3,
            Kind::Quot(_) => 4,
            Kind::Induct { .. } => 5,
            Kind::Ctor { .. } => 6,
            Kind::Rec { .. } => 7,
        }
    }
}

impl Const {
    /// Whether this constant carries a value (definition, theorem, or opaque).
    #[inline]
    pub fn has_value(&self) -> bool {
        matches!(self.kind, Kind::Def { .. } | Kind::Thm { .. } | Kind::Opaque { .. })
    }
    /// The constant's value when the environment holds it: always for a
    /// definition or an opaque constant; for a theorem, when its proof was
    /// elaborated here (a pack holds statements only).
    #[inline]
    pub fn value_if_ready(&self) -> Option<Expr> {
        match &self.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some(*value),
            Kind::Thm { value, .. } => value.get_ready(),
            _ => None,
        }
    }
    /// The constant's value, panicking on a theorem whose proof the
    /// environment does not hold.
    #[inline]
    pub fn ready_value(&self) -> Option<Expr> {
        match &self.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some(*value),
            Kind::Thm { value, .. } => Some(value.expect_ready()),
            _ => None,
        }
    }
    /// Value identity for version and cache keys.
    #[inline]
    pub fn value_identity(&self) -> Option<(u32, u32)> {
        match &self.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some((value.0, u32::MAX)),
            Kind::Thm { value, .. } => Some(value.identity()),
            _ => None,
        }
    }
    /// Lean's `ConstantInfo.all`.
    pub fn all(&self) -> &[Name] {
        match &self.kind {
            Kind::Def { all: Block::Mutual(all), .. }
            | Kind::Thm { all: Block::Mutual(all), .. }
            | Kind::Opaque { all: Block::Mutual(all), .. } => all,
            Kind::Induct { all, .. } => all,
            _ => std::slice::from_ref(&self.name),
        }
    }

    pub fn height(&self) -> u32 {
        match self.kind {
            Kind::Def { hints: Hints::Regular(h), .. } => h,
            Kind::Def { hints: Hints::Abbrev, .. } => u32::MAX,
            _ => 0,
        }
    }

    /// The axiom view of a declaration whose value is hidden by `Lean.addDeclCore`.
    #[inline]
    pub(crate) fn exported_axiom_unsafe(&self) -> bool {
        match self.kind {
            Kind::Thm { .. } => false,
            Kind::Def { partial, .. } => self.unsafe_ || partial,
            _ => self.unsafe_,
        }
    }

    pub(crate) fn exported_axiom(&self) -> Self {
        Self { name: self.name, lparams: self.lparams.clone(), ty: self.ty, kind: Kind::Axiom, unsafe_: self.exported_axiom_unsafe() }
    }
}

fn names(list: &[NameId]) -> Vec<Name> {
    list.iter().map(|&n| n.into()).collect()
}

fn block(own: NameId, all: &[NameId]) -> Block {
    if all.len() <= 1 && all.first().is_none_or(|&n| n == own) { Block::Alone } else { Block::Mutual(names(all)) }
}

/// The constants one file sees.
///
/// A constant is made into a [`Const`] the first time it is asked for and
/// kept, so that references to it stay valid as long as the view.
pub struct Env {
    env: Arc<StoreEnv>,
    view: View,
    /// Boxes are never moved or dropped while the view lives, so a
    /// reference into one stays valid as long as `self`.
    made: RefCell<Vec<Box<Const>>>,
    index: RefCell<FxHashMap<Name, Option<u32>>>,
    added: RefCell<Vec<Name>>,
}

impl Env {
    pub fn new(env: Arc<StoreEnv>, view: View) -> Self {
        Self {
            env,
            view,
            made: RefCell::new(Vec::new()),
            index: RefCell::new(FxHashMap::default()),
            added: RefCell::new(Vec::new()),
        }
    }

    pub fn store_env(&self) -> &Arc<StoreEnv> {
        &self.env
    }

    pub fn view(&self) -> &View {
        &self.view
    }

    /// The constant `n`, as the view sees it.
    pub fn get_eager(&self, n: Name) -> Option<&Const> {
        let known = self.index.borrow().get(&n).copied();
        let slot = match known {
            Some(slot) => slot,
            None => {
                let made = self.make(n).map(|c| {
                    let mut all = self.made.borrow_mut();
                    all.push(Box::new(c));
                    all.len() as u32 - 1
                });
                self.index.borrow_mut().insert(n, made);
                made
            }
        };
        slot.map(|i| {
            let all = self.made.borrow();
            let constant: *const Const = &*all[i as usize];
            // SAFETY: the box is owned by `self.made`, which only grows.
            unsafe { &*constant }
        })
    }

    /// Add a constant that is not in the view's modules: one the file being
    /// processed makes.  It hides a constant of the same name.
    pub fn add(&self, c: Const) {
        let name = c.name;
        let mut all = self.made.borrow_mut();
        all.push(Box::new(c));
        self.index.borrow_mut().insert(name, Some(all.len() as u32 - 1));
        self.added.borrow_mut().push(name);
    }

    /// The constant `n` when it is one of the added ones ([`Env::add`]).
    pub fn get_added(&self, n: Name) -> Option<&Const> {
        if !self.added.borrow().contains(&n) {
            return None;
        }
        self.get_eager(n)
    }

    /// The constants added so far ([`Env::add`]), in order.
    pub fn added(&self) -> Vec<Name> {
        self.added.borrow().clone()
    }

    /// The constant `n` (leap-elab's signature: the store is where lazily
    /// decoded constants go; here they are made by the view itself).
    pub fn get(&self, _st: &Store, n: Name) -> Option<&Const> {
        self.get_eager(n)
    }

    pub fn contains(&self, n: Name) -> bool {
        matches!(self.index.borrow().get(&n), Some(Some(_))) || self.env.find_const(&self.view, n.id()).is_some()
    }

    fn make(&self, n: Name) -> Option<Const> {
        let info = self.env.find_const(&self.view, n.id())?;
        let hidden = info.body_hidden;
        let decl = self.env.decl(info.row.unit);
        let axiom = |val: &shomei_store::decl::ConstVal, unsafe_: bool| Const {
            name: val.name.into(),
            lparams: names(&val.lparams),
            ty: val.ty.into(),
            kind: Kind::Axiom,
            unsafe_,
        };
        Some(match &decl {
            Decl::Axiom { val, is_unsafe } => axiom(val, *is_unsafe),
            // A definition whose body the view does not see is an axiom to it.
            Decl::Def { val, safety, .. } if hidden => axiom(val, matches!(safety, Safety::Unsafe | Safety::Partial)),
            Decl::Opaque { val, is_unsafe, .. } if hidden => axiom(val, *is_unsafe),
            Decl::Thm { val, .. } if hidden => axiom(val, false),
            Decl::Def { val, value, hints, safety, all } => Const {
                name: val.name.into(),
                lparams: names(&val.lparams),
                ty: val.ty.into(),
                kind: Kind::Def {
                    value: (*value).into(),
                    hints: match hints {
                        StoreHints::Opaque => Hints::Opaque,
                        StoreHints::Abbrev => Hints::Abbrev,
                        StoreHints::Regular(h) => Hints::Regular(*h),
                    },
                    all: block(val.name, all),
                    partial: *safety == Safety::Partial,
                },
                unsafe_: *safety == Safety::Unsafe,
            },
            Decl::Thm { val, value, all } => Const {
                name: val.name.into(),
                lparams: names(&val.lparams),
                ty: val.ty.into(),
                kind: Kind::Thm { value: value.map_or(LazyExpr::absent(), |v| LazyExpr::ready(Expr::from(v))), all: block(val.name, all) },
                unsafe_: false,
            },
            Decl::Opaque { val, value, is_unsafe, all } => Const {
                name: val.name.into(),
                lparams: names(&val.lparams),
                ty: val.ty.into(),
                kind: Kind::Opaque { value: (*value).into(), all: block(val.name, all) },
                unsafe_: *is_unsafe,
            },
            Decl::Quot { val, kind } => Const {
                name: val.name.into(),
                lparams: names(&val.lparams),
                ty: val.ty.into(),
                kind: Kind::Quot(match kind {
                    QuotKind::Type => 0,
                    QuotKind::Ctor => 1,
                    QuotKind::Lift => 2,
                    QuotKind::Ind => 3,
                }),
                unsafe_: false,
            },
            Decl::Inductive { types, ctors, recs } => {
                if let Some(t) = types.iter().find(|t| t.val.name == n.id()) {
                    Const {
                        name: n,
                        lparams: names(&t.val.lparams),
                        ty: t.val.ty.into(),
                        kind: Kind::Induct {
                            nparams: t.num_params,
                            nindices: t.num_indices,
                            all: names(&t.all),
                            ctors: names(&t.ctors),
                            is_rec: t.is_rec,
                            reflexive: t.is_reflexive,
                            nnested: t.num_nested,
                        },
                        unsafe_: t.is_unsafe,
                    }
                } else if let Some(c) = ctors.iter().find(|c| c.val.name == n.id()) {
                    Const {
                        name: n,
                        lparams: names(&c.val.lparams),
                        ty: c.val.ty.into(),
                        kind: Kind::Ctor { induct: c.induct.into(), cidx: c.cidx, nparams: c.num_params, nfields: c.num_fields },
                        unsafe_: c.is_unsafe,
                    }
                } else {
                    let r = recs.iter().find(|r| r.val.name == n.id())?;
                    Const {
                        name: n,
                        lparams: names(&r.val.lparams),
                        ty: r.val.ty.into(),
                        kind: Kind::Rec {
                            all: names(&r.all),
                            nparams: r.num_params,
                            nindices: r.num_indices,
                            nmotives: r.num_motives,
                            nminors: r.num_minors,
                            rules: r
                                .rules
                                .iter()
                                .map(|rule| RecRule { ctor: rule.ctor.into(), nfields: rule.nfields, rhs: rule.rhs.into() })
                                .collect(),
                            k: r.k,
                        },
                        unsafe_: r.is_unsafe,
                    }
                }
            }
        })
    }
}

/// Names, levels and terms together (leap-elab's `Store`), with what the
/// traversals of terms keep between them.
pub struct Store {
    pub names: crate::name::Names,
    pub lv: crate::level::LevelStore,
    pub ex: crate::expr::Exprs,
    /// Reusable traversal caches.
    pub pool: MapPool,
    /// Free variables that stand for an older one (the root): Lean declared the same ID again with another type
    /// (`replaceLocalDeclDefEq`), so abstracting either abstracts both.
    pub fvar_alias: rustc_hash::FxHashMap<u32, u32>,
    /// Roots that currently have at least one alias, mapped to a lower bound on `Expr.0` for any node containing
    /// that root or any of its aliases.
    pub aliased_roots: rustc_hash::FxHashMap<u32, u32>,
    /// Monotonic version incremented whenever `aliased_roots` gains a key or lowers an entry's bound.
    pub fvar_alias_ver: u64,
    /// Append-only log of `(fvar_alias_ver, root)` events (`root == 0` forces full recomputation) for O(1) ancestor cache validation.
    pub aliased_root_events: Vec<(u64, u32)>,
}

impl Store {
    pub fn new(env: Arc<StoreEnv>) -> Self {
        Self {
            names: crate::name::Names::new(env.clone()),
            lv: crate::level::LevelStore::new(env.clone()),
            ex: crate::expr::Exprs::new(env),
            pool: Default::default(),
            fvar_alias: Default::default(),
            aliased_roots: Default::default(),
            fvar_alias_ver: 0,
            aliased_root_events: Vec::new(),
        }
    }

    /// A store over an environment of its own that holds nothing.
    pub fn empty() -> Store {
        Self::new(Arc::new(StoreEnv::new()))
    }

    /// Mark the terms and levels made so far as lasting (the declarations' are made after, and `rewind` forgets
    /// them), and make every closed term and level from now on in the persistent segment
    /// ([`Exprs::persist_closed`], [`LevelStore::persist_closed`]).
    pub fn set_checkpoint(&mut self) {
        self.lv.checkpoint();
        self.ex.set_checkpoint();
        self.lv.persist_closed();
        self.ex.persist_closed();
    }
    /// The free variable `x` stands for (itself unless it is an alias).
    #[inline]
    pub fn fvar_root(&self, x: u32) -> u32 {
        self.fvar_alias.get(&x).copied().unwrap_or(x)
    }
    #[inline]
    pub fn same_fvar(&self, x: u32, y: u32) -> bool {
        x == y || !self.fvar_alias.is_empty() && self.fvar_root(x) == self.fvar_root(y)
    }

    /// Record that `alias` stands for `root` and maintain `aliased_roots`.
    pub fn add_fvar_alias(&mut self, alias: u32, root: u32) {
        self.fvar_alias.insert(alias, root);
        let next = self.ex.next_local_id();
        let e_root = self.ex.find_fvar(root).map_or(next, |e| e.0);
        let e_alias = self.ex.find_fvar(alias).map_or(next, |e| e.0);
        let lo = e_root.min(e_alias);
        let changed = match self.aliased_roots.entry(root) {
            std::collections::hash_map::Entry::Vacant(v) => { v.insert(lo); true }
            std::collections::hash_map::Entry::Occupied(mut o) => {
                if lo < *o.get() { *o.get_mut() = lo; true } else { false }
            }
        };
        if changed {
            self.fvar_alias_ver = self.fvar_alias_ver.wrapping_add(1);
            let ev_root = if root <= alias { root } else { 0 };
            self.aliased_root_events.push((self.fvar_alias_ver, ev_root));
        }
    }
    /// Clear all free-variable aliases and their root bounds.
    pub fn clear_fvar_aliases(&mut self) {
        if !self.fvar_alias.is_empty() {
            crate::shared::clear_map(&mut self.fvar_alias);
            crate::shared::clear_map(&mut self.aliased_roots);
            self.aliased_root_events.clear();
            self.fvar_alias_ver = self.fvar_alias_ver.wrapping_add(1);
        }
    }
    /// A lower bound on `Expr.0` for any node structurally containing `x` or an alias of `x`.
    /// Returns `u32::MAX` when no existing node can contain `x` (or any alias of it).
    #[inline]
    pub fn fvar_lower_bound(&self, x: u32) -> u32 {
        if x == u32::MAX {
            return u32::MAX;
        }
        if !self.fvar_alias.is_empty() {
            let root = self.fvar_root(x);
            if let Some(&lo) = self.aliased_roots.get(&root) {
                return lo;
            }
        }
        self.ex.find_fvar(x).map_or(u32::MAX, |e| e.0)
    }
    /// The position in `xs` of the last free variable `x` is or stands for.
    #[inline]
    pub fn fvar_pos(&self, xs: &[u32], x: u32) -> Option<usize> {
        if self.fvar_alias.is_empty() {
            return xs.iter().rposition(|&y| y == x);
        }
        let r = self.fvar_root(x);
        xs.iter().rposition(|&y| self.fvar_root(y) == r)
    }
}

/// Traversal caches handed out to term traversals, so that each traversal neither allocates nor clears one.
#[derive(Default)]
pub struct MapPool {
    free: Vec<Box<TCache>>,
}

impl MapPool {
    pub fn take(&mut self) -> Box<TCache> {
        let mut c = self.free.pop().unwrap_or_else(TCache::new);
        c.begin();
        c
    }
    pub fn give(&mut self, c: Box<TCache>) {
        if c.slots.len() <= 1 << TCACHE_KEEP_BITS {
            self.free.push(c);
        }
    }
}

/// The bits of the largest traversal cache the pool keeps for reuse, so that one large traversal does not hold its
/// memory afterwards.
const TCACHE_KEEP_BITS: u32 = 14;
/// The bits of a new traversal cache, as large as most traversals need, so that it seldom grows; it grows twofold.
const TCACHE_MIN_BITS: u32 = 10;

/// A memo from a term and a caller-supplied key to a term, by linear probing. The key identifies the binder offset
/// during a traversal or the receiving context during free-variable translation. A generation invalidates old
/// entries. The memo is exact: it keeps every entry of the current traversal, so that what a traversal visits, and
/// the units it counts, depend on the term alone, not on term numbering or earlier traversals (ideas/heartbeats.md,
/// rule 6). It grows when a key's probe runs past [`TCACHE_PROBE`] slots.
pub struct TCache {
    slots: Box<[(u64, u32, u32)]>,
    shift: u32,
    generation: u32,
    /// Level lists already substituted in this traversal (universe instantiation).
    pub lists: Vec<(u32, u32)>,
}

/// The slots a key's probe may take before a small (< 1 MiB) cache grows.
const TCACHE_PROBE_SMALL: usize = 8;
/// The slots a key's probe may take once the cache reaches 1 MiB (`bits >= 16`), so large traversal caches
/// fill to high load instead of ballooning on collision clusters.
const TCACHE_PROBE_LARGE: usize = 32;
const TCACHE_LARGE_SHIFT: u32 = 64 - 16;

impl TCache {
    fn new() -> Box<TCache> {
        Box::new(TCache { slots: vec![(0, 0, 0); 1 << TCACHE_MIN_BITS].into_boxed_slice(), shift: 64 - TCACHE_MIN_BITS, generation: 0, lists: Vec::new() })
    }
    fn begin(&mut self) {
        self.lists.clear();
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill((0, 0, 0));
            self.generation = 1;
        }
    }
    #[inline]
    fn slot(&self, key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }
    #[inline]
    pub fn get(&self, e: Expr, off: u32) -> Option<Expr> {
        crate::units::unit(crate::units::Path::Traverse);
        let key = (e.0 as u64) | (off as u64) << 32;
        let i = self.slot(key);
        let (k, v, g) = self.slots[i];
        if g != self.generation {
            return None;
        }
        if k == key {
            return Some(Expr(v));
        }
        self.get_after(i, key)
    }
    /// [`TCache::get`] past a first slot that holds another key, within the probe's reach, where `put` places keys.
    #[inline]
    fn probe_limit(&self) -> usize {
        if self.shift <= TCACHE_LARGE_SHIFT { TCACHE_PROBE_LARGE } else { TCACHE_PROBE_SMALL }
    }
    #[inline(never)]
    fn get_after(&self, mut i: usize, key: u64) -> Option<Expr> {
        let mask = self.slots.len() - 1;
        for _ in 1..self.probe_limit() {
            i = (i + 1) & mask;
            let (k, v, g) = self.slots[i];
            if g != self.generation {
                return None;
            }
            if k == key {
                return Some(Expr(v));
            }
        }
        None
    }
    #[inline]
    pub fn put(&mut self, e: Expr, off: u32, r: Expr) {
        let key = (e.0 as u64) | (off as u64) << 32;
        let i = self.slot(key);
        let (k, _, g) = self.slots[i];
        if g != self.generation || k == key {
            self.slots[i] = (key, r.0, self.generation);
        } else {
            self.put_after(i, key, r.0);
        }
    }
    /// [`TCache::put`] past a first slot that holds another key: the next free slot within the probe's reach, else
    /// the cache grows.
    #[inline(never)]
    fn put_after(&mut self, mut i: usize, key: u64, v: u32) {
        let mask = self.slots.len() - 1;
        for _ in 1..self.probe_limit() {
            i = (i + 1) & mask;
            let (k, _, g) = self.slots[i];
            if g != self.generation || k == key {
                self.slots[i] = (key, v, self.generation);
                return;
            }
        }
        self.grow();
        let i = self.slot(key);
        let (k, _, g) = self.slots[i];
        if g != self.generation || k == key {
            self.slots[i] = (key, v, self.generation);
        } else {
            self.put_after(i, key, v);
        }
    }
    #[inline(never)]
    fn grow(&mut self) {
        let bits = 64 - self.shift + 1;
        let old = std::mem::replace(&mut self.slots, vec![(0, 0, 0); 1 << bits].into_boxed_slice());
        self.shift = 64 - bits;
        let generation = self.generation;
        self.generation = 1;
        for (k, v, g) in old.iter().copied() {
            if g == generation {
                self.put(Expr(k as u32), (k >> 32) as u32, Expr(v));
            }
        }
    }
}

/// Write a file under a temporary name and rename it into place, so that
/// readers see the old contents or the new, never a part.
pub(crate) fn replace_with<T>(
    path: &std::path::Path,
    write: impl FnOnce(&mut std::fs::File) -> std::io::Result<T>,
) -> std::io::Result<T> {
    static SERIAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let mut tmp = path.as_os_str().to_owned();
    tmp.push(format!(".tmp-{}-{}", std::process::id(), SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)));
    let tmp = std::path::PathBuf::from(tmp);
    let mut file = std::fs::File::create(&tmp)?;
    let out = match write(&mut file) {
        Ok(out) => out,
        Err(e) => {
            let _ = std::fs::remove_file(&tmp);
            return Err(e);
        }
    };
    drop(file);
    std::fs::rename(&tmp, path)?;
    Ok(out)
}
