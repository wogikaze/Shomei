//! The three tiers of term storage.
//!
//! | Tier | Type | Lifetime |
//! |---|---|---|
//! | Persistent | [`Store`] | the session; shared by all threads |
//! | Scratch | [`Scratch`] | one declaration (or partial proof), one thread |
//! | Proof state | [`RegionChain`] | until every proof state holding it is released |
//!
//! [`Terms`] is the view a worker builds terms through: it reads the
//! persistent tier and writes its own scratch tier.
//! Terms that must outlive the declaration are copied into the persistent
//! tier with [`Terms::promote`].
//! A proof state kept for interactive use freezes the scratch tier into a
//! chain of immutable regions; states that branch from it share the chain and
//! never see each other's additions.

use crate::{
    expr::{self, BigNatId, BinderInfo, E, ExprId, FVarId, KVId, MVarId, NatLit, Node, tag},
    hash,
    intern::{Blobs, Interner, Item},
    level::{LevelId, Levels, LevelsId},
    name::{NameId, Names, StrId},
};
use hashbrown::HashTable;
use num_bigint::BigUint;
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// The persistent tier: names, levels, and the terms of declarations in the
/// environment.
///
/// Reads never block.
/// Terms are added by [`Terms::promote`]; the caller decides the order in
/// which declarations are committed.
pub struct Store {
    pub names: Names,
    pub levels: Levels,
    bignats: Blobs<u8>,
    kvs: Blobs<u8>,
    exprs: Interner<Node>,
}

impl Default for Store {
    fn default() -> Self {
        Self::new()
    }
}

impl Store {
    pub fn new() -> Self {
        Self {
            names: Names::new(),
            levels: Levels::new(),
            bignats: Blobs::default(),
            kvs: Blobs::default(),
            exprs: Interner::default(),
        }
    }

    /// A store over the tables of an environment pack.
    pub fn with_base(
        names: Names,
        levels: Levels,
        bignats: Blobs<u8>,
        kvs: Blobs<u8>,
        exprs: Interner<Node>,
    ) -> Self {
        Self { names, levels, bignats, kvs, exprs }
    }

    /// The node of a persistent term.
    #[inline(always)]
    pub fn node(&self, e: ExprId) -> &Node {
        debug_assert!(e.is_persistent());
        self.exprs.get_ref(e.0)
    }

    pub fn exprs(&self) -> &Interner<Node> {
        &self.exprs
    }

    pub fn bignats(&self) -> &Blobs<u8> {
        &self.bignats
    }

    pub fn kvs(&self) -> &Blobs<u8> {
        &self.kvs
    }

    /// The number of persistent terms.
    pub fn persistent_len(&self) -> usize {
        self.exprs.len()
    }

    /// The literal for a natural number of any size.
    pub fn nat_lit(&self, n: &BigUint) -> NatLit {
        match u64::try_from(n) {
            Ok(small) => NatLit::Small(small),
            Err(_) => NatLit::Big(BigNatId(self.bignats.intern(&n.to_bytes_le()))),
        }
    }

    pub fn nat_value(&self, lit: NatLit) -> BigUint {
        match lit {
            NatLit::Small(v) => BigUint::from(v),
            NatLit::Big(id) => BigUint::from_bytes_le(self.bignats.get(id.0)),
        }
    }

    /// Lean's `hash (n : Nat)`: the number modulo 2^64.
    fn nat_hash(&self, lit: NatLit) -> u64 {
        match lit {
            NatLit::Small(v) => v,
            NatLit::Big(id) => {
                let bytes = self.bignats.get(id.0);
                let mut low = [0u8; 8];
                let n = bytes.len().min(8);
                low[..n].copy_from_slice(&bytes[..n]);
                u64::from_le_bytes(low)
            }
        }
    }

    pub fn intern_kv(&self, encoded: &[u8]) -> KVId {
        KVId(self.kvs.intern(encoded))
    }

    pub fn kv(&self, id: KVId) -> &[u8] {
        self.kvs.get(id.0)
    }

    /// The data of a node without term children.
    fn leaf_data(&self, node: &mut Node) {
        match node.view() {
            E::BVar(i) => node.set_data(hash::mix(7, u64::from(i)), 0, 0, i + 1),
            E::FVar(f) => node.set_data(hash::mix(13, f.0), 0, expr::HAS_FVAR, 0),
            E::MVar(m) => node.set_data(hash::mix(17, u64::from(m.0)), 0, expr::HAS_MVAR, 0),
            E::Sort(u) => {
                let flags = level_flags(self.levels.has_mvar(u), self.levels.has_param(u));
                node.set_data(hash::mix(11, self.levels.hash(u)), 0, flags, 0);
            }
            E::Const(n, us) => {
                let (m, p) = self.levels.list_flags(us);
                node.set_data(
                    hash::mix(5, hash::mix(self.names.hash(n), self.levels.list_hash(us))),
                    0,
                    level_flags(m, p),
                    0,
                );
            }
            E::Nat(lit) => node.set_data(hash::mix(3, self.nat_hash(lit)), 0, 0, 0),
            E::Str(s) => {
                node.set_data(hash::mix(3, hash::string(self.names.string(s).as_bytes())), 0, 0, 0)
            }
            _ => unreachable!("not a leaf"),
        }
    }

    /// The data of a node from the nodes of its term children.
    fn inner_data(&self, node: &mut Node, c: [&Node; 3]) {
        match node.tag {
            tag::APP => expr::app_data(node, c[0], c[1]),
            tag::LAM | tag::PI => expr::binder_data(node, c[0], c[1]),
            tag::LET => expr::let_data(node, c[0], c[1], c[2]),
            tag::MDATA => {
                let d = u32::from(c[0].depth) + 1;
                node.set_data(hash::mix(u64::from(d), u64::from(c[0].hash)), d, c[0].flags, c[0].lbr);
            }
            tag::PROJ => {
                let d = u32::from(c[0].depth) + 1;
                let h = hash::mix(
                    u64::from(d),
                    hash::mix(
                        self.names.hash(NameId(node.a)),
                        hash::mix(u64::from(node.b), u64::from(c[0].hash)),
                    ),
                );
                node.set_data(h, d, c[0].flags, c[0].lbr);
            }
            _ => unreachable!("not an inner node"),
        }
    }

    /// Store a persistent node whose children are persistent.
    fn intern_persistent(&self, e: E) -> ExprId {
        let mut node = Node::key(e);
        if let Some(found) = self.exprs.find(&node) {
            return ExprId(found);
        }
        let (children, n) = node.children();
        if n == 0 {
            self.leaf_data(&mut node);
        } else {
            let mut c = [node; 3];
            for i in 0..n {
                c[i] = *self.node(children[i]);
            }
            self.inner_data(&mut node, [&c[0], &c[1], &c[2]]);
        }
        assert!(node.is_persistable(), "a persistent term has no free variables or metavariables");
        ExprId(self.exprs.intern(node))
    }
}

#[inline(always)]
fn level_flags(has_mvar: bool, has_param: bool) -> u8 {
    (if has_mvar { expr::HAS_LMVAR } else { 0 }) | (if has_param { expr::HAS_LPARAM } else { 0 })
}

/// A frozen part of a scratch tier, shared by the proof states built on it.
pub struct Region {
    start: u32,
    nodes: Box<[Node]>,
    table: HashTable<u32>,
}

impl Region {
    #[inline(always)]
    fn end(&self) -> u32 {
        self.start + self.nodes.len() as u32
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

/// The terms of a kept proof state: immutable regions, oldest first.
///
/// Cloning is cheap.
/// A region is freed when the last chain holding it is dropped.
#[derive(Clone, Default)]
pub struct RegionChain {
    regions: Vec<Arc<Region>>,
}

impl RegionChain {
    /// One more than the largest scratch index the chain defines.
    pub fn end(&self) -> u32 {
        self.regions.last().map_or(0, |r| r.end())
    }

    /// The number of nodes in the chain.
    pub fn len(&self) -> usize {
        self.regions.iter().map(|r| r.len()).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The number of regions (kept logarithmic in the number of freezes).
    pub fn depth(&self) -> usize {
        self.regions.len()
    }
}

/// A position in a scratch tier to truncate back to.
#[derive(Clone, Copy, Debug)]
pub struct Mark(u32);

impl Mark {
    /// The number of terms the scratch tier had at the mark.
    pub fn len(self) -> usize {
        self.0 as usize
    }

    pub fn is_empty(self) -> bool {
        self.0 == 0
    }
}

/// The scratch tier: the terms of the declaration being elaborated.
pub struct Scratch {
    regions: Vec<Arc<Region>>,
    /// The scratch index of `nodes[0]`.
    start: u32,
    nodes: Vec<Node>,
    table: HashTable<u32>,
    promoted: FxHashMap<u32, ExprId>,
}

impl Default for Scratch {
    fn default() -> Self {
        Self::new()
    }
}

impl Scratch {
    pub fn new() -> Self {
        Self {
            regions: Vec::new(),
            start: 0,
            nodes: Vec::new(),
            table: HashTable::new(),
            promoted: FxHashMap::default(),
        }
    }

    /// A scratch tier that continues a kept proof state.
    pub fn on(chain: &RegionChain) -> Self {
        Self { regions: chain.regions.clone(), start: chain.end(), ..Self::new() }
    }

    /// The number of nodes, including those of the regions underneath.
    pub fn len(&self) -> usize {
        self.start as usize + self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline(always)]
    fn node(&self, index: u32) -> &Node {
        if index >= self.start {
            &self.nodes[(index - self.start) as usize]
        } else {
            self.region_node(index)
        }
    }

    #[cold]
    fn region_node(&self, index: u32) -> &Node {
        let at = self.regions.partition_point(|r| r.end() <= index);
        let r = &self.regions[at];
        &r.nodes[(index - r.start) as usize]
    }

    fn find(&self, key: &Node, hash: u64) -> Option<u32> {
        if let Some(&i) = self.table.find(hash, |&i| self.nodes[(i - self.start) as usize].same(key)) {
            return Some(i);
        }
        self.regions.iter().rev().find_map(|r| {
            r.table.find(hash, |&i| r.nodes[(i - r.start) as usize].same(key)).copied()
        })
    }

    fn insert(&mut self, node: Node, hash: u64) -> u32 {
        let index = self.start + self.nodes.len() as u32;
        assert!(index < ExprId::SCRATCH, "the scratch tier is full");
        self.nodes.push(node);
        let (nodes, start) = (&self.nodes, self.start);
        self.table.insert_unique(hash, index, |&i| nodes[(i - start) as usize].table_hash());
        index
    }

    pub fn mark(&self) -> Mark {
        Mark(self.len() as u32)
    }

    /// Discard the nodes created after `mark`.
    ///
    /// Terms created after the mark must not be used afterwards.
    pub fn truncate(&mut self, mark: Mark) {
        assert!(mark.0 >= self.start, "cannot truncate into a frozen region");
        let keep = (mark.0 - self.start) as usize;
        while self.nodes.len() > keep {
            let index = self.start + self.nodes.len() as u32 - 1;
            let node = self.nodes.pop().unwrap();
            if let Ok(entry) = self.table.find_entry(node.table_hash(), |&i| i == index) {
                entry.remove();
            }
        }
        self.promoted.clear();
    }

    /// Discard everything, keeping the allocations.
    pub fn reset(&mut self) {
        self.regions.clear();
        self.start = 0;
        self.nodes.clear();
        self.table.clear();
        self.promoted.clear();
    }

    /// Freeze the nodes created so far into the chain and return it.
    ///
    /// The scratch tier continues after the frozen part, so every existing
    /// index stays valid.
    pub fn freeze(&mut self) -> RegionChain {
        if !self.nodes.is_empty() {
            let mut start = self.start;
            let mut nodes = std::mem::take(&mut self.nodes);
            // Merge regions that are no larger than the new one, so that the
            // chain stays logarithmic in the number of freezes.
            let mut merged = false;
            while let Some(top) = self.regions.last() {
                if top.len() > nodes.len() {
                    break;
                }
                let mut joined = Vec::with_capacity(top.len() + nodes.len());
                joined.extend_from_slice(&top.nodes);
                joined.append(&mut nodes);
                nodes = joined;
                start = top.start;
                self.regions.pop();
                merged = true;
            }
            let table = if merged {
                let mut table = HashTable::with_capacity(nodes.len());
                for (i, n) in nodes.iter().enumerate() {
                    table.insert_unique(n.table_hash(), start + i as u32, |&j| {
                        nodes[(j - start) as usize].table_hash()
                    });
                }
                self.table.clear();
                table
            } else {
                std::mem::take(&mut self.table)
            };
            let region = Region { start, nodes: nodes.into_boxed_slice(), table };
            self.start = region.end();
            self.regions.push(Arc::new(region));
        }
        RegionChain { regions: self.regions.clone() }
    }
}

/// A worker's view of the terms: the shared persistent tier and its own
/// scratch tier.
pub struct Terms<'s> {
    pub store: &'s Store,
    scratch: Scratch,
}

impl<'s> Terms<'s> {
    pub fn new(store: &'s Store) -> Self {
        Self { store, scratch: Scratch::new() }
    }

    /// A view that reuses the allocations of `scratch`.
    pub fn with_scratch(store: &'s Store, scratch: Scratch) -> Self {
        Self { store, scratch }
    }

    pub fn into_scratch(self) -> Scratch {
        self.scratch
    }

    pub fn scratch(&self) -> &Scratch {
        &self.scratch
    }

    pub fn scratch_mut(&mut self) -> &mut Scratch {
        &mut self.scratch
    }

    #[inline(always)]
    pub fn node(&self, e: ExprId) -> &Node {
        if e.is_scratch() { self.scratch.node(e.index()) } else { self.store.node(e) }
    }

    #[inline(always)]
    pub fn view(&self, e: ExprId) -> E {
        self.node(e).view()
    }

    /// The term with this structure.
    pub fn mk(&mut self, e: E) -> ExprId {
        let mut node = Node::key(e);
        let hash = node.table_hash();
        if let Some(found) = self.scratch.find(&node, hash) {
            return ExprId::scratch(found);
        }
        let (children, n) = node.children();
        let shareable = if n == 0 {
            self.store.leaf_data(&mut node);
            true
        } else {
            let mut c = [node; 3];
            for i in 0..n {
                c[i] = *self.node(children[i]);
            }
            self.store.inner_data(&mut node, [&c[0], &c[1], &c[2]]);
            children[..n].iter().all(|c| c.is_persistent())
        };
        if shareable
            && node.is_persistable()
            && let Some(found) = self.store.exprs.find(&node)
        {
            return ExprId(found);
        }
        ExprId::scratch(self.scratch.insert(node, hash))
    }

    #[inline]
    pub fn bvar(&mut self, index: u32) -> ExprId {
        self.mk(E::BVar(index))
    }

    #[inline]
    pub fn fvar(&mut self, id: FVarId) -> ExprId {
        self.mk(E::FVar(id))
    }

    #[inline]
    pub fn mvar(&mut self, id: MVarId) -> ExprId {
        self.mk(E::MVar(id))
    }

    #[inline]
    pub fn sort(&mut self, u: LevelId) -> ExprId {
        self.mk(E::Sort(u))
    }

    /// `Prop`.
    pub fn prop(&mut self) -> ExprId {
        self.sort(LevelId::ZERO)
    }

    #[inline]
    pub fn constant(&mut self, name: NameId, levels: LevelsId) -> ExprId {
        self.mk(E::Const(name, levels))
    }

    /// A constant applied to these universe levels.
    pub fn const_with(&mut self, name: NameId, levels: &[LevelId]) -> ExprId {
        let levels = self.store.levels.list(levels);
        self.constant(name, levels)
    }

    #[inline]
    pub fn app(&mut self, f: ExprId, x: ExprId) -> ExprId {
        self.mk(E::App(f, x))
    }

    pub fn apps(&mut self, f: ExprId, args: &[ExprId]) -> ExprId {
        args.iter().fold(f, |f, &x| self.app(f, x))
    }

    #[inline]
    pub fn lam(&mut self, name: NameId, bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        self.mk(E::Lam(name, bi, ty, body))
    }

    #[inline]
    pub fn pi(&mut self, name: NameId, bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        self.mk(E::Pi(name, bi, ty, body))
    }

    #[inline]
    pub fn let_(&mut self, name: NameId, ty: ExprId, value: ExprId, body: ExprId, nondep: bool) -> ExprId {
        self.mk(E::Let(name, ty, value, body, nondep))
    }

    /// A raw natural number literal.
    pub fn nat(&mut self, n: u64) -> ExprId {
        self.mk(E::Nat(NatLit::Small(n)))
    }

    /// A raw natural number literal of any size.
    pub fn nat_big(&mut self, n: &BigUint) -> ExprId {
        let lit = self.store.nat_lit(n);
        self.mk(E::Nat(lit))
    }

    /// A string literal.
    pub fn str_lit(&mut self, s: &str) -> ExprId {
        let s: StrId = self.store.names.intern_str(s);
        self.mk(E::Str(s))
    }

    #[inline]
    pub fn mdata(&mut self, kv: KVId, e: ExprId) -> ExprId {
        self.mk(E::MData(kv, e))
    }

    #[inline]
    pub fn proj(&mut self, structure: NameId, index: u32, e: ExprId) -> ExprId {
        self.mk(E::Proj(structure, index, e))
    }

    /// The function and arguments of an application spine.
    pub fn unapp(&self, mut e: ExprId, args: &mut Vec<ExprId>) -> ExprId {
        let first = args.len();
        while let E::App(f, x) = self.view(e) {
            args.push(x);
            e = f;
        }
        args[first..].reverse();
        e
    }

    /// The head of an application spine.
    pub fn app_fn(&self, mut e: ExprId) -> ExprId {
        while let E::App(f, _) = self.view(e) {
            e = f;
        }
        e
    }

    /// The number of arguments of an application spine.
    pub fn app_num_args(&self, mut e: ExprId) -> usize {
        let mut n = 0;
        while let E::App(f, _) = self.view(e) {
            n += 1;
            e = f;
        }
        n
    }

    /// Copy a term into the persistent tier and return its persistent index.
    ///
    /// The term must not contain free variables or metavariables.
    pub fn promote(&mut self, e: ExprId) -> ExprId {
        if e.is_persistent() {
            return e;
        }
        if let Some(&done) = self.scratch.promoted.get(&e.index()) {
            return done;
        }
        let node = *self.scratch.node(e.index());
        let view = match node.view() {
            E::App(f, x) => E::App(self.promote(f), self.promote(x)),
            E::Lam(n, bi, t, b) => E::Lam(n, bi, self.promote(t), self.promote(b)),
            E::Pi(n, bi, t, b) => E::Pi(n, bi, self.promote(t), self.promote(b)),
            E::Let(n, t, v, b, nondep) => E::Let(n, self.promote(t), self.promote(v), self.promote(b), nondep),
            E::MData(kv, x) => E::MData(kv, self.promote(x)),
            E::Proj(s, i, x) => E::Proj(s, i, self.promote(x)),
            leaf => leaf,
        };
        let done = self.store.intern_persistent(view);
        self.scratch.promoted.insert(e.index(), done);
        done
    }

    pub fn mark(&self) -> Mark {
        self.scratch.mark()
    }

    pub fn truncate(&mut self, mark: Mark) {
        self.scratch.truncate(mark);
    }

    /// Discard the scratch tier.
    pub fn reset(&mut self) {
        self.scratch.reset();
    }

    /// Freeze the scratch tier into a chain a proof state can keep.
    pub fn freeze(&mut self) -> RegionChain {
        self.scratch.freeze()
    }
}

impl Store {
    /// The persistent term with this structure, whose children are persistent.
    ///
    /// For loading an environment; elaboration builds terms through [`Terms`].
    pub fn mk_persistent(&self, e: E) -> ExprId {
        self.intern_persistent(e)
    }
}

/// A term printer for diagnostics and tests: prefix notation, no binder
/// names resolved.
pub fn debug_expr(terms: &Terms<'_>, e: ExprId) -> String {
    let mut out = String::new();
    write_debug(terms, e, &mut out);
    out
}

fn write_debug(t: &Terms<'_>, e: ExprId, out: &mut String) {
    use std::fmt::Write as _;
    let names = &t.store.names;
    match t.view(e) {
        E::BVar(i) => {
            let _ = write!(out, "#{i}");
        }
        E::FVar(f) => {
            let _ = write!(out, "f{:x}", f.0);
        }
        E::MVar(m) => {
            let _ = write!(out, "?{}", m.0);
        }
        E::Sort(u) => {
            let _ = write!(out, "Sort {}", t.store.levels.display(names, u));
        }
        E::Const(n, us) => {
            names.write(n, out);
            let us = t.store.levels.list_items(us);
            if !us.is_empty() {
                out.push_str(".{");
                for (i, &u) in us.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    t.store.levels.write(names, u, out);
                }
                out.push('}');
            }
        }
        E::App(..) => {
            let mut args = Vec::new();
            let f = t.unapp(e, &mut args);
            out.push('(');
            write_debug(t, f, out);
            for a in args {
                out.push(' ');
                write_debug(t, a, out);
            }
            out.push(')');
        }
        E::Lam(n, bi, ty, body) | E::Pi(n, bi, ty, body) => {
            let (open, close) = match bi {
                BinderInfo::Default => ('(', ')'),
                BinderInfo::Implicit => ('{', '}'),
                BinderInfo::StrictImplicit => ('⦃', '⦄'),
                BinderInfo::InstImplicit => ('[', ']'),
            };
            out.push_str(if matches!(t.view(e), E::Lam(..)) { "(fun " } else { "(∀ " });
            out.push(open);
            names.write(n, out);
            out.push_str(" : ");
            write_debug(t, ty, out);
            out.push(close);
            out.push_str(", ");
            write_debug(t, body, out);
            out.push(')');
        }
        E::Let(n, ty, v, body, nondep) => {
            out.push_str(if nondep { "(have " } else { "(let " });
            names.write(n, out);
            out.push_str(" : ");
            write_debug(t, ty, out);
            out.push_str(" := ");
            write_debug(t, v, out);
            out.push_str("; ");
            write_debug(t, body, out);
            out.push(')');
        }
        E::Nat(lit) => {
            let _ = write!(out, "{}", t.store.nat_value(lit));
        }
        E::Str(s) => {
            let _ = write!(out, "{:?}", names.string(s));
        }
        E::MData(_, x) => {
            out.push_str("(mdata ");
            write_debug(t, x, out);
            out.push(')');
        }
        E::Proj(s, i, x) => {
            out.push('(');
            write_debug(t, x, out);
            out.push_str(").");
            let _ = write!(out, "{i}@");
            names.write(s, out);
        }
    }
}
