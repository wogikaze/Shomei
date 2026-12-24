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
    env::{Env as StoreEnv, Extent, View},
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

impl Block {
    /// The block `all` of the constant `name`.
    pub fn of(name: Name, all: Vec<Name>) -> Block {
        if all.len() == 1 && all[0] == name { Block::Alone } else { Block::Mutual(all) }
    }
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

/// The environment in which an inductive declaration installs the kernel's generated nested recursors.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NestedRecursors {
    Elaborator,
    Kernel,
}

/// A function defined by well-founded recursion as Lean's `WF.EqnInfo` records it, for its equation lemmas: the
/// definition after `cleanPreDef` (`ty`, `value`, with recursive calls to the clique's functions), the clique, the
/// non-recursive definition, and the fixed parameters (their number, each function's map from its parameters to
/// them, the dependencies among them); with the module that defined it.
#[derive(Clone, Debug)]
pub struct WfEqnInfo {
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub decl_names: Vec<Name>,
    pub non_rec: Name,
    pub num_fixed: u32,
    pub perms: Vec<Vec<Option<u32>>>,
    pub rev_deps: Vec<Vec<Vec<u32>>>,
    pub module: u32,
}

/// The pre-definition registered by `Structural.eqnInfoExt`, before smart unfolding removes unused lets.
#[derive(Clone, Debug)]
pub struct StructuralEqnInfo {
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub decl_names: Vec<Name>,
    pub rec_arg_pos: u32,
    pub num_fixed: u32,
    pub perms: Vec<Vec<Option<u32>>>,
    pub rev_deps: Vec<Vec<Vec<u32>>>,
    pub module: u32,
}

/// One change of which constant a name stands for: revisions form a tree, a branch of it is selected.
#[derive(Clone, Copy)]
struct ConstantRevision {
    parent: u32,
    depth: u32,
    name: Name,
    old: u32,
    value: u32,
}

/// The steps between two revisions.
#[derive(Clone)]
pub(crate) struct Walk {
    from: usize,
    to: usize,
    steps: std::sync::Arc<[(Name, u32, u32)]>,
}

fn constant_depth(revisions: &[ConstantRevision], revision: usize) -> usize {
    if revision == 0 { 0 } else { revisions[revision - 1].depth as usize }
}

fn constant_walk(revisions: &[ConstantRevision], from: usize, to: usize) -> Walk {
    let (mut at, mut target) = (from, to);
    let (mut back, mut forward) = (Vec::new(), Vec::new());
    while at != target {
        if constant_depth(revisions, at) >= constant_depth(revisions, target) {
            let ConstantRevision { parent, name, old, value, .. } = revisions[at - 1];
            back.push((name, old, value));
            at = parent as usize;
        } else {
            let ConstantRevision { parent, name, old, value, .. } = revisions[target - 1];
            forward.push((name, value, old));
            target = parent as usize;
        }
    }
    back.extend(forward.into_iter().rev());
    Walk { from, to, steps: back.into() }
}

/// The constants of an elaboration: the environment's, then the ones the elaboration adds.
///
/// A constant has an index.  The imported ones are the rows of the environment's constant table that were there
/// when this was made (a name some modules hold copies of has a row for each); the added ones follow.  A constant is
/// made into a [`Const`] the first time it is asked for and kept, so that references to it stay valid as long as
/// `self`.
///
/// With a view ([`Env::new`]), the lookups by name ([`Env::get_eager`], [`Env::get`], [`Env::contains`]) give what a
/// file with that view sees: nothing of a module outside it, and an axiom for a definition whose body it does not
/// see.  Without one ([`Env::of_store`]), they give the constant as its module has it, and who may see it is for
/// the caller to decide (`meta::visible`).
pub struct Env {
    env: Arc<StoreEnv>,
    view: Option<View>,
    /// The view that decides which row an imported name stands for when no view filters the lookups.
    pointing: Option<View>,
    imported: usize,
    /// Boxes are never moved or dropped while `self` lives, so a reference into one stays valid as long as `self`.
    arena: RefCell<Vec<Box<Const>>>,
    /// The slot of each imported row that was made.
    rows: RefCell<FxHashMap<u32, u32>>,
    /// With a view: the slot of what the view sees of a name.
    seen: RefCell<FxHashMap<Name, Option<u32>>>,
    /// The slot of each added constant.
    local: RefCell<Vec<u32>>,
    /// The index of each name the added constants changed (`u32::MAX`: none).
    index: RefCell<FxHashMap<Name, u32>>,
    revisions: Vec<ConstantRevision>,
    revision: usize,
    last_walk: Option<Walk>,
    repeated: FxHashMap<Name, Vec<u32>>,
    kernel_only: rustc_hash::FxHashSet<usize>,
    commit_abandoned: rustc_hash::FxHashSet<usize>,
    /// The functions defined by well-founded recursion.
    pub wf: crate::shared::Shared<FxHashMap<Name, WfEqnInfo>>,
    pub structural: crate::shared::Shared<FxHashMap<Name, StructuralEqnInfo>>,
}

impl Env {
    fn make_env(env: Arc<StoreEnv>, view: Option<View>, extent: Extent) -> Self {
        let imported = extent.consts as usize;
        Self {
            env,
            view,
            pointing: None,
            imported,
            arena: RefCell::new(Vec::new()),
            rows: RefCell::new(FxHashMap::default()),
            seen: RefCell::new(FxHashMap::default()),
            local: RefCell::new(Vec::new()),
            index: RefCell::new(FxHashMap::default()),
            revisions: Vec::new(),
            revision: 0,
            last_walk: None,
            repeated: FxHashMap::default(),
            kernel_only: Default::default(),
            commit_abandoned: Default::default(),
            wf: Default::default(),
            structural: Default::default(),
        }
    }

    /// The constants as a file with `view` sees them.
    pub fn new(env: Arc<StoreEnv>, view: View) -> Self {
        let extent = env.extent();
        Self::new_within(env, view, extent)
    }

    /// [`Env::new`] over what was there at `extent`.
    pub fn new_within(env: Arc<StoreEnv>, view: View, extent: Extent) -> Self {
        Self::make_env(env, Some(view), extent)
    }

    /// The constants of `env`, each as its module has it.
    pub fn of_store(env: Arc<StoreEnv>) -> Self {
        let extent = env.extent();
        Self::of_store_within(env, extent)
    }

    /// [`Env::of_store`] over what was there at `extent`.
    pub fn of_store_within(env: Arc<StoreEnv>, extent: Extent) -> Self {
        Self::make_env(env, None, extent)
    }

    /// No constants, over an environment of its own that holds nothing.
    pub fn empty() -> Self {
        Self::of_store(Arc::new(StoreEnv::new()))
    }

    /// The constants `consts` alone, as added ones (leap-elab's `Env::new`, for tests).
    pub fn from_consts(consts: Vec<Const>) -> Self {
        let mut env = Self::empty();
        for c in consts {
            env.push(c);
        }
        env
    }

    pub fn store_env(&self) -> &Arc<StoreEnv> {
        &self.env
    }

    /// The view the lookups by name go through.
    pub fn view(&self) -> &View {
        self.view.as_ref().expect("an environment of one file")
    }

    /// Let `view` decide which row an imported name stands for.
    pub fn point_at(&mut self, view: Option<View>) {
        self.pointing = view;
    }

    fn slot(&self, slot: u32) -> &Const {
        let all = self.arena.borrow();
        let constant: *const Const = &*all[slot as usize];
        // SAFETY: the box is owned by `self.arena`, which only grows.
        unsafe { &*constant }
    }

    fn keep(&self, c: Const) -> u32 {
        let mut all = self.arena.borrow_mut();
        all.push(Box::new(c));
        all.len() as u32 - 1
    }

    /// The row an imported name stands for: the one the view sees; without a view, or when it sees none, the newest.
    fn row_of(&self, n: Name) -> Option<u32> {
        let view = self.view.as_ref().or(self.pointing.as_ref());
        if let Some(view) = view
            && let Some(info) = self.env.find_const_within(view, n.id(), self.imported as u32)
        {
            return Some(info.index);
        }
        let mut index = self.env.find_anywhere(n.id())?.index;
        while index as usize >= self.imported {
            index = self.env.const_row(index).next;
            if index == shomei_store::env::NONE {
                return None;
            }
        }
        Some(index)
    }

    /// The index of the constant `n` stands for.
    #[inline]
    pub fn index_of(&self, n: Name) -> Option<usize> {
        crate::reads::name(n);
        if let Some(&i) = self.index.borrow().get(&n) {
            return (i != u32::MAX).then_some(i as usize);
        }
        self.row_of(n).map(|i| i as usize)
    }

    pub fn len(&self) -> usize {
        self.imported + self.local.borrow().len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn imported_len(&self) -> usize {
        self.imported
    }

    /// The `i`-th constant, as its module has it.
    pub fn at_eager(&self, i: usize) -> &Const {
        if i >= self.imported {
            return self.slot(self.local.borrow()[i - self.imported]);
        }
        let known = self.rows.borrow().get(&(i as u32)).copied();
        let slot = match known {
            Some(slot) => slot,
            None => {
                let row = self.env.const_row(i as u32);
                let slot = self.keep(self.decode(&row, false).expect("a row of the constant table is a constant of its unit"));
                self.rows.borrow_mut().insert(i as u32, slot);
                slot
            }
        };
        self.slot(slot)
    }

    #[inline]
    pub fn at(&self, _st: &Store, i: usize) -> &Const {
        self.at_eager(i)
    }

    pub fn name_at(&self, i: usize) -> Name {
        if i >= self.imported { self.at_eager(i).name } else { self.env.const_row(i as u32).name.into() }
    }

    /// The module of the imported constant `i`, and how its module shows it to importers: whether at all, and
    /// whether with its body.
    pub fn row_module(&self, i: usize) -> (u32, bool, bool) {
        let row = self.env.const_row(i as u32);
        (
            row.module,
            row.flags & shomei_store::env::CONST_EXPORTED != 0,
            row.flags & shomei_store::env::CONST_BODY_EXPORTED != 0,
        )
    }

    /// [`Kind::tag`] of the `i`-th constant.
    pub fn kind_tag(&self, _st: &Store, i: usize) -> u8 {
        if i >= self.imported { self.at_eager(i).kind.tag() } else { self.env.const_row(i as u32).kind }
    }

    /// What the view sees of `n`.
    fn seen_slot(&self, view: &View, n: Name) -> Option<u32> {
        if let Some(&slot) = self.seen.borrow().get(&n) {
            return slot;
        }
        let slot = self.env.find_const_within(view, n.id(), self.imported as u32).and_then(|info| {
            let hidden = info.body_hidden
                && matches!(info.row.kind, Kind::DEFINITION | Kind::THEOREM | Kind::OPAQUE);
            if hidden {
                self.decode(&info.row, true).map(|c| self.keep(c))
            } else {
                // The constant as its module has it: the same one `at` gives.
                let _ = self.at_eager(info.index as usize);
                self.rows.borrow().get(&info.index).copied()
            }
        });
        self.seen.borrow_mut().insert(n, slot);
        slot
    }

    /// The constant `n`: with a view, as the view sees it.
    pub fn get_eager(&self, n: Name) -> Option<&Const> {
        crate::reads::name(n);
        if let Some(&i) = self.index.borrow().get(&n) {
            return (i != u32::MAX).then(|| self.at_eager(i as usize));
        }
        match &self.view {
            Some(view) => self.seen_slot(view, n).map(|slot| self.slot(slot)),
            None => self.row_of(n).map(|i| self.at_eager(i as usize)),
        }
    }

    #[inline]
    pub(crate) fn get_indexed_eager(&self, n: Name) -> Option<(usize, &Const)> {
        let i = self.index_of(n)?;
        Some((i, self.at_eager(i)))
    }

    /// The constant `n` (leap-elab's signature: the store is where lazily decoded constants go; here they are made
    /// by the environment itself).
    #[inline]
    pub fn get(&self, _st: &Store, n: Name) -> Option<&Const> {
        self.get_eager(n)
    }

    #[inline]
    pub fn get_indexed(&self, _st: &Store, n: Name) -> Option<(usize, &Const)> {
        self.get_indexed_eager(n)
    }

    pub fn contains(&self, n: Name) -> bool {
        crate::reads::name(n);
        if let Some(&i) = self.index.borrow().get(&n) {
            return i != u32::MAX;
        }
        match &self.view {
            Some(view) => self.env.find_const_within(view, n.id(), self.imported as u32).is_some(),
            None => self.row_of(n).is_some(),
        }
    }

    /// The number of universe parameters of `n`.
    pub fn lparam_count(&self, n: Name) -> Option<usize> {
        self.get_eager(n).map(|c| c.lparams.len())
    }

    /// A theorem's proof.  The environment holds the proofs it has: one it does not have cannot be asked for.
    #[inline]
    pub fn thm_value(&self, _st: &Store, value: &LazyExpr) -> Expr {
        value.get_ready().expect("the environment does not hold this theorem's proof")
    }

    /// The value of `c`.
    #[inline]
    pub fn value(&self, st: &Store, c: &Const) -> Option<Expr> {
        match &c.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some(*value),
            Kind::Thm { value, .. } => value.get_ready().map(|_| self.thm_value(st, value)),
            _ => None,
        }
    }

    pub fn wf_get(&self, _st: &Store, n: Name) -> Option<&WfEqnInfo> {
        self.wf.get(&n)
    }

    pub fn structural_get(&self, _st: &Store, n: Name) -> Option<&StructuralEqnInfo> {
        self.structural.get(&n)
    }

    // The added constants.

    fn install(&self, c: Const) -> usize {
        let slot = self.keep(c);
        let mut local = self.local.borrow_mut();
        local.push(slot);
        self.imported + local.len() - 1
    }

    /// Add a constant the file being processed makes, outside the record of revisions: it hides a constant of the
    /// same name.
    pub fn add(&self, c: Const) {
        let name = c.name;
        let i = self.install(c);
        self.index.borrow_mut().insert(name, i as u32);
    }

    /// The constant `n` when it is one of the added ones.
    pub fn get_added(&self, n: Name) -> Option<&Const> {
        let i = *self.index.borrow().get(&n)?;
        (i != u32::MAX && i as usize >= self.imported).then(|| self.at_eager(i as usize))
    }

    /// The names of the added constants, in order.
    pub fn added(&self) -> Vec<Name> {
        (self.imported..self.len()).map(|i| self.name_at(i)).collect()
    }

    /// Add a constant of a name that stands for none; its index.
    pub fn push(&mut self, c: Const) -> usize {
        assert!(self.index_of(c.name).is_none(), "a second constant of one name");
        let name = c.name;
        let i = self.install(c);
        self.revise(name, i as u32);
        i
    }

    /// Add another constant of a name that stands for one: the name stands for the new one from here on.
    pub fn push_repeated(&mut self, c: Const) -> usize {
        let name = c.name;
        let old = self.index_of(name).expect("a constant of the name") as u32;
        let i = self.install(c);
        self.repeated.entry(name).or_insert_with(|| vec![old]).push(i as u32);
        self.revise(name, i as u32);
        i
    }

    pub fn is_repeated(&self, n: Name) -> bool {
        self.repeated.contains_key(&n)
    }

    pub fn copies(&self, n: Name) -> Option<&[u32]> {
        self.repeated.get(&n).map(Vec::as_slice)
    }

    pub fn repeated(&self) -> impl Iterator<Item = (Name, &[u32])> {
        self.repeated.iter().map(|(&n, is)| (n, is.as_slice()))
    }

    pub fn unlist(&mut self, n: Name, keep: impl Fn(usize) -> bool) {
        if let Some(is) = self.repeated.get_mut(&n) {
            is.retain(|&i| keep(i as usize));
            if is.len() < 2 {
                self.repeated.remove(&n);
            }
        }
    }

    /// Let the name of the `i`-th constant stand for it.
    pub fn point(&mut self, i: usize) {
        let n = self.name_at(i);
        if self.index_of(n) != Some(i) {
            self.revise(n, i as u32);
        }
    }

    pub fn since<'a>(&'a self, st: &'a Store, i: usize) -> impl ExactSizeIterator<Item = &'a Const> {
        assert!(i <= self.len());
        (i..self.len()).map(move |j| self.at(st, j))
    }

    pub fn names_since(&self, i: usize) -> impl ExactSizeIterator<Item = Name> + '_ {
        assert!(i <= self.len());
        (i..self.len()).map(move |j| self.name_at(j))
    }

    /// Let `n` stand for no constant.
    pub fn forget(&mut self, n: Name) {
        self.revise(n, u32::MAX);
    }

    /// What `n` stands for where the added constants have not changed it, as an entry of the index.
    fn base_index(&self, n: Name) -> u32 {
        self.row_of(n).unwrap_or(u32::MAX)
    }

    fn current_index(&self, n: Name) -> u32 {
        match self.index.borrow().get(&n) {
            Some(&i) => i,
            None => self.base_index(n),
        }
    }

    fn set_index(&self, n: Name, value: u32) {
        self.index.borrow_mut().insert(n, value);
    }

    fn revise(&mut self, n: Name, value: u32) {
        let old = self.current_index(n);
        let parent = u32::try_from(self.revision).expect("constant revision count fits in u32");
        let depth = u32::try_from(constant_depth(&self.revisions, self.revision) + 1).expect("constant revision depth fits in u32");
        self.revisions.push(ConstantRevision { parent, depth, name: n, old, value });
        self.revision = self.revisions.len();
        self.set_index(n, value);
    }

    pub(crate) fn revision(&self) -> usize {
        self.revision
    }

    /// The names whose constant differs between revision `previous` and the current one.
    pub(crate) fn unselected_since(&self, mut previous: usize) -> Vec<Name> {
        let mut current = self.revision;
        let revisions = &self.revisions;
        let mut names = Vec::new();
        while previous != current {
            if constant_depth(revisions, previous) >= constant_depth(revisions, current) {
                let ConstantRevision { parent, name, value, .. } = revisions[previous - 1];
                if value != u32::MAX {
                    names.push(name);
                }
                previous = parent as usize;
            } else {
                let ConstantRevision { parent, name, old, .. } = revisions[current - 1];
                if old != u32::MAX {
                    names.push(name);
                }
                current = parent as usize;
            }
        }
        names
    }

    /// Go to revision `target`.
    pub(crate) fn select(&mut self, mut target: usize) {
        let mut forward = Vec::new();
        while self.revision != target {
            if constant_depth(&self.revisions, self.revision) >= constant_depth(&self.revisions, target) {
                let ConstantRevision { parent, name, old, .. } = self.revisions[self.revision - 1];
                self.set_index(name, old);
                self.revision = parent as usize;
            } else {
                forward.push(target);
                target = self.revisions[target - 1].parent as usize;
            }
        }
        for v in forward.into_iter().rev() {
            let ConstantRevision { name, value, .. } = self.revisions[v - 1];
            self.set_index(name, value);
            self.revision = v;
        }
    }

    pub(crate) fn enter(&mut self, target: usize) -> Walk {
        let walk = match &self.last_walk {
            Some(w) if w.from == self.revision && w.to == target => w.clone(),
            _ => {
                let w = constant_walk(&self.revisions, self.revision, target);
                self.last_walk = Some(w.clone());
                w
            }
        };
        for &(n, value, _) in walk.steps.iter() {
            self.set_index(n, value);
        }
        self.revision = target;
        walk
    }

    pub(crate) fn leave(&mut self, walk: &Walk) {
        self.select(walk.to);
        for &(n, _, old) in walk.steps.iter().rev() {
            self.set_index(n, old);
        }
        self.revision = walk.from;
    }

    pub(crate) fn mark_kernel_only(&mut self, i: usize) {
        self.kernel_only.insert(i);
    }

    pub(crate) fn is_kernel_only(&self, i: usize) -> bool {
        self.kernel_only.contains(&i)
    }

    pub(crate) fn has_kernel_only(&self) -> bool {
        !self.kernel_only.is_empty()
    }

    pub(crate) fn kernel_only_len(&self) -> usize {
        self.kernel_only.len()
    }

    pub(crate) fn mark_commit_abandoned(&mut self, i: usize) {
        self.commit_abandoned.insert(i);
    }

    pub(crate) fn is_commit_abandoned(&self, i: usize) -> bool {
        self.commit_abandoned.contains(&i)
    }

    /// The constant of a row; with `hidden`, as a view sees it that does not see its body.
    fn decode(&self, row: &shomei_store::env::ConstRow, hidden: bool) -> Option<Const> {
        const_of_decl(&self.env.decl(row.unit), row.name.into(), hidden)
    }
}

/// The constant `n` of the declaration `decl`; with `hidden`, as a view sees it that does not see its body.
pub fn const_of_decl(decl: &Decl, n: Name, hidden: bool) -> Option<Const> {
    let axiom = |val: &shomei_store::decl::ConstVal, unsafe_: bool| Const {
        name: val.name.into(),
        lparams: names(&val.lparams),
        ty: val.ty.into(),
        kind: Kind::Axiom,
        unsafe_,
    };
    Some(match decl {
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

/// The constants the declaration `decl` declares, in the order the kernel takes them.
/// The declaration of the kernel that a constant the elaborator made is, when it is one on its own (a theorem,
/// a definition, an opaque constant, an axiom), with its terms made lasting.  None for a part of an inductive
/// type, and for a constant whose terms are not closed (something in them was left for later).
pub fn decl_of_const(st: &mut Store, c: &Const) -> Option<Decl> {
    let mut lasting = |e: Expr| -> Option<shomei_store::ExprId> {
        let closed = !st.ex.has_fvar(e) && !st.ex.has_any_mvar(e);
        closed.then(|| st.persist(e)).flatten().map(Into::into)
    };
    let val = shomei_store::decl::ConstVal { name: c.name.id(), lparams: c.lparams.iter().map(|n| n.id()).collect(), ty: lasting(c.ty)? };
    let all = |block: &[Name]| -> Vec<shomei_store::NameId> { block.iter().map(|n| n.id()).collect() };
    Some(match &c.kind {
        Kind::Axiom => Decl::Axiom { val, is_unsafe: c.unsafe_ },
        Kind::Thm { value, .. } => Decl::Thm { val, value: Some(lasting(value.get_ready()?)?), all: all(c.all()) },
        Kind::Def { value, hints, partial, .. } => Decl::Def {
            val,
            value: lasting(*value)?,
            hints: match hints {
                Hints::Opaque => StoreHints::Opaque,
                Hints::Abbrev => StoreHints::Abbrev,
                Hints::Regular(h) => StoreHints::Regular(*h),
            },
            safety: if c.unsafe_ {
                Safety::Unsafe
            } else if *partial {
                Safety::Partial
            } else {
                Safety::Safe
            },
            all: all(c.all()),
        },
        Kind::Opaque { value, .. } => Decl::Opaque { val, value: lasting(*value)?, is_unsafe: c.unsafe_, all: all(c.all()) },
        Kind::Quot(_) | Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. } => return None,
    })
}

/// [`decl_of_const`] with the constants `renamed` under other names, where they are declared and where they are
/// mentioned: a declaration kept apart from the one of its name.
pub fn decl_of_const_renamed(st: &mut Store, c: &Const, renamed: &rustc_hash::FxHashMap<Name, Name>) -> Option<Decl> {
    if renamed.is_empty() {
        return decl_of_const(st, c);
    }
    let mut change = |st: &mut Store, e: Expr| -> Expr {
        st.replace(e, &mut |st, x, _| match st.get(x) {
            crate::expr::E::Const(n, levels) => renamed.get(&n).map(|&to| st.cnst_l(to, levels)),
            _ => None,
        })
    };
    let to = |n: Name| renamed.get(&n).copied().unwrap_or(n);
    let mut c = c.clone();
    c.name = to(c.name);
    c.ty = change(st, c.ty);
    let rename_block = |all: &mut Block| {
        if let Block::Mutual(names) = all {
            for n in names {
                *n = to(*n);
            }
        }
    };
    match &mut c.kind {
        Kind::Thm { value, all } => {
            let ready = value.get_ready()?;
            *value = change(st, ready).into();
            rename_block(all);
        }
        Kind::Def { value, all, .. } | Kind::Opaque { value, all, .. } => {
            *value = change(st, *value);
            rename_block(all);
        }
        Kind::Axiom | Kind::Quot(_) | Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. } => {}
    }
    decl_of_const(st, &c)
}

pub fn consts_of_decl(decl: &Decl) -> Vec<Const> {
    decl.consts().iter().filter_map(|c| const_of_decl(decl, c.name.into(), false)).collect()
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

/// Write `bytes` to `path` as a new file renamed over the old one: files that are read while they are replaced are
/// never modified in place.
pub(crate) fn replace(path: &std::path::Path, bytes: &[u8]) -> std::io::Result<()> {
    replace_with(path, |out| std::io::Write::write_all(out, bytes))
}

/// Retain the metadata carried by module exports throughout the expression.
pub fn strip_unexported_mdata(st: &mut Store, e: Expr) -> Expr {
    st.strip_mdata_if(e, &|st, kv| !st.is_exported_mdata(kv))
}
