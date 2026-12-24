//! Elaboration data beyond kernel terms, from `TermElab.lean meta`.
#![forbid(unsafe_code)]
mod flat;
pub mod grind;

pub type FunInds = rustc_hash::FxHashMap<Name, (Name, Vec<bool>, Vec<String>)>;

mod load;
pub use flat::{
    AuxParentProjMap, ClassMap, CongrKindsMap, InfoNameSet, InfoNameSetIdentity, InstVec, MatcherMap, NoIndexMap,
    ProjMap, SparseCasesMap, StructMap, StructuralRecMap,
};
use flat::{AddedLog, FlatInfo};
use crate::expr::BI;
use crate::meta::discr::{FlatNode, FlatStream, FlatTrie, FlattenScratch, Key, KeyRec, TrieRead, flatten_merged_stream};
use crate::name::{Name, Names};
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use serde_json::Value;

type SharedMap<K, V> = im::HashMap<K, V, FxBuildHasher>;

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum Red {
    Reducible,
    Semireducible,
    Irreducible,
    ImplicitReducible,
    InstanceReducible,
}

impl Red {
    pub(crate) fn from_record(status: &str) -> Self {
        match status {
            "reducible" => Self::Reducible,
            "irreducible" => Self::Irreducible,
            "implicitReducible" => Self::ImplicitReducible,
            "instanceReducible" => Self::InstanceReducible,
            _ => Self::Semireducible,
        }
    }
}

/// Compact append-only imported reducibility index: entries live in one shared `AppendVec` of
/// `(source, red, prev)` links (12 bytes per entry, no per-key `Vec` heap allocations), and `heads`
/// maps each name to its latest link. Clones share both in O(1) and isolate later updates.
#[derive(Clone, Default, serde::Serialize, serde::Deserialize)]
struct RedIndex {
    #[serde(skip)]
    base: Option<FlatInfo>,
    heads: SharedMap<Name, u32>,
    links: crate::shared::AppendVec<(u32, Red, u32)>,
}

const RED_REFS: [Red; 5] = [
    Red::Reducible,
    Red::Semireducible,
    Red::Irreducible,
    Red::ImplicitReducible,
    Red::InstanceReducible,
];

fn red_ref(r: Red) -> &'static Red {
    match r {
        Red::Reducible => &RED_REFS[0],
        Red::Semireducible => &RED_REFS[1],
        Red::Irreducible => &RED_REFS[2],
        Red::ImplicitReducible => &RED_REFS[3],
        Red::InstanceReducible => &RED_REFS[4],
    }
}

impl RedIndex {
    fn from_flat(flat: FlatInfo) -> Self {
        Self { base: Some(flat), heads: Default::default(), links: Default::default() }
    }

    fn ptr_eq(&self, other: &Self) -> bool {
        let base_eq = match (&self.base, &other.base) {
            (None, None) => true,
            (Some(a), Some(b)) => a.ptr_eq(b),
            _ => false,
        };
        base_eq && self.heads.ptr_eq(&other.heads) && self.links.len() == other.links.len()
    }

    #[inline]
    fn contains_key(&self, n: &Name) -> bool {
        (!self.heads.is_empty() && self.heads.contains_key(n))
            || self.base.as_ref().is_some_and(|f| f.red_contains(*n))
    }

    fn clear(&mut self) {
        self.base = None;
        self.heads.clear();
        self.links = Default::default();
    }

    fn insert_source(&mut self, name: Name, source: u32, value: Red) {
        let prev = self.heads.get(&name).copied().unwrap_or(u32::MAX);
        let link = u32::try_from(self.links.len()).expect("reducibility links below 2^32");
        self.links.push((source, value, prev));
        self.heads.insert(name, link);
    }

    #[inline]
    fn lookup_visible(&self, n: &Name, sources: &[u64]) -> Option<&Red> {
        let mut best: Option<(u32, Red)> = None;
        if !self.heads.is_empty() && let Some(&mut_cur) = self.heads.get(n) {
            let mut cur = mut_cur;
            while cur != u32::MAX {
                let &(source, red, prev) = &self.links[cur as usize];
                if sources.get(source as usize / 64).is_some_and(|word| word & (1 << (source % 64)) != 0)
                    && best.is_none_or(|(best_source, _)| source > best_source)
                {
                    best = Some((source, red));
                }
                cur = prev;
            }
        }
        if let Some(flat) = &self.base
            && let Some((source, red)) = flat.red_lookup_visible(*n, sources)
            && best.is_none_or(|(best_source, _)| source > best_source)
        {
            best = Some((source, red));
        }
        best.map(|(_, value)| red_ref(value))
    }
}

#[derive(Clone, Copy, Debug)]
pub enum RedScopeChange {
    Open(Name),
    Local(Name, Red),
}

/// A lexical change to the extra reducibility extension, after its first `after` registrations.
#[derive(Clone, Debug)]
pub struct RedScopeEvent {
    pub after: usize,
    pub change: RedScopeChange,
}

pub type RedScope = std::sync::Arc<Vec<RedScopeEvent>>;

/// A persistent entry in `reducibilityExtraExt`.
#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
struct RedExtra {
    scope: Option<Name>,
    name: Name,
    status: Red,
}

/// Imported reducibility entries share one source index. A view retains its visible sources and local overrides.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Reducibility {
    entries: SharedMap<Name, Option<Red>>,
    imported: RedIndex,
    sources: crate::shared::Shared<Vec<u64>>,
    extra: im::Vector<RedExtra>,
    #[serde(skip)]
    scope: RedScope,
    #[serde(skip)]
    overrides: SharedMap<Name, Red>,
    #[serde(skip, default = "red_memo")]
    memo: RedMemo,
    /// Equal versions are the same statuses: every change, and every copy read back, takes a version never used
    /// before, and a clone keeps it. What was computed from the statuses holds while the version is unchanged.
    #[serde(skip, default = "red_version")]
    version: u64,
}

fn red_version() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// The statuses looked up last, by slot: a name with its status after it ([`RedMemo`]'s words), zero for none.
type RedMemo = std::sync::OnceLock<Box<[std::sync::atomic::AtomicU64; 1024]>>;

fn red_memo() -> RedMemo {
    RedMemo::new()
}

/// A name and its status as a word of the memo.
fn red_word(n: Name, r: Red) -> u64 {
    u64::from(n.0) << 32 | r as u64 + 1
}

/// The status of a word of the memo when it is of the name `n`.
fn red_of_word(word: u64, n: Name) -> Option<Red> {
    const ALL: [Red; 5] = [Red::Reducible, Red::Semireducible, Red::Irreducible, Red::ImplicitReducible, Red::InstanceReducible];
    ((word >> 32) as u32 == n.0).then(|| ALL.get((word as u32).wrapping_sub(1) as usize).copied()).flatten()
}

impl Default for Reducibility {
    fn default() -> Self {
        Self { entries: SharedMap::default(), imported: RedIndex::default(), sources: Default::default(),
            extra: Default::default(), scope: Default::default(), overrides: SharedMap::default(),
            memo: red_memo(), version: red_version() }
    }
}

impl Clone for Reducibility {
    fn clone(&self) -> Self {
        Self { entries: self.entries.clone(), imported: self.imported.clone(), sources: self.sources.clone(),
            extra: self.extra.clone(), scope: self.scope.clone(), overrides: self.overrides.clone(),
            memo: red_memo(), version: self.version }
    }
}

impl Reducibility {
    pub fn same_view(&self, other: &Self) -> bool {
        self.entries.ptr_eq(&other.entries) && self.imported.ptr_eq(&other.imported)
            && crate::shared::Shared::ptr_eq(&self.sources, &other.sources)
            && self.overrides.ptr_eq(&other.overrides)
    }
    pub fn extra_len(&self) -> usize { self.extra.len() }

    pub(crate) fn add_extra(&mut self, scope: Option<Name>, name: Name, status: Red) {
        let old_len = self.extra.len();
        self.extra.push_back(RedExtra { scope, name, status });
        if self.scope.is_empty() {
            return;
        }
        if self.scope.iter().all(|e| e.after <= old_len) {
            let active = scope.is_none_or(|ns| {
                self.scope.iter().any(|e| matches!(e.change, RedScopeChange::Open(n) if n == ns))
            });
            if active && self.overrides.get(&name) != Some(&status) {
                self.overrides.insert(name, status);
                self.memo.take();
                self.changed();
            }
            return;
        }
        self.rebuild_overrides();
    }

    /// Install the local state of `reducibilityExtraExt` in the current lexical scope.
    pub(crate) fn set_scope(&mut self, scope: &RedScope) -> bool {
        if std::sync::Arc::ptr_eq(&self.scope, scope) {
            return false;
        }
        self.scope.clone_from(scope);
        self.rebuild_overrides()
    }

    fn rebuild_overrides(&mut self) -> bool {
        let mut overrides = SharedMap::default();
        if self.scope.is_empty() {
            return self.replace_overrides(overrides);
        }
        if self.extra.is_empty() {
            for event in self.scope.iter() {
                if let RedScopeChange::Local(name, status) = event.change {
                    overrides.insert(name, status);
                }
            }
            return self.replace_overrides(overrides);
        }
        let mut active = FxHashSet::default();
        let mut cursor = 0;
        let mut add_through = |end, active: &FxHashSet<Name>, overrides: &mut SharedMap<Name, Red>| {
            while cursor < end {
                let entry = self.extra[cursor];
                if entry.scope.is_none_or(|ns| active.contains(&ns)) {
                    overrides.insert(entry.name, entry.status);
                }
                cursor += 1;
            }
        };
        for event in self.scope.iter() {
            let after = event.after.min(self.extra.len());
            add_through(after, &active, &mut overrides);
            match event.change {
                RedScopeChange::Open(ns) if active.insert(ns) => {
                    for entry in self.extra.iter().take(after).filter(|e| e.scope == Some(ns)) {
                        overrides.insert(entry.name, entry.status);
                    }
                }
                RedScopeChange::Open(_) => {}
                RedScopeChange::Local(name, status) => { overrides.insert(name, status); }
            }
        }
        add_through(self.extra.len(), &active, &mut overrides);
        self.replace_overrides(overrides)
    }

    fn replace_overrides(&mut self, overrides: SharedMap<Name, Red>) -> bool {
        if self.overrides == overrides {
            return false;
        }
        self.overrides = overrides;
        self.memo.take();
        self.changed();
        true
    }

    /// The version of these statuses (see the field).
    pub fn version(&self) -> u64 { self.version }
    fn changed(&mut self) { self.version = red_version(); }
    #[inline(always)]
    fn slot(n: Name) -> usize { (n.0.wrapping_mul(0x9e37_79b9) >> 22) as usize }
    fn lookup(&self, n: Name) -> Red {
        use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
        let table = self.memo.get_or_init(|| Box::new([const { AtomicU64::new(0) }; 1024]));
        let memo = &table[Self::slot(n)];
        if let Some(value) = red_of_word(memo.load(Relaxed), n) { return value; }
        let value = if !self.overrides.is_empty() { self.overrides.get(&n) } else { None }
            .or_else(|| self.get(&n))
            .copied()
            .unwrap_or(Red::Semireducible);
        memo.store(red_word(n, value), Relaxed);
        value
    }
    #[inline]
    pub fn get(&self, n: &Name) -> Option<&Red> {
        if !self.entries.is_empty() && let Some(value) = self.entries.get(n) { return value.as_ref(); }
        self.imported.lookup_visible(n, &self.sources)
    }
    pub fn insert(&mut self, n: Name, value: Red) -> Option<Red> {
        if let Some(m) = self.memo.get() { m[Self::slot(n)].store(0, std::sync::atomic::Ordering::Relaxed); }
        let old = self.get(&n).copied();
        self.entries.insert(n, Some(value));
        if old != Some(value) { self.changed(); }
        old
    }
    pub fn remove(&mut self, n: &Name) -> Option<Red> {
        if let Some(m) = self.memo.get() { m[Self::slot(*n)].store(0, std::sync::atomic::Ordering::Relaxed); }
        let old = self.get(n).copied();
        if self.imported.contains_key(n) { self.entries.insert(*n, None); }
        else { self.entries.remove(n); }
        if old.is_some() { self.changed(); }
        old
    }
    pub fn clear(&mut self) {
        self.entries.clear();
        self.imported.clear();
        self.sources = Default::default();
        self.extra.clear();
        self.scope = Default::default();
        self.overrides.clear();
        self.memo.take();
        self.changed();
    }
    fn import_source(&mut self, index: &RedIndex, source: u32) {
        self.imported = index.clone();
        let word = source as usize / 64;
        if self.sources.len() <= word { self.sources.resize(word + 1, 0); }
        self.sources[word] |= 1 << (source % 64);
        self.memo.take();
        self.changed();
    }
    fn set_imported(&mut self, index: RedIndex) {
        self.imported = index;
        self.memo.take();
        self.changed();
    }
    fn from_flat(
        entries: SharedMap<Name, Option<Red>>,
        imported: RedIndex,
        sources: Vec<u64>,
        extra: im::Vector<RedExtra>,
    ) -> Self {
        Self {
            entries,
            imported,
            sources: sources.into(),
            extra,
            scope: Default::default(),
            overrides: Default::default(),
            memo: red_memo(),
            version: red_version(),
        }
    }
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct InstEntry {
    pub name: Name,
    pub class: Name,
    pub prio: crate::record::InstancePriority,
    pub synth_order: std::sync::Arc<Vec<u32>>,
    pub scope: Option<Name>,
    /// The module that added it ([`ALWAYS`] for none).
    pub module: u32,
}

/// The instances a view sees, by index: those loaded after the view was made (the current module's) included.
#[derive(Clone, Default)]
pub(crate) struct InstanceView {
    id: u64,
    len: usize,
    bits: std::sync::Arc<Vec<u64>>,
}

impl InstanceView {
    fn new(len: usize, bits: Vec<u64>) -> Self {
        static NEXT_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        let id = NEXT_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Self { id, len, bits: std::sync::Arc::new(bits) }
    }
    fn contains(&self, index: u32) -> bool {
        let i = index as usize;
        i >= self.len || self.bits[i / 64] & (1 << (i % 64)) != 0
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum InstanceScopeAction {
    Open(Name),
    Local(Name, crate::record::InstancePriority),
    Erase(Name),
    View(std::sync::Arc<InstanceViewChange>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InstanceViewChange {
    pub leaves: Vec<InstanceLeafChange>,
    pub opened: Vec<Name>,
    pub closed: Vec<Name>,
    pub erased: Vec<Name>,
    pub restored: Vec<Name>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InstanceLeafChange {
    pub keys: Vec<String>,
    pub values: Vec<(Name, crate::record::InstancePriority, Vec<u32>)>,
}

/// One operation in a command's active instance scope, after a prefix of registrations.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InstanceScopeEvent {
    pub after: usize,
    pub action: InstanceScopeAction,
}

pub type InstanceScope = std::sync::Arc<Vec<InstanceScopeEvent>>;

/// The module of entries every declaration sees (Lean's builtin ones).
pub const ALWAYS: u32 = u32::MAX;

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct ClassInfo {
    pub out_params: Vec<u32>,
    /// The positions of the universe parameters that are outputs (Lean's `outLevelParams`: computed by
    /// `computeOutLevelParams`, or given by `@[univ_out_params]`, whose later entry replaces the class's).
    pub out_level_params: Vec<u32>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct FieldInfo {
    pub name: Name,
    pub proj_fn: Name,
    pub subobject: Option<Name>,
    pub bi: BI,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ParentInfo {
    pub struct_name: Name,
    pub subobject: bool,
    pub proj_fn: Name,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct StructInfo {
    pub field_names: Vec<Name>,
    pub fields: Vec<FieldInfo>,
    pub parents: Vec<ParentInfo>,
    pub resolution_order: Vec<Name>,
}

impl StructInfo {
    pub fn field(&self, n: Name) -> Option<&FieldInfo> {
        self.fields.iter().find(|f| f.name == n)
    }
    pub fn field_index(&self, n: Name) -> Option<usize> {
        self.field_names.iter().position(|f| *f == n)
    }
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct ProjInfo {
    pub ctor: Name,
    pub nparams: u32,
    pub i: u32,
    pub from_class: bool,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct MatcherInfo {
    pub num_params: u32,
    pub num_discrs: u32,
    pub alt_num_params: Vec<u32>,
    pub alt_infos: Vec<AltInfo>,
    pub uelim_pos: Option<u32>,
    /// The name of each discriminant's equation hypothesis (`h : d = p`), if it has one.
    pub discr_hnames: Vec<Option<Name>>,
    /// For each alternative that earlier ones overlap, the indices of those earlier alternatives (Lean's
    /// `Overlaps`: an overlapped alternative to the alternatives overlapping it).
    pub overlaps: Vec<(u32, Vec<u32>)>,
}

/// A matcher alternative: its fields, its overlap hypotheses, and whether it takes a `Unit` thunk (no fields).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct AltInfo {
    pub num_fields: u32,
    pub num_overlaps: u32,
    pub has_unit_thunk: bool,
}

/// Lean's `CongrArgKind`: how a congruence theorem treats an argument.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum CongrArgKind { Fixed, FixedNoParam, Eq, Cast, HEq, SubsingletonInst }

impl CongrArgKind {
    pub fn parse(s: &str) -> Option<Self> {
        Some(match s {
            "fixed" => Self::Fixed,
            "fixedNoParam" => Self::FixedNoParam,
            "eq" => Self::Eq,
            "cast" => Self::Cast,
            "heq" => Self::HEq,
            "subsingletonInst" => Self::SubsingletonInst,
            _ => return None,
        })
    }
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Fixed => "fixed",
            Self::FixedNoParam => "fixedNoParam",
            Self::Eq => "eq",
            Self::Cast => "cast",
            Self::HEq => "heq",
            Self::SubsingletonInst => "subsingletonInst",
        }
    }
}

/// A sparse `casesOn` (`mkSparseCasesOn`): a `casesOn` of `ind` with arms for `ctors` only, in their order, and a
/// catch-all.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct SparseCasesOnInfo {
    pub ind: Name,
    pub major_pos: u32,
    pub arity: u32,
    pub ctors: Vec<Name>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum CoeKind {
    Coe,
    CoeFun,
    CoeSort,
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct CoeInfo {
    pub kind: CoeKind,
    pub num_args: u32,
    pub coercee: u32,
}

/// A simp theorem as the data is read.
pub struct SimpThm {
    /// The declaration the theorem comes from (what `-x` erases).
    pub origin: Name,
    /// Whether the theorem is the declaration used right to left (`@[simp ←]`).
    pub inv: bool,
    /// The equation's proof: the declaration or an auxiliary lemma from preprocessing.
    pub proof: Name,
    pub prio: u32,
    pub post: bool,
    pub perm: bool,
    pub rfl: bool,
    pub scope: Option<Name>,
    /// The discrimination tree path of the left side.
    pub keys: Vec<crate::meta::discr::Key>,
    /// The module that added it.
    pub module: u32,
}

/// The additions to one simp set before a local attribute in the given scope.
/// One non-local simp mutation recorded in the zygote while an async `simp-restage` helper writes `simp-N.bin`.
#[derive(Clone)]
pub(crate) enum SimpDelta {
    Thm(Name, SimpThm),
    Unfold(Name, UnfoldEntry),
    UnfoldThms(Name, Name, Vec<Name>, u32),
}

#[derive(Clone)]
struct SavedSimpSet {
    depth: usize,
    name: Name,
    previous: Option<crate::shared::Shared<SimpSet>>,
}

/// Which entries a declaration sees ([`crate::meta::Meta::visible_entry`]): of module `module`, on declaration
/// `origin`.
pub trait SeesEntry {
    fn sees_entry(&self, module: u32, origin: Name) -> bool;
}

/// No index, ending a chain of links (simp records', namespace modules').
const NO_LINK: u32 = u32::MAX;

/// A theorem record of a [`SimpSet`]: the record, the chain of records with its proof at its keys it is in (an index
/// of `SimpSet::chains`, or [`NO_LINK`]), and the previous record of its declaration in the set (or [`NO_LINK`]).
#[derive(Clone)]
struct SetSlot {
    thm: SimpThm,
    chain: u32,
    prev: u32,
}

/// An add of a declaration as a simp theorem in one direction (`INV`), or with `ERASE` its erasure (`eraseCore`), by
/// module `module`.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct DirEvent {
    module: u32,
    flags: u32,
}

/// An add of a declaration to unfold (`addDeclToUnfoldCore`), scoped to a namespace, or its erasure (`eraseCore`).
#[derive(Clone, Copy)]
struct UnfoldEntry {
    name: Name,
    scope: Option<Name>,
    module: u32,
    erase: bool,
}

/// Where a simp set's scoped entries are in force: the namespaces whose scoped entries are active (Lean's
/// `ScopedEnvExtension.activateScoped`, by `open` and `namespace`) and the module being elaborated.
pub struct SimpScope<'a> {
    pub active: &'a dyn Fn(Name) -> bool,
    pub current: Option<u32>,
}

/// Lean's `lemmaNames` and `erased` for declaration `origin` after the `events` that `sees` sees, folded as
/// `addSimpTheorem` (whose `eraseFwdIfBwd` erases the converse when it is a lemma) and `eraseCore` do: bit `inv` is
/// whether that direction is a lemma, bit `2 + inv` whether it is erased. (`eraseCore`'s `toUnfold` and
/// `toUnfoldThms` side of `eraseFwdIfBwd` is empty: a theorem's declaration is no definition to unfold.) An add
/// scoped to a namespace (`scope_of`) is in force only where the namespace is active. Lean's state takes an imported
/// module's scoped entries when the namespace is opened, after every imported global entry, so the fold takes the
/// imported global events in order, then the imported scoped ones in force, then the current module's.
fn fold_events(events: &[DirEvent], origin: Name, sees: &dyn SeesEntry, scope_of: &dyn Fn(&DirEvent) -> Option<Name>, scope: &SimpScope) -> u8 {
    let mut s = 0u8;
    let current = |e: &DirEvent| Some(e.module) == scope.current;
    let in_force = |e: &DirEvent| sees.sees_entry(e.module, origin) && scope_of(e).is_none_or(|ns| (scope.active)(ns));
    let imported_global = events.iter().filter(|e| !current(e) && (e.flags & ERASE != 0 || scope_of(e).is_none()));
    let imported_scoped = events.iter().filter(|e| !current(e) && e.flags & ERASE == 0 && scope_of(e).is_some());
    let own = events.iter().filter(|e| current(e));
    for e in imported_global.chain(imported_scoped).chain(own) {
        if !in_force(e) {
            continue;
        }
        let d = (e.flags & INV != 0) as u8;
        if e.flags & ERASE != 0 {
            s = (s | 4 << d) & !(1 << d);
        } else {
            let c = 1 - d;
            if s & (1 << c) != 0 {
                s = (s | 4 << c) & !(1 << c);
            }
            s |= 1 << d;
        }
    }
    s
}

/// A simp set (`@[simp]` and the sets registered with `register_simp_attr`) as the data is read, which
/// [`Info::save`] writes to `simp.bin` for [`SimpSets`] to read in place; during a run, the records the run adds after
/// the mapped set's. It is a log of every loaded module's records that [`SimpSetView`] resolves against the modules
/// a declaration sees, as Lean folds `addSimpEntry` over the entries of a module's imports: no record overwrites
/// another. Theorems are numbered on from the mapped set's (view indices, [`SimpSetView::added_from`]).
#[derive(Clone, Default)]
pub struct SimpSet {
    /// Every theorem record, in load order, each in the tree of its phase.
    thms: im::Vector<SetSlot>,
    pub(crate) pre: crate::meta::discr::Trie,
    pub(crate) post: crate::meta::discr::Trie,
    /// The records with the same proof at the same keys of the same tree, by view index in load order: Lean's
    /// `insertVal` keeps the first one's place at the leaf and gives it the last one's content. Only chains of two or
    /// more records.
    chains: im::Vector<Vec<u32>>,
    /// The chains of `chains` that mapped theorems are in, by their index.
    flat_chains: im::HashMap<u32, u32, rustc_hash::FxBuildHasher>,
    /// The last record of each declaration in `thms`, which starts its list through `SetSlot::prev`, and the
    /// directions of its records (bit `inv`).
    last_of: im::HashMap<Name, (u32, u8), rustc_hash::FxBuildHasher>,
    /// The adds and erasures, in load order and the mapped set's included, of the declarations added in both
    /// directions or erased: what their `lemmaNames` and `erased` are folded from (`fold_events`).
    events: im::HashMap<Name, Vec<DirEvent>, rustc_hash::FxBuildHasher>,
    /// How many of `events` are erasures.
    erase_events: u32,
    /// The declarations to unfold added and erased, in load order.
    unfold: im::Vector<UnfoldEntry>,
    /// The equation lemmas registered for definitions of the set (`toUnfoldThms`), in load order, with the module
    /// that registered them.
    pub(crate) unfold_thms: im::HashMap<Name, Vec<(Vec<Name>, u32)>, rustc_hash::FxBuildHasher>,
}

impl SimpSet {
    pub(crate) fn thm(&self, i: u32) -> SetThm {
        let t = &self.thms[i as usize].thm;
        SetThm {
            origin: t.origin,
            inv: t.inv,
            proof: t.proof,
            prio: t.prio,
            perm: t.perm,
            rfl: t.rfl,
            scope: t.scope,
            module: t.module,
        }
    }
}

/// The first word of a snapshot's `consts.bin`: the layout of the constant records `env::write_const` writes, changed
/// with it. Defined here, it is part of [`SCHEMA`], so that elaborators of another layout refuse the snapshot.
/// Constant records start with a name id, which stays far below it.
pub const CONSTS_FORMAT: u32 = 0xC057_0002;

/// A fingerprint of the sources of the types `Info` is written as, which `elab.bin` records: data written by an
/// elaborator whose types differ is refused rather than misread.
const SCHEMA: u64 = fnv(include_bytes!("info.rs")) ^ fnv(include_bytes!("meta/discr.rs")).rotate_left(1) ^ fnv(include_bytes!("name_set.rs")).rotate_left(2) ^ fnv(include_bytes!("info/flat.rs")).rotate_left(3) ^ fnv(include_bytes!("info/grind.rs")).rotate_left(4);

/// The layout of the files [`Info::save`] writes, as a number that changes when the layout does.
pub fn schema() -> u64 {
    SCHEMA
}

const fn fnv(b: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = 0;
    while i < b.len() {
        h = (h ^ b[i] as u64).wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }
    h
}

/// A simp theorem in `simp.bin`.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct ThmRec {
    origin: u32,
    proof: u32,
    prio: u32,
    /// The scope, or `u32::MAX`.
    scope: u32,
    keys_start: u32,
    keys_len: u32,
    /// `INV | POST | PERM | RFL`.
    flags: u32,
    module: u32,
    /// The set's chain of theorems with its proof at its keys that it is in (an index of its `ChainRec`s), or
    /// [`NO_LINK`].
    chain: u32,
}

const INV: u32 = 1;
const POST: u32 = 2;
const PERM: u32 = 4;
const RFL: u32 = 8;
/// A [`DirEvent`] that erases its declaration in its direction (`eraseCore`) rather than adding it.
const ERASE: u32 = 16;

/// A simp set in `simp.bin`: its name and ranges of the file's arrays.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct SetRec {
    name: u32,
    thms: [u32; 2],
    pre: [u32; 2],
    post: [u32; 2],
    unfold: [u32; 2],
    unfold_thms: [u32; 2],
    chains: [u32; 2],
    origins: [u32; 2],
    events: [u32; 2],
}

/// An equation lemma registration of a definition in `simp.bin` (`toUnfoldThms`): a range of its names, and the
/// module that registered them.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct UnfoldThms {
    name: Name,
    start: u32,
    len: u32,
    module: u32,
}

/// A declaration a simp set unfolds in `simp.bin`: the namespace that scopes it (`u32::MAX` for none) and the
/// module that added it.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct UnfoldRec {
    name: Name,
    scope: u32,
    module: u32,
}

/// A chain of theorems in `simp.bin`: a range of the chain members array.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct ChainRec {
    start: u32,
    len: u32,
}

/// A theorem of a set in `simp.bin` by its declaration, for the lookup by declaration.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct OriginRec {
    origin: Name,
    thm: u32,
}

/// The [`DirEvent`]s of a declaration in `simp.bin`: a range of the events array.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct EventsRec {
    origin: Name,
    start: u32,
    len: u32,
}

/// A theorem of a simp set.
#[derive(Clone, Copy)]
pub struct SetThm {
    /// The declaration the theorem comes from (what `-x` erases).
    pub origin: Name,
    /// Whether the theorem is the declaration used right to left (`@[simp ←]`).
    pub inv: bool,
    /// The equation's proof: the declaration or an auxiliary lemma from preprocessing.
    pub proof: Name,
    pub prio: u32,
    pub perm: bool,
    pub rfl: bool,
    pub scope: Option<Name>,
    /// The module that added it.
    pub module: u32,
}

/// What an entry of Lean code's environment made of the module's simp sets: the sets and the big literals of their
/// keys before (by identity: the module's, which its own additions change in place) with the mapped sets, the entry's
/// simp set records, and the sets and big literals after.
struct SimpEntry {
    from: (crate::shared::Identity<FxHashMap<Name, crate::shared::Shared<SimpSet>>>,
        crate::shared::Identity<FxHashMap<num_bigint::BigUint, u32>>, crate::shared::Identity<SimpSets>,
        InfoNameSetIdentity, InfoNameSetIdentity),
    records: std::sync::Arc<[crate::record::Record]>,
    defeq_tags: std::sync::Arc<[(bool, Name)]>,
    to: (crate::shared::Shared<FxHashMap<Name, crate::shared::Shared<SimpSet>>>,
        crate::shared::Shared<FxHashMap<num_bigint::BigUint, u32>>,
        InfoNameSet, InfoNameSet),
}

/// The entries [`Info::simp_entries`] keeps, and whether an entry is applying its records.
#[derive(Default)]
struct SimpEntries {
    entering: bool,
    kept: Vec<SimpEntry>,
}

/// The entries [`Info::simp_entries`] keeps.
const SIMP_ENTRIES: usize = 16;

/// Saved simp-set and defeq-tag state for a lightweight calling-environment overlay.
pub(crate) struct SimpSaved {
    simp_data: crate::shared::Shared<FxHashMap<Name, crate::shared::Shared<SimpSet>>>,
    big_lits: crate::shared::Shared<FxHashMap<num_bigint::BigUint, u32>>,
    saved_simp: crate::shared::Shared<Vec<SavedSimpSet>>,
    defeq: InfoNameSet,
    backward_defeq: InfoNameSet,
}

/// The module's simp sets and defeq tag sets as an entry of Lean code's environment found them ([`Info::simp_identity`]).
pub(crate) struct SimpIdentity((crate::shared::Identity<FxHashMap<Name, crate::shared::Shared<SimpSet>>>,
    crate::shared::Identity<FxHashMap<num_bigint::BigUint, u32>>, crate::shared::Identity<SimpSets>,
    InfoNameSetIdentity, InfoNameSetIdentity));

/// A simp set read in place from `simp.bin`: the log a [`SimpSet`] keeps, written flat.
#[derive(Clone, Copy)]
pub struct FlatSet<'a> {
    thms: &'a [ThmRec],
    keys: &'a [KeyRec],
    pub pre: FlatTrie<'a>,
    pub post: FlatTrie<'a>,
    unfold: &'a [UnfoldRec],
    /// Sorted by name, a name's in load order.
    unfold_thms: &'a [UnfoldThms],
    unfold_names: &'a [Name],
    chains: &'a [ChainRec],
    chain_members: &'a [u32],
    /// Sorted by declaration, then theorem.
    origins: &'a [OriginRec],
    /// Sorted by declaration.
    events: &'a [EventsRec],
    dir_events: &'a [DirEvent],
}

impl<'a> FlatSet<'a> {
    pub(crate) fn len(&self) -> u32 {
        self.thms.len() as u32
    }
    pub(crate) fn thm(&self, i: u32) -> SetThm {
        let t = &self.thms[i as usize];
        SetThm {
            origin: Name(t.origin),
            inv: t.flags & INV != 0,
            proof: Name(t.proof),
            prio: t.prio,
            perm: t.flags & PERM != 0,
            rfl: t.flags & RFL != 0,
            scope: (t.scope != u32::MAX).then_some(Name(t.scope)),
            module: t.module,
        }
    }
    /// The chain theorem `i` is in, by theorem index in load order.
    fn chain(&self, i: u32) -> Option<&'a [u32]> {
        let c = self.thms[i as usize].chain;
        (c != NO_LINK).then(|| {
            let r = self.chains[c as usize];
            &self.chain_members[r.start as usize..(r.start + r.len) as usize]
        })
    }
    /// The theorem with `proof` in the pre or post tree at the leaf of `keys`.
    fn find(&self, post: bool, keys: &[Key], proof: Name) -> Option<u32> {
        let trie = if post { self.post } else { self.pre };
        let leaf = trie_leaf(&trie, keys)?;
        trie.vals(leaf).iter().copied().find(|&i| self.thms[i as usize].proof == proof.0)
    }
    /// The theorems of declaration `origin`, in load order.
    fn records_of(self, origin: Name) -> impl Iterator<Item = u32> + 'a {
        let o = self.origins;
        let start = o.partition_point(|r| r.origin < origin);
        o[start..].iter().take_while(move |r| r.origin == origin).map(|r| r.thm)
    }
    fn events_of(&self, origin: Name) -> Option<&'a [DirEvent]> {
        let i = self.events.binary_search_by_key(&origin, |e| e.origin).ok()?;
        let e = self.events[i];
        Some(&self.dir_events[e.start as usize..(e.start + e.len) as usize])
    }
    /// The discrimination tree path of theorem `i`'s left side.
    fn keys(&self, i: u32) -> Vec<Key> {
        let t = &self.thms[i as usize];
        self.keys[t.keys_start as usize..(t.keys_start + t.keys_len) as usize].iter().map(|&k| Key::of_rec(k)).collect()
    }
    /// The equation lemma registrations of definition `c`, in load order.
    fn unfold_thms(self, c: Name) -> impl DoubleEndedIterator<Item = (&'a [Name], u32)> + 'a {
        let (u, names) = (self.unfold_thms, self.unfold_names);
        let start = u.partition_point(|x| x.name < c);
        let end = start + u[start..].partition_point(|x| x.name == c);
        u[start..end].iter().map(move |x| (&names[x.start as usize..(x.start + x.len) as usize], x.module))
    }
}

/// The node at the end of path `keys` in `trie`.
fn trie_leaf(trie: &impl TrieRead, keys: &[Key]) -> Option<u32> {
    let mut node = 0;
    for &key in keys {
        node = (if key == Key::Star { trie.star(node) } else { trie.child(node, key) })?;
    }
    Some(node)
}

/// A simp set as a declaration sees it: the mapped set's records and those the run added, resolved against the
/// modules the declaration sees (`sees`), as Lean folds `addSimpEntry` over them. Theorem indices run on from the
/// mapped set's into the added ones.
#[derive(Clone, Copy)]
pub struct SimpSetView<'a> {
    flat: Option<FlatSet<'a>>,
    added: Option<&'a SimpSet>,
    sees: &'a dyn SeesEntry,
}

impl<'a> SimpSetView<'a> {
    /// The index of the first added theorem: the added trees' indices are numbered from it.
    pub fn added_from(&self) -> u32 {
        self.flat.map_or(0, |f| f.len())
    }
    /// Theorem record `i` as it was added.
    pub fn thm(&self, i: u32) -> SetThm {
        let n = self.added_from();
        if i < n {
            return self.flat.expect("a mapped theorem").thm(i);
        }
        let t = &self.added.expect("an added theorem").thms[(i - n) as usize].thm;
        SetThm { origin: t.origin, inv: t.inv, proof: t.proof, prio: t.prio, perm: t.perm, rfl: t.rfl, scope: t.scope, module: t.module }
    }
    fn visible(&self, i: u32) -> bool {
        let t = self.thm(i);
        self.sees.sees_entry(t.module, t.origin)
    }
    /// The chain of theorems with the same proof at the same keys theorem `i` is in, by index in load order.
    fn chain(&self, i: u32) -> Option<&'a [u32]> {
        let n = self.added_from();
        if i < n {
            if let Some(a) = self.added
                && !a.flat_chains.is_empty()
                && let Some(&c) = a.flat_chains.get(&i)
            {
                return Some(a.chains[c as usize].as_slice());
            }
            return self.flat.expect("a mapped theorem").chain(i);
        }
        let a = self.added.expect("an added theorem");
        let c = a.thms[(i - n) as usize].chain;
        (c != NO_LINK).then(|| a.chains[c as usize].as_slice())
    }
    /// The first visible insertion of a proof at this leaf holds the last visible entry's contents.
    /// `rank` gives visible entries their import order and excludes inactive scopes.
    pub fn matched(&self, i: u32, rank: impl Fn(SetThm) -> Option<u32>) -> Option<(u32, SetThm, u32)> {
        let first = self.thm(i);
        if !self.sees.sees_entry(first.module, first.origin) {
            return None;
        }
        let first_rank = rank(first)?;
        let first_order = (first_rank, i);
        let (mut last_order, mut last_theorem) = (first_order, first);
        for &j in self.chain(i).unwrap_or_default() {
            if j == i {
                continue;
            }
            let theorem = self.thm(j);
            if !self.sees.sees_entry(theorem.module, theorem.origin) {
                continue;
            }
            if let Some(r) = rank(theorem) {
                let order = (r, j);
                if order < first_order {
                    return None;
                }
                if order > last_order {
                    last_order = order;
                    last_theorem = theorem;
                }
            }
        }
        Some((last_order.1, last_theorem, first_rank))
    }
    /// The add and erase events of declaration `origin`, if it has some (added in both directions or erased).
    fn events_of(&self, origin: Name) -> Option<&'a [DirEvent]> {
        if let Some(a) = self.added
            && !a.events.is_empty()
            && let Some(ev) = a.events.get(&origin)
        {
            return Some(ev.as_slice());
        }
        self.flat.and_then(|f| f.events_of(origin))
    }
    /// The theorem records of declaration `origin`, in no particular order.
    fn records_of(self, origin: Name) -> impl Iterator<Item = u32> + 'a {
        let n = self.added_from();
        let flat = self.flat.into_iter().flat_map(move |f| f.records_of(origin));
        let added = self.added.into_iter().flat_map(move |a| {
            let mut j = a.last_of.get(&origin).map_or(NO_LINK, |l| l.0);
            std::iter::from_fn(move || {
                (j != NO_LINK).then(|| {
                    let i = j;
                    j = a.thms[i as usize].prev;
                    n + i
                })
            })
        });
        flat.chain(added)
    }
    /// Lean's `isLemma` where `scope` holds: whether `lemmaNames` holds declaration `origin` in direction `inv`.
    pub fn has_lemma(&self, origin: Name, inv: bool, scope: &SimpScope) -> bool {
        match self.events_of(origin) {
            Some(ev) => self.fold(ev, origin, scope) & (1 << inv as u8) != 0,
            None => self.records_of(origin).any(|i| {
                let t = self.thm(i);
                t.inv == inv && self.visible(i) && t.scope.is_none_or(|ns| (scope.active)(ns))
            }),
        }
    }
    /// Whether `erased` holds declaration `origin` in direction `inv` where `scope` holds.
    pub fn erased(&self, origin: Name, inv: bool, scope: &SimpScope) -> bool {
        self.events_of(origin).is_some_and(|ev| self.fold(ev, origin, scope) & (4 << inv as u8) != 0)
    }
    /// [`fold_events`] of declaration `origin`'s events, an add taking the scope of its theorem records (same module
    /// and direction; global when any of them is).
    fn fold(&self, events: &[DirEvent], origin: Name, scope: &SimpScope) -> u8 {
        let scope_of = |e: &DirEvent| {
            let inv = e.flags & INV != 0;
            let mut scopes = self.records_of(origin).map(|i| self.thm(i)).filter(|t| t.module == e.module && t.inv == inv).map(|t| t.scope);
            let first = scopes.next().flatten()?;
            scopes.all(|s| s.is_some()).then_some(first)
        };
        fold_events(events, origin, self.sees, &scope_of, scope)
    }
    /// The declarations and directions erasures of the run erased (`attribute [-simp]`, which only the module that
    /// makes it sees).
    pub fn erasures(self) -> impl Iterator<Item = (Name, bool)> + 'a {
        let sees = self.sees;
        let events = self.added.into_iter().filter(|a| a.erase_events > 0).flat_map(|a| a.events.iter());
        events.flat_map(move |(&o, ev)| {
            ev.iter().filter(move |e| e.flags & ERASE != 0 && sees.sees_entry(e.module, o)).map(move |e| (o, e.flags & INV != 0))
        })
    }

    /// The discrimination tree path of theorem `i`'s left side.
    pub fn keys(&self, i: u32) -> Vec<crate::meta::discr::Key> {
        let n = self.added_from();
        if i < n {
            return self.flat.expect("a mapped theorem").keys(i);
        }
        self.added.expect("an added theorem").thms[(i - n) as usize].thm.keys.clone()
    }
    /// The mapped set's tree of pre or post theorems.
    pub fn trie(&self, post: bool) -> Option<crate::meta::discr::FlatTrie<'a>> {
        self.flat.map(|f| if post { f.post } else { f.pre })
    }
    /// The tree of the theorems the run added, its values their indices among them: [`SimpSetView::thm`] numbers them
    /// from [`SimpSetView::added_from`] on.
    pub fn added_trie(&self, post: bool) -> Option<&'a crate::meta::discr::Trie> {
        self.added.map(|s| if post { &s.post } else { &s.pre })
    }
    /// Lean's `toUnfold`: the declarations the set unfolds, with the namespace that scopes them, those a later visible
    /// erasure erased left out. A declaration added more than once may come more than once.
    pub fn unfold(self) -> impl Iterator<Item = (Name, Option<Name>)> + 'a {
        let sees = self.sees;
        let added = self.added.map(|a| &a.unfold);
        // Erasures are the run's own and rare: the positions among the added entries of the visible ones.
        let erasures: Vec<(usize, Name)> = match self.added {
            Some(a) if a.erase_events > 0 => a.unfold.iter().enumerate().filter(|(_, u)| u.erase && sees.sees_entry(u.module, u.name)).map(|(p, u)| (p, u.name)).collect(),
            _ => Vec::new(),
        };
        let erased_after = move |p: Option<usize>, n: Name| erasures.iter().any(|&(q, m)| m == n && p.is_none_or(|p| q > p));
        let flat = self.flat.into_iter().flat_map(|f| f.unfold.iter()).map(|u| (None, u.name, (u.scope != u32::MAX).then_some(Name(u.scope)), u.module));
        let added = added.into_iter().flatten().enumerate().filter(|(_, u)| !u.erase).map(|(p, u)| (Some(p), u.name, u.scope, u.module));
        flat.chain(added).filter(move |&(p, n, _, m)| sees.sees_entry(m, n) && !erased_after(p, n)).map(|(_, n, s, _)| (n, s))
    }
    /// Lean's `isDeclToUnfold`, the namespaces that scope a declaration aside.
    pub fn unfolds(&self, decl: Name) -> bool {
        self.unfold().any(|(n, _)| n == decl)
    }
    /// Lean's `toUnfoldThms` of definition `c`: the equation lemmas its last visible registration gives.
    pub fn unfold_thms(&self, c: Name) -> Option<&'a [Name]> {
        let sees = self.sees;
        let added = self.added.and_then(|a| a.unfold_thms.get(&c)).and_then(|rs| rs.iter().rev().find(|r| sees.sees_entry(r.1, c)));
        if let Some((ns, _)) = added {
            return Some(ns.as_slice());
        }
        self.flat.and_then(|f| f.unfold_thms(c).rev().find(|r| sees.sees_entry(r.1, c))).map(|r| r.0)
    }
    /// Lean's `SimpTheorems.erase` of declaration `decl` (`attribute [-simp] decl`): the declarations and directions
    /// `eraseCore` erases, its own or failing those its converse's, with the equation lemmas of a definition; none if
    /// there is nothing to erase.
    pub fn erase_origins(&self, decl: Name, scope: &SimpScope) -> Option<Vec<(Name, bool)>> {
        let o = if self.has_lemma(decl, false, scope) || self.unfolds(decl) || self.unfold_thms(decl).is_some() {
            (decl, false)
        } else if self.has_lemma(decl, true, scope) {
            (decl, true)
        } else {
            return None;
        };
        let mut out = Vec::new();
        self.erase_core_origins(o, &mut out);
        Some(out)
    }
    /// `eraseCore`'s recursion through `toUnfoldThms`, each declaration once.
    fn erase_core_origins(&self, o: (Name, bool), out: &mut Vec<(Name, bool)>) {
        if out.contains(&o) {
            return;
        }
        out.push(o);
        for &t in self.unfold_thms(o.0).into_iter().flatten() {
            self.erase_core_origins((t, false), out);
        }
    }
}

/// The simp sets by name, mapped from `simp.bin` (or a zygote restaged file). Owns its `Mmap` so restaging
/// unmaps superseded files cleanly.
#[derive(Clone, Default)]
pub struct SimpSets {
    sets: FxHashMap<Name, SetRec>,
    ranges: [(usize, usize); 14],
    backing: Option<std::sync::Arc<memmap2::Mmap>>,
    stamp: u64,
}

impl SimpSets {
    #[inline]
    pub fn get<'a>(&'a self, n: &Name) -> Option<FlatSet<'a>> {
        let r = self.sets.get(n)?;
        let data: &'a [u8] = self.backing.as_deref()?;
        let slice = |i: usize| -> &'a [u8] {
            let (off, len) = self.ranges[i];
            &data[off..off + len]
        };
        let thms: &'a [ThmRec] = bytemuck::cast_slice(slice(0));
        let keys: &'a [KeyRec] = bytemuck::cast_slice(slice(1));
        let nodes: &'a [FlatNode] = bytemuck::cast_slice(slice(2));
        let vals: &'a [u32] = bytemuck::cast_slice(slice(3));
        let kids = bytemuck::cast_slice(slice(4));
        let table: &'a [u32] = bytemuck::cast_slice(slice(5));
        let unfold: &'a [UnfoldRec] = bytemuck::cast_slice(slice(6));
        let unfold_thms: &'a [UnfoldThms] = bytemuck::cast_slice(slice(7));
        let unfold_names: &'a [Name] = bytemuck::cast_slice(slice(8));
        let chains: &'a [ChainRec] = bytemuck::cast_slice(slice(9));
        let chain_members: &'a [u32] = bytemuck::cast_slice(slice(10));
        let origins: &'a [OriginRec] = bytemuck::cast_slice(slice(11));
        let events: &'a [EventsRec] = bytemuck::cast_slice(slice(12));
        let dir_events: &'a [DirEvent] = bytemuck::cast_slice(slice(13));
        let range = |x: [u32; 2]| x[0] as usize..(x[0] + x[1]) as usize;
        let trie = |x: [u32; 2]| FlatTrie { nodes: &nodes[range(x)], vals, kids, table };
        Some(FlatSet {
            thms: &thms[range(r.thms)],
            keys,
            pre: trie(r.pre),
            post: trie(r.post),
            unfold: &unfold[range(r.unfold)],
            unfold_thms: &unfold_thms[range(r.unfold_thms)],
            unfold_names,
            chains: &chains[range(r.chains)],
            chain_members,
            origins: &origins[range(r.origins)],
            events: &events[range(r.events)],
            dir_events,
        })
    }
    /// Write `base` merged with `sets` to `path`, after `stamp` and [`SCHEMA`]: a header, a directory of the arrays
    /// below as byte ranges, then the arrays. Streams each array directly into the output file so restaging leaves
    /// no full-file heap transient. The sets carry no local erasures (not exported).
    fn save_merged(base: Option<&SimpSets>, sets: &FxHashMap<Name, crate::shared::Shared<SimpSet>>, path: &std::path::Path, stamp: u64) -> std::io::Result<()> {
        use std::io::{Seek, SeekFrom, Write};

        fn for_each_merged_chain<'a>(
            flat: Option<FlatSet<'a>>,
            added: Option<&'a SimpSet>,
            mut f: impl FnMut(&[u32]) -> std::io::Result<()>,
        ) -> std::io::Result<()> {
            if let Some(fl) = flat {
                for r in fl.chains {
                    let members = &fl.chain_members[r.start as usize..(r.start + r.len) as usize];
                    let extended = added.is_some_and(|s| members.first().is_some_and(|m| s.flat_chains.contains_key(m)));
                    if !extended {
                        f(members)?;
                    }
                }
            }
            if let Some(s) = added {
                for c in &s.chains {
                    f(c)?;
                }
            }
            Ok(())
        }

        fn for_each_merged_unfold_thms<'a>(
            flat: Option<FlatSet<'a>>,
            added: Option<&'a SimpSet>,
            added_ut: &mut Vec<(Name, &'a [(Vec<Name>, u32)])>,
            mut f: impl FnMut(Name, &[Name], u32) -> std::io::Result<()>,
        ) -> std::io::Result<()> {
            added_ut.clear();
            if let Some(s) = added {
                added_ut.extend(s.unfold_thms.iter().map(|(&n, regs)| (n, regs.as_slice())));
                added_ut.sort_unstable_by_key(|(n, _)| *n);
            }
            let f_ut = flat.map_or(&[][..], |fl| fl.unfold_thms);
            let f_names = flat.map_or(&[][..], |fl| fl.unfold_names);
            let (mut fi, mut ai) = (0usize, 0usize);
            while fi < f_ut.len() || ai < added_ut.len() {
                if fi < f_ut.len() && (ai == added_ut.len() || f_ut[fi].name <= added_ut[ai].0) {
                    let n = f_ut[fi].name;
                    while fi < f_ut.len() && f_ut[fi].name == n {
                        let x = &f_ut[fi];
                        f(n, &f_names[x.start as usize..(x.start + x.len) as usize], x.module)?;
                        fi += 1;
                    }
                    if ai < added_ut.len() && added_ut[ai].0 == n {
                        for (ns, module) in added_ut[ai].1 {
                            f(n, ns, *module)?;
                        }
                        ai += 1;
                    }
                } else {
                    let (n, regs) = added_ut[ai];
                    for (ns, module) in regs {
                        f(n, ns, *module)?;
                    }
                    ai += 1;
                }
            }
            Ok(())
        }

        fn for_each_merged_events<'a>(
            flat: Option<FlatSet<'a>>,
            added: Option<&'a SimpSet>,
            added_ev: &mut Vec<(Name, &'a [DirEvent])>,
            mut f: impl FnMut(Name, &[DirEvent]) -> std::io::Result<()>,
        ) -> std::io::Result<()> {
            added_ev.clear();
            if let Some(s) = added {
                added_ev.extend(s.events.iter().map(|(&origin, es)| (origin, es.as_slice())));
                added_ev.sort_unstable_by_key(|(n, _)| *n);
            }
            let f_ev = flat.map_or(&[][..], |fl| fl.events);
            let f_dir = flat.map_or(&[][..], |fl| fl.dir_events);
            let (mut fi, mut ai) = (0usize, 0usize);
            while fi < f_ev.len() || ai < added_ev.len() {
                if fi < f_ev.len() && ai < added_ev.len() {
                    match f_ev[fi].origin.cmp(&added_ev[ai].0) {
                        std::cmp::Ordering::Less => {
                            let e = &f_ev[fi];
                            f(e.origin, &f_dir[e.start as usize..(e.start + e.len) as usize])?;
                            fi += 1;
                        }
                        std::cmp::Ordering::Equal => {
                            let (origin, es) = added_ev[ai];
                            f(origin, es)?;
                            fi += 1;
                            ai += 1;
                        }
                        std::cmp::Ordering::Greater => {
                            let (origin, es) = added_ev[ai];
                            f(origin, es)?;
                            ai += 1;
                        }
                    }
                } else if fi < f_ev.len() {
                    let e = &f_ev[fi];
                    f(e.origin, &f_dir[e.start as usize..(e.start + e.len) as usize])?;
                    fi += 1;
                } else {
                    let (origin, es) = added_ev[ai];
                    f(origin, es)?;
                    ai += 1;
                }
            }
            Ok(())
        }

        let mut all_names: Vec<Name> = sets.keys().copied().collect();
        if let Some(b) = base {
            for &name in b.sets.keys() {
                if !sets.contains_key(&name) { all_names.push(name); }
            }
        }
        all_names.sort_unstable();
        for &name in &all_names {
            let flat = base.and_then(|b| b.get(&name));
            let added = sets.get(&name).map(|s| &**s);
            if let Some(s) = added {
                assert!(s.erase_events == 0, "a simp set saved with erasures");
                if flat.is_none() {
                    assert!(s.flat_chains.is_empty(), "flat_chains without a mapped base");
                }
            }
        }

        let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| std::path::Path::new("."));
        crate::env::replace_with(path, |file| {
            let mut w = std::io::BufWriter::with_capacity(1 << 16, file);
            let mut header = [0u8; 16 + 8 * 15];
            header[..8].copy_from_slice(&stamp.to_le_bytes());
            header[8..16].copy_from_slice(&SCHEMA.to_le_bytes());
            w.write_all(&header)?;

            let mut recs: Vec<SetRec> = all_names.iter().map(|&name| SetRec {
                name: name.0,
                thms: [0, 0],
                pre: [0, 0],
                post: [0, 0],
                unfold: [0, 0],
                unfold_thms: [0, 0],
                chains: [0, 0],
                origins: [0, 0],
                events: [0, 0],
            }).collect();

            let mut ranges = [(0u32, 0u32); 15];
            let mut at = u32::try_from(header.len()).expect("simp header fits in u32");

            // Array 0: recs (placeholder written now, patched alongside the header at the end).
            let recs_bytes = u32::try_from(recs.len() * std::mem::size_of::<SetRec>()).expect("simp recs fit in u32");
            w.write_all(bytemuck::cast_slice(&recs))?;
            ranges[0] = (at, recs_bytes);
            at = at.checked_add(recs_bytes).expect("simp file offset fits in u32");

            // Array 1: thms.
            let mut thms_count = 0u32;
            let mut keys_cursor = 0u32;
            let mut flat_chain_map: Vec<u32> = Vec::new();
            for (si, &name) in all_names.iter().enumerate() {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                flat_chain_map.clear();
                let mut added_chain_base = 0u32;
                if let Some(f) = flat {
                    flat_chain_map.resize(f.chains.len(), NO_LINK);
                    for (ci, r) in f.chains.iter().enumerate() {
                        let members = &f.chain_members[r.start as usize..(r.start + r.len) as usize];
                        let extended = added.is_some_and(|s| members.first().is_some_and(|m| s.flat_chains.contains_key(m)));
                        if !extended {
                            flat_chain_map[ci] = added_chain_base;
                            added_chain_base += 1;
                        }
                    }
                }
                let thms_start = thms_count;
                if let Some(f) = flat {
                    for (i, t) in f.thms.iter().enumerate() {
                        let keys_start = keys_cursor;
                        keys_cursor = keys_cursor.checked_add(t.keys_len).expect("simp keys fit in u32");
                        let chain = if let Some(&c) = added.and_then(|s| s.flat_chains.get(&(i as u32))) {
                            added_chain_base + c
                        } else if t.chain != NO_LINK {
                            flat_chain_map[t.chain as usize]
                        } else {
                            NO_LINK
                        };
                        let rec = ThmRec { keys_start, chain, ..*t };
                        w.write_all(bytemuck::bytes_of(&rec))?;
                        thms_count = thms_count.checked_add(1).expect("simp thms fit in u32");
                    }
                }
                if let Some(s) = added {
                    for slot in &s.thms {
                        let t = &slot.thm;
                        let flags = (t.inv as u32 * INV) | (t.post as u32 * POST) | (t.perm as u32 * PERM) | (t.rfl as u32 * RFL);
                        let scope = t.scope.map_or(u32::MAX, |n| n.0);
                        let (keys_start, keys_len) = (keys_cursor, t.keys.len() as u32);
                        keys_cursor = keys_cursor.checked_add(keys_len).expect("simp keys fit in u32");
                        let chain = if slot.chain != NO_LINK { added_chain_base + slot.chain } else { NO_LINK };
                        let rec = ThmRec { origin: t.origin.0, proof: t.proof.0, prio: t.prio, scope, keys_start, keys_len, flags, module: t.module, chain };
                        w.write_all(bytemuck::bytes_of(&rec))?;
                        thms_count = thms_count.checked_add(1).expect("simp thms fit in u32");
                    }
                }
                recs[si].thms = [thms_start, thms_count - thms_start];
            }
            drop(flat_chain_map);
            let thms_bytes = u32::try_from(thms_count as usize * std::mem::size_of::<ThmRec>()).expect("simp thms bytes fit in u32");
            ranges[1] = (at, thms_bytes);
            at = at.checked_add(thms_bytes).expect("simp file offset fits in u32");

            // Array 2: keys.
            let mut keys_count = 0u32;
            for &name in &all_names {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                if let Some(f) = flat {
                    for t in f.thms {
                        let ks = &f.keys[t.keys_start as usize..(t.keys_start + t.keys_len) as usize];
                        w.write_all(bytemuck::cast_slice(ks))?;
                        keys_count = keys_count.checked_add(ks.len() as u32).expect("simp keys fit in u32");
                    }
                }
                if let Some(s) = added {
                    for slot in &s.thms {
                        for k in &slot.thm.keys {
                            let kr = k.rec();
                            w.write_all(bytemuck::bytes_of(&kr))?;
                        }
                        keys_count = keys_count.checked_add(slot.thm.keys.len() as u32).expect("simp keys fit in u32");
                    }
                }
            }
            debug_assert_eq!(keys_count, keys_cursor);
            let keys_bytes = u32::try_from(keys_count as usize * std::mem::size_of::<KeyRec>()).expect("simp keys bytes fit in u32");
            ranges[2] = (at, keys_bytes);
            at = at.checked_add(keys_bytes).expect("simp file offset fits in u32");

            // Arrays 3..7: trie nodes, vals, kids, table.
            let mut trie_stream = FlatStream::new(parent, at)?;
            let mut trie_scratch = FlattenScratch::default();
            for (si, &name) in all_names.iter().enumerate() {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                let flat_len = flat.map_or(0, |f| f.len());
                let (p0, p1) = flatten_merged_stream(flat.map(|f| f.pre), added.map(|s| &s.pre), flat_len, &mut w, &mut trie_stream, &mut trie_scratch)?;
                let (q0, q1) = flatten_merged_stream(flat.map(|f| f.post), added.map(|s| &s.post), flat_len, &mut w, &mut trie_stream, &mut trie_scratch)?;
                recs[si].pre = [p0, p1];
                recs[si].post = [q0, q1];
            }
            drop(trie_scratch);
            let trie_ranges = trie_stream.finish_into(&mut w)?;
            ranges[3] = trie_ranges[0];
            ranges[4] = trie_ranges[1];
            ranges[5] = trie_ranges[2];
            ranges[6] = trie_ranges[3];
            at = trie_ranges[3].0.checked_add(trie_ranges[3].1).expect("simp file offset fits in u32");

            // Array 7: unfold.
            let mut unfold_count = 0u32;
            for (si, &name) in all_names.iter().enumerate() {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                let unfold_start = unfold_count;
                if let Some(f) = flat {
                    w.write_all(bytemuck::cast_slice(f.unfold))?;
                    unfold_count = unfold_count.checked_add(f.unfold.len() as u32).expect("simp unfold fits in u32");
                }
                if let Some(s) = added {
                    for u in &s.unfold {
                        let rec = UnfoldRec { name: u.name, scope: u.scope.map_or(u32::MAX, |s| s.0), module: u.module };
                        w.write_all(bytemuck::bytes_of(&rec))?;
                        unfold_count = unfold_count.checked_add(1).expect("simp unfold fits in u32");
                    }
                }
                recs[si].unfold = [unfold_start, unfold_count - unfold_start];
            }
            let unfold_bytes = u32::try_from(unfold_count as usize * std::mem::size_of::<UnfoldRec>()).expect("simp unfold bytes fit in u32");
            ranges[7] = (at, unfold_bytes);
            at = at.checked_add(unfold_bytes).expect("simp file offset fits in u32");

            // Array 8: unfold_thms, and Array 9: unfold_names.
            let mut ut_scratch = Vec::new();
            let mut ut_count = 0u32;
            let mut ut_names_cursor = 0u32;
            for (si, &name) in all_names.iter().enumerate() {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                let ut_start = ut_count;
                for_each_merged_unfold_thms(flat, added, &mut ut_scratch, |n, ns, module| {
                    let rec = UnfoldThms { name: n, start: ut_names_cursor, len: ns.len() as u32, module };
                    w.write_all(bytemuck::bytes_of(&rec))?;
                    ut_names_cursor = ut_names_cursor.checked_add(ns.len() as u32).expect("simp unfold_names fit in u32");
                    ut_count = ut_count.checked_add(1).expect("simp unfold_thms fit in u32");
                    Ok(())
                })?;
                recs[si].unfold_thms = [ut_start, ut_count - ut_start];
            }
            let ut_bytes = u32::try_from(ut_count as usize * std::mem::size_of::<UnfoldThms>()).expect("simp unfold_thms bytes fit in u32");
            ranges[8] = (at, ut_bytes);
            at = at.checked_add(ut_bytes).expect("simp file offset fits in u32");

            let mut ut_names_count = 0u32;
            for &name in &all_names {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                for_each_merged_unfold_thms(flat, added, &mut ut_scratch, |_n, ns, _module| {
                    w.write_all(bytemuck::cast_slice(ns))?;
                    ut_names_count = ut_names_count.checked_add(ns.len() as u32).expect("simp unfold_names fit in u32");
                    Ok(())
                })?;
            }
            drop(ut_scratch);
            debug_assert_eq!(ut_names_count, ut_names_cursor);
            let ut_names_bytes = u32::try_from(ut_names_count as usize * std::mem::size_of::<Name>()).expect("simp unfold_names bytes fit in u32");
            ranges[9] = (at, ut_names_bytes);
            at = at.checked_add(ut_names_bytes).expect("simp file offset fits in u32");

            // Array 10: chains, and Array 11: chain_members.
            let mut chains_count = 0u32;
            let mut chain_members_cursor = 0u32;
            for (si, &name) in all_names.iter().enumerate() {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                let chains_start = chains_count;
                for_each_merged_chain(flat, added, |members| {
                    let rec = ChainRec { start: chain_members_cursor, len: members.len() as u32 };
                    w.write_all(bytemuck::bytes_of(&rec))?;
                    chain_members_cursor = chain_members_cursor.checked_add(members.len() as u32).expect("simp chain_members fit in u32");
                    chains_count = chains_count.checked_add(1).expect("simp chains fit in u32");
                    Ok(())
                })?;
                recs[si].chains = [chains_start, chains_count - chains_start];
            }
            let chains_bytes = u32::try_from(chains_count as usize * std::mem::size_of::<ChainRec>()).expect("simp chains bytes fit in u32");
            ranges[10] = (at, chains_bytes);
            at = at.checked_add(chains_bytes).expect("simp file offset fits in u32");

            let mut chain_members_count = 0u32;
            for &name in &all_names {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                for_each_merged_chain(flat, added, |members| {
                    w.write_all(bytemuck::cast_slice(members))?;
                    chain_members_count = chain_members_count.checked_add(members.len() as u32).expect("simp chain_members fit in u32");
                    Ok(())
                })?;
            }
            debug_assert_eq!(chain_members_count, chain_members_cursor);
            let chain_members_bytes = u32::try_from(chain_members_count as usize * std::mem::size_of::<u32>()).expect("simp chain_members bytes fit in u32");
            ranges[11] = (at, chain_members_bytes);
            at = at.checked_add(chain_members_bytes).expect("simp file offset fits in u32");

            // Array 12: origins (merge pre-sorted `flat.origins` with sorted `added` origins).
            let mut origins_count = 0u32;
            let mut added_origins: Vec<OriginRec> = Vec::new();
            for (si, &name) in all_names.iter().enumerate() {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                let flat_len = flat.map_or(0, |f| f.len());
                let origins_start = origins_count;
                added_origins.clear();
                if let Some(s) = added {
                    added_origins.extend(s.thms.iter().enumerate().map(|(j, slot)| OriginRec { origin: slot.thm.origin, thm: flat_len + j as u32 }));
                    added_origins.sort_unstable_by_key(|r| (r.origin, r.thm));
                }
                let f_origins = flat.map_or(&[][..], |f| f.origins);
                let (mut fi, mut ai) = (0usize, 0usize);
                while fi < f_origins.len() && ai < added_origins.len() {
                    let fr = f_origins[fi];
                    let ar = added_origins[ai];
                    if (fr.origin, fr.thm) <= (ar.origin, ar.thm) {
                        w.write_all(bytemuck::bytes_of(&fr))?;
                        fi += 1;
                    } else {
                        w.write_all(bytemuck::bytes_of(&ar))?;
                        ai += 1;
                    }
                    origins_count = origins_count.checked_add(1).expect("simp origins fit in u32");
                }
                if fi < f_origins.len() {
                    let rem = &f_origins[fi..];
                    w.write_all(bytemuck::cast_slice(rem))?;
                    origins_count = origins_count.checked_add(rem.len() as u32).expect("simp origins fit in u32");
                }
                if ai < added_origins.len() {
                    let rem = &added_origins[ai..];
                    w.write_all(bytemuck::cast_slice(rem))?;
                    origins_count = origins_count.checked_add(rem.len() as u32).expect("simp origins fit in u32");
                }
                debug_assert_eq!(origins_count - origins_start, recs[si].thms[1]);
                recs[si].origins = [origins_start, origins_count - origins_start];
            }
            drop(added_origins);
            let origins_bytes = u32::try_from(origins_count as usize * std::mem::size_of::<OriginRec>()).expect("simp origins bytes fit in u32");
            ranges[12] = (at, origins_bytes);
            at = at.checked_add(origins_bytes).expect("simp file offset fits in u32");

            // Array 13: events, and Array 14: dir_events.
            let mut ev_scratch = Vec::new();
            let mut events_count = 0u32;
            let mut dir_events_cursor = 0u32;
            for (si, &name) in all_names.iter().enumerate() {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                let events_start = events_count;
                for_each_merged_events(flat, added, &mut ev_scratch, |origin, es| {
                    let rec = EventsRec { origin, start: dir_events_cursor, len: es.len() as u32 };
                    w.write_all(bytemuck::bytes_of(&rec))?;
                    dir_events_cursor = dir_events_cursor.checked_add(es.len() as u32).expect("simp dir_events fit in u32");
                    events_count = events_count.checked_add(1).expect("simp events fit in u32");
                    Ok(())
                })?;
                recs[si].events = [events_start, events_count - events_start];
            }
            let events_bytes = u32::try_from(events_count as usize * std::mem::size_of::<EventsRec>()).expect("simp events bytes fit in u32");
            ranges[13] = (at, events_bytes);
            at = at.checked_add(events_bytes).expect("simp file offset fits in u32");

            let mut dir_events_count = 0u32;
            for &name in &all_names {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                for_each_merged_events(flat, added, &mut ev_scratch, |_origin, es| {
                    w.write_all(bytemuck::cast_slice(es))?;
                    dir_events_count = dir_events_count.checked_add(es.len() as u32).expect("simp dir_events fit in u32");
                    Ok(())
                })?;
            }
            drop(ev_scratch);
            debug_assert_eq!(dir_events_count, dir_events_cursor);
            let dir_events_bytes = u32::try_from(dir_events_count as usize * std::mem::size_of::<DirEvent>()).expect("simp dir_events bytes fit in u32");
            ranges[14] = (at, dir_events_bytes);

            for (i, (off, len)) in ranges.into_iter().enumerate() {
                header[16 + 8 * i..20 + 8 * i].copy_from_slice(&off.to_le_bytes());
                header[20 + 8 * i..24 + 8 * i].copy_from_slice(&len.to_le_bytes());
            }
            w.flush()?;
            w.get_mut().seek(SeekFrom::Start(0))?;
            w.write_all(&header)?;
            w.write_all(bytemuck::cast_slice(&recs))?;
            w.flush()
        })
    }
    fn save(sets: &FxHashMap<Name, crate::shared::Shared<SimpSet>>, path: &std::path::Path, stamp: u64) -> std::io::Result<()> {
        Self::save_merged(None, sets, path, stamp)
    }
    /// The sets `save` wrote to `path`, for the snapshot with `stamp`, mapped.
    fn try_map(path: &std::path::Path, stamp: u64, validate_contents: bool) -> Result<SimpSets, String> {
        let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mmap = crate::artifact::map_immutable(&file).map_err(|e| format!("{}: {e}", path.display()))?;
        mmap.advise(memmap2::Advice::Random).map_err(|e| format!("{}: {e}", path.display()))?;
        let mmap = std::sync::Arc::new(mmap);
        let data: &[u8] = &mmap;
        if data.len() < 16 + 15 * 8 {
            return Err(format!("{}: truncated simp.bin header", path.display()));
        }
        let word = |i: usize| u64::from_le_bytes(data[8 * i..8 * i + 8].try_into().unwrap());
        if word(0) != stamp {
            return Err(format!("{} was built against another name table; rebuild the snapshot with build-env", path.display()));
        }
        if word(1) != SCHEMA {
            return Err(format!("{} was written by an elaborator with other data types; rebuild it with build-meta", path.display()));
        }
        let array_range = |i: usize| -> Result<(usize, usize), String> {
            let off = u32::from_le_bytes(data[16 + 8 * i..16 + 8 * i + 4].try_into().unwrap()) as usize;
            let len = u32::from_le_bytes(data[16 + 8 * i + 4..16 + 8 * i + 8].try_into().unwrap()) as usize;
            let end = off.checked_add(len).ok_or_else(|| format!("{}: section {i} overflow", path.display()))?;
            if end > data.len() {
                return Err(format!("{}: section {i} out of bounds", path.display()));
            }
            Ok((off, len))
        };
        let (recs_off, recs_len) = array_range(0)?;
        let recs: &[SetRec] = bytemuck::try_cast_slice(&data[recs_off..recs_off + recs_len])
            .map_err(|e| format!("{}: bad SetRec slice: {e}", path.display()))?;
        let mut ranges = [(0usize, 0usize); 14];
        for (i, slot) in ranges.iter_mut().enumerate() {
            *slot = array_range(i + 1)?;
        }
        let slice = |i: usize| -> &[u8] {
            let (off, len) = ranges[i];
            &data[off..off + len]
        };
        let cast = |i: usize, label: &str| -> Result<&[u8], String> { Ok(slice(i)) };
        let thms: &[ThmRec] = bytemuck::try_cast_slice(cast(0, "thms")?).map_err(|e| format!("{}: thms: {e}", path.display()))?;
        let keys: &[KeyRec] = bytemuck::try_cast_slice(cast(1, "keys")?).map_err(|e| format!("{}: keys: {e}", path.display()))?;
        let nodes: &[FlatNode] = bytemuck::try_cast_slice(cast(2, "nodes")?).map_err(|e| format!("{}: nodes: {e}", path.display()))?;
        let vals: &[u32] = bytemuck::try_cast_slice(cast(3, "vals")?).map_err(|e| format!("{}: vals: {e}", path.display()))?;
        let kids: &[crate::meta::discr::Kid] = bytemuck::try_cast_slice(cast(4, "kids")?).map_err(|e| format!("{}: kids: {e}", path.display()))?;
        let table: &[u32] = bytemuck::try_cast_slice(cast(5, "table")?).map_err(|e| format!("{}: table: {e}", path.display()))?;
        let unfold: &[UnfoldRec] = bytemuck::try_cast_slice(cast(6, "unfold")?).map_err(|e| format!("{}: unfold: {e}", path.display()))?;
        let unfold_thms: &[UnfoldThms] = bytemuck::try_cast_slice(cast(7, "unfold_thms")?).map_err(|e| format!("{}: unfold_thms: {e}", path.display()))?;
        let unfold_names: &[Name] = bytemuck::try_cast_slice(cast(8, "unfold_names")?).map_err(|e| format!("{}: unfold_names: {e}", path.display()))?;
        let chains: &[ChainRec] = bytemuck::try_cast_slice(cast(9, "chains")?).map_err(|e| format!("{}: chains: {e}", path.display()))?;
        let chain_members: &[u32] = bytemuck::try_cast_slice(cast(10, "chain_members")?).map_err(|e| format!("{}: chain_members: {e}", path.display()))?;
        let origins: &[OriginRec] = bytemuck::try_cast_slice(cast(11, "origins")?).map_err(|e| format!("{}: origins: {e}", path.display()))?;
        let events: &[EventsRec] = bytemuck::try_cast_slice(cast(12, "events")?).map_err(|e| format!("{}: events: {e}", path.display()))?;
        let dir_events: &[DirEvent] = bytemuck::try_cast_slice(cast(13, "dir_events")?).map_err(|e| format!("{}: dir_events: {e}", path.display()))?;
        let check = |r: [u32; 2], len: usize| -> Result<std::ops::Range<usize>, String> {
            let s = r[0] as usize;
            let e = s.checked_add(r[1] as usize).ok_or_else(|| format!("{}: set range overflow", path.display()))?;
            if e > len {
                return Err(format!("{}: set range out of bounds", path.display()));
            }
            Ok(s..e)
        };
        if validate_contents {
            for k in keys {
                if !k.is_valid() {
                    return Err(format!("{}: invalid simp key tag", path.display()));
                }
            }
            for t in thms {
                if (t.keys_start as usize).checked_add(t.keys_len as usize).is_none_or(|e| e > keys.len()) {
                    return Err(format!("{}: theorem keys range out of bounds", path.display()));
                }
            }
            for ut in unfold_thms {
                if (ut.start as usize).checked_add(ut.len as usize).is_none_or(|e| e > unfold_names.len()) {
                    return Err(format!("{}: unfold_thms range out of bounds", path.display()));
                }
            }
            for c in chains {
                if (c.start as usize).checked_add(c.len as usize).is_none_or(|e| e > chain_members.len()) {
                    return Err(format!("{}: chain range out of bounds", path.display()));
                }
            }
            for ev in events {
                if (ev.start as usize).checked_add(ev.len as usize).is_none_or(|e| e > dir_events.len()) {
                    return Err(format!("{}: events range out of bounds", path.display()));
                }
            }
        }
        let mut sets = FxHashMap::with_capacity_and_hasher(recs.len(), Default::default());
        for &r in recs {
            let thms_r = check(r.thms, thms.len())?;
            let pre_r = check(r.pre, nodes.len())?;
            let post_r = check(r.post, nodes.len())?;
            check(r.unfold, unfold.len())?;
            check(r.unfold_thms, unfold_thms.len())?;
            let chains_r = check(r.chains, chains.len())?;
            let origins_r = check(r.origins, origins.len())?;
            check(r.events, events.len())?;
            if validate_contents {
                let set_thms = &thms[thms_r];
                let set_chains = &chains[chains_r];
                let set_origins = &origins[origins_r];
                for t in set_thms {
                    if t.chain != NO_LINK && (t.chain as usize) >= set_chains.len() {
                        return Err(format!("{}: theorem chain id {} out of bounds ({})", path.display(), t.chain, set_chains.len()));
                    }
                }
                for c in set_chains {
                    for &m in &chain_members[c.start as usize..(c.start + c.len) as usize] {
                        if (m as usize) >= set_thms.len() {
                            return Err(format!("{}: chain member {m} out of bounds", path.display()));
                        }
                    }
                }
                for o in set_origins {
                    if (o.thm as usize) >= set_thms.len() {
                        return Err(format!("{}: origin theorem {} out of bounds", path.display(), o.thm));
                    }
                }
                crate::meta::discr::InstTrie::validate_flat(&nodes[pre_r.clone()], vals, kids, table)
                    .map_err(|e| format!("{}: pre trie: {e}", path.display()))?;
                crate::meta::discr::InstTrie::validate_flat(&nodes[post_r.clone()], vals, kids, table)
                    .map_err(|e| format!("{}: post trie: {e}", path.display()))?;
                let check_trie_vals = |tr: std::ops::Range<usize>| -> Result<(), String> {
                    use crate::meta::discr::{FlatTrie, TrieRead};
                    let ft = FlatTrie { nodes: &nodes[tr], vals, kids, table };
                    for ni in 0..ft.nodes.len() {
                        for &v in ft.vals(ni as u32) {
                            if (v as usize) >= set_thms.len() {
                                return Err(format!("{}: trie value {v} out of bounds", path.display()));
                            }
                        }
                    }
                    Ok(())
                };
                check_trie_vals(pre_r)?;
                check_trie_vals(post_r)?;
            }
            sets.insert(Name(r.name), r);
        }
        Ok(SimpSets { sets, ranges, backing: Some(mmap), stamp })
    }

    fn map(path: &std::path::Path, stamp: u64) -> SimpSets {
        Self::try_map(path, stamp, false).unwrap_or_else(|e| panic!("{e}"))
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
pub struct SimprocEntry {
    pub name: Name,
    pub set: Name,
    pub post: bool,
    pub keys: Vec<crate::meta::discr::Key>,
    pub scope: Option<Name>,
    /// The module that added it ([`ALWAYS`] for Lean's builtin ones).
    pub module: u32,
}

/// An entry of the extension `set` that a library declares for a tactic of its own ([`crate::record::Record::LibEntry`]).
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct LibEntry {
    pub name: Name,
    pub set: Name,
    pub names: Vec<Name>,
    pub nums: Vec<u32>,
    pub keys: Vec<crate::meta::discr::Key>,
    /// For a rule of `aesop`: how it is found, each with the number of `keys` that are its own.
    pub modes: Vec<(RuleIndex, u32)>,
    pub scope: Option<Name>,
    pub module: u32,
}

/// `Aesop.IndexingMode`.
#[derive(Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum RuleIndex {
    Unindexed,
    Target,
    Hyp,
}

impl LibEntry {
    /// The ways a rule of `aesop` is found, with their keys.
    pub fn modes(&self) -> Vec<(RuleIndex, Vec<crate::meta::discr::Key>)> {
        let mut keys = self.keys.iter().cloned();
        self.modes.iter().map(|&(mode, n)| (mode, keys.by_ref().take(n as usize).collect())).collect()
    }
}

/// An entry a module adds to the environment, for its own declarations or imported ones: a declaration sees it
/// only if it sees the module. [`Info::view`] makes the maps below from the entries of the modules a declaration
/// sees, in load order.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub enum Added {
    Red(Name, Red),
    ScopedRed { name: Name, status: Red, scope: Name },
    DefaultInstance { class: Name, inst: Name, prio: u32 },
    CustomEliminator(Box<(bool, Vec<Name>, Name)>),
    Ext(Box<ExtEntry>),
    Congr(Box<(Name, CongrThm)>),
    Refl(Box<(Name, Vec<crate::meta::discr::Key>)>),
    Monotone(Box<(Name, Vec<crate::meta::discr::Key>)>),
    MatchPattern(Name),
    Coe { name: Name, kind: CoeKind, num_args: u32, coercee: u32 },
    Alias(Name, Name),
    Namespace(Name),
    UnificationHint(Box<UnificationHintEntry>),
}

const _: () = assert!(std::mem::size_of::<Added>() <= 16);

/// A unification hint's constant and discrimination-tree path.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct UnificationHintEntry {
    pub name: Name,
    pub scope: Option<Name>,
    pub keys: Vec<crate::meta::discr::Key>,
    pub module: u32,
}

/// The active unification-hint state of a Lean environment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnificationHintView {
    pub entries: Vec<(Name, Vec<String>)>,
    pub active: Vec<Name>,
}

/// Changes to the active hint state, interleaved with persistent registrations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnificationHintScope {
    /// The number of persistent hint registrations this change follows.
    pub after: usize,
    pub action: UnificationHintAction,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnificationHintAction {
    Open(Name),
    View(std::sync::Arc<UnificationHintView>),
}

pub type UnificationHintScopes = std::sync::Arc<Vec<UnificationHintScope>>;

#[derive(Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct UnificationHints {
    pub(crate) entries: im::Vector<UnificationHintEntry>,
    #[serde(skip)]
    version: u64,
}

impl UnificationHints {
    fn push(&mut self, entry: UnificationHintEntry) {
        self.entries.push_back(entry);
        self.version = red_version();
    }
    pub(crate) fn version(&self) -> u64 {
        self.version
    }
}

/// The order Lean's import adds module entries to the current module's environment: the builtin ones first, then each
/// import's in the module's import order, its own last. Leap loads entries in another order (the build's), so an
/// extension whose winner or tie order follows insertion orders them by this.
#[derive(Clone, Default)]
pub struct EntryRank {
    current: Option<u32>,
    rank: std::sync::Arc<[u32]>,
}

impl EntryRank {
    /// The position of module `m`'s entries.
    pub fn of(&self, m: u32) -> u32 {
        // A module the current one does not load (one a stand-in replaced) comes before every loaded one.
        match self.rank.get(m as usize) {
            _ if m == ALWAYS => 0,
            _ if Some(m) == self.current => u32::MAX,
            Some(&r) if r != u32::MAX => r + 1,
            _ => 0,
        }
    }
    /// Whether `other` is this order.
    pub fn same(&self, other: &Self) -> bool {
        self.current == other.current && std::sync::Arc::ptr_eq(&self.rank, &other.rank)
    }
    /// `items`, in load order, stably sorted into the order the import adds them.
    pub fn sort<T>(&self, items: &mut [T], module: impl Fn(&T) -> u32) {
        items.sort_by_key(|x| self.of(module(x)));
    }
}

#[derive(Default)]
pub struct Info {
    /// The module view this one materializes ([`Info::module_view`]), by its visible modules: the view fields hold its
    /// entries, and [`Info::restore`] takes back only a state of the same view.
    view: Option<u64>,
    /// The literals beyond `u64` in discrimination tree keys, numbered.
    pub big_lits: crate::shared::Shared<FxHashMap<num_bigint::BigUint, u32>>,
    /// The simp sets, mapped from `simp.bin`.
    pub simp_sets: crate::shared::Shared<SimpSets>,
    /// The simp sets while the data is read, which `save` writes to `simp.bin`; during a run, what the run adds to
    /// them (`Meta::add_entry`), which [`Info::simp_set`] shows after the mapped sets.
    pub(crate) simp_data: crate::shared::Shared<FxHashMap<Name, crate::shared::Shared<SimpSet>>>,
    saved_simp: crate::shared::Shared<Vec<SavedSimpSet>>,
    /// What the latest entries of Lean code's environment made of the module's simp sets ([`Info::entered_simp`]),
    /// shared by the clones of this state. Native runs enter the same environment again and again (`overlay::enter`),
    /// each time adding the same theorems to sets the saved entries share, which copies each set the entry adds to;
    /// an entry adding the same theorems to the same sets takes the sets the first one made. The kept entries keep
    /// the sets they made alive, and the module's own change to its sets drops them: they share the sets the entry
    /// left alone, which the change would copy.
    simp_entries: std::sync::Arc<std::sync::Mutex<SimpEntries>>,
    /// Simp entries added in the zygote while an asynchronous `simp-restage` helper child is writing `simp-N.bin`.
    pub(crate) simp_restage_delta: Option<Vec<SimpDelta>>,
    /// Unscoped instance entries added in the zygote while an asynchronous `inst-restage` helper child is writing `inst-N.bin`.
    pub(crate) inst_restage_delta: Option<Vec<(Box<[crate::meta::discr::Key]>, u32)>>,
    pub simprocs: crate::shared::Shared<Vec<SimprocEntry>>,
    /// The entries of the extensions of libraries, in load order.
    pub lib_entries: crate::shared::Shared<Vec<LibEntry>>,
    /// The entries of `grind`'s attributes, in load order.
    pub grind: crate::shared::Shared<grind::GrindLog>,
    /// `funIndInfoExt`: of a functional induction principle, its function, which universes it keeps, and what each
    /// argument is to it.
    pub fun_inds: crate::shared::Shared<FunInds>,
    pub red: Reducibility,
    pub instances: InstVec,
    /// Total instance records loaded or added (matches `instances.len()` outside local-only appends).
    instance_records: usize,
    default_instance_records: usize,
    /// Discrimination tree keys for scoped instances and live-module registrations (unscoped imported
    /// instances are already in `inst_trie` and never re-activated via `inst_keys`).
    inst_keys: crate::shared::LayeredMap<u32, Box<[crate::meta::discr::Key]>>,
    /// The entries modules added, with the module of each, in load order.
    added: AddedLog,
    /// Precomputed mapped namespace index for the snapshot prefix of `added`.
    namespace_flat: Option<FlatInfo>,
    /// The modules that declared each namespace (their namespace entries among `added`), indexed up to
    /// `namespace_indexed` on use: each namespace's latest link in `namespace_links`.
    namespace_heads: crate::shared::LayeredMap<Name, u32>,
    /// Links of a module that declared a namespace and the namespace's earlier link ([`NO_LINK`] for none).
    namespace_links: crate::shared::AppendVec<(u32, u32)>,
    namespace_indexed: usize,
    /// Sources in record load order, including replacement modules.
    source_order: crate::shared::Shared<Vec<u32>>,
    /// The discrimination tree of every unscoped instance loaded, each inserted once; a view sees those
    /// `inst_view` holds. Saved flat to `inst.bin` and mapped read-only on load.
    pub inst_trie: crate::meta::discr::InstTrie,
    /// The instances the current view sees.
    pub(crate) inst_view: InstanceView,
    /// Which of the first `inst_private.0` instances have a private name.
    inst_private: (usize, std::sync::Arc<Vec<u64>>),
    /// Visible registrations in each namespace, in the order the import view added them.
    pub(crate) scoped_instances: SharedMap<Name, im::Vector<u32>>,
    /// Lean's `defaultInstanceExtension`: each class's default instances with their priorities and modules, in load
    /// order; `Meta::default_instances` orders them as the current module's import adds them.
    pub default_instances: SharedMap<Name, Vec<(Name, u32, u32)>>,
    pub classes: ClassMap,
    pub structures: StructMap,
    pub aux_parent_projections: AuxParentProjMap,
    pub projections: ProjMap,
    pub matchers: MatcherMap,
    pub sparse_cases_on: SparseCasesMap,
    /// The argument kinds of the realized congruence theorems `f.congr_simp` and `f.hcongr_N` (`congrKindsExt`).
    pub congr_kinds: CongrKindsMap,
    pub aux_recursors: InfoNameSet,
    /// `@[match_pattern]` definitions, which match reduction may unfold at any transparency.
    pub match_patterns: crate::name::NameSet,
    pub no_confusion: InfoNameSet,
    pub elab_as_elim: InfoNameSet,
    pub elab_without_expected_type: InfoNameSet,
    pub coes: SharedMap<Name, CoeInfo>,
    pub coe_decls: InfoNameSet,
    /// Lean's `aliasExtension`: each alias's targets with their modules, the latest loaded first; `Meta::alias_targets`
    /// orders them as the current module's import adds them.
    pub aliases: SharedMap<Name, Vec<(Name, u32)>>,
    pub protected: InfoNameSet,
    pub namespaces: crate::name::NameSet,
    /// Declarations tagged by Lean’s `Meta.recExt`, including packed functions and recursive theorems.
    pub recursive: InfoNameSet,
    pub structural_rec: StructuralRecMap,
    /// The additional import dependencies each module recorded (Lean's `extraModUses`, whose state a module starts
    /// empty): the module that recorded it, the dependency's module, whether exported and whether `meta`. A lane adds
    /// to a layer of its own over the zygote's set.
    pub extra_mod_uses: crate::shared::LayeredMap<(u32, Name, bool, bool), ()>,
    /// The attributes each module gave declarations of other modules (Lean's `indirectModUseExt` entries): the
    /// module, the declaration and the attribute.
    pub indirect_mod_uses: crate::shared::LayeredMap<(u32, Name, String), ()>,
    /// `@[induction_eliminator]` and `@[cases_eliminator]` (Lean's `customEliminatorExt`): by whether it is for
    /// `induction` and the head constants of the targets' types, the eliminators the modules seen registered, each
    /// with its module, in load order. Lean's entry is the one latest in the current module's import order
    /// (`custom_eliminator`), which load order need not follow. Scoped entries are left out.
    pub custom_eliminators: SharedMap<(bool, Vec<Name>), Vec<(u32, Name)>>,
    /// The current module view's entry order (`EntryRank`).
    pub entry_rank: EntryRank,
    /// `@[ext]` theorems (Lean's `extExtension`) with their modules, in load order.
    pub ext_theorems: im::Vector<(ExtEntry, u32)>,
    /// `@[refl]` lemmas (Lean's `reflExt`) with the discrimination tree keys of their relation and their modules, in
    /// load order.
    pub refl_lemmas: im::Vector<(Name, Vec<crate::meta::discr::Key>, u32)>,
    /// `@[partial_fixpoint_monotone]` theorems (Lean's `monotoneExt`) with the discrimination tree keys of the body
    /// of the function they prove monotone, and their modules, in load order.
    pub monotone_lemmas: im::Vector<(Name, Vec<crate::meta::discr::Key>, u32)>,
    /// The entries from Lean's `unificationHintExtension`.
    pub unification_hints: UnificationHints,
    /// `@[congr]` theorems (Lean's `congrExtension`) by the function they are for, with their modules, in load order;
    /// `Meta::congr_theorems` orders them as simp tries them.
    pub congr_thms: SharedMap<Name, Vec<(CongrThm, u32)>>,
    /// The exported discrimination tree keys for theorems with `no_index` annotations, in
    /// `preprocess` order. An explicit simp argument computes its path in the caller's environment.
    pub no_index_keys: NoIndexMap,
    /// Theorems with Lean's `@[defeq]` tag (proved by `rfl`), which `dsimp` may use.
    pub defeq: InfoNameSet,
    /// Theorems with Lean's `@[backward_defeq]` tag (definitional equations at default transparency, a superset of
    /// `defeq`), which `dsimp` uses under `backward.defeqAttrib.useBackward`.
    pub backward_defeq: InfoNameSet,
    /// Definitions by well-founded recursion and by `partial_fixpoint`, `inductive_fixpoint` or
    /// `coinductive_fixpoint` (Lean's `WF` and `PartialFixpoint` `eqnInfoExt`).
    pub wf_rec: InfoNameSet,
    pub partial_fixpoint: InfoNameSet,
    views: crate::shared::Shared<Views>,
    /// True in a single-module forked lane: inherited view caches stay read-only and are never retired.
    in_lane: bool,
}

/// A user congruence theorem: its name, the positions of its hypotheses, its priority.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct CongrThm {
    pub name: Name,
    pub hyps: Vec<u32>,
    pub prio: u32,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
/// An `@[ext]` theorem with its priority and the discrimination tree keys of the type it is about, and for a
/// `scoped` one the namespace whose scope it is active in.
pub struct ExtEntry {
    pub name: Name,
    pub prio: u32,
    pub keys: Vec<crate::meta::discr::Key>,
    pub scope: Option<Name>,
}

pub fn name(names: &mut Names, v: &Value) -> Name {
    let mut n = Name::ANON;
    for c in v.as_array().expect("name") {
        n = match c {
            Value::String(s) => names.str(n, s),
            c => names.num(n, c.as_u64().expect("name component")),
        };
    }
    n
}

impl Info {
    /// Lean's `getDefaultInstances`: `class`'s default instances with their priorities, in the order the import added them.
    pub fn default_instances_of(&self, class: Name) -> Vec<(Name, u32)> {
        let Some(defs) = self.default_instances.get(&class) else { return Vec::new() };
        let mut defs = defs.clone();
        self.entry_rank.sort(&mut defs, |&(_, _, m)| m);
        defs.into_iter().map(|(n, p, _)| (n, p)).collect()
    }
    /// The targets of alias `n`, the latest the import added first (`addAliasEntry`).
    pub fn alias_targets(&self, n: Name) -> Vec<Name> {
        let Some(ts) = self.aliases.get(&n) else { return Vec::new() };
        let mut ts = ts.clone();
        ts.sort_by_key(|&(_, m)| std::cmp::Reverse(self.entry_rank.of(m)));
        ts.into_iter().map(|(t, _)| t).collect()
    }
    /// `fun`'s `@[congr]` theorems in the order simp tries them (`addSimpCongrTheoremEntry`): higher priority first,
    /// among equal ones the one the import added later first.
    pub fn congr_theorems(&self, fun: Name) -> Option<Vec<CongrThm>> {
        let thms = self.congr_thms.get(&fun)?;
        let mut thms: Vec<_> = thms.iter().rev().cloned().collect();
        thms.sort_by_key(|(t, m)| (std::cmp::Reverse(t.prio), std::cmp::Reverse(self.entry_rank.of(*m))));
        Some(thms.into_iter().map(|(t, _)| t).collect())
    }
    /// Lean's `getCustomEliminator?` entry for `key`: the one the import added last.
    pub fn custom_eliminator(&self, induction: bool, key: Vec<Name>) -> Option<Name> {
        let es = self.custom_eliminators.get(&(induction, key))?;
        es.iter().max_by_key(|&&(m, _)| self.entry_rank.of(m)).map(|&(_, c)| c)
    }
    /// Write the data to `elab.bin`, `simp.bin`, and `inst.bin` in `dir`, after the stamp of the snapshot whose name
    /// table holds its names and the fingerprint of the types it is written as.
    pub fn save(&self, dir: &std::path::Path, stamp: u64) -> std::io::Result<()> {
        let base = self.simp_sets.backing.is_some().then_some(&*self.simp_sets);
        SimpSets::save_merged(base, &self.simp_data, &dir.join("simp.bin"), stamp)?;
        self.inst_trie.save(&dir.join("inst.bin"), stamp, SCHEMA)?;
        flat::save_elab(self, &dir.join("elab.bin"), stamp, SCHEMA)
    }
    /// The data `save` wrote to `dir`, for the snapshot with `stamp`.
    pub fn read(dir: &std::path::Path, stamp: u64) -> Info {
        flat::read_elab(dir, stamp, SCHEMA)
    }
    /// Fallibly load and deeply validate `elab.bin`, `simp.bin`, and `inst.bin` in `dir` against `(stamp, SCHEMA)`.
    pub fn try_read(dir: &std::path::Path, stamp: u64) -> Result<Info, String> {
        flat::try_read_elab(dir, stamp, SCHEMA, true)
    }
    pub fn red(&self, n: Name) -> Red {
        self.red.lookup(n)
    }
    pub fn is_class(&self, n: Name) -> bool {
        self.classes.contains_key(&n)
    }
}

#[derive(Clone, Default, serde::Serialize, serde::Deserialize)]
struct View {
    red: Reducibility,
    default_instances: SharedMap<Name, Vec<(Name, u32, u32)>>,
    custom_eliminators: SharedMap<(bool, Vec<Name>), Vec<(u32, Name)>>,
    ext_theorems: im::Vector<(ExtEntry, u32)>,
    congr_thms: SharedMap<Name, Vec<(CongrThm, u32)>>,
    refl_lemmas: im::Vector<(Name, Vec<crate::meta::discr::Key>, u32)>,
    monotone_lemmas: im::Vector<(Name, Vec<crate::meta::discr::Key>, u32)>,
    unification_hints: UnificationHints,
    match_patterns: crate::name::NameSet,
    coes: SharedMap<Name, CoeInfo>,
    aliases: SharedMap<Name, Vec<(Name, u32)>>,
    namespaces: crate::name::NameSet,
    scoped_instances: SharedMap<Name, im::Vector<u32>>,
}

/// Increasing indices, as runs of consecutive ones: a module's entries are loaded together.
#[derive(Clone, Default)]
struct IndexRuns {
    runs: Vec<(u32, u32)>,
    len: usize,
}

impl IndexRuns {
    fn push(&mut self, i: usize) {
        let i = u32::try_from(i).expect("an index below 2^32");
        match self.runs.last_mut() {
            Some((start, n)) if *start + *n == i => *n += 1,
            _ => self.runs.push((i, 1)),
        }
        self.len += 1;
    }
    fn len(&self) -> usize {
        self.len
    }
    fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.runs.iter().flat_map(|&(start, n)| (start..start + n).map(|i| i as usize))
    }
}

enum RunsRef<'a> {
    Heap(&'a IndexRuns),
    Flat(&'a [flat::RunRec], usize),
}

impl<'a> RunsRef<'a> {
    fn len(&self) -> usize {
        match self {
            Self::Heap(r) => r.len(),
            Self::Flat(_, len) => *len,
        }
    }
    fn iter(&self) -> impl Iterator<Item = usize> + 'a {
        let mut idx = 0usize;
        let mut cur = 0u32;
        let mut rem = 0u32;
        let slice_len = match self {
            Self::Heap(r) => r.runs.len(),
            Self::Flat(r, _) => r.len(),
        };
        let heap = match self {
            Self::Heap(r) => Some(r.runs.as_slice()),
            Self::Flat(..) => None,
        };
        let flat = match self {
            Self::Flat(r, _) => Some(*r),
            Self::Heap(..) => None,
        };
        std::iter::from_fn(move || {
            while rem == 0 {
                if idx >= slice_len {
                    return None;
                }
                let (s, n) = match (heap, flat) {
                    (Some(h), _) => h[idx],
                    (None, Some(f)) => (f[idx].start, f[idx].len),
                    _ => unreachable!(),
                };
                idx += 1;
                cur = s;
                rem = n;
            }
            let out = cur as usize;
            cur += 1;
            rem -= 1;
            Some(out)
        })
    }
}

#[derive(Clone, Default)]
struct Views {
    base_flat: Option<FlatInfo>,
    base_sources_indexed: usize,
    added: usize,
    instances: usize,
    /// Each source's indices among the entries modules added and among the instances (post-snapshot overrides/additions).
    sources: std::collections::BTreeMap<u32, (IndexRuns, IndexRuns)>,
    source_positions: FxHashMap<u32, u32>,
    red: RedIndex,
    layers: Vec<Option<Box<View>>>,
    free_layers: Vec<usize>,
    base_sources: usize,
    bases: FxHashMap<u64, usize>,
    checkpoints: FxHashSet<u64>,
    readers: FxHashMap<u32, usize>,
    /// The materialized checkpoints of each distinct dependency import chain and its last reader.
    dependency_chains: Vec<(usize, Box<[u64]>)>,
    /// Whether `plan_views` configured a build plan (so project checkpoints materialize sparsely).
    planned: bool,
    /// Materialized project layers by 128-bit import-prefix hash, with last-use tick for bounded LRU eviction.
    project_views: FxHashMap<u128, (usize, u64)>,
    project_tick: u64,
    reader: usize,
    disk: Option<std::path::PathBuf>,
    disk_keys: FxHashSet<u64>,
}

const MAX_PROJECT_VIEWS: usize = 256;

impl Views {
    fn from_flat(flat: FlatInfo, inst_indexed: usize) -> Self {
        Self {
            added: flat.added_len(),
            instances: inst_indexed,
            base_sources_indexed: flat.source_order().len(),
            red: RedIndex::from_flat(flat.clone()),
            base_flat: Some(flat),
            ..Self::default()
        }
    }

    #[inline]
    fn has_source(&self, m: u32) -> bool {
        if self.sources.contains_key(&m) {
            return true;
        }
        self.base_flat
            .as_ref()
            .and_then(|f| f.dep_source(m))
            .is_some_and(|d| d.added_count > 0 || d.inst_count > 0)
    }

    #[inline]
    fn source_pos(&self, m: u32) -> u32 {
        if let Some(&pos) = self.source_positions.get(&m) {
            return pos;
        }
        self.base_flat
            .as_ref()
            .and_then(|f| f.dep_source(m))
            .filter(|d| d.pos != u32::MAX)
            .map(|d| d.pos)
            .expect("indexed source position")
    }

    #[inline]
    fn source_runs(&self, m: u32) -> Option<(RunsRef<'_>, RunsRef<'_>)> {
        if let Some((a, i)) = self.sources.get(&m) {
            return Some((RunsRef::Heap(a), RunsRef::Heap(i)));
        }
        let f = self.base_flat.as_ref()?;
        let d = f.dep_source(m)?;
        if d.added_count == 0 && d.inst_count == 0 {
            return None;
        }
        Some((
            RunsRef::Flat(f.dep_runs(d.added_runs_start, d.added_runs_len), d.added_count as usize),
            RunsRef::Flat(f.dep_runs(d.inst_runs_start, d.inst_runs_len), d.inst_count as usize),
        ))
    }

    fn ensure_mutable_source(&mut self, module: u32) -> &mut (IndexRuns, IndexRuns) {
        self.sources.entry(module).or_insert_with(|| {
            if let Some(f) = &self.base_flat && let Some(d) = f.dep_source(module) {
                let mut ar = IndexRuns::default();
                for r in f.dep_runs(d.added_runs_start, d.added_runs_len) {
                    ar.runs.push((r.start, r.len));
                }
                ar.len = d.added_count as usize;
                let mut ir = IndexRuns::default();
                for r in f.dep_runs(d.inst_runs_start, d.inst_runs_len) {
                    ir.runs.push((r.start, r.len));
                }
                ir.len = d.inst_count as usize;
                (ar, ir)
            } else {
                Default::default()
            }
        })
    }
    fn alloc_layer(&mut self, view: Box<View>) -> usize {
        if let Some(slot) = self.free_layers.pop() {
            debug_assert!(self.layers[slot].is_none());
            self.layers[slot] = Some(view);
            slot
        } else {
            let slot = self.layers.len();
            self.layers.push(Some(view));
            slot
        }
    }

    fn retire_layer(&mut self, slot: usize) {
        if self.layers[slot].take().is_some() {
            self.free_layers.push(slot);
        }
    }

    fn evict_project_views(&mut self, target: usize) {
        if self.project_views.len() <= target { return; }
        let mut by_age: Vec<(u64, u128, usize)> = self.project_views.iter()
            .map(|(&prefix, &(slot, tick))| (tick, prefix, slot))
            .collect();
        let drop_count = by_age.len() - target;
        by_age.select_nth_unstable_by_key(drop_count, |&(tick, _, _)| tick);
        for &(_, prefix, slot) in &by_age[..drop_count] {
            self.project_views.remove(&prefix);
            self.retire_layer(slot);
        }
    }

    /// Saved environments own their visible maps; dependency checkpoints belong to their remaining build readers.
    fn advance(&mut self, module: u32) -> bool {
        let Some(&reader) = self.readers.get(&module) else { return false };
        if reader <= self.reader { return false; }
        self.reader = reader;
        // A deeper resident checkpoint supersedes its ancestors for this chain.
        let remaining = self.dependency_chains.partition_point(|&(last, _)| last < reader);
        let needed: FxHashSet<u64> = self.dependency_chains[remaining..].iter()
            .filter_map(|(_, chain)| chain.iter().rev().find(|key| self.bases.contains_key(key)))
            .copied().collect();
        let mut retired = Vec::new();
        self.bases.retain(|key, layer| {
            if needed.contains(key) { return true; }
            retired.push(*layer);
            false
        });
        for layer in retired {
            self.retire_layer(layer);
        }
        true
    }

    /// A dependency fold can materialize its end, geometric checkpoints, and branch points.
    fn materializes(&self, count: usize, len: usize, key: u64) -> bool {
        count == len || count.is_power_of_two() || self.checkpoints.contains(&key)
    }

    fn index(&mut self, info: &Info) {
        if self.base_flat.is_none()
            && self.added == 0
            && self.instances == 0
            && let Some(flat) = info.added.base()
            && info.added.base_len() == flat.added_len()
            && info.instances.base_len() == flat.inst_len()
            && info.instance_records >= flat.inst_len()
        {
            self.base_flat = Some(flat.clone());
            self.added = flat.added_len();
            self.instances = flat.inst_len();
            self.base_sources_indexed = flat.source_order().len();
            self.red = RedIndex::from_flat(flat.clone());
        }
        let pos_skip = self.base_sources_indexed + self.source_positions.len();
        for (i, &module) in info.source_order.iter().enumerate().skip(pos_skip) {
            self.source_positions.insert(module, i as u32);
        }
        for i in self.added..info.added.len() {
            if let Some((module, entry)) = info.added.extra_ref(i) {
                self.ensure_mutable_source(*module).0.push(i);
                if self.disk.is_some() && let Added::Red(name, value) = entry {
                    let source = self.source_pos(*module);
                    self.red.insert_source(*name, source, *value);
                }
            } else {
                let (module, entry) = info.added.get_owned(i);
                self.ensure_mutable_source(module).0.push(i);
                if self.disk.is_some() && let Added::Red(name, value) = entry {
                    let source = self.source_pos(module);
                    self.red.insert_source(name, source, value);
                }
            }
        }
        // The scope appends local candidates after the registrations that carry import keys.
        for i in self.instances..info.instance_records {
            let module = info.instances.at(i).module;
            self.ensure_mutable_source(module).1.push(i);
        }
        self.added = info.added.len();
        self.instances = info.instance_records;
    }
}

#[inline]
fn mix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[inline]
fn base_prefix_key(dep_hash: u64, dep_count: usize) -> u128 {
    (dep_hash as u128) | ((mix64(dep_hash ^ (dep_count as u64)) as u128) << 64)
}

#[inline]
fn project_prefix(parent: u128, module: u32, private: bool, added: usize, instances: usize) -> u128 {
    let mut lo = parent as u64;
    let mut hi = (parent >> 64) as u64;
    let a = (module as u64) | ((private as u64) << 32);
    let b = (added as u64) ^ (instances as u64).rotate_left(32);
    lo = mix64(lo ^ a ^ hi.rotate_left(17));
    hi = mix64(hi ^ b ^ lo.rotate_left(29));
    (lo as u128) | ((hi as u128) << 64)
}

impl Info {
    /// The modules whose entries declare namespace `n` (`namespacesExt`'s imported entries), latest first.
    pub fn namespace_modules(&mut self, n: Name) -> impl Iterator<Item = u32> + '_ {
        self.index_namespaces();
        let links = &self.namespace_links;
        let mut link = self.namespace_heads.get(&n).copied().unwrap_or(NO_LINK);
        let extra = std::iter::from_fn(move || {
            if link == NO_LINK { return None; }
            let (m, earlier) = links[link as usize];
            link = earlier;
            Some(m)
        });
        let flat = self.namespace_flat.as_ref().into_iter().flat_map(move |f| f.ns_modules(n));
        extra.chain(flat)
    }

    /// Index the namespace entries added so far for [`Info::namespace_modules`]. A lanes build's zygote indexes them
    /// before it forks, so that each lane's process inherits the index instead of building it.
    pub fn index_namespaces(&mut self) {
        for i in self.namespace_indexed..self.added.len() {
            if let Some((m, x)) = self.added.module_and_ns(i) {
                let link = u32::try_from(self.namespace_links.len()).expect("namespace links below 2^32");
                let earlier = self.namespace_heads.insert(x, link).unwrap_or(NO_LINK);
                self.namespace_links.push((m, earlier));
            }
        }
        self.namespace_indexed = self.added.len();
    }

    /// Prepare zygote metadata before forking a lane: finish incremental indices so lanes inherit them read-only.
    pub fn prepare_for_fork(&mut self, names: &Names) {
        self.index_namespaces();
        let mut views = std::mem::take(&mut self.views);
        views.index(self);
        self.views = views;
        let n = self.instances.len();
        let (known, private) = &mut self.inst_private;
        if *known < n {
            let bits = std::sync::Arc::make_mut(private);
            bits.resize(n.div_ceil(64), 0);
            for i in *known..n {
                if names.is_private(self.instances.at(i).name) { bits[i / 64] |= 1 << (i % 64); }
            }
            *known = n;
        }
    }

    /// Release cached multi-module import views once the sole module in a single-module build has entered its view.
    pub fn clear_views(&mut self) {
        self.views = Default::default();
    }

    /// Mark this `Info` as belonging to a forked single-module lane: freeze layered base maps and keep inherited
    /// view caches read-only so the lane neither mutates nor retires zygote pages.
    pub fn layer_for_lane(&mut self) {
        self.in_lane = true;
        self.simp_restage_delta = None;
        self.inst_restage_delta = None;
        self.namespace_heads.freeze_for_lane();
        self.classes.freeze_for_lane();
        self.structures.freeze_for_lane();
        self.aux_parent_projections.freeze_for_lane();
        self.projections.freeze_for_lane();
        self.matchers.freeze_for_lane();
        self.inst_keys.freeze_for_lane();
        self.sparse_cases_on.freeze_for_lane();
        self.congr_kinds.freeze_for_lane();
        self.structural_rec.freeze_for_lane();
        self.no_index_keys.freeze_for_lane();
        self.extra_mod_uses.freeze_for_lane();
        self.indirect_mod_uses.freeze_for_lane();
        self.aux_recursors.freeze_for_lane();
        self.no_confusion.freeze_for_lane();
        self.elab_as_elim.freeze_for_lane();
        self.elab_without_expected_type.freeze_for_lane();
        self.coe_decls.freeze_for_lane();
        self.protected.freeze_for_lane();
        self.recursive.freeze_for_lane();
        self.defeq.freeze_for_lane();
        self.backward_defeq.freeze_for_lane();
        self.wf_rec.freeze_for_lane();
        self.partial_fixpoint.freeze_for_lane();
    }

    /// Number of in-memory simp theorem records accumulated in `simp_data` (not yet flushed to a mapped `simp.bin`).
    pub fn added_simp_thms(&self) -> usize {
        self.simp_data.values().map(|s| s.thms.len()).sum()
    }

    /// Flush accumulated `simp_data` merged with `simp_sets` into a new flat file at `path`, map it as the new
    /// `simp_sets`, and clear `simp_data`. Returns the number of flushed theorems.
    pub fn restage_simp(&mut self, path: &std::path::Path) -> std::io::Result<usize> {
        let flushed = self.added_simp_thms();
        if flushed == 0 {
            return Ok(0);
        }
        assert!(self.saved_simp.is_empty(), "restage_simp inside an open local simp scope");
        self.forget_entered_simp();
        let stamp = self.simp_sets.stamp;
        let base = self.simp_sets.backing.is_some().then_some(&*self.simp_sets);
        SimpSets::save_merged(base, &self.simp_data, path, stamp)?;
        self.simp_sets = SimpSets::default().into();
        self.simp_data = Default::default();
        self.simp_sets = SimpSets::map(path, stamp).into();
        Ok(flushed)
    }

    /// Number of in-memory overlay nodes accumulated in `inst_trie` (not yet flushed to a mapped `inst.bin`).
    pub fn added_inst_trie_nodes(&self) -> usize {
        self.inst_trie.added_node_count()
    }

    /// Flush accumulated `inst_trie` overlay merged with its mapped base into a new flat file at `path`,
    /// map it as the new base, and clear the overlay. Returns the number of flushed overlay nodes.
    pub fn restage_inst(&mut self, path: &std::path::Path) -> std::io::Result<usize> {
        self.inst_trie.restage(path)
    }

    /// Start recording simp mutations arriving while a forked helper writes `simp-N.bin`.
    pub fn begin_async_restage_simp(&mut self) {
        assert!(self.saved_simp.is_empty(), "restage_simp inside an open local simp scope");
        self.forget_entered_simp();
        self.simp_restage_delta = Some(Vec::new());
    }

    /// Write `simp_sets` merged with `simp_data` to a temp file and atomically rename to `path` (runs in helper child).
    pub fn write_restage_simp(&self, path: &std::path::Path) -> std::io::Result<usize> {
        let flushed = self.added_simp_thms();
        if flushed == 0 {
            return Ok(0);
        }
        let stamp = self.simp_sets.stamp;
        let base = self.simp_sets.backing.is_some().then_some(&*self.simp_sets);
        let tmp = path.with_extension("tmp");
        SimpSets::save_merged(base, &self.simp_data, &tmp, stamp)?;
        std::fs::rename(&tmp, path)?;
        Ok(flushed)
    }

    /// Map the finished `simp-N.bin` as `simp_sets`, clear `simp_data`, and replay any mutations that arrived meanwhile.
    pub fn finish_async_restage_simp(&mut self, path: &std::path::Path) {
        assert!(self.saved_simp.is_empty(), "finish_async_restage_simp inside an open local simp scope");
        self.forget_entered_simp();
        let stamp = self.simp_sets.stamp;
        self.simp_sets = SimpSets::default().into();
        self.simp_data = Default::default();
        self.simp_sets = SimpSets::map(path, stamp).into();
        let delta = self.simp_restage_delta.take().unwrap_or_default();
        for item in delta {
            match item {
                SimpDelta::Thm(set, thm) => {
                    let simp_sets = self.simp_sets.clone();
                    let flat = simp_sets.get(&set);
                    self.simp_data.entry(set).or_default().add_thm(flat, thm);
                }
                SimpDelta::Unfold(set, entry) => {
                    self.simp_data.entry(set).or_default().unfold.push_back(entry);
                }
                SimpDelta::UnfoldThms(set, unfold, thms, module) => {
                    self.simp_data.entry(set).or_default().unfold_thms.entry(unfold).or_default().push((thms, module));
                }
            }
        }
    }

    pub fn abort_async_restage_simp(&mut self) {
        self.simp_restage_delta = None;
    }

    /// Start recording unscoped instance inserts arriving while a forked helper writes `inst-N.bin`.
    pub fn begin_async_restage_inst(&mut self) {
        self.inst_restage_delta = Some(Vec::new());
    }

    /// Write merged `inst_trie` to a temp file and atomically rename to `path` (runs in helper child).
    pub fn write_restage_inst(&self, path: &std::path::Path) -> std::io::Result<usize> {
        self.inst_trie.write_restage(path)
    }

    /// Map the finished `inst-N.bin`, clear the overlay, and replay any instance inserts that arrived meanwhile.
    pub fn finish_async_restage_inst(&mut self, path: &std::path::Path) {
        self.inst_trie.install_restaged(path);
        let delta = self.inst_restage_delta.take().unwrap_or_default();
        for (keys, idx) in delta {
            self.inst_trie.insert(&keys, idx);
        }
    }

    pub fn abort_async_restage_inst(&mut self) {
        self.inst_restage_delta = None;
    }

    /// The structure census's entries modules added, and the bytes of one.
    pub fn census_added(&self) -> (usize, usize) { (self.added.len(), std::mem::size_of::<(u32, Added)>()) }

    /// Diagnostic summary of in-memory `Info` structure sizes (for `LEAP_ZYGOTE_MEM_STATS`).
    pub fn mem_stats(&self) -> String {
        let simp_thms: usize = self.simp_data.values().map(|s| s.thms.len()).sum();
        let simp_nodes: usize = self.simp_data.values().map(|s| s.pre.node_count() + s.post.node_count()).sum();
        let live_views = self.views.layers.iter().filter(|l| l.is_some()).count();
        format!(
            "simp_sets={} simp_data_sets={} simp_data_thms={} simp_data_trie_nodes={} insts={} inst_trie_nodes={}/{} added={} views_layers={}/{} proj_views={} bases={}",
            self.simp_sets.sets.len(), self.simp_data.len(), simp_thms, simp_nodes,
            self.instances.len(), self.inst_trie.added_node_count(), self.inst_trie.node_count(), self.added.len(),
            live_views, self.views.layers.len(), self.views.project_views.len(), self.views.bases.len(),
        )
    }
    fn capture_view(&self) -> View {
        View {
            red: self.red.clone(),
            default_instances: self.default_instances.clone(),
            custom_eliminators: self.custom_eliminators.clone(),
            ext_theorems: self.ext_theorems.clone(),
            congr_thms: self.congr_thms.clone(),
            refl_lemmas: self.refl_lemmas.clone(),
            monotone_lemmas: self.monotone_lemmas.clone(),
            unification_hints: self.unification_hints.clone(),
            match_patterns: self.match_patterns.clone(),
            coes: self.coes.clone(),
            aliases: self.aliases.clone(),
            namespaces: self.namespaces.clone(),
            scoped_instances: self.scoped_instances.clone(),
        }
    }
    fn restore_view(&mut self, view: &View) {
        self.red = view.red.clone();
        self.default_instances = view.default_instances.clone();
        self.custom_eliminators = view.custom_eliminators.clone();
        self.ext_theorems = view.ext_theorems.clone();
        self.congr_thms = view.congr_thms.clone();
        self.refl_lemmas = view.refl_lemmas.clone();
        self.monotone_lemmas = view.monotone_lemmas.clone();
        self.unification_hints = view.unification_hints.clone();
        self.match_patterns = view.match_patterns.clone();
        self.coes = view.coes.clone();
        self.aliases = view.aliases.clone();
        self.namespaces = view.namespaces.clone();
        self.scoped_instances = view.scoped_instances.clone();
    }
    /// Reuse the longest import-order prefix and apply only the entries after it. A source's entry counts
    /// distinguish a module still being elaborated from its completed import state.
    pub fn module_view(&mut self, names: &Names, modules: &crate::modules::Modules, visible: &crate::modules::ModuleSet) {
        self.module_view_with_rank(names, modules, visible, None, true);
    }

    pub fn module_view_with_rank(
        &mut self,
        names: &Names,
        modules: &crate::modules::Modules,
        visible: &crate::modules::ModuleSet,
        shared_rank: Option<&std::sync::Arc<[u32]>>,
        build_instance_view: bool,
    ) {
        self.view = Some(visible.identity());
        if build_instance_view {
            let rank = match shared_rank {
                Some(r) => r.clone(),
                None => modules.current.map_or_else(Vec::new, |m| modules.import_rank(m)).into(),
            };
            self.entry_rank = EntryRank { current: modules.current, rank };
        }
        if self.in_lane && self.views.added == self.added.len() && self.views.instances == self.instance_records {
            self.module_view_in_lane(names, modules, visible, build_instance_view);
            return;
        }
        let mut views = std::mem::take(&mut self.views);
        views.index(self);
        if !self.in_lane && let Some(module) = modules.current {
            views.advance(module);
        }
        if views.layers.is_empty() {
            views.layers.push(Some(Box::new(View::default())));
        }
        let sources = self.source_order.clone();
        let split = views.base_sources.min(sources.len());
        use std::hash::{Hash, Hasher};
        let mut hash = rustc_hash::FxHasher::default();
        let mut dependencies = Vec::new();
        let (mut prefix, mut layer) = (0, 0);
        let mut saved = None;
        for &m in &sources[..split] {
            if (m != ALWAYS && !visible.contains(m)) || !views.has_source(m) { continue; }
            (m, m == ALWAYS || modules.sees_entry(visible, m, || true)).hash(&mut hash);
            let key = hash.finish();
            dependencies.push((m, key));
            let count = dependencies.len();
            if let Some(&cached) = views.bases.get(&key) { (prefix, layer) = (count, cached); }
            if count.is_power_of_two() && views.disk_keys.contains(&key) { saved = Some((count, key)); }
        }
        // A disk checkpoint pays for the whole prefix. Extend a nearby in-memory prefix instead, retaining
        // its persistent-map sharing. Geometric checkpoints bound the duplicated serialized state.
        if let Some((count, key)) = saved.filter(|(count, _)| *count > prefix * 2) {
            let path = views.disk.as_ref().expect("dependency view cache").join(format!("{key:016x}.bin"));
            let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let mut view: View = bincode::deserialize(&bytes).expect("dependency view");
            // Dependency entries are immutable; every resident view can share their source index.
            view.red.set_imported(views.red.clone());
            layer = views.alloc_layer(Box::new(view));
            views.bases.insert(key, layer);
            prefix = count;
        }
        let mut first = prefix;
        for (i, &(_, key)) in dependencies.iter().enumerate().skip(prefix) {
            let count = i + 1;
            if !views.materializes(count, dependencies.len(), key) { continue; }
            self.restore_view(views.layers[layer].as_ref().expect("live import view"));
            for &(m, _) in &dependencies[first..count] {
                let (added, imported) = views.source_runs(m).expect("indexed source");
                if views.disk.is_some() { self.red.import_source(&views.red, views.source_pos(m)); }
                self.apply_view_source(names, modules, visible, m, &added, &imported, views.disk.is_some());
            }
            layer = views.alloc_layer(Box::new(self.capture_view()));
            views.bases.insert(key, layer);
            first = count;
            if count.is_power_of_two() && !views.disk_keys.contains(&key) {
                if let Some(disk) = &views.disk {
                    let mut saved = views.layers[layer].as_ref().expect("live import view").clone();
                    saved.red.set_imported(RedIndex::default());
                    let bytes = bincode::serialize(&saved).expect("serialize dependency view");
                    crate::env::replace(&disk.join(format!("{key:016x}.bin")), &bytes).expect("save dependency view");
                    views.disk_keys.insert(key);
                }
            }
        }
        let dep_prefix = base_prefix_key(hash.finish(), dependencies.len());
        self.extend_view(names, modules, visible, &mut views, layer, dep_prefix, &sources[split..]);
        self.views = views;
        if build_instance_view {
            self.set_instance_view_from_sources(names, modules, visible);
        }
    }

    /// Read-only `module_view` for a single-module forked lane: borrows inherited `self.views` without mutating or
    /// retiring cached layers, avoiding CoW across zygote view pages.
    fn module_view_in_lane(&mut self, names: &Names, modules: &crate::modules::Modules, visible: &crate::modules::ModuleSet, build_instance_view: bool) {
        use std::hash::{Hash, Hasher};
        let views = std::mem::take(&mut self.views);
        let sources = self.source_order.clone();
        let split = views.base_sources.min(sources.len());
        let mut hash = rustc_hash::FxHasher::default();
        let mut dependencies = Vec::new();
        let (mut prefix, mut layer) = (0, 0);
        let mut saved = None;
        for &m in &sources[..split] {
            if (m != ALWAYS && !visible.contains(m)) || !views.has_source(m) { continue; }
            (m, m == ALWAYS || modules.sees_entry(visible, m, || true)).hash(&mut hash);
            let key = hash.finish();
            dependencies.push(m);
            let count = dependencies.len();
            if let Some(&cached) = views.bases.get(&key) { (prefix, layer) = (count, cached); }
            if count.is_power_of_two() && views.disk_keys.contains(&key) { saved = Some((count, key)); }
        }
        let mut proj_prefix = base_prefix_key(hash.finish(), dependencies.len());
        let mut proj_checkpoint = None;
        let mut pending = Vec::new();
        for &m in &sources[split..] {
            let Some((added, instances)) = views.source_runs(m) else { continue };
            if m != ALWAYS && !visible.contains(m) { continue; }
            let private = m == ALWAYS || modules.sees_entry(visible, m, || true);
            proj_prefix = project_prefix(proj_prefix, m, private, added.len(), instances.len());
            if let Some(&(cached, _)) = views.project_views.get(&proj_prefix) && views.layers[cached].is_some() {
                proj_checkpoint = Some(cached);
                pending.clear();
                continue;
            }
            pending.push(m);
        }
        let shared_red = views.disk.is_some();
        if let Some(cp) = proj_checkpoint {
            let base = views.layers[cp].as_ref().expect("live import view");
            self.restore_view(base);
        } else {
            if let Some((count, key)) = saved.filter(|(count, _)| *count > prefix * 2) {
                let path = views.disk.as_ref().expect("dependency view cache").join(format!("{key:016x}.bin"));
                let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
                let mut view: View = bincode::deserialize(&bytes).expect("dependency view");
                view.red.set_imported(views.red.clone());
                self.restore_view(&view);
                prefix = count;
            } else if let Some(Some(base)) = views.layers.get(layer) {
                self.restore_view(base);
            } else {
                self.restore_view(&View::default());
            }
            for &m in &dependencies[prefix..] {
                let (added, imported) = views.source_runs(m).expect("indexed source");
                if shared_red { self.red.import_source(&views.red, views.source_pos(m)); }
                self.apply_view_source(names, modules, visible, m, &added, &imported, shared_red);
            }
        }
        for m in pending {
            let (added, instances) = views.source_runs(m).expect("indexed source");
            if shared_red { self.red.import_source(&views.red, views.source_pos(m)); }
            self.apply_view_source(names, modules, visible, m, &added, &instances, shared_red);
        }
        self.views = views;
        if build_instance_view {
            self.set_instance_view_from_sources(names, modules, visible);
        }
    }

    /// Fast `set_instance_view` using `self.views.sources`'s contiguous `IndexRuns` per module, setting
    /// 64 instance visibility bits per word instead of scanning every `InstanceEntry` individually.
    fn set_instance_view_from_sources(&mut self, names: &Names, modules: &crate::modules::Modules, visible: &crate::modules::ModuleSet) {
        let n = self.instances.len();
        let (known, private) = &mut self.inst_private;
        if *known < n {
            let bits = std::sync::Arc::make_mut(private);
            bits.resize(n.div_ceil(64), 0);
            for i in *known..n {
                if names.is_private(self.instances.at(i).name) { bits[i / 64] |= 1 << (i % 64); }
            }
            *known = n;
        }
        let private = &self.inst_private.1;
        let mut bits = vec![0u64; n.div_ceil(64)];
        let indexed = self.views.instances;
        let mark_runs = |bits: &mut [u64], see_priv: bool, start: u32, len: u32| {
            let s = start as usize;
            let e = s + len as usize;
            let mut cur = s;
            while cur < e {
                let w = cur / 64;
                let lo = cur & 63;
                let w_end = ((w + 1) * 64).min(e);
                let cnt = w_end - cur;
                let mask = if cnt == 64 { u64::MAX } else { ((1u64 << cnt) - 1) << lo };
                bits[w] |= if see_priv { mask } else { mask & !private[w] };
                cur = w_end;
            }
        };
        if let Some(flat) = &self.views.base_flat {
            for ds in flat.dep_sources() {
                let m = ds.module;
                if ds.inst_runs_len == 0 || (m != ALWAYS && !visible.contains(m)) || self.views.sources.contains_key(&m) {
                    continue;
                }
                let see_priv = m == ALWAYS || modules.sees_entry(visible, m, || true);
                for r in flat.dep_runs(ds.inst_runs_start, ds.inst_runs_len) {
                    mark_runs(&mut bits, see_priv, r.start, r.len);
                }
            }
        }
        for (&m, (_, instances)) in &self.views.sources {
            if instances.runs.is_empty() || (m != ALWAYS && !visible.contains(m)) {
                continue;
            }
            let see_priv = m == ALWAYS || modules.sees_entry(visible, m, || true);
            for &(start, len) in &instances.runs {
                mark_runs(&mut bits, see_priv, start, len);
            }
        }
        // Any trailing local candidates beyond `self.views.instances` (rare after `clear_local_instance_suffix`).
        for i in indexed..n {
            let e = self.instances.at(i);
            if e.module != ALWAYS && !visible.contains(e.module) { continue; }
            let private_name = private[i / 64] & (1 << (i % 64)) != 0;
            if !private_name || e.module == ALWAYS || modules.sees_entry(visible, e.module, || true) {
                bits[i / 64] |= 1 << (i % 64);
            }
        }
        self.inst_view = InstanceView::new(n, bits);
    }
    /// Retain the shared branch points of the build's dependency import sequences. Sources between two
    /// branch points can update one view without retaining their intermediate persistent-map roots.
    pub fn plan_views(&mut self, modules: &crate::modules::Modules, targets: impl IntoIterator<Item = u32>) {
        use std::hash::{Hash, Hasher};
        let mut views = std::mem::take(&mut self.views);
        views.index(self);
        let mut children = FxHashMap::default();
        views.planned = true;
        let mut chains: FxHashMap<u64, (usize, Vec<u64>)> = FxHashMap::default();
        let limit = self.source_order[..views.base_sources]
            .iter()
            .copied()
            .filter(|&m| m != ALWAYS && views.has_source(m))
            .max()
            .map_or(0, |m| m as usize + 1);
        let dep_vis = modules.dep_visibility(limit);
        let active_sources: Vec<(u32, bool)> = self.source_order[..views.base_sources]
            .iter()
            .copied()
            .filter(|&m| views.has_source(m))
            .map(|m| (m, m == ALWAYS || !modules.is_module(m)))
            .collect();
        let mut seen_slices: FxHashMap<(&[u64], &[u64]), u64> = FxHashMap::default();
        for (index, target) in targets.into_iter().enumerate() {
            let reader = index + 1;
            views.readers.insert(target, reader);
            let pair = dep_vis.slices(target);
            if let Some(&key) = seen_slices.get(&pair) {
                if let Some(entry) = chains.get_mut(&key) {
                    entry.0 = reader;
                }
                continue;
            }
            let (vis_bits, priv_bits) = pair;
            let mut hash = rustc_hash::FxHasher::default();
            let mut previous = 0;
            let mut chain = Vec::new();
            for &(m, always_private) in &active_sources {
                if m != ALWAYS {
                    let idx = m as usize;
                    if idx >= limit || (vis_bits[idx >> 6] & (1u64 << (idx & 63))) == 0 {
                        continue;
                    }
                    let sees_priv = always_private || (priv_bits[idx >> 6] & (1u64 << (idx & 63))) != 0;
                    (m, sees_priv).hash(&mut hash);
                } else {
                    (m, true).hash(&mut hash);
                }
                let key = hash.finish();
                chain.push(key);
                if let Some(child) = children.insert(previous, key) && child != key {
                    views.checkpoints.insert(previous);
                }
                previous = key;
            }
            views.checkpoints.insert(previous);
            let key = hash.finish();
            seen_slices.insert(pair, key);
            chains.insert(key, (reader, chain));
        }
        views.dependency_chains = chains.into_values().map(|(reader, chain)| {
            let len = chain.len();
            let checkpoints = chain.into_iter().enumerate()
                .filter_map(|(i, key)| views.materializes(i + 1, len, key).then_some(key))
                .collect();
            (reader, checkpoints)
        }).collect();
        views.dependency_chains.sort_unstable_by_key(|&(reader, _)| reader);
        self.views = views;
    }

    /// Cache dependency views alongside the immutable dependency snapshot.
    pub fn cache_views(&mut self, snapshot: &std::path::Path) {
        let disk = snapshot.join("views");
        std::fs::create_dir_all(&disk).expect("create dependency view cache");
        self.views.base_sources = self.source_order.len();
        self.views.disk_keys = std::fs::read_dir(&disk).expect("dependency view cache").filter_map(|entry| {
            let path = entry.expect("dependency view checkpoint").path();
            (path.extension()?.to_str()? == "bin").then_some(())?;
            u64::from_str_radix(path.file_stem()?.to_str()?, 16).ok()
        }).collect();
        self.views.disk = Some(disk);
    }
    fn extend_view(&mut self, names: &Names, modules: &crate::modules::Modules, visible: &crate::modules::ModuleSet,
        views: &mut Views, layer: usize, mut prefix: u128, sources: &[u32]) {
        let planned = views.planned;
        let mut checkpoint = layer;
        let mut pending = Vec::new();
        for &m in sources {
            let Some((added, instances)) = views.source_runs(m) else { continue };
            if m != ALWAYS && !visible.contains(m) { continue; }
            let private = m == ALWAYS || modules.sees_entry(visible, m, || true);
            prefix = project_prefix(prefix, m, private, added.len(), instances.len());
            if let Some(&mut (cached, ref mut tick)) = views.project_views.get_mut(&prefix) && views.layers[cached].is_some() {
                views.project_tick += 1;
                *tick = views.project_tick;
                checkpoint = cached;
                pending.clear();
                continue;
            }
            pending.push((m, prefix));
        }
        let base = views.layers[checkpoint].as_ref().expect("live import view");
        self.restore_view(base);
        if pending.is_empty() { return; }
        // Short suffixes are cheaper to replay than to keep as persistent maps and tries.
        const ENTRIES_PER_CHECKPOINT: usize = 256;
        let mut entries = 0;
        for (m, step_prefix) in pending {
            let (added, instances) = views.source_runs(m).expect("indexed source");
            if views.disk.is_some() { self.red.import_source(&views.red, views.source_pos(m)); }
            self.apply_view_source(names, modules, visible, m, &added, &instances, views.disk.is_some());
            entries += added.len() + instances.len();
            if !planned || entries >= ENTRIES_PER_CHECKPOINT {
                let slot = views.alloc_layer(Box::new(self.capture_view()));
                views.project_tick += 1;
                if let Some((old, _)) = views.project_views.insert(step_prefix, (slot, views.project_tick)) {
                    views.retire_layer(old);
                }
                entries = 0;
            }
        }
        if views.project_views.len() > MAX_PROJECT_VIEWS {
            views.evict_project_views(MAX_PROJECT_VIEWS / 2);
        }
    }
    fn apply_view_source(&mut self, names: &Names, modules: &crate::modules::Modules,
        visible: &crate::modules::ModuleSet, m: u32,
        added: &RunsRef<'_>, instances: &RunsRef<'_>, shared_red: bool) {
        let private = m == ALWAYS || modules.sees_entry(visible, m, || true);
        for i in added.iter() {
            // File builds retain many import views and share their source index. Declaration replays retain
            // flat persistent maps at each prefix, so an isolated realization extends one without flattening
            // the imported index again.
            if shared_red && self.added.is_red(i) { continue; }
            let (_, a) = self.added.get_owned(i);
            if private || !matches!(a, Added::DefaultInstance { inst, .. } if names.is_private(inst)) {
                self.apply(m, a);
            }
        }
        for i in instances.iter() {
            let e = self.instances.at(i);
            if !private && names.is_private(e.name) { continue; }
            self.register_instance_in_view(i as u32);
        }
    }

    /// Take up instance `index` in the view: a scoped one among its namespace's registrations. The view sees an
    /// unscoped one through `inst_view`.
    pub(crate) fn register_instance_in_view(&mut self, index: u32) {
        if let Some(namespace) = self.instances.at(index as usize).scope {
            self.scoped_instances.entry(namespace).or_default().push_back(index);
        }
    }

    /// Whether the current view sees instance `index`: one loaded after the view was made is the current module's.
    pub fn instance_visible(&self, index: u32) -> bool {
        self.inst_view.contains(index)
    }

    /// Monotonic identifier of the current instance view, bumped on every [`Info::set_instance_view`].
    pub(crate) fn instance_view_id(&self) -> u64 {
        self.inst_view.id
    }

    /// Make `inst_view` the instances `sees(module, private_name)` accepts, asking `sees` once per module and kind of
    /// name.
    pub(crate) fn set_instance_view(&mut self, names: &Names, mut sees: impl FnMut(u32, bool) -> bool) {
        let n = self.instances.len();
        let (known, private) = &mut self.inst_private;
        if *known < n {
            let bits = std::sync::Arc::make_mut(private);
            bits.resize(n.div_ceil(64), 0);
            for (i, e) in self.instances.iter().enumerate().skip(*known) {
                if names.is_private(e.name) { bits[i / 64] |= 1 << (i % 64); }
            }
            *known = n;
        }
        let private = &self.inst_private.1;
        // Per module, for a public and a private name: bit 2 and 4 when the view sees it, 8 and 16 when it does not.
        let mut modules: Vec<u8> = Vec::new();
        let (mut always_public, mut always_private) = (None, None);
        let mut bits = vec![0u64; n.div_ceil(64)];
        for (i, e) in self.instances.iter().enumerate() {
            let private_name = private[i / 64] & (1 << (i % 64)) != 0;
            let seen = if e.module == ALWAYS {
                let slot = if private_name { &mut always_private } else { &mut always_public };
                *slot.get_or_insert_with(|| sees(ALWAYS, private_name))
            } else {
                let m = e.module as usize;
                if modules.len() <= m { modules.resize(m + 1, 0); }
                let bit = if private_name { 4 } else { 2 };
                if modules[m] & bit == 0 && modules[m] & (bit << 2) == 0 {
                    modules[m] |= if sees(e.module, private_name) { bit } else { bit << 2 };
                }
                modules[m] & bit != 0
            };
            if seen { bits[i / 64] |= 1 << (i % 64); }
        }
        self.inst_view = InstanceView::new(n, bits);
    }
}


#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scoped_reducibility_follows_entry_and_activation_order() {
        let mut red = Reducibility::default();
        let (n, ns) = (Name(1), Name(2));
        red.insert(n, Red::Irreducible);
        let open = RedScopeEvent { after: 0, change: RedScopeChange::Open(ns) };
        red.set_scope(&std::sync::Arc::new(vec![open.clone()]));
        assert_eq!(red.lookup(n), Red::Irreducible);
        red.add_extra(Some(ns), n, Red::Semireducible);
        assert_eq!(red.lookup(n), Red::Semireducible);

        let local = RedScopeEvent { after: 1, change: RedScopeChange::Local(n, Red::Reducible) };
        let section = std::sync::Arc::new(vec![open, local]);
        red.set_scope(&section);
        assert_eq!(red.lookup(n), Red::Reducible);
        red.insert(n, Red::ImplicitReducible);
        red.add_extra(None, n, Red::ImplicitReducible);
        assert_eq!(red.lookup(n), Red::ImplicitReducible);

        red.set_scope(&Default::default());
        assert_eq!(red.lookup(n), Red::ImplicitReducible);
        let open_again = RedScopeEvent { after: 2, change: RedScopeChange::Open(ns) };
        red.set_scope(&std::sync::Arc::new(vec![open_again]));
        assert_eq!(red.lookup(n), Red::Semireducible);
        red.set_scope(&Default::default());
        assert_eq!(red.lookup(n), Red::ImplicitReducible);
    }

    #[test]
    fn namespace_index_retains_order_and_isolates_environment_branches() {
        let n = Name(1);
        let other = Name(2);
        let mut info = Info::default();
        info.added.push((10, Added::Namespace(n)));
        info.added.push((11, Added::Namespace(other)));
        let modules = |info: &mut Info, n| info.namespace_modules(n).collect::<Vec<_>>();
        assert_eq!(modules(&mut info, n), [10]);
        let mut saved = info.clone();
        let mut branch = info.clone();
        branch.added.push((12, Added::Namespace(n)));
        saved.added.push((13, Added::Namespace(n)));
        assert_eq!(modules(&mut branch, n), [12, 10]);
        assert_eq!(modules(&mut saved, n), [13, 10]);
        assert_eq!(modules(&mut info, n), [10]);
        assert_eq!(modules(&mut branch, other), [11]);
        let dir = std::env::temp_dir().join(format!("leap-ns-index-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        branch.save(&dir, 42).unwrap();
        let mut restored = Info::read(&dir, 42);
        assert_eq!(modules(&mut restored, n), [12, 10]);
        assert_eq!(modules(&mut restored, other), [11]);
        restored.added.push((14, Added::Namespace(n)));
        assert_eq!(modules(&mut restored, n), [14, 12, 10]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn reducibility_memo_follows_mutations_and_view_forks() {
        let n = Name(1);
        let mut base = Reducibility::default();
        assert_eq!(base.lookup(n), Red::Semireducible);
        base.insert(n, Red::Reducible);
        assert_eq!(base.lookup(n), Red::Reducible);
        let mut branch = base.clone();
        branch.insert(n, Red::Irreducible);
        assert_eq!(base.lookup(n), Red::Reducible);
        assert_eq!(branch.lookup(n), Red::Irreducible);
        branch.remove(&n);
        assert_eq!(branch.lookup(n), Red::Semireducible);
        base.clear();
        assert_eq!(base.lookup(n), Red::Semireducible);
    }

    #[test]
    fn imported_reducibility_views_share_entries_and_isolate_overrides() {
        let n = Name(1);
        let mut index = RedIndex::default();
        index.insert_source(n, 0, Red::Reducible);
        index.insert_source(n, 65, Red::Irreducible);
        let mut base = Reducibility::default();
        base.import_source(&index, 0);
        assert_eq!(base.lookup(n), Red::Reducible);
        let mut branch = base.clone();
        branch.import_source(&index, 65);
        assert_eq!(branch.lookup(n), Red::Irreducible);
        assert_eq!(base.lookup(n), Red::Reducible);
        assert!(base.imported.ptr_eq(&branch.imported));
        assert!(base.entries.is_empty() && branch.entries.is_empty());
        assert_eq!(branch.remove(&n), Some(Red::Irreducible));
        assert_eq!(branch.get(&n), None);
        assert_eq!(branch.insert(n, Red::ImplicitReducible), None);
        assert_eq!(branch.lookup(n), Red::ImplicitReducible);
        let restored: Reducibility = bincode::deserialize(&bincode::serialize(&branch).unwrap()).unwrap();
        assert_eq!(restored.lookup(n), Red::ImplicitReducible);
        index.insert_source(n, 0, Red::InstanceReducible);
        let mut updated = base.clone();
        updated.import_source(&index, 0);
        assert_eq!(updated.lookup(n), Red::InstanceReducible);
        assert_eq!(base.lookup(n), Red::Reducible);
        // Out-of-order source insertion still prefers the highest visible source.
        index.insert_source(n, 10, Red::Reducible);
        let mut multi = Reducibility::default();
        multi.import_source(&index, 10);
        multi.import_source(&index, 65);
        assert_eq!(multi.lookup(n), Red::Irreducible);
        branch.clear();
        assert_eq!(branch.get(&n), None);
        assert_eq!(base.lookup(n), Red::Reducible);
    }

    #[test]
    fn imported_unscoped_instances_omit_inst_keys_while_scoped_and_live_keep_them() {
        let mut names = Names::fresh();
        let cls = names.of("Class");
        let unscoped = names.of("instUnscoped");
        let scoped = names.of("instScoped");
        let live = names.of("instLive");
        let ns = names.of("MyScope");
        let mut info = Info::default();
        let rec = |name, scope| crate::record::Record::Instance {
            name,
            class: Some(cls),
            priority: 1000.into(),
            synth_order: vec![],
            scope,
            keys: vec!["const:Class:0".into()],
        };
        info.apply_record(&mut names, &rec(unscoped, None), 1, None, false);
        info.apply_record(&mut names, &rec(scoped, Some(ns)), 1, None, false);
        assert_eq!(info.instance_record_count(), 2);
        assert!(info.inst_keys.get(&0).is_none());
        assert_eq!(info.inst_keys(1).len(), 1);
        info.layer_for_lane();
        assert!(info.add_record(&mut names, &rec(live, None), 2));
        assert_eq!(info.instance_record_count(), 3);
        assert_eq!(info.inst_keys(2).len(), 1);
    }
}
