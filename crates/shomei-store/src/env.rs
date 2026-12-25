//! The environment: declarations and auxiliary information of many
//! modules, and the view a file has of them.
//!
//! Everything is kept in tables of fixed-size rows, each row tagged with
//! the module that contributed it.  The rows of the dependencies are mapped
//! from an environment pack; rows of modules processed in this session are
//! appended behind them.  Nothing is ever rebuilt when a file is opened:
//! a file's environment is a [`View`] that says which modules it sees and
//! how much of each, and every lookup checks the row's module against it
//! (`architecture/environment-import.md`).

use crate::{
    aux::{ConstKind, Key, Reducibility},
    decl::{ConstVal, Constructor, Decl, Hints, InductiveType, QuotKind, RecRule, Recursor, Safety},
    expr::{ExprId, NatLit},
    intern::Blobs,
    name::{NameId, StrId},
    shared::{Frozen, Slab},
    store::Store,
};
use bytemuck::{Pod, Zeroable};
use parking_lot::RwLock;
use rustc_hash::FxHashMap;

/// The absent index.
pub const NONE: u32 = u32::MAX;

/// An interned list of numbers (names, indices, small values).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, Pod, Zeroable)]
pub struct ListId(pub u32);

pub const MODULE_USES_MODULE_SYSTEM: u32 = 1;

/// A module: a file of the dependencies or of the project.
#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug)]
pub struct ModuleRow {
    pub name: NameId,
    pub flags: u32,
    /// The imports, as `[module index, flags]` pairs (`IMPORT_*`).
    pub imports: ListId,
    /// The range of the module's units and constants.
    pub first_unit: u32,
    pub units: u32,
    pub first_const: u32,
    pub consts: u32,
}

pub const IMPORT_ALL: u32 = 1;
pub const IMPORT_EXPORTED: u32 = 2;
pub const IMPORT_META: u32 = 4;

/// The constant is part of what its module shows to importers.
pub const CONST_EXPORTED: u8 = 1;
/// The value of the definition is part of it too (`@[expose]`).
pub const CONST_BODY_EXPORTED: u8 = 2;
pub const CONST_UNSAFE: u8 = 4;

/// A constant.
#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug)]
pub struct ConstRow {
    pub name: NameId,
    pub ty: ExprId,
    /// The value, or [`NONE`]: an axiom, an inductive type, or a theorem
    /// whose proof the environment does not hold.
    pub value: u32,
    pub lparams: ListId,
    pub module: u32,
    pub unit: u32,
    pub kind: u8,
    pub flags: u8,
    /// 0 opaque, 1 abbreviation, 2 regular (with `height`).
    pub hints: u8,
    /// 0 unsafe, 1 safe, 2 partial.
    pub safety: u8,
    pub height: u32,
    /// Data that depends on the kind (see `encode_extra`).
    pub extra: ListId,
    /// The next older row with the same name, or [`NONE`].
    pub next: u32,
}

/// One declaration unit handed to the kernel: its constants are the rows
/// `first_const .. first_const + consts`.
#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug)]
pub struct UnitRow {
    pub first_const: u32,
    pub consts: u32,
    pub module: u32,
    /// The number of inductive types and of constructors in an inductive
    /// unit (the recursors are the rest).
    pub types: u16,
    pub ctors: u16,
}

/// A fact about a name that is looked up by the name.
#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug)]
pub struct FactRow {
    pub name: NameId,
    pub module: u32,
    pub kind: u16,
    /// `FACT_EXPORTED` when importers of the module see the fact.
    pub flags: u16,
    pub a: u32,
    pub b: u32,
    pub list: ListId,
    pub next: u32,
}

pub const FACT_EXPORTED: u16 = 1;

/// The kinds of [`FactRow`].
pub mod fact {
    /// A class: `list` holds the positions of its output parameters.
    pub const CLASS: u16 = 1;
    pub const PROTECTED: u16 = 2;
    /// The name is a namespace.
    pub const NAMESPACE: u16 = 3;
    /// The name is an alias of `a`.
    pub const ALIAS: u16 = 4;
    /// `a` is the reducibility status.
    pub const REDUCIBILITY: u16 = 5;
    /// The name is a class with default instance `a` of priority `b`.
    pub const DEFAULT_INSTANCE: u16 = 6;
    /// A structure: `list` holds its fields and parents (see `add_structure`).
    pub const STRUCTURE: u16 = 7;
    /// The name is an instance: `a` is its row in the instance table.
    pub const INSTANCE: u16 = 8;
    /// The module declares the name, but the environment does not hold the
    /// declaration: it is for metaprograms only (D25), or unsafe or partial.
    /// The name is taken all the same.
    pub const META_ONLY: u16 = 9;
    /// `list` holds the axioms the constant depends on.
    pub const AXIOMS: u16 = 10;
}

/// A key of a discrimination tree.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Pod, Zeroable, Debug)]
pub struct KeyRow {
    pub tag: u32,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

impl KeyRow {
    pub fn encode(store: &Store, key: Key) -> KeyRow {
        let (tag, a, b, c) = match key {
            Key::Star => (0, 0, 0, 0),
            Key::Other => (1, 0, 0, 0),
            Key::Arrow => (2, 0, 0, 0),
            Key::Const(n, arity) => (3, n.0, arity, 0),
            Key::FVar(n, arity) => (4, n.0, arity, 0),
            Key::Nat(NatLit::Small(v)) => (5, v as u32, (v >> 32) as u32, 0),
            Key::Nat(NatLit::Big(id)) => (6, id.0, 0, 0),
            Key::Str(s) => (7, s.0, 0, 0),
            Key::Proj(n, idx, arity) => (8, n.0, idx, arity),
        };
        let _ = store;
        KeyRow { tag, a, b, c }
    }

    pub fn decode(self) -> Key {
        match self.tag {
            0 => Key::Star,
            1 => Key::Other,
            2 => Key::Arrow,
            3 => Key::Const(NameId(self.a), self.b),
            4 => Key::FVar(NameId(self.a), self.b),
            5 => Key::Nat(NatLit::Small(u64::from(self.a) | u64::from(self.b) << 32)),
            6 => Key::Nat(NatLit::Big(crate::expr::BigNatId(self.a))),
            7 => Key::Str(StrId(self.a)),
            _ => Key::Proj(NameId(self.a), self.b, self.c),
        }
    }
}

/// An instance (`Lean.Meta.InstanceEntry`).
#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug)]
pub struct InstanceRow {
    pub name: NameId,
    pub priority: u32,
    /// The keys, as a list of `KeyRow` words.
    pub keys: ListId,
    pub synth_order: ListId,
    /// The namespace of a scoped instance, or the anonymous name.
    pub scope: NameId,
    pub module: u32,
    pub flags: u32,
}

pub const ENTRY_EXPORTED: u32 = 1;
pub const SIMP_POST: u32 = 2;
pub const SIMP_PERM: u32 = 4;
pub const SIMP_RFL: u32 = 8;
pub const SIMP_BACKWARD_RFL: u32 = 16;
/// The origin is a declaration used right to left.
pub const SIMP_INV: u32 = 32;
/// The origin is not a declaration.
pub const SIMP_ORIGIN_OTHER: u32 = 64;
/// The origin's own `post` flag.
pub const SIMP_ORIGIN_POST: u32 = 128;

/// 0 theorem, 1 declaration to unfold, 2 declaration to unfold with its
/// unfolding theorems.
pub const SIMP_KIND_THM: u32 = 0;
pub const SIMP_KIND_UNFOLD: u32 = 1;
pub const SIMP_KIND_UNFOLD_THMS: u32 = 2;

/// An entry of a simp set (`Lean.Meta.SimpEntry`).
#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug)]
pub struct SimpRow {
    /// The name of the simp set (`simp` for the default one).
    pub set: NameId,
    pub scope: NameId,
    pub module: u32,
    pub flags: u32,
    pub kind: u32,
    pub priority: u32,
    pub keys: ListId,
    pub lparams: ListId,
    /// The constant that proves the theorem, or the declaration to unfold.
    pub decl: NameId,
    /// The origin's name, or [`NONE`] when it has none.
    pub origin: u32,
    /// The unfolding theorems of a declaration to unfold.
    pub thms: ListId,
}

/// How much of a module a file sees.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Access {
    /// The module is not in the file's import closure.
    None = 0,
    /// What the module shows to importers.
    Exported = 1,
    /// Everything: private declarations and unexposed bodies too.
    All = 2,
}

/// The modules a file sees and how much of each.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct View {
    access: Vec<u8>,
}

impl View {
    /// The view that sees nothing, for an environment of `modules` modules.
    pub fn empty(modules: usize) -> Self {
        Self { access: vec![0; modules] }
    }

    /// The view that sees every one of `modules` modules in full: not the
    /// view of a file, but of whoever checks an environment as a whole.
    pub fn everything(modules: usize) -> Self {
        Self { access: vec![Access::All as u8; modules] }
    }

    #[inline]
    pub fn access(&self, module: u32) -> Access {
        match self.access.get(module as usize) {
            Some(2) => Access::All,
            Some(1) => Access::Exported,
            _ => Access::None,
        }
    }

    pub fn set(&mut self, module: u32, access: Access) {
        if self.access.len() <= module as usize {
            self.access.resize(module as usize + 1, 0);
        }
        self.access[module as usize] = access as u8;
    }

    /// The number of modules the view sees.
    pub fn len(&self) -> usize {
        self.access.iter().filter(|&&a| a != 0).count()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    fn sees(&self, module: u32, exported: bool) -> bool {
        match self.access(module) {
            Access::All => true,
            Access::Exported => exported,
            Access::None => false,
        }
    }
}

/// An import of a file being opened, by module name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ImportOf {
    pub module: NameId,
    pub all: bool,
    pub exported: bool,
}

/// A structure's field, as stored in a `fact::STRUCTURE` list.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FieldInfo {
    pub name: NameId,
    pub proj: NameId,
    /// The parent structure when the field is a subobject.
    pub subobject: Option<NameId>,
    pub binder_info: crate::expr::BinderInfo,
}

/// A structure's parent, as stored in a `fact::STRUCTURE` list.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ParentInfo {
    pub structure: NameId,
    pub proj: NameId,
    pub subobject: bool,
}

/// A table that finds its rows by name: the rows with one name form a
/// chain through their `next` field, newest first.
struct NameIndex {
    /// For each name of the pack: its newest row in the pack, plus one.
    base: Frozen<u32>,
    session: RwLock<FxHashMap<NameId, u32>>,
}

impl NameIndex {
    fn new(base: Frozen<u32>) -> Self {
        Self { base, session: RwLock::new(FxHashMap::default()) }
    }

    /// The newest row of `name`: a session row if there is one (its chain
    /// leads on to the pack's rows), otherwise the pack's.
    fn head(&self, name: NameId) -> u32 {
        if let Some(&row) = self.session.read().get(&name) {
            return row;
        }
        self.base_head(name)
    }

    fn base_head(&self, name: NameId) -> u32 {
        match self.base.as_slice().get(name.0 as usize) {
            Some(&row) if row != 0 => row - 1,
            _ => NONE,
        }
    }

    /// Record `row` as the newest row of `name`; returns the previous head.
    fn push(&self, name: NameId, row: u32) -> u32 {
        let mut session = self.session.write();
        let previous = session.get(&name).copied().unwrap_or_else(|| self.base_head(name));
        session.insert(name, row);
        previous
    }
}

/// The environment's tables.
pub struct Env {
    pub store: Store,
    lists: Blobs<u32>,
    modules: Slab<ModuleRow>,
    module_names: RwLock<FxHashMap<NameId, u32>>,
    consts: Slab<ConstRow>,
    const_index: NameIndex,
    units: Slab<UnitRow>,
    facts: Slab<FactRow>,
    fact_index: NameIndex,
    instances: Slab<InstanceRow>,
    simps: Slab<SimpRow>,
    /// One writer at a time appends a module.
    appending: parking_lot::Mutex<()>,
    /// The modules whose code the builtins standing for it were made from ([`Env::code_in_force`]).
    code_in_force: std::sync::OnceLock<rustc_hash::FxHashSet<NameId>>,
}

/// The tables of an environment pack, handed to [`Env::with_base`].
pub struct BaseTables {
    pub store: Store,
    pub lists: Blobs<u32>,
    pub modules: Frozen<ModuleRow>,
    pub consts: Frozen<ConstRow>,
    pub const_index: Frozen<u32>,
    pub units: Frozen<UnitRow>,
    pub facts: Frozen<FactRow>,
    pub fact_index: Frozen<u32>,
    pub instances: Frozen<InstanceRow>,
    pub simps: Frozen<SimpRow>,
}

impl Default for Env {
    fn default() -> Self {
        Self::new()
    }
}

/// What a module contributes besides its declarations.
#[derive(Default)]
pub struct ModuleAux {
    /// The constants importers see, with the kind each has for them.  `None`
    /// for a file outside the module system, which shows everything.
    pub exported: Option<FxHashMap<NameId, ConstKind>>,
    pub entries: Vec<crate::aux::Entry>,
    /// The entries importers see (a subset of `entries`).  `None` when they
    /// see all of them.
    pub exported_entries: Option<Vec<crate::aux::Entry>>,
    /// Constants the module holds that a module before it declared.  Lean
    /// makes some auxiliary constants when they are first referred to
    /// (equation lemmas, congruence lemmas, unfolding principles), in
    /// every module that refers to them: such a constant is seen through
    /// each of these modules.
    pub also_holds: Vec<NameId>,
}

/// The first so many modules of an environment, with the rows of the constants they hold: environments only grow, and
/// what was there at a point stays what it was ([`Env::extent`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Extent {
    pub modules: u32,
    pub consts: u32,
}

impl Env {
    pub fn new() -> Self {
        Self::with_base(BaseTables {
            store: Store::new(),
            lists: Blobs::default(),
            modules: Frozen::default(),
            consts: Frozen::default(),
            const_index: Frozen::default(),
            units: Frozen::default(),
            facts: Frozen::default(),
            fact_index: Frozen::default(),
            instances: Frozen::default(),
            simps: Frozen::default(),
        })
    }

    /// An environment over the tables of a pack.
    pub fn with_base(base: BaseTables) -> Self {
        let module_names =
            base.modules.as_slice().iter().enumerate().map(|(i, m)| (m.name, i as u32)).collect();
        let env = Self {
            store: base.store,
            lists: base.lists,
            modules: Slab::with_base(base.modules),
            module_names: RwLock::new(module_names),
            consts: Slab::with_base(base.consts),
            const_index: NameIndex::new(base.const_index),
            units: Slab::with_base(base.units),
            facts: Slab::with_base(base.facts),
            fact_index: NameIndex::new(base.fact_index),
            instances: Slab::with_base(base.instances),
            simps: Slab::with_base(base.simps),
            appending: parking_lot::Mutex::new(()),
            code_in_force: std::sync::OnceLock::new(),
        };
        assert_eq!(env.lists.intern(&[]), 0, "the empty list is list 0");
        env
    }

    pub fn list(&self, items: &[u32]) -> ListId {
        ListId(self.lists.intern(items))
    }

    #[inline]
    pub fn list_items(&self, list: ListId) -> &[u32] {
        self.lists.get(list.0)
    }

    fn name_list(&self, names: &[NameId]) -> ListId {
        self.list(bytemuck::cast_slice(names))
    }

    pub fn names_of(&self, list: ListId) -> &[NameId] {
        bytemuck::cast_slice(self.list_items(list))
    }

    pub fn lists(&self) -> &Blobs<u32> {
        &self.lists
    }

    pub fn module_count(&self) -> usize {
        self.modules.len()
    }

    /// How much is there now, for a reader that is to see no more than this when more has been added.
    pub fn extent(&self) -> Extent {
        let _guard = self.appending.lock();
        Extent { modules: self.modules.len() as u32, consts: self.consts.len() as u32 }
    }

    pub fn module(&self, index: u32) -> ModuleRow {
        self.modules.get(index)
    }

    pub fn module_index(&self, name: NameId) -> Option<u32> {
        self.module_names.read().get(&name).copied()
    }

    /// Say which modules have code that the builtins standing for it were made from (`language/catalog.md`).  Said
    /// once, before anything is elaborated; until then, and of any other module, no code is known.
    pub fn set_code_in_force(&self, modules: rustc_hash::FxHashSet<NameId>) {
        let _ = self.code_in_force.set(modules);
    }

    /// Whether the code of the module is known to be what builtins were made from.
    pub fn code_in_force(&self, module: u32) -> bool {
        self.code_in_force.get().is_some_and(|known| known.contains(&self.module(module).name))
    }

    /// The modules that declare `name`, whether the environment holds the declaration or only knows of it (code for
    /// metaprograms, D25).
    pub fn declaring_modules(&self, name: NameId) -> Vec<u32> {
        let mut out = Vec::new();
        let mut at = self.const_index.head(name);
        while at != NONE {
            let row = self.consts.get(at);
            out.push(row.module);
            at = row.next;
        }
        let mut at = self.fact_index.head(name);
        while at != NONE {
            let row = self.facts.get(at);
            if row.kind == fact::META_ONLY {
                out.push(row.module);
            }
            at = row.next;
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Whether a builtin standing for the code that declares `name` (a kind of syntax, an extension, a simproc) is in
    /// force: every module that declares the name is Lean's own, whose version is fixed, or has known code.  A
    /// name nothing here declares is a parser of Lean's that the file does not import, or not known.
    pub fn builtin_in_force(&self, name: NameId) -> bool {
        let declaring = self.declaring_modules(name);
        if declaring.is_empty() {
            return self.store.names.display(name).starts_with("Lean.Parser.");
        }
        declaring.into_iter().all(|m| self.code_in_force(m) || self.is_toolchain(m))
    }

    /// Whether the module is one of the libraries that come with Lean.
    fn is_toolchain(&self, module: u32) -> bool {
        let names = &self.store.names;
        names.last_str(names.root(self.module(module).name)).is_some_and(|root| matches!(root, "Init" | "Std" | "Lean" | "Lake"))
    }

    pub fn const_count(&self) -> usize {
        self.consts.len()
    }

    pub fn const_row(&self, index: u32) -> ConstRow {
        self.consts.get(index)
    }

    pub fn unit_count(&self) -> usize {
        self.units.len()
    }

    pub fn unit(&self, index: u32) -> UnitRow {
        self.units.get(index)
    }

    pub fn instance_count(&self) -> usize {
        self.instances.len()
    }

    pub fn instance(&self, index: u32) -> InstanceRow {
        self.instances.get(index)
    }

    pub fn simp_count(&self) -> usize {
        self.simps.len()
    }

    pub fn simp(&self, index: u32) -> SimpRow {
        self.simps.get(index)
    }

    pub fn fact_count(&self) -> usize {
        self.facts.len()
    }

    pub fn fact(&self, index: u32) -> FactRow {
        self.facts.get(index)
    }

    /// The raw tables, for writing a pack.
    pub(crate) fn raw(&self) -> RawTables<'_> {
        RawTables {
            modules: &self.modules,
            consts: &self.consts,
            units: &self.units,
            facts: &self.facts,
            instances: &self.instances,
            simps: &self.simps,
        }
    }

    pub(crate) fn const_head(&self, name: NameId) -> u32 {
        self.const_index.head(name)
    }

    pub(crate) fn fact_head(&self, name: NameId) -> u32 {
        self.fact_index.head(name)
    }

    fn encode_extra(&self, items: &[u32]) -> ListId {
        self.list(items)
    }

    /// Append a module: its imports, declarations and auxiliary
    /// information.  Returns the module's index.
    ///
    /// Imports name modules that are already in the environment.
    pub fn add_module(
        &self,
        name: NameId,
        uses_module_system: bool,
        imports: &[crate::aux::Import],
        decls: &[Decl],
        aux: &ModuleAux,
    ) -> Result<u32, String> {
        let _guard = self.appending.lock();
        if self.module_index(name).is_some() {
            return Err(format!("module {} is already in the environment", self.store.names.display(name)));
        }
        let mut import_words = Vec::with_capacity(imports.len() * 2);
        for import in imports {
            let Some(index) = self.module_index(import.module) else {
                return Err(format!(
                    "module {} imports {}, which is not in the environment",
                    self.store.names.display(name),
                    self.store.names.display(import.module)
                ));
            };
            let flags = if import.all { IMPORT_ALL } else { 0 }
                | if import.exported { IMPORT_EXPORTED } else { 0 }
                | if import.meta { IMPORT_META } else { 0 };
            import_words.extend([index, flags]);
        }
        let module = self.modules.len() as u32;
        let first_unit = self.units.len() as u32;
        let first_const = self.consts.len() as u32;
        for decl in decls {
            self.add_decl(module, decl, aux.exported.as_ref());
        }
        for &name in &aux.also_holds {
            self.hold(module, name, aux.exported.as_ref());
        }
        let exported_entries = aux.exported_entries.as_deref();
        for entry in &aux.entries {
            let exported = exported_entries.is_none_or(|list| list.contains(entry));
            self.add_entry(module, entry, exported);
        }
        self.modules.push(ModuleRow {
            name,
            flags: if uses_module_system { MODULE_USES_MODULE_SYSTEM } else { 0 },
            imports: self.list(&import_words),
            first_unit,
            units: self.units.len() as u32 - first_unit,
            first_const,
            consts: self.consts.len() as u32 - first_const,
        });
        self.module_names.write().insert(name, module);
        Ok(module)
    }

    fn add_decl(&self, module: u32, decl: &Decl, exported: Option<&FxHashMap<NameId, ConstKind>>) {
        let unit = self.units.len() as u32;
        let first_const = self.consts.len() as u32;
        let row = |val: &ConstVal, kind: ConstKind| -> ConstRow {
            let flags = match exported {
                None => CONST_EXPORTED | CONST_BODY_EXPORTED,
                Some(map) => match map.get(&val.name) {
                    None => 0,
                    // A definition whose body is not exposed is an axiom to importers.
                    Some(shown) if *shown == kind => CONST_EXPORTED | CONST_BODY_EXPORTED,
                    Some(_) => CONST_EXPORTED,
                },
            };
            ConstRow {
                name: val.name,
                ty: val.ty,
                value: NONE,
                lparams: self.name_list(&val.lparams),
                module,
                unit,
                kind: kind as u8,
                flags,
                hints: 0,
                safety: 1,
                height: 0,
                extra: ListId(0),
                next: NONE,
            }
        };
        let mut rows: Vec<ConstRow> = Vec::new();
        let (mut types_n, mut ctors_n) = (0u16, 0u16);
        match decl {
            Decl::Axiom { val, is_unsafe } => {
                let mut r = row(val, ConstKind::Axiom);
                r.flags |= if *is_unsafe { CONST_UNSAFE } else { 0 };
                rows.push(r);
            }
            Decl::Def { val, value, hints, safety, all } => {
                let mut r = row(val, ConstKind::Def);
                r.value = value.0;
                (r.hints, r.height) = match hints {
                    Hints::Opaque => (0, 0),
                    Hints::Abbrev => (1, 0),
                    Hints::Regular(h) => (2, *h),
                };
                r.safety = match safety {
                    Safety::Unsafe => 0,
                    Safety::Safe => 1,
                    Safety::Partial => 2,
                };
                r.extra = self.name_list(all);
                rows.push(r);
            }
            Decl::Thm { val, value, all } => {
                let mut r = row(val, ConstKind::Thm);
                r.value = value.map_or(NONE, |v| v.0);
                r.extra = self.name_list(all);
                rows.push(r);
            }
            Decl::Opaque { val, value, is_unsafe, all } => {
                let mut r = row(val, ConstKind::Opaque);
                r.value = value.0;
                r.flags |= if *is_unsafe { CONST_UNSAFE } else { 0 };
                r.extra = self.name_list(all);
                rows.push(r);
            }
            Decl::Quot { val, kind } => {
                let mut r = row(val, ConstKind::Quot);
                r.extra = self.encode_extra(&[*kind as u32]);
                rows.push(r);
            }
            Decl::Inductive { types, ctors, recs } => {
                (types_n, ctors_n) = (types.len() as u16, ctors.len() as u16);
                for t in types {
                    let mut r = row(&t.val, ConstKind::Induct);
                    r.flags |= if t.is_unsafe { CONST_UNSAFE } else { 0 };
                    let mut extra = vec![
                        t.num_params,
                        t.num_indices,
                        t.num_nested,
                        t.is_rec as u32 | (t.is_reflexive as u32) << 1,
                        t.all.len() as u32,
                    ];
                    extra.extend(t.all.iter().map(|n| n.0));
                    extra.extend(t.ctors.iter().map(|n| n.0));
                    r.extra = self.encode_extra(&extra);
                    rows.push(r);
                }
                for c in ctors {
                    let mut r = row(&c.val, ConstKind::Ctor);
                    r.flags |= if c.is_unsafe { CONST_UNSAFE } else { 0 };
                    r.extra = self.encode_extra(&[c.induct.0, c.cidx, c.num_params, c.num_fields]);
                    rows.push(r);
                }
                for rec in recs {
                    let mut r = row(&rec.val, ConstKind::Rec);
                    r.flags |= if rec.is_unsafe { CONST_UNSAFE } else { 0 };
                    let mut extra = vec![
                        rec.num_params,
                        rec.num_indices,
                        rec.num_motives,
                        rec.num_minors,
                        rec.k as u32,
                        rec.all.len() as u32,
                    ];
                    extra.extend(rec.all.iter().map(|n| n.0));
                    for rule in &rec.rules {
                        extra.extend([rule.ctor.0, rule.nfields, rule.rhs.0]);
                    }
                    r.extra = self.encode_extra(&extra);
                    rows.push(r);
                }
            }
        }
        for mut r in rows {
            let index = self.consts.len() as u32;
            r.next = self.const_index.push(r.name, index);
            let pushed = self.consts.push(r);
            debug_assert_eq!(pushed, index);
        }
        self.units.push(UnitRow {
            first_const,
            consts: self.consts.len() as u32 - first_const,
            module,
            types: types_n,
            ctors: ctors_n,
        });
    }

    /// Make `module` another holder of the constant `name`, which a module
    /// before it declared: a row of the same unit that is seen through
    /// `module`.  Nothing happens when no module declared it.
    pub fn add_holder(&self, module: u32, name: NameId, exported: Option<&FxHashMap<NameId, ConstKind>>) {
        let _guard = self.appending.lock();
        self.hold(module, name, exported);
    }

    fn hold(&self, module: u32, name: NameId, exported: Option<&FxHashMap<NameId, ConstKind>>) {
        let head = self.const_index.head(name);
        if head == NONE {
            return;
        }
        let mut row = self.consts.get(head);
        if row.module == module {
            return;
        }
        let kind = ConstKind::from_index(row.kind);
        row.module = module;
        row.flags = (row.flags & CONST_UNSAFE)
            | match exported {
                None => CONST_EXPORTED | CONST_BODY_EXPORTED,
                Some(map) => match map.get(&name) {
                    None => 0,
                    Some(shown) if *shown == kind => CONST_EXPORTED | CONST_BODY_EXPORTED,
                    Some(_) => CONST_EXPORTED,
                },
            };
        let index = self.consts.len() as u32;
        row.next = self.const_index.push(name, index);
        let pushed = self.consts.push(row);
        debug_assert_eq!(pushed, index);
    }

    fn add_fact(&self, module: u32, exported: bool, kind: u16, name: NameId, a: u32, b: u32, list: ListId) {
        let index = self.facts.len() as u32;
        let next = self.fact_index.push(name, index);
        self.facts.push(FactRow { name, module, kind, flags: if exported { FACT_EXPORTED } else { 0 }, a, b, list, next });
    }

    fn key_list(&self, keys: &[Key]) -> ListId {
        let rows: Vec<KeyRow> = keys.iter().map(|&k| KeyRow::encode(&self.store, k)).collect();
        self.list(bytemuck::cast_slice(&rows))
    }

    /// The keys of an instance or a simp theorem.
    pub fn keys_of(&self, list: ListId) -> Vec<Key> {
        bytemuck::cast_slice::<u32, KeyRow>(self.list_items(list)).iter().map(|k| k.decode()).collect()
    }

    fn add_entry(&self, module: u32, entry: &crate::aux::Entry, exported: bool) {
        use crate::aux::{Entry, Scope, SimpEntry, SimpOrigin};
        let scope_of = |scope: &Scope| match scope {
            Scope::Global => NameId::ANON,
            Scope::Namespace(ns) => *ns,
        };
        let flag = if exported { ENTRY_EXPORTED } else { 0 };
        match entry {
            // The constants a module exports are folded into the rows of its declarations.
            Entry::Consts { .. } => {}
            // Constants left out of the environment keep their names taken.
            Entry::Meta(names) => {
                for name in names {
                    self.add_fact(module, exported, fact::META_ONLY, *name, 0, 0, ListId(0));
                }
            }
            Entry::Instance(i) => {
                let row = self.instances.push(InstanceRow {
                    name: i.name,
                    priority: i.priority,
                    keys: self.key_list(&i.keys),
                    synth_order: self.list(&i.synth_order),
                    scope: scope_of(&i.scope),
                    module,
                    flags: flag,
                });
                self.add_fact(module, exported, fact::INSTANCE, i.name, row, 0, ListId(0));
            }
            Entry::DefaultInstance { class, instance, priority } => {
                self.add_fact(module, exported, fact::DEFAULT_INSTANCE, *class, instance.0, *priority, ListId(0));
            }
            Entry::Simp { set, scope, entry } => {
                let mut row = SimpRow {
                    set: *set,
                    scope: scope_of(scope),
                    module,
                    flags: flag,
                    kind: SIMP_KIND_THM,
                    priority: 0,
                    keys: ListId(0),
                    lparams: ListId(0),
                    decl: NameId(NONE),
                    origin: NONE,
                    thms: ListId(0),
                };
                match entry {
                    SimpEntry::Thm(t) => {
                        row.priority = t.priority;
                        row.keys = self.key_list(&t.keys);
                        row.lparams = self.name_list(&t.lparams);
                        row.decl = t.proof.unwrap_or(NameId(NONE));
                        row.flags |= if t.post { SIMP_POST } else { 0 }
                            | if t.perm { SIMP_PERM } else { 0 }
                            | if t.rfl { SIMP_RFL } else { 0 }
                            | if t.backward_rfl { SIMP_BACKWARD_RFL } else { 0 };
                        match t.origin {
                            Some(SimpOrigin::Decl { name, post, inv }) => {
                                row.origin = name.0;
                                row.flags |= if inv { SIMP_INV } else { 0 } | if post { SIMP_ORIGIN_POST } else { 0 };
                            }
                            Some(SimpOrigin::Other(name)) => {
                                row.origin = name.0;
                                row.flags |= SIMP_ORIGIN_OTHER;
                            }
                            None => {}
                        }
                    }
                    SimpEntry::ToUnfold(decl) => {
                        row.kind = SIMP_KIND_UNFOLD;
                        row.decl = *decl;
                    }
                    SimpEntry::ToUnfoldThms(decl, thms) => {
                        row.kind = SIMP_KIND_UNFOLD_THMS;
                        row.decl = *decl;
                        row.thms = self.name_list(thms);
                    }
                }
                self.simps.push(row);
            }
            Entry::Axioms { name, axioms } => {
                self.add_fact(module, exported, fact::AXIOMS, *name, 0, 0, self.name_list(axioms));
            }
            Entry::Class { name, out_params } => {
                self.add_fact(module, exported, fact::CLASS, *name, 0, 0, self.list(out_params));
            }
            Entry::Protected(name) => self.add_fact(module, exported, fact::PROTECTED, *name, 0, 0, ListId(0)),
            Entry::Namespace(name) => self.add_fact(module, exported, fact::NAMESPACE, *name, 0, 0, ListId(0)),
            Entry::Alias { alias, target } => {
                self.add_fact(module, exported, fact::ALIAS, *alias, target.0, 0, ListId(0));
            }
            Entry::Reducibility { name, status } => {
                self.add_fact(module, exported, fact::REDUCIBILITY, *name, *status as u32, 0, ListId(0));
            }
            Entry::Structure { name, field_names, fields, parents } => {
                // [n fields, field names.., n infos, (name, proj, subobject, binder info).., n parents, (struct, proj, subobject)..]
                let mut words = vec![field_names.len() as u32];
                words.extend(field_names.iter().map(|n| n.0));
                words.push(fields.len() as u32);
                for f in fields {
                    words.extend([f.name.0, f.proj.0, f.subobject.map_or(NONE, |n| n.0), f.binder_info as u32]);
                }
                words.push(parents.len() as u32);
                for p in parents {
                    words.extend([p.structure.0, p.proj.0, p.subobject as u32]);
                }
                self.add_fact(module, exported, fact::STRUCTURE, *name, 0, 0, self.list(&words));
            }
        }
    }

    /// The view of a file with these imports.
    ///
    /// A file outside the module system sees every module it imports,
    /// directly or not, in full.  A `module` file sees what its imports
    /// export, following only public imports beyond the first step, and
    /// everything of the modules it reaches through `import all`
    /// (`importModulesCore` in Lean's `Environment.lean`).
    pub fn view(&self, uses_module_system: bool, imports: &[ImportOf]) -> Result<View, String> {
        let mut view = View::empty(self.module_count());
        // (module, import all, exported): Lean's `importAll` and `isExported`
        // of the importing step; a module is revisited when either rises.
        let mut reached: FxHashMap<u32, (bool, bool)> = FxHashMap::default();
        let mut work: Vec<(u32, bool, bool)> = Vec::new();
        for import in imports {
            let Some(index) = self.module_index(import.module) else {
                return Err(format!("unknown module {}", self.store.names.display(import.module)));
            };
            if uses_module_system && self.module(index).flags & MODULE_USES_MODULE_SYSTEM == 0 {
                return Err(format!(
                    "cannot import non-`module` {} from `module`",
                    self.store.names.display(import.module)
                ));
            }
            work.push((index, !uses_module_system || import.all, import.exported));
        }
        while let Some((index, all, exported)) = work.pop() {
            let entry = reached.entry(index).or_insert((false, false));
            let merged = (entry.0 || all, entry.1 || exported);
            if view.access(index) != Access::None && merged == *entry {
                continue;
            }
            *entry = merged;
            view.set(index, if merged.0 { Access::All } else { Access::Exported });
            let row = self.module(index);
            for pair in self.list_items(row.imports).chunks_exact(2) {
                let (target, flags) = (pair[0], pair[1]);
                // Beyond the first step, a module's imports are followed
                // when they are public, or when the module is seen in full.
                if flags & IMPORT_EXPORTED == 0 && !merged.0 {
                    continue;
                }
                let target_all = !uses_module_system || merged.0 && flags & IMPORT_ALL != 0;
                work.push((target, target_all, merged.1 && flags & IMPORT_EXPORTED != 0));
            }
        }
        Ok(view)
    }

    /// The constant `name` as the view sees it.
    pub fn find_const(&self, view: &View, name: NameId) -> Option<ConstInfo> {
        self.find_const_within(view, name, NONE)
    }

    /// [`Env::find_const`] among the first `consts` rows ([`Env::extent`]).
    pub fn find_const_within(&self, view: &View, name: NameId, consts: u32) -> Option<ConstInfo> {
        let mut index = self.const_index.head(name);
        while index != NONE {
            let row = self.consts.get(index);
            if index >= consts {
                index = row.next;
                continue;
            }
            match view.access(row.module) {
                Access::All => return Some(ConstInfo { index, row, body_hidden: false }),
                Access::Exported if row.flags & CONST_EXPORTED != 0 => {
                    return Some(ConstInfo { index, row, body_hidden: row.flags & CONST_BODY_EXPORTED == 0 });
                }
                _ => index = row.next,
            }
        }
        None
    }

    /// A constant named `name`, whichever module holds it and whoever may
    /// see it.  For the constants Lean makes on demand in every module that
    /// refers to them: a module that is about to hold one sees it before
    /// it is a module of the environment.
    pub fn find_anywhere(&self, name: NameId) -> Option<ConstInfo> {
        let index = self.const_index.head(name);
        (index != NONE).then(|| ConstInfo { index, row: self.consts.get(index), body_hidden: true })
    }

    /// The facts of one kind about `name` that the view sees, newest first.
    pub fn facts<'a>(&'a self, view: &'a View, name: NameId, kind: u16) -> impl Iterator<Item = FactRow> + 'a {
        let mut index = self.fact_index.head(name);
        std::iter::from_fn(move || {
            while index != NONE {
                let row = self.facts.get(index);
                index = row.next;
                if row.kind == kind && view.sees(row.module, row.flags & FACT_EXPORTED != 0) {
                    return Some(row);
                }
            }
            None
        })
    }

    pub fn has_fact(&self, view: &View, name: NameId, kind: u16) -> bool {
        self.facts(view, name, kind).next().is_some()
    }

    /// The reducibility status of a constant, as set by its own module.
    pub fn reducibility(&self, view: &View, name: NameId) -> Reducibility {
        match self.facts(view, name, fact::REDUCIBILITY).next().map(|f| f.a) {
            Some(0) => Reducibility::Reducible,
            Some(2) => Reducibility::Irreducible,
            Some(3) => Reducibility::ImplicitReducible,
            Some(4) => Reducibility::InstanceReducible,
            _ => Reducibility::Semireducible,
        }
    }

    /// The axioms a constant of the environment is recorded to depend on.
    pub fn axioms(&self, view: &View, name: NameId) -> &[NameId] {
        match self.facts(view, name, fact::AXIOMS).next() {
            Some(fact) => self.names_of(fact.list),
            None => &[],
        }
    }

    /// The fields and parents of a structure.
    pub fn structure(&self, view: &View, name: NameId) -> Option<(Vec<NameId>, Vec<FieldInfo>, Vec<ParentInfo>)> {
        let fact = self.facts(view, name, fact::STRUCTURE).next()?;
        let words = self.list_items(fact.list);
        let n = words[0] as usize;
        let field_names = words[1..1 + n].iter().map(|&w| NameId(w)).collect();
        let mut at = 1 + n;
        let infos = words[at] as usize;
        at += 1;
        let fields = words[at..at + 4 * infos]
            .chunks_exact(4)
            .map(|w| FieldInfo {
                name: NameId(w[0]),
                proj: NameId(w[1]),
                subobject: (w[2] != NONE).then_some(NameId(w[2])),
                binder_info: crate::expr::BinderInfo::from_code(w[3] as u8),
            })
            .collect();
        at += 4 * infos;
        let parents = words[at + 1..at + 1 + 3 * words[at] as usize]
            .chunks_exact(3)
            .map(|w| ParentInfo { structure: NameId(w[0]), proj: NameId(w[1]), subobject: w[2] != 0 })
            .collect();
        Some((field_names, fields, parents))
    }

    /// Whether an instance row applies in the view, given the namespaces
    /// that are open.
    pub fn instance_visible(&self, view: &View, row: &InstanceRow, is_open: &dyn Fn(NameId) -> bool) -> bool {
        view.sees(row.module, row.flags & ENTRY_EXPORTED != 0) && (row.scope.is_anon() || is_open(row.scope))
    }

    /// Whether a simp row applies in the view, given the namespaces that
    /// are open.
    pub fn simp_visible(&self, view: &View, row: &SimpRow, is_open: &dyn Fn(NameId) -> bool) -> bool {
        view.sees(row.module, row.flags & ENTRY_EXPORTED != 0) && (row.scope.is_anon() || is_open(row.scope))
    }

    /// The declaration unit `index`.
    pub fn decl(&self, index: u32) -> Decl {
        let unit = self.units.get(index);
        let rows: Vec<ConstRow> = (unit.first_const..unit.first_const + unit.consts).map(|i| self.consts.get(i)).collect();
        let val = |r: &ConstRow| ConstVal { name: r.name, lparams: self.names_of(r.lparams).to_vec(), ty: r.ty };
        let first = &rows[0];
        let unsafe_ = |r: &ConstRow| r.flags & CONST_UNSAFE != 0;
        match ConstKind::from_index(first.kind) {
            ConstKind::Axiom => Decl::Axiom { val: val(first), is_unsafe: unsafe_(first) },
            ConstKind::Def => Decl::Def {
                val: val(first),
                value: ExprId(first.value),
                hints: match first.hints {
                    0 => Hints::Opaque,
                    1 => Hints::Abbrev,
                    _ => Hints::Regular(first.height),
                },
                safety: match first.safety {
                    0 => Safety::Unsafe,
                    1 => Safety::Safe,
                    _ => Safety::Partial,
                },
                all: self.names_of(first.extra).to_vec(),
            },
            ConstKind::Thm => Decl::Thm {
                val: val(first),
                value: (first.value != NONE).then_some(ExprId(first.value)),
                all: self.names_of(first.extra).to_vec(),
            },
            ConstKind::Opaque => Decl::Opaque {
                val: val(first),
                value: ExprId(first.value),
                is_unsafe: unsafe_(first),
                all: self.names_of(first.extra).to_vec(),
            },
            ConstKind::Quot => Decl::Quot {
                val: val(first),
                kind: match self.list_items(first.extra)[0] {
                    0 => QuotKind::Type,
                    1 => QuotKind::Ctor,
                    2 => QuotKind::Lift,
                    _ => QuotKind::Ind,
                },
            },
            ConstKind::Induct | ConstKind::Ctor | ConstKind::Rec => {
                let (t, c) = (unit.types as usize, unit.ctors as usize);
                let types = rows[..t]
                    .iter()
                    .map(|r| {
                        let e = self.list_items(r.extra);
                        let n_all = e[4] as usize;
                        InductiveType {
                            val: val(r),
                            num_params: e[0],
                            num_indices: e[1],
                            num_nested: e[2],
                            is_rec: e[3] & 1 != 0,
                            is_reflexive: e[3] & 2 != 0,
                            is_unsafe: unsafe_(r),
                            all: e[5..5 + n_all].iter().map(|&w| NameId(w)).collect(),
                            ctors: e[5 + n_all..].iter().map(|&w| NameId(w)).collect(),
                        }
                    })
                    .collect();
                let ctors = rows[t..t + c]
                    .iter()
                    .map(|r| {
                        let e = self.list_items(r.extra);
                        Constructor {
                            val: val(r),
                            induct: NameId(e[0]),
                            cidx: e[1],
                            num_params: e[2],
                            num_fields: e[3],
                            is_unsafe: unsafe_(r),
                        }
                    })
                    .collect();
                let recs = rows[t + c..]
                    .iter()
                    .map(|r| {
                        let e = self.list_items(r.extra);
                        let n_all = e[5] as usize;
                        Recursor {
                            val: val(r),
                            num_params: e[0],
                            num_indices: e[1],
                            num_motives: e[2],
                            num_minors: e[3],
                            k: e[4] != 0,
                            is_unsafe: unsafe_(r),
                            all: e[6..6 + n_all].iter().map(|&w| NameId(w)).collect(),
                            rules: e[6 + n_all..]
                                .chunks_exact(3)
                                .map(|w| RecRule { ctor: NameId(w[0]), nfields: w[1], rhs: ExprId(w[2]) })
                                .collect(),
                        }
                    })
                    .collect();
                Decl::Inductive { types, ctors, recs }
            }
        }
    }
}

/// The slabs of an environment, for writing a pack.
pub(crate) struct RawTables<'a> {
    pub modules: &'a Slab<ModuleRow>,
    pub consts: &'a Slab<ConstRow>,
    pub units: &'a Slab<UnitRow>,
    pub facts: &'a Slab<FactRow>,
    pub instances: &'a Slab<InstanceRow>,
    pub simps: &'a Slab<SimpRow>,
}

/// A constant as a view sees it.
#[derive(Clone, Copy, Debug)]
pub struct ConstInfo {
    /// The row's index in the constant table.
    pub index: u32,
    pub row: ConstRow,
    /// The view sees the constant but not its value: a definition whose
    /// body is not exposed.
    pub body_hidden: bool,
}

impl ConstInfo {
    /// The kind the constant has in the view: a definition without a
    /// visible body and a theorem seen from outside are axioms.
    pub fn kind(&self) -> ConstKind {
        let kind = ConstKind::from_index(self.row.kind);
        if self.body_hidden && matches!(kind, ConstKind::Def | ConstKind::Thm | ConstKind::Opaque) {
            ConstKind::Axiom
        } else {
            kind
        }
    }

    /// The value the view may unfold.
    pub fn value(&self) -> Option<ExprId> {
        (!self.body_hidden && self.row.value != NONE && ConstKind::from_index(self.row.kind) == ConstKind::Def)
            .then_some(ExprId(self.row.value))
    }
}
