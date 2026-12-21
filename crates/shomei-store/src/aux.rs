//! Auxiliary information: what the elaborator needs from the environment
//! beyond the declarations (`architecture/environment-import.md`).
//!
//! These are the entries of Lean's environment extensions, each tagged with
//! the module that registered it, so that a file sees exactly the entries of
//! its import closure.

use crate::{
    expr::NatLit,
    name::{NameId, StrId},
};

/// A key of a discrimination tree (`Lean.Meta.DiscrTree.Key`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Key {
    Star,
    Other,
    Arrow,
    Const(NameId, u32),
    FVar(NameId, u32),
    Nat(NatLit),
    Str(StrId),
    Proj(NameId, u32, u32),
}

impl Key {
    /// The number of argument keys that follow this key.
    pub fn arity(self) -> u32 {
        match self {
            Key::Const(_, a) | Key::FVar(_, a) => a,
            Key::Proj(_, _, a) => a + 1,
            Key::Arrow => 0,
            Key::Star | Key::Other | Key::Nat(_) | Key::Str(_) => 0,
        }
    }
}

/// Where an entry of a scoped extension applies.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Scope {
    /// Everywhere the registering module is imported.
    Global,
    /// Only where this namespace is open.
    Namespace(NameId),
}

/// `ReducibilityStatus`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Reducibility {
    Reducible,
    Semireducible,
    Irreducible,
    ImplicitReducible,
    InstanceReducible,
}

/// The kind of a constant, as a module shows it in one of its views.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ConstKind {
    Axiom = 0,
    Def = 1,
    Thm = 2,
    Opaque = 3,
    Quot = 4,
    Induct = 5,
    Ctor = 6,
    Rec = 7,
}

impl ConstKind {
    /// The kind stored as `index` in a table row.
    pub fn from_index(index: u8) -> Self {
        match index {
            0 => Self::Axiom,
            1 => Self::Def,
            2 => Self::Thm,
            3 => Self::Opaque,
            4 => Self::Quot,
            5 => Self::Induct,
            6 => Self::Ctor,
            _ => Self::Rec,
        }
    }

    pub fn from_code(code: u8) -> Option<Self> {
        Some(match code {
            b'a' => Self::Axiom,
            b'd' => Self::Def,
            b't' => Self::Thm,
            b'o' => Self::Opaque,
            b'q' => Self::Quot,
            b'i' => Self::Induct,
            b'c' => Self::Ctor,
            b'r' => Self::Rec,
            _ => return None,
        })
    }
}

/// An import of a module.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Import {
    pub module: NameId,
    /// `import all`: the importer sees the private part.
    pub all: bool,
    /// `public import`: importers of the importer see it too.
    pub exported: bool,
    /// `meta import`.
    pub meta: bool,
}

/// A module of the environment.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ModuleInfo {
    pub name: NameId,
    /// Whether the file uses the module system (`module` header).
    pub is_module: bool,
    pub imports: Vec<Import>,
}

/// `Lean.Meta.InstanceEntry`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Instance {
    pub name: NameId,
    pub priority: u32,
    pub keys: Vec<Key>,
    pub synth_order: Vec<u32>,
    pub scope: Scope,
}

/// Where a simp theorem comes from (`Lean.Meta.Origin`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SimpOrigin {
    Decl { name: NameId, post: bool, inv: bool },
    Other(NameId),
}

/// `Lean.Meta.SimpTheorem`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SimpTheorem {
    pub keys: Vec<Key>,
    pub lparams: Vec<NameId>,
    /// The constant that proves the theorem; `None` when the proof is a
    /// term that the export does not carry.
    pub proof: Option<NameId>,
    pub priority: u32,
    pub post: bool,
    pub perm: bool,
    pub origin: Option<SimpOrigin>,
    pub rfl: bool,
    pub backward_rfl: bool,
}

/// `Lean.Meta.SimpEntry`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SimpEntry {
    Thm(SimpTheorem),
    ToUnfold(NameId),
    ToUnfoldThms(NameId, Vec<NameId>),
}

/// A field of a structure (`Lean.StructureFieldInfo`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StructureField {
    pub name: NameId,
    pub proj: NameId,
    /// The parent structure when the field is a subobject (`toParent`).
    pub subobject: Option<NameId>,
    pub binder_info: crate::expr::BinderInfo,
}

/// A parent of a structure (`Lean.StructureParentInfo`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StructureParent {
    pub structure: NameId,
    pub proj: NameId,
    pub subobject: bool,
}

/// One entry of the auxiliary information.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Entry {
    /// The constants a module shows in the exported view, sorted by name,
    /// with the kind each has in that view.
    Consts { names: Vec<NameId>, kinds: Vec<ConstKind> },
    /// The constants of the module that exist for metaprograms only.
    Meta(Vec<NameId>),
    /// The axioms a constant depends on, through its proof too (sorted by
    /// `Name.lt`).  Constants that depend on none have no entry.
    Axioms { name: NameId, axioms: Vec<NameId> },
    Instance(Instance),
    DefaultInstance { class: NameId, instance: NameId, priority: u32 },
    Simp { set: NameId, scope: Scope, entry: SimpEntry },
    Class { name: NameId, out_params: Vec<u32> },
    Protected(NameId),
    Namespace(NameId),
    Alias { alias: NameId, target: NameId },
    Reducibility { name: NameId, status: Reducibility },
    Structure { name: NameId, field_names: Vec<NameId>, fields: Vec<StructureField>, parents: Vec<StructureParent> },
}

/// The auxiliary information of an environment: its modules in import
/// order, and the entries with the index of the module that registered each.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct AuxInfo {
    pub modules: Vec<ModuleInfo>,
    pub entries: Vec<(u32, Entry)>,
}

impl AuxInfo {
    pub fn module_index(&self, name: NameId) -> Option<u32> {
        self.modules.iter().position(|m| m.name == name).map(|i| i as u32)
    }

    /// The entries registered by module `index`.
    pub fn entries_of(&self, index: u32) -> impl Iterator<Item = &Entry> {
        self.entries.iter().filter(move |(m, _)| *m == index).map(|(_, e)| e)
    }
}
