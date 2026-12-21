//! Kernel declarations, as the kernel and the export format see them.
//!
//! A [`Decl`] is one unit handed to the kernel: a single constant, or a
//! mutual inductive block with its constructors and recursors.
//! The fields are those of `Lean.ConstantInfo` that lean4export 3.1 writes.

use crate::{expr::ExprId, name::NameId};

/// The name, universe parameters and type every constant has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstVal {
    pub name: NameId,
    pub lparams: Vec<NameId>,
    pub ty: ExprId,
}

/// `ReducibilityHints`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

/// `DefinitionSafety`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Safety {
    Unsafe,
    Safe,
    Partial,
}

/// `QuotKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveType {
    pub val: ConstVal,
    pub num_params: u32,
    pub num_indices: u32,
    pub all: Vec<NameId>,
    pub ctors: Vec<NameId>,
    pub num_nested: u32,
    pub is_rec: bool,
    pub is_unsafe: bool,
    pub is_reflexive: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constructor {
    pub val: ConstVal,
    pub induct: NameId,
    pub cidx: u32,
    pub num_params: u32,
    pub num_fields: u32,
    pub is_unsafe: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecRule {
    pub ctor: NameId,
    pub nfields: u32,
    pub rhs: ExprId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recursor {
    pub val: ConstVal,
    pub all: Vec<NameId>,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_motives: u32,
    pub num_minors: u32,
    pub rules: Vec<RecRule>,
    pub k: bool,
    pub is_unsafe: bool,
}

/// One unit handed to the kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decl {
    Axiom {
        val: ConstVal,
        is_unsafe: bool,
    },
    Def {
        val: ConstVal,
        value: ExprId,
        hints: Hints,
        safety: Safety,
        all: Vec<NameId>,
    },
    Thm {
        val: ConstVal,
        /// The proof.  `None` in an environment that keeps statements only:
        /// nothing that depends on a theorem can observe its proof.
        value: Option<ExprId>,
        all: Vec<NameId>,
    },
    Opaque {
        val: ConstVal,
        value: ExprId,
        is_unsafe: bool,
        all: Vec<NameId>,
    },
    Quot {
        val: ConstVal,
        kind: QuotKind,
    },
    Inductive {
        types: Vec<InductiveType>,
        ctors: Vec<Constructor>,
        recs: Vec<Recursor>,
    },
}

impl Decl {
    /// The constants the unit declares, in the order of the export record.
    pub fn consts(&self) -> Vec<&ConstVal> {
        match self {
            Decl::Axiom { val, .. }
            | Decl::Def { val, .. }
            | Decl::Thm { val, .. }
            | Decl::Opaque { val, .. }
            | Decl::Quot { val, .. } => vec![val],
            Decl::Inductive { types, ctors, recs } => types
                .iter()
                .map(|t| &t.val)
                .chain(ctors.iter().map(|c| &c.val))
                .chain(recs.iter().map(|r| &r.val))
                .collect(),
        }
    }

    /// The name that identifies the unit: the constant, or the first type of
    /// an inductive block.
    pub fn main_name(&self) -> NameId {
        self.consts().first().map_or(NameId::ANON, |c| c.name)
    }

    /// Every term the unit holds: types, values and recursor rules.
    pub fn exprs(&self) -> Vec<ExprId> {
        let mut out: Vec<ExprId> = self.consts().iter().map(|c| c.ty).collect();
        match self {
            Decl::Def { value, .. } | Decl::Opaque { value, .. } => out.push(*value),
            Decl::Thm { value, .. } => out.extend(*value),
            Decl::Inductive { recs, .. } => {
                out.extend(recs.iter().flat_map(|r| r.rules.iter().map(|rule| rule.rhs)))
            }
            Decl::Axiom { .. } | Decl::Quot { .. } => {}
        }
        out
    }

    /// A short word for the kind of the unit, as in the export format.
    pub fn kind(&self) -> &'static str {
        match self {
            Decl::Axiom { .. } => "axiom",
            Decl::Def { .. } => "def",
            Decl::Thm { .. } => "thm",
            Decl::Opaque { .. } => "opaque",
            Decl::Quot { .. } => "quot",
            Decl::Inductive { .. } => "inductive",
        }
    }
}
