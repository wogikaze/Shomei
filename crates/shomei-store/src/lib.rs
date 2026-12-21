//! Term storage for Shomei: names, universe levels and terms with maximal
//! sharing, in three tiers of different lifetimes.
//!
//! See `architecture/core-representation.md` in the specification.
//!
//! - [`name`], [`level`]: tables shared by the session.
//! - [`expr`]: term nodes with the data Lean caches for an `Expr`.
//! - [`store`]: the persistent tier, the scratch tier and proof-state regions.
//! - [`ops`]: substitution and abstraction.
//! - [`decl`], [`ndjson`]: kernel declarations and the lean4export format.
//! - [`aux`]: the entries of Lean's environment extensions.
//! - [`s2`]: comparing two elaborations of a declaration.
//! - [`env`]: the tables of declarations and auxiliary information, and the
//!   view a file has of them.
//! - [`pack`]: environment packs, the tables as a file that is opened by
//!   mapping it.
//! - [`shared`], [`intern`]: the append-only storage and hash-consing tables
//!   underneath.

pub mod aux;
pub mod decl;
pub mod env;
pub mod expr;
pub mod hash;
pub mod intern;
pub mod json;
pub mod level;
pub mod name;
pub mod ndjson;
pub mod ops;
pub mod pack;
pub mod s2;
pub mod shared;
pub mod store;

pub use decl::Decl;
pub use expr::{BinderInfo, E, ExprId, FVarId, KVId, MVarId, NatLit, Node};
pub use level::{L, LMVarId, LevelId, Levels, LevelsId};
pub use name::{NameId, Names, Part, StrId};
pub use store::{Mark, RegionChain, Scratch, Store, Terms, debug_expr};
