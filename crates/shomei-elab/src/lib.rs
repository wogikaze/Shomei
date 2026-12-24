//! Shomei's parser and elaborator.
//!
//! Large parts of this crate are ported from leap-elab (Apache-2.0, see
//! `NOTICE`): Lean's parser combinators, and later the elaborator.  The
//! modules `name`, `level`, `expr` and `env` give Shomei's store and
//! environment the interface that code expects.

// Parts of the ported code are not reached yet: the elaborator that uses
// them comes after the parser.
#![allow(dead_code)]

pub mod artifact;
pub mod branch_terms;
pub mod build;
pub mod clock;
pub mod core;
pub mod display;
pub mod driver;
pub mod editor;
pub mod elab;
pub mod env;
pub mod expr;
pub mod front;
pub mod info;
pub mod instr;
pub mod json;
pub mod kernel;
pub mod known;
pub mod lean_map;
pub mod lean_rt;
pub mod level;
pub mod lsp;
pub mod meta;
pub mod modules;
pub mod name;
pub mod parse;
pub mod pp;
pub mod pretty;
pub mod reads;
pub mod record;
pub mod record_bin;
pub mod shared;
pub mod stack;
pub mod syntax;
pub mod tactic_dump;
pub mod term;
pub mod units;

/// What the elaborator can do, as a number that changes when it does: a result kept from an earlier run (a
/// module's artifact) is not taken for what this elaborator would find.
pub const REVISION: u32 = 1;
