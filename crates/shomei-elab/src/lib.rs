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
pub mod elab;
pub mod env;
pub mod expr;
pub mod front;
pub mod info;
pub mod level;
pub mod meta;
pub mod modules;
pub mod name;
pub mod parse;
pub mod pretty;
pub mod shared;
pub mod syntax;
pub mod term;
pub mod units;
