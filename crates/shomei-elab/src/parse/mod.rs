//! A native port of Lean's parser, from leap-elab: the token table,
//! whitespace and comments, positions as Lean records them, syntax
//! categories, the Pratt-style leading and trailing parsers, the builtin
//! parsers and the syntax that imported modules and the file itself
//! declare.  Its output is the `Syntax` the elaborator consumes, the same
//! trees Lean's parser makes.
pub mod chars;
pub mod engine;
pub mod eval;
pub mod flat_export;
pub mod flat_parsers;
pub mod kind_set;
pub mod lex;
pub mod module;
pub mod parsers;
pub mod state;
pub mod stx;
pub mod tokens;
