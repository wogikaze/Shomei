//! Lean syntax for Shomei: lexing, scanning files for what changes the
//! syntax, and (from M1.1) parsing and macro expansion.

pub mod chars;
pub mod code;
pub mod lex;
pub mod scan;
