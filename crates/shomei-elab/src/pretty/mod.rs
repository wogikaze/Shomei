//! A port of Lean 4.35's pretty printer: `Std.Format` and its layout, the formatter and parenthesizer that turn
//! syntax back into text along the parsers' definitions, the delaborator (`Expr` to `Syntax`), and message data.
pub mod format;
pub mod formatter;
pub mod names;
pub mod parenthesizer;
pub mod sanitize;
