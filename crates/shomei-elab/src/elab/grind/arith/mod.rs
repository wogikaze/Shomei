//! The arithmetic solvers (`Lean/Meta/Tactic/Grind/Arith`).
#![forbid(unsafe_code)]
pub(in crate::elab) mod alg;
pub(in crate::elab) mod cutsat;
pub(in crate::elab) mod cutsat_cnstr;
pub(in crate::elab) mod cutsat_poly;
pub(in crate::elab) mod cutsat_proof;
pub(in crate::elab) mod cutsat_search;
pub(in crate::elab) mod linear;
pub(in crate::elab) mod linear_proof;
pub(in crate::elab) mod poly;
pub(in crate::elab) mod ring;
pub(in crate::elab) mod ring_proof;
