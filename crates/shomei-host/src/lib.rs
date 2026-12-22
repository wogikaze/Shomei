//! The host side of Shomei: asking a full Lean 4 implementation to build
//! projects and to write their environments in a form Shomei reads
//! (`architecture/environment-import.md` of the specification).
//!
//! - [`toolchain`]: locating the official Lean toolchain and Leap.
//! - [`workspace`]: Lake projects.
//! - [`tool`]: the host tool, a Lean program that writes declarations and
//!   auxiliary information (sources in `lean/`).
//! - [`host`]: the adapter over the two hosts.
//! - [`read`]: reading the tool's output into the term store.

pub mod host;
pub mod read;
pub mod tool;
pub mod toolchain;
pub mod workspace;

pub use host::{ExportRequest, Host, HostKind, Message};
pub use tool::{DeclFiles, HostTool, Level};
pub use toolchain::{HostError, Leap, LeanToolchain, Result};
pub use workspace::Workspace;
