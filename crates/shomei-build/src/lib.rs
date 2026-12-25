//! Building with Shomei: making environment packs from the host's view of
//! the dependencies, checking projects on top of them, writing the checked
//! environment out, comparing environments, and measuring all of it.

pub mod catalog;
pub mod costs;
pub mod diff;
pub mod display;
pub mod export;
pub mod fallback;
pub mod goals;
pub mod host_times;
pub mod mutation;
pub mod kernel;
pub mod lsp;
pub mod measure;
pub mod pack_build;
pub mod parts;
pub mod project;
pub mod elab_data;
pub mod read;
pub mod rejections;
pub mod proofs;
pub mod server;
pub mod statements;
pub mod stub;

pub use pack_build::{PackOptions, PackReport, build_pack};
pub use project::{ProjectOptions, ProjectReport, check_project};
