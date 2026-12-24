/// The version of AITP this crate is made from.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

#[cfg(feature = "attribution")]
mod residency;
#[cfg(feature = "attribution")]
pub mod heap_profile;
#[cfg(feature = "attribution")]
pub mod attribution;
pub mod arena;
pub mod declcost;
pub mod diag;
pub mod environment;
pub mod error;
pub mod hash;
pub mod embed;
pub mod kernel;
pub mod profiler;
pub mod reader;
pub mod sampler;
pub mod scheduler;
