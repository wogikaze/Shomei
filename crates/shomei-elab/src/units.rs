//! Native work units (ideas/heartbeats.md, rules 3 and 4): one unit per work item native code executes, counted by
//! the primitives that consume the items, per path. Code charges through [`unit`] for one item and [`blocks`] for a bulk
//! primitive's input; there is no way to add an amount of one's choosing.

use std::cell::Cell;

/// What a unit was spent on: the primitive or engine loop that consumed the item.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Path {
    /// The term store: a lookup of a node, and one more when the node is made.
    Store,
    /// A node visited by a shared term traversal (a probe of its traversal cache).
    Traverse,
    /// A `whnf` call past its easy cases, and each transition it takes.
    Whnf,
    /// A unification pair processed.
    Defeq,
    /// A node whose type inference visits.
    Infer,
    /// A step of a typeclass search's generator or consumer.
    Synth,
    /// A discrimination-tree key computed for an insertion or visible-subtree match.
    Discr,
    /// A step of a term order comparison (`acLt`).
    Order,
    /// An assignment of the metavariable state undone or replayed, returning to a saved state.
    State,
    /// A pair of nodes a structural comparison (Lean's `Expr.eqv`) visits.
    Eqv,
}

pub const PATHS: [Path; 10] =
    [Path::Store, Path::Traverse, Path::Whnf, Path::Defeq, Path::Infer, Path::Synth, Path::Discr, Path::Order, Path::State, Path::Eqv];

impl Path {
    pub fn name(self) -> &'static str {
        match self {
            Path::Store => "store",
            Path::Traverse => "traverse",
            Path::Whnf => "whnf",
            Path::Defeq => "defeq",
            Path::Infer => "infer",
            Path::Synth => "synth",
            Path::Discr => "discr",
            Path::Order => "order",
            Path::State => "state",
            Path::Eqv => "eqv",
        }
    }
}

thread_local! {
    static UNITS: [Cell<u64>; PATHS.len()] = const { [const { Cell::new(0) }; PATHS.len()] };
}

/// What a unit of each path costs, in thousandths of a counted Lean allocation, in [`PATHS`] order: each path's
/// instructions per unit, measured in isolation by R1 (`r1_instructions_per_unit_by_path`), over the 532 instructions
/// lean-rt spends per counted allocation running Lean code, both on bx_zaughzk4 with the release build
/// (ideas/heartbeats.md, "The cost of a unit"). Measured, never tuned: a command over stock under these costs is work to
/// cut in leap.
pub const PATH_COST: [u64; PATHS.len()] = [432, 770, 1475, 7581, 2119, 23942, 10294, 2614, 67, 446];

/// This thread's units so far, each at its path's cost, in thousandths of a counted Lean allocation.
pub fn cost() -> u64 {
    by_path().iter().zip(PATH_COST).map(|(&n, c)| n * c).sum()
}

/// One work item consumed on `path`.
#[inline(always)]
pub fn unit(path: Path) {
    UNITS.with(|u| u[path as usize].set(u[path as usize].get() + 1));
}

/// A bulk primitive on `path` read `bytes` bytes of its logical input (64-bit words as 8 each): `ceil(bytes / 64)` units,
/// none for an empty input.
#[inline(always)]
pub fn blocks(path: Path, bytes: usize) {
    let n = bytes.div_ceil(64) as u64;
    UNITS.with(|u| u[path as usize].set(u[path as usize].get() + n));
}

/// This thread's units so far, per path, in [`PATHS`] order.
pub fn by_path() -> [u64; PATHS.len()] {
    UNITS.with(|u| std::array::from_fn(|i| u[i].get()))
}

/// Set this thread's units back to `saved` (from [`by_path`]): the work done since belongs to another owner (import
/// work, which no command's count includes).
pub fn restore(saved: [u64; PATHS.len()]) {
    UNITS.with(|u| for (c, n) in u.iter().zip(saved) { c.set(n) });
}

/// This thread's units so far.
pub fn total() -> u64 {
    by_path().iter().sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blocks_are_whole_64_byte_blocks() {
        let before = by_path()[Path::Store as usize];
        blocks(Path::Store, 0);
        blocks(Path::Store, 1);
        blocks(Path::Store, 64);
        blocks(Path::Store, 65);
        assert_eq!(by_path()[Path::Store as usize] - before, 0 + 1 + 1 + 2);
    }
}
