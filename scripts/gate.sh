#!/usr/bin/env bash
# Run the tests of a roadmap sub-goal (roadmap/milestones.md of the
# specification), including the ones `cargo test --workspace` leaves out
# because they need minutes or external checkouts.
#
#   scripts/gate.sh M0.1
#
# External resources are located by environment variables, with the layout of
# the development machine as the default (docs/gates.md):
#   SHOMEI_ARENA      Lean Kernel Arena checkout with `_build/tests` built
#   SHOMEI_LEAN_HOME  official Lean 4.36.0 toolchain (default: elan's)
#   SHOMEI_LEAP       Leap binary
#   SHOMEI_MATHLIB    built checkout of Mathlib at the reference revision
set -euo pipefail
cd "$(dirname "$0")/.."
export SHOMEI_REQUIRE_GATES=1
dev_leap="$HOME/wgkz/archive-Shomei/benchmarks/repos/subset-study/dist/leap-4.36-0.10-linux-x86_64/bin/leap"
if [ -z "${SHOMEI_LEAP:-}" ] && [ -x "$dev_leap" ]; then
    export SHOMEI_LEAP="$dev_leap"
fi

case "${1:-}" in
M0.1)
    cargo test --workspace
    # Storage: maximal sharing, the three tiers, agreement with Lean's hashes.
    cargo test --release -p shomei-store
    # Kernel: every Arena case through the command, the batch checker and
    # the sessions of the embedding API, including the library exports.
    cargo test --release -p shomei-aitp --test arena_suite -- --include-ignored
    ;;
M0.2)
    cargo test --workspace
    # Host adapter and exporter: project resolution, deterministic exports
    # with visibility and scope, chosen declarations with their closure,
    # and Leap against the official toolchain.
    cargo test -p shomei-host -- --nocapture
    ;;
M0.3)
    cargo test --workspace
    # The syntax scanner, the environment tables and the pack format.
    cargo test -p shomei-syntax -p shomei-store
    # Packs from the host: isolation by import closure, and the Mathlib
    # pack checked by the kernel and opened in under 100 ms.
    cargo test --release -p shomei-build --test pack_gate -- --include-ignored --nocapture
    ;;
*)
    echo "usage: scripts/gate.sh <sub-goal>, one of: M0.1 M0.2 M0.3" >&2
    exit 64
    ;;
esac
