#!/usr/bin/env bash
# Run the tests of a roadmap sub-goal (roadmap/milestones.md of the
# specification), including the ones `cargo test --workspace` leaves out
# because they need minutes or external checkouts.
#
#   scripts/gate.sh M0.1
#
# External resources are located by environment variables, with the layout of
# the development machine as the default:
#   SHOMEI_ARENA   Lean Kernel Arena checkout with `_build/tests` built
set -euo pipefail
cd "$(dirname "$0")/.."
export SHOMEI_REQUIRE_GATES=1

case "${1:-}" in
M0.1)
    cargo test --workspace
    # Storage: maximal sharing, the three tiers, agreement with Lean's hashes.
    cargo test --release -p shomei-store
    # Kernel: every Arena case through the command, the batch checker and
    # the sessions of the embedding API, including the library exports.
    cargo test --release -p shomei-aitp --test arena_suite -- --include-ignored
    ;;
*)
    echo "usage: scripts/gate.sh <sub-goal>, one of: M0.1" >&2
    exit 64
    ;;
esac
