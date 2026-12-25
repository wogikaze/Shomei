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
#   SHOMEI_CORPORA    corpus checkouts made by scripts/corpus.sh
#   SHOMEI_LEAN_TESTS Lean's tests of errors (default: tests/elab_fail of the
#                     checkout scripts/corpus.sh makes)
#   SHOMEI_EXTERNAL_KERNELS  kernels outside Shomei, `name=command` per line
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
M0.4)
    cargo test --workspace
    # Kernels outside Shomei for what it writes: the official one, which
    # comes with the toolchain, and Gruszka from the Arena's checkers (it
    # takes the environment as susz, packed by its own script).
    lean_bin="${SHOMEI_LEAN_HOME:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}/bin"
    gruszka="${SHOMEI_ARENA:-$HOME/wgkz/lean-kernel-arena}/_build/checkers/gruszka/src"
    official="official=PATH='$lean_bin':\"\$PATH\" '$lean_bin/leanchecker' --from-export {}"
    independent="gruszka='$gruszka/scripts/arena-run' {} 8"
    # The module stage on a small project, the written environment, the
    # differ and the measurement harness; the command itself.
    SHOMEI_EXTERNAL_KERNELS="${SHOMEI_EXTERNAL_KERNELS:-$official
$independent}" cargo test --release -p shomei-build --test project_gate -- --nocapture
    cargo test --release -p shomei-cli -- --nocapture
    # The corpora end to end, with an independent kernel on what is
    # written (the official one takes most of an hour on each), and Leap
    # against the official toolchain.
    scripts/corpus.sh
    scripts/corpus.sh --leap
    SHOMEI_EXTERNAL_KERNELS="${SHOMEI_EXTERNAL_KERNELS:-$independent}" \
        cargo test --release -p shomei-build --test project_gate -- --ignored --nocapture --test-threads 1
    ;;
M1.1)
    cargo test --workspace
    # The parser and the commands that extend syntax, on a small project
    # (what Shomei follows from the text against what the host recorded),
    # the cost of macro expansion, and every source of the corpora and of
    # their packs.
    scripts/corpus.sh
    cargo test --release -p shomei-elab
    cargo test --release -p shomei-build --test parse_gate -- --include-ignored --nocapture --test-threads 1
    ;;
M1.2)
    cargo test --workspace
    # The elaborator of terms on a small project: every statement Shomei
    # makes is the host's, what the host rejects of the statements broken
    # mechanically is not accepted, and instances through stacked diamonds
    # are found in linear time.
    scripts/corpus.sh
    cargo test --release -p shomei-elab
    # The same over the corpora, and Lean's own tests of errors.
    cargo test --release -p shomei-build --test statement_gate -- --include-ignored --nocapture --test-threads 1
    ;;
M1.3)
    cargo test --workspace
    # The stages of the fallback on a small project: what Shomei makes
    # before the host's part of a file is there and what of it stands, the
    # proof-body and declaration stages, what an edit makes run again, and
    # proofs left out of what the host is given.
    scripts/corpus.sh
    # The same over the corpora (each is built once more without its
    # proofs), and what one fallback costs the host at least.
    cargo test --release -p shomei-build --test stage_gate -- --include-ignored --nocapture --test-threads 1
    ;;
M1.4)
    cargo test --workspace
    # Terms written out and read back: the statements of the corpora and
    # parts of them, each as text that is meant to read back; a text is
    # marked when it reads back as the term, and no marked text may read
    # back as another (the share of marked texts is premise V12).
    scripts/corpus.sh
    cargo test --release -p shomei-build --test display_gate -- --include-ignored --nocapture --test-threads 1
    # The server: candidates of every kind on one snapshot at once, the
    # snapshot unchanged, a cut-off candidate without effect on the others.
    cargo test --release -p shomei-build --test server_gate -- --nocapture --test-threads 1
    ;;
M2.1)
    cargo test --workspace
    # The proofs Shomei makes itself: a theorem whose statement and proof
    # are its own is checked by the kernel as Shomei made it.  Over the
    # corpora: how many theorems are its own, why the others are not, and
    # no proof of its making that the kernel turns down.
    scripts/corpus.sh
    cargo test --release -p shomei-build --test proof_gate -- --include-ignored --nocapture --test-threads 1
    # The goals after each tactic of the proofs Shomei makes are the
    # host's: as many, in the same order, with the same hypotheses and
    # targets (premise V5); `simp` takes time in proportion to its rewrites.
    cargo test --release -p shomei-build --test goal_gate -- --include-ignored --nocapture --test-threads 1
    ;;
M2.2)
    cargo test --workspace
    scripts/corpus.sh
    # The tactics of libraries that Shomei has its own versions of, on a
    # small project that imports Mathlib: every theorem is Shomei's own,
    # and the goals after each tactic are the host's.
    cargo test --release -p shomei-build --test mathlib_gate -- --include-ignored --nocapture --test-threads 1
    # Proofs broken mechanically, one change to a theorem a round, on the
    # first tier's fixture, that project and the corpora: none that the
    # official Lean turns down is taken for Shomei's own (S1).
    cargo test --release -p shomei-build --test mutation_gate a_broken_proof -- --include-ignored --nocapture --test-threads 1
    # The proofs of the corpora: the kernel turns down none that Shomei
    # makes, and what those of each decision procedure cost it (time
    # against making them, size against the host's) is within the budget.
    cargo test --release -p shomei-build --test proof_gate -- --include-ignored --nocapture --test-threads 1
    # The goals after each tactic, and the statements, are the host's.
    cargo test --release -p shomei-build --test goal_gate -- --include-ignored --nocapture --test-threads 1
    cargo test --release -p shomei-build --test statement_gate -- --include-ignored --nocapture --test-threads 1
    # The kernel on the Arena, with its large libraries.
    cargo test --release -p shomei-aitp --test arena_suite -- --include-ignored
    ;;
M2.4)
    cargo test --workspace
    # The server: proofs step by step, their kept states, batches that share
    # their beginnings, the fallback to the host, the language server.
    for test in server_gate proofs_gate fallback_gate lsp_gate; do
        cargo test --release -p shomei-build --test "$test" -- --include-ignored --nocapture --test-threads 1
    done
    # The same over theorems on Mathlib (the pack is the one of M2.2), and
    # how long a candidate takes.
    cargo test --release -p shomei-build --test interactive_gate -- --include-ignored --nocapture --test-threads 1
    # Several modules at once say of the corpora what one after the other does.
    cargo test --release -p shomei-build --test modules_gate -- --include-ignored --nocapture --test-threads 1
    ;;
M3.1)
    cargo test --workspace
    # Definitions, instances, structures and classes made by Shomei: all
    # that a command makes is held against the host's (S2).  On a small
    # project every one is Shomei's own; over the corpora: how many are,
    # why the others are not, and no difference from the host.
    scripts/corpus.sh
    cargo test --release -p shomei-build --test definition_gate -- --include-ignored --nocapture --test-threads 1
    ;;
M3.2)
    cargo test --workspace
    # The kernel on the Arena: what its cases on inductive types, large
    # elimination and universes reject is rejected.
    cargo test --release -p shomei-aitp --test arena_suite -- --include-ignored
    # Inductive types and matches: what a command makes, auxiliary
    # declarations included, is what the host makes, no more and no less.
    scripts/corpus.sh
    cargo test --release -p shomei-build --test definition_gate -- --include-ignored --nocapture --test-threads 1
    ;;
M3.3)
    cargo test --workspace
    # Recursion on the corpora that use it most: the definitions are the
    # host's, and so is what becomes of the proofs that build on them.
    scripts/corpus.sh
    SHOMEI_CORPUS=cedar,comppoly cargo test --release -p shomei-build --test definition_gate -- --include-ignored --nocapture --test-threads 1
    SHOMEI_CORPUS=cedar,comppoly cargo test --release -p shomei-build --test proof_gate -- --include-ignored --nocapture --test-threads 1
    ;;
M4.1)
    cargo test --workspace
    scripts/corpus.sh
    # The display builtins: goals with the frequent notations are shown as
    # Lean shows them and read back, and the statements of the corpora read
    # back as before.
    cargo test --release -p shomei-build --test display_gate -- --include-ignored --nocapture --test-threads 1
    ;;
M4.2)
    cargo test --workspace
    scripts/corpus.sh
    # Fingerprints: a builtin that stands for the code of a library is in
    # force over that code only (white space and comments aside), and the
    # code of the libraries under the corpora is registered.
    cargo test --release -p shomei-build --test catalog_gate -- --include-ignored --nocapture --test-threads 1
    ;;
*)
    echo "usage: scripts/gate.sh <sub-goal>, one of: M0.1 M0.2 M0.3 M0.4 M1.1 M1.2 M1.3 M1.4 M2.1 M2.2 M2.4 M3.1 M3.2 M3.3 M4.1 M4.2" >&2
    exit 64
    ;;
esac
