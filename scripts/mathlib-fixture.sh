#!/usr/bin/env bash
# Make the project of the Mathlib tactic fixture
# (crates/shomei-build/tests/fixtures/mathlib-tactics) at a directory, next to
# a built checkout of a corpus that imports Mathlib, whose packages it links:
# only the fixture's own files are built.
#
#   scripts/mathlib-fixture.sh DIR          # sources linked from the repository
#   scripts/mathlib-fixture.sh DIR --copy   # sources copied (a scratch project)
#
# The corpus is $SHOMEI_CORPORA/pfr (default ~/.cache/shomei/corpora/pfr), as
# scripts/corpus.sh prepares it.  Then, for instance:
#
#   shomei check --host lean -d DIR
set -euo pipefail

dir="${1:?usage: scripts/mathlib-fixture.sh DIR [--copy]}"
mode="${2:-}"
corpus="${SHOMEI_CORPORA:-$HOME/.cache/shomei/corpora}/pfr"
here="$(cd "$(dirname "$0")/.." && pwd)"
sources="$here/crates/shomei-build/tests/fixtures/mathlib-tactics"

[ -d "$corpus/.lake/packages/mathlib" ] || { echo "no built checkout of PFR at $corpus (scripts/corpus.sh pfr)" >&2; exit 1; }
mkdir -p "$dir/.lake"
cp "$corpus/lean-toolchain" "$dir/lean-toolchain"
# The corpus's configuration up to its libraries, under the fixture's name.
awk '/^\[\[lean_lib\]\]/ { exit } { print }' "$corpus/lakefile.toml" \
    | sed '0,/^name = .*/s//name = "mtac"/; s/^defaultTargets = .*/defaultTargets = ["MTac"]/' > "$dir/lakefile.toml"
printf '[[lean_lib]]\nname = "MTac"\n' >> "$dir/lakefile.toml"
sed 's/"name": "PFR"/"name": "mtac"/' "$corpus/lake-manifest.json" > "$dir/lake-manifest.json"
ln -sfn "$corpus/.lake/packages" "$dir/.lake/packages"
if [ "$mode" = "--copy" ]; then
    cp -r "$sources/MTac" "$sources/MTac.lean" "$dir/"
else
    ln -sfn "$sources/MTac" "$dir/MTac"
    ln -sfn "$sources/MTac.lean" "$dir/MTac.lean"
fi
echo "$dir"
