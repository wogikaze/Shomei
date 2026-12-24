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
sync_file() {
    local src="$1" dst="$2"
    mkdir -p "$(dirname "$dst")"
    if [ ! -f "$dst" ] || ! cmp -s "$src" "$dst"; then
        cp "$src" "$dst"
    fi
}
tmp="$dir/.lake/.mathlib-fixture.$$"
trap 'rm -f "$tmp"' EXIT
sync_file "$corpus/lean-toolchain" "$dir/lean-toolchain"
# The corpus's configuration up to its libraries, under the fixture's name.  An unchanged file keeps its
# timestamp, so Lake does not build the fixture again.
awk '/^\[\[lean_lib\]\]/ { exit } { print }' "$corpus/lakefile.toml" \
    | sed '0,/^name = .*/s//name = "mtac"/; s/^defaultTargets = .*/defaultTargets = ["MTac"]/' > "$tmp"
printf '[[lean_lib]]\nname = "MTac"\n' >> "$tmp"
sync_file "$tmp" "$dir/lakefile.toml"
sed 's/"name": "PFR"/"name": "mtac"/' "$corpus/lake-manifest.json" > "$tmp"
sync_file "$tmp" "$dir/lake-manifest.json"
rm -f "$tmp"
ln -sfn "$corpus/.lake/packages" "$dir/.lake/packages"
if [ "$mode" = "--copy" ]; then
    # Keep unchanged files' timestamps, so Lake does not build the fixture again.
    if [ -L "$dir/MTac" ]; then rm "$dir/MTac"; fi
    if [ -L "$dir/MTac.lean" ]; then rm "$dir/MTac.lean"; fi
    while IFS= read -r -d '' src; do
        sync_file "$src" "$dir/${src#"$sources"/}"
    done < <(find "$sources/MTac" -type f -print0)
    sync_file "$sources/MTac.lean" "$dir/MTac.lean"
    if [ -d "$dir/MTac" ]; then
        while IFS= read -r -d '' dst; do
            rel="${dst#"$dir"/}"
            [ -f "$sources/$rel" ] || rm -f "$dst"
        done < <(find "$dir/MTac" -type f -print0)
    fi
else
    rm -rf "$dir/MTac" "$dir/MTac.lean"
    ln -sfn "$sources/MTac" "$dir/MTac"
    ln -sfn "$sources/MTac.lean" "$dir/MTac.lean"
fi
echo "$dir"
