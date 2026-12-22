#!/usr/bin/env bash
# Prepare checkouts of the group-1 corpora (quality/corpora.md of the spec)
# that build with Lean v4.36.0, for the gates that run whole projects.
#
#   scripts/corpus.sh               # all of them
#   scripts/corpus.sh con-nf pfr    # the named ones
#   scripts/corpus.sh --leap [...]  # second checkouts, <name>-leap, for Leap
#   scripts/corpus.sh lean4-tests   # Lean's own tests of errors alone
#
# The checkouts go to $SHOMEI_CORPORA (default ~/.cache/shomei/corpora); a
# corpus is the directory (or link) of its name there.  Mathlib and the
# packages below it are not fetched or built again: they are linked from a
# built checkout of the reference revision fc4f59e577fe at $SHOMEI_MATHLIB
# (for Leap, which has its own cache of built dependencies, cloned from it
# without the built files).  The other packages a project names are fetched
# by the host when it builds the project.
set -euo pipefail

corpora="${SHOMEI_CORPORA:-$HOME/.cache/shomei/corpora}"
mathlib="${SHOMEI_MATHLIB:-$HOME/wgkz/lean-kernel-arena/_build/tests/work/mathlib/src}"

# name, repository, revision, directory of the Lake project in it
table="
con-nf leanprover-community/con-nf 4f2d84a7e6 .
pfr teorth/pfr 54dc86a9c2 .
flt ImperialCollegeLondon/FLT c507a32267 .
pnt AlexKontorovich/PrimeNumberTheoremAnd 471f10c816 .
cedar cedar-policy/cedar-spec 326d93c24490c90607a3e257318e9c6a049c8116 cedar-lean
"

suffix=""
if [ "${1:-}" = "--leap" ]; then
  suffix="-leap"
  shift
fi
wanted=("$@")
mkdir -p "$corpora"
while read -r name repo rev subdir; do
  [ -n "$name" ] || continue
  if [ ${#wanted[@]} -gt 0 ] && [[ ! " ${wanted[*]} " == *" $name "* ]]; then
    continue
  fi
  clone="$corpora/$name$suffix"
  if [ "$subdir" != "." ]; then
    clone="$corpora/.$name$suffix"
  fi
  if [ ! -d "$clone/.git" ]; then
    git clone --quiet "https://github.com/$repo" "$clone"
  fi
  if ! git -C "$clone" rev-parse --quiet --verify "$rev^{commit}" >/dev/null; then
    git -C "$clone" fetch --quiet origin
  fi
  git -C "$clone" checkout --quiet --detach "$rev"
  dir="$corpora/$name$suffix"
  if [ "$subdir" != "." ] && [ ! -e "$dir" ]; then
    ln -s "$clone/$subdir" "$dir"
  fi
  if [ "$(cat "$dir/lean-toolchain")" != "leanprover/lean4:v4.36.0" ]; then
    echo "$name: $(cat "$dir/lean-toolchain") is not Lean v4.36.0" >&2
    exit 1
  fi
  # Link Mathlib and what is below it, when the project pins the revisions
  # the built checkout has.
  link() { # package name, checkout
    local pinned have
    pinned="$(python3 -I - "$dir/lake-manifest.json" "$1" <<'PY'
import json, sys
for p in json.load(open(sys.argv[1]))["packages"]:
    if p["name"] == sys.argv[2]:
        print(p.get("rev", ""))
PY
)"
    [ -n "$pinned" ] || return 0
    have="$(git -C "$2" rev-parse HEAD)"
    if [ "$pinned" != "$have" ]; then
      echo "$name: pins $1 at $pinned, the built checkout has $have" >&2
      exit 1
    fi
    if [ ! -e "$dir/.lake/packages/$1" ]; then
      mkdir -p "$dir/.lake/packages"
      if [ -n "$suffix" ]; then
        # Leap keeps its own build results under a package's `.lake`: it
        # gets a checkout of its own, without the built files.
        git clone --quiet --shared "$2" "$dir/.lake/packages/$1"
        git -C "$dir/.lake/packages/$1" -c advice.detachedHead=false checkout --quiet --detach "$pinned"
      else
        ln -s "$2" "$dir/.lake/packages/$1"
      fi
    fi
  }
  if grep -q '"name": *"mathlib"' "$dir/lake-manifest.json"; then
    link mathlib "$mathlib"
    for package in "$mathlib"/.lake/packages/*; do
      link "$(basename "$package")" "$package"
    done
  fi
  echo "$name$suffix: $dir at $(git -C "$clone" rev-parse --short=10 HEAD)"
done <<<"$table"

# Lean's own tests of errors (the test of rejection, M1.2): the directory
# tests/elab_fail of the toolchain's revision, at lean4-tests.
tests="$corpora/lean4-tests"
if [ -z "$suffix" ] && { [ ${#wanted[@]} -eq 0 ] || [[ " ${wanted[*]} " == *" lean4-tests "* ]]; }; then
  if [ ! -e "$tests" ]; then
    git clone --quiet --depth 1 --branch v4.36.0 --filter=blob:none --sparse https://github.com/leanprover/lean4 "$tests"
    git -C "$tests" sparse-checkout set tests/elab_fail
  fi
  echo "lean4-tests: $tests ($(find -L "$tests/tests/elab_fail" -maxdepth 1 -name '*.lean' | wc -l) files)"
fi
