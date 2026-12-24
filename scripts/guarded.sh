#!/usr/bin/env bash
# Run a command that cannot write into the built checkout of Mathlib the
# corpora link to, nor into the packages below it: they belong to somebody
# else, and Lake writes into a package's `.git/config` when the project spells
# its address in another way.
#
#   scripts/guarded.sh lake build
#
# The checkout ($SHOMEI_MATHLIB, as for scripts/corpus.sh) is mounted
# read-only for the command alone, so that a write fails.  Whether or not that
# is possible, the configurations and the revisions of the checkouts are
# compared before and after, and a difference is an error.
set -euo pipefail
mathlib="$(readlink -f "${SHOMEI_MATHLIB:-$HOME/wgkz/lean-kernel-arena/_build/tests/work/mathlib/src}")"

state() {
  for checkout in "$mathlib" "$mathlib"/.lake/packages/*; do
    echo "$checkout $(sha256sum <"$checkout/.git/config") $(git -C "$checkout" rev-parse HEAD)"
  done
}
before="$(state)"
status=0
if unshare --user --map-current-user --mount true 2>/dev/null; then
  # Root of this namespace is the user outside: files made in it are the user's.
  unshare --user --map-root-user --mount bash -c '
    set -e
    mount --bind "$1" "$1"
    mount -o remount,bind,ro "$1"
    if (: >"$1/.shomei-guard") 2>/dev/null; then echo "guarded: $1 can be written to" >&2; exit 125; fi
    shift
    exec "$@"' guarded "$mathlib" "$@" || status=$?
else
  echo "guarded: no read-only mount here; the checkouts are compared after the run" >&2
  "$@" || status=$?
fi
if [ "$(state)" != "$before" ]; then
  echo "guarded: a checkout below $mathlib was changed during the run:" >&2
  diff <(echo "$before") <(state) >&2 || true
  exit 124
fi
exit "$status"
