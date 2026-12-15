#!/usr/bin/env bash
# rune2e.sh WORKTREE OUTDIR: the end-to-end instances of LAND_E2E_LIST on the built worktree (`e2e.py`, which says what it
# checks and writes).  Under the heavy lock, with nothing building in the worktree.  By hand, for the record alone:
#   flock "$LOCK" systemd-run --user --scope -p MemoryMax=24G -p MemorySwapMax=0 scripts/land/rune2e.sh WORKTREE OUTDIR
set -u
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
. "$here/config.sh"
[ $# -eq 2 ] || { echo "usage: rune2e.sh WORKTREE OUTDIR" >&2; exit 1; }
exec python3 "$here/e2e.py" "$1" "$2"
