#!/usr/bin/env bash
# runpt.sh WORKTREE OUTDIR: scripts/PassTable.lean over the corpus parts of config.sh (LAND_PT_PARTS), in parallel
# (at most LAND_STREAMS), in a built worktree: `lake lean` only, no build.  Writes OUTDIR/NAME.{out,err,rc} per part,
# OUTDIR/HEAD (the commit and tree it ran on), then OUTDIR/ALLDONE.  Run it under the heavy lock, with nothing building
# in the worktree.  `pt_compare.py` reads OUTDIR.
set -u
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
. "$here/config.sh"
[ $# -eq 2 ] || { echo "usage: runpt.sh WORKTREE OUTDIR" >&2; exit 1; }
O=$(realpath -m "$2")
read -ra parts <<< "$LAND_PT_PARTS"
[ "${#parts[@]}" -le "$LAND_STREAMS" ] || { echo "runpt.sh: ${#parts[@]} parts exceed LAND_STREAMS=$LAND_STREAMS" >&2; exit 1; }
[ ! -e "$O/ALLDONE" ] || { echo "already done: $O" >&2; exit 1; }
mkdir -p "$O"
cd "$1" || exit 1
echo "HEAD $(git rev-parse HEAD) tree $(git rev-parse 'HEAD^{tree}') dirty=$(git status --porcelain | wc -l)" > "$O/HEAD"
echo "$LAND_PT_PARTS" > "$O/PARTS"
for part in "${parts[@]}"; do
  name=${part%%:*}
  dir=${part#*:}
  {
    nice -n 10 env LEAN_NUM_THREADS=2 lake --log-level=error lean scripts/PassTable.lean -- --run scripts/PassTable.lean "$dir" > "$O/$name.out" 2> "$O/$name.err"
    echo "rc=$?" > "$O/$name.rc"
  } &
done
wait
echo done > "$O/ALLDONE"
