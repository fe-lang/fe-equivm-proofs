#!/usr/bin/env bash
# runmachine.sh WORKTREE OUTDIR: the machine-side stages over the roots of config.sh (LAND_MACHINE_ROOTS), in
# parallel (at most LAND_STREAMS at a time, the others waiting their turn), in a built worktree: `lake lean` only, no build.  Per root NAME:
#   validate-NAME     scripts/MachineSteps.lean with the kinds LAND_MACHINE_KINDS over every sidecar below the root
#   placecheck-NAME   scripts/PlaceCheckCount.lean over the root
# each as OUTDIR/<stage>-NAME.{out,err,rc}; then OUTDIR/HEAD and OUTDIR/MDONE.  `check.py machine` compares two
# such directories byte for byte.  Run it under the heavy lock, with nothing building in the worktree.
set -u
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
. "$here/config.sh"
[ $# -eq 2 ] || { echo "usage: runmachine.sh WORKTREE OUTDIR" >&2; exit 1; }
O=$(realpath -m "$2")
read -ra roots <<< "$LAND_MACHINE_ROOTS"
[ ! -e "$O/MDONE" ] || { echo "already done: $O" >&2; exit 1; }
mkdir -p "$O"
cd "$1" || exit 1
echo "HEAD $(git rev-parse HEAD) tree $(git rev-parse 'HEAD^{tree}') dirty=$(git status --porcelain | wc -l)" > "$O/HEAD"
echo "$LAND_MACHINE_ROOTS $LAND_MACHINE_KINDS" > "$O/ROOTS"
lk=(nice -n 10 env LEAN_NUM_THREADS=2 lake --log-level=error lean)
for root in "${roots[@]}"; do
  name=${root%%:*}
  dir=${root#*:}
  mapfile -t files < <(LC_ALL=C find "$dir" -name '*.sidecar.json' | LC_ALL=C sort)
  while [ "$(jobs -rp | wc -l)" -ge "$LAND_STREAMS" ]; do wait -n; done
  {
    "${lk[@]}" scripts/MachineSteps.lean -- --run scripts/MachineSteps.lean "$LAND_MACHINE_KINDS" "${files[@]}" > "$O/validate-$name.out" 2> "$O/validate-$name.err"
    echo "rc=$?" > "$O/validate-$name.rc"
  } &
  while [ "$(jobs -rp | wc -l)" -ge "$LAND_STREAMS" ]; do wait -n; done
  {
    "${lk[@]}" scripts/PlaceCheckCount.lean -- --run scripts/PlaceCheckCount.lean "$dir" > "$O/placecheck-$name.out" 2> "$O/placecheck-$name.err"
    echo "rc=$?" > "$O/placecheck-$name.rc"
  } &
done
wait
echo done > "$O/MDONE"
