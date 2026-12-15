#!/usr/bin/env bash
# runlink2census.sh WORKTREE OUTDIR: link 2's checker on the corpus, in a built worktree: `lake lean` only, no build.
#   census-N    scripts/Link2Census.lean over the records below the roots LAND_LINK2_ROOTS, shared out to
#               LAND_LINK2_PARTS runs (`link2census.py parts`)
#   test-NAME   each scripts/*CheckTest.lean of the tree, with the corpus in FE_LINK2_CORPUS
# each as OUTDIR/<job>.{out,err,rc}, at most LAND_STREAMS at a time; then OUTDIR/HEAD and OUTDIR/LDONE.
# `link2census.py compare` compares two such directories.  Run it under the heavy lock, with nothing building in the worktree.
set -u
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
. "$here/config.sh"
[ $# -eq 2 ] || { echo "usage: runlink2census.sh WORKTREE OUTDIR" >&2; exit 1; }
O=$(realpath -m "$2")
[ ! -e "$O/LDONE" ] || { echo "already done: $O" >&2; exit 1; }
mkdir -p "$O"
read -ra roots <<< "$LAND_LINK2_ROOTS"
# The records the census reads, with their sizes: a comparison of two runs over different records is refused.
find "${roots[@]}" -name '*.link2.json' -printf '%p %s\n' | LC_ALL=C sort > "$O/ROOTS" || exit 1
python3 "$here/link2census.py" parts "$LAND_LINK2_PARTS" "${roots[@]}" > "$O/PARTS" || exit 1
cd "$1" || exit 1
echo "HEAD $(git rev-parse HEAD) tree $(git rev-parse 'HEAD^{tree}') dirty=$(git status --porcelain | wc -l)" > "$O/HEAD"
export FE_LINK2_CORPUS=$LAND_CORPUS
job() { # NAME SCRIPT ARG...
  local name=$1 script=$2
  shift 2
  nice -n 10 env LEAN_NUM_THREADS=2 lake --log-level=error lean "$script" -- --run "$script" "$@" > "$O/$name.out" 2> "$O/$name.err"
  echo "rc=$?" > "$O/$name.rc"
}
slot() { while [ "$(jobs -rp | wc -l)" -ge "$LAND_STREAMS" ]; do wait -n; done; }
i=0
while read -ra dirs; do
  slot
  job "census-$i" scripts/Link2Census.lean "${dirs[@]}" &
  i=$((i + 1))
done < "$O/PARTS"
for t in scripts/*CheckTest.lean; do
  [ -e "$t" ] || continue
  slot
  job "test-$(basename "$t" .lean)" "$t" &
done
wait
echo done > "$O/LDONE"
