#!/usr/bin/env bash
# runelab.sh WORKTREE OUTDIR: the statements of the names in $LAND_ELAB_NAMES as the built worktree has them
# (`elab_stmts.lean`, which says what it prints), with the modules scripts/Audit.lean imports.  Writes OUTDIR/elab.{out,err,rc},
# OUTDIR/NAMES, OUTDIR/HEAD, then OUTDIR/EDONE.  No build; under the heavy lock.
set -u
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
. "$here/config.sh"
[ $# -eq 2 ] || { echo "usage: LAND_ELAB_NAMES=FILE runelab.sh WORKTREE OUTDIR" >&2; exit 1; }
O=$(realpath -m "$2")
[ ! -e "$O/EDONE" ] || { echo "already done: $O" >&2; exit 1; }
mkdir -p "$O"
cp "${LAND_ELAB_NAMES:?}" "$O/NAMES" || exit 1
cd "$1" || exit 1
echo "HEAD $(git rev-parse HEAD) tree $(git rev-parse 'HEAD^{tree}') dirty=$(git status --porcelain | wc -l)" > "$O/HEAD"
ov=$LAND_TMP/overlay-elab-$$
path=$(python3 "$here/landlib.py" overlay . "$ov") || exit 1
read -ra mods <<< "$(sed -n 's/^import \([^ ]*\).*/\1/p' scripts/Audit.lean | paste -sd' ')"
env LEAN_PATH="$path" "$(lake env which lean)" --run "$here/elab_stmts.lean" "$O/NAMES" "${mods[@]}" > "$O/elab.out" 2> "$O/elab.err"
echo "rc=$?" > "$O/elab.rc"
rm -rf "$ov"
echo done > "$O/EDONE"
