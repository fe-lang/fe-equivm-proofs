#!/usr/bin/env bash
# land.sh [--push] [--base SHA] [--name NAME] [--all-stages] [--build-anyway] [--static-only] [--no-push-merge] TIP-BRANCH...
#
# Land pushed branches (tips) on `chain`: merge them on the base (origin/chain, or --base), check the diff,
# build and audit the merge under the heavy lock, run the corpus stages the diff selects, compare them with the
# base's, and give a verdict:
#   CLEAN  everything holds (with --push and the base still origin/chain: the merge was pushed to chain)
#   HOLD   something needs a decision; REPORT.md says what (a conflict, a protected file, a changed audited
#          statement, a failed build, a table regression, ...)
#   STALE  --push was given and origin/chain is no longer the base; nothing was pushed
#   ERROR  the tool failed
# Exit status: 0 CLEAN, 2 HOLD, 3 STALE, 1 ERROR, 4 another landing is running (nothing done).
# Output: RUN/REPORT.md and RUN/verdict.json in
# $LAND_STATE/runs/NAME/, one line in $LAND_STATE/LANDINGS.tsv, the merge on branch $LAND_BRANCH_PREFIX/NAME.
# The static checks run before the build; when one fails the verdict is HOLD and the build is skipped, unless
# --build-anyway.  --static-only stops after the static checks (verdict PREVIEW when they hold: nothing was built).
# Run this script from a checkout that is NOT the landing worktree (README.md).
set -Eeuo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
case "${1:-}" in -h | --help) sed -n '2,/^set -E/p' "$0" | sed '$d;s/^# \{0,1\}//'; exit 0 ;; esac
. "$here/config.sh"
# Run from a private copy of the scripts: updating the checkout they live in cannot change a landing in progress.
if [ -z "${LAND_SNAPSHOT:-}" ]; then
  W0=$(cd "$LAND_WORKTREE" 2> /dev/null && pwd -P) || { echo "land.sh: no landing worktree at $LAND_WORKTREE (README.md)" >&2; exit 1; }
  case "$here/" in "$W0"/*) echo "land.sh: run this script from a checkout other than the landing worktree $W0" >&2; exit 1 ;; esac
  snap=$LAND_STATE/snapshots/$(date +%Y%m%d-%H%M%S)-$$
  mkdir -p "$snap"
  cp "$here"/*.sh "$here"/*.py "$here"/*.lean "$here"/*.json "$snap/"
  LAND_SNAPSHOT=$snap exec bash "$snap/land.sh" "$@"
fi

push=no all=no anyway=no static_only=no pushmerge=yes base='' name=''
tips=()
while (($#)); do
  case $1 in
    --push) push=yes ;;
    --base) base=${2:?--base needs a revision}; shift ;;
    --name) name=${2:?--name needs a name}; shift ;;
    --all-stages) all=yes ;;
    --build-anyway) anyway=yes ;;
    --static-only) static_only=yes ;;
    --no-push-merge) pushmerge=no ;;
    -*) echo "land.sh: unknown option $1" >&2; exit 1 ;;
    *) tips+=("$1") ;;
  esac
  shift
done
die() { echo "land.sh: $*" >&2; exit 1; }
((${#tips[@]})) || die "no tip given (land.sh --help)"
[ -n "$name" ] || name=$(date +%Y%m%d-%H%M)-${tips[0]//[^A-Za-z0-9._-]/-}
[[ $name =~ ^[A-Za-z0-9][A-Za-z0-9._-]*$ ]] || die "bad name: $name"

W=$(cd "$LAND_WORKTREE" 2>/dev/null && pwd -P) || die "no landing worktree at $LAND_WORKTREE (README.md)"
G() { git -C "$W" "$@"; }
T=$LAND_STATE/tables
mkdir -p "$T" "$LAND_STATE/runs"
exec 9>"$LAND_STATE/land.lock"
flock -n 9 || { echo "land.sh: another landing is running (lock $LAND_STATE/land.lock)" >&2; exit 4; }
RUN=$LAND_STATE/runs/$name
[ ! -e "$RUN" ] || die "run $name exists: $RUN (choose another --name)"
mkdir "$RUN"

meta() { printf '%s\t%s\n' "$1" "$2" >> "$RUN/meta.tsv"; }
say() { printf '%s %s\n' "$(date +%T)" "$*" | tee -a "$RUN/land.log"; }
quiet() { "$@" >> "$RUN/land.log" 2>&1; }
tick() { t0=$(date +%s); }
tock() { meta "time_$1" "$(( $(date +%s) - t0 ))"; }
chk() { python3 "$here/check.py" "$@"; }

# The exit paths: every one ends in `finish`, which writes the report.
finish() {
  trap - ERR
  local v rc
  meta chain_at_end "$(G ls-remote "$LAND_REMOTE" "refs/heads/$LAND_CHAIN" 2>/dev/null | cut -f1 || true)"
  v=$(chk report --dry "$RUN")
  if [ "$v" = CLEAN ] && [ "$push" = yes ]; then
    say "pushing $merge to $LAND_REMOTE/$LAND_CHAIN"
    if G push "$LAND_REMOTE" "$merge:refs/heads/$LAND_CHAIN" >> "$RUN/land.log" 2>&1; then
      meta pushed yes
      meta push_result ok
    elif grep -qE 'rejected|non-fast-forward|fetch first' "$RUN/land.log"; then
      meta push_result stale
    else
      meta push_result error
      meta push_error "see land.log"
    fi
  fi
  v=$(chk report --landings "$LAND_STATE/LANDINGS.tsv" "$RUN")
  find "$LAND_TMP" -maxdepth 1 -type f -name 'tmp.*' -mtime +0 -delete 2> /dev/null || true
  say "verdict $v: $RUN/REPORT.md"
  case $v in CLEAN | PREVIEW) exit 0 ;; HOLD) exit 2 ;; STALE) exit 3 ;; *) exit 1 ;; esac
}
on_error() {
  local rc=$? line=$1
  trap - ERR
  meta error "land.sh failed at line $line: $BASH_COMMAND (rc $rc; see land.log)"
  say "ERROR at line $line: $BASH_COMMAND (rc $rc)"
  merge=${merge:-}
  finish
}
trap 'on_error $LINENO' ERR
merge=''

say "landing $name: tips ${tips[*]}"
meta name "$name"
meta started "$(date +%s)"
meta tools "$LAND_SNAPSHOT"
meta push_requested "$push"

# --- the landing worktree: clean, and no lake or lean process works in it
busy() {
  local p c
  for p in $(pgrep -x lake || true) $(pgrep -x lean || true); do
    c=$(readlink "/proc/$p/cwd" 2>/dev/null || true)
    case "$c/" in "$W"/*) echo "process $p ($(cat "/proc/$p/comm")) runs in $c"; return 0 ;; esac
  done
  return 1
}
if [ -n "$(G status --porcelain)" ]; then
  meta error "the landing worktree $W is dirty; clean it by hand"
  finish
fi
if why=$(busy); then
  meta error "the landing worktree $W is busy: $why"
  finish
fi

# --- revisions
quiet G fetch "$LAND_REMOTE"
rev() { G rev-parse --verify --quiet "$1^{commit}"; }
base_sha=$(rev "${base:-$LAND_REMOTE/$LAND_CHAIN}") || { meta error "cannot resolve the base ${base:-$LAND_REMOTE/$LAND_CHAIN}"; finish; }
base_tree=$(G rev-parse "$base_sha^{tree}")
meta base "$base_sha"
meta base_tree "$base_tree"
br=$LAND_BRANCH_PREFIX/$name
tip_shas=()
tip_msgs=()
for t in "${tips[@]}"; do
  if sha=$(rev "$LAND_REMOTE/${t#"$LAND_REMOTE"/}"); then
    tip_msgs+=("Merge remote-tracking branch '$LAND_REMOTE/${t#"$LAND_REMOTE"/}' into $br")
  elif sha=$(rev "$t"); then
    tip_msgs+=("Merge branch '$t' into $br")
  else
    meta error "cannot resolve the tip $t"
    finish
  fi
  meta tip "$t"$'\t'"$sha"
  tip_shas+=("$sha")
done
if G show-ref --verify --quiet "refs/heads/$br" || [ -n "$(G ls-remote --heads "$LAND_REMOTE" "$br")" ]; then
  meta error "branch $br exists locally or on $LAND_REMOTE (choose another --name)"
  finish
fi

# --- merge on a detached HEAD at the base; a conflict aborts the merge and holds the landing
tick
quiet G switch --detach "$base_sha"
for i in "${!tip_shas[@]}"; do
  sha=${tip_shas[i]}
  if ! quiet G merge --no-edit -m "${tip_msgs[i]}" "$sha"; then
    if G rev-parse -q --verify MERGE_HEAD > /dev/null; then
      meta conflict "$(G diff --name-only --diff-filter=U | paste -sd, -)"
      quiet G merge --abort
    else
      meta conflict "(merge of $sha failed without a conflict: see land.log)"
    fi
    say "HOLD: conflict merging $sha"
    finish
  fi
done
merge=$(G rev-parse HEAD)
tree=$(G rev-parse 'HEAD^{tree}')
quiet G switch -c "$br"
meta merge_branch "$br"
meta merge "$merge"
meta tree "$tree"
if [ "$pushmerge" = yes ] && quiet G push "$LAND_REMOTE" "$br:refs/heads/$br"; then
  meta merge_pushed yes
else
  meta merge_pushed no
fi
tock merge
say "merged: $merge (tree ${tree:0:12}) on $br"

# --- the static checks, before any build
tick
static_out=$(chk static "$RUN" "$W" "$base_sha" "$merge" $([ "$all" = yes ] && echo --all-stages))
eval "$static_out"
tock static
say "static checks: $nreasons reasons; stages: ${stages:-none}"
if [ "$static_only" = yes ] || { ((nreasons > 0)) && [ "$anyway" = no ]; }; then
  meta build skipped
  meta static_only "$static_only"
  finish
fi
[ -d "$W/.lake/packages" ] || { meta error "the landing worktree $W has no .lake/packages: set it up first (README.md)"; finish; }

# --- the heavy phases (one lock acquisition per tree)
exec 8>>"$LAND_LOCK"
heavy_lock() {
  local t=$(date +%s)
  say "waiting for the heavy lock ($1)"
  flock 8
  meta "time_lockwait_$1" "$(( $(date +%s) - t ))"
  if why=$(busy); then
    meta error "the landing worktree $W is busy: $why"
    finish
  fi
  say "heavy lock held ($1)"
}
heavy_unlock() { flock -u 8; }
capped() { # COMMAND...: run it under the thread cap, the niceness and the memory ceiling of config.sh
  systemd-run --user --scope --quiet -p MemoryMax="$LAND_BUILD_MEM" -p MemorySwapMax=0 \
    nice -n "$LAND_BUILD_NICE" env LEAN_NUM_THREADS="$LAND_BUILD_THREADS" "$@"
}
runner() { # STAGE OUTDIR
  case $1 in
    passtable) capped bash "$here/runpt.sh" "$W" "$2" ;;
    machine) capped bash "$here/runmachine.sh" "$W" "$2" ;;
    elab) capped bash "$here/runelab.sh" "$W" "$2" ;;
    link2census) capped bash "$here/runlink2census.sh" "$W" "$2" ;;
    e2e) capped bash "$here/rune2e.sh" "$W" "$2" ;;
  esac
}
export LAND_ELAB_NAMES=$RUN/elab-names
good() { chk healthy --names "$LAND_ELAB_NAMES" "$1" "$2"; } # STAGE DIR: a complete, healthy output of the stage
have() { good "$1" "$2/$1" 2> /dev/null; } # STAGE TREE-DIR: the product exists and is healthy
produce() { # STAGE TREE-DIR LABEL: run the stage into the run directory, keep a healthy result under tables/
  local st=$1 tdir=$2 label=$3 out="$RUN/$1-$3"
  say "$st ($label): running"
  tick
  quiet runner "$st" "$out" || true
  tock "${st}_$label"
  if good "$st" "$out"; then
    mkdir -p "$tdir"
    # An older product that does not serve (elab: other names; e2e: another list) makes way; it is not deleted.
    [ ! -e "$tdir/$st" ] || mv "$tdir/$st" "$tdir/$st.before-$name"
    mv "$out" "$tdir/$st"
    ln -s "$tdir/$st" "$out"
    meta "${st}_$label" "computed in this run, kept in $tdir/$st"
  else
    meta "${st}_$label" "computed in this run, NOT healthy, left in $out"
  fi
}
reuse() { [ -e "$RUN/$1-$3" ] || { ln -s "$2/$1" "$RUN/$1-$3"; meta "$1_$3" "reused from $2/$1"; }; }

base_tdir=$T/$base_tree
tree_tdir=$T/$tree
missing=''
# The stage e2e asks only whether the instances of the merge hold: it has no baseline.
compared=$(for st in $stages; do [ "$st" = e2e ] || printf '%s ' "$st"; done)
for st in $compared; do have "$st" "$base_tdir" || missing+=" $st"; done
meta base_ran no
if [ -n "$missing" ]; then
  say "no baseline for$missing at the base tree ${base_tree:0:12}: computing it"
  meta base_ran yes
  heavy_lock base
  quiet G switch --detach "$base_sha"
  tick
  rc=0
  (cd "$W" && capped lake build) > "$RUN/build-base.log" 2>&1 || rc=$?
  tock build_base
  meta base_build_rc "$rc"
  if ((rc == 0)); then
    for st in $missing; do produce "$st" "$base_tdir" before; done
  fi
  heavy_unlock
  if ((rc != 0)); then
    meta build ran
    finish
  fi
fi
for st in $compared; do [ -e "$RUN/$st-before" ] || reuse "$st" "$base_tdir" before; done

meta build ran
heavy_lock merge
quiet G switch "$br"
tick
rc=0
(cd "$W" && capped lake build) > "$RUN/build.log" 2>&1 || rc=$?
tock build
meta build_rc "$rc"
if ((rc == 0)); then
  tick
  arc=0
  (cd "$W" && capped env -u BLESS bash scripts/check_audit.sh) > "$RUN/audit.log" 2>&1 || arc=$?
  tock audit
  meta audit_rc "$arc"
  if ((arc == 0)); then
    for st in $stages; do
      if have "$st" "$tree_tdir"; then reuse "$st" "$tree_tdir" after; else produce "$st" "$tree_tdir" after; fi
    done
  fi
fi
heavy_unlock

# --- the comparisons
for st in $compared; do
  [ -e "$RUN/$st-before" ] && [ -e "$RUN/$st-after" ] || continue
  case $st in
    passtable) python3 "$here/pt_compare.py" --json "$RUN/passtable-before" "$RUN/passtable-after" > "$RUN/table.json" ;;
    machine) chk machine "$RUN" "$RUN/machine-before" "$RUN/machine-after" ;;
    # A stage that stopped early leaves nothing to compare: the verdict says so.
    elab) quiet chk elab "$RUN" "$RUN/elab-before" "$RUN/elab-after" || true ;;
    link2census)
      python3 "$here/link2census.py" compare --json "$RUN/link2census-before" "$RUN/link2census-after" > "$RUN/census.json" 2>> "$RUN/land.log" || true ;;
  esac
done
finish
