#!/usr/bin/env bash
# queue.sh add [--name NAME] TIP-BRANCH...   append a landing request (the branches must exist on the remote)
# queue.sh list [--all]                      the requests: id, status, name, tips, note (--all: also archived ones)
# queue.sh retry ID                          request again the tips of a hold, stale or error entry (the old one is archived)
# queue.sh ack ID                            archive an entry once its HOLD is dealt with
# queue.sh run [--drain]                     process the pending requests one at a time, oldest first, with
#                                            `land.sh --push`; never two at once.  Without --drain it polls for
#                                            new requests until killed (safe under nohup; TERM stops it after
#                                            the landing in progress).  Landing logs: $LAND_STATE/queue-ID.log.
#
# The queue is $LAND_STATE/queue.tsv, edited under $LAND_STATE/queue.lock.  Status of an entry: pending, running,
# landed (CLEAN and pushed to chain), hold (REPORT.md in the note: the coordinator decides), stale (chain moved
# during the run: retry), error, archived.  A hold stays in the list until `ack` or `retry`.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
. "$here/config.sh"
die() { echo "queue.sh: $*" >&2; exit 1; }
Q=$LAND_STATE/queue.tsv
mkdir -p "$LAND_STATE/runs"
touch "$Q"
tab=$'\t'

locked() { ( flock 7; "$@" ) 7> "$LAND_STATE/queue.lock"; }
stamp() { date +%Y-%m-%dT%H:%M:%S; }

# set_status ID STATUS NOTE: the status and note of a row
set_status() {
  awk -F'\t' -v OFS='\t' -v id="$1" -v st="$2" -v note="${3:--}" -v now="$(stamp)" '$1 == id { $2 = st; $6 = note; $7 = now } { print }' "$Q" > "$Q.tmp"
  mv "$Q.tmp" "$Q"
}

add_row() { # NAME TIPS...
  local name=$1 id
  shift
  id=$(awk -F'\t' 'BEGIN { m = 0 } $1 + 0 > m { m = $1 + 0 } END { print m + 1 }' "$Q")
  [ -n "$name" ] || name=q$id-${1//[^A-Za-z0-9._-]/-}
  [[ $name =~ ^[A-Za-z0-9][A-Za-z0-9._-]*$ ]] || die "bad name: $name"
  if [ -e "$LAND_STATE/runs/$name" ] || cut -f4 "$Q" | grep -qxF "$name"; then die "name $name is taken"; fi
  printf '%s\tpending\t%s\t%s\t%s\t-\t%s\n' "$id" "$(stamp)" "$name" "$*" "$(stamp)" >> "$Q"
  echo "queued $id: $name ($*)"
}

take_next() { # prints "ID TAB NAME TAB TIPS" of the oldest pending row and marks it running
  local row
  row=$(awk -F'\t' '$2 == "pending" { print $1 "\t" $4 "\t" $5; exit }' "$Q")
  [ -z "$row" ] || { set_status "${row%%$'\t'*}" running; printf '%s\n' "$row"; }
}

fix_running() {
  local id
  for id in $(awk -F'\t' '$2 == "running" { print $1 }' "$Q"); do set_status "$id" error "interrupted: the runner stopped during this landing"; done
}

cmd_add() {
  local name=''
  [ "${1:-}" != --name ] || { name=${2:?--name needs a name}; shift 2; }
  (($#)) || die "usage: queue.sh add [--name NAME] TIP-BRANCH..."
  local t
  for t in "$@"; do
    git -C "$LAND_WORKTREE" ls-remote --exit-code --heads "$LAND_REMOTE" "${t#"$LAND_REMOTE"/}" > /dev/null || die "no branch $t on $LAND_REMOTE"
  done
  locked add_row "$name" "$@"
}

cmd_list() {
  { printf 'id\tstatus\tsubmitted\tname\ttips\tnote\tupdated\n'
    if [ "${1:-}" = --all ]; then cat "$Q"; else awk -F'\t' '$2 != "archived"' "$Q"; fi
  } | { column -t -s "$tab" 2> /dev/null || cat; }
}

cmd_retry() {
  local id=${1:?usage: queue.sh retry ID} row
  row=$(awk -F'\t' -v id="$id" '$1 == id { print $2 "\t" $5 }' "$Q")
  [ -n "$row" ] || die "no entry $id"
  case ${row%%$'\t'*} in hold | stale | error) ;; *) die "entry $id is ${row%%$'\t'*}: only hold, stale or error entries can be retried" ;; esac
  # shellcheck disable=SC2046
  locked add_row "" $(printf '%s' "${row#*$'\t'}")
  locked set_status "$id" archived "retried"
}

cmd_ack() {
  local id=${1:?usage: queue.sh ack ID}
  awk -F'\t' -v id="$id" '$1 == id { f = 1 } END { exit !f }' "$Q" || die "no entry $id"
  locked set_status "$id" archived "acknowledged"
}

cmd_run() {
  local drain=no stop=0 entry id name tips rc st
  [ "${1:-}" != --drain ] || drain=yes
  exec 6> "$LAND_STATE/queue.run.lock" # held by this process alone: the children below close it
  flock -n 6 || die "queue.sh run is already running"
  trap 'stop=1' TERM INT
  locked fix_running
  echo "$(stamp) queue runner started (pid $$, drain=$drain)"
  while ((!stop)); do
    entry=$(locked take_next)
    if [ -z "$entry" ]; then
      [ "$drain" = no ] || break
      sleep 30 6>&- & wait $! || true
      continue
    fi
    IFS=$'\t' read -r id name tips <<< "$entry"
    echo "$(stamp) landing $id: $name ($tips)"
    rc=0
    # shellcheck disable=SC2086
    "$here/land.sh" --push --name "$name" $tips > "$LAND_STATE/queue-$id.log" 2>&1 6>&- || rc=$?
    case $rc in
      0) st=landed ;;
      2) st=hold ;;
      3) st=stale ;;
      4) st=pending ;;
      *) st=error ;;
    esac
    if [ "$st" = pending ]; then
      echo "$(stamp) another landing is running; retrying $id later"
      locked set_status "$id" pending
      sleep 60 6>&- & wait $! || true
      continue
    fi
    locked set_status "$id" "$st" "$LAND_STATE/runs/$name/REPORT.md"
    echo "$(stamp) $id: $st"
  done
  echo "$(stamp) queue runner stopped"
}

cmd=${1:-}
shift || true
case $cmd in
  add) cmd_add "$@" ;;
  list) cmd_list "$@" ;;
  retry) cmd_retry "$@" ;;
  ack) cmd_ack "$@" ;;
  run) cmd_run "$@" ;;
  *) sed -n '2,/^set -/p' "$0" | sed '$d;s/^# \{0,1\}//'; [ -z "$cmd" ] || exit 1 ;;
esac; exit
