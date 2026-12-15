# Settings of the landing tools.  Sourced by land.sh, queue.sh and the run*.sh; every
# LAND_* value can be overridden from the environment.

export PATH="$HOME/.elan/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
PIPE=$HOME/code/fe-correctness-scratch/provable-pipeline

# The landing worktree: a dedicated checkout that land.sh switches between trees and builds.  Nothing else
# may use it.  The scripts must run from a different checkout (see README.md).
: "${LAND_WORKTREE:=$HOME/code/fe-equivm-proofs-land}"
# The heavy lock: held by every full build and corpus run.
: "${LAND_LOCK:=$PIPE/lean-heavy-lindog.lock}"
# tables/<tree>/ (PassTable and machine outputs, keyed by the TREE they ran on), runs/<name>/ (logs, REPORT.md,
# verdict.json), LANDINGS.tsv, queue.tsv.
: "${LAND_STATE:=$PIPE/land}"

# Temporary files.  `lake lean` leaves a `--setup` file of about 2 MB per call in $TMPDIR, and /tmp on lindog is a
# 15 GB RAM disk: such files filled it once.  Keep them on disk; land.sh deletes those older than a day when it ends.
: "${LAND_TMP:=$LAND_STATE/tmp}"
mkdir -p "$LAND_TMP"
export TMPDIR=$LAND_TMP

# The remote, the branch it lands on, and the prefix of the merge branches land.sh pushes (`land/<name>`).
: "${LAND_REMOTE:=origin}"
: "${LAND_CHAIN:=chain}"
: "${LAND_BRANCH_PREFIX:=land}"

# The corpus: v25 (sidecar version 16) at -O1 and -Os and with the verified profile (`-O1 --verified`, `-Os --verified`:
# feproofs/O1v, feproofs/Osv, top265v), and the 265 top sidecars of each of top265 and top265v, which PassTable runs in six
# parts each (hard-linked copies in $LAND_SPLITS, named dir__name, the parts of roots21's split).
: "${LAND_CORPUS:=$PIPE/corpus-v25}"
: "${LAND_SPLITS:=$PIPE/s4/cutover/roots25}"
# At most this many parallel corpus streams (lindog ran out of memory when a table ran beside a build).
: "${LAND_STREAMS:=8}"
# The builds, the audit and the corpus stages run capped (`capped` in land.sh): at most LAND_BUILD_THREADS parallel
# Lean processes in a build, at niceness LAND_BUILD_NICE, in a systemd user scope with the memory ceiling
# LAND_BUILD_MEM and no swap.  Past the ceiling the kernel kills processes of the scope, and the step fails; without
# it an uncapped build of twelve processes ran lindog (29 GB) out of memory and the kernel killed other sessions.
# Six processes of a near-full rebuild reached the 24 GB ceiling (the instance modules take 3 to 9 GB each); four
# stay below it.  A build stopped at the ceiling keeps what it built: the next landing of the tree goes on from there.
: "${LAND_BUILD_THREADS:=4}"
: "${LAND_BUILD_NICE:=10}"
: "${LAND_BUILD_MEM:=24G}"
# PassTable parts, NAME:DIRECTORY.  Their `.out` files are the table.
: "${LAND_PT_PARTS:=feproofs-O1:$LAND_CORPUS/feproofs/O1 feproofs-Os:$LAND_CORPUS/feproofs/Os \
roots-top265-0:$LAND_SPLITS/top265-0 roots-top265-1:$LAND_SPLITS/top265-1 roots-top265-2:$LAND_SPLITS/top265-2 \
roots-top265-3:$LAND_SPLITS/top265-3 roots-top265-4:$LAND_SPLITS/top265-4 roots-top265-5:$LAND_SPLITS/top265-5 \
feproofs-O1v:$LAND_CORPUS/feproofs/O1v feproofs-Osv:$LAND_CORPUS/feproofs/Osv \
roots-top265v-0:$LAND_SPLITS/top265v-0 roots-top265v-1:$LAND_SPLITS/top265v-1 roots-top265v-2:$LAND_SPLITS/top265v-2 \
roots-top265v-3:$LAND_SPLITS/top265v-3 roots-top265v-4:$LAND_SPLITS/top265v-4 roots-top265v-5:$LAND_SPLITS/top265v-5}"
# Machine-side roots, NAME:DIRECTORY: MachineSteps validates every sidecar below it, PlaceCheckCount counts it.
: "${LAND_MACHINE_ROOTS:=feproofs-O1:$LAND_CORPUS/feproofs/O1 feproofs-Os:$LAND_CORPUS/feproofs/Os top265:$LAND_CORPUS/top265 \
feproofs-O1v:$LAND_CORPUS/feproofs/O1v feproofs-Osv:$LAND_CORPUS/feproofs/Osv top265v:$LAND_CORPUS/top265v}"
# The step kinds MachineSteps validates.
: "${LAND_MACHINE_KINDS:=cfg_cleanup,branch_canonicalize,scalar_canonicalize,known_bits_simplify,sccp_prune,sccp_fold,adce,gvn_prune,gvn_rewrite,lower_switches,branch_conditions,coalesce_copies,edge_split}"
# The sidecars every part together must hold, on both sides of a comparison: 305 plain, 305 verified,
# minus the 6 Precompiles/Modexp sidecars hitting zero.[@layout_4; 64] in H/Parse.lean (see notes).
: "${LAND_EXPECT_SIDECARS:=604}"

# The link-2 census: the roots of the lowering records (`*.link2.json`) that scripts/Link2Census.lean reads, shared out to
# LAND_LINK2_PARTS runs; each run elaborates the script and loads its modules (4 GB, most of it mapped files the runs share).
: "${LAND_LINK2_ROOTS:=$LAND_CORPUS/top265-O0 $LAND_CORPUS/feproofs/O0 $LAND_CORPUS/e2e-O1v}"
: "${LAND_LINK2_PARTS:=6}"
# The end-to-end instances: the list (contracts, compilers, the sha256 of every input), the directory its paths are below, and
# the seconds one generator run or one module may take.
if [ -z "${LAND_E2E_LIST:-}" ]; then LAND_E2E_LIST=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/e2e.json; fi
: "${LAND_E2E_ROOT:=$LAND_CORPUS/e2e-O1v}"
: "${LAND_E2E_TIMEOUT:=1200}"

# The stages, selected by the paths a landing's diff touches: an extended regular expression per stage
# (LAND_STAGE_<NAME>), matched against each changed path, and, where there is one, an expression for scripts
# (LAND_ROOTS_<NAME>): a change to any module they import, directly or not, at the base or the merge, selects the stage too.  `--all-stages` selects
# every stage.  To add a stage, see README.md.
#   elab        the statements the sources do not show (elab_stmts.lean), compared with the base's; selected by check.py when
#               an audited name has no declaration in the sources, so it has no expression here
#   passtable   scripts/PassTable.lean over the corpus (runpt.sh), compared with the base's table
#   machine     scripts/MachineSteps.lean and scripts/PlaceCheckCount.lean (runmachine.sh), compared byte for byte
#   link2census scripts/Link2Census.lean over the lowering records, compared with the base's verdicts, and the checker tests
#   e2e         the end-to-end instances on the merge (rune2e.sh); what a generated instance may import is all of Fe/
: "${LAND_STAGE_PASSTABLE:=^(Fe/Sonatina/Stage3/Steps|Fe/Sonatina/Cfg|Fe/Sonatina/H)(/|\\.lean\$)|^scripts/PassTable\\.lean\$}"
: "${LAND_STAGE_MACHINE:=^(Fe/Sonatina/Steps|Fe/Sonatina/Stage3/Place)(/|\\.lean\$)|^Fe/Sonatina/(SpillLink|SpillExec|Sidecar)\\.lean\$|^scripts/(MachineSteps|PlaceCheckCount)\\.lean\$}"
: "${LAND_STAGE_LINK2CENSUS:=^Fe/Sonatina/Link2/|^scripts/(Link2Census|[A-Za-z0-9]*CheckTest)\\.lean\$}"
: "${LAND_ROOTS_LINK2CENSUS:=^scripts/(Link2Census|[A-Za-z0-9]*CheckTest)\\.lean\$}"
: "${LAND_STAGE_E2E:=^Fe/|^scripts/GenInstance\\.lean\$}"

# A landing touching any of these paths is HOLD.  (`scripts/Audit.lean`: only a change outside its name lists.)
: "${LAND_HOLD_PATHS:=(^|/)(lean-toolchain|lake-manifest\\.json|lakefile[^/]*)\$|^scripts/check_audit\\.sh\$|^scripts/land/}"

export LAND_WORKTREE LAND_LOCK LAND_STATE LAND_REMOTE LAND_CHAIN LAND_BRANCH_PREFIX LAND_CORPUS LAND_SPLITS LAND_STREAMS \
  LAND_BUILD_THREADS LAND_BUILD_NICE LAND_BUILD_MEM \
  LAND_TMP LAND_PT_PARTS LAND_MACHINE_ROOTS LAND_MACHINE_KINDS LAND_EXPECT_SIDECARS LAND_STAGE_PASSTABLE LAND_STAGE_MACHINE LAND_HOLD_PATHS \
  LAND_LINK2_ROOTS LAND_LINK2_PARTS LAND_STAGE_LINK2CENSUS LAND_ROOTS_LINK2CENSUS \
  LAND_E2E_LIST LAND_E2E_ROOT LAND_E2E_TIMEOUT LAND_STAGE_E2E
