# Settings of the landing tools.  Sourced by land.sh, queue.sh, runpt.sh and runmachine.sh; every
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

# The corpus: v21 at -O1 and -Os, and the 265 top sidecars, which PassTable runs in six parts (hard-linked
# copies in $LAND_SPLITS, named dir__name).
: "${LAND_CORPUS:=$PIPE/corpus-v21}"
: "${LAND_SPLITS:=$PIPE/s3/prune/roots21}"
# At most this many parallel corpus streams (lindog ran out of memory when a table ran beside a build).
: "${LAND_STREAMS:=8}"
# PassTable parts, NAME:DIRECTORY.  Their `.out` files are the table.
: "${LAND_PT_PARTS:=feproofs-O1:$LAND_CORPUS/feproofs/O1 feproofs-Os:$LAND_CORPUS/feproofs/Os \
roots-top265-0:$LAND_SPLITS/top265-0 roots-top265-1:$LAND_SPLITS/top265-1 roots-top265-2:$LAND_SPLITS/top265-2 \
roots-top265-3:$LAND_SPLITS/top265-3 roots-top265-4:$LAND_SPLITS/top265-4 roots-top265-5:$LAND_SPLITS/top265-5}"
# Machine-side roots, NAME:DIRECTORY: MachineSteps validates every sidecar below it, PlaceCheckCount counts it.
: "${LAND_MACHINE_ROOTS:=feproofs-O1:$LAND_CORPUS/feproofs/O1 feproofs-Os:$LAND_CORPUS/feproofs/Os top265:$LAND_CORPUS/top265}"
# The step kinds MachineSteps validates.
: "${LAND_MACHINE_KINDS:=cfg_cleanup,branch_canonicalize,scalar_canonicalize,known_bits_simplify,sccp_prune,sccp_fold,adce,gvn_prune,gvn_rewrite,lower_switches,branch_conditions,coalesce_copies,edge_split}"
# The sidecars every part together must hold, on both sides of a comparison.
: "${LAND_EXPECT_SIDECARS:=305}"

# The stages, selected by the paths a landing's diff touches: an extended regular expression per stage,
# matched against each changed path.  `--all-stages` selects every stage.  To add a stage: name it here, give
# it a regular expression, write its runner (like runmachine.sh), and add it to the STAGES of land.sh and
# check.py.
#   passtable  scripts/PassTable.lean over the corpus (runpt.sh), compared with the base's table
#   machine    scripts/MachineSteps.lean and scripts/PlaceCheckCount.lean (runmachine.sh), compared byte for byte
: "${LAND_STAGE_PASSTABLE:=^(Fe/Sonatina/Stage3/Steps|Fe/Sonatina/Cfg|Fe/Sonatina/H)(/|\\.lean\$)|^scripts/PassTable\\.lean\$}"
: "${LAND_STAGE_MACHINE:=^(Fe/Sonatina/Steps|Fe/Sonatina/Stage3/Place)(/|\\.lean\$)|^Fe/Sonatina/(SpillLink|SpillExec|Sidecar)\\.lean\$|^scripts/(MachineSteps|PlaceCheckCount)\\.lean\$}"

# A landing touching any of these paths is HOLD.  (`scripts/Audit.lean`: only a change outside its name lists.)
: "${LAND_HOLD_PATHS:=(^|/)(lean-toolchain|lake-manifest\\.json|lakefile[^/]*)\$|^scripts/check_audit\\.sh\$|^scripts/land/}"

export LAND_WORKTREE LAND_LOCK LAND_STATE LAND_REMOTE LAND_CHAIN LAND_BRANCH_PREFIX LAND_CORPUS LAND_SPLITS LAND_STREAMS \
  LAND_TMP LAND_PT_PARTS LAND_MACHINE_ROOTS LAND_MACHINE_KINDS LAND_EXPECT_SIDECARS LAND_STAGE_PASSTABLE LAND_STAGE_MACHINE LAND_HOLD_PATHS
