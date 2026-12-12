# Landing tools

Scripts that land pushed branches (tips) on `chain`: merge, check the diff, build, audit, run the
corpus tables the diff calls for, compare them with the base's, and push the merge only when every check
holds.  Everything runs on lindog.

## Submit a tip

Push the tip branch (it must be built on some `origin/chain`), then either

    scripts/land/queue.sh add [--name NAME] TIP-BRANCH...     # the queue lands it
    scripts/land/land.sh [--push] [--name NAME] TIP-BRANCH... # or land it by hand

Several tips given together go into one merge, in the order given.  A reviewer or the coordinator keeps
`queue.sh run` going under `nohup`; it takes the requests oldest first, one landing at a time, with
`land.sh --push`.  `queue.sh list` shows the state: `pending`, `running`, `landed`, `hold` (the note is the
report), `stale`, `error`.  A hold stays in the list until `queue.sh ack ID` or `queue.sh retry ID`.

Run the scripts from a checkout of this repository that is not the landing worktree (`land.sh` refuses
otherwise): the landing worktree is switched between trees and rebuilt while a landing runs.  `land.sh` first
copies the scripts to `$LAND_STATE/snapshots/` and runs from the copy, so updating the checkout during a
landing is harmless (`queue.sh run` picks up the update at the next landing).

## Verdicts

- `CLEAN`: every check below holds.  With `--push`, and `origin/chain` still the base, the merge was pushed
  to `chain` (a fast-forward).  Without `--push`, nothing is pushed to `chain`.
- `HOLD`: something needs a decision.  `REPORT.md` lists each reason.  Not a failure: the coordinator decides
  (land by hand, ask the author, or `queue.sh retry`).  The static checks run before the build, so a HOLD
  from them costs seconds and skips the build (`--build-anyway` builds and runs the stages as well).
- `STALE`: `--push` was given and `origin/chain` moved during the run.  Nothing was pushed; resubmit.
- `ERROR`: the tool failed (a dirty or busy landing worktree, a base that does not build, a crash).
- `PREVIEW`: `--static-only` and the static checks hold; nothing was built.

`land.sh` exits 0 for CLEAN and PREVIEW, 2 HOLD, 3 STALE, 1 ERROR, 4 another landing is running.

CLEAN needs all of: no merge conflict (no automatic resolution: HOLD naming the files); no change to
`lean-toolchain`, `lake-manifest.json`, `lakefile*`, `scripts/check_audit.sh`, `scripts/land/*`, or to the
logic of `scripts/Audit.lean` (changes to its name lists are normal and reported); no added line matching
`sorry`, `native_decide`, `maxHeartbeats`, `maxRecDepth`, `axiom`, `implemented_by`, `unsafe `, `@[extern`
(except in `scripts/expected/audit.txt`); no credit line (`co-authored`, `claude`, `codex`, `generated with`,
`anthropic`, any case) in a commit message of `base..merge`; no line of `scripts/expected/audit.txt`
removed or changed, and every added line lists only `propext`, `Classical.choice`, `Quot.sound` and
`0 native_decide`; no audited statement changed, removed, or impossible to find (`stmts.py`); `lake build`
rc 0; `scripts/check_audit.sh` rc 0; and for each selected stage (below) its checks.

## Stages

A stage runs when the diff touches its paths (the table `LAND_STAGE_*` in `config.sh`) or with
`--all-stages`; its result for the merge is compared with the base's, which is computed first if
`tables/<base tree>/` lacks it.

- `passtable`: `scripts/PassTable.lean` over the corpus (v23: today's `-O1` and `-Os` and the verified profile), the
  top265 and top265v sets in six parts each and the four feproofs roots (`runpt.sh`, 8 parallel streams).  CLEAN needs:
  every part `rc=0` with empty stderr and `ALLDONE` on both sides, 610 sidecars on both sides, "sidecars accepted before and refused now: 0", "sidecars with a refused kind after
  that was not refused before: 0", "function steps accepted alone before and refused now: 0"
  (`pt_compare.py`).  The report lists the newly accepted sidecars by name and the function steps gained per pass.
- `machine`: `scripts/MachineSteps.lean` validation and `scripts/PlaceCheckCount.lean` over the six roots
  (`runmachine.sh`), compared byte for byte with the base's outputs; any difference is a HOLD.

Durations on lindog with the heavy lock free (measured 2026-12-05): a static HOLD 5 s; a doc-only landing 30 s (the
build is a no-op) to 5 min (the worktree was last built at another tree); `lake build` after a source change up to
15 min; the PassTable stage 33 min; the machine stage 2 min per side.  A landing that needs a baseline runs the base
phase first (build plus stage), so the first landing on a new `chain` tip takes the sum.  A landing waits for the
heavy lock behind other agents' builds (10 min in one test).

To add a stage: give it a path regular expression `LAND_STAGE_<NAME>` in `config.sh` (and export it), write a
runner `run<name>.sh WORKTREE OUTDIR` like `runmachine.sh` (up to `LAND_STREAMS` parallel jobs, per job
`.out`, `.err`, `.rc`, and a done marker), then add the stage to `STAGES`, `healthy`, `verdict_of` and the
report in `check.py` and to `runner` in `land.sh`.

## Where things are

`$LAND_STATE` (default `~/code/fe-correctness-scratch/provable-pipeline/land/`):

- `runs/NAME/`: `REPORT.md` (base, tips, merge, diff stat, audit lines added and removed by name, changed
  statements with old and new text, table summary, newly accepted sidecars by name, function-step gains,
  timings, verdict and reasons), `verdict.json`, `land.log`, `build.log`, `audit.log`, and the facts the report
  is made from (`meta.tsv`, `static.json`, `table.json`, `machine.json`; `passtable-before`, `passtable-after`,
  `machine-before`, `machine-after` link to the tables).
- `tables/TREE/passtable/`, `tables/TREE/machine/`: the stage outputs, keyed by the git TREE they ran on, so a
  landing's table is the next landing's baseline.  Only healthy runs are kept there.  They depend on the corpus
  (`LAND_CORPUS`): after changing it, move `tables/` aside.  A table computed elsewhere can be seeded by copying it
  to `tables/TREE/passtable/` (keep a `SEEDED` note).
- `LANDINGS.tsv`: one line per run: time, name, base, sha, tree, verdict, pushed, whole-chain accepted
  before and after.  `queue.tsv`, `queue-ID.log`: the queue.
- The merge is on branch `land/NAME` (pushed unless `--no-push-merge`; `LAND_BRANCH_PREFIX` changes the prefix).

## The landing worktree

`LAND_WORKTREE` (default `~/code/fe-equivm-proofs-land`) belongs to the landing tools alone.  Set it up once:
`git worktree add --detach ~/code/fe-equivm-proofs-land origin/chain`, link `.lake/packages` to the packages of a
built worktree (as the other worktrees do), and build it once under the heavy lock.  `land.sh` refuses a dirty
worktree (it never cleans one), refuses to start when a `lake` or `lean` process has it as its working directory,
and takes the heavy lock (`LAND_LOCK`) for every build and corpus run: one acquisition for the base phase (only
when a baseline is missing) and one for the merge.  `land.lock` in the state directory keeps two landings from
running at once.  The builds, the audit and the corpus stages run capped: `LAND_BUILD_THREADS` parallel Lean
processes in a build, niced, in a systemd user scope with the memory ceiling `LAND_BUILD_MEM` (`config.sh`); a step
that passes the ceiling is killed and fails, and the machine stays up.

## Other options

`--base SHA` lands on another base (a replay); `--all-stages`; `--static-only`; `--no-push-merge`; `LAND_CHAIN`
and `LAND_BRANCH_PREFIX` point `--push` at another branch for tests.  `stmts.py [--json] REV_A REV_B` compares
the audited statements of two revisions by themselves; `pt_compare.py [--json] BEFORE AFTER` compares two tables.

## Known limits

- The audited statement of a `def` is its header; a changed body is reported ("definition bodies changed") but
  does not hold the landing.  A `let x := …` before the first `:=` of a statement ends it there.  A changed
  `variable`, `open` or `notation` command is not seen.
- The push is a plain `git push SHA:refs/heads/chain` (never forced) after a check that `chain` is still the
  base.  A landing in the seconds between the check and the push makes git reject the push as a
  non-fast-forward (STALE), unless it moved `chain` to an ancestor of the merge.
