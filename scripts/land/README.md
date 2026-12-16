# Landing tools

Scripts that land pushed branches (tips) on `chain`: merge, check the diff, build, audit, run the
corpus stages the diff calls for, compare them with the base's, kernel-check the end-to-end instances on the merge, and
push the merge only when every check holds.  Everything runs on lindog.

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
`0 native_decide`; no audited statement changed or removed (`stmts.py`, and the stage `elab` for the statements the sources do
not show); `lake build` rc 0; `scripts/check_audit.sh` rc 0; and for each selected stage (below) its checks.  A stage that
was selected and did not finish is a HOLD.

A static check that fails skips the build, so a landing that touches `scripts/land/` itself needs `--build-anyway` to get its
build and stages, and ends HOLD whatever they say.

## Stages

A stage runs when the diff touches its paths (the table `LAND_STAGE_*` in `config.sh`) or with
`--all-stages`; its result for the merge is compared with the base's, which is computed first if
`tables/<base tree>/` lacks it.  (`e2e` has no baseline: what it asks of the merge does not depend on the base.)  A stage may
also name scripts (`LAND_ROOTS_*`): a change to any module they import, directly or not, selects it.

- `elab`: the audited statements that no source line declares, because a command generates them (`inline_instance` makes
  `…Inline.Examples.FeConstant.modopt_check`).  Selected when there is one.  `elab_stmts.lean` reads the built environment of the base and
  of the merge and prints a fingerprint of each audited name's elaborated type, and for these names one of the definitions
  of the same module the type mentions too, since the command generates those as well.  CLEAN needs: the name exists on both
  sides, is of the same kind, and has both fingerprints equal.  A name that is missing is a HOLD.  For the other audited
  names, compared as text, a type that elaborates differently under the same text is a note in the report (a changed
  `variable`, `open` or notation), not a HOLD.

- `passtable`: `scripts/PassTable.lean` over the corpus (v23: today's `-O1` and `-Os` and the verified profile), the
  top265 and top265v sets in six parts each and the four feproofs roots (`runpt.sh`, 8 parallel streams).  CLEAN needs:
  every part `rc=0` with empty stderr and `ALLDONE` on both sides, 610 sidecars on both sides, "sidecars accepted before and refused now: 0", "sidecars with a refused kind after
  that was not refused before: 0", "function steps accepted alone before and refused now: 0"
  (`pt_compare.py`).  The report lists the newly accepted sidecars by name and the function steps gained per pass.
- `machine`: `scripts/MachineSteps.lean` validation and `scripts/PlaceCheckCount.lean` over the six roots
  (`runmachine.sh`), compared byte for byte with the base's outputs; any difference is a HOLD.
- `link2census`: `scripts/Link2Census.lean` over every lowering record below `LAND_LINK2_ROOTS` (top265-O0, feproofs-O0 and
  e2e-O1v of the corpus: what link 2's checker says of each plan, arm and constructor), in `LAND_LINK2_PARTS` runs, and
  each `scripts/*CheckTest.lean` (`runlink2census.sh`).  Selected by `Fe/Sonatina/Link2/`, by those scripts, and by everything they
  import.  CLEAN needs: every run `rc=0` with empty stderr and every record read or counted as unreadable, on both sides; the
  same records on both sides; no plan (by `checkFn` alone, whatever its callees), arm or init accepted before and refused (or unread, or gone) now, no plan covered before
  and not now, no contract whose whole check was true before and is false now; no new mismatch between the checker and the census's
  mirror of it; no contract newly unreadable; every test of the merge passing, and none gone.  The report lists what was gained.
  By hand: `link2census.py compare DIR DIR`.
- `e2e`: the end-to-end instances of `e2e.json` (`rune2e.sh`, `e2e.py`): for each contract, the merge's own
  `scripts/GenInstance.lean e2e` generates the instance from the corpus, and every generated module is compiled, hence kernel-checked,
  against the landing worktree's own compiled files.  Selected by any change below `Fe/` or to the generator.  CLEAN needs, for
  each contract: the inputs are the ones `e2e.json` names by sha256; every module compiles; the theorems `THEOREMS` of `e2e.py` (the two end
  theorems, the deployed contract, the checks of the program, and the end theorems with gas bounds) exist in the instance's namespace and are theorems; the axioms they reach are among `propext`, `Classical.choice`, `Quot.sound`.
  The axioms are collected by walking every constant (`e2e_audit.lean`), not read from a generated file.
  What the theorems say is recorded, not judged.

  The record, `e2e-after/e2e.json` in the run (kept in `tables/TREE/e2e/`): the proofs commit and tree, the Lean toolchain, the Fe
  and Sonatina commits, the sha256 of every input (sidecar, link2.json, spec-ir, library, both .bin) and of the list; per contract the
  bytecode sizes, the statements with their axioms, module count, seconds, the largest process and its module; the total
  time and the peak memory of the stage.  `peak_process_mb` counts mapped .olean files, `peak_scope_mb` the file cache: both
  are above what the run needs.

Durations on lindog with the heavy lock free (measured 2026-12-05; the last three stages 2026-12-14): a static HOLD 5 s; a doc-only landing 30 s (the
build is a no-op) to 5 min (the worktree was last built at another tree); `lake build` after a source change up to
15 min; the PassTable stage 33 min; the machine stage 2 min per side; `elab` 8 s per side; `link2census` 2 to 3 min
per side; `e2e` 4 to 5 min (the largest module, FeERC20's link-2 check, takes 12 GB).  A landing that needs a baseline runs the base
phase first (build plus stage), so the first landing on a new `chain` tip takes the sum.  A landing waits for the
heavy lock behind other agents' builds (10 min in one test).

To add a stage: give it a path regular expression `LAND_STAGE_<NAME>` in `config.sh` (and export it), write a
runner `run<name>.sh WORKTREE OUTDIR` like `runmachine.sh` (up to `LAND_STREAMS` parallel jobs, per job
`.out`, `.err`, `.rc`, and a done marker), then add the stage to `STAGES`, `MARKER`, `verdict_of` and the
report in `check.py`, to `runner` and the comparisons in `land.sh`, and a test to `test_land.py`.

To add a contract to `e2e`, or after recompiling: put its six files below `LAND_E2E_ROOT` (the corpus's `e2e-O1v/gen.sh` makes them;
`link2` must be among the emitted files) and its entry in `e2e.json`, with the sha256 of each and the compiler commits.
The sha256 are what ties the recorded commits to the files.

`python3 scripts/land/test_land.py` checks the tools' decisions on made-up inputs (a missing generated name, a lost plan, a missing
end theorem, …) in a second, without Lean.  Run it after changing anything here.

The checker tests take the corpus as their argument or in `FE_LINK2_CORPUS` (the stage sets it to `LAND_CORPUS`):
`lake lean scripts/EventsCheckTest.lean -- --run scripts/EventsCheckTest.lean CORPUS`.  A new `scripts/<Name>CheckTest.lean` that does so and exits
non-zero on a failure is run by the stage without further registration.

## Where things are

`$LAND_STATE` (default `~/code/fe-correctness-scratch/provable-pipeline/land/`):

- `runs/NAME/`: `REPORT.md` (base, tips, merge, diff stat, audit lines added and removed by name, changed
  statements with old and new text, table summary, newly accepted sidecars by name, function-step gains,
  timings, verdict and reasons), `verdict.json`, `land.log`, `build.log`, `audit.log`, and the facts the report
  is made from (`meta.tsv`, `static.json`, `elab.json`, `table.json`, `machine.json`, `census.json`; `STAGE-before` and
  `STAGE-after` link to the tables; an output that is not healthy stays there itself).
- `tables/TREE/STAGE/`: the stage outputs, keyed by the git TREE they ran on, so a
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
  `variable`, `open` or `notation` command is only a note, and only when the stage `elab` runs.
- `elab` follows the generated definitions within the theorem's own module.  A change to a checker or a definition it uses
  from another module is not seen there, as for every other audited statement.
- `e2e` compiles against the dependencies in `.lake/packages`, which other worktrees share through links; it checks that each is
  at the manifest's revision, not that its compiled files are.  It does not judge what the end theorems say.
- `--static-only` cannot compare the statements `elab` is for; the report says which.
- A landing never shows that a *gained* plan is right: the soundness proofs and the audit do.
- The push is a plain `git push SHA:refs/heads/chain` (never forced) after a check that `chain` is still the
  base.  A landing in the seconds between the check and the push makes git reject the push as a
  non-fast-forward (STALE), unless it moved `chain` to an ancestor of the merge.
