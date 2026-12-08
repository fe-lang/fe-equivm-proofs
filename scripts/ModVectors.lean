import Fe.Sonatina.Stage3.Steps.ModRead

/-!
# The module record's test vectors

`lake lean scripts/ModVectors.lean -- --run scripts/ModVectors.lean DIR…`: for each vector under each `DIR` (a directory
with `before.txt` and `after.txt`, and either `edits.json`, the edits of a function step, or `site.json` and `callee.txt`,
an inlined call), apply it to `before.txt` (`ModText.applyEdits`, `ModText.rebuild`) and compare with `after.txt`.  Prints
one line per vector, `ok` or `FAIL` with the reason, then the counts.  The vectors are the module-steps recorder's
(`s4/modsteps/vectors/`, `INDEX.tsv`).
-/

open Lean Fe.Sonatina.Stage3.Place

def main (roots : List String) : IO Unit := do
  for root in roots do
    let entries ← System.FilePath.readDir root
    let dirs := (entries.filter (·.fileName != "INDEX.tsv")).qsort (·.fileName < ·.fileName)
    let mut ok := 0
    let mut fails := 0
    for e in dirs do
      let d := e.path
      unless ← (d / "before.txt").pathExists do continue
      let before ← IO.FS.readFile (d / "before.txt")
      let after ← IO.FS.readFile (d / "after.txt")
      let result : Except String String ← do
        if ← (d / "edits.json").pathExists then
          let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (d / "edits.json")))
          pure (ModRead.readEdits j >>= ModText.applyEdits before)
        else
          let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (d / "site.json")))
          let callee ← IO.FS.readFile (d / "callee.txt")
          pure (ModRead.readSite j >>= ModText.rebuild before callee)
      match result with
      | .ok t =>
        if t == after then
          ok := ok + 1
          IO.println s!"ok\t{e.fileName}"
        else
          fails := fails + 1
          IO.println s!"FAIL\t{e.fileName}\tthe text is not after.txt"
      | .error err =>
        fails := fails + 1
        IO.println s!"FAIL\t{e.fileName}\t{err}"
    IO.println s!"# {root}: {ok} ok, {fails} failed"
