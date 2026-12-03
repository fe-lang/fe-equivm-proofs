import Fe.Sonatina.Stage3.Place.SpillJoin
import Fe.Sonatina.Stage3.Place.Fixture

/-!
# The hypotheses of `slice1_sound` on corpus sidecars, with and without spills

`lake lean scripts/SpillCount.lean -- --run scripts/SpillCount.lean PATH...`: for each `*.sidecar.json`
under each `PATH` (a directory, searched recursively, or a sidecar), one line `SIDECAR<TAB>spilled<TAB>before<TAB>after<TAB>why`:

- `spilled`: a section of the sidecar has a function with a memory spill record;
- `before`: what the theorem took before the spill route: `validate`, `Check.check` (a sidecar
  with memory spills is rejected) and `placeSec` of both sections;
- `after`: what it takes now: `validate`, `Check.checkSpills` and `placeCheck` (`placeSec` of both
  sections, and the link of each section's spill plan to its record);
- `why`: for a sidecar `after` rejects, the first hypothesis that fails.
-/

open Fe.Sonatina Fe.Sonatina.Stage3.Place

partial def sidecars (dir : System.FilePath) : IO (Array System.FilePath) := do
  if !(← dir.isDir) then return #[dir]
  let mut out := #[]
  for e in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    if ← e.path.isDir then out := out ++ (← sidecars e.path)
    else if e.fileName.endsWith ".sidecar.json" then out := out.push e.path
  return out

def line (path : System.FilePath) : IO String := do
  let text ← IO.FS.readFile path
  match slice1FixtureOf text with
  | .error e => return s!"{path}\t-\t-\t-\treader: {e.take 80}"
  | .ok (s, h, rr, ri) =>
    let spilled := !s.noSpills
    let v := s.validate
    let c0 := Check.check s
    let c := Check.checkSpills s
    let pr := placeSec s.asLowered h.runtime "runtime" rr
    let pi := placeSec s.asLowered h.init "init" ri
    let lr := spillLinkSec s h.runtime "runtime" rr
    let li := spillLinkSec s h.init "init" ri
    let before := v && c0 && pr && pi
    let after := v && c && pr && pi && lr && li
    let why :=
      if after then "-"
      else if !v then "validate"
      else if !c then "checkSpills"
      else if !pr then "place runtime"
      else if !pi then "place init"
      else if !lr then "link runtime"
      else "link init"
    return s!"{path}\t{spilled}\t{before}\t{after}\t{why}"

def main (args : List String) : IO Unit := do
  for dir in args do
    for p in ← sidecars dir do
      IO.println (← line p)
      (← IO.getStdout).flush
