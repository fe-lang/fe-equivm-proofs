import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Stage3.Place.Fixture

/-!
# `placeCheck` with and without `embedsGlobals` on a corpus

`lake lean scripts/PlaceCheckCount.lean -- --run scripts/PlaceCheckCount.lean PATH...`: for each
`*.sidecar.json` under each `PATH` (a directory, searched recursively, or a sidecar), one line
`SIDECAR<TAB>before<TAB>embeds<TAB>after`: `before` is `placeCheck` without its last conjunct (S14 of
each section and the spill links), `embeds` is `embedsGlobals`, `after` is `placeCheck`.  At the end the
totals, and the number of sidecars `before` accepts and `after` refuses.
-/

open Fe.Sonatina Fe.Sonatina.Stage3.Place

partial def sidecars (dir : System.FilePath) : IO (Array System.FilePath) := do
  if !(← dir.isDir) then return #[dir]
  let mut out := #[]
  for e in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    if ← e.path.isDir then out := out ++ (← sidecars e.path)
    else if e.fileName.endsWith ".sidecar.json" then out := out.push e.path
  return out

def main (args : List String) : IO Unit := do
  let mut total := 0
  let mut before := 0
  let mut after := 0
  let mut lost := 0
  for dir in args do
    for p in ← sidecars dir do
      total := total + 1
      match slice1FixtureOf (← IO.FS.readFile p) with
      | .error e => IO.println s!"{p}\treader: {e.take 80}\t-\t-"
      | .ok (s, h, rr, ri) =>
        let b := placeSec s.asLowered h.runtime "runtime" rr && placeSec s.asLowered h.init "init" ri &&
          spillLinkSec s h.runtime "runtime" rr && spillLinkSec s h.init "init" ri
        let e := s.embedsGlobals h
        let a := s.placeCheck h rr ri
        if b then before := before + 1
        if a then after := after + 1
        if b && !a then lost := lost + 1
        IO.println s!"{p}\t{b}\t{e}\t{a}"
      (← IO.getStdout).flush
  IO.println s!"# {total} sidecars, placeCheck without embedsGlobals {before}, with {after}, accepted before and refused after {lost}"
