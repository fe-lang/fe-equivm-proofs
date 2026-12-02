import Fe.Sonatina.Stage3.Steps.MemLegRead
import Fe.Sonatina.Stage3.Steps.MemLeg2

/-!
# `MemLeg2.checkFunc` (tier 2a) on the corpus, against tier 1b's

`lake lean scripts/MemLeg2Count.lean -- --run scripts/MemLeg2Count.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 9) under each `ROOT`, and each section, every function the memory
legalization changed (`MemLeg.pairsOfSidecar`) is run through `MemLeg2.whyFunc` with the section's
struct types, and through tier 1b's `MemLeg.whyFunc`.  Prints one line per function tier 2a
rejects, `path<TAB>section<TAB>function<TAB>reason`, a line `REGRESSION` for each function tier 1b
accepts and tier 2a rejects, a line `all accepted<TAB>path<TAB>n functions` per sidecar all of
whose changed functions tier 2a accepts, and per `ROOT`: the sidecars, the functions tier 2a
accepts and rejects, those tier 1b accepts, the regressions, each distinct rejection reason with a
count and one example, and the number of sidecars all of whose changed functions are accepted.
-/

open Fe.Sonatina

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def bump (reasons : List (String × Nat × String)) (key ex : String) : List (String × Nat × String) :=
  match reasons.find? (·.1 == key) with
  | some _ => reasons.map fun (k, n, x) => if k == key then (k, n + 1, x) else (k, n, x)
  | none => reasons ++ [(key, 1, ex)]

/-- Tier 2a's reason for the pair, `none` if accepted. -/
def why2 (structs : List (String × List Ty)) (p : Stage3.Place.MemLeg.RawPair) : Option String :=
  match Stage3.Place.MemLeg.readFunc p.before, Stage3.Place.MemLeg.readFunc p.after with
  | .ok f, .ok f' => Stage3.Place.MemLeg2.whyFunc structs f f'
  | .error e, _ => some s!"the input is not read: {e}"
  | _, .error e => some s!"the output is not read: {e}"

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut acc := 0
    let mut rej := 0
    let mut old := 0
    let mut regress := 0
    let mut unreadable := 0
    let mut allAcc := 0
    let mut reasons : List (String × Nat × String) := []
    for p in paths do
      match Stage3.Place.MemLeg.pairsOfSidecar (← IO.FS.readFile p) with
      | .error e => IO.println s!"{p}\tunreadable\t{e}"; unreadable := unreadable + 1
      | .ok secs =>
        let mut sideAcc := 0
        let mut sideRej := 0
        for sec in secs do
          for pr in sec.pairs do
            let w1 := Stage3.Place.MemLeg.whyRaw sec.structs pr
            if w1.isNone then old := old + 1
            match why2 sec.structs pr with
            | none => acc := acc + 1; sideAcc := sideAcc + 1
            | some why =>
              rej := rej + 1; sideRej := sideRej + 1
              IO.println s!"{p}\t{sec.name}\t{pr.name}\t{why}"
              reasons := bump reasons (why.take 100).toString s!"{p} {sec.name} {pr.name}"
              if w1.isNone then
                regress := regress + 1
                IO.println s!"REGRESSION\t{p}\t{sec.name}\t{pr.name}\t{why}"
        if sideRej == 0 && sideAcc > 0 then
          allAcc := allAcc + 1
          IO.println s!"all accepted\t{p}\t{sideAcc} functions"
    IO.println s!"# {root}: {paths.size} sidecars ({unreadable} unreadable), {acc} functions accepted, {rej} rejected; tier 1b accepts {old}, regressions {regress}"
    IO.println s!"# {root}: sidecars all of whose changed functions are accepted: {allAcc}"
    for (k, n, x) in reasons do
      IO.println s!"# {root}: {n}\t{k}\t(e.g. {x})"
