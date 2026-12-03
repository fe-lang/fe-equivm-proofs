import Fe.Sonatina.Stage3.Steps.MemLegRead
import Fe.Sonatina.Stage3.Steps.MemLegTunnel

/-!
# `MemLeg.checkFunc` on the corpus

`lake lean scripts/MemLegCount.lean -- --run scripts/MemLegCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11) under each `ROOT`, and each section, every function the memory
legalization changed (`pairsOfSidecar`: its text after `legalize_edge_split` against its text after
`mem_cleanup`) is run through `MemLeg.whyFunc` with the section's struct types.  Prints one line
per rejected function, `path<TAB>section<TAB>function<TAB>reason`, a line per sidecar that could
not be read, a line `all accepted<TAB>path<TAB>n functions` per sidecar all of whose changed
functions are accepted and `no changed function<TAB>path` per sidecar with none, and then per
`ROOT`: the sidecars, the functions accepted and rejected, each distinct rejection reason with a
count and one example, and the number of sidecars all of whose changed functions are accepted (at
least one).
-/

open Fe.Sonatina Fe.Sonatina.Stage3.Place.MemLeg

def tunnelPair (structs : List (String × List Ty)) (p : RawPair) : Bool :=
  match readFunc p.before, readFunc p.after with
  | .ok f, .ok f' => Fe.Sonatina.Stage3.Place.MemLegTunnel.checkPair structs f f'
  | _, _ => false

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def bump (reasons : List (String × Nat × String)) (key ex : String) : List (String × Nat × String) :=
  match reasons.find? (·.1 == key) with
  | some _ => reasons.map fun (k, n, x) => if k == key then (k, n + 1, x) else (k, n, x)
  | none => reasons ++ [(key, 1, ex)]

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut acc := 0
    let mut viaTunnel := 0
    let mut rej := 0
    let mut unreadable := 0
    let mut allAcc := 0
    let mut noPairs := 0
    let mut reasons : List (String × Nat × String) := []
    for p in paths do
      match pairsOfSidecar (← IO.FS.readFile p) with
      | .error e => IO.println s!"{p}\tunreadable\t{e}"; unreadable := unreadable + 1
      | .ok secs =>
        let mut sideAcc := 0
        let mut sideRej := 0
        for sec in secs do
          for pr in sec.pairs do
            match whyRaw sec.structs pr with
            | none => acc := acc + 1; sideAcc := sideAcc + 1
            | some why =>
              if tunnelPair sec.structs pr then
                viaTunnel := viaTunnel + 1; acc := acc + 1; sideAcc := sideAcc + 1
              else
              rej := rej + 1; sideRej := sideRej + 1
              IO.println s!"{p}\t{sec.name}\t{pr.name}\t{why}"
              reasons := bump reasons (why.take 100).toString s!"{p} {sec.name} {pr.name}"
        if sideRej == 0 && sideAcc > 0 then
          allAcc := allAcc + 1
          IO.println s!"all accepted\t{p}\t{sideAcc} functions"
        if sideRej == 0 && sideAcc == 0 then
          noPairs := noPairs + 1
          IO.println s!"no changed function\t{p}"
    IO.println s!"# {root}: {paths.size} sidecars ({unreadable} unreadable), {acc} functions accepted ({viaTunnel} through empty-block removal), {rej} rejected"
    IO.println s!"# {root}: sidecars all of whose changed functions are accepted: {allAcc}; with no changed function: {noPairs}"
    for (k, n, x) in reasons do
      IO.println s!"# {root}: {n}\t{k}\t(e.g. {x})"
