import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why

/-!
# `Pre.check` on a corpus

`lake lean scripts/PreCount.lean -- --run scripts/PreCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11) under each `ROOT`, read the record of the four passes before the last
edge split (`S13.objectsOf`) and run `Pre.check` on it.  Prints one line per sidecar,
`path<TAB>verdict<TAB>pass<TAB>section<TAB>function<TAB>functions per pass`, where the verdict is
`accepted`, `rejected` (`pass`, `section` and `function` are the first the checks refuse,
`Pre.why`), `reader error` (the sidecar or its record cannot be read; `pass` is empty, the error
follows), or `DISAGREES` (`Pre.why` and `Pre.check` differ: a bug of the diagnostic); the last
column is the number of functions each of `fold_fresh`, `keccak_words`, `promote_mallocs` and
`unit_erasure` changed, in both sections.  Then, per `ROOT`, the number of sidecars, readable ones,
accepted, and rejected by pass.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

/-- The functions each of the four passes changed, in both sections. -/
def counts (r : Pre.Rec) : List Nat :=
  [r.foldFresh, r.keccakWords, r.promoteMallocs, r.unitErasure].map fun c =>
    c.init.length + c.runtime.length

/-- The verdict line of a sidecar's text: verdict, pass, section, function, counts. -/
def rowOf (text : String) : String × List String :=
  match objectsOf text with
  | .error e => ("reader error", [e])
  | .ok (_, _, _, _, r, h, _) =>
    let cs := toString (counts r)
    match Pre.why r h, Pre.check r h with
    | none, true => ("accepted", ["", "", "", cs])
    | some (pass, sec, f), false => ("rejected", [pass, sec, f, cs])
    | _, _ => ("DISAGREES", ["", "", "", cs])

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def countBy (xs : List String) : List (String × Nat) :=
  xs.foldl (fun acc x => match acc.find? (·.1 == x) with
    | some _ => acc.map fun (k, n) => if k == x then (k, n + 1) else (k, n)
    | none => acc ++ [(x, 1)]) []

def main (roots : List String) : IO Unit := do
  for root in roots do
    let mut rows : List (String × List String) := []
    let paths ← sidecarsUnder root
    for p in paths do
      let row := rowOf (← IO.FS.readFile p)
      let (verdict, rest) := row
      IO.println s!"{p}\t{verdict}\t{"\t".intercalate rest}"
      rows := rows ++ [row]
    let accepted := rows.filter (·.1 == "accepted")
    let unreadable := rows.filter (·.1 == "reader error")
    IO.println s!"# {root}: {paths.size} sidecars, {rows.length - unreadable.length} read, \
      {accepted.length} accepted by Pre.check"
    for (v, n) in countBy ((rows.filter (·.1 != "accepted")).map (·.1)) do
      IO.println s!"#   {n} {v}"
    for (pass, n) in countBy ((rows.filter (·.1 == "rejected")).map (·.2.headD "")) do
      IO.println s!"#   {n} rejected by {pass}"
