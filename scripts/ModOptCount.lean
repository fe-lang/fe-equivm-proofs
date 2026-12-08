import Fe.Sonatina.Stage3.Steps.ModRead
import Fe.Sonatina.Stage3.Steps.SelectRead

/-!
# The module optimizer's record on a corpus

`lake lean scripts/ModOptCount.lean -- --run scripts/ModOptCount.lean ROOT…`: for each sidecar (`*.sidecar.json`, version 15)
under each `ROOT`, read the profile and the record of the module optimizer (`ModRead.recordOf`, which replays it from
`ir_unoptimized` to `ir`) and the two modules (`Select.moduleOfUnoptimized`, `Select.moduleOf`), and decide
`ModOpt.check U M mo` with the sidecar's symbol tables.  Prints one line per sidecar, tab separated:

    path, profile, status, first pass index, pass, section, reason, lint

where `status` is `accepted`, `refused` (with the pass `ModOpt.check` refuses at, `ModOpt.why`: the last refused pass in the
compiler's order, which the backward check meets first, or `select` when the object before the first pass is not a selection
of `U`) or `reader error` (the sidecar, its profile or its record cannot be read, or the record does not replay; the reason
follows).  `lint` is `ok` when the record's passes are the profile's schedule (`Profile.passKinds`), else what differs.  Then,
per `ROOT`, the counts.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

/-- The symbol tables of the sections `init` and `runtime`. -/
def symbolsOf (json : Json) : Except String (List (String × Nat × Nat) × List (String × Nat × Nat)) := do
  let (_, sections) ← Parse.sidecarSections json
  let tableOf (name : String) : Except String (List (String × Nat × Nat)) := do
    let some s := sections.find? (·.getObjValAs? String "name" == .ok name) | throw s!"no section {name}"
    Parse.parseSymbols s
  return (← tableOf "init", ← tableOf "runtime")

/-- Whether the record's passes are the profile's schedule, and if not, the first place they differ. -/
def lint (profile : ModRead.Profile) (mo : ModOpt.Rec) : String :=
  let want := profile.passKinds
  let got := mo.map (·.name)
  if want == got then "ok"
  else
    let i := ((want.zip got).findIdx? fun (a, b) => a != b).getD (min want.length got.length)
    s!"the record's passes are not the profile's schedule: at {i}, {got[i]?.getD "end"} for {want[i]?.getD "end"} ({got.length} passes, the schedule {want.length})"

/-- The verdict on one sidecar: its profile name, the first refusal (`none`: accepted) and the lint. -/
def verdictOf (text : String) : Except String (String × Option (Nat × String × String × String) × String) := do
  let (profile, mo) ← ModRead.recordOf text
  let U ← Select.moduleOfUnoptimized text
  let M ← Select.moduleOf text
  let (si, sr) ← symbolsOf (← Json.parse text)
  let ok := ModOpt.check U M mo si sr
  let why := ModOpt.why U M mo si sr
  let first : Option (Nat × String × String × String) :=
    if ok then none else some (why.getD (0, "", "", "refused, no reason"))
  return (profile.name, first, lint profile mo)

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut accepted := 0
    let mut refused := 0
    let mut errors := 0
    let mut lintFails := 0
    for p in paths do
      let text ← IO.FS.readFile p
      match verdictOf text with
      | .ok (name, none, l) =>
        accepted := accepted + 1
        if l != "ok" then lintFails := lintFails + 1
        IO.println s!"{p}\t{name}\taccepted\t\t\t\t\t{l}"
      | .ok (name, some (i, pass, sec, r), l) =>
        refused := refused + 1
        if l != "ok" then lintFails := lintFails + 1
        IO.println s!"{p}\t{name}\trefused\t{i}\t{pass}\t{sec}\t{r.replace "\t" " "}\t{l}"
      | .error e =>
        errors := errors + 1
        IO.println s!"{p}\t\treader error\t\t\t\t{e.replace "\t" " "}\t"
    IO.println s!"# {root}: {paths.size} sidecars, {accepted} accepted, {refused} refused, {errors} reader errors, {lintFails} not on the profile's schedule"
