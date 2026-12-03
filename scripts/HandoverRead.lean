import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.SelectRead

/-!
# Every text of the handover and of the early record is read (`s3/h2`)

`lake lean scripts/HandoverRead.lean -- --run scripts/HandoverRead.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11) under each `ROOT`:

- the handover module `ir` is read (`Select.moduleOf`: its declarations, every function, the object);
- in each section's early record (`pre_machine_steps`): `start_decls` and every `decls` text of a pass are read
  (`parseDeclsText`), and every function snapshot (`lowered`, each early pass's `added` and step functions) is read with
  the struct table of `start_decls` (`RawSnap.read`).

Prints one line per sidecar, `path<TAB>module<TAB>texts<TAB>rejected`, then per `ROOT` the sidecars, the modules read, the
early-record texts and those rejected, and the reasons of the rejections with their counts.  The target is no rejection.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

/-- The reason of a rejection, without what varies from one text to the next. -/
def reasonClass (e : String) : String :=
  match e.splitOn "unsupported instruction " with
  | [_, rest] => "unsupported instruction " ++ (rest.splitOn " ").headD ""
  | _ => (e.take 120).toString

/-- The early-record texts of a section's lowering: how many are read, and why the others are not. -/
def sectionTexts (lowering : Json) : Except String (Nat × List String) := do
  let pre ← parsePreSteps (← lowering.getObjVal? "pre_machine_steps")
  let early := pre.early
  let table := ((parseDeclsText early.startDecls).toOption.map (·.structs)).getD []
  let decls := early.startDecls :: early.passes.filterMap (·.decls)
  let snaps := early.lowered ++ early.passes.flatMap fun p => p.added ++ p.steps.flatMap (·.2)
  let declsBad := decls.filterMap fun t => match parseDeclsText t with
    | .ok _ => none
    | .error e => some s!"declarations: {reasonClass e}"
  let snapsBad := snaps.filterMap fun s => match s.read "text" table with
    | .ok _ => none
    | .error e => some (reasonClass e)
  let bad := declsBad ++ snapsBad
  return (decls.length + snaps.length, bad)

def rowOf (text : String) : String × Nat × List String :=
  let mod := match Select.moduleOf text with
    | .ok _ => ("read", [])
    | .error e => ("error", [reasonClass e])
  let secs : Except String (Nat × List String) := do
    let json ← Json.parse text
    let sections ← json.getObjValAs? (Array Json) "sections"
    sections.foldlM (init := (0, [])) fun (n, bad) s => do
      let (m, b) ← sectionTexts (← s.getObjVal? "lowering")
      return (n + m, bad ++ b)
  match secs with
  | .ok (n, bad) => (mod.1, n, mod.2 ++ bad)
  | .error e => (mod.1, 0, mod.2 ++ [s!"record: {reasonClass e}"])

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def countBy (xs : List String) : List (String × Nat) :=
  xs.foldl (fun acc x => match acc.find? (·.1 == x) with
    | some _ => acc.map fun (k, n) => if k == x then (k, n + 1) else (k, n)
    | none => acc ++ [(x, 1)]) []

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut rows : List (String × Nat × List String) := []
    for p in paths do
      let row := rowOf (← IO.FS.readFile p)
      IO.println s!"{p}\t{row.1}\t{row.2.1}\t{row.2.2.length}"
      rows := rows ++ [row]
    let texts := rows.foldl (· + ·.2.1) 0
    let bad := rows.flatMap (·.2.2)
    IO.println s!"# {root}: {paths.size} sidecars, {(rows.filter (·.1 == "read")).length} modules read, \
      {texts} early-record texts, {bad.length} rejected (module errors and texts)"
    for (e, n) in countBy bad do
      IO.println s!"#   rejected x{n}: {e}"
