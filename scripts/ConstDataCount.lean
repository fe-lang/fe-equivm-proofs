import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.ConstData

/-!
# `const_data` on a corpus (`s3/constdata`)

`lake lean scripts/ConstDataCount.lean -- --run scripts/ConstDataCount.lean ROOT…`: for each sidecar (`*.sidecar.json`, version 11) under each
`ROOT`, read the records (`S13.objectsOf`), build the object `h2` just after `const_data` (the object just before `expand_abi` with passes 8 to 3
undone) and run `ConstData.check (c.before h2) h2` on a `const_data` step that lists a function or changes the declarations.  One line per
sidecar, `path<TAB>verdict<TAB>section<TAB>reason`: `none` (no such step), `unread` (a step of passes 1 to 11 is unread), `no records`, `accepted`,
`refused` (the first section and reason).  Then the counts per `ROOT`.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.Stage3.Place.Early

def isStep {α : Type} (s : Early.Head.Slot α) : Bool := match s with | .step _ => true | .unread _ => false

def rowOf (text : String) : String × String × String :=
  match objectsOf text with
  | .ok (f, d, e, m, r, h, _) =>
    let b := d.before (e.before (m.before (r.before h)))
    let read := isStep f.constrefSpecialize && isStep f.constData && isStep f.objectCombine && isStep f.objOutParam &&
      isStep f.objByvalAbi && isStep f.objAbiElide && isStep f.objLoadStore && isStep f.objLower &&
      isStep d.expandAbi && isStep d.pruneFuncs && isStep d.evmLegalize
    if !read then ("unread", "", "")
    else
      let h7 := f.objLower.apply Head.DChanged.before b
      let h6 := f.objLoadStore.apply Pre.Changed.before h7
      let h5 := f.objAbiElide.apply Pre.Changed.before h6
      let h4 := f.objByvalAbi.apply Pre.Changed.before h5
      let h3 := f.objOutParam.apply Pre.Changed.before h4
      let h2 := f.objectCombine.apply Pre.Changed.before h3
      match f.constData with
      | .step c =>
        if c.changed.isEmpty && c.declsInit.isNone && c.declsRuntime.isNone then ("none", "", "")
        else
          match ConstData.why (c.before h2) h2, ConstData.check (c.before h2) h2 with
          | none, true => ("accepted", "", "")
          | some (sec, reason), false => ("refused", sec, reason)
          | _, _ => ("DISAGREES", "", "")
      | .unread _ => ("unread", "", "")
  | .error _ => ("no records", "", "")

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def countBy (xs : List String) : List (String × Nat) :=
  xs.foldl (fun acc x => match acc.find? (·.1 == x) with
    | some _ => acc.map fun (k, n) => if k == x then (k, n + 1) else (k, n)
    | none => acc ++ [(x, 1)]) []

def main (roots : List String) : IO Unit := do
  for root in roots do
    let mut rows : List (String × String × String) := []
    let paths ← sidecarsUnder root
    for p in paths do
      let row := rowOf (← IO.FS.readFile p)
      IO.println s!"{p}\t{row.1}\t{row.2.1}\t{row.2.2}"
      rows := rows ++ [row]
    let n (v : String) := (rows.filter (·.1 == v)).length
    IO.println s!"# {root}: {paths.size} sidecars, const_data step {n "accepted" + n "refused" + n "DISAGREES"}, accepted {n "accepted"}, \
      refused {n "refused"}, none {n "none"}, unread {n "unread"}, no records {n "no records"}, disagrees {n "DISAGREES"}"
    for (e, k) in countBy ((rows.filter (·.1 == "refused")).map fun r => (r.2.2.take 110).toString) do
      IO.println s!"#   refused x{k}: {e}"
