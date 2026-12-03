import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.SelectRead
import Fe.Sonatina.Stage3.Steps.Select

/-!
# Section selection on a corpus (`s3/select`)

`lake lean scripts/SelectCount.lean -- --run scripts/SelectCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11) under each `ROOT`, read the module (`Select.moduleOf`) and the records
(`S13.objectsOf`) and run `Select.check` on the object `B` just before `constref_specialize`
(`f.before (d.before (e.before (m.before (r.before h))))`).  Prints one line per sidecar,
`path<TAB>module<TAB>module reason<TAB>select<TAB>select section<TAB>select reason`: `module` is `read` or `error`
(the reason follows); `select` is `accepted` (`Select.check` and `Select.lint`), `lint refused` (`Select.check` accepts, `Select.lint` does not:
the entry or a callee is not a function of the section; `Select.lintWhy` gives the reason), `rejected` (`Select.why`),
`unread` (a step of passes 1 to 11 of the records is unread, so `B` is no object), `no records` (`objectsOf` fails) or
`DISAGREES` (`Select.why` and `Select.check`, or `Select.lintWhy` and `Select.lint`, differ).  Then, per `ROOT`, the sidecars, the modules read, the reasons of the reader errors, and the
checks accepted.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

def isStep {α : Type} (s : Early.Head.Slot α) : Bool := match s with | .step _ => true | .unread _ => false

/-- The reason of a reader error, without what varies from one sidecar to the next. -/
def reasonClass (e : String) : String :=
  match e.splitOn "unsupported instruction " with
  | [_, rest] => "unsupported instruction " ++ (rest.splitOn " ").headD ""
  | _ =>
    match e.splitOn "the module declares the enum type " with
    | [_, _] => "the module declares an enum type"
    | _ => (e.take 120).toString

def rowOf (text : String) : String × String × String × String × String :=
  let mod := Select.moduleOf text
  let (mv, mr) := match mod with | .ok _ => ("read", "") | .error e => ("error", reasonClass e)
  match mod, objectsOf text with
  | .ok hov, .ok (f, d, e, m, r, h, _) =>
    let b := f.before (d.before (e.before (m.before (r.before h))))
    let read := isStep f.constrefSpecialize && isStep f.constData && isStep f.objectCombine && isStep f.objOutParam &&
      isStep f.objByvalAbi && isStep f.objAbiElide && isStep f.objLoadStore && isStep f.objLower &&
      isStep d.expandAbi && isStep d.pruneFuncs && isStep d.evmLegalize
    if !read then (mv, mr, "unread", "", "")
    else
      match Select.why hov.module hov.initEntry hov.runtimeEntry b, Select.check hov.module hov.initEntry hov.runtimeEntry b with
      | none, true =>
        match Select.lintWhy hov.initEntry hov.runtimeEntry b, Select.lint hov.initEntry hov.runtimeEntry b with
        | none, true => (mv, mr, "accepted", "", "")
        | some (sec, why), false => (mv, mr, "lint refused", sec, why)
        | _, _ => (mv, mr, "DISAGREES", "", "")
      | some (sec, why), false => (mv, mr, "rejected", sec, why)
      | _, _ => (mv, mr, "DISAGREES", "", "")
  | _, .error _ => (mv, mr, "no records", "", "")
  | .error _, .ok _ => (mv, mr, "unread", "", "")

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def countBy (xs : List String) : List (String × Nat) :=
  xs.foldl (fun acc x => match acc.find? (·.1 == x) with
    | some _ => acc.map fun (k, n) => if k == x then (k, n + 1) else (k, n)
    | none => acc ++ [(x, 1)]) []

def main (roots : List String) : IO Unit := do
  for root in roots do
    let mut rows : List (String × String × String × String × String) := []
    let paths ← sidecarsUnder root
    for p in paths do
      let row := rowOf (← IO.FS.readFile p)
      IO.println s!"{p}\t{row.1}\t{row.2.1}\t{row.2.2.1}\t{row.2.2.2.1}\t{row.2.2.2.2}"
      rows := rows ++ [row]
    let read := rows.filter (·.1 == "read")
    let sel (v : String) := (rows.filter (·.2.2.1 == v)).length
    IO.println s!"# {root}: {paths.size} sidecars, {read.length} modules read, select accepted {sel "accepted"}, \
      lint refused {sel "lint refused"}, rejected {sel "rejected"}, step unread {sel "unread"} (among the modules read: \
      {(read.filter (·.2.2.1 == "unread")).length}), no records {sel "no records"}, disagrees {sel "DISAGREES"}"
    for (e, n) in countBy ((rows.filter (·.1 == "error")).map (·.2.1)) do
      IO.println s!"#   module reader error x{n}: {e}"
    for (e, n) in countBy ((rows.filter (·.2.2.1 == "rejected")).map fun r => r.2.2.2.2) do
      IO.println s!"#   rejected x{n}: {(e.take 120).toString}"
    for (e, n) in countBy ((rows.filter (·.2.2.1 == "lint refused")).map fun r => r.2.2.2.2) do
      IO.println s!"#   lint refused x{n}: {(e.take 120).toString}"
