import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.ObjLowerRead

/-!
# `ObjLower.whyFn` on the `obj_lower` pass of a corpus

`lake lean scripts/ObjLowerCount.lean -- --run scripts/ObjLowerCount.lean ROOT…`: as
`scripts/ExpandAbiCount.lean`, for the pass `obj_lower`.  A section is active when the step lists a
function or the declarations change.  Prints one line per refused pair, and per `ROOT` the counts: the
changed pairs accepted and refused (each reason with a count and an example), the functions the reader
cannot read (each reason), the unchanged pairs, the sections and sidecars all of whose pairs are
accepted, and the sidecars counted as the review's prototype does (a sidecar with no active section
is accepted).
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.ObjLower

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def bump (reasons : List (String × Nat × String)) (key ex : String) : List (String × Nat × String) :=
  match reasons.find? (·.1 == key) with
  | some _ => reasons.map fun (k, n, x) => if k == key then (k, n + 1, x) else (k, n, x)
  | none => reasons ++ [(key, 1, ex)]

def main (args : List String) : IO Unit := do
  for root in args do
    let paths ← sidecarsUnder root
    let mut unreadable := 0
    let mut secs := 0
    let mut activeSecs := 0
    let mut secsOk := 0
    let mut sidecarsActive := 0
    let mut sidecarsOk := 0
    let mut changedFns := 0
    let mut withObj := 0
    let mut lowered := 0
    let mut loweredOk := 0
    let mut acc := 0
    let mut uAcc := 0
    let mut rej := 0
    let mut notReadChanged := 0
    let mut notRead := 0
    let mut reasons : List (String × Nat × String) := []
    let mut uReasons : List (String × Nat × String) := []
    let mut readReasons : List (String × Nat × String) := []
    let mut otherReasons : List (String × Nat × String) := []
    for p in paths do
      let text ← IO.FS.readFile p
      match sectionsOf text with
      | .error e => IO.println s!"{p}\tunreadable\t{e}"; unreadable := unreadable + 1
      | .ok sections =>
        let mut sidecarOk := true
        let mut anyActive := false
        for st in sections do
          secs := secs + 1
          if st.changed.isEmpty && st.declsBefore == st.declsAfter then continue
          activeSecs := activeSecs + 1
          anyActive := true
          let r := reportSec st
          changedFns := changedFns + r.changed
          withObj := withObj + r.withObjects
          if r.tableLowered then
            lowered := lowered + 1
            IO.println s!"{p}\t{st.name}\ttable lowered\t{if r.ok then "accepted" else "refused"}"
            if r.ok then loweredOk := loweredOk + 1
          acc := acc + r.accepted
          uAcc := uAcc + r.uAccepted
          if let some e := r.declsErr then
            IO.println s!"{p}\t{st.name}\tdecls\t{e}"
            otherReasons := bump otherReasons (e.take 80).toString s!"{p} {st.name}"
          for (n, w) in r.refused do
            rej := rej + 1
            IO.println s!"{p}\t{st.name}\t{n}\t{w}"
            reasons := bump reasons (w.take 80).toString s!"{p} {st.name} {n}"
          for (n, w) in r.uRefused do
            uReasons := bump uReasons (w.take 80).toString s!"{p} {st.name} {n}"
          for (n, isCh, w) in r.notRead do
            notRead := notRead + 1
            if isCh then notReadChanged := notReadChanged + 1
            readReasons := bump readReasons ((w.take 70).toString) s!"{p} {st.name} {n}"
          if r.ok then secsOk := secsOk + 1 else sidecarOk := false
        if anyActive then
          sidecarsActive := sidecarsActive + 1
          if sidecarOk then sidecarsOk := sidecarsOk + 1
    IO.println s!"# {root}: {paths.size} sidecars ({unreadable} unreadable), {secs} sections, {activeSecs} active (the step lists a function or the declarations change), {sidecarsActive} active sidecars"
    IO.println s!"#   changed functions: {changedFns} ({withObj} with an object instruction); accepted {acc}, refused {rej}, not read {notReadChanged}"
    for (k, n, x) in reasons do
      IO.println s!"#   refused: {n}\t{k}\t(e.g. {x})"
    for (k, n, x) in otherReasons do
      IO.println s!"#   section refused: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   sections whose struct table the pass lowers (an objref field, no enum): {lowered}, fully accepted {loweredOk}"
    IO.println s!"#   functions the reader cannot read (before or after, changed or not): {notRead}"
    for (k, n, x) in readReasons do
      IO.println s!"#   not read: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   unchanged functions of active sections: accepted {uAcc}, refused {uReasons.foldl (fun a (_, n, _) => a + n) 0}"
    for (k, n, x) in uReasons do
      IO.println s!"#   unchanged refused: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   active sections all of whose functions are accepted: {secsOk} of {activeSecs}; active sidecars all of whose sections are: {sidecarsOk} of {sidecarsActive}; sidecars accepted counting the inactive: {paths.size - unreadable - sidecarsActive + sidecarsOk} of {paths.size}"
