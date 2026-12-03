import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.ObjByvalRead

/-!
# `ObjByval.whyPair` on the `obj_byval_abi` pass of a corpus

`lake lean scripts/ObjByvalCount.lean -- --run scripts/ObjByvalCount.lean ROOT…`: as
`scripts/ObjLowerCount.lean`, for the pass `obj_byval_abi`.  A section is active when the step lists a
function or the declarations change.  Prints one line per refused pair, and per `ROOT` the counts: the
changed pairs accepted (the signature kept, planned) and refused (each reason with a count and an example),
the modes of the accepted, the functions the reader cannot read, the unchanged pairs, the sections and
sidecars all of whose pairs are accepted.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.ObjByval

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
    let mut readableSidecars := 0
    let mut readableOk := 0
    let mut rChanged := 0
    let mut rAcc := 0
    let mut rUAcc := 0
    let mut changedFns := 0
    let mut acc := 0
    let mut callerOnly := 0
    let mut uAcc := 0
    let mut rej := 0
    let mut notReadChanged := 0
    let mut notRead := 0
    let mut nLoad := 0
    let mut nFold := 0
    let mut nStore := 0
    let mut nRFold := 0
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
        let mut readable := true
        let mut readableAcc := true
        let mut scChanged := 0
        let mut scAcc := 0
        let mut scUAcc := 0
        let mut anyActive := false
        for st in sections do
          secs := secs + 1
          if st.changed.isEmpty && st.declsBefore == st.declsAfter then continue
          activeSecs := activeSecs + 1
          anyActive := true
          let r := reportSec st (true, true)
          changedFns := changedFns + r.changed
          acc := acc + r.accepted
          callerOnly := callerOnly + r.callerOnly
          uAcc := uAcc + r.uAccepted
          nLoad := nLoad + r.nLoad
          nFold := nFold + r.nFold
          nStore := nStore + r.nStore
          nRFold := nRFold + r.nRFold
          for e in [r.declsErr, r.planErr] do
            if let some e := e then
              IO.println s!"{p}\t{st.name}\tsection\t{e}"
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
          scChanged := scChanged + r.changed
          scAcc := scAcc + r.accepted
          scUAcc := scUAcc + r.uAccepted
          if r.planErr.isSome || r.declsErr.isSome || r.notRead.any (·.2.1) then readable := false
          if !(r.refused.isEmpty && r.uRefused.isEmpty) then readableAcc := false
        if anyActive then
          sidecarsActive := sidecarsActive + 1
          if sidecarOk then sidecarsOk := sidecarsOk + 1
          if readable then
            readableSidecars := readableSidecars + 1
            rChanged := rChanged + scChanged
            rAcc := rAcc + scAcc
            rUAcc := rUAcc + scUAcc
            if readableAcc then readableOk := readableOk + 1
    IO.println s!"# {root}: {paths.size} sidecars ({unreadable} unreadable), {secs} sections, {activeSecs} active, {sidecarsActive} active sidecars"
    IO.println s!"#   changed functions: {changedFns}; accepted {acc} (signature kept {callerOnly}), refused {rej}, not read {notReadChanged}"
    IO.println s!"#   modes of the accepted planned functions: by-value loaded {nLoad}, folded {nFold}; hidden outputs stored {nStore}, folded {nRFold}"
    for (k, n, x) in reasons do
      IO.println s!"#   refused: {n}\t{k}\t(e.g. {x})"
    for (k, n, x) in otherReasons do
      IO.println s!"#   section refused: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   functions the reader cannot read (before or after, changed or not): {notRead}"
    for (k, n, x) in readReasons do
      IO.println s!"#   not read: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   unchanged functions of active sections: accepted {uAcc}, refused {uReasons.foldl (fun a (_, n, _) => a + n) 0}"
    for (k, n, x) in uReasons do
      IO.println s!"#   unchanged refused: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   active sidecars with every listed function read (the frame's readable): {readableSidecars}; of them with no refused pair: {readableOk}; their changed functions {rChanged}, accepted {rAcc}, unchanged accepted {rUAcc}"
    IO.println s!"#   active sections all of whose functions are accepted: {secsOk} of {activeSecs}; active sidecars all of whose sections are: {sidecarsOk} of {sidecarsActive}; sidecars accepted counting the inactive: {paths.size - unreadable - sidecarsActive + sidecarsOk} of {paths.size}"
