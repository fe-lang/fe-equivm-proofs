import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.ExpandAbiRead

/-!
# `ExpandAbi.whyPair` on the `expand_abi` pass of a corpus

`lake lean scripts/ExpandAbiCount.lean -- --run scripts/ExpandAbiCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11; the JSON is read directly) under each `ROOT`, and each section, the
function texts just before the pass `expand_abi` (`lowered`, then each earlier pass's `removed`,
steps and `added`) and just after it (the step's `out`s), and the struct types before and after
(`start_decls`, the last `decls`).  Every function the step lists is a changed pair `(f, f')`; every
other function of the section is the pair `(f, f)`.  The plans are read off the pairs, and each pair
goes through `ExpandAbi.whyPair` with the struct types of the input.

Prints one line per refused pair, `path<TAB>section<TAB>function<TAB>reason`, a line per sidecar or
section that could not be read, and per `ROOT`: the sections the step is active in, the changed pairs
accepted and refused (each reason with a count and an example), the functions the reader cannot read
(before or after text; each reason with a count), the plans (functions whose signature changes,
changed callers that keep theirs), the unchanged functions accepted and refused, and the sections and
sidecars all of whose pairs are accepted.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.ExpandAbi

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
    let mut acc := 0
    let mut callerOnly := 0
    let mut planned := 0
    let mut uAcc := 0
    let mut standIn := 0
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
          if st.changed.isEmpty then continue
          activeSecs := activeSecs + 1
          anyActive := true
          let r := reportSec st
          changedFns := changedFns + r.changed
          acc := acc + r.accepted
          callerOnly := callerOnly + r.callerOnly
          planned := planned + r.planned
          uAcc := uAcc + r.uAccepted
          standIn := standIn + r.standInAccepted
          if let some e := r.declsErr then
            IO.println s!"{p}\t{st.name}\tdecls\t{e}"
            otherReasons := bump otherReasons (e.take 80).toString s!"{p} {st.name}"
          if let some e := r.planErr then
            IO.println s!"{p}\t{st.name}\tplans\t{e}"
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
    IO.println s!"# {root}: {paths.size} sidecars ({unreadable} unreadable), {secs} sections, {activeSecs} active (the step lists a function), {sidecarsActive} active sidecars"
    IO.println s!"#   changed functions: {changedFns}; accepted {acc} ({callerOnly} keep their signature), refused {rej}, not read {notReadChanged}; functions with a plan: {planned}"
    for (k, n, x) in reasons do
      IO.println s!"#   refused: {n}\t{k}\t(e.g. {x})"
    for (k, n, x) in otherReasons do
      IO.println s!"#   section refused: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   functions the reader cannot read (before or after, changed or not): {notRead}; accepted read through a stand-in for bswap, evm_udivo or evm_sdivo: {standIn}"
    for (k, n, x) in readReasons do
      IO.println s!"#   not read: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   unchanged functions of active sections: accepted {uAcc}, refused {uReasons.foldl (fun a (_, n, _) => a + n) 0}"
    for (k, n, x) in uReasons do
      IO.println s!"#   unchanged refused: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   active sections all of whose functions are accepted: {secsOk} of {activeSecs}; active sidecars all of whose sections are: {sidecarsOk} of {sidecarsActive}"
