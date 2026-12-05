import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Cfg.RangeHint
import Fe.Sonatina.Stage3.Steps.KbAlias
import Fe.Sonatina.Stage3.Steps.RangeRecord
import Fe.Sonatina.Stage3.Steps.LsrP

/-!
# `loop_strength_reduce` function steps (`s3/loops`)

`lake lean scripts/LsrCount.lean -- --run scripts/LsrCount.lean ROOT...`: for each sidecar under each `ROOT`, every function step of a
`loop_strength_reduce` step with the pair of functions before and after it.  Prints one line per function step: whether `LsrP.checkFunc`
accepts it (the check of `Group`), why not, the number of recurrences it reads, and whether `Lsr.checkFunc` alone (no created preheader)
accepts it.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH

def analyse (path : String) (place : Nat) (kind sec : String) (structs : List (String × List Ty)) (_globals : List HGlobal)
    (facts : OptFacts.SubFacts) (f f'' : HFunc) : List String :=
  if kind != "loop_strength_reduce" then [] else
  let F := if sec == "init" then facts.init else facts.runtime
  let fams := LsrP.famsFor F f f''
  let ok := LsrP.checkFunc structs fams f f''
  let why := (LsrP.whyFunc structs fams f f'').getD ""
  let alone := Lsr.checkFunc structs (Lsr.famsFor F f f'') f f''
  [s!"lsr\t{path}\t{place}\t{kind}\t{sec}\t{f.name}\t{ok}\t{why}\t{fams.length}\t{alone}"]

def pruneKinds : List String := ["loop_strength_reduce"]

def pruneSteps (place : Nat) (path : String) (pcs : List Group.PassCheck) (cs : List Group.Step) (h : H.Object) : List String :=
  (pcs.zip cs).zipIdx.flatMap fun ((_, c), i) =>
    match c with
    | .unread _ => []
    | .step ch =>
      let hPass := (Group.before (cs.drop (i + 1)) h)
      let hDropped := ch.dropped.before hPass
      ch.steps.zipIdx.flatMap fun (s, j) =>
        if !pruneKinds.contains s.kind then [] else
        let hStep := Group.subsBefore (ch.steps.drop (j + 1)) hDropped
        let one (sec : String) (obj : H.HSection) (f : H.HFunc) : List String :=
          match obj.module.func? f.name with
          | some f'' => analyse path (place + i) s.kind sec obj.module.structs obj.module.globals s.facts f f''
          | none => [s!"nofn\t{path}\t{place + i}\t{s.kind}\t{sec}\t{f.name}"]
        s.changed.init.flatMap (one "init" hStep.init) ++ s.changed.runtime.flatMap (one "runtime" hStep.runtime)

def linesOf (path text : String) : Except String (List String) := do
  let (_, _, e, m, r, h, _) ← objectsOf text
  let h₀ := m.before (r.before h)
  return pruneSteps plAggregate path Group.aggregatePasses e.aggregateCleanup (e.postValidatePrune.before h₀) ++
    pruneSteps plRaw path Group.rawPasses m.rawMemoryCleanup (r.before h)

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  if root.endsWith ".sidecar.json" then return #[root]
  if root.endsWith ".list" then
    return ((← IO.FS.readFile root).splitOn "\n").filter (· ≠ "") |>.map System.FilePath.mk |>.toArray
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)


def field (l : String) (i : Nat) : String := ((l.splitOn "\t").drop i).headD ""

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut rows : Array (List String) := #[]
    for p in paths do
      let text ← IO.FS.readFile p
      match linesOf p.toString text with
      | .ok ls =>
        for l in ls do
          IO.println l
          rows := rows.push (l.splitOn "\t")
      | .error e => IO.println s!"error\t{p}\t{e.replace "\t" " "}"
    let acc := rows.filter fun r => r.getD 6 "" == "true"
    let sidecars := (rows.map (·.getD 1 "")).toList.eraseDups
    let allOk := sidecars.filter fun sc => (rows.filter fun r => r.getD 1 "" == sc).all fun r => r.getD 6 "" == "true"
    let lost := rows.filter fun r => r.getD 9 "" == "true" && r.getD 6 "" != "true"
    IO.println s!"# {root}: {paths.size} sidecars; {rows.size} loop_strength_reduce function steps; accepted {acc.size}; sidecars with an LSR step {sidecars.length}, with every LSR step accepted {allOk.length}; accepted by Lsr alone {(rows.filter fun r => r.getD 9 "" == "true").size}, by Lsr alone and refused now {lost.size}"
