import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Cfg.RangeHint
import Fe.Sonatina.Stage3.Steps.KbAlias
import Fe.Sonatina.Stage3.Steps.RangeRecord

/-!
# `known_bits_simplify` with and without the compiler's range claims (`s3/prune`, `s3/kb3`)

`lake lean scripts/KbRecordCount.lean -- --run scripts/KbRecordCount.lean ROOT...`: for each sidecar (`*.sidecar.json`, version 13) under each
`ROOT`, every function step of a `known_bits_simplify` step, with the pair of functions before and after it, is checked by
`KbAlias.checkFunc (sec == "init") structs globals record f f'` twice: with the compiler's claims of the function read from the step's `facts`
(`RangeRecord.recordsOf`: the `ranges.entry` intervals, the seed of `RangeH.deriveHint`), and with no claims (`[]`).  Prints one line per
function step

    kb, path, place, step kind, section, function, accepted with the record, accepted with [], number of recorded blocks

and, per `ROOT`, the totals (`#` line): the function steps, the ones accepted with the record and with `[]`, the steps only one of the two
accepts, the sidecars with `known_bits_simplify` steps and the sidecars whose every such step is accepted, for each.  The two numbers say what
the record is worth to the checker: a record that costs steps (a recorded claim that `prune` drops must not hide the derived one) is a
defect of `RangeH.candidate`, not of the compiler.  Corpus v21 at `chain` `f5b1734`: 686 function steps in 304 sidecars, 523 accepted with `[]` and
238 sidecars; 531 and 241 with the record (before the seed of `candidate`: 506 and 221).
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH

def analyse (path : String) (place : Nat) (kind sec : String) (structs : List (String × List Ty)) (globals : List HGlobal)
    (facts : OptFacts.SubFacts) (f f'' : HFunc) : List String :=
  if kind != "known_bits_simplify" then [] else
  let recs := RangeRecord.recordsOf (if sec == "init" then facts.init else facts.runtime)
  let record := (recs.lookup f.name).getD []
  let okRec := KbAlias.checkFunc (sec == "init") structs globals record f f''
  let ok0 := KbAlias.checkFunc (sec == "init") structs globals [] f f''
  [s!"kb\t{path}\t{place}\t{kind}\t{sec}\t{f.name}\t{okRec}\t{ok0}\t{record.length}"]

def pruneKinds : List String := ["known_bits_simplify"]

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
    let acc (col : Nat) := rows.filter fun r => r.getD col "" == "true"
    let sidecars := (rows.map (·.getD 1 "")).toList.eraseDups
    let allOk (col : Nat) := sidecars.filter fun sc => (rows.filter fun r => r.getD 1 "" == sc).all fun r => r.getD col "" == "true"
    let onlyRec := rows.filter fun r => r.getD 6 "" == "true" && r.getD 7 "" != "true"
    let onlyNil := rows.filter fun r => r.getD 7 "" == "true" && r.getD 6 "" != "true"
    IO.println s!"# {root}: {paths.size} sidecars; {rows.size} known_bits_simplify function steps in {sidecars.length} sidecars; accepted with the record {(acc 6).size}, with [] {(acc 7).size} (only with the record {onlyRec.size}, only with []: {onlyNil.size}); sidecars with every step accepted: with the record {(allOk 6).length}, with [] {(allOk 7).length}"
