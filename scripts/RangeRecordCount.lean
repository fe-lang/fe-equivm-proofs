import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Cfg.RangeHint
import Fe.Sonatina.Stage3.Steps.BranchPruneRange
import Fe.Sonatina.Stage3.Steps.RangeRecord

/-!
# `range_branch_simplify` with and without the compiler's range claims (`s3/prune`, `s3/kb3`)

`lake lean scripts/RangeRecordCount.lean -- --run scripts/RangeRecordCount.lean ROOT...`: for each sidecar (`*.sidecar.json`, version 13) under
each `ROOT`, every function step of a `range_branch_simplify` step, with the pair of functions before and after it, is checked by
`BranchPrune.checkFuncR structs globals record f f'` twice: with the compiler's claims of the function read from the step's `facts`
(`RangeRecord.recordsOf`, exactly as `Group.rangePruneAs` passes them) and with no claims (`[]`).  Prints

    fs, path, place, step kind, section, function, accepted with the record, accepted with [], number of recorded blocks, reason, reason with []
    br, path, place, step kind, section, function, block, verdict with the record, verdict with []

(one `br` line per branch the pass made a jump: `decided` (by the claims at the exit of the branch's block), `decided-at-def` (by the claims before the statement that defines the condition, in another block: how `checkFuncR` decides it), or why not: `overlap`, `elsewhere`, `nocond` with the operands of the condition that
have no claim) and, per `ROOT`, the totals: function steps accepted, branches decided and sidecars whose every step is accepted, with the record
and with `[]`, and the steps only one of the two accepts.  A record that costs branches (a recorded claim that `prune` drops must not hide a
derived one) is a defect of `RangeH.candidate`/`deriveHint`, not of the compiler. -/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH

/-- The decision of the claims before the first statement of `f` that defines `cv` (`decidedBy`), whichever block it is in: where `checkFuncR`
    decides a condition (`wfRB`).  `none`: no statement defines `cv`. -/
def decidedAtDef (R : Hint) (f : HFunc) (cv : Nat) : Option (Option Bool) :=
  f.blocks.findSome? fun b => b.body.zipIdx.findSome? fun (s, i) =>
    if s.dsts.any (·.1 == cv) then some (decidedBy (factsTake R b i) s cv) else none

def verdict (record : Hint) (R : Hint) (f : HFunc) (blk : HBlock) (c : Operand) (wantTrue : Bool) : String :=
  match c with
  | .imm _ _ => "imm"
  | .var cv =>
    let F := exitFacts R blk
    match F.cond.find? (·.dst == cv) with
    | some k =>
      match decideCond F k with
      | some b => if b == wantTrue then "decided" else "WRONG"
      | none => "overlap"
    | none =>
      match decidedAtDef R f cv with
      | some (some b) => if b == wantTrue then "decided-at-def" else "WRONG"
      | atDef =>
        match blk.body.zipIdx.find? (fun (s, _) => s.dsts.any (·.1 == cv)) with
        | none => if atDef.isSome then "elsewhere-undecided" else "elsewhere"
        | some (s, i) =>
          let F0 := factsTake R blk i
          let miss := s.inst.args.filterMap fun | .var u => if (F0.opIv (.var u)).isNone then some u else none | _ => none
          let defOf (u : Nat) : String :=
            (f.blocks.findSome? fun b' => b'.body.findSome? fun s' => if s'.dsts.any (·.1 == u) then some s'.inst else none).elim
              (if f.params.any (·.1 == u) then s!"param {repr (f.params.find? (·.1 == u))}" else "phi?") (fun i => (repr i).pretty 200)
          let tag (u : Nat) : String :=
            let inRec := ((record.lookup blk.id).getD []).any (·.1 == u)
            let inR := (R.get blk.id).any (·.1 == u)
            let inBlk := blk.body.any fun s' => s'.dsts.any (·.1 == u)
            s!"rec={inRec},R={inR},inblock={inBlk}"
          s!"nocond:{miss.map fun u => s!"v{u}[{tag u}]={defOf u}"}"

def analyse (path : String) (place : Nat) (kind sec : String) (structs : List (String × List Ty)) (globals : List HGlobal)
    (facts : OptFacts.SubFacts) (f f'' : HFunc) : List String :=
  if kind != "range_branch_simplify" then [] else
  let recs := RangeRecord.recordsOf (if sec == "init" then facts.init else facts.runtime)
  let record := (recs.lookup f.name).getD []
  let R := deriveHint f record
  let R0 := deriveHint f []
  let okRec := BranchPrune.checkFuncR structs globals record f f''
  let ok0 := BranchPrune.checkFuncR structs globals [] f f''
  let why := (BranchPrune.whyFuncR structs globals record f f'').getD ""
  let why0 := (BranchPrune.whyFuncR structs globals [] f f'').getD ""
  let brs := f.blocks.filterMap fun b => match b.term, (f''.block? b.id).map (·.term) with
    | .base (.br c nz z), some (.base (.jump t)) => some (b, c, nz, z, t)
    | _, _ => none
  [s!"fs\t{path}\t{place}\t{kind}\t{sec}\t{f.name}\t{okRec}\t{ok0}\t{record.length}\t{why}\t{why0}"] ++
  brs.map fun (b, c, nz, z, t) =>
    s!"br\t{path}\t{place}\t{kind}\t{sec}\t{f.name}\t{b.id}\t" ++ verdict record R f b c (t == nz && nz != z) ++ "\t" ++ verdict [] R0 f b c (t == nz && nz != z)

def pruneKinds : List String := ["range_branch_simplify"]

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


def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut fs : Array (List String) := #[]
    let mut br : Array (List String) := #[]
    for p in paths do
      let text ← IO.FS.readFile p
      match linesOf p.toString text with
      | .ok ls =>
        for l in ls do
          IO.println l
          let r := l.splitOn "\t"
          if r.getD 0 "" == "fs" then fs := fs.push r
          else if r.getD 0 "" == "br" then br := br.push r
      | .error e => IO.println s!"error\t{p}\t{e.replace "\t" " "}"
    let acc (col : Nat) := fs.filter fun r => r.getD col "" == "true"
    let dec (col : Nat) := br.filter fun r => (r.getD col "").startsWith "decided"
    let decDef (col : Nat) := br.filter fun r => r.getD col "" == "decided-at-def"
    let sidecars := (fs.map (·.getD 1 "")).toList.eraseDups
    let allOk (col : Nat) := sidecars.filter fun sc => (fs.filter fun r => r.getD 1 "" == sc).all fun r => r.getD col "" == "true"
    let onlyRec := fs.filter fun r => r.getD 6 "" == "true" && r.getD 7 "" != "true"
    let onlyNil := fs.filter fun r => r.getD 7 "" == "true" && r.getD 6 "" != "true"
    IO.println s!"# {root}: {paths.size} sidecars; {fs.size} range_branch_simplify function steps in {sidecars.length} sidecars, {br.size} decided branches; steps accepted with the record {(acc 6).size}, with [] {(acc 7).size} (only with the record {onlyRec.size}, only with []: {onlyNil.size}); branches decided with the record {(dec 7).size}, with [] {(dec 8).size} (decided at the defining statement in another block: {(decDef 7).size}, {(decDef 8).size}); sidecars with every step accepted: with the record {(allOk 6).length}, with [] {(allOk 7).length}"
