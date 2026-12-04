import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Stage3.Steps.SigOpt

/-!
# The signature passes of `aggregate_cleanup` by plan and by verdict (`s3/sigopt`)

`lake lean scripts/SigOptCensus.lean -- --run scripts/SigOptCensus.lean ROOT…`: for each sidecar (version 12) under each `ROOT`, each
step of kind `uniform_const_arg`, `dead_arg_elim`, `dead_ret_elim` or `forwarded_ret_elim`, in each section it lists functions in:
the plans `SigOpt.inferPlans` reads off the functions before and after, what each plan does, and the verdict of `SigOpt.checkFunc`.
Tab-separated lines: `step` (one per step and section), `fn` (one per listed function), `call` (one per call of a planned function).
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13
open Fe.Sonatina.Stage3.Place.SigOpt

def kinds : List String := ["uniform_const_arg", "dead_arg_elim", "dead_ret_elim", "forwarded_ret_elim"]

def paramKind : PParam → String
  | .keep => "keep"
  | .drop => "drop"
  | .const _ => "const"
  | .fix _ => "fix"

def laneKind : PLane → String
  | .keep => "keep"
  | .drop => "drop"
  | .fwd _ => "fwd"

def count (p : α → Bool) (xs : List α) : Nat := (xs.filter p).length

def stepLine (sidecar : String) (place : Nat) (pass kind sec : String) (S' : HSection) (pre : List HFunc) : List String :=
  let P := inferPlans S' pre
  let I := (S'.update pre).module
  let ok := secCheck P S' pre
  let nconst := (P.map fun (_, p) => count (fun q : PParam => paramKind q == "const" || paramKind q == "fix") p.params).sum
  let ndrop := (P.map fun (_, p) => count (fun q : PParam => paramKind q == "drop") p.params).sum
  let nldrop := (P.map fun (_, p) => count (fun q : PLane => laneKind q == "drop") p.lanes).sum
  let nfwd := (P.map fun (_, p) => count (fun q : PLane => laneKind q == "fwd") p.lanes).sum
  let whys := pre.filterMap fun f => match S'.module.func? f.name with
    | some f' => (whyFunc P f f').map fun r => s!"{f.name}: {r}"
    | none => some s!"{f.name}: not in the output"
  -- unlisted functions that call a planned one, or have a plan
  let unlisted := S'.module.funcs.filter fun g => !(pre.any (·.name == g.name)) && !(checkFunc P g g)
  let entryPlanned := (P.lookup S'.entry).isSome
  let hpreBad := pre.filter fun f => !(hPre f)
  let head := s!"step\t{sidecar}\t{place}\t{pass}\t{kind}\t{sec}\t{pre.length}\t{P.length}\t{ok}\t{ndrop}\t{nconst}\t{nldrop}\t{nfwd}\t{unlisted.length}\t{entryPlanned}\t{hpreBad.length}\t{I.funcs.length}"
  let fns := pre.map fun f => match S'.module.func? f.name with
    | some f' =>
      let p := P.lookup f.name
      let desc := match p with
        | some p => s!"params {p.params.map paramKind} lanes {p.lanes.map laneKind}"
        | none => "unplanned"
      s!"fn\t{sidecar}\t{place}\t{kind}\t{sec}\t{f.name}\t{checkFunc P f f'}\t{(whyFunc P f f').getD ""}\t{desc}"
    | none => s!"fn\t{sidecar}\t{place}\t{kind}\t{sec}\t{f.name}\tfalse\tnot in the output\t"
  -- calls of planned functions: what the dropped arguments are, where the callee is
  let calls := (I.funcs.flatMap fun f => f.blocks.flatMap fun b => b.body.flatMap fun s => match callOf s with
    | some (g, as) => match P.lookup g with
      | some p =>
        let dropped := (as.zip p.params).filterMap fun (a, pp) => match pp with
          | .drop => some (match a with | .var _ => "var" | .imm .. => "imm")
          | _ => none
        let fw := (p.lanes.filterMap fun l => match l with
          | .fwd i => some (match as[i]? with | some (.var _) => "var" | some (.imm ..) => "imm" | none => "none")
          | _ => none)
        [s!"call\t{sidecar}\t{place}\t{kind}\t{sec}\t{f.name}\t{g}\t{dropped}\t{fw}\t{isRec f g}"]
      | none => []
    | none => [])
  head :: fns ++ calls ++ (whys.take 3).map fun w => s!"why\t{sidecar}\t{place}\t{kind}\t{sec}\t{w}"
where
  isRec (f : HFunc) (g : String) : Bool := f.name == g

def rowsOf (sidecar : String) (place : Nat) (pcs : List Group.PassCheck) (cs : List Group.Step) (h : H.Object) : List String :=
  (pcs.zip cs).zipIdx.flatMap fun ((pc, c), i) =>
    match c with
    | .unread _ => []
    | .step ch =>
      let hPass := Group.before (cs.drop (i + 1)) h
      let hDropped := ch.dropped.before hPass
      ch.steps.zipIdx.flatMap fun (s, j) =>
        if !(kinds.contains s.kind) then [] else
        let hStep := Group.subsBefore (ch.steps.drop (j + 1)) hDropped
        (if s.changed.init.isEmpty then [] else stepLine sidecar (place + i) pc.name s.kind "init" hStep.init s.changed.init) ++
        (if s.changed.runtime.isEmpty then [] else stepLine sidecar (place + i) pc.name s.kind "runtime" hStep.runtime s.changed.runtime)

def rowsOfText (sidecar text : String) : Except String (List String) := do
  let (f, d, e, m, r, h, _) ← objectsOf text
  let h₀ := m.before (r.before h)
  let h₁ := e.before h₀
  let h₂ := d.before h₁
  let h7 := f.objLower.apply Early.Head.DChanged.before h₂
  let h5 := f.objAbiElide.apply Pre.Changed.before (f.objLoadStore.apply Pre.Changed.before h7)
  let h1 := f.constData.apply Early.Head.DChanged.before (f.objectCombine.apply Pre.Changed.before
    (f.objOutParam.apply Pre.Changed.before (f.objByvalAbi.apply Pre.Changed.before h5)))
  return rowsOf sidecar 0 Group.constrefPasses f.constref h1 ++
    rowsOf sidecar plAggregate Group.aggregatePasses e.aggregateCleanup (e.postValidatePrune.before h₀) ++
    rowsOf sidecar plRaw Group.rawPasses m.rawMemoryCleanup (r.before h)

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def main (roots : List String) : IO Unit := do
  for root in roots do
    for p in (← sidecarsUnder root) do
      match rowsOfText p.toString (← IO.FS.readFile p) with
      | .error e => IO.println s!"error\t{p}\t{e.replace "\t" " "}"
      | .ok rows => for l in rows do IO.println l
