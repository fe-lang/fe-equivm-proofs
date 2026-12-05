import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Stage3.Steps.TrivPhi

/-!
# One function step as a Lean term (`s3/cfgphi`)

`lake lean scripts/StepKernelGen.lean -- --run scripts/StepKernelGen.lean SIDECAR FUNCTION PLACE STEP KIND`: the struct types and the constant
globals of the runtime section, the function before the step number `STEP` (from 0) of kind `KIND` of the pass at `PLACE` and after it, as
`repr` prints them: what `Stage3/Steps/TrivPhiKernel.lean` and `ScalarCanonKernel.lean` are made of.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.H Fe.Sonatina.Cfg

def steps (name kind : String) (place step : Nat) (pcs : List Group.PassCheck) (cs : List Group.Step) (h : H.Object) (base : Nat) :
    List String :=
  (pcs.zip cs).zipIdx.flatMap fun ((_, c), i) =>
    match c with
    | .unread _ => []
    | .step ch =>
      let hDropped := ch.dropped.before (Group.before (cs.drop (i + 1)) h)
      ch.steps.zipIdx.flatMap fun (s, j) =>
        if s.kind != kind || base + i != place || j != step then [] else
        let hStep := Group.subsBefore (ch.steps.drop (j + 1)) hDropped
        s.changed.runtime.flatMap fun f =>
          match hStep.runtime.module.func? f.name with
          | some f'' =>
            if f.name != name then [] else
            [s!"def structs : List (String × List Ty) :=\n{repr hStep.runtime.module.structs}",
             s!"def globals : List HGlobal :=\n{repr hStep.runtime.module.globals}",
             s!"def pre : HFunc :=\n{repr f}", s!"def post : HFunc :=\n{repr f''}"]
          | none => []

def main (args : List String) : IO Unit := do
  match args with
  | [path, name, place, step, kind] =>
    let text ← IO.FS.readFile path
    match objectsOf text with
    | .error e => IO.println s!"error {e}"
    | .ok (_, _, e, m, r, h, _) =>
      let h₀ := m.before (r.before h)
      let (place, step) := (place.toNat!, step.toNat!)
      for l in steps name kind place step Group.aggregatePasses e.aggregateCleanup (e.postValidatePrune.before h₀) plAggregate ++
          steps name kind place step Group.rawPasses m.rawMemoryCleanup (r.before h) plRaw do
        IO.println l
  | _ => IO.println "usage: SIDECAR FUNCTION PLACE STEP KIND"
