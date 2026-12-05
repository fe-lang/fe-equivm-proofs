import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Stage3.Steps.LoadStore

/-!
# One `load_store` function step as a Lean term (`s3/loops`)

`lake lean scripts/LsKernelGen.lean -- --run scripts/LsKernelGen.lean SIDECAR FUNCTION PLACE`: the struct types of the section, the globals,
the function before the `load_store` step at place `PLACE` and after it, as `repr` prints them: what `Stage3/Steps/LsKernel.lean` is made of.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.H Fe.Sonatina.Cfg

def analyse (name : String) (sec : String) (kind : String) (structs : List (String × List Ty)) (globals : List HGlobal)
    (f f' : HFunc) : List String :=
  if kind != "load_store" || f.name != name || sec != "runtime" then [] else
  [s!"def structs : List (String × List Ty) :=\n{repr structs}", s!"def globals : List HGlobal :=\n{repr globals}",
   s!"def pre : HFunc :=\n{repr f}", s!"def post : HFunc :=\n{repr f'}"]

def steps (name : String) (target place : Nat) (path : String) (pcs : List Group.PassCheck) (cs : List Group.Step) (h : H.Object) :
    List String :=
  (pcs.zip cs).zipIdx.flatMap fun ((_, c), i) =>
    match c with
    | .unread _ => []
    | .step ch =>
      let hPass := (Group.before (cs.drop (i + 1)) h)
      let hDropped := ch.dropped.before hPass
      ch.steps.zipIdx.flatMap fun (s, j) =>
        let hStep := Group.subsBefore (ch.steps.drop (j + 1)) hDropped
        let one (sec : String) (obj : H.HSection) (f : H.HFunc) : List String :=
          match obj.module.func? f.name with
          | some f' => analyse name sec s.kind obj.module.structs obj.module.globals f f'
          | none => [s!"nofn\t{path}\t{place + i}\t{s.kind}\t{sec}\t{f.name}"]
        if place + i != target then []
        else s.changed.init.flatMap (one "init" hStep.init) ++ s.changed.runtime.flatMap (one "runtime" hStep.runtime)

def linesOf (name path text : String) (target : Nat) : Except String (List String) := do
  let (_, _, e, m, r, h, _) ← objectsOf text
  let h₀ := m.before (r.before h)
  return steps name target plAggregate path Group.aggregatePasses e.aggregateCleanup (e.postValidatePrune.before h₀) ++
    steps name target plRaw path Group.rawPasses m.rawMemoryCleanup (r.before h)

def main (args : List String) : IO Unit := do
  match args with
  | [path, name, place] =>
    let text ← IO.FS.readFile path
    match linesOf name path text place.toNat! with
    | .ok ls => for l in ls do IO.println l
    | .error e => IO.println s!"error {e}"
  | _ => IO.println "usage: SIDECAR FUNCTION PLACE"
