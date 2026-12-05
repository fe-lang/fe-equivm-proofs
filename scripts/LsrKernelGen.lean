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
# One `loop_strength_reduce` function step as a Lean term (`s3/loops`)

`lake lean scripts/LsrKernelGen.lean -- --run scripts/LsrKernelGen.lean SIDECAR FUNCTION`: the struct types of the section, the compiler's
recurrences of the function (`Lsr.famsFor`), the function before the `loop_strength_reduce` step and after it, as `repr` prints them: what
`Stage3/Steps/LsrKernel.lean` is made of.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH

def analyse (name : String) (sec : String) (kind : String) (structs : List (String × List Ty))
    (facts : OptFacts.SubFacts) (f f'' : HFunc) : List String :=
  if kind != "loop_strength_reduce" || f.name != name || sec != "runtime" then [] else
  let fams := LsrP.famsFor (if sec == "init" then facts.init else facts.runtime) f f''
  [s!"def structs : List (String × List Ty) :=\n{repr structs}", s!"def fams : List Fam :=\n{repr fams}",
   s!"def pre : HFunc :=\n{repr f}", s!"def post : HFunc :=\n{repr f''}"]

def pruneKinds : List String := ["loop_strength_reduce"]

def pruneSteps (name : String) (place : Nat) (path : String) (pcs : List Group.PassCheck) (cs : List Group.Step) (h : H.Object) : List String :=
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
          | some f'' => analyse name sec s.kind obj.module.structs s.facts f f''
          | none => [s!"nofn\t{path}\t{place + i}\t{s.kind}\t{sec}\t{f.name}"]
        s.changed.init.flatMap (one "init" hStep.init) ++ s.changed.runtime.flatMap (one "runtime" hStep.runtime)

def linesOf (name path text : String) : Except String (List String) := do
  let (_, _, e, m, r, h, _) ← objectsOf text
  let h₀ := m.before (r.before h)
  return pruneSteps name plAggregate path Group.aggregatePasses e.aggregateCleanup (e.postValidatePrune.before h₀) ++
    pruneSteps name plRaw path Group.rawPasses m.rawMemoryCleanup (r.before h)

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  if root.endsWith ".sidecar.json" then return #[root]
  if root.endsWith ".list" then
    return ((← IO.FS.readFile root).splitOn "\n").filter (· ≠ "") |>.map System.FilePath.mk |>.toArray
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)


def field (l : String) (i : Nat) : String := ((l.splitOn "\t").drop i).headD ""

def main (args : List String) : IO Unit := do
  match args with
  | [path, name] =>
    let text ← IO.FS.readFile path
    match linesOf name path text with
    | .ok ls => for l in ls do IO.println l
    | .error e => IO.println s!"error {e}"
  | _ => IO.println "usage: SIDECAR FUNCTION"
