import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem

/-!
# Why the passes of the three groups refuse a record

`lake lean scripts/GroupWhy.lean -- --run scripts/GroupWhy.lean [--standin] SIDECAR…`: for each sidecar (version 12), tab separated:

- `pass`, sidecar, place, pass, section, reason: every pass of the constref group, the aggregate cleanup and the raw memory
  cleanup that its checkers refuse, each on its own (not only the first one a record is refused at, as `scripts/PassTable.lean`'s
  lines have it), with the reason `<step kind>: <function>: ...` of its first refused step;
- `step`, sidecar, place, pass, step kind, section, function, reason: every function a step lists whose checker of the step kind
  refuses it alone, given the object after the step (as `scripts/PassTable.lean`'s `fn` lines have it), with the reason.

`--standin` reads a word terminal as `scripts/PassTable.lean` does.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

def standIn (text : String) : String :=
  let one (marker repl : String) (t : String) : String :=
    match t.splitOn marker with
    | [] => t
    | first :: rest =>
      first ++ String.join (rest.map fun piece =>
        let op := piece.takeWhile (· != ';')
        s!"{repl} {op} {op}{piece.drop op.length}")
  one "evm_revert_bare_word " "evm_revert" (one "evm_return_word " "evm_return" text)

/-- The reason each function a step of a pass of a group lists is refused alone: the place and name of the pass, the step kind, the
    section, the function and the reason (`PassTable.functionSteps`, with the diagnostic). -/
def refusedSteps (place : Nat) (pcs : List Group.PassCheck) (cs : List Group.Step) (h : H.Object) :
    List (Nat × String × String × String × String × String) :=
  (pcs.zip cs).zipIdx.flatMap fun ((pc, c), i) =>
    match c with
    | .unread _ => []
    | .step ch =>
      let hDropped := ch.dropped.before (Group.before (cs.drop (i + 1)) h)
      ch.steps.zipIdx.flatMap fun (s, j) =>
        let hStep := Group.subsBefore (ch.steps.drop (j + 1)) hDropped
        let one (c : Pre.Changed) (f : H.HFunc) : List (Nat × String × String × String × String × String) :=
          match pc.why hStep (.step ⟨[⟨s.kind, c⟩], ⟨[], []⟩⟩) with
          | some (_, sec, r) => [(place + i, pc.name, s.kind, sec, f.name, r.replace "\t" " ")]
          | none => []
        s.changed.init.flatMap (fun f => one ⟨[f], []⟩ f) ++ s.changed.runtime.flatMap fun f => one ⟨[], [f]⟩ f

def main (args : List String) : IO Unit := do
  let (stand, paths) := match args with
    | "--standin" :: rest => (true, rest)
    | rest => (false, rest)
  for p in paths do
    let text ← IO.FS.readFile p
    match objectsOf (if stand then standIn text else text) with
    | .error e => IO.println s!"error\t{p}\t{e}"
    | .ok (f, d, e, m, r, h, _) =>
      let h₀ := m.before (r.before h)
      let h₁ := e.before h₀
      let h₂ := d.before h₁
      let h7 := f.objLower.apply Early.Head.DChanged.before h₂
      let h5 := f.objAbiElide.apply Pre.Changed.before (f.objLoadStore.apply Pre.Changed.before h7)
      let h1 := f.constData.apply Early.Head.DChanged.before (f.objectCombine.apply Pre.Changed.before
        (f.objOutParam.apply Pre.Changed.before (f.objByvalAbi.apply Pre.Changed.before h5)))
      let show' (base : Nat) (vs : List (Option (String × String × String))) : IO Unit :=
        for (v, i) in vs.zipIdx do
          if let some (n, sec, why) := v then IO.println s!"pass\t{p}\t{base + i}\t{n}\t{sec}\t{why.replace "\t" " "}"
      let steps (l : List (Nat × String × String × String × String × String)) : IO Unit :=
        for (i, n, k, sec, fn, r) in l do IO.println s!"step\t{p}\t{i}\t{n}\t{k}\t{sec}\t{fn}\t{r}"
      show' 0 (Group.verdicts Group.constrefPasses f.constref h1)
      show' plAggregate (Group.verdicts Group.aggregatePasses e.aggregateCleanup (e.postValidatePrune.before h₀))
      show' plRaw (Group.verdicts Group.rawPasses m.rawMemoryCleanup (r.before h))
      steps (refusedSteps 0 Group.constrefPasses f.constref h1)
      steps (refusedSteps plAggregate Group.aggregatePasses e.aggregateCleanup (e.postValidatePrune.before h₀))
      steps (refusedSteps plRaw Group.rawPasses m.rawMemoryCleanup (r.before h))
