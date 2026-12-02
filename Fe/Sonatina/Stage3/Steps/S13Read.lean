import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.Pre

/-!
# Reading the record of the passes before the last edge split (sidecar version 8)

Version 8 of the sidecar has, in each section's lowering, a second record of machine steps,
`pre_machine_steps`, in the shape of `machine_steps` (`Steps.MachineSteps`, read by
`Parse.parseMachineSteps`) but about the IR before the section's `source_ir`: `lowered` is every
function of the section as it was before `fold_fresh`, and five passes, in this order,
`fold_fresh`, `keccak_words`, `promote_mallocs`, `unit_erasure` and `edge_split` (the split of
critical edges that makes `source_ir`: S13), each with at most one step of its own kind, which
lists, as `source_ir` has them, the functions that pass changed.  The function texts are in the
handover dialect, which `Parse.parseFuncSnap` (the machine IR's reader) does not read, so each is
read with `H.Parse.parseSnapshot`: the one function of its text, and no declaration of any other
kind.

`S13.PreSteps`: the functions as they were (`lowered`) and, per pass, the functions its step lists.
`S13.PreSteps.before S'`: from the section `S'` after the five passes, the functions each pass
changed as they stood before it, and the section before the last, the edge split, built from `S'` by
replacing the functions the split changed with their versions before it.  The reader checks that the
record is of the section it goes with: it follows each function through the passes, from its
`lowered` text (a function a pass lists has such a text, and the version before the pass is the
output of the nearest earlier pass that lists it), and what the last pass that changed it left, or
its `lowered` text if none did, must be `S'`'s function of its name; the functions of `lowered` are
those of `S'`.  Nothing here is proved: `S13.check` and `Pre.check` are what make the objects steps.

`S13.objectsOf text`: the record of the four early passes (`Pre.Rec`: for each pass and section the
functions it changed, as they were), the handover object `h` before the last edge split, and the
handover object `h'` of a sidecar `text`; `h` and `h'` are, section by section, `S13.check`'s
arguments, and `Pre.Rec.before r h` is the object before `fold_fresh`.  Only the one object `h'`
and the small lists are read into terms, so a pass that changed nothing costs nothing (`Pre.lean`).
The struct types, symbols, entries, fixed memory limits and globals are `source_ir`'s: a function
snapshot's text declares none, and no target, enum or object either.  The record is read strictly:
its `profile` is one the compiler writes (`Parse.profiles`), no function is named twice in it, in
a step or in the section's `source_ir`, and (`H.Parse.objectOfSidecar`) no section is named twice
in the sidecar, which has, as its sections and their lowerings, exactly the keys the writer
writes for its version.
-/

namespace Fe.Sonatina.Stage3.Place.S13

open Lean Fe.Sonatina Fe.Sonatina.Parse Fe.Sonatina.Steps Fe.Sonatina.H

/-- A function snapshot of the record, in `lowered` or in the step of pass `what`: the one function
    of its text, which declares nothing else (`H.Parse.parseSnapshot`), and, as `parseFuncSnap`
    checks, as many instruction ids as lines in each block.  An error says which function.
    Instruction ids and the `FuncRef` are not read otherwise: S13's check does not use them. -/
def parseSnap (what : String) (j : Json) : P HFunc := do
  Schemas.exactKeys "snapshot" ["func", "func_ref", "text", "insts"] j
  let name ← j.getObjValAs? String "func"
  (do
    let m ← H.Parse.parseSnapshot (← j.getObjValAs? String "text")
    let [f] := m.funcs | throw s!"snapshot of {name}: not one function"
    unless f.name == name do throw s!"snapshot of {name} holds {f.name}"
    let insts ← j.getObjValAs? (List (List Nat)) "insts"
    unless insts.length == f.blocks.length &&
        (insts.zip f.blocks).all (fun (ids, b) => ids.length == b.phis.length + b.body.length + 1) do
      throw s!"snapshot of {name}: instruction ids do not match its lines"
    discard <| j.getObjValAs? Nat "func_ref"
    return f).mapError (s!"{what}, function {name}: " ++ ·)

/-- The passes a section's record has, in the order the compiler runs them. -/
def preKinds : List String :=
  ["fold_fresh", "keccak_words", "promote_mallocs", "unit_erasure", "edge_split"]

/-- A section's record of the passes before the split: every function as it was before the first
    pass, and the functions each pass of `preKinds` changed, as it left them. -/
structure PreSteps where
  lowered : List HFunc
  changed : List (List HFunc)
  deriving Repr

/-- One pass of the record, which must be the pass `kind`: no `func_behavior`, at most one step, of
    the same kind, whose function steps have no facts, and no function twice in it.  The functions
    it lists, as it leaves them. -/
def parsePrePass (kind : String) (pass : Json) : P (List HFunc) := do
  Schemas.exactKeys "pass" ["kind", "func_behavior", "steps"] pass
  let k ← pass.getObjValAs? String "kind"
  unless k == kind do throw s!"pre_machine_steps: the pass {k} stands where {kind} belongs"
  unless (← pass.getObjVal? "func_behavior") matches .null do
    throw s!"pre_machine_steps: the pass {kind} has func_behavior"
  let changed ← match (← pass.getObjValAs? (Array Json) "steps").toList with
    | [] => pure []
    | [st] =>
      Schemas.exactKeys "step" ["kind", "funcs"] st
      let sk ← st.getObjValAs? String "kind"
      unless sk == kind do throw s!"pre_machine_steps: the step of the pass {kind} is {sk}"
      (← st.getObjValAs? (Array Json) "funcs").toList.mapM fun fs => do
        Schemas.exactKeys "function step" ["out", "facts"] fs
        unless (← parseFacts (← fs.getObjVal? "facts")).isEmpty do
          throw s!"pre_machine_steps: a function step of {kind} has facts"
        parseSnap s!"pass {kind}" (← fs.getObjVal? "out")
    | _ => throw s!"pre_machine_steps: the pass {kind} has more than one step"
  distinctNames s!"{kind} step" (changed.map (·.name))
  return changed

/-- A section's record, as sidecar version 8 writes it (`pre_machine_steps`): a `profile` of
    `profiles`, the functions as they were (`lowered`, each once) and exactly the five passes of
    `preKinds` in this order, each as `parsePrePass` reads it. -/
def parsePreSteps (j : Json) : P PreSteps := do
  Schemas.exactKeys "pre_machine_steps" ["profile", "lowered", "passes"] j
  discard <| parseProfile "pre_machine_steps" j
  let lowered ← (← j.getObjValAs? (Array Json) "lowered").toList.mapM (parseSnap "lowered")
  distinctNames "lowered" (lowered.map (·.name))
  let passes := (← j.getObjValAs? (Array Json) "passes").toList
  unless passes.length == preKinds.length do
    throw s!"pre_machine_steps: {passes.length} passes, not {preKinds.length}"
  return { lowered, changed := ← (preKinds.zip passes).mapM fun (kind, pass) => parsePrePass kind pass }

/-- The functions each pass changed, as they stood before it, and the section before the last pass,
    from the section `S'` after the five.  Each function is followed through the passes from its
    `lowered` text; an error if the record is not of `S'`: a function a pass lists with no `lowered`
    text, one whose last version (the output of the last pass that lists it, else its `lowered`
    text) is not `S'`'s function of its name, a function of `S'` not in `lowered`, or `S'` has two
    functions of one name (`func?` finds the first, `update` replaces by name). -/
def PreSteps.before (p : PreSteps) (S' : HSection) : P (List (List HFunc) × HSection) := do
  distinctNames "the section's source_ir" (S'.module.funcs.map (·.name))
  unless p.changed.length == preKinds.length do
    throw s!"the record has {p.changed.length} passes, not {preKinds.length}"
  let mut cur : List (HFunc × Option String) := p.lowered.map (·, none)
  let mut before : List (List HFunc) := []
  for (kind, outs) in preKinds.zip p.changed do
    let ins ← outs.mapM fun f' => match cur.find? (·.1.name == f'.name) with
      | some (f, _) => pure f
      | none => throw s!"{f'.name}: a function of the pass {kind} with no `lowered` text"
    before := before ++ [ins]
    cur :=cur.map fun (g, last) => match outs.find? (·.name == g.name) with
      | some f' => (f', some kind)
      | none => (g, last)
  for (f, last) in cur do
    unless S'.module.func? f.name == some f do
      throw (match last with
        | some kind => s!"{f.name}: the output of the pass {kind}, the last to change it, is not the section's function"
        | none => s!"{f.name}: an unchanged function differs from the section's")
  unless S'.module.funcs.all fun f => p.lowered.any (·.name == f.name) do
    throw "a function of the section is not in the record's `lowered`"
  return (before, S'.update (before.getD 4 []))

/-- The record of the passes before the last edge split, the handover object `h` before it, and the
    handover object `h'` of a sidecar of version 8 (`H.Parse.objectOfSidecar`), as `(r, h, h')`:
    `h` is `h'` with, in each section, the functions the split changed as they were
    (`PreSteps.before`), and `r` has the other four passes' functions as they were. -/
def objectsOf (text : String) : P (Pre.Rec × H.Object × H.Object) := do
  let json ← Json.parse text
  let version ← json.getObjValAs? Nat "version"
  unless version == 8 do
    throw s!"sidecar version {version}: no record of the five passes before the edge split"
  let h' ← H.Parse.objectOfSidecar text
  let sections ← json.getObjValAs? (Array Json) "sections"
  let before (name : String) (S' : HSection) : P (List (List HFunc) × HSection) := do
    let some s := sections.find? (·.getObjValAs? String "name" == .ok name)
      | throw s!"no compiled section {name}"
    let pre ← parsePreSteps (← (← s.getObjVal? "lowering").getObjVal? "pre_machine_steps")
    (pre.before S').mapError (s!"{name}: " ++ ·)
  let (insInit, init) ← before "init" h'.init
  let (insRuntime, runtime) ← before "runtime" h'.runtime
  let pass (i : Nat) : Pre.Changed := ⟨insInit.getD i [], insRuntime.getD i []⟩
  return ({ foldFresh := pass 0, keccakWords := pass 1, promoteMallocs := pass 2,
            unitErasure := pass 3 }, ⟨init, runtime⟩, h')

end Fe.Sonatina.Stage3.Place.S13
