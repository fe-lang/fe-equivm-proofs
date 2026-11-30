import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.Syntax

/-!
# Reading the record of the last edge split (sidecar version 7)

Version 7 of the sidecar has, in each section's lowering, a second record of machine steps,
`pre_machine_steps`, in the shape of `machine_steps` (`Steps.MachineSteps`, read by
`Parse.parseMachineSteps`) but about the IR before the split of critical edges that makes the
section's `source_ir` (S13): `lowered` is every function of the section as it was before the
split, one pass `edge_split` has at most one step `edge_split`, and the step lists, as `source_ir`
has them, the functions the split changed.  The function texts are in the handover dialect, which
`Parse.parseFuncSnap` (the machine IR's reader) does not read, so each is read with
`H.Parse.parseModule`: the one function of its text.

`S13.PreSteps`: the functions as they were (`lowered`) and the names of those the split changed.
`S13.PreSteps.before S'`: the section before the split, built from the section `S'` after it by
replacing each changed function with its `lowered` text.  The reader checks that the record is of
the section it goes with (each changed function's output is `S'`'s function of its name; the
functions of `lowered` are those of `S'`, and the unchanged ones are equal), but nothing here is
proved: `S13.check` is what makes `before S'` a step to `S'`.

`S13.objectBefore text`: the handover object of a sidecar `text` and the object before the last
edge split, both read from the sidecar.  The struct types, symbols, entries and fixed memory
limits are `source_ir`'s: a function snapshot's text may declare none of its own, or the section's.
The record is read strictly: its `profile` is one the compiler writes (`profiles`), no function is
named twice in it, in the section's `source_ir` or among the sidecar's sections.
-/

namespace Fe.Sonatina.Stage3.Place.S13

open Lean Fe.Sonatina Fe.Sonatina.Parse Fe.Sonatina.Steps Fe.Sonatina.H

/-- The names of the compiler's late cleanup profile (Sonatina's `LateCleanupProfile`: `off` at
    `-O0`, `speed` at `-O1` and `-O2`, `size` at `-Os`), which a record's `profile` is.
    `Parse.parseMachineSteps` keeps any string. -/
def profiles : List String := ["off", "size", "speed"]

/-- A function snapshot of the record, in the section `S'`: the one function of its text, and, as
    `parseFuncSnap` checks, as many instruction ids as lines in each block.  The text declares no
    struct types and no fixed memory limit, or those of `S'` (`source_ir`'s): the parser reads
    them and `S13` uses `S'`'s.  Instruction ids and the `FuncRef` are not read otherwise: S13's
    check does not use them. -/
def parseSnap (S' : HSection) (j : Json) : P HFunc := do
  Schemas.exactKeys "snapshot" ["func", "func_ref", "text", "insts"] j
  let name ← j.getObjValAs? String "func"
  let m ← H.Parse.parseModule (← j.getObjValAs? String "text")
  let [f] := m.funcs | throw s!"snapshot of {name}: not one function"
  unless f.name == name do throw s!"snapshot of {name} holds {f.name}"
  unless m.structs.isEmpty || m.structs == S'.module.structs do
    throw s!"snapshot of {name}: its struct types are not the section's"
  unless m.fixedLimit.isNone || m.fixedLimit == S'.module.fixedLimit do
    throw s!"snapshot of {name}: its fixed memory limit is not the section's"
  let insts ← j.getObjValAs? (List (List Nat)) "insts"
  unless insts.length == f.blocks.length &&
      (insts.zip f.blocks).all (fun (ids, b) => ids.length == b.phis.length + b.body.length + 1) do
    throw s!"snapshot of {name}: instruction ids do not match its lines"
  discard <| j.getObjValAs? Nat "func_ref"
  return f

/-- The record of the split before a section's `source_ir`: every function as it was, and the
    functions the split changed, as it left them. -/
structure PreSteps where
  lowered : List HFunc
  changed : List HFunc
  deriving Repr

/-- The record of the section `S'`, as sidecar version 7 writes it (`pre_machine_steps`): a
    `profile` of `profiles`, one pass `edge_split` with no `func_behavior` and at most one step
    `edge_split`, whose function steps have no facts. -/
def parsePreSteps (S' : HSection) (j : Json) : P PreSteps := do
  Schemas.exactKeys "pre_machine_steps" ["profile", "lowered", "passes"] j
  let profile ← j.getObjValAs? String "profile"
  unless profiles.contains profile do throw s!"pre_machine_steps: the profile is {profile}"
  let lowered ← (← j.getObjValAs? (Array Json) "lowered").toList.mapM (parseSnap S')
  distinctNames "lowered" (lowered.map (·.name))
  let [pass] := (← j.getObjValAs? (Array Json) "passes").toList
    | throw "pre_machine_steps: not one pass"
  Schemas.exactKeys "pass" ["kind", "func_behavior", "steps"] pass
  unless (← pass.getObjValAs? String "kind") == "edge_split" do
    throw "pre_machine_steps: the pass is not edge_split"
  unless (← pass.getObjVal? "func_behavior") matches .null do
    throw "pre_machine_steps: the pass has func_behavior"
  let changed ← match (← pass.getObjValAs? (Array Json) "steps").toList with
    | [] => pure []
    | [st] =>
      Schemas.exactKeys "step" ["kind", "funcs"] st
      unless (← st.getObjValAs? String "kind") == "edge_split" do
        throw "pre_machine_steps: the step is not edge_split"
      (← st.getObjValAs? (Array Json) "funcs").toList.mapM fun fs => do
        Schemas.exactKeys "function step" ["out", "facts"] fs
        unless (← parseFacts (← fs.getObjVal? "facts")).isEmpty do
          throw "pre_machine_steps: a function step has facts"
        parseSnap S' (← fs.getObjVal? "out")
    | _ => throw "pre_machine_steps: more than one step"
  distinctNames "edge_split step" (changed.map (·.name))
  return { lowered, changed }

/-- The section before the split, from the section `S'` after it: each changed function replaced by
    its `lowered` text.  An error if the record is not of `S'`: a changed function whose output is
    not `S'`'s function of its name or has no `lowered` text, a `lowered` function `S'` lacks or
    an unchanged one that differs, a function of `S'` not in `lowered`, or `S'` has two functions
    of one name (`func?` finds the first, `update` replaces by name). -/
def PreSteps.before (p : PreSteps) (S' : HSection) : P HSection := do
  distinctNames "the section's source_ir" (S'.module.funcs.map (·.name))
  for f' in p.changed do
    unless S'.module.func? f'.name == some f' do
      throw s!"{f'.name}: the step's output is not the section's function"
  for f in p.lowered do
    unless p.changed.any (·.name == f.name) || S'.module.func? f.name == some f do
      throw s!"{f.name}: an unchanged function differs from the section's"
  unless S'.module.funcs.all fun f => p.lowered.any (·.name == f.name) do
    throw "a function of the section is not in the record's `lowered`"
  let pre ← p.changed.mapM fun f' => match p.lowered.find? (·.name == f'.name) with
    | some f => pure f
    | none => throw s!"{f'.name}: a changed function with no `lowered` text"
  return S'.update pre

/-- The handover object of a sidecar of version 7 (`H.Parse.objectOfSidecar`) and the object before
    the last edge split of each section (`PreSteps.before`), as `(h, h')`. -/
def objectBefore (text : String) : P (H.Object × H.Object) := do
  let json ← Json.parse text
  let version ← json.getObjValAs? Nat "version"
  unless version == 7 do throw s!"sidecar version {version} has no pre_machine_steps"
  let h' ← H.Parse.objectOfSidecar text
  let sections ← json.getObjValAs? (Array Json) "sections"
  let names ← sections.toList.mapM (·.getObjValAs? String "name")
  unless names.eraseDups.length == names.length do throw "two sections of the sidecar have one name"
  let before (name : String) (S' : HSection) : P HSection := do
    let some s := sections.find? (·.getObjValAs? String "name" == .ok name)
      | throw s!"no compiled section {name}"
    let pre ← parsePreSteps S' (← (← s.getObjVal? "lowering").getObjVal? "pre_machine_steps")
    (pre.before S').mapError (s!"{name}: " ++ ·)
  return (⟨← before "init" h'.init, ← before "runtime" h'.runtime⟩, h')

end Fe.Sonatina.Stage3.Place.S13
