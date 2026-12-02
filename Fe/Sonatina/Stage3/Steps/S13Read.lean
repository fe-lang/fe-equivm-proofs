import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.Pre

/-!
# Reading the record of the passes before the last edge split (sidecar version 9)

Version 9 of the sidecar has, in each section's lowering, a second record of machine steps,
`pre_machine_steps`, in the shape of `machine_steps` (`Steps.MachineSteps`, read by
`Parse.parseMachineSteps`) but about the IR before the section's `source_ir`: `lowered` is every
function of the section as it was before the memory legalization, and nine passes, in this order:
the four passes of the memory legalization, `legalize_edge_split`, `mem_legalize`, `mem_cleanup`
(any number of steps, of kinds `dead_slots` and `mem_adce`) and `raw_memory_cleanup` (never a step
at the profile `off`), then `fold_fresh`, `keccak_words`, `promote_mallocs`, `unit_erasure` and
`edge_split` (the split of critical edges that makes `source_ir`: S13).  Each pass but `mem_cleanup`
has at most one step, of its own kind, and each step lists, as `source_ir` has them, the functions
that pass changed.  The function texts are in the handover dialect, which `Parse.parseFuncSnap` (the
machine IR's reader) does not read, so each that is read is read with `H.Parse.parseSnapshot`: the
one function of its text, and no declaration of any other kind.

The IR before the end of `mem_cleanup` has aggregate values (`agg.make`, `extract_value`, aggregate
`phi`, `mload` and `mstore`), which `H.Parse.parseSnapshot` reads since H has aggregates, though
what is proved (`S13.check`, `Pre.check`) is about scalar H.  So the reader reads only what it
needs for what is proved: the text of each function as it stood just before `fold_fresh`, which is the output of the last of the first four passes that lists it,
or else its `lowered` text.  The other texts, the ones of `lowered` and of the steps of the first
four passes, are checked for their JSON shape only (`parseRawSnap`: the keys of a snapshot, a
string `func` and `text`, a number `func_ref`, `insts` a list of lists of numbers) and kept as
strings in `S13.MemRec`; a later reader gets them there (`PreSteps.mem`).  No object is built from
them, and `Pre.Rec`, `H.Object` and the kernel examples do not carry them.

`S13.PreSteps`: the raw texts of the first four passes, the functions as they were just before
`fold_fresh` (`beforeFold`) and, per pass of the last five, the functions its step lists.
`S13.PreSteps.before S'`: from the section `S'` after the nine passes, the functions each of the
last five passes changed as they stood before it, and the section before the last, the edge split,
built from `S'` by replacing the functions the split changed with their versions before it.  The
reader checks that the record is of the section it goes with: it follows each function through all
nine passes, from its `lowered` text (a function a pass lists has such a text, and the version
before the pass is the output of the nearest earlier pass that lists it), and what the last pass
that changed it left, or its `lowered` text if none did, must be `S'`'s function of its name; the
functions of `lowered` are those of `S'`.  Nothing here is proved: `S13.check` and `Pre.check` are
what make the objects steps.

`S13.objectsOf text`: the record of the four passes `fold_fresh` to `unit_erasure` (`Pre.Rec`: for
each pass and section the functions it changed, as they were), the handover object `h` before the
last edge split, and the handover object `h'` of a sidecar `text`; `h` and `h'` are, section by
section, `S13.check`'s arguments, and `Pre.Rec.before r h` is the object before `fold_fresh`.  Only
the one object `h'` and the small lists are read into terms, so a pass that changed nothing costs
nothing (`Pre.lean`).  The struct types, symbols, entries, fixed memory limits and globals are
`source_ir`'s: a function snapshot's text declares none, and no target, enum or object either.  The
record is read strictly: its `profile` is one the compiler writes (`Parse.profiles`), no function is
named twice in it, in a step or in the section's `source_ir`, and (`H.Parse.objectOfSidecar`) no
section is named twice in the sidecar, which has, as its sections and their lowerings, exactly the
keys the writer writes for its version.
-/

namespace Fe.Sonatina.Stage3.Place.S13

open Lean Fe.Sonatina Fe.Sonatina.Parse Fe.Sonatina.Steps Fe.Sonatina.H

/-- A snapshot of the record that is not read as a function: the name of the function, its text and
    its instruction ids, per block.  `func_ref` is not kept. -/
structure RawSnap where
  name : String
  text : String
  insts : List (List Nat)
  deriving Repr, DecidableEq

/-- The shape of a snapshot of the record, as it stands in `what`: exactly the keys of a snapshot,
    a string `func` and `text`, a number `func_ref` and `insts` a list of lists of numbers.  The text
    is not read. -/
def parseRawSnap (what : String) (j : Json) : P RawSnap :=
  (do
    Schemas.exactKeys "snapshot" ["func", "func_ref", "text", "insts"] j
    discard <| j.getObjValAs? Nat "func_ref"
    return ({ name := ← j.getObjValAs? String "func", text := ← j.getObjValAs? String "text",
              insts := ← j.getObjValAs? (List (List Nat)) "insts" } : RawSnap)).mapError
    (s!"{what}: " ++ ·)

/-- The function of a snapshot's text, which declares nothing else (`H.Parse.parseSnapshot`) and is
    the function of its name, with as many instruction ids as lines in each block (as
    `parseFuncSnap` checks).  An error says what the snapshot is and which function. -/
def RawSnap.read (what : String) (s : RawSnap) : P HFunc :=
  (do
    let m ← H.Parse.parseSnapshot s.text
    let [f] := m.funcs | throw s!"snapshot of {s.name}: not one function"
    unless f.name == s.name do throw s!"snapshot of {s.name} holds {f.name}"
    unless s.insts.length == f.blocks.length &&
        (s.insts.zip f.blocks).all (fun (ids, b) => ids.length == b.phis.length + b.body.length + 1) do
      throw s!"snapshot of {s.name}: instruction ids do not match its lines"
    return f).mapError (s!"{what}, function {s.name}: " ++ ·)

/-- A function snapshot of the record, in the step of pass `what`, read: `parseRawSnap`, then
    `RawSnap.read`.  Instruction ids and the `FuncRef` are not read otherwise: S13's check does not
    use them. -/
def parseSnap (what : String) (j : Json) : P HFunc := do (← parseRawSnap what j).read what

/-- The passes of the memory legalization, in the order the compiler runs them: the first four a
    section's record has, whose texts are kept and not read (`MemRec`). -/
def memKinds : List String :=
  ["legalize_edge_split", "mem_legalize", "mem_cleanup", "raw_memory_cleanup"]

/-- The passes whose steps the reader reads, in the order the compiler runs them: the last five a
    section's record has. -/
def preKinds : List String :=
  ["fold_fresh", "keccak_words", "promote_mallocs", "unit_erasure", "edge_split"]

/-- The kinds of step the pass `kind` has: its own, but `mem_cleanup`'s are `dead_slots` and
    `mem_adce`. -/
def stepKinds (kind : String) : List String :=
  if kind == "mem_cleanup" then ["dead_slots", "mem_adce"] else [kind]

/-- What a section's record has of the first four passes, as strings: the functions as they were
    before the memory legalization (`lowered`) and, for each pass of `memKinds`, its steps in
    order, each as its kind and the functions it lists (`out` of each function step), in the
    step's order.  The texts are in the dialect with aggregates, which H reads but the proved
    checks do not cover; nothing is built from them. -/
structure MemRec where
  lowered : List RawSnap
  passes : List (List (String × List RawSnap))
  deriving Repr

/-- A section's record of the passes before the split: the first four passes as strings, every
    function as it was just before `fold_fresh` (the text of its last listing in the first four
    passes, else its `lowered` text), and the functions each pass of `preKinds` changed, as it left
    them. -/
structure PreSteps where
  mem : MemRec
  beforeFold : List HFunc
  changed : List (List HFunc)
  deriving Repr

/-- One pass of the record, which must be the pass `kind`: no `func_behavior`, steps of the kinds of
    `stepKinds kind` (at most one, unless the pass is `mem_cleanup`, none of whose steps lists no
    function), whose function steps have no facts, and no function twice in a step.  Each `out` is
    read by `read`, given what it is a snapshot of.  The steps, each as its kind and the functions
    it lists. -/
def parsePass {α : Type} (read : String → Json → P α) (name : α → String) (kind : String)
    (pass : Json) : P (List (String × List α)) := do
  Schemas.exactKeys "pass" ["kind", "func_behavior", "steps"] pass
  let k ← pass.getObjValAs? String "kind"
  unless k == kind do throw s!"pre_machine_steps: the pass {k} stands where {kind} belongs"
  unless (← pass.getObjVal? "func_behavior") matches .null do
    throw s!"pre_machine_steps: the pass {kind} has func_behavior"
  let steps := (← pass.getObjValAs? (Array Json) "steps").toList
  unless steps.length ≤ 1 || kind == "mem_cleanup" do
    throw s!"pre_machine_steps: the pass {kind} has more than one step"
  steps.mapM fun st => do
    Schemas.exactKeys "step" ["kind", "funcs"] st
    let sk ← st.getObjValAs? String "kind"
    unless (stepKinds kind).contains sk do
      throw s!"pre_machine_steps: the step of the pass {kind} is {sk}"
    let outs ← (← st.getObjValAs? (Array Json) "funcs").toList.mapM fun fs => do
      Schemas.exactKeys "function step" ["out", "facts"] fs
      unless (← parseFacts (← fs.getObjVal? "facts")).isEmpty do
        throw s!"pre_machine_steps: a function step of {kind} has facts"
      read s!"pass {kind}" (← fs.getObjVal? "out")
    if kind == "mem_cleanup" && outs.isEmpty then
      throw s!"pre_machine_steps: a step of the pass {kind} lists no function"
    distinctNames s!"{kind} step" (outs.map name)
    return (sk, outs)

/-- A section's record, as sidecar version 9 writes it (`pre_machine_steps`): a `profile` of
    `profiles`, the functions as they were (`lowered`, each once) and exactly the passes of
    `memKinds` and `preKinds` in this order, each as `parsePass` reads it; `raw_memory_cleanup` has
    no step at the profile `off`, where the compiler does not run it.  The function snapshots of
    `lowered` and of the first four passes are read for their shape and kept (`parseRawSnap`); each
    function is then followed through them, so that the one text of it that is read is its text
    just before `fold_fresh` (the output of the last of the four that lists it, else its `lowered`
    text), which is where the last five passes start; an error if a function a pass lists has no
    `lowered` text, or that text is not one `RawSnap.read` reads. -/
def parsePreSteps (j : Json) : P PreSteps := do
  Schemas.exactKeys "pre_machine_steps" ["profile", "lowered", "passes"] j
  let profile ← parseProfile "pre_machine_steps" j
  let lowered ← (← j.getObjValAs? (Array Json) "lowered").toList.mapM (parseRawSnap "lowered")
  distinctNames "lowered" (lowered.map (·.name))
  let passes := (← j.getObjValAs? (Array Json) "passes").toList
  unless passes.length == memKinds.length + preKinds.length do
    throw s!"pre_machine_steps: {passes.length} passes, not {memKinds.length + preKinds.length}"
  let (memPasses, prePasses) := passes.splitAt memKinds.length
  let mem ← (memKinds.zip memPasses).mapM fun (kind, pass) => do
    let steps ← parsePass parseRawSnap (·.name) kind pass
    if profile == "off" && kind == "raw_memory_cleanup" && !steps.isEmpty then
      throw s!"pre_machine_steps: the pass {kind} has a step at the profile off"
    return steps
  let changed ← (preKinds.zip prePasses).mapM fun (kind, pass) => do
    let steps ← parsePass parseSnap (·.name) kind pass
    return steps.flatMap (·.2)
  let mut cur : List (RawSnap × String) := lowered.map (·, "lowered")
  for (kind, steps) in memKinds.zip mem do
    for (sk, outs) in steps do
      for o in outs do
        unless cur.any (·.1.name == o.name) do
          throw s!"{o.name}: a function of the pass {kind} with no `lowered` text"
        cur := cur.map fun (g, w) => if g.name == o.name then (o, s!"pass {kind}, step {sk}") else (g, w)
  let beforeFold ← cur.mapM fun (s, w) => s.read s!"the text before fold_fresh, from {w}"
  return { mem := ⟨lowered, mem⟩, beforeFold, changed }

/-- The functions each of the last five passes changed, as they stood before it, and the section
    before the last pass, from the section `S'` after the nine.  Each function is followed through
    the last five passes from its text before `fold_fresh`; an error if the record is not of `S'`:
    a function a pass lists with no text before `fold_fresh`, one whose last version (the output of
    the last pass that lists it, else its text before `fold_fresh`) is not `S'`'s function of its
    name, a function of `S'` not in the record's `lowered`, or `S'` has two functions of one name
    (`func?` finds the first, `update` replaces by name). -/
def PreSteps.before (p : PreSteps) (S' : HSection) : P (List (List HFunc) × HSection) := do
  distinctNames "the section's source_ir" (S'.module.funcs.map (·.name))
  unless p.changed.length == preKinds.length do
    throw s!"the record has {p.changed.length} passes, not {preKinds.length}"
  let mut cur : List (HFunc × Option String) := p.beforeFold.map (·, none)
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
  unless S'.module.funcs.all fun f => p.beforeFold.any (·.name == f.name) do
    throw "a function of the section is not in the record's `lowered`"
  return (before, S'.update (before.getD 4 []))

/-- The record of the passes before the last edge split, the handover object `h` before it, and the
    handover object `h'` of a sidecar of version 9 (`H.Parse.objectOfSidecar`), as `(r, h, h')`:
    `h` is `h'` with, in each section, the functions the split changed as they were
    (`PreSteps.before`), and `r` has the other four passes' functions as they were.  The record of
    the first four passes (`PreSteps.mem`) is read and checked for its shape, and not returned. -/
def objectsOf (text : String) : P (Pre.Rec × H.Object × H.Object) := do
  let json ← Json.parse text
  let version ← json.getObjValAs? Nat "version"
  unless version == 9 do
    throw s!"sidecar version {version}: no record of the nine passes before the edge split"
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
