import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.Mem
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
what is proved (`S13.check`, `Pre.check`, `Mem.check`) is about the objects.  Of the texts of the
first four passes the reader reads, with `RawSnap.read`, those that go into an object, and no other:

- the text of each function as it stood just before `fold_fresh`, which is the output of the last of
  the first four passes that lists it, or else its `lowered` text: the object `h₀` before
  `fold_fresh` (`beforeFold`);
- the texts the three steps of the memory legalization (`Mem.Rec`) put back: the functions
  `legalize_edge_split` lists as `lowered` has them, the functions `mem_legalize` or any step of
  `mem_cleanup` lists as they stood after `legalize_edge_split` (its output if it lists the function,
  else the `lowered` text), and the functions `raw_memory_cleanup` lists as they stood before it (the
  last output of the three passes before it that lists the function, else the `lowered` text).  The
  texts between the rewrite and the cleanup (the output of `mem_legalize` and of each `mem_cleanup`
  step that is not a function's last) are not read: the composite step does not need them.

Every text of `lowered` and of the first four passes is checked for its JSON shape (`parseRawSnap`:
the keys of a snapshot, a string `func` and `text`, a number `func_ref`, `insts` a list of lists of
numbers) and kept as strings in `S13.MemRec` (`PreSteps.mem`).  `Pre.Rec`, `Mem.Rec`, `H.Object` and
the kernel examples do not carry the strings.

`S13.PreSteps`: the raw texts of the first four passes, the functions each of the three steps of the
memory legalization changed (`memChanged`), the functions as they were just before `fold_fresh`
(`beforeFold`) and, per pass of the last five, the functions its step lists.
`S13.PreSteps.before S'`: from the section `S'` after the nine passes, the functions each of the
last five passes changed as they stood before it, and the section before the last, the edge split,
built from `S'` by replacing the functions the split changed with their versions before it.  The
reader checks that the record is of the section it goes with: it follows each function through all
nine passes, from its `lowered` text (a function a pass lists has such a text, and the version
before the pass is the output of the nearest earlier pass that lists it), and what the last pass
that changed it left, or its `lowered` text if none did, must be `S'`'s function of its name; the
functions of `lowered` are those of `S'`.  Nothing here is proved: `S13.check`, `Pre.check` and
`Mem.check` are what make the objects steps.

`S13.objectsOf text`: the record of the three steps of the memory legalization (`Mem.Rec`: for each
step and section the functions it changed, as they were), the record of the four passes `fold_fresh`
to `unit_erasure` (`Pre.Rec`, likewise), the handover object `h` before the last edge split, and the
handover object `h'` of a sidecar `text`; `h` and `h'` are, section by section, `S13.check`'s
arguments, `Pre.Rec.before r h` is the object before `fold_fresh` and `Mem.Rec.before m (r.before h)`
the object before the memory legalization.  Only the one object `h'` and the small lists are read
into terms, so a pass that changed nothing costs nothing (`Pre.lean`, `Mem.lean`).  The functions of
a step are listed in the order of `lowered`, which is not the order of the section's `source_ir` (an
object puts them back by name).  The struct types, symbols, entries, fixed memory limits and globals are `source_ir`'s: a function
snapshot's text declares none, and no target, enum or object either.  The record is read strictly:
its `profile` is one the compiler writes (`Parse.profiles`), no function is named twice in it, in a
step or in the section's `source_ir`, no step of any pass lists no function (the writer omits such a
step), and (`H.Parse.objectOfSidecar`) no section is named twice in the sidecar, which has, as its
sections and their lowerings, exactly the keys the writer writes for its version.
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
    section's record has, whose texts are kept (`MemRec`) and, those that go into an object, read. -/
def memKinds : List String :=
  ["legalize_edge_split", "mem_legalize", "mem_cleanup", "raw_memory_cleanup"]

/-- The passes whose steps the reader reads into objects, in the order the compiler runs them: the
    last five a section's record has. -/
def preKinds : List String :=
  ["fold_fresh", "keccak_words", "promote_mallocs", "unit_erasure", "edge_split"]

/-- The kinds of step the pass `kind` has: its own, but `mem_cleanup`'s are `dead_slots` and
    `mem_adce`. -/
def stepKinds (kind : String) : List String :=
  if kind == "mem_cleanup" then ["dead_slots", "mem_adce"] else [kind]

/-- What a section's record has of the first four passes, as strings: the functions as they were
    before the memory legalization (`lowered`) and what each pass lists, as the `out` of each
    function step, in the step's order.  `mem_cleanup` has any number of steps, each as its kind
    (`dead_slots` or `mem_adce`) and its functions; each of the others has at most one, so just its
    functions.  The texts are in the dialect with aggregates; the ones that go into an object are
    read (`parsePreSteps`), the others are only kept. -/
structure MemRec where
  lowered : List RawSnap
  legalizeEdgeSplit : List RawSnap
  memLegalize : List RawSnap
  memCleanup : List (String × List RawSnap)
  rawMemoryCleanup : List RawSnap
  deriving Repr

/-- The functions each step of the memory legalization changed in a section, as they were before it
    (the section's part of `Mem.Rec`), in the order of `lowered`. -/
structure MemChanged where
  legalizeEdgeSplit : List HFunc
  memLegalize : List HFunc
  rawMemoryCleanup : List HFunc
  deriving Repr

/-- A section's record of the passes before the split: the first four passes as strings, the
    functions each step of the memory legalization changed, every function as it was just before
    `fold_fresh` (the text of its last listing in the first four passes, else its `lowered` text),
    and the functions each pass of `preKinds` changed, as it left them. -/
structure PreSteps where
  mem : MemRec
  memChanged : MemChanged
  beforeFold : List HFunc
  changed : List (List HFunc)
  deriving Repr

/-- One pass of the record, which must be the pass `kind`: no `func_behavior`, steps of the kinds of
    `stepKinds kind` (at most one, unless the pass is `mem_cleanup`), none of which lists no function
    (the writer omits such a step), whose function steps have no facts, and no function twice in a
    step.  Each `out` is read by `read`, given what it is a snapshot of.  The steps, each as its
    kind and the functions it lists. -/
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
    if outs.isEmpty then
      throw s!"pre_machine_steps: a step of the pass {kind} lists no function"
    distinctNames s!"{kind} step" (outs.map name)
    return (sk, outs)

/-- The texts of the functions after a pass, from the texts before it: each function the pass lists
    (in one of its steps) has the text of its listing, as the step of the pass that gave it.  An
    error if a function a pass lists has no `lowered` text. -/
def followPass (kind : String) (steps : List (String × List RawSnap)) (cur : List (RawSnap × String)) :
    P (List (RawSnap × String)) :=
  steps.foldlM (init := cur) fun cur (sk, outs) => outs.foldlM (init := cur) fun cur o => do
    unless cur.any (·.1.name == o.name) do
      throw s!"{o.name}: a function of the pass {kind} with no `lowered` text"
    return cur.map fun (g, w) => if g.name == o.name then (o, s!"pass {kind}, step {sk}") else (g, w)

/-- A section's record, as sidecar version 9 writes it (`pre_machine_steps`): a `profile` of
    `profiles`, the functions as they were (`lowered`, each once) and exactly the passes of
    `memKinds` and `preKinds` in this order, each as `parsePass` reads it; `raw_memory_cleanup` has
    no step at the profile `off`, where the compiler does not run it.  The function snapshots of
    `lowered` and of the first four passes are read for their shape and kept (`parseRawSnap`); each
    function is then followed through them (`followPass`).  The texts that go into an object are
    read, each with `RawSnap.read` and an error that says which pass the text is the one before,
    where it comes from and which function: the text before `fold_fresh` of every function (the
    output of the last of the four that lists it, else its `lowered` text), where the last five
    passes start, and those of the functions each step of the memory legalization lists, as they
    stood before it (`MemChanged`): `legalize_edge_split`'s from `lowered`, the composite step's
    (`mem_legalize` and every `mem_cleanup` step) after `legalize_edge_split`, and
    `raw_memory_cleanup`'s after `mem_cleanup`.  An error if a function a pass lists has no
    `lowered` text, or a text that is read is not one `RawSnap.read` reads. -/
def parsePreSteps (j : Json) : P PreSteps := do
  Schemas.exactKeys "pre_machine_steps" ["profile", "lowered", "passes"] j
  let profile ← parseProfile "pre_machine_steps" j
  let lowered ← (← j.getObjValAs? (Array Json) "lowered").toList.mapM (parseRawSnap "lowered")
  distinctNames "lowered" (lowered.map (·.name))
  let passes := (← j.getObjValAs? (Array Json) "passes").toList
  unless passes.length == memKinds.length + preKinds.length do
    throw s!"pre_machine_steps: {passes.length} passes, not {memKinds.length + preKinds.length}"
  let (memPasses, prePasses) := passes.splitAt memKinds.length
  let memPass (kind : String) : P (List (String × List RawSnap)) := do
    let steps ← parsePass parseRawSnap (·.name) kind (memPasses.getD (memKinds.idxOf kind) .null)
    if profile == "off" && kind == "raw_memory_cleanup" && !steps.isEmpty then
      throw s!"pre_machine_steps: the pass {kind} has a step at the profile off"
    return steps
  let les ← memPass "legalize_edge_split"
  let ml ← memPass "mem_legalize"
  let mc ← memPass "mem_cleanup"
  let rawSteps ← memPass "raw_memory_cleanup"
  let changed ← (preKinds.zip prePasses).mapM fun (kind, pass) => do
    let steps ← parsePass parseSnap (·.name) kind pass
    return steps.flatMap (·.2)
  let s₀ : List (RawSnap × String) := lowered.map (·, "lowered")
  let s₁ ← followPass "legalize_edge_split" les s₀
  let s₂ ← followPass "mem_legalize" ml s₁
  let s₃ ← followPass "mem_cleanup" mc s₂
  let s₄ ← followPass "raw_memory_cleanup" rawSteps s₃
  let names (steps : List (String × List RawSnap)) : List String := steps.flatMap (·.2.map (·.name))
  let readListed (pass : String) (cur : List (RawSnap × String)) (listed : List String) :
      P (List HFunc) :=
    (cur.filter (listed.contains ·.1.name)).mapM fun (s, w) => s.read s!"the text before {pass}, from {w}"
  let memChanged : MemChanged :=
    { legalizeEdgeSplit := ← readListed "legalize_edge_split" s₀ (names les)
      memLegalize := ← readListed "mem_legalize" s₁ (names ml ++ names mc)
      rawMemoryCleanup := ← readListed "raw_memory_cleanup" s₃ (names rawSteps) }
  let beforeFold ← s₄.mapM fun (s, w) => s.read s!"the text before fold_fresh, from {w}"
  return { mem := ⟨lowered, les.flatMap (·.2), ml.flatMap (·.2), mc, rawSteps.flatMap (·.2)⟩,
           memChanged, beforeFold, changed }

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
    cur := cur.map fun (g, last) => match outs.find? (·.name == g.name) with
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

/-- The records of the memory legalization and of the passes before the last edge split, the handover
    object `h` before it, and the handover object `h'` of a sidecar of version 9
    (`H.Parse.objectOfSidecar`), as `(m, r, h, h')`: `h` is `h'` with, in each section, the functions
    the split changed as they were (`PreSteps.before`), `r` has the other four passes' functions as
    they were, and `m` the functions of the three steps of the memory legalization as they were
    (`PreSteps.memChanged`).  The raw texts of the first four passes (`PreSteps.mem`) are read and
    checked for their shape, and not returned. -/
def objectsOf (text : String) : P (Mem.Rec × Pre.Rec × H.Object × H.Object) := do
  let json ← Json.parse text
  let version ← json.getObjValAs? Nat "version"
  unless version == 9 do
    throw s!"sidecar version {version}: no record of the nine passes before the edge split"
  let h' ← H.Parse.objectOfSidecar text
  let sections ← json.getObjValAs? (Array Json) "sections"
  let before (name : String) (S' : HSection) :
      P (MemChanged × List (List HFunc) × HSection) := do
    let some s := sections.find? (·.getObjValAs? String "name" == .ok name)
      | throw s!"no compiled section {name}"
    let pre ← parsePreSteps (← (← s.getObjVal? "lowering").getObjVal? "pre_machine_steps")
    let (ins, S) ← (pre.before S').mapError (s!"{name}: " ++ ·)
    return (pre.memChanged, ins, S)
  let (memInit, insInit, init) ← before "init" h'.init
  let (memRuntime, insRuntime, runtime) ← before "runtime" h'.runtime
  let pass (i : Nat) : Pre.Changed := ⟨insInit.getD i [], insRuntime.getD i []⟩
  let step (f : MemChanged → List HFunc) : Pre.Changed := ⟨f memInit, f memRuntime⟩
  return (⟨step (·.legalizeEdgeSplit), step (·.memLegalize), step (·.rawMemoryCleanup)⟩,
          { foldFresh := pass 0, keccakWords := pass 1, promoteMallocs := pass 2, unitErasure := pass 3 },
          ⟨init, runtime⟩, h')

end Fe.Sonatina.Stage3.Place.S13
