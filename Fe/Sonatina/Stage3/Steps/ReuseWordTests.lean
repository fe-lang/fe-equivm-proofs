import Fe.Sonatina.Stage3.Steps.S13Tests
import Fe.Sonatina.Stage3.Steps.ReuseWord

/-!
# Tests of the `reuse_terminal_word_buffers` checker

The step of the pass in the `-O1` sidecars `FeConstant` (an `evm_return_word`) and `RevertingNft` (an
`evm_revert_bare_word`), as corpus v19 records it (`S13Tests/*.O1.sidecar.json`): `ReuseWord.checkUpdate` accepts it, each
mutant of the recorded step or of the object after it is refused for the reason it should be (`passCheck.why`): a store of
another address, a return of another length, a word of another type, an address that is not a 32-byte `evm_malloc`
of the block, a return that became a revert, a function that differs elsewhere.
-/

namespace Fe.Sonatina.Stage3.Place.ReuseWord.Tests

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.S13.Tests

/-- The function with each block `g` is applied to. -/
def mapBlocks (f : HFunc) (g : HBlock → HBlock) : HFunc := { f with blocks := f.blocks.map g }

/-- The runtime section with `g` applied to each function. -/
def mapRuntime (h : H.Object) (g : HFunc → HFunc) : H.Object :=
  { h with runtime := { h.runtime with module := { h.runtime.module with funcs := h.runtime.module.funcs.map g } } }

/-- The step with `g` applied to each function it lists in the runtime section. -/
def mapStep (c : Group.Step) (g : HFunc → HFunc) : Group.Step :=
  match c with
  | .step c => .step { c with steps := c.steps.map fun s => { s with changed := { s.changed with runtime := s.changed.runtime.map g } } }
  | .unread r => .unread r

/-- A block that ends in a word terminal. -/
def isWordBlock (b : HBlock) : Bool :=
  match b.term with
  | .returnWord _ | .revertBareWord _ => true
  | _ => false

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

#eval show IO Unit from do
  for (name, isRet) in [("FeConstant", true), ("RevertingNft", false)] do
    let (_, m, r, h, _) ← loadFile s!"Fe/Sonatina/Stage3/Steps/S13Tests/{name}.O1.sidecar.json"
    let steps := m.rawMemoryCleanup
    unless steps.length == 22 do fail s!"{name}: {steps.length} steps"
    let some step := steps[19]? | fail s!"{name}: no step"
    -- the object after the pass, from the object after the raw cleanup
    let hAfter := Group.before (steps.drop 20) (r.before h)
    let .step c := step | fail s!"{name}: unread"
    let [sub] := c.steps | fail s!"{name}: {c.steps.length} sub-steps"
    unless sub.kind == "reuse_terminal_word_buffers" do fail s!"{name}: the kind of the step"
    -- the plugged-in checker of the pass (the twentieth of the raw cleanup), and the step checker under it
    let pc := (Group.rawPasses.getD 19 (.empty "none"))
    unless pc.name == "reuse_terminal_word_buffers" do fail "the name"
    unless pc.check hAfter step do fail s!"{name}: the step is refused: {pc.why hAfter step}"
    unless (pc.why hAfter step).isNone do fail s!"{name}: why of the accepted step"
    unless checkUpdate hAfter sub.changed.init sub.changed.runtime do
      fail s!"{name}: the step is refused: {whyUpdate hAfter sub.changed.init sub.changed.runtime}"
    unless (whyUpdate hAfter sub.changed.init sub.changed.runtime).isNone do fail s!"{name}: why of the accepted step"
    -- the step lists a function with a word terminal, which the input has as the pair
    let some fb := sub.changed.runtime.head? | fail s!"{name}: no function"
    unless fb.blocks.any (fun b => !isWordBlock b && b.body.any (fun s => s.inst matches .base (.mstore ..))) do
      fail s!"{name}: the input has no store"
    let fa := (hAfter.runtime.module.func? fb.name).getD fb
    unless checkFunc fb fa do fail s!"{name}: checkFunc"
    unless fa.blocks.any isWordBlock do fail s!"{name}: the output has no word terminal"
    unless fa.blocks.any (fun b => match b.term with | .returnWord _ => isRet | .revertBareWord _ => !isRet | _ => false) do
      fail s!"{name}: the word terminal is not the expected one"
    -- the empty step is accepted, a step of another kind is refused with its kind, a dropped function and an unread step too
    unless checkUpdate hAfter [] [] do fail "the empty step"
    unless pc.check hAfter (.step ⟨[], ⟨[], []⟩, ⟨[], []⟩⟩) do fail "the empty pass"
    unless !pc.check hAfter (.step ⟨[⟨"other", sub.changed, {}⟩], ⟨[], []⟩, ⟨[], []⟩⟩) do fail "a step of another kind"
    unless !pc.check hAfter (.step ⟨[], ⟨[], [fb]⟩, ⟨[], []⟩⟩) do fail "a dropped function"
    unless !pc.check hAfter (.unread "x") do fail "an unread step"
    -- mutants of the input function: each is refused
    let refused (what : String) (c' : Group.Step) (h' : H.Object := hAfter) : IO Unit := do
      if pc.check h' c' then fail s!"{name}: {what}: accepted"
      if (pc.why h' c').isNone then fail s!"{name}: {what}: no reason"
    let editStore (g : HStmt → HStmt) (b : HBlock) : HBlock :=
      if b.term matches .base (.evmReturn ..) | .base (.evmRevert ..) then
        { b with body := b.body.map fun s => if s.inst matches .base (.mstore ..) then g s else s }
      else b
    -- the store's address is another variable
    refused "another address" (mapStep step fun f => mapBlocks f (editStore fun s =>
      { s with inst := match s.inst with
        | .base (.mstore _ w t) => .base (.mstore (.var 99999) w t)
        | i => i }))
    -- the return has another length
    refused "another length" (mapStep step fun f => mapBlocks f fun b =>
      { b with term := match b.term with
        | .base (.evmReturn a _) => .base (.evmReturn a (.imm 256 64))
        | .base (.evmRevert a _) => .base (.evmRevert a (.imm 256 64))
        | t => t })
    -- the store has another type (a narrow word)
    refused "another type" (mapStep step (fun f => mapBlocks f (editStore fun s =>
      { s with inst := match s.inst with
        | .base (.mstore a w _) => .base (.mstore a w (.int 8))
        | i => i })))
    -- the allocation is of another size
    refused "another size" (mapStep step fun f => mapBlocks f fun b =>
      { b with body := b.body.map fun s => match s.inst with
        | .base (.malloc _) => { s with inst := .base (.malloc (.imm 256 64)) }
        | _ => s })
    -- the allocation is missing from the input and the output (the address is no allocation)
    let noMalloc (b : HBlock) : HBlock := { b with body := b.body.filter fun s => !(s.inst matches .base (.malloc _)) }
    refused "no allocation" (mapStep step fun f => mapBlocks f noMalloc) (mapRuntime hAfter fun f => mapBlocks f noMalloc)
    -- the output returns where the input reverts
    let swap (t : HTerm) : HTerm := match t with
      | .returnWord w => .revertBareWord w
      | .revertBareWord w => .returnWord w
      | t => t
    refused "return and revert swapped" step (mapRuntime hAfter fun f => mapBlocks f fun b => { b with term := swap b.term })
    -- the output returns another word
    refused "another word" step (mapRuntime hAfter fun f => mapBlocks f fun b =>
      { b with term := match b.term with
        | .returnWord _ => .returnWord (.var 99999)
        | .revertBareWord _ => .revertBareWord (.var 99999)
        | t => t })
    -- the output differs in a statement
    refused "a statement differs" step (mapRuntime hAfter fun f => mapBlocks f fun b =>
      if isWordBlock b then { b with body := b.body.reverse } else b)

end Fe.Sonatina.Stage3.Place.ReuseWord.Tests
