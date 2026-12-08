import Fe.Sonatina.Stage3.Steps.S13Tests
import Fe.Sonatina.Stage3.Steps.ReuseWord

/-!
# Tests of the `reuse_terminal_word_buffers` checker

The step of the pass in the `-O1` sidecars `FalseNft` (an `evm_return_word`) and `RevertingNft` (an
`evm_revert_bare_word`), as corpus v23 records them (`S13Tests/*.O1.sidecar.json`; FeConstant, the return's example before
v23, now returns its word directly and has no step of the pass): `ReuseWord.checkUpdate` accepts it, each
mutant of the recorded step or of the object after it is refused for the reason it should be (`passCheck.why`): a store of
another address, a return of another length, a word of another type, an address that is not a 32-byte `evm_malloc`
of the block, a return that became a revert, a function that differs elsewhere.

The allocation in a block that dominates the store's (`s3/relvalid/PLAN-reuse.md`): a hand-written function whose entry block
allocates, casts and branches to a return and a revert block that store and return the word (the output `checkFunc`
accepts, kernel decided, and `reuse_funcSimAt` follows), the same with the store's block not dominated by the allocation
(refused: the input fails `hPre`), an allocation of another size, the cast of a pointer that is not an allocation of the
function, an allocation id also defined by a phi (`winScan` refuses); and the real `Ripemd160.O1` pair of corpus v23, whose
allocation is in a block that dominates the store's.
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
  for (name, isRet) in [("FalseNft", true), ("RevertingNft", false)] do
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

/-! ## The allocation in a block that dominates the store -/

section dominating

open Fe.Sonatina.Cfg

/-- `v1 = evm_malloc 32; v2 = ptr_to_int v1`, then a branch to a return block (1) and a revert block (2). -/
def allocBlock : HBlock :=
  { id := 0, phis := [],
    body := [{ dsts := [(1, .ptr (.int 8))], inst := .base (.malloc (.imm 256 32)) },
             { dsts := [(2, .int 256)], inst := .base (.cast .ptrToInt (.var 1) (.int 256)) }],
    term := .base (.br (.imm 1 1) 1 2) }

def storeWord (a : Nat) : HStmt := { dsts := [], inst := .base (.mstore (.var a) (.imm 256 7) (.int 256)) }

/-- Block 1 of the input: store the word at `v2` and return the 32 bytes of it. -/
def retIn : HBlock :=
  { id := 1, phis := [], body := [storeWord 2], term := .base (.evmReturn (.var 2) (.imm 256 32)) }

def retOut : HBlock := { id := 1, phis := [], body := [], term := .returnWord (.imm 256 7) }

def revIn : HBlock :=
  { id := 2, phis := [], body := [storeWord 2], term := .base (.evmRevert (.var 2) (.imm 256 32)) }

def revOut : HBlock := { id := 2, phis := [], body := [], term := .revertBareWord (.imm 256 7) }

def domIn : HFunc := { name := "f", params := [], rets := [], blocks := [allocBlock, retIn, revIn] }
def domOut : HFunc := { domIn with blocks := [allocBlock, retOut, revOut] }

theorem dom_ok : checkFunc domIn domOut = true := by decide +kernel

/-- The pass's output is a `FuncSimAt` of its input (at equality, calls the module's own). -/
theorem dom_funcSimAt {c : H.Ctx} {I : Ethereum.ExecutionEnv} {P : String → Option HFunc} :
    FuncSimAt (HLang c I) (Rel.eq _) (ExecFunc (HLang c I) P) domOut domIn :=
  reuse_funcSimAt dom_ok

/-- The allocation and the cast in block 1, which the branch of block 0 may skip: block 3 is not dominated by them. -/
def skipIn : HFunc :=
  { name := "f", params := [], rets := [],
    blocks := [{ id := 0, phis := [], body := [], term := .base (.br (.imm 1 1) 1 2) },
               { id := 1, phis := [], body := allocBlock.body, term := .base (.jump 3) },
               { id := 2, phis := [], body := [], term := .base (.jump 3) },
               { id := 3, phis := [], body := [storeWord 2], term := .base (.evmReturn (.var 2) (.imm 256 32)) }] }

def skipOut : HFunc := { skipIn with blocks := skipIn.blocks.map fun b => if b.id == 3 then
  { id := 3, phis := [], body := [], term := .returnWord (.imm 256 7) } else b }

theorem skip_refused : checkFunc skipIn skipOut = false := by decide +kernel

theorem skip_why : whyFunc skipIn skipOut = some "the input fails hPre (SSA with dominance)" := by decide +kernel

/-- Another size of the allocation: `v2` is no address of a 32-byte block. -/
def bigIn : HFunc := { domIn with blocks := { allocBlock with body := match allocBlock.body with
  | m :: rest => { m with inst := .base (.malloc (.imm 256 64)) } :: rest
  | [] => [] } :: domIn.blocks.tail }

def bigOut : HFunc := { bigIn with blocks := bigIn.blocks.head! :: domOut.blocks.tail }

theorem big_refused : checkFunc bigIn bigOut = false := by decide +kernel

theorem big_why : whyFunc bigIn bigOut =
    some "block1: the store's address is not the result of an evm_malloc 32 of the function (or of its ptr_to_int)" := by
  decide +kernel

/-- The cast of a parameter pointer, not of an allocation. -/
def castBlock : HBlock :=
  { allocBlock with body := [{ dsts := [(2, .int 256)], inst := .base (.cast .ptrToInt (.var 0) (.int 256)) }] }

def castParamIn : HFunc := { domIn with params := [(0, .ptr (.int 8))], blocks := castBlock :: domIn.blocks.tail }

def castParamOut : HFunc := { castParamIn with blocks := castBlock :: domOut.blocks.tail }

theorem castParam_refused : checkFunc castParamIn castParamOut = false := by decide +kernel

/-- An allocation id that a phi of block 1 defines as well. -/
def phiBlock : HBlock := { retIn with phis := [{ dst := 1, ty := .ptr (.int 8), incoming := [(.imm 256 0, 0)] }] }

theorem twice_scan : winScan { domIn with blocks := [allocBlock, phiBlock, revIn] } = false := by decide +kernel

theorem dom_scan : winScan domIn = true := by decide +kernel

theorem dom_winVars : winVars domIn = [1, 2] := by decide +kernel

end dominating

/- The real pair: `contract_runtime_root_Ripemd160` of the `-O1` fixture has its `evm_malloc 32` in a block that dominates the
    block of the store, and `reuse_terminal_word_buffers`'s step is accepted, by the checker and by the plugged-in pass. -/
#eval show IO Unit from do
  let (_, m, r, h, _) ← loadFile "Fe/Sonatina/Stage3/Steps/S13Tests/Ripemd160.O1.sidecar.json"
  let steps := m.rawMemoryCleanup
  let some step := steps[19]? | fail "Ripemd160: no step"
  let hAfter := Group.before (steps.drop 20) (r.before h)
  let .step c := step | fail "Ripemd160: unread"
  let [sub] := c.steps | fail s!"Ripemd160: {c.steps.length} sub-steps"
  unless sub.kind == "reuse_terminal_word_buffers" do fail "Ripemd160: the kind of the step"
  let pc := (Group.rawPasses.getD 19 (.empty "none"))
  unless pc.check hAfter step do fail s!"Ripemd160: the step is refused: {pc.why hAfter step}"
  unless checkUpdate hAfter sub.changed.init sub.changed.runtime do
    fail s!"Ripemd160: the step is refused: {whyUpdate hAfter sub.changed.init sub.changed.runtime}"
  -- the allocation is not in the block of the store
  let some fb := sub.changed.runtime.find? (·.name == "contract_runtime_root_Ripemd160") | fail "Ripemd160: no function"
  let defines (b : HBlock) (x : Nat) : Bool := b.body.any fun s => s.dsts.any (·.1 == x)
  let storesTo (b : HBlock) (x : Nat) : Bool := b.body.any fun s => match s.inst with
    | .base (.mstore (.var y) _ _) => y == x
    | _ => false
  let far := fb.blocks.any fun b => match b.term with
    | .base (.evmReturn (.var x) _) | .base (.evmRevert (.var x) _) => storesTo b x && !defines b x
    | _ => false
  unless far do fail "Ripemd160: the store's block defines its address"

end Fe.Sonatina.Stage3.Place.ReuseWord.Tests
