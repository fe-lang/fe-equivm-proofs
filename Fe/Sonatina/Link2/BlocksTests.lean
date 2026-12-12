import Fe.Sonatina.Link2.OpsTests

/-!
# Block graphs against hazards (tips T4c7, C11a; T4c8, `ReturnWord` and dead prologue objects)

C11a (`Link2/Blocks.lean`) on Holder's program (`EntryTests.lean`'s fixtures):

- `dynamic_payload_size`: N's entry block branches on the constant `false` (`define 1 = const false`, held as the
  immediate `0` of one bit), U's on that immediate (`br 0.i1 2 3`), so only the side both take is read; it goes to a
  block that returns `0`.
- `index_out_of_bounds`: one block, `define 0 = 50` (the immediate `50`), then a call of the builtin `PanicCode` on it,
  `unreachable` after it, against U's `evm_revert_word` of `Panic`'s selector and `50`.
- `decode_error`: a call of the builtin `RevertEmpty`, `unreachable` after it, against U's `evm_revert 0 0`.

Accepted: each plan alone (`checkFns`, so `FuncSim`).  Refused, each a change to one thing the check reads:

- point 1 of the C11a report: U takes the other side of the constant branch (`br 1.i1 2 3`); the plan holds the
  condition as the immediate U takes, but N's condition is the constant `false` (its statement's template refuses);
- point 3: a block's base that the edge into it does not provide (the base claims a value the source does not define);
- a `goto` against a `jump` to another U block; `Panic` with another code or another selector; `evm_revert` of bytes.

`ReturnWord` (`stopOk`, through `blkTermOk`) on `<Evm as ContractHost>::return_value<Sol, u256>`'s block 4,
`define 7 = call encode_word(1)`, `define 8 = call return_word(7)`, `unreachable`, against U's `evm_return_word v11`
(a hand plan: `7` held in `v11`): accepted; refused against `evm_return_word` of another operand, and with `7` a `u8`.

Dead prologue objects (`deadObjs`) on `impl_trait_u64__from_word` (`OpsTests.lean`), its prologue given `obj.alloc`s:
accepted, `v7 = obj.alloc` (the plan whole, so `FuncSim`); refused, an object a block reads (`v2`), one that is a U
parameter (`v0`; and, alone, a parameter no operand reads), and the plan claiming the object for a slot root.
-/

namespace Fe.Link2.Holder

open Fe.IR Fe.Sem Fe.Sonatina Fe.Sonatina.H

/-- `irU`'s module with the U block `u` of the function `g` ending in `t`. -/
def withTerm (g : String) (u : Nat) (t : HTerm) : HModule :=
  { irU.module with funcs := irU.module.funcs.map fun f =>
      if f.name == g then
        { f with blocks := f.blocks.map fun blk => if blk.id == u then { blk with term := t } else blk }
      else f }

/-! ## A constant branch -/

/-- `dynamic_payload_size`'s plan. -/
def dpsRec : FnRec := records.dynamic_payload_size

/-- The whole plan is accepted. -/
theorem accept_constBranch : checkFns P irU.module [dpsRec] = true := by
  decide +kernel

theorem dynamicPayloadSize_sim : FuncSim P irU.module dpsRec :=
  checkFn_sound accept_constBranch List.mem_cons_self

/-- U takes the other side (the immediate `1`); N's condition is `false`, which the plan holds as `0`: refused. -/
theorem reject_otherSide :
    checkFns P (withTerm dpsRec.symbol 1 (.base (.br (.imm 1 1) 2 3))) [dpsRec] = false := by
  decide +kernel

/-- As `reject_otherSide`, with the plan holding N's condition as the immediate `1` U takes: N's condition is the constant
    `false` all the same, and its statement's template refuses `1`. -/
theorem reject_otherConst :
    checkFns P (withTerm dpsRec.symbol 1 (.base (.br (.imm 1 1) 2 3)))
      [{ dpsRec with values := dpsRec.values.map fun (v, src) => if v = 1 then (v, .imm 1 1) else (v, src) }] =
      false := by
  decide +kernel

/-- N's `goto` against a U `jump` to another block than the one that carries the target: refused. -/
theorem reject_otherTarget : checkFns P (withTerm dpsRec.symbol 3 (.base (.jump 2))) [dpsRec] = false := by
  decide +kernel

/-! ## Bases -/

/-- The blocks the checker reads of `dynamic_payload_size`. -/
def dpsBlks : List BlockSh :=
  match shapeOf P irU.module [dpsRec] dpsRec with
  | some sh => sh.blks
  | none => []

/-- The blocks the finder gives: the entry, the side taken, the block it goes to. -/
theorem dpsBlks_ns : dpsBlks.map (·.n) = [0, 2, 3] := by
  decide +kernel

/-- With block 3's base claiming the value `5` defined (a `u256`), which block 2's exit does not define. -/
def dpsWrongBase : List BlockSh :=
  dpsBlks.map fun bs => if bs.n = 3 then { bs with base := { bs.base with dN := (5, .word 256 false) :: bs.base.dN } }
    else bs

/-- The edge into block 3 does not provide its base: refused. -/
theorem reject_wrongBase : dpsWrongBase.all (blkTermOk P irU.module dpsRec dpsWrongBase) = false := by
  decide +kernel

/-! ## Halting builtins -/

/-- `index_out_of_bounds`'s plan. -/
def ioobRec : FnRec := records.index_out_of_bounds

theorem accept_panicCode : checkFns P irU.module [ioobRec] = true := by
  decide +kernel

theorem indexOutOfBounds_sim : FuncSim P irU.module ioobRec :=
  checkFn_sound accept_panicCode List.mem_cons_self

/-- `Panic` of another code than N's: refused. -/
theorem reject_otherCode :
    checkFns P (withTerm ioobRec.symbol 1 (.revertWord (.imm 32 panicSel) (.imm 256 51))) [ioobRec] = false := by
  decide +kernel

/-- A revert with another selector than `Panic`'s (`Error(string)`'s): refused. -/
theorem reject_otherSelector :
    checkFns P (withTerm ioobRec.symbol 1 (.revertWord (.imm 32 0x08c379a0) (.imm 256 50))) [ioobRec] = false := by
  decide +kernel

/-- `decode_error`'s plan. -/
def deRec : FnRec := records.decode_error

theorem accept_revertEmpty : checkFns P irU.module [deRec] = true := by
  decide +kernel

theorem decodeError_sim : FuncSim P irU.module deRec :=
  checkFn_sound accept_revertEmpty List.mem_cons_self

/-- `evm_revert` of 32 bytes: refused. -/
theorem reject_revertBytes :
    checkFns P (withTerm deRec.symbol 1 (.base (.evmRevert (.imm 256 0) (.imm 256 32)))) [deRec] = false := by
  decide +kernel

/-! ## Functions that never return -/

/-- `index_out_of_bounds` has no `ret`; `dynamic_payload_size` has. -/
theorem noRet_ioob : noRet irU.module ioobRec.symbol = true ∧ noRet irU.module dpsRec.symbol = false := by
  decide +kernel

/-! ## `ReturnWord` -/

/-- A hand plan: `7` held in `v11`. -/
def rvRec : FnRec := { (default : FnRec) with values := [(7, .value 11)] }

/-- `return_value<Sol, u256>`'s block 4 against a U block ending in `t` (by default `evm_return_word v11`), `7` of the
    class `c` at its exit. -/
def rvSh (t : HTerm := .returnWord (.var 11)) (c : Class := .word 256 false) : BlockSh :=
  ⟨4, 4, lib.fn.«<std::evm::effects::Evm as core::contracts::ContractHost>::return_value<std::abi::sol::Sol, u256>».blk_4,
    ⟨4, [], [], t⟩, ⟨[], [], {}⟩, [], ⟨[(7, c)], [11], {}⟩⟩

/-- The block's terminator against U's, with `rvSh t c`. -/
def rvOk (t : HTerm := .returnWord (.var 11)) (c : Class := .word 256 false) : Bool :=
  blkTermOk P irU.module rvRec [rvSh t c] (rvSh t c)

theorem accept_returnWord : rvOk = true := by
  decide +kernel

/-- `evm_return_word` of another operand (a U value, an immediate): refused. -/
theorem reject_returnOther : rvOk (.returnWord (.var 12)) = false ∧ rvOk (.returnWord (.imm 256 0)) = false := by
  decide +kernel

/-- `ReturnWord` of a `u8`: refused. -/
theorem reject_returnU8 : rvOk (c := .word 8 false) = false := by
  decide +kernel

/-! ## Dead prologue objects -/

/-- `irU`'s module with the instructions `is` first in the prologue of the function `g`. -/
def withPro (g : String) (is : List HStmt) : HModule :=
  { irU.module with funcs := irU.module.funcs.map fun f =>
      if f.name == g then
        { f with blocks := f.blocks.map fun blk => if blk.id == 0 then { blk with body := is ++ blk.body } else blk }
      else f }

/-- `v{z} = obj.alloc i256`. -/
def objAlloc (z : Nat) : HStmt := ⟨[(z, .objRef (.int 256))], .objAlloc (.int 256)⟩

/-- `impl_trait_u64__from_word`'s U function: `v2 = trunc v0 i64`, `return v2`. -/
def u64F : HFunc := (irU.module.func? u64Rec.symbol).getD default

/-- A dead object: accepted, the whole plan. -/
theorem accept_deadObj : deadObjs u64F [objAlloc 7] = some [7] ∧
    checkFns P (withPro u64Rec.symbol [objAlloc 7]) [u64Rec] = true := by
  decide +kernel

theorem u64FromWordDead_sim : FuncSim P (withPro u64Rec.symbol [objAlloc 7]) u64Rec :=
  checkFn_sound accept_deadObj.2 List.mem_cons_self

/-- An object a block reads (`return v2`): refused. -/
theorem reject_objRead : deadObjs u64F [objAlloc 2] = none ∧
    checkFns P (withPro u64Rec.symbol [objAlloc 2]) [u64Rec] = false := by
  decide +kernel

/-- An object that is a U parameter (`v0`), and, alone, one that is a parameter no operand reads: refused. -/
theorem reject_objParam : checkFns P (withPro u64Rec.symbol [objAlloc 0]) [u64Rec] = false ∧
    deadObjs { u64F with params := u64F.params ++ [(9, .int 256)] } [objAlloc 9] = none := by
  decide +kernel

/-- The plan claims the object for a slot root: refused. -/
theorem reject_proRoot :
    checkFns P (withPro u64Rec.symbol [objAlloc 7]) [{ u64Rec with prologue := [(0, 7)] }] = false := by
  decide +kernel

/-! ## C11b: block parameters and phis -/

section C11b

private def c11bTypes : Array TypeInfo := #[
  { name := "bool", kind := .bool, storage := none, memory := none, «pinned» := none,
    needsDrop := false, dropGlue := false, dropImpl := none, dynString := false },
  { name := "u256", kind := .int 256 false, storage := none, memory := none, «pinned» := none,
    needsDrop := false, dropGlue := false, dropImpl := none, dynString := false },
  { name := "unit", kind := .tuple #[], storage := none, memory := none, «pinned» := none,
    needsDrop := false, dropGlue := false, dropImpl := none, dynString := false }
]

private def mkVal (ty : TypeId) (d : ValueDef) : ValueInfo :=
  { ty, «mutable» := false, definition := d, name := none }

private def mkBody (paramCount : Nat) (inputs : Array Input) (values : Array ValueInfo)
    (roots : Array RootInfo) (blocks : Array Fe.IR.Block) : Body :=
  { paramCount, inputs, values, roots, blocks, entry := 0, unsafeSplits := #[], drops := none,
    entries := #[], requirements := #[] }

private def mkProg (name : String) (b : Body) : Program :=
  { version := 1, target := default, types := c11bTypes,
    funcs := #[{ name, mayReturn := true, kind := .body .func false false 1 b }],
    contract := default }

private def mkMod (f : HFunc) : HModule :=
  { structs := [], funcs := [f], globals := [], fixedLimit := none }

private def mkRec (sym : String) (params : List ParamRec) (originPs : List Class)
    (blocks : List (Nat × List Nat)) (values : List (Nat × ValSrc)) (roots : List (Nat × RootSrc))
    (stmts : List (Nat × List URange)) (phis : List ((Nat × Nat) × PhiSrc)) : FnRec :=
  { symbol := sym, origin := .body 0 originPs false, params, ret := .word 256 false,
    prologue := [], blocks, helpers := [], values, roots, stmts, phis,
    paramStores := [], edges := [], sides := [], terms := [] }

-- 1. Block parameter phi across branch join
private def bpBody : Body := mkBody 3
  #[⟨.param 0 .memory false, .value 0⟩,
    ⟨.param 1 .memory false, .value 1⟩,
    ⟨.param 2 .memory false, .value 2⟩]
  #[mkVal 0 (.entryParam 0), mkVal 1 (.entryParam 1), mkVal 1 (.entryParam 2),
    mkVal 1 (.blockParam 3 0)]
  #[]
  #[⟨#[], #[], .branch ⟨0, .copy⟩ ⟨1, #[]⟩ ⟨2, #[]⟩⟩,
    ⟨#[], #[], .goto ⟨3, #[⟨1, .copy⟩]⟩⟩,
    ⟨#[], #[], .goto ⟨3, #[⟨2, .copy⟩]⟩⟩,
    ⟨#[3], #[], .«return» (some ⟨3, .copy⟩)⟩]

private def bpProg : Program := mkProg "bp_join" bpBody

private def bpFunc : HFunc :=
  { name := "bp_join", params := [(0, .int 1), (1, .int 256), (2, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [], .base (.br (.var 0) 2 3)⟩,
      ⟨2, [], [], .base (.jump 4)⟩,
      ⟨3, [], [], .base (.jump 4)⟩,
      ⟨4, [⟨30, .int 256, [(.var 1, 2), (.var 2, 3)]⟩], [], .base (.ret [.var 30])⟩
    ] }

private def bpRec : FnRec := mkRec "bp_join"
  [⟨.param 0, .word 1 false⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, .word 256 false⟩]
  [.word 1 false, .word 256 false, .word 256 false]
  [(0, [1]), (1, [2]), (2, [3]), (3, [4])]
  [(0, .value 0), (1, .value 1), (2, .value 2), (3, .value 30)]
  [] [] [((4, 0), .blockParam 3 0)]

theorem accept_bpJoin : checkFns bpProg (mkMod bpFunc) [bpRec] = true := by
  decide +kernel

theorem bpJoin_sim : FuncSim bpProg (mkMod bpFunc) bpRec :=
  checkFn_sound accept_bpJoin List.mem_cons_self

-- 2. Slot phi across branch join
private def slotBody : Body := mkBody 3
  #[⟨.param 0 .memory false, .value 0⟩,
    ⟨.param 1 .memory false, .value 1⟩,
    ⟨.param 2 .memory false, .value 2⟩]
  #[mkVal 0 (.entryParam 0), mkVal 1 (.entryParam 1), mkVal 1 (.entryParam 2),
    mkVal 1 (.statement 3 2)]
  #[⟨.localSlot (some "x"), 1, .memory, true⟩]
  #[⟨#[], #[], .branch ⟨0, .copy⟩ ⟨1, #[]⟩ ⟨2, #[]⟩⟩,
    ⟨#[], #[⟨0, .store ⟨.root 0, #[], 1⟩ ⟨1, .copy⟩⟩], .goto ⟨3, #[]⟩⟩,
    ⟨#[], #[⟨1, .store ⟨.root 0, #[], 1⟩ ⟨2, .copy⟩⟩], .goto ⟨3, #[]⟩⟩,
    ⟨#[], #[⟨2, .define 3 (.load ⟨.root 0, #[], 1⟩ .copy)⟩], .«return» (some ⟨3, .copy⟩)⟩]

private def slotProg : Program := mkProg "slot_join" slotBody

private def slotFunc : HFunc :=
  { name := "slot_join", params := [(0, .int 1), (1, .int 256), (2, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [], .base (.br (.var 0) 2 3)⟩,
      ⟨2, [], [], .base (.jump 4)⟩,
      ⟨3, [], [], .base (.jump 4)⟩,
      ⟨4, [⟨30, .int 256, [(.var 1, 2), (.var 2, 3)]⟩], [], .base (.ret [.var 30])⟩
    ] }

private def slotRec : FnRec := mkRec "slot_join"
  [⟨.param 0, .word 1 false⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, .word 256 false⟩]
  [.word 1 false, .word 256 false, .word 256 false]
  [(0, [1]), (1, [2]), (2, [3]), (3, [4])]
  [(0, .value 0), (1, .value 1), (2, .value 2), (3, .value 30)]
  [(0, .ssa)]
  [(0, [⟨2, 0, 0⟩]), (1, [⟨3, 0, 0⟩]), (2, [⟨4, 0, 0⟩])]
  [((4, 0), .slot 0)]

theorem accept_slotJoin : checkFns slotProg (mkMod slotFunc) [slotRec] = true := by
  decide +kernel

theorem slotJoin_sim : FuncSim slotProg (mkMod slotFunc) slotRec :=
  checkFn_sound accept_slotJoin List.mem_cons_self

-- 3. Erased block param with no U phi
private def erasedBody : Body := mkBody 3
  #[⟨.param 0 .memory false, .value 0⟩,
    ⟨.param 1 .memory false, .value 1⟩,
    ⟨.param 2 .memory false, .value 2⟩]
  #[mkVal 0 (.entryParam 0), mkVal 1 (.entryParam 1), mkVal 1 (.entryParam 2),
    mkVal 2 (.statement 0 0), mkVal 2 (.blockParam 3 0), mkVal 1 (.blockParam 3 1)]
  #[]
  #[⟨#[], #[⟨0, .define 3 (.«const» (.value .unit))⟩], .branch ⟨0, .copy⟩ ⟨1, #[]⟩ ⟨2, #[]⟩⟩,
    ⟨#[], #[], .goto ⟨3, #[⟨3, .copy⟩, ⟨1, .copy⟩]⟩⟩,
    ⟨#[], #[], .goto ⟨3, #[⟨3, .copy⟩, ⟨2, .copy⟩]⟩⟩,
    ⟨#[4, 5], #[], .«return» (some ⟨5, .copy⟩)⟩]

private def erasedProg : Program := mkProg "erased_param" erasedBody

private def erasedFunc : HFunc :=
  { name := "erased_param", params := [(0, .int 1), (1, .int 256), (2, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [], .base (.br (.var 0) 2 3)⟩,
      ⟨2, [], [], .base (.jump 4)⟩,
      ⟨3, [], [], .base (.jump 4)⟩,
      ⟨4, [⟨30, .int 256, [(.var 1, 2), (.var 2, 3)]⟩], [], .base (.ret [.var 30])⟩
    ] }

private def erasedRec : FnRec := mkRec "erased_param"
  [⟨.param 0, .word 1 false⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, .word 256 false⟩]
  [.word 1 false, .word 256 false, .word 256 false]
  [(0, [1]), (1, [2]), (2, [3]), (3, [4])]
  [(0, .value 0), (1, .value 1), (2, .value 2), (3, .erased), (4, .erased), (5, .value 30)]
  [] [(0, [⟨1, 0, 0⟩])] [((4, 0), .blockParam 3 1)]

theorem accept_erasedParam : checkFns erasedProg (mkMod erasedFunc) [erasedRec] = true := by
  decide +kernel

theorem erasedParam_sim : FuncSim erasedProg (mkMod erasedFunc) erasedRec :=
  checkFn_sound accept_erasedParam List.mem_cons_self

-- 4. Multiple phis (2 blockParam phis + 1 slot phi) and goto with multiple args
private def multiBody : Body := mkBody 3
  #[⟨.param 0 .memory false, .value 0⟩,
    ⟨.param 1 .memory false, .value 1⟩,
    ⟨.param 2 .memory false, .value 2⟩]
  #[mkVal 0 (.entryParam 0), mkVal 1 (.entryParam 1), mkVal 1 (.entryParam 2),
    mkVal 1 (.blockParam 3 0), mkVal 1 (.blockParam 3 1), mkVal 1 (.statement 3 2)]
  #[⟨.localSlot (some "s"), 1, .memory, true⟩]
  #[⟨#[], #[], .branch ⟨0, .copy⟩ ⟨1, #[]⟩ ⟨2, #[]⟩⟩,
    ⟨#[], #[⟨0, .store ⟨.root 0, #[], 1⟩ ⟨1, .copy⟩⟩], .goto ⟨3, #[⟨1, .copy⟩, ⟨2, .copy⟩]⟩⟩,
    ⟨#[], #[⟨1, .store ⟨.root 0, #[], 1⟩ ⟨2, .copy⟩⟩], .goto ⟨3, #[⟨2, .copy⟩, ⟨1, .copy⟩]⟩⟩,
    ⟨#[3, 4], #[⟨2, .define 5 (.load ⟨.root 0, #[], 1⟩ .copy)⟩], .«return» (some ⟨4, .copy⟩)⟩]

private def multiProg : Program := mkProg "multi_phi" multiBody

private def multiFunc : HFunc :=
  { name := "multi_phi", params := [(0, .int 1), (1, .int 256), (2, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [], .base (.br (.var 0) 2 3)⟩,
      ⟨2, [], [], .base (.jump 4)⟩,
      ⟨3, [], [], .base (.jump 4)⟩,
      ⟨4, [⟨30, .int 256, [(.var 1, 2), (.var 2, 3)]⟩,
           ⟨31, .int 256, [(.var 2, 2), (.var 1, 3)]⟩,
           ⟨32, .int 256, [(.var 1, 2), (.var 2, 3)]⟩], [], .base (.ret [.var 31])⟩
    ] }

private def multiRec : FnRec := mkRec "multi_phi"
  [⟨.param 0, .word 1 false⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, .word 256 false⟩]
  [.word 1 false, .word 256 false, .word 256 false]
  [(0, [1]), (1, [2]), (2, [3]), (3, [4])]
  [(0, .value 0), (1, .value 1), (2, .value 2), (3, .value 30), (4, .value 31), (5, .value 32)]
  [(0, .ssa)]
  [(0, [⟨2, 0, 0⟩]), (1, [⟨3, 0, 0⟩]), (2, [⟨4, 0, 0⟩])]
  [((4, 0), .blockParam 3 0), ((4, 1), .blockParam 3 1), ((4, 2), .slot 0)]

theorem accept_multiPhiGotoArgs : checkFns multiProg (mkMod multiFunc) [multiRec] = true := by
  decide +kernel

theorem multiPhiGotoArgs_sim : FuncSim multiProg (mkMod multiFunc) multiRec :=
  checkFn_sound accept_multiPhiGotoArgs List.mem_cons_self

-- 5. Refused: mismatched incoming edge operand
private def bpMismatchFunc : HFunc :=
  { bpFunc with blocks := bpFunc.blocks.map fun blk =>
      if blk.id == 4 then { blk with phis := [⟨30, .int 256, [(.var 2, 2), (.var 2, 3)]⟩] } else blk }

theorem reject_mismatchedIncoming : checkFns bpProg (mkMod bpMismatchFunc) [bpRec] = false := by
  decide +kernel

-- 6. Refused: missing incoming edge
private def bpMissingFunc : HFunc :=
  { bpFunc with blocks := bpFunc.blocks.map fun blk =>
      if blk.id == 4 then { blk with phis := [⟨30, .int 256, [(.var 1, 2)]⟩] } else blk }

theorem reject_missingIncoming : checkFns bpProg (mkMod bpMissingFunc) [bpRec] = false := by
  decide +kernel

-- 7. Refused: wrong phi class (blockParam passes bool on one edge and u256 on the other; slot stores bool vs u256)
private def wrongClsBody : Body := mkBody 3
  #[⟨.param 0 .memory false, .value 0⟩,
    ⟨.param 1 .memory false, .value 1⟩,
    ⟨.param 2 .memory false, .value 2⟩]
  #[mkVal 0 (.entryParam 0), mkVal 1 (.entryParam 1), mkVal 1 (.entryParam 2),
    mkVal 1 (.blockParam 3 0)]
  #[]
  #[⟨#[], #[], .branch ⟨0, .copy⟩ ⟨1, #[]⟩ ⟨2, #[]⟩⟩,
    ⟨#[], #[], .goto ⟨3, #[⟨0, .copy⟩]⟩⟩,
    ⟨#[], #[], .goto ⟨3, #[⟨2, .copy⟩]⟩⟩,
    ⟨#[3], #[], .«return» (some ⟨3, .copy⟩)⟩]

private def wrongClsFunc : HFunc :=
  { bpFunc with blocks := bpFunc.blocks.map fun blk =>
      if blk.id == 4 then { blk with phis := [⟨30, .int 256, [(.var 0, 2), (.var 2, 3)]⟩] } else blk }

private def wrongSlotClsBody : Body := mkBody 3
  #[⟨.param 0 .memory false, .value 0⟩,
    ⟨.param 1 .memory false, .value 1⟩,
    ⟨.param 2 .memory false, .value 2⟩]
  #[mkVal 0 (.entryParam 0), mkVal 1 (.entryParam 1), mkVal 1 (.entryParam 2),
    mkVal 1 (.statement 3 2)]
  #[⟨.localSlot (some "x"), 1, .memory, true⟩]
  #[⟨#[], #[], .branch ⟨0, .copy⟩ ⟨1, #[]⟩ ⟨2, #[]⟩⟩,
    ⟨#[], #[⟨0, .store ⟨.root 0, #[], 0⟩ ⟨0, .copy⟩⟩], .goto ⟨3, #[]⟩⟩,
    ⟨#[], #[⟨1, .store ⟨.root 0, #[], 1⟩ ⟨2, .copy⟩⟩], .goto ⟨3, #[]⟩⟩,
    ⟨#[], #[⟨2, .define 3 (.load ⟨.root 0, #[], 1⟩ .copy)⟩], .«return» (some ⟨3, .copy⟩)⟩]

private def wrongSlotClsFunc : HFunc :=
  { slotFunc with blocks := slotFunc.blocks.map fun blk =>
      if blk.id == 4 then { blk with phis := [⟨30, .int 256, [(.var 0, 2), (.var 2, 3)]⟩] } else blk }

theorem reject_wrongPhiClass :
    checkFns (mkProg "bp_join" wrongClsBody) (mkMod wrongClsFunc) [bpRec] = false ∧
    checkFns (mkProg "slot_join" wrongSlotClsBody) (mkMod wrongSlotClsFunc) [slotRec] = false := by
  decide +kernel

-- 8. Refused: phi in prologue
private def proPhiFunc : HFunc :=
  { bpFunc with blocks := bpFunc.blocks.map fun blk =>
      if blk.id == 0 then { blk with phis := [⟨99, .int 256, []⟩] } else blk }

theorem reject_phiInPrologue : checkFns bpProg (mkMod proPhiFunc) [bpRec] = false := by
  decide +kernel

-- 9. Refused: PhiSrc.built
private def builtRec : FnRec := { bpRec with phis := [((4, 0), .built (.stmt 0))] }

theorem reject_phiBuilt : checkFns bpProg (mkMod bpFunc) [builtRec] = false := by
  decide +kernel

end C11b

end Fe.Link2.Holder
