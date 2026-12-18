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
    ⟨4, [], [], t⟩, ⟨[], [], {}, [], 0, []⟩, [], ⟨[(7, c)], [11], {}, [], 0, []⟩⟩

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

/-! ## C5: helper blocks and multi-U-block chains for checked arithmetic and division -/

section C5

private def c5Types : Array TypeInfo := #[
  { name := "bool", kind := .bool, storage := none, memory := none, «pinned» := none,
    needsDrop := false, dropGlue := false, dropImpl := none, dynString := false },
  { name := "u256", kind := .int 256 false, storage := none, memory := none, «pinned» := none,
    needsDrop := false, dropGlue := false, dropImpl := none, dynString := false },
  { name := "i256", kind := .int 256 true, storage := none, memory := none, «pinned» := none,
    needsDrop := false, dropGlue := false, dropImpl := none, dynString := false },
  { name := "u64", kind := .int 64 false, storage := none, memory := none, «pinned» := none,
    needsDrop := false, dropGlue := false, dropImpl := none, dynString := false },
  { name := "i8", kind := .int 8 true, storage := none, memory := none, «pinned» := none,
    needsDrop := false, dropGlue := false, dropImpl := none, dynString := false }
]

private def mkC5Prog (name : String) (b : Body) : Program :=
  { version := 1, target := default, types := c5Types,
    funcs := #[{ name, mayReturn := true, kind := .body .func false false 1 b }],
    contract := default }

private def mkC5Rec (sym : String) (params : List ParamRec) (originPs : List Class) (retCls : Class)
    (blocks : List (Nat × List Nat)) (helpers : List (Nat × Helper)) (values : List (Nat × ValSrc))
    (stmts : List (Nat × List URange)) (phis : List ((Nat × Nat) × PhiSrc) := [])
    (sides : List (Nat × SiteSrc) := []) : FnRec :=
  { symbol := sym, origin := .body 0 originPs false, params, ret := retCls,
    prologue := [], blocks, helpers, values, roots := [], stmts, phis,
    paramStores := [], edges := [], sides, terms := [] }

private def panic11Term : HTerm := .revertWord (.imm 32 1313373041) (.imm 256 17)
private def panic12Term : HTerm := .revertWord (.imm 32 1313373041) (.imm 256 18)

-- 1. Checked uaddo splitting an N block into [1, 2] with Panic(0x11) helper 9
private def uaddBody : Body := mkBody 2
  #[⟨.param 0 .memory false, .value 0⟩, ⟨.param 1 .memory false, .value 1⟩]
  #[mkVal 1 (.entryParam 0), mkVal 1 (.entryParam 1), mkVal 1 (.statement 0 0)]
  #[]
  #[⟨#[], #[⟨0, .define 2 (.binary (.add .checked) ⟨0, .copy⟩ ⟨1, .copy⟩)⟩], .«return» (some ⟨2, .copy⟩)⟩]

private def uaddProg : Program := mkC5Prog "c5_uadd" uaddBody

private def uaddFunc : HFunc :=
  { name := "c5_uadd", params := [(0, .int 256), (1, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(10, .int 256), (11, .int 1)], .base (.ovf .uaddo (.var 0) (.var 1))⟩],
        .base (.br (.var 11) 9 2)⟩,
      ⟨2, [], [], .base (.ret [.var 10])⟩,
      ⟨9, [], [], panic11Term⟩
    ] }

private def uaddRec : FnRec := mkC5Rec "c5_uadd"
  [⟨.param 0, .word 256 false⟩, ⟨.param 1, .word 256 false⟩]
  [.word 256 false, .word 256 false] (.word 256 false)
  [(0, [1, 2])] [(9, .panic 17)] [(0, .value 0), (1, .value 1), (2, .value 10)] [(0, [⟨1, 0, 1⟩])]

theorem accept_checkedUaddo : checkFns uaddProg (mkMod uaddFunc) [uaddRec] = true := by
  decide +kernel

theorem checkedUaddo_sim : FuncSim uaddProg (mkMod uaddFunc) uaddRec :=
  checkFn_sound accept_checkedUaddo List.mem_cons_self

-- 2. Multiple checked ops (usubo + umulo) in one N block: chain [1, 2, 3]
private def multiOvfBody : Body := mkBody 3
  #[⟨.param 0 .memory false, .value 0⟩, ⟨.param 1 .memory false, .value 1⟩, ⟨.param 2 .memory false, .value 2⟩]
  #[mkVal 1 (.entryParam 0), mkVal 1 (.entryParam 1), mkVal 1 (.entryParam 2),
    mkVal 1 (.statement 0 0), mkVal 1 (.statement 0 1)]
  #[]
  #[⟨#[], #[⟨0, .define 3 (.binary (.sub .checked) ⟨0, .copy⟩ ⟨1, .copy⟩)⟩,
            ⟨1, .define 4 (.binary (.mul .checked) ⟨3, .copy⟩ ⟨2, .copy⟩)⟩], .«return» (some ⟨4, .copy⟩)⟩]

private def multiOvfProg : Program := mkC5Prog "c5_multi_ovf" multiOvfBody

private def multiOvfFunc : HFunc :=
  { name := "c5_multi_ovf", params := [(0, .int 256), (1, .int 256), (2, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(10, .int 256), (11, .int 1)], .base (.ovf .usubo (.var 0) (.var 1))⟩],
        .base (.br (.var 11) 9 2)⟩,
      ⟨2, [], [⟨[(12, .int 256), (13, .int 1)], .base (.ovf .umulo (.var 10) (.var 2))⟩],
        .base (.br (.var 13) 9 3)⟩,
      ⟨3, [], [], .base (.ret [.var 12])⟩,
      ⟨9, [], [], panic11Term⟩
    ] }

private def multiOvfRec : FnRec := mkC5Rec "c5_multi_ovf"
  [⟨.param 0, .word 256 false⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, .word 256 false⟩]
  [.word 256 false, .word 256 false, .word 256 false] (.word 256 false)
  [(0, [1, 2, 3])] [(9, .panic 17)]
  [(0, .value 0), (1, .value 1), (2, .value 2), (3, .value 10), (4, .value 12)]
  [(0, [⟨1, 0, 1⟩]), (1, [⟨2, 0, 1⟩])]

theorem accept_checkedUsuboUmulo : checkFns multiOvfProg (mkMod multiOvfFunc) [multiOvfRec] = true := by
  decide +kernel

theorem checkedUsuboUmulo_sim : FuncSim multiOvfProg (mkMod multiOvfFunc) multiOvfRec :=
  checkFn_sound accept_checkedUsuboUmulo List.mem_cons_self

-- 3. Signed checked arithmetic (saddo, ssubo, smulo at narrow i8)
private def signedOvfBody : Body := mkBody 3
  #[⟨.param 0 .memory false, .value 0⟩, ⟨.param 1 .memory false, .value 1⟩, ⟨.param 2 .memory false, .value 2⟩]
  #[mkVal 4 (.entryParam 0), mkVal 4 (.entryParam 1), mkVal 4 (.entryParam 2),
    mkVal 4 (.statement 0 0), mkVal 4 (.statement 0 1), mkVal 4 (.statement 0 2)]
  #[]
  #[⟨#[], #[⟨0, .define 3 (.binary (.add .checked) ⟨0, .copy⟩ ⟨1, .copy⟩)⟩,
            ⟨1, .define 4 (.binary (.sub .checked) ⟨3, .copy⟩ ⟨2, .copy⟩)⟩,
            ⟨2, .define 5 (.binary (.mul .checked) ⟨4, .copy⟩ ⟨1, .copy⟩)⟩], .«return» (some ⟨5, .copy⟩)⟩]

private def signedOvfProg : Program := mkC5Prog "c5_signed_ovf" signedOvfBody

private def signedOvfFunc : HFunc :=
  { name := "c5_signed_ovf", params := [(0, .int 8), (1, .int 8), (2, .int 8)], rets := [.int 8],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(10, .int 8), (11, .int 1)], .base (.ovf .saddo (.var 0) (.var 1))⟩],
        .base (.br (.var 11) 9 2)⟩,
      ⟨2, [], [⟨[(12, .int 8), (13, .int 1)], .base (.ovf .ssubo (.var 10) (.var 2))⟩],
        .base (.br (.var 13) 9 3)⟩,
      ⟨3, [], [⟨[(14, .int 8), (15, .int 1)], .base (.ovf .smulo (.var 12) (.var 1))⟩],
        .base (.br (.var 15) 9 4)⟩,
      ⟨4, [], [], .base (.ret [.var 14])⟩,
      ⟨9, [], [], panic11Term⟩
    ] }

private def signedOvfRec : FnRec := mkC5Rec "c5_signed_ovf"
  [⟨.param 0, .word 8 true⟩, ⟨.param 1, .word 8 true⟩, ⟨.param 2, .word 8 true⟩]
  [.word 8 true, .word 8 true, .word 8 true] (.word 8 true)
  [(0, [1, 2, 3, 4])] [(9, .panic 17)]
  [(0, .value 0), (1, .value 1), (2, .value 2), (3, .value 10), (4, .value 12), (5, .value 14)]
  [(0, [⟨1, 0, 1⟩]), (1, [⟨2, 0, 1⟩]), (2, [⟨3, 0, 1⟩])]

theorem accept_checkedSigned : checkFns signedOvfProg (mkMod signedOvfFunc) [signedOvfRec] = true := by
  decide +kernel

theorem checkedSigned_sim : FuncSim signedOvfProg (mkMod signedOvfFunc) signedOvfRec :=
  checkFn_sound accept_checkedSigned List.mem_cons_self

-- 4. Multi-U-block chain [2, 6] jumping into a C11b phi block (verifying prev = 6 = exitU)
private def chainPhiBody : Body := mkBody 3
  #[⟨.param 0 .memory false, .value 0⟩, ⟨.param 1 .memory false, .value 1⟩, ⟨.param 2 .memory false, .value 2⟩]
  #[mkVal 0 (.entryParam 0), mkVal 1 (.entryParam 1), mkVal 1 (.entryParam 2),
    mkVal 1 (.statement 1 0), mkVal 1 (.blockParam 3 0)]
  #[]
  #[⟨#[], #[], .branch ⟨0, .copy⟩ ⟨1, #[]⟩ ⟨2, #[]⟩⟩,
    ⟨#[], #[⟨0, .define 3 (.binary (.sub .checked) ⟨1, .copy⟩ ⟨2, .copy⟩)⟩], .goto ⟨3, #[⟨3, .copy⟩]⟩⟩,
    ⟨#[], #[], .goto ⟨3, #[⟨2, .copy⟩]⟩⟩,
    ⟨#[4], #[], .«return» (some ⟨4, .copy⟩)⟩]

private def chainPhiProg : Program := mkC5Prog "c5_chain_phi" chainPhiBody

private def chainPhiFunc : HFunc :=
  { name := "c5_chain_phi", params := [(0, .int 1), (1, .int 256), (2, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [], .base (.br (.var 0) 2 3)⟩,
      ⟨2, [], [⟨[(10, .int 256), (11, .int 1)], .base (.ovf .usubo (.var 1) (.var 2))⟩],
        .base (.br (.var 11) 9 6)⟩,
      ⟨6, [], [], .base (.jump 4)⟩,
      ⟨3, [], [], .base (.jump 4)⟩,
      ⟨4, [⟨30, .int 256, [(.var 10, 6), (.var 2, 3)]⟩], [], .base (.ret [.var 30])⟩,
      ⟨9, [], [], panic11Term⟩
    ] }

private def chainPhiRec : FnRec := mkC5Rec "c5_chain_phi"
  [⟨.param 0, .word 1 false⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, .word 256 false⟩]
  [.word 1 false, .word 256 false, .word 256 false] (.word 256 false)
  [(0, [1]), (1, [2, 6]), (2, [3]), (3, [4])] [(9, .panic 17)]
  [(0, .value 0), (1, .value 1), (2, .value 2), (3, .value 10), (4, .value 30)]
  [(0, [⟨2, 0, 1⟩])] [((4, 0), .blockParam 3 0)]

theorem accept_chainIntoPhi : checkFns chainPhiProg (mkMod chainPhiFunc) [chainPhiRec] = true := by
  decide +kernel

theorem chainIntoPhi_sim : FuncSim chainPhiProg (mkMod chainPhiFunc) chainPhiRec :=
  checkFn_sound accept_chainIntoPhi List.mem_cons_self

-- 5. Wrapping div and rem followed by uaddo in one N block: [1, 2, 3, 4]
private def divRemBody : Body := mkBody 2
  #[⟨.param 0 .memory false, .value 0⟩, ⟨.param 1 .memory false, .value 1⟩]
  #[mkVal 1 (.entryParam 0), mkVal 1 (.entryParam 1),
    mkVal 1 (.statement 0 0), mkVal 1 (.statement 0 1), mkVal 1 (.statement 0 2)]
  #[]
  #[⟨#[], #[⟨0, .define 2 (.binary (.div .wrapping) ⟨0, .copy⟩ ⟨1, .copy⟩)⟩,
            ⟨1, .define 3 (.binary .rem ⟨2, .copy⟩ ⟨1, .copy⟩)⟩,
            ⟨2, .define 4 (.binary (.add .checked) ⟨3, .copy⟩ ⟨1, .copy⟩)⟩], .«return» (some ⟨4, .copy⟩)⟩]

private def divRemProg : Program := mkC5Prog "c5_divrem" divRemBody

private def divRemFunc : HFunc :=
  { name := "c5_divrem", params := [(0, .int 256), (1, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(10, .int 1)], .base (.cmp .eq (.var 1) (.imm 256 0))⟩], .base (.br (.var 10) 8 2)⟩,
      ⟨2, [], [⟨[(11, .int 256)], .base (.bin .evmUdiv (.var 0) (.var 1))⟩,
               ⟨[(12, .int 1)], .base (.cmp .eq (.var 1) (.imm 256 0))⟩], .base (.br (.var 12) 8 3)⟩,
      ⟨3, [], [⟨[(13, .int 256)], .base (.bin .evmUmod (.var 11) (.var 1))⟩,
               ⟨[(14, .int 256), (15, .int 1)], .base (.ovf .uaddo (.var 13) (.var 1))⟩],
        .base (.br (.var 15) 9 4)⟩,
      ⟨4, [], [], .base (.ret [.var 14])⟩,
      ⟨8, [], [], panic12Term⟩,
      ⟨9, [], [], panic11Term⟩
    ] }

private def divRemRec : FnRec := mkC5Rec "c5_divrem"
  [⟨.param 0, .word 256 false⟩, ⟨.param 1, .word 256 false⟩]
  [.word 256 false, .word 256 false] (.word 256 false)
  [(0, [1, 2, 3, 4])] [(8, .panic 18), (9, .panic 17)]
  [(0, .value 0), (1, .value 1), (2, .value 11), (3, .value 13), (4, .value 14)]
  [(0, [⟨1, 0, 1⟩, ⟨2, 0, 1⟩]), (1, [⟨2, 1, 2⟩, ⟨3, 0, 1⟩]), (2, [⟨3, 1, 2⟩])]

theorem accept_divRem : checkFns divRemProg (mkMod divRemFunc) [divRemRec] = true := by
  decide +kernel

theorem divRem_sim : FuncSim divRemProg (mkMod divRemFunc) divRemRec :=
  checkFn_sound accept_divRem List.mem_cons_self

-- 6. Checked signed division with r.sides middle block uMid = 5
private def divChkBody : Body := mkBody 2
  #[⟨.param 0 .memory false, .value 0⟩, ⟨.param 1 .memory false, .value 1⟩]
  #[mkVal 2 (.entryParam 0), mkVal 2 (.entryParam 1), mkVal 2 (.statement 0 0)]
  #[]
  #[⟨#[], #[⟨0, .define 2 (.binary (.div .checked) ⟨0, .copy⟩ ⟨1, .copy⟩)⟩], .«return» (some ⟨2, .copy⟩)⟩]

private def divChkProg : Program := mkC5Prog "c5_divchk" divChkBody

private def divChkFunc : HFunc :=
  { name := "c5_divchk", params := [(0, .int 256), (1, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(10, .int 1)], .base (.cmp .eq (.var 1) (.imm 256 0))⟩], .base (.br (.var 10) 8 5)⟩,
      ⟨5, [], [⟨[(11, .int 256), (12, .int 1)], .divOvf .sdivo (.var 0) (.var 1)⟩],
        .base (.br (.var 12) 9 2)⟩,
      ⟨2, [], [], .base (.ret [.var 11])⟩,
      ⟨8, [], [], panic12Term⟩,
      ⟨9, [], [], panic11Term⟩
    ] }

private def divChkRec : FnRec := mkC5Rec "c5_divchk"
  [⟨.param 0, .word 256 true⟩, ⟨.param 1, .word 256 true⟩]
  [.word 256 true, .word 256 true] (.word 256 true)
  [(0, [1, 2])] [(8, .panic 18), (9, .panic 17)]
  [(0, .value 0), (1, .value 1), (2, .value 11)]
  [(0, [⟨1, 0, 1⟩, ⟨5, 0, 1⟩])] [] [(5, .stmt 0)]

theorem accept_divChecked : checkFns divChkProg (mkMod divChkFunc) [divChkRec] = true := by
  decide +kernel

theorem divChecked_sim : FuncSim divChkProg (mkMod divChkFunc) divChkRec :=
  checkFn_sound accept_divChecked List.mem_cons_self

-- 7. Negative tests
theorem reject_wrongPanicCode :
    checkFns uaddProg (mkMod { uaddFunc with blocks := uaddFunc.blocks.map fun b =>
      if b.id == 9 then { b with term := panic12Term } else b }) [uaddRec] = false ∧
    checkFns uaddProg (mkMod uaddFunc) [{ uaddRec with helpers := [(9, .panic 18)] }] = false := by
  decide +kernel

theorem reject_wrongPanicSel :
    checkFns uaddProg (mkMod { uaddFunc with blocks := uaddFunc.blocks.map fun b =>
      if b.id == 9 then { b with term := .revertWord (.imm 32 0xdeadbeef) (.imm 256 17) } else b })
      [uaddRec] = false := by
  decide +kernel

theorem reject_swappedBranches :
    checkFns uaddProg (mkMod { uaddFunc with blocks := uaddFunc.blocks.map fun b =>
      if b.id == 1 then { b with term := .base (.br (.var 11) 2 9) } else b }) [uaddRec] = false := by
  decide +kernel

theorem reject_contOrHelperPhi :
    checkFns uaddProg (mkMod { uaddFunc with blocks := uaddFunc.blocks.map fun b =>
      if b.id == 2 then { b with phis := [⟨20, .int 256, []⟩] } else b }) [uaddRec] = false ∧
    checkFns uaddProg (mkMod { uaddFunc with blocks := uaddFunc.blocks.map fun b =>
      if b.id == 9 then { b with phis := [⟨20, .int 256, []⟩] } else b }) [uaddRec] = false := by
  decide +kernel

theorem reject_helperReturnsOrHasBody :
    checkFns uaddProg (mkMod { uaddFunc with blocks := uaddFunc.blocks.map fun b =>
      if b.id == 9 then { b with term := .base (.ret []) } else b }) [uaddRec] = false ∧
    checkFns uaddProg (mkMod { uaddFunc with blocks := uaddFunc.blocks.map fun b =>
      if b.id == 9 then { b with body := [⟨[(20, .int 256)], .base (.bin .add (.var 0) (.var 1))⟩] } else b })
      [uaddRec] = false := by
  decide +kernel

theorem reject_signednessMismatch :
    checkFns uaddProg (mkMod { uaddFunc with blocks := uaddFunc.blocks.map fun b =>
      if b.id == 1 then { b with body := [⟨[(10, .int 256), (11, .int 1)], .base (.ovf .saddo (.var 0) (.var 1))⟩] }
      else b }) [uaddRec] = false ∧
    checkFns (mkC5Prog "c5_uadd" { uaddBody with
      values := #[mkVal 2 (.entryParam 0), mkVal 2 (.entryParam 1), mkVal 2 (.statement 0 0)] })
      (mkMod uaddFunc)
      [mkC5Rec "c5_uadd" [⟨.param 0, .word 256 true⟩, ⟨.param 1, .word 256 true⟩]
        [.word 256 true, .word 256 true] (.word 256 true)
        [(0, [1, 2])] [(9, .panic 17)] [(0, .value 0), (1, .value 1), (2, .value 10)] [(0, [⟨1, 0, 1⟩])]] = false := by
  decide +kernel

theorem reject_unclaimedSide :
    checkFns uaddProg (mkMod uaddFunc) [{ uaddRec with sides := [(99, .stmt 0)] }] = false := by
  decide +kernel


/-- An `obj.alloc` in the prologue read only in an unreachable block behind constant `br 1.i1`: accepted. -/
private def proDeadBody (b : Bool) : Body := mkBody 1
  #[⟨.param 0 .memory false, .value 0⟩]
  #[mkVal 1 (.entryParam 0), mkVal 0 (.statement 0 0), mkVal 1 (.statement 1 0)]
  #[]
  #[⟨#[], #[⟨0, .define 1 (.const (.value (.bool 0 b)))⟩], .branch ⟨1, .copy⟩ ⟨1, #[]⟩ ⟨2, #[]⟩⟩,
    ⟨#[], #[], .«return» (some ⟨0, .copy⟩)⟩,
    ⟨#[], #[], .«return» (some ⟨2, .copy⟩)⟩]

private def proDeadProg (b : Bool) : Program := mkC5Prog "pro_dead" (proDeadBody b)

private def proDeadFunc (cond : Nat) : HFunc :=
  { name := "pro_dead", params := [(0, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [objAlloc 7], .base (.jump 1)⟩,
      ⟨1, [], [], .base (.br (.imm 1 cond) 2 3)⟩,
      ⟨2, [], [], .base (.ret [.var 0])⟩,
      ⟨3, [], [], .base (.ret [.var 7])⟩
    ] }

private def proDeadRec : FnRec := mkC5Rec "pro_dead"
  [⟨.param 0, .word 256 false⟩] [.word 256 false] (.word 256 false)
  [(0, [1]), (1, [2])] [] [(0, .value 0), (1, .imm 1 1)] [(0, [⟨1, 0, 0⟩])]

theorem accept_deadInDeadBlock :
    checkFns (proDeadProg true) (mkMod (proDeadFunc 1)) [proDeadRec] = true := by
  decide +kernel

theorem proDead_sim : FuncSim (proDeadProg true) (mkMod (proDeadFunc 1)) proDeadRec :=
  checkFn_sound accept_deadInDeadBlock List.mem_cons_self

/-- When the constant branch instead takes the block reading `v7`, `deadObjsIn` refuses it. -/
theorem reject_deadInLiveBlock :
    checkFns (proDeadProg false) (mkMod (proDeadFunc 0))
      [{ proDeadRec with
          blocks := [(0, [1]), (2, [3])],
          values := [(0, .value 0), (1, .imm 1 0), (2, .value 7)] }] = false := by
  decide +kernel

-- 8. checkIndex (Panic(0x32) = 50): 2-inst (`cmp .lt` + `isZero`), `gt` variant, 1-inst (`ge` / swapped `lt`), 0-inst fold
private def c5ArrTypes : Array TypeInfo :=
  c5Types.push
    { name := "[u256; 3]", kind := .array 1 3,
      storage := some ⟨3, none, none, #[false, false, false]⟩, memory := none, «pinned» := none,
      needsDrop := false, dropGlue := false, dropImpl := none, dynString := false }

private def mkC5ArrProg (name : String) (b : Body) : Program :=
  { mkC5Prog name b with types := c5ArrTypes }

private def panic50Term : HTerm := .revertWord (.imm 32 1313373041) (.imm 256 50)

private def chkIdxBody (idx : Index := .value 0) : Body := mkBody 1
  #[⟨.param 0 .memory false, .value 0⟩]
  #[mkVal 1 (.entryParam 0)]
  #[]
  #[⟨#[], #[⟨0, .checkIndex idx 5⟩], .«return» (some ⟨0, .copy⟩)⟩]

private def chkIdxProg : Program := mkC5ArrProg "c5_chkidx" (chkIdxBody)

private def chkIdx2Func : HFunc :=
  { name := "c5_chkidx", params := [(0, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [
        ⟨[(10, .int 1)], .base (.cmp .lt (.var 0) (.imm 256 3))⟩,
        ⟨[(11, .int 1)], .base (.isZero (.var 10))⟩
      ], .base (.br (.var 11) 9 2)⟩,
      ⟨2, [], [], .base (.ret [.var 0])⟩,
      ⟨9, [], [], panic50Term⟩
    ] }

private def chkIdx2Rec : FnRec := mkC5Rec "c5_chkidx"
  [⟨.param 0, .word 256 false⟩] [.word 256 false] (.word 256 false)
  [(0, [1, 2])] [(9, .panic 50)] [(0, .value 0)] [(0, [⟨1, 0, 2⟩])]

theorem accept_chkIdx2 : checkFns chkIdxProg (mkMod chkIdx2Func) [chkIdx2Rec] = true := by
  decide +kernel

theorem chkIdx2_sim : FuncSim chkIdxProg (mkMod chkIdx2Func) chkIdx2Rec :=
  checkFn_sound accept_chkIdx2 List.mem_cons_self

private def chkIdxPreBody : Body := mkBody 1
  #[⟨.param 0 .memory false, .value 0⟩]
  #[mkVal 1 (.entryParam 0), mkVal 1 (.statement 0 0)]
  #[]
  #[⟨#[], #[
      ⟨0, .define 1 (.binary (.add .checked) ⟨0, .copy⟩ ⟨0, .copy⟩)⟩,
      ⟨1, .checkIndex (.value 1) 5⟩
    ], .«return» (some ⟨1, .copy⟩)⟩]

private def chkIdxPreProg : Program := mkC5ArrProg "c5_chkidx_pre" chkIdxPreBody

private def chkIdxPreFunc : HFunc :=
  { name := "c5_chkidx_pre", params := [(0, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(10, .int 256), (11, .int 1)], .base (.ovf .uaddo (.var 0) (.var 0))⟩],
        .base (.br (.var 11) 8 2)⟩,
      ⟨2, [], [
        ⟨[(12, .int 1)], .base (.cmp .gt (.imm 256 3) (.var 10))⟩,
        ⟨[(13, .int 1)], .base (.isZero (.var 12))⟩
      ], .base (.br (.var 13) 9 3)⟩,
      ⟨3, [], [], .base (.ret [.var 10])⟩,
      ⟨8, [], [], panic11Term⟩,
      ⟨9, [], [], panic50Term⟩
    ] }

private def chkIdxPreRec : FnRec := mkC5Rec "c5_chkidx_pre"
  [⟨.param 0, .word 256 false⟩] [.word 256 false] (.word 256 false)
  [(0, [1, 2, 3])] [(8, .panic 17), (9, .panic 50)] [(0, .value 0), (1, .value 10)]
  [(0, [⟨1, 0, 1⟩]), (1, [⟨2, 0, 2⟩])]

theorem accept_chkIdxGtPre : checkFns chkIdxPreProg (mkMod chkIdxPreFunc) [chkIdxPreRec] = true := by
  decide +kernel

theorem chkIdxGtPre_sim : FuncSim chkIdxPreProg (mkMod chkIdxPreFunc) chkIdxPreRec :=
  checkFn_sound accept_chkIdxGtPre List.mem_cons_self

private def chkIdx1GeFunc : HFunc :=
  { chkIdx2Func with
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(10, .int 1)], .base (.cmp .ge (.var 0) (.imm 256 3))⟩], .base (.br (.var 10) 9 2)⟩,
      ⟨2, [], [], .base (.ret [.var 0])⟩,
      ⟨9, [], [], panic50Term⟩
    ] }

private def chkIdx1LtSwapFunc : HFunc :=
  { chkIdx2Func with
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(10, .int 1)], .base (.cmp .lt (.var 0) (.imm 256 3))⟩], .base (.br (.var 10) 2 9)⟩,
      ⟨2, [], [], .base (.ret [.var 0])⟩,
      ⟨9, [], [], panic50Term⟩
    ] }

private def chkIdx1Rec : FnRec := { chkIdx2Rec with stmts := [(0, [⟨1, 0, 1⟩])] }

theorem accept_chkIdx1Ge : checkFns chkIdxProg (mkMod chkIdx1GeFunc) [chkIdx1Rec] = true := by
  decide +kernel

theorem chkIdx1Ge_sim : FuncSim chkIdxProg (mkMod chkIdx1GeFunc) chkIdx1Rec :=
  checkFn_sound accept_chkIdx1Ge List.mem_cons_self

theorem accept_chkIdx1LtSwap : checkFns chkIdxProg (mkMod chkIdx1LtSwapFunc) [chkIdx1Rec] = true := by
  decide +kernel

theorem chkIdx1LtSwap_sim : FuncSim chkIdxProg (mkMod chkIdx1LtSwapFunc) chkIdx1Rec :=
  checkFn_sound accept_chkIdx1LtSwap List.mem_cons_self

private def chkIdx0Prog : Program := mkC5ArrProg "c5_chkidx0" (chkIdxBody (.const 2))
private def chkIdx0ValBody : Body := mkBody 1
  #[⟨.param 0 .memory false, .value 0⟩]
  #[mkVal 1 (.entryParam 0), mkVal 1 (.statement 0 0)]
  #[]
  #[⟨#[], #[
      ⟨0, .define 1 (.const (.value (.int 1 ⟨2⟩)))⟩,
      ⟨1, .checkIndex (.value 1) 5⟩
    ], .«return» (some ⟨0, .copy⟩)⟩]

private def chkIdx0ValProg : Program := mkC5ArrProg "c5_chkidx0v" chkIdx0ValBody

private def chkIdx0Func (name : String) : HFunc :=
  { name, params := [(0, .int 256)], rets := [.int 256],
    blocks := [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .base (.ret [.var 0])⟩] }

private def chkIdx0Rec : FnRec := mkC5Rec "c5_chkidx0"
  [⟨.param 0, .word 256 false⟩] [.word 256 false] (.word 256 false)
  [(0, [1])] [] [(0, .value 0)] [(0, [⟨1, 0, 0⟩])]

private def chkIdx0ValRec : FnRec := mkC5Rec "c5_chkidx0v"
  [⟨.param 0, .word 256 false⟩] [.word 256 false] (.word 256 false)
  [(0, [1])] [] [(0, .value 0), (1, .imm 256 2)] [(0, [⟨1, 0, 0⟩]), (1, [⟨1, 0, 0⟩])]

theorem accept_chkIdx0 :
    checkFns chkIdx0Prog (mkMod (chkIdx0Func "c5_chkidx0")) [chkIdx0Rec] = true ∧
    checkFns chkIdx0ValProg (mkMod (chkIdx0Func "c5_chkidx0v")) [chkIdx0ValRec] = true := by
  decide +kernel

theorem chkIdx0_sim : FuncSim chkIdx0Prog (mkMod (chkIdx0Func "c5_chkidx0")) chkIdx0Rec :=
  checkFn_sound accept_chkIdx0.1 List.mem_cons_self

-- Negative tests for checkIndex (wrong panic code, swapped branches, wrong len, clobbered z1/z2, OOB 0-inst)
theorem reject_chkIdxWrongPanic :
    checkFns chkIdxProg (mkMod { chkIdx2Func with blocks := chkIdx2Func.blocks.map fun b =>
      if b.id == 9 then { b with term := panic11Term } else b })
      [{ chkIdx2Rec with helpers := [(9, .panic 17)] }] = false ∧
    checkFns chkIdxProg (mkMod { chkIdx2Func with blocks := chkIdx2Func.blocks.map fun b =>
      if b.id == 9 then { b with term := panic11Term } else b })
      [chkIdx2Rec] = false := by
  decide +kernel

theorem reject_chkIdxSwappedBranches :
    checkFns chkIdxProg (mkMod { chkIdx2Func with blocks := chkIdx2Func.blocks.map fun b =>
      if b.id == 1 then { b with term := .base (.br (.var 11) 2 9) } else b })
      [chkIdx2Rec] = false := by
  decide +kernel

theorem reject_chkIdxWrongLen :
    checkFns chkIdxProg (mkMod { chkIdx2Func with blocks := chkIdx2Func.blocks.map fun b =>
      if b.id == 1 then { b with body := [
        ⟨[(10, .int 1)], .base (.cmp .lt (.var 0) (.imm 256 4))⟩,
        ⟨[(11, .int 1)], .base (.isZero (.var 10))⟩
      ] } else b })
      [chkIdx2Rec] = false := by
  decide +kernel

theorem reject_chkIdxClobberedZ :
    checkFns chkIdxProg (mkMod { chkIdx2Func with blocks := chkIdx2Func.blocks.map fun b =>
      if b.id == 1 then { b with body := [
        ⟨[(0, .int 1)], .base (.cmp .lt (.var 0) (.imm 256 3))⟩,
        ⟨[(11, .int 1)], .base (.isZero (.var 0))⟩
      ] } else b })
      [chkIdx2Rec] = false ∧
    checkFns chkIdxProg (mkMod { chkIdx2Func with blocks := chkIdx2Func.blocks.map fun b =>
      if b.id == 1 then
        { b with
          body := [
            ⟨[(10, .int 1)], .base (.cmp .lt (.var 0) (.imm 256 3))⟩,
            ⟨[(0, .int 1)], .base (.isZero (.var 10))⟩
          ]
          term := .base (.br (.var 0) 9 2) } else b })
      [chkIdx2Rec] = false := by
  decide +kernel

theorem reject_chkIdx0Oob :
    checkFns (mkC5ArrProg "c5_chkidx0" (chkIdxBody (.const 3)))
      (mkMod (chkIdx0Func "c5_chkidx0")) [chkIdx0Rec] = false ∧
    checkFns chkIdx0ValProg (mkMod (chkIdx0Func "c5_chkidx0v"))
      [{ chkIdx0ValRec with values := [(0, .imm 256 3)] }] = false := by
  decide +kernel

end C5

end Fe.Link2.Holder
