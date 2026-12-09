import Fe.Sonatina.Link2.OpsTests

/-!
# Block graphs against hazards (tip T4c7, C11a)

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

end Fe.Link2.Holder
