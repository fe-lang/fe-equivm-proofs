import Fe.Sonatina.Syntax

/-!
# Writes at an immediate address below `64`

The words below `64` hold IR data only between a write at an immediate address below `64` (in the
lowered module, a store of a word terminator) and the end of its block; elsewhere fixed spill slots
may live there (`SpillExec.lean`, `Stmt.slotWrite`).  The checks of the steps that may make such a
write of other statements see it here too (`coalesce_copies`' copy, `Coalesce.lean`).
-/

namespace Fe.Sonatina

/-- The position, among its arguments, of the address at which an EVM operation writes memory: the
    stores, the copies, a call's output buffer. -/
def EvmOp.destArg : EvmOp → Option Nat
  | .mstore | .mstore8 | .mcopy | .calldataCopy | .codeCopy | .returnDataCopy => some 0
  | .extCodeCopy => some 1
  | .call | .callCode => some 5
  | .staticCall | .delegateCall => some 4
  | .address | .balance | .origin | .caller | .callValue | .calldataLoad | .calldataSize
  | .codeSize | .gasPrice | .extCodeSize | .extCodeHash | .returnDataSize | .blockHash | .coinbase
  | .timestamp | .number | .prevRandao | .gasLimit | .chainId | .selfBalance | .baseFee | .blobHash
  | .blobBaseFee | .gas | .codeLoad | .mload | .sload | .sstore | .tload | .tstore | .keccak256
  | .log _ | .create | .create2 | .addMod | .mulMod | .msize => none

/-- The operand at whose address an instruction writes memory, if it names one. -/
def Inst.memDest : Inst → Option Operand
  | .evm op args => op.destArg.bind (args[·]?)
  | .mstore a _ _ | .memzero a _ => some a
  | .bin .. | .cmp .. | .isZero _ | .not _ | .neg _ | .clz _ | .ctz _ | .ovf .. | .sat ..
  | .cast .. | .select .. | .mload .. | .malloc _ | .alloca _ | .symAddr _ | .symSize _
  | .funcPtr _ | .blackBox _ | .insertValue .. | .extractValue .. | .keccakWords _
  | .call .. => none

/-- The statement writes memory at an immediate address below `64`. -/
def Stmt.slotWrite (s : Stmt) : Bool :=
  match s.inst.memDest with
  | some (.imm _ a) => a % 2 ^ 256 < 64
  | _ => false

/-- The byte ranges of fixed slot words. -/
def slotRanges (sl : List Nat) : List (Nat × Nat) := sl.map fun x => (x, x + 32)

/-- A call writes at no immediate address. -/
theorem Stmt.slotWrite_call {s : Stmt} {g : String} {args : List Operand}
    (h : s.inst = .call g args) : s.slotWrite = false := by
  simp [Stmt.slotWrite, h, Inst.memDest]

end Fe.Sonatina
