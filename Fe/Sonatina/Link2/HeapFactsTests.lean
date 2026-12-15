import Fe.Sonatina.Link2.HeapFacts

/-!
# Tests of the facts about U values (`HeapFacts.lean`)

Each test is decided by the kernel.  The refusals come in two kinds: a fact dropped (`top`), where the result would
depend on something unknown, and `none`, for the statements only the heap rules may run.
-/

namespace Fe.Link2.HeapFactsTests

open Fe.Sonatina Fe.Sonatina.H

/-- `MemBuffer`: a pointer, a length, a capacity. -/
private def structs : List (String × List Ty) :=
  [("buf", [.ptr (.int 8), .int 256, .int 256]), ("pair", [.struct "buf", .int 8])]

/-- A heap block of 64 bytes with its first word written, and an object holding a `pair` of a buffer over it. -/
private def F : AbsU where
  vals := [(1, .ptr 0 0), (2, .int 256 32), (3, .ptr 1 0), (4, .agg [.ptr 0 32, .int 256 4, .int 256 32]),
    (5, .int 1 1), (6, .ptr 1 32)]
  blks := [.heap 64 [(0, 32)],
    .obj 128 [(0, .ptr 0 0), (32, .int 256 64), (64, .top), (96, .int 8 7)]]

/-- The fact of value 9 after `i` defines it at type `ty`, `none` if the step is refused. -/
private def out (i : HInst) (ty : Ty := .int 256) : Option AVal :=
  (factsStep structs F ⟨[(9, ty)], i⟩).map fun F' => F'.op (.var 9)

private def isV (v : AVal) : Option AVal → Bool
  | some w => v.gives [0, 1] w && w.gives [0, 1] v
  | none => false

/-! ## Integers and pointers -/

theorem accept_add : isV (.ptr 0 32) (out (.base (.bin .add (.var 1) (.var 2)))) = true := by decide +kernel

theorem accept_add_comm : isV (.ptr 0 32) (out (.base (.bin .add (.var 2) (.var 1)))) = true := by decide +kernel

theorem accept_fold : isV (.int 256 36) (out (.base (.bin .add (.var 2) (.imm 256 4)))) = true := by decide +kernel

/-- A pointer moved past the end of the address space: no fact. -/
theorem reject_wrap : isV .top (out (.base (.bin .add (.var 1) (.imm 256 (2 ^ 256))))) = true := by decide +kernel

/-- An offset below the block's start: no fact, though the word would be one. -/
theorem reject_below : isV .top (out (.base (.bin .sub (.var 1) (.imm 256 1)))) = true := by decide +kernel

/-- The address of a block is no number: its product, its comparison with 0. -/
theorem reject_mul : isV .top (out (.base (.bin .mul (.var 1) (.imm 256 2)))) = true := by decide +kernel

theorem reject_isZero : isV .top (out (.base (.isZero (.var 1))) (.int 1)) = true := by decide +kernel

theorem accept_lt : isV (.int 1 1) (out (.base (.cmp .lt (.imm 256 4) (.var 2))) (.int 1)) = true := by decide +kernel

theorem accept_select : isV (.ptr 0 0) (out (.base (.select (.var 5) (.var 1) (.var 2)))) = true := by decide +kernel

/-- A result with no fact hides the old one. -/
theorem reject_stale :
    (factsStep structs F ⟨[(2, .int 256)], .base (.evm .caller [])⟩).map (fun F' => isV .top (some (F'.op (.var 2)))) =
      some true := by
  decide +kernel

/-! ## Aggregates and objects -/

theorem accept_extract : isV (.ptr 0 32) (out (.extractConst (.var 4) 0)) = true := by decide +kernel

theorem reject_extract_unknown : isV .top (out (.extractConst (.var 8) 0)) = true := by decide +kernel

theorem accept_proj :
    isV (.ptr 1 32) (out (.objProj (.struct "pair") (.var 3) [.imm 256 0, .imm 256 1]) (.objRef (.int 256))) =
      true := by
  decide +kernel

theorem accept_load_field : isV (.int 256 64) (out (.objLoad (.int 256) (.var 6))) = true := by decide +kernel

theorem accept_load_buf :
    isV (.agg [.ptr 0 0, .int 256 64, .top]) (out (.objLoad (.struct "buf") (.var 3)) (.struct "buf")) = true := by
  decide +kernel

/-- The facts after `v4` is stored over the buffer in the object, then loaded back with what lies after it. -/
private def stored : Option AbsU := factsStep structs F ⟨[], .objStore (.struct "buf") (.var 3) (.var 4)⟩

theorem accept_store :
    (stored.bind fun F' => (factsStep structs F' ⟨[(9, .struct "pair")], .objLoad (.struct "pair") (.var 3)⟩).map
      fun F'' => isV (.agg [.agg [.ptr 0 32, .int 256 4, .int 256 32], .int 8 7]) (some (F''.op (.var 9)))) =
        some true := by
  decide +kernel

/-- What the store covers is gone: the old length is not read back. -/
theorem reject_old_leaf :
    (stored.bind fun F' => (factsStep structs F' ⟨[(9, .int 256)], .objLoad (.int 256) (.var 6)⟩).map
      fun F'' => isV (.int 256 64) (some (F''.op (.var 9)))) = some false := by
  decide +kernel

/-- A store through a reference the facts do not name may reach any object. -/
theorem reject_store_unknown :
    (factsStep structs F ⟨[], .objStore (.int 256) (.var 8) (.var 2)⟩).isNone = true := by decide +kernel

/-- A store into a heap block is no object store. -/
theorem reject_store_heap :
    (factsStep structs F ⟨[], .objStore (.int 256) (.var 1) (.var 2)⟩).isNone = true := by decide +kernel

/-! ## What only the heap rules run -/

theorem reject_malloc : (out (.base (.malloc (.imm 256 32)))).isNone = true := by decide +kernel

theorem reject_mstore :
    (factsStep structs F ⟨[], .base (.mstore (.var 1) (.var 2) (.int 256))⟩).isNone = true := by decide +kernel

theorem reject_mcopy :
    (factsStep structs F ⟨[], .base (.evm .mcopy [.var 1, .var 1, .var 2])⟩).isNone = true := by decide +kernel

theorem reject_call : (factsStep structs F ⟨[], .base (.call "f" [])⟩).isNone = true := by decide +kernel

theorem reject_evmCall :
    (out (.base (.evm .staticCall [.var 2, .var 2, .var 1, .var 2, .var 1, .var 2]))).isNone = true := by decide +kernel

/-! ## Ranges -/

theorem accept_join : covers (addRange 32 64 [(0, 32)]) 0 64 = true := by decide +kernel

theorem accept_bridge : covers (addRange 8 16 [(0, 8), (16, 24)]) 0 24 = true := by decide +kernel

theorem reject_gap : covers (addRange 33 64 [(0, 32)]) 0 64 = false := by decide +kernel

theorem reject_past : covers [(0, 32)] 0 33 = false := by decide +kernel

theorem accept_empty : covers [] 5 5 = true := by decide +kernel

/-! ## Facts across a call -/

/-- The callee's block 0 is the caller's block 1. -/
theorem accept_gives : (AVal.agg [.ptr 1 4, .int 256 3]).gives [1] (.agg [.ptr 0 4, .top]) = true := by decide +kernel

theorem reject_gives_block : (AVal.ptr 0 4).gives [1] (.ptr 0 4) = false := by decide +kernel

theorem reject_gives_offset : (AVal.ptr 1 4).gives [1] (.ptr 0 5) = false := by decide +kernel

theorem reject_gives_top : AVal.top.gives [] (.int 256 0) = false := by decide +kernel

theorem reject_gives_width : (AVal.int 8 1).gives [] (.int 256 1) = false := by decide +kernel

theorem accept_blk : (ABlk.heap 64 [(0, 64)]).gives [] (.heap 64 [(4, 36)]) = true := by decide +kernel

theorem reject_blk_unwritten : (ABlk.heap 64 [(0, 32)]).gives [] (.heap 64 [(0, 36)]) = false := by decide +kernel

theorem reject_blk_length : (ABlk.heap 64 []).gives [] (.heap 32 []) = false := by decide +kernel

theorem reject_blk_kind : (ABlk.heap 64 []).gives [] (.obj 64 []) = false := by decide +kernel

/-- A block its caller does not have gives no fact. -/
theorem reject_rename : isV .top (some ((AVal.ptr 3 0).rename [1])) = true := by decide +kernel

end Fe.Link2.HeapFactsTests
