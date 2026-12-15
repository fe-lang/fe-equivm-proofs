import Fe.Sonatina.Link2.HeapVariants

/-!
# Tests of the variant walk (`HeapVariants.lean`)

A module of two functions shaped as `mapping_slot`'s: `hash` allocates a block, has `put` store its argument in it,
stores a second word itself and hashes both.  Each refusal changes one thing.  The kernel decides them all.
-/

namespace Fe.Link2.HeapVariantsTests

open Fe.Sonatina Fe.Sonatina.H

private def put : HFunc where
  name := "put"
  params := [(0, .ptr (.int 8)), (1, .int 256)]
  rets := []
  blocks := [
    { id := 0, phis := [], body := [⟨[], .base (.mstore (.var 0) (.var 1) (.int 256))⟩], term := .base (.ret []) }]

/-- `hash` with a block of `size` bytes, its second word stored at `at'`, `len` bytes hashed. -/
private def hash (size at' len : Nat) : HFunc where
  name := "hash"
  params := [(0, .int 256), (1, .int 256)]
  rets := [.int 256]
  blocks := [
    { id := 0, phis := [], body := [
        ⟨[(2, .ptr (.int 8))], .base (.malloc (.imm 256 size))⟩,
        ⟨[], .base (.call "put" [.var 2, .var 0])⟩,
        ⟨[(3, .ptr (.int 8))], .base (.bin .add (.var 2) (.imm 256 at'))⟩,
        ⟨[], .base (.mstore (.var 3) (.var 1) (.int 256))⟩,
        ⟨[(4, .int 256)], .base (.evm .keccak256 [.var 2, .imm 256 len])⟩],
      term := .base (.ret [.var 4]) }]

private def U (size at' len : Nat) : HModule := ⟨[], [put, hash size at' len], none, []⟩

/-- `put` into a block of `size` bytes with nothing written. -/
private def putSpec (size : Nat) : HSpec :=
  { symbol := "put", args := [.ptr 0 0, .top], pre := [.heap size []],
    post := some ⟨.top, [.heap size [(0, 32)]]⟩, budget := 0 }

private def hashSpec (budget : Nat) (ret : AVal := .top) : HSpec :=
  { symbol := "hash", args := [.top, .top], pre := [], post := some ⟨ret, []⟩, budget }

theorem accept_put : specOk (U 64 32 64) [] (putSpec 64) = true := by decide +kernel

theorem accept_hash : specOk (U 64 32 64) [putSpec 64] (hashSpec 64) = true := by decide +kernel

/-- A block one byte short: the second store passes its end. -/
theorem reject_short : specOk (U 63 32 63) [putSpec 63] (hashSpec 64) = false := by decide +kernel

/-- A gap between the words: the hash reads a byte nothing wrote. -/
theorem reject_unwritten : specOk (U 96 33 65) [putSpec 96] (hashSpec 96) = false := by decide +kernel

/-- The hash reads past what is written. -/
theorem reject_long : specOk (U 96 32 65) [putSpec 96] (hashSpec 96) = false := by decide +kernel

/-- More heap than promised. -/
theorem reject_budget : specOk (U 64 32 64) [putSpec 64] (hashSpec 63) = false := by decide +kernel

/-- A result the facts do not give. -/
theorem reject_ret : specOk (U 64 32 64) [putSpec 64] (hashSpec 64 (.int 256 0)) = false := by decide +kernel

/-- No variant of `put` for the call. -/
theorem reject_noVariant : specOk (U 64 32 64) [putSpec 32] (hashSpec 64) = false := by decide +kernel

/-- `put` does not write what is claimed. -/
theorem reject_post :
    specOk (U 64 32 64) [] { putSpec 64 with post := some ⟨.top, [.heap 64 [(0, 33)]]⟩ } = false := by decide +kernel

/-- `put` with nothing known of its pointer. -/
theorem reject_pointer :
    specOk (U 64 32 64) [] { putSpec 64 with args := [.top, .top], pre := [], post := some ⟨.top, []⟩ } = false := by
  decide +kernel

/-- The search finds the two variants, and a block too short gives none of `hash`. -/
theorem accept_compute : (computeU (U 64 32 64) "hash" [.top, .top] []).2.specs.length = 2 := by decide +kernel

theorem reject_compute : (computeU (U 63 32 63) "hash" [.top, .top] []).1.toOption.isNone = true := by decide +kernel

end Fe.Link2.HeapVariantsTests
