import Fe.Sonatina.Stage3.Steps.EvmLegSar

/-!
# EVM legalization: `bswap` (`s3/s7b`)

`d.iK = bswap a` (K = 16, 32, 64, 128) is a network of halving steps in the output: for each half `h` from
`K / 2` down to `8`, the two `h`-bit halves of every `2 h`-bit block of the word are exchanged
(`bsStep`: `shr`, `and` with the lane mask, `and`, `shl`, `or`; five statements).  A step reads the bit
`i` of the new word from the bit `i xor h` of the old one, so after all of them the byte `j` is the
byte `K / 8 - 1 - j` of the input: `bswapNat K`.  The bit statements below are per `(K, h)`, the lane
mask a closed numeral the kernel checks.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- A halving step on a word. -/
def bsStep (k h w : Nat) : Nat := ((w >>> h) &&& bsMask k h) ||| ((w &&& bsMask k h) <<< h)

/-- The network. -/
def bsNet (k w : Nat) : Nat := (bsHalves k).foldl (fun w h => bsStep k h w) w

/-- The index a halving step reads. -/
def bsIdx (h i : Nat) : Nat := if i % (2 * h) < h then i + h else i - h

theorem bsMask_bit_16_8 (i : Nat) :
    (bsMask 16 8).testBit i = (decide (i < 16) && decide (i % (2 * 8) < 8)) := by
  by_cases hi : i < 16
  · have : ∀ j < 16, (bsMask 16 8).testBit j = (decide (j < 16) && decide (j % (2 * 8) < 8)) := by
      decide +kernel
    exact this i hi
  · have hlt : bsMask 16 8 < 2 ^ 16 := by decide +kernel
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem bsStep_bit_16_8 (w i : Nat) :
    (bsStep 16 8 w).testBit i = (decide (i < 16) && w.testBit (bsIdx 8 i)) := by
  have hm := bsMask_bit_16_8
  simp only [bsStep, bsIdx, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hm]
  rw [Nat.add_comm 8 i]
  by_cases h2 : i % (2 * 8) < 8
  · rw [if_pos h2]
    generalize w.testBit (i + 8) = a
    generalize w.testBit (i - 8) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)
  · rw [if_neg h2]
    generalize w.testBit (i + 8) = a
    generalize w.testBit (i - 8) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)

theorem bsMask_bit_32_16 (i : Nat) :
    (bsMask 32 16).testBit i = (decide (i < 32) && decide (i % (2 * 16) < 16)) := by
  by_cases hi : i < 32
  · have : ∀ j < 32, (bsMask 32 16).testBit j = (decide (j < 32) && decide (j % (2 * 16) < 16)) := by
      decide +kernel
    exact this i hi
  · have hlt : bsMask 32 16 < 2 ^ 32 := by decide +kernel
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem bsStep_bit_32_16 (w i : Nat) :
    (bsStep 32 16 w).testBit i = (decide (i < 32) && w.testBit (bsIdx 16 i)) := by
  have hm := bsMask_bit_32_16
  simp only [bsStep, bsIdx, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hm]
  rw [Nat.add_comm 16 i]
  by_cases h2 : i % (2 * 16) < 16
  · rw [if_pos h2]
    generalize w.testBit (i + 16) = a
    generalize w.testBit (i - 16) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)
  · rw [if_neg h2]
    generalize w.testBit (i + 16) = a
    generalize w.testBit (i - 16) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)

theorem bsMask_bit_32_8 (i : Nat) :
    (bsMask 32 8).testBit i = (decide (i < 32) && decide (i % (2 * 8) < 8)) := by
  by_cases hi : i < 32
  · have : ∀ j < 32, (bsMask 32 8).testBit j = (decide (j < 32) && decide (j % (2 * 8) < 8)) := by
      decide +kernel
    exact this i hi
  · have hlt : bsMask 32 8 < 2 ^ 32 := by decide +kernel
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem bsStep_bit_32_8 (w i : Nat) :
    (bsStep 32 8 w).testBit i = (decide (i < 32) && w.testBit (bsIdx 8 i)) := by
  have hm := bsMask_bit_32_8
  simp only [bsStep, bsIdx, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hm]
  rw [Nat.add_comm 8 i]
  by_cases h2 : i % (2 * 8) < 8
  · rw [if_pos h2]
    generalize w.testBit (i + 8) = a
    generalize w.testBit (i - 8) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)
  · rw [if_neg h2]
    generalize w.testBit (i + 8) = a
    generalize w.testBit (i - 8) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)

theorem bsMask_bit_64_32 (i : Nat) :
    (bsMask 64 32).testBit i = (decide (i < 64) && decide (i % (2 * 32) < 32)) := by
  by_cases hi : i < 64
  · have : ∀ j < 64, (bsMask 64 32).testBit j = (decide (j < 64) && decide (j % (2 * 32) < 32)) := by
      decide +kernel
    exact this i hi
  · have hlt : bsMask 64 32 < 2 ^ 64 := by decide +kernel
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem bsStep_bit_64_32 (w i : Nat) :
    (bsStep 64 32 w).testBit i = (decide (i < 64) && w.testBit (bsIdx 32 i)) := by
  have hm := bsMask_bit_64_32
  simp only [bsStep, bsIdx, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hm]
  rw [Nat.add_comm 32 i]
  by_cases h2 : i % (2 * 32) < 32
  · rw [if_pos h2]
    generalize w.testBit (i + 32) = a
    generalize w.testBit (i - 32) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)
  · rw [if_neg h2]
    generalize w.testBit (i + 32) = a
    generalize w.testBit (i - 32) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)

theorem bsMask_bit_64_16 (i : Nat) :
    (bsMask 64 16).testBit i = (decide (i < 64) && decide (i % (2 * 16) < 16)) := by
  by_cases hi : i < 64
  · have : ∀ j < 64, (bsMask 64 16).testBit j = (decide (j < 64) && decide (j % (2 * 16) < 16)) := by
      decide +kernel
    exact this i hi
  · have hlt : bsMask 64 16 < 2 ^ 64 := by decide +kernel
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem bsStep_bit_64_16 (w i : Nat) :
    (bsStep 64 16 w).testBit i = (decide (i < 64) && w.testBit (bsIdx 16 i)) := by
  have hm := bsMask_bit_64_16
  simp only [bsStep, bsIdx, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hm]
  rw [Nat.add_comm 16 i]
  by_cases h2 : i % (2 * 16) < 16
  · rw [if_pos h2]
    generalize w.testBit (i + 16) = a
    generalize w.testBit (i - 16) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)
  · rw [if_neg h2]
    generalize w.testBit (i + 16) = a
    generalize w.testBit (i - 16) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)

theorem bsMask_bit_64_8 (i : Nat) :
    (bsMask 64 8).testBit i = (decide (i < 64) && decide (i % (2 * 8) < 8)) := by
  by_cases hi : i < 64
  · have : ∀ j < 64, (bsMask 64 8).testBit j = (decide (j < 64) && decide (j % (2 * 8) < 8)) := by
      decide +kernel
    exact this i hi
  · have hlt : bsMask 64 8 < 2 ^ 64 := by decide +kernel
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem bsStep_bit_64_8 (w i : Nat) :
    (bsStep 64 8 w).testBit i = (decide (i < 64) && w.testBit (bsIdx 8 i)) := by
  have hm := bsMask_bit_64_8
  simp only [bsStep, bsIdx, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hm]
  rw [Nat.add_comm 8 i]
  by_cases h2 : i % (2 * 8) < 8
  · rw [if_pos h2]
    generalize w.testBit (i + 8) = a
    generalize w.testBit (i - 8) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)
  · rw [if_neg h2]
    generalize w.testBit (i + 8) = a
    generalize w.testBit (i - 8) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)

theorem bsMask_bit_128_64 (i : Nat) :
    (bsMask 128 64).testBit i = (decide (i < 128) && decide (i % (2 * 64) < 64)) := by
  by_cases hi : i < 128
  · have : ∀ j < 128, (bsMask 128 64).testBit j = (decide (j < 128) && decide (j % (2 * 64) < 64)) := by
      decide +kernel
    exact this i hi
  · have hlt : bsMask 128 64 < 2 ^ 128 := by decide +kernel
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem bsStep_bit_128_64 (w i : Nat) :
    (bsStep 128 64 w).testBit i = (decide (i < 128) && w.testBit (bsIdx 64 i)) := by
  have hm := bsMask_bit_128_64
  simp only [bsStep, bsIdx, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hm]
  rw [Nat.add_comm 64 i]
  by_cases h2 : i % (2 * 64) < 64
  · rw [if_pos h2]
    generalize w.testBit (i + 64) = a
    generalize w.testBit (i - 64) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)
  · rw [if_neg h2]
    generalize w.testBit (i + 64) = a
    generalize w.testBit (i - 64) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)

theorem bsMask_bit_128_32 (i : Nat) :
    (bsMask 128 32).testBit i = (decide (i < 128) && decide (i % (2 * 32) < 32)) := by
  by_cases hi : i < 128
  · have : ∀ j < 128, (bsMask 128 32).testBit j = (decide (j < 128) && decide (j % (2 * 32) < 32)) := by
      decide +kernel
    exact this i hi
  · have hlt : bsMask 128 32 < 2 ^ 128 := by decide +kernel
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem bsStep_bit_128_32 (w i : Nat) :
    (bsStep 128 32 w).testBit i = (decide (i < 128) && w.testBit (bsIdx 32 i)) := by
  have hm := bsMask_bit_128_32
  simp only [bsStep, bsIdx, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hm]
  rw [Nat.add_comm 32 i]
  by_cases h2 : i % (2 * 32) < 32
  · rw [if_pos h2]
    generalize w.testBit (i + 32) = a
    generalize w.testBit (i - 32) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)
  · rw [if_neg h2]
    generalize w.testBit (i + 32) = a
    generalize w.testBit (i - 32) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)

theorem bsMask_bit_128_16 (i : Nat) :
    (bsMask 128 16).testBit i = (decide (i < 128) && decide (i % (2 * 16) < 16)) := by
  by_cases hi : i < 128
  · have : ∀ j < 128, (bsMask 128 16).testBit j = (decide (j < 128) && decide (j % (2 * 16) < 16)) := by
      decide +kernel
    exact this i hi
  · have hlt : bsMask 128 16 < 2 ^ 128 := by decide +kernel
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem bsStep_bit_128_16 (w i : Nat) :
    (bsStep 128 16 w).testBit i = (decide (i < 128) && w.testBit (bsIdx 16 i)) := by
  have hm := bsMask_bit_128_16
  simp only [bsStep, bsIdx, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hm]
  rw [Nat.add_comm 16 i]
  by_cases h2 : i % (2 * 16) < 16
  · rw [if_pos h2]
    generalize w.testBit (i + 16) = a
    generalize w.testBit (i - 16) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)
  · rw [if_neg h2]
    generalize w.testBit (i + 16) = a
    generalize w.testBit (i - 16) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)

theorem bsMask_bit_128_8 (i : Nat) :
    (bsMask 128 8).testBit i = (decide (i < 128) && decide (i % (2 * 8) < 8)) := by
  by_cases hi : i < 128
  · have : ∀ j < 128, (bsMask 128 8).testBit j = (decide (j < 128) && decide (j % (2 * 8) < 8)) := by
      decide +kernel
    exact this i hi
  · have hlt : bsMask 128 8 < 2 ^ 128 := by decide +kernel
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem bsStep_bit_128_8 (w i : Nat) :
    (bsStep 128 8 w).testBit i = (decide (i < 128) && w.testBit (bsIdx 8 i)) := by
  have hm := bsMask_bit_128_8
  simp only [bsStep, bsIdx, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hm]
  rw [Nat.add_comm 8 i]
  by_cases h2 : i % (2 * 8) < 8
  · rw [if_pos h2]
    generalize w.testBit (i + 8) = a
    generalize w.testBit (i - 8) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)
  · rw [if_neg h2]
    generalize w.testBit (i + 8) = a
    generalize w.testBit (i - 8) = b
    cases a <;> cases b <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true, and_false, and_true, or_false,
      false_or, iff_false, false_iff, iff_true, true_iff]; try omega)

/-- The bytes of `w` from the least significant, folded as a number, the first at the top. -/
theorem horner_bit (w : Nat) : ∀ (m i : Nat),
    ((List.range m).foldl (fun acc j => acc * 256 + w / 256 ^ j % 256) 0).testBit i =
      (decide (i < 8 * m) && w.testBit (8 * (m - 1 - i / 8) + i % 8))
  | 0, i => by simp
  | m + 1, i => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hb : w / 256 ^ m % 256 < 2 ^ 8 := by
      have := Nat.mod_lt (w / 256 ^ m) (by norm_num : 0 < 256)
      simpa using this
    have e : (List.range m).foldl (fun acc j => acc * 256 + w / 256 ^ j % 256) 0 * 256 +
        w / 256 ^ m % 256 = 2 ^ 8 * ((List.range m).foldl (fun acc j => acc * 256 + w / 256 ^ j % 256) 0) +
        w / 256 ^ m % 256 := by
      rw [Nat.mul_comm]; norm_num
    rw [e, Nat.testBit_two_pow_mul_add _ hb]
    have h256 : (256 : Nat) ^ m = 2 ^ (8 * m) := by rw [pow_mul]; norm_num
    by_cases hi : i < 8
    · rw [if_pos hi]
      have : w / 256 ^ m % 256 = (w / 2 ^ (8 * m)) % 2 ^ 8 := by rw [h256]; norm_num
      rw [this, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      have hq : i / 8 = 0 := by omega
      have hr : i % 8 = i := by omega
      have hd : (decide (i < 8) && w.testBit (i + 8 * m)) =
          (decide (i < 8 * (m + 1)) && w.testBit (8 * (m + 1 - 1 - i / 8) + i % 8)) := by
        rw [hq, hr]
        have h1 : i < 8 * (m + 1) := by omega
        simp [hi, h1, Nat.add_comm]
      exact hd
    · rw [if_neg hi, horner_bit w m (i - 8)]
      by_cases hP : i < 8 * (m + 1)
      · have hP' : i - 8 < 8 * m := by omega
        have hI : 8 * (m - 1 - (i - 8) / 8) + (i - 8) % 8 = 8 * (m + 1 - 1 - i / 8) + i % 8 := by
          omega
        simp [hP, hP', hI]
      · have hP' : ¬ i - 8 < 8 * m := by omega
        simp [hP, hP']

theorem bswapNat_bit {k : Nat} (hk8 : 8 < k) (hk : k % 8 = 0) (w i : Nat) :
    (bswapNat k w).testBit i = (decide (i < k) && w.testBit (k - 8 - 8 * (i / 8) + i % 8)) := by
  unfold bswapNat
  rw [if_neg (by omega), horner_bit]
  have hk' : 8 * (k / 8) = k := by omega
  by_cases hi : i < k
  · have h1 : i < 8 * (k / 8) := by omega
    have h2 : 8 * (k / 8 - 1 - i / 8) + i % 8 = k - 8 - 8 * (i / 8) + i % 8 := by omega
    simp [hi, h1, h2]
  · have h1 : ¬ i < 8 * (k / 8) := by omega
    simp [hi, h1]

theorem bsNet_eq_16 (w : Nat) : bsNet 16 w = bswapNat 16 w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bswapNat_bit (by norm_num) (by norm_num)]
  simp only [bsNet, bsHalves, List.foldl, bsStep_bit_16_8]
  by_cases hi : i < 16
  · have hI : bsIdx 8 i = 16 - 8 - 8 * (i / 8) + i % 8 := by
      simp only [bsIdx]; split_ifs <;> omega
    have hb0 : bsIdx 8 i < 16 := by simp only [bsIdx]; split_ifs <;> omega
    simp [hi, hI, hb0]
  · simp [hi]

theorem bsNet_eq_32 (w : Nat) : bsNet 32 w = bswapNat 32 w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bswapNat_bit (by norm_num) (by norm_num)]
  simp only [bsNet, bsHalves, List.foldl, bsStep_bit_32_8, bsStep_bit_32_16]
  by_cases hi : i < 32
  · have hI : bsIdx 16 (bsIdx 8 i) = 32 - 8 - 8 * (i / 8) + i % 8 := by
      simp only [bsIdx]; split_ifs <;> omega
    have hb0 : bsIdx 8 i < 32 := by simp only [bsIdx]; split_ifs <;> omega
    have hb1 : bsIdx 16 (bsIdx 8 i) < 32 := by simp only [bsIdx]; split_ifs <;> omega
    simp [hi, hI, hb0, hb1]
  · simp [hi]

theorem bsNet_eq_64 (w : Nat) : bsNet 64 w = bswapNat 64 w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bswapNat_bit (by norm_num) (by norm_num)]
  simp only [bsNet, bsHalves, List.foldl, bsStep_bit_64_8, bsStep_bit_64_16, bsStep_bit_64_32]
  by_cases hi : i < 64
  · have hI : bsIdx 32 (bsIdx 16 (bsIdx 8 i)) = 64 - 8 - 8 * (i / 8) + i % 8 := by
      simp only [bsIdx]; split_ifs <;> omega
    have hb0 : bsIdx 8 i < 64 := by simp only [bsIdx]; split_ifs <;> omega
    have hb1 : bsIdx 16 (bsIdx 8 i) < 64 := by simp only [bsIdx]; split_ifs <;> omega
    have hb2 : bsIdx 32 (bsIdx 16 (bsIdx 8 i)) < 64 := by simp only [bsIdx]; split_ifs <;> omega
    simp [hi, hI, hb0, hb1, hb2]
  · simp [hi]

theorem bsNet_eq_128 (w : Nat) : bsNet 128 w = bswapNat 128 w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bswapNat_bit (by norm_num) (by norm_num)]
  simp only [bsNet, bsHalves, List.foldl, bsStep_bit_128_8, bsStep_bit_128_16, bsStep_bit_128_32, bsStep_bit_128_64]
  by_cases hi : i < 128
  · have hI : bsIdx 64 (bsIdx 32 (bsIdx 16 (bsIdx 8 i))) = 128 - 8 - 8 * (i / 8) + i % 8 := by
      simp only [bsIdx]; split_ifs <;> omega
    have hb0 : bsIdx 8 i < 128 := by simp only [bsIdx]; split_ifs <;> omega
    have hb1 : bsIdx 16 (bsIdx 8 i) < 128 := by simp only [bsIdx]; split_ifs <;> omega
    have hb2 : bsIdx 32 (bsIdx 16 (bsIdx 8 i)) < 128 := by simp only [bsIdx]; split_ifs <;> omega
    have hb3 : bsIdx 64 (bsIdx 32 (bsIdx 16 (bsIdx 8 i))) < 128 := by simp only [bsIdx]; split_ifs <;> omega
    simp [hi, hI, hb0, hb1, hb2, hb3]
  · simp [hi]

theorem bswapNat_lt {k : Nat} (hk8 : 8 < k) (hk : k % 8 = 0) (w : Nat) : bswapNat k w < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [bswapNat_bit hk8 hk]
  have : ¬ i < k := by omega
  simp [this]

theorem bsStep_lt (k h w : Nat) (hbit : ∀ i, (bsStep k h w).testBit i = (decide (i < k) &&
    w.testBit (bsIdx h i))) : bsStep k h w < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [hbit]
  have : ¬ i < k := by omega
  simp [this]

/-- What each halving step of a width needs. -/
theorem bsHalves_ok {k : Nat} (hk : k = 16 ∨ k = 32 ∨ k = 64 ∨ k = 128) :
    ∀ h ∈ bsHalves k, 8 ≤ h ∧ 2 * h ≤ k ∧ bsMask k h < 2 ^ k ∧ ∀ w, bsStep k h w < 2 ^ k := by
  intro h hh
  rcases hk with rfl | rfl | rfl | rfl
  · simp only [bsHalves, List.mem_singleton] at hh
    subst hh
    exact ⟨by norm_num, by norm_num, by decide +kernel, fun w => bsStep_lt _ _ w (bsStep_bit_16_8 w)⟩
  · simp only [bsHalves, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨by norm_num, by norm_num, by decide +kernel, fun w => bsStep_lt _ _ w (bsStep_bit_32_16 w)⟩
    · exact ⟨by norm_num, by norm_num, by decide +kernel, fun w => bsStep_lt _ _ w (bsStep_bit_32_8 w)⟩
  · simp only [bsHalves, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, by decide +kernel, fun w => bsStep_lt _ _ w (bsStep_bit_64_32 w)⟩
    · exact ⟨by norm_num, by norm_num, by decide +kernel, fun w => bsStep_lt _ _ w (bsStep_bit_64_16 w)⟩
    · exact ⟨by norm_num, by norm_num, by decide +kernel, fun w => bsStep_lt _ _ w (bsStep_bit_64_8 w)⟩
  · simp only [bsHalves, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, by decide +kernel, fun w => bsStep_lt _ _ w (bsStep_bit_128_64 w)⟩
    · exact ⟨by norm_num, by norm_num, by decide +kernel, fun w => bsStep_lt _ _ w (bsStep_bit_128_32 w)⟩
    · exact ⟨by norm_num, by norm_num, by decide +kernel, fun w => bsStep_lt _ _ w (bsStep_bit_128_16 w)⟩
    · exact ⟨by norm_num, by norm_num, by decide +kernel, fun w => bsStep_lt _ _ w (bsStep_bit_128_8 w)⟩

theorem bsNet_eq {k : Nat} (hk : k = 16 ∨ k = 32 ∨ k = 64 ∨ k = 128) (w : Nat) :
    bsNet k w = bswapNat k w := by
  rcases hk with rfl | rfl | rfl | rfl
  · exact bsNet_eq_16 w
  · exact bsNet_eq_32 w
  · exact bsNet_eq_64 w
  · exact bsNet_eq_128 w

theorem WinRun.five_inv {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {x₁ x₂ x₃ x₄ x₅ : Nat}
    {τ₁ τ₂ τ₃ τ₄ τ₅ : Ty} {i₁ i₂ i₃ i₄ i₅ : HInst} {e e₅ : HEnv}
    (h : WinRun c I [⟨[(x₁, τ₁)], i₁⟩, ⟨[(x₂, τ₂)], i₂⟩, ⟨[(x₃, τ₃)], i₃⟩, ⟨[(x₄, τ₄)], i₄⟩,
      ⟨[(x₅, τ₅)], i₅⟩] e st e₅) :
    ∃ v₁ v₂ v₃ v₄ v₅, H.stepInst c I e st i₁ = .ok [v₁] st ∧
      H.stepInst c I (e.insert x₁ v₁) st i₂ = .ok [v₂] st ∧
      H.stepInst c I ((e.insert x₁ v₁).insert x₂ v₂) st i₃ = .ok [v₃] st ∧
      H.stepInst c I (((e.insert x₁ v₁).insert x₂ v₂).insert x₃ v₃) st i₄ = .ok [v₄] st ∧
      H.stepInst c I ((((e.insert x₁ v₁).insert x₂ v₂).insert x₃ v₃).insert x₄ v₄) st i₅ =
        .ok [v₅] st ∧
      e₅ = ((((e.insert x₁ v₁).insert x₂ v₂).insert x₃ v₃).insert x₄ v₄).insert x₅ v₅ := by
  cases h with
  | cons x τ i v hs hf hr =>
    obtain ⟨v₂, v₃, v₄, v₅, hs₂, -, hs₃, -, hs₄, -, hs₅, -, rfl⟩ := WinRun.four_inv hr
    exact ⟨v, v₂, v₃, v₄, v₅, hs, hs₂, hs₃, hs₄, hs₅, rfl⟩

theorem evalOp_var_insert {e : HEnv} {x y : Nat} {v : H.Val} (h : y = x) :
    evalOp (e.insert x v) (.var y) = some v := by
  subst h; simp [H.evalOp, Cfg.insert_get]

theorem evalOp_var_insert_ne {e : HEnv} {x y : Nat} {v : H.Val} (h : y ≠ x) :
    evalOp (e.insert x v) (.var y) = evalOp e (.var y) := by
  have : ¬ x = y := fun hc => h hc.symm
  simp [H.evalOp, Cfg.insert_get, this]

/-- One halving step: the five statements of it run to the environment with their five results. -/
theorem bsBlock_run {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {k h w i₁ i₂ i₃ i₄ i₅ : Nat}
    {word : Operand} {e e₅ : HEnv} (hk : k ≤ 128) (hh : h ≤ 64) (hM : bsMask k h < 2 ^ k)
    (hw : evalOp e word = some (.int 256 w))
    (hs1 : ∀ e v, evalOp (e.insert i₁ v) word = evalOp e word)
    (hs2 : ∀ e v, evalOp (e.insert i₂ v) word = evalOp e word)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄)
    (hr : WinRun c I (bsBlock k h word i₁ i₂ i₃ i₄ i₅) e st e₅) :
    e₅ = ((((e.insert i₁ (.int 256 (w >>> h))).insert i₂
        (.int 256 ((w >>> h) &&& bsMask k h))).insert i₃ (.int 256 (w &&& bsMask k h))).insert i₄
        (.int 256 ((w &&& bsMask k h) <<< h))).insert i₅ (.int 256 (bsStep k h w)) := by
  unfold bsBlock at hr
  obtain ⟨v₁, v₂, v₃, v₄, v₅, s1, s2, s3, s4, s5, rfl⟩ := WinRun.five_inv hr
  have hsh : BinOp.eval .shr 256 h w = w >>> h := by
    simp only [BinOp.eval]; rw [if_neg (by omega)]
  have hand : ∀ a b, BinOp.eval .and 256 a b = a &&& b := fun _ _ => rfl
  have hor : ∀ a b, BinOp.eval .or 256 a b = a ||| b := fun _ _ => rfl
  have hlt : w &&& bsMask k h < 2 ^ k := lt_of_le_of_lt Nat.and_le_right hM
  have hsl : BinOp.eval .shl 256 h (w &&& bsMask k h) = (w &&& bsMask k h) <<< h := by
    have h2 : (w &&& bsMask k h) <<< h < 2 ^ 256 := by
      rw [Nat.shiftLeft_eq]
      calc _ < 2 ^ k * 2 ^ h := Nat.mul_lt_mul_of_lt_of_le hlt (le_refl _) (Nat.two_pow_pos _)
        _ = 2 ^ (k + h) := (pow_add 2 k h).symm
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [BinOp.eval]
    rw [if_neg (by omega), wrap_natCast, Nat.mod_eq_of_lt h2]
  rw [step_bin_words (by rfl) (evalOp_imm e 256 h) hw] at s1
  simp only [IRes.ok.injEq, List.cons.injEq, and_true, hsh] at s1
  subst s1
  have hv1 : evalOp (e.insert i₁ (.int 256 (w >>> h))) (.var i₁) = some (.int 256 (w >>> h)) :=
    evalOp_var_insert rfl
  rw [step_bin_words (by rfl) hv1 (evalOp_imm _ 256 _)] at s2
  simp only [IRes.ok.injEq, List.cons.injEq, and_true, hand] at s2
  subst s2
  have hw3 : evalOp ((e.insert i₁ (.int 256 (w >>> h))).insert i₂
      (.int 256 ((w >>> h) &&& bsMask k h))) word = some (.int 256 w) := by
    rw [hs2, hs1, hw]
  rw [step_bin_words (by rfl) hw3 (evalOp_imm _ 256 _)] at s3
  simp only [IRes.ok.injEq, List.cons.injEq, and_true, hand] at s3
  subst s3
  have hv3 : evalOp (((e.insert i₁ (.int 256 (w >>> h))).insert i₂
      (.int 256 ((w >>> h) &&& bsMask k h))).insert i₃ (.int 256 (w &&& bsMask k h))) (.var i₃) =
      some (.int 256 (w &&& bsMask k h)) := evalOp_var_insert rfl
  rw [step_bin_words (by rfl) (evalOp_imm _ 256 _) hv3] at s4
  simp only [IRes.ok.injEq, List.cons.injEq, and_true, hsl] at s4
  subst s4
  have hv2 : evalOp ((((e.insert i₁ (.int 256 (w >>> h))).insert i₂
      (.int 256 ((w >>> h) &&& bsMask k h))).insert i₃ (.int 256 (w &&& bsMask k h))).insert i₄
      (.int 256 ((w &&& bsMask k h) <<< h))) (.var i₂) =
      some (.int 256 ((w >>> h) &&& bsMask k h)) := by
    rw [evalOp_var_insert_ne h24, evalOp_var_insert_ne h23]
    exact evalOp_var_insert rfl
  have hv4 : evalOp ((((e.insert i₁ (.int 256 (w >>> h))).insert i₂
      (.int 256 ((w >>> h) &&& bsMask k h))).insert i₃ (.int 256 (w &&& bsMask k h))).insert i₄
      (.int 256 ((w &&& bsMask k h) <<< h))) (.var i₄) =
      some (.int 256 ((w &&& bsMask k h) <<< h)) := evalOp_var_insert rfl
  rw [step_bin_words (by rfl) hv2 hv4] at s5
  simp only [IRes.ok.injEq, List.cons.injEq, and_true, hor] at s5
  subst s5
  rfl

/-- The network of halving steps: the window of the halves `hs` over the word `word` leaves, in the
    environment, the word of the steps in the last of its ids `L`, the others being temporaries (the
    relation `P` survives their insertion). -/
theorem bsWin_run {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {k : Nat}
    (hk : k = 16 ∨ k = 32 ∨ k = 64 ∨ k = 128) (P : HEnv → Prop) (T : Nat → Prop)
    (hP : ∀ e t v, T t → P e → P (e.insert t v)) (L : Nat) :
    ∀ (hs : List Nat) (word : Operand) (ids : List Nat) (e e₁ : HEnv) (w : Nat),
      (∀ h ∈ hs, h ∈ bsHalves k) → hs ≠ [] → ids.length = 5 * hs.length → ids.Nodup →
      ids.getLast? = some L → (∀ t ∈ ids, t ≠ L → T t) → P e →
      evalOp e word = some (.int 256 w) →
      (∀ t ∈ ids, t ≠ L → ∀ e v, evalOp (e.insert t v) word = evalOp e word) →
      WinRun c I (bsWin k hs word ids) e st e₁ →
      ∃ e₀, P e₀ ∧ e₁ = e₀.insert L (.int 256 (hs.foldl (fun w h => bsStep k h w) w))
  | [], _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _ => absurd rfl hne
  | h :: hs, word, ids, e, e₁, w, hhs, _, hlen, hnd, hL, hT, hP0, hw, hst, hr => by
    rcases ids with _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, _ | ⟨i₄, _ | ⟨i₅, ids'⟩⟩⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons, List.length_nil] at hlen <;> try omega
    have hh : h ∈ bsHalves k := hhs h (List.mem_cons_self ..)
    obtain ⟨hh8, hh2, hM, hlt⟩ := bsHalves_ok hk h hh
    have hk128 : k ≤ 128 := by rcases hk with rfl | rfl | rfl | rfl <;> norm_num
    simp only [bsWin] at hr
    obtain ⟨e₂, hr1, hr2⟩ := WinRun.append_inv hr
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    obtain ⟨⟨n12, n13, n14, n15, hn1⟩, ⟨n23, n24, n25, hn2⟩, ⟨n34, n35, hn3⟩, ⟨n45, hn4⟩, hn5⟩ := hnd'
    have hL2 : (i₂ :: i₃ :: i₄ :: i₅ :: ids').getLast? = some L := by
      simpa [List.getLast?_cons_cons] using hL
    have hL3 : (i₃ :: i₄ :: i₅ :: ids').getLast? = some L := by
      simpa [List.getLast?_cons_cons] using hL2
    have hm2 := List.mem_of_getLast? hL2
    have hm3 := List.mem_of_getLast? hL3
    have hne1 : i₁ ≠ L := by
      intro hc
      rw [← hc] at hm2
      simp only [List.mem_cons] at hm2
      rcases hm2 with h | h | h | h | h
      · exact n12 h
      · exact n13 h
      · exact n14 h
      · exact n15 h
      · exact hn1 h
    have hne2 : i₂ ≠ L := by
      intro hc
      rw [← hc] at hm3
      simp only [List.mem_cons] at hm3
      rcases hm3 with h | h | h | h
      · exact n23 h
      · exact n24 h
      · exact n25 h
      · exact hn2 h
    have hb := bsBlock_run (c := c) (I := I) (st := st) hk128 (by omega) hM hw
      (fun e v => hst i₁ (by simp) hne1 e v) (fun e v => hst i₂ (by simp) hne2 e v) n23 n24 hr1
    subst hb
    by_cases hs0 : hs = []
    · subst hs0
      have hids : ids' = [] := by
        have : ids'.length = 0 := by simpa using hlen
        exact List.length_eq_zero_iff.mp this
      subst hids
      have hLe : i₅ = L := by simpa using hL
      subst hLe
      simp only [bsWin] at hr2
      cases hr2
      exact ⟨_, hP _ _ _ (hT i₄ (by simp) n45) (hP _ _ _ (hT i₃ (by simp) n35)
        (hP _ _ _ (hT i₂ (by simp) n25) (hP _ _ _ (hT i₁ (by simp) n15) hP0))), rfl⟩
    · have hLk : ids'.getLast? = some L := by
        cases ids' with
        | nil => exact absurd (List.length_eq_zero_iff.mp (by simpa using hlen)) hs0
        | cons x xs => simpa [List.getLast?_cons_cons] using hL
      have hLm : L ∈ ids' := List.mem_of_getLast? hLk
      have hne : ∀ t, t ∉ ids' → t ≠ L := fun t ht hc => ht (hc ▸ hLm)
      have hPE : P (((((e.insert i₁ (.int 256 (w >>> h))).insert i₂
          (.int 256 ((w >>> h) &&& bsMask k h))).insert i₃ (.int 256 (w &&& bsMask k h))).insert i₄
          (.int 256 ((w &&& bsMask k h) <<< h))).insert i₅ (.int 256 (bsStep k h w))) :=
        hP _ _ _ (hT i₅ (by simp) (hne _ hn5.1)) (hP _ _ _ (hT i₄ (by simp) (hne _ hn4))
        (hP _ _ _ (hT i₃ (by simp) (hne _ hn3)) (hP _ _ _ (hT i₂ (by simp) (hne _ hn2))
          (hP _ _ _ (hT i₁ (by simp) (hne _ hn1)) hP0))))
      exact bsWin_run hk P T hP L hs (.var i₅) ids' _ e₁ (bsStep k h w)
        (fun h' hm => hhs h' (List.mem_cons_of_mem _ hm)) hs0 (by omega) hn5.2 hLk
        (fun t ht hc => hT t (by simp [ht]) hc) hPE (evalOp_var_insert rfl)
        (fun t ht _ e v => evalOp_var_insert_ne (fun hc => hn5.1 (hc ▸ ht))) hr2

theorem bsWin_winStmt (c : H.Ctx) (I : ExecutionEnv) (k : Nat) :
    ∀ (hs : List Nat) (word : Operand) (ids : List Nat), ∀ w ∈ bsWin k hs word ids, WinStmt c I w
  | [], word, ids, w, hw => by simp [bsWin] at hw
  | h :: hs, word, ids, w, hw => by
    rcases ids with _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, _ | ⟨i₄, _ | ⟨i₅, ids⟩⟩⟩⟩⟩ <;>
      try (simp [bsWin] at hw; done)
    simp only [bsWin, bsBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl) | hw
    · exact winStmt_bin c I _ _ _ _ _
    · exact winStmt_bin c I _ _ _ _ _
    · exact winStmt_bin c I _ _ _ _ _
    · exact winStmt_bin c I _ _ _ _ _
    · exact winStmt_bin c I _ _ _ _ _
    · exact bsWin_winStmt c I k hs _ ids w hw

theorem bsWin_first {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {k : Nat} {hs : List Nat}
    {word : Operand} {ids : List Nat} {e e₁ : HEnv} (hne : hs ≠ []) (hlen : ids.length = 5 * hs.length)
    (hr : WinRun c I (bsWin k hs word ids) e st e₁) : ∃ v, evalOp e word = some v := by
  rcases hs with _ | ⟨h, hs⟩
  · exact absurd rfl hne
  rcases ids with _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, _ | ⟨i₄, _ | ⟨i₅, ids'⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try omega
  simp only [bsWin, bsBlock, List.cons_append] at hr
  cases hr with
  | cons x τ i v hs hf hr =>
    obtain ⟨-, y, -, hy⟩ := stepInst_bin_ok_ops hs
    exact ⟨y, hy⟩

/-- `d.iK = bswap a`, `K` one of 16, 32, 64, 128: the network of halving steps. -/
theorem bswapN_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d k L : Nat} {a : Operand} {ids : List Nat} (hsd : s.dsts = [(d, .int k)])
    (hsi : s.inst = .bswap a) (ha : opBits D a = some k)
    (hk : k = 16 ∨ k = 32 ∨ k = 64 ∨ k = 128) (hdl : D.lookup d = some (.int k))
    (hdk : d ∈ D.map (·.1)) (hρ : ρ d = L) (hlen : ids.length = 5 * (bsHalves k).length)
    (hnd : ids.Nodup) (hL : ids.getLast? = some L)
    (ht : ∀ t ∈ ids, t ≠ L → ∀ x ∈ D.map (·.1), ρ x ≠ t) {e' e : HEnv} {st : H.State}
    {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e) (hB : BoundsOk D e bnd)
    {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e' (bsWin k (bsHalves k) (wop ρ a) ids ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  have hkn : narrow k = true := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  have hk8 : 8 < k ∧ k % 8 = 0 := by rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  have hne : bsHalves k ≠ [] := by rcases hk with rfl | rfl | rfl | rfl <;> simp [bsHalves]
  obtain ⟨-, -, -, -, hva⟩ := opBits_value ha
  refine winN_sim1 hsd (newBound_narrow hkn hsd) (bsWin_winStmt c' I k _ _ _) hB ?_ h
  intro e'₂ hrun
  obtain ⟨wv, hwv⟩ := bsWin_first hne hlen hrun
  cases hxa : evalOp e a with
  | none => rw [evalOp_wide hE hva, hxa] at hwv; simp at hwv
  | some va =>
    obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hkn hxa
    obtain ⟨e₀, hE₀, he⟩ := bsWin_run (c := c') (I := I) (st := st) hk
      (fun E => EnvT c.structs D ρ E e) (fun t => ∀ x ∈ D.map (·.1), ρ x ≠ t)
      (fun E t v ht hE => hE.insert_tmp ht v) L (bsHalves k) (wop ρ a) ids e' e'₂ x
      (fun _ hm => hm) hne hlen hnd hL ht hE hwa
      (fun t hm hne E v => evalOp_wop_insert_tmp hva (ht t hm hne)) hrun
    have hlt : bswapNat k x < 2 ^ k := bswapNat_lt hk8.1 hk8.2 x
    have hfit : (H.Val.int k (bswapNat k x)).fitsIn c.structs (.int k) = true := by
      simp [H.Val.fitsIn, hlt]
    have hin : H.stepInst c I e st s.inst = .ok [.int k (bswapNat k x)] st := by
      rw [hsi]
      simp [H.stepInst, hxa, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word]
    refine ⟨.int k (bswapNat k x), hin, hfit, e'₂, rfl, ?_⟩
    rw [he]
    have hnet : (bsHalves k).foldl (fun w h => bsStep k h w) x = bswapNat k x := bsNet_eq hk x
    rw [hnet]
    exact hE₀.insert_eq hinj hdl hfit hρ hdk (by simp [norm, narrow_wbits hkn])

/-- An id of a window that is not its last is a temporary. -/
theorem mem_dropLast_of_ne {ids : List Nat} {L t : Nat} (hL : ids.getLast? = some L) (ht : t ∈ ids)
    (hne : t ≠ L) : t ∈ ids.dropLast := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hL
  simp only [List.dropLast_concat, List.mem_append, List.mem_singleton] at ht ⊢
  tauto

end Fe.Sonatina.Stage3.Place.EvmLeg
