import Fe.Sonatina.Stage3.Steps.EvmLeg
import Fe.Sonatina.H.NarrowFacts

/-!
# EVM legalization: the facts of H's narrow rules that the narrow tiers use (`s3/s7b`)

The narrow typed load, `trunc_nuw` of a pointer and `ctz` before Osaka are proved in `H/NarrowFacts.lean`
(`State.load_narrow`, `stepInst_truncNuw_ptr`, `stepInst_ctz_nonOsaka`, `stepInst_ctz_osaka`); the proofs
of the windows apply them directly.  This file has the one fact about widths they need.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- A narrow width, or `i1`, is below 256. -/
theorem narrow_or_one_lt {n : Nat} (hn : narrow n = true ∨ n = 1) : n < 256 := by
  rcases hn with hn | rfl
  · simp only [narrow, Bool.or_eq_true, beq_iff_eq] at hn
    omega
  · norm_num

end Fe.Sonatina.Stage3.Place.EvmLeg
