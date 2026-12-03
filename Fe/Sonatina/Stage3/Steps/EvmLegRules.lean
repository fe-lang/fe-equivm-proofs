import Fe.Sonatina.Stage3.Steps.EvmLeg

/-!
# EVM legalization: the H rules the proofs of the narrow tiers take as hypotheses (`s3/s7b`)

The user has decided three rules of H (2026-12-03) that `chain-h-narrow` implements and `chain` does not
have yet.  Each is one hypothesis here, stated as the definitions of H compute it, so that it is discharged
by unfolding; the theorems that need one carry `Rules`.  When the branch is on `chain` the fields are
proved, `Rules` becomes a theorem, and the parameter goes.

* `narrowLoad`: a typed load at a narrow integer type (or `i1`) of the 32 cells that are exactly the
  fragments of one pointer is `ub` (`none`); any other load of the cells gives the integer of their bytes
  if it fits the type, as the 256-bit load of the same cells gives that integer.  So the pass's rewrite
  of a narrow `mload` to an `i256` one is a refinement: it differs only where the input is `ub`.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- A narrow typed load is `ub` or gives what the `i256` load of the same cells gives, widened. -/
def NarrowLoad : Prop :=
  ∀ (st : H.State) (b o n : Nat), (narrow n = true ∨ n = 1) →
    st.load b o (.int n) = none ∨
      ∃ w, w < 2 ^ n ∧ st.load b o (.int n) = some (.int n w) ∧
        st.load b o (.int 256) = some (.int 256 w)

/-- The rules of H that `chain-h-narrow` adds. -/
structure Rules : Prop where
  narrowLoad : NarrowLoad

end Fe.Sonatina.Stage3.Place.EvmLeg
