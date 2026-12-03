import Fe.Sonatina.Stage3.Steps.EvmLeg

/-!
# EVM legalization: the H rules the proofs of the narrow tiers take as hypotheses (`s3/s7b`)

The user has decided three rules of H (2026-12-03) that `chain-h-narrow` implements and `chain` does not
have yet.  Each is one hypothesis here, stated as the definitions of H compute it, so that it is discharged
by unfolding; the theorems that need one carry `Rules`.  When the branch is on `chain` the fields are
proved, `Rules` becomes a theorem, and the parameter goes.

* `truncNuwPtr`: `trunc_nuw` of a pointer to a narrow integer is `ub`; on integers it is as it was.  So
  the pass's `or x 0` for `trunc_nuw x iN` (the check dropped) is a refinement.
* `ctzFork`: `ctz` on an environment whose fork is not Osaka exits as `clz` does there (with the trap); on
  Osaka it is as it was.  So the pass's lowering of `ctz` through `clz` is a refinement on both.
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

/-- A `trunc_nuw` of a pointer to a narrow integer type (or `i1`) is `ub`. -/
def TruncNuwPtr : Prop :=
  ∀ (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (a : Operand) (n b o : Nat),
    (narrow n = true ∨ n = 1) → H.evalOp e a = some (.ptr b o) →
      H.stepInst c I e st (.truncNuw a (.int n)) = .ub

/-- `ctz` before Osaka is what `clz` is there: the trap. -/
def CtzFork : Prop :=
  ∀ (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (a : Operand),
    I.header.fork ≠ .Osaka →
      H.stepInst c I e st (.base (.ctz a)) = H.stepInst c I e st (.base (.clz a))

/-- The rules of H that `chain-h-narrow` adds. -/
structure Rules : Prop where
  narrowLoad : NarrowLoad
  truncNuwPtr : TruncNuwPtr
  ctzFork : CtzFork

end Fe.Sonatina.Stage3.Place.EvmLeg
