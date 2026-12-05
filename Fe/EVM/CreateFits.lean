import Fe.EVM.Invariant
import Fe.EVM.Refine

/-!
# The conditions of a deployment at a creation

The pass chain's theorems about a deployment (`RefinesDeployH … (fun I => CalldataFits I ∧ CodeFits I)`, Slices 2 to 3f) are
stated for the deployments whose calldata and code fit.  At a creation by `CREATE` or `CREATE2` both hold of the frame `Lambda`
runs the init code in (`LambdaCall.frame`):

* its calldata is empty (`LambdaCall.frame_calldataFits`);
* its code is the init code `L.i`, or one `INVALID` byte where the address is taken (EIP-7610, `LambdaCall.frame_code`), so it
  fits where the init code has at most 49152 bytes (`LambdaCall.frame_codeFits`);
* EVMLean's `create` runs `Lambda` only on init code of at most 49152 bytes (EIP-3860), and `createOk` hands that bound to the
  condition on each creation a frame makes: every frame's creations satisfy `initFits` (`xiOk_initFits`).

Not discharged here: a creation transaction.  EVMLean's `Υ` passes the transaction's data to `Lambda` unchecked; the bound is a
condition of a valid transaction, which the conformance runner checks before `Υ` (`INITCODE_SIZE_EXCEEDED`).
-/

namespace Ethereum.EVM.Invariant

open Fe.EVM

/-- The init code of a creation runs on empty calldata. -/
theorem LambdaCall.frame_calldataFits (L : LambdaCall) : CalldataFits L.frame.2.2 := by
  unfold CalldataFits LambdaCall.frame
  simp only
  decide

/-- The init code of a creation of at most 49152 bytes runs as code that fits. -/
theorem LambdaCall.frame_codeFits {L : LambdaCall} (h : L.i.size ≤ 49152) : CodeFits L.frame.2.2 := by
  unfold CodeFits
  rw [L.frame_code]
  split
  · decide
  · omega

/-- Every message call, and the creations whose init code has at most 49152 bytes. -/
def initFits : CallPreds := ⟨fun _ => True, fun L => L.i.size ≤ 49152⟩

/-- Each instruction's creation has init code of at most 49152 bytes. -/
theorem stepOk_initFits (gasCost : ℕ) (instr : Operation × Option (UInt256 × Nat)) (state : State) :
    stepOk initFits gasCost instr state := by
  unfold stepOk
  split <;> simp [callOk, createOk, initFits]

/-- Every creation a frame makes has init code of at most 49152 bytes, so its init frame's code fits. -/
theorem xiOk_initFits (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv) :
    XiOk initFits σ σ₀ g A I := by
  unfold XiOk
  generalize g.toNat + 1 = f
  generalize xiState σ σ₀ g A I = state
  induction f generalizing state with
  | zero => trivial
  | succ f ih => exact ⟨fun _ _ _ => stepOk_initFits _ _ _, fun _ _ => ih _⟩

end Ethereum.EVM.Invariant
