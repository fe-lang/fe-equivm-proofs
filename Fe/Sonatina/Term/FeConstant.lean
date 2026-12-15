import Fe.Sonatina.Term.Refine
import Fe.Sonatina.Link2.O1v.FeConstant.RefinesFe

/-!
# FeConstant ends as its source does

The certificates of `Term.check` for FeConstant's bytes at `-O1 --verified`, and the end-to-end theorems of
`Link2/O1v/FeConstant` without their excuse.  The certificates are the output of `scripts/TermBound.lean` (`cert`).
-/

set_option maxRecDepth 100000

namespace Fe.Sonatina.Term.FeConstant

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Link2.O1v.FeConstant

def runLimits : Limits := ⟨18446744073709551616, 18446744073709551616, 45, 1⟩

def runNodes : List Node := [
  ⟨⟨0, [], []⟩, 93, [1, 2]⟩,
  ⟨⟨32, [], []⟩, 7, []⟩,
  ⟨⟨8, [], []⟩, 69, [3, 4]⟩,
  ⟨⟨26, [⟨0, 4294967295⟩], []⟩, 35, [6, 5]⟩,
  ⟨⟨23, [⟨0, 4294967295⟩], []⟩, 18, [5]⟩,
  ⟨⟨32, [⟨0, 4294967295⟩], []⟩, 7, []⟩,
  ⟨⟨36, [⟨0, 4294967295⟩], []⟩, 16, []⟩]

def initLimits : Limits := ⟨18446744073709551616, 18446744073709551616, 64, 2⟩

def initNodes : List Node := [
  ⟨⟨0, [], []⟩, 46, [1, 2]⟩,
  ⟨⟨8, [], []⟩, 28, []⟩,
  ⟨⟨5, [], []⟩, 6, []⟩]

theorem run_check : check runLimits runtimeBin runNodes = some 96 := by decide +kernel

theorem init_check : check initLimits initBin initNodes = some 52 := by decide +kernel

theorem init_size : initBin.size = 64 := by decide +kernel

theorem runtime_size : runtimeBin.size = 45 := by decide +kernel

/-- With at least 96 gas and less than `2 ^ 64` bytes of calldata, a call of FeConstant's runtime code ends as the Fe
    source does: the bytes run out neither of gas nor of stack, the source's run has an end, and the two agree.  96 is
    gas for the code alone, after what the transaction or the caller pays for the call. -/
theorem runtime_ends_fe :
    EndsOn .P1 runtimeBin (Fe.Link2.feModel P initBin.size runtimeBin.size) CalldataFits 96 :=
  (check_sound run_check).refines (by simpa only [init_size, runtime_size] using runtime_refines_fe)
    (fun _ h => ⟨h, Nat.le_of_lt h⟩)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq link2_immutables) _) (by decide +kernel))

/-- With at least 52 gas, a deployment of FeConstant ends as the Fe source's constructor does, and deploys its runtime
    code.  52 is gas for the creation code alone: the EVM charges 200 gas more for each of the 45 bytes deployed. -/
theorem deploy_ends_fe :
    EndsDeployOn .P1 initBin runtimeBin (Fe.Link2.feModel P initBin.size runtimeBin.size) (fun _ => True)
      (fun I => CalldataFits I ∧ CodeFits I) 52 :=
  (check_sound init_check).refinesDeploy (by simpa only [init_size, runtime_size] using deploy_refines_fe)
    fun _ h => ⟨h, Nat.le_of_lt h.1, Nat.le_of_lt h.2⟩

end Fe.Sonatina.Term.FeConstant
