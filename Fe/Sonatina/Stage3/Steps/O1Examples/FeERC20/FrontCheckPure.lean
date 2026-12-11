import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.S13Fixture

/-! # FeERC20 at `-O1`: pure front-end checks (`Early.Front.checkCore`) and empty `constref` -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

theorem FeERC20.front_core :
    Early.Front.checkCore FeERC20.front (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))) = true := by
  decide +kernel

theorem FeERC20.front_cr_len : FeERC20.front.constref.length = 6 := by decide +kernel

theorem FeERC20.front_cr_empty : Group.allEmpty FeERC20.front.constref = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
