import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.S13Fixture

/-! # WETH9 at `-O1`: pure front-end checks (`Early.Front.checkCore`) and empty `constref` -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

theorem WETH9.front_core :
    Early.Front.checkCore WETH9.front (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before)))) = true := by
  decide +kernel

theorem WETH9.front_cr_len : WETH9.front.constref.length = 6 := by decide +kernel

theorem WETH9.front_cr_empty : Group.allEmpty WETH9.front.constref = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
