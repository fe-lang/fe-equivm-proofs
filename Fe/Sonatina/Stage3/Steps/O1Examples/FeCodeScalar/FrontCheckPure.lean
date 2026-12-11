import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.S13Fixture

/-! # FeCodeScalar at `-O1`: pure front-end checks (`Early.Front.checkCore`) and empty `constref` -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

theorem FeCodeScalar.front_core :
    Early.Front.checkCore FeCodeScalar.front (FeCodeScalar.head.before (FeCodeScalar.early.before (FeCodeScalar.mem.before (FeCodeScalar.pre.before FeCodeScalar.before)))) = true := by
  decide +kernel

theorem FeCodeScalar.front_cr_len : FeCodeScalar.front.constref.length = 6 := by decide +kernel

theorem FeCodeScalar.front_cr_empty : Group.allEmpty FeCodeScalar.front.constref = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
