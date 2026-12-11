import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.FrontCheckPure

/-! # FeCodeScalar at `-O1`: `constref_specialize` to `obj_lower` (`Early.Front.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

theorem FeCodeScalar.front_check :
    Early.Front.check FeCodeScalar.front (FeCodeScalar.head.before (FeCodeScalar.early.before (FeCodeScalar.mem.before (FeCodeScalar.pre.before FeCodeScalar.before)))) = true :=
  Early.Front.check_of_checkCore FeCodeScalar.front_core FeCodeScalar.front_cr_len FeCodeScalar.front_cr_empty

end Fe.Sonatina.Stage3.Place.O1Examples
