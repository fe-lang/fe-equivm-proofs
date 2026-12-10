import Fe.Sonatina.Stage3.Steps.SelectCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.S13Fixture
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.SelectFixture

/-!
# FeCodeScalar at `-O1`: each section of the object just before `constref_specialize` is a selection from the module `ir`
(`Select.check`), in the kernel
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeCodeScalar.select_check :
    Select.check FeCodeScalar.ir.module FeCodeScalar.ir.initEntry FeCodeScalar.ir.runtimeEntry (FeCodeScalar.front.before (FeCodeScalar.head.before (FeCodeScalar.early.before (FeCodeScalar.mem.before (FeCodeScalar.pre.before FeCodeScalar.before))))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
