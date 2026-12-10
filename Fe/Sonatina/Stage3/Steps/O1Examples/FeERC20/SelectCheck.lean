import Fe.Sonatina.Stage3.Steps.SelectCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.S13Fixture
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.SelectFixture

/-!
# FeERC20 at `-O1`: each section of the object just before `constref_specialize` is a selection from the module `ir`
(`Select.check`), in the kernel
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeERC20.select_check :
    Select.check FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
