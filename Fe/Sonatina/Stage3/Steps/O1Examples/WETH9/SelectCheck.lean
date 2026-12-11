import Fe.Sonatina.Stage3.Steps.SelectCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.S13Fixture
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.SelectFixture

/-!
# WETH9 at `-O1`: each section of the object just before `constref_specialize` is a selection from the module `ir`
(`Select.check`), in the kernel
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem WETH9.select_check :
    Select.check WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
