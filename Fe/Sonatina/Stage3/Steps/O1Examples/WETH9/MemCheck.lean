import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.S13Fixture

/-!
# WETH9 at `-O1`: the memory legalization and the raw memory cleanup (`Mem.check`), in the kernel

Places 41 to 65: `legalize_edge_split`, `mem_legalize`, `mem_cleanup` and the raw memory cleanup group.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem WETH9.mem_check : Mem.check WETH9.mem (WETH9.pre.before WETH9.before) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
