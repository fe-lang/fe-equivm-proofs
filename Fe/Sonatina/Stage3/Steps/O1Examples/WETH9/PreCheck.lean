import Fe.Sonatina.Stage3.Steps.PreCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.S13Fixture

/-! # WETH9 at `-O1`: `fold_fresh` to `unit_erasure` (`Pre.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem WETH9.pre_check : Pre.check WETH9.pre WETH9.before = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
