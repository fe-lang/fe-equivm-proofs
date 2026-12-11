import Fe.Sonatina.Stage3.Steps.PreCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.S13Fixture

/-! # FeERC20 at `-O1`: `fold_fresh` to `unit_erasure` (`Pre.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeERC20.pre_check : Pre.check FeERC20.pre FeERC20.before = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
