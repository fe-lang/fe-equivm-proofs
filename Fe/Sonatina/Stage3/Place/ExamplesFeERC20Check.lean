import Fe.Sonatina.CheckSpills
import Fe.Sonatina.Stage3.Place.ExamplesFeERC20Fixture

/-! # Slice 1 on FeERC20 (`-O0`): byte checker (`Check.checkSpills`) -/

namespace Fe.Sonatina.Stage3.Place.Examples

open Fe.Sonatina

theorem FeERC20.check : Check.checkSpills FeERC20.s = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.Examples
