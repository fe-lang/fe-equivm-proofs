import Fe.Sonatina.Stage3.Place.DeployCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.Slice1Fixture

/-!
# FeCodeScalar at `-O1`: the init bytes embed the runtime bytes and the init section returns them followed by the 32
bytes of its immutable field (`Sidecar.deployTail`), in the kernel
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem FeCodeScalar.deployTail : FeCodeScalar.s.deployTail FeCodeScalar.h = some 32 := by decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
