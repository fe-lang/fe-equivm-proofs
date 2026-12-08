import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.Slice1Fixture

/-! # FeCodeScalar at `-O1`: the sidecar's bytes are the `.bin` files' -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem FeCodeScalar.code_runtime : FeCodeScalar.s.code "runtime" = FeCodeScalar.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem FeCodeScalar.code_init : FeCodeScalar.s.code "init" = FeCodeScalar.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

end Fe.Sonatina.Stage3.Place.O1Examples
