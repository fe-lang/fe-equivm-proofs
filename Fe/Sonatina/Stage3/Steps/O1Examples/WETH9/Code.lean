import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.Slice1Fixture

/-! # WETH9 at `-O1`: the sidecar's bytes are the `.bin` files' -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem WETH9.code_runtime : WETH9.s.code "runtime" = WETH9.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem WETH9.code_init : WETH9.s.code "init" = WETH9.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

end Fe.Sonatina.Stage3.Place.O1Examples
