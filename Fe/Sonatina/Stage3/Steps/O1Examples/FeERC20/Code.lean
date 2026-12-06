import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.Slice1Fixture

/-! # FeERC20 at `-O1`: the sidecar's bytes are the `.bin` files' -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem FeERC20.code_runtime : FeERC20.s.code "runtime" = FeERC20.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem FeERC20.code_init : FeERC20.s.code "init" = FeERC20.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

end Fe.Sonatina.Stage3.Place.O1Examples
