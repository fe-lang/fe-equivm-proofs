import Fe.Sonatina.Stage3.Place.Fixture

/-!
# Slice 1 fixture on WETH9 (`-O0`)

The sidecar, handover object, placement records, and `.bin` bytes of WETH9 at `-O0`
(`Tests/WETH9.O0.sidecar.json`), split out of `ExamplesWETH9.lean` so each kernel check runs in
its own lightweight module.
-/

namespace Fe.Sonatina.Stage3.Place.Examples

open Fe.Sonatina Fe.Sonatina.Stage3.Place

slice1_fixture WETH9 "Fe/Sonatina/Stage3/Place/Tests/WETH9.O0.sidecar.json"
hex_bytes WETH9.runtimeBin "Fe/Sonatina/Stage3/Place/Tests/WETH9.O0.runtime.bin"
hex_bytes WETH9.initBin "Fe/Sonatina/Stage3/Place/Tests/WETH9.O0.bin"

theorem WETH9.code_runtime : WETH9.s.code "runtime" = WETH9.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem WETH9.code_init : WETH9.s.code "init" = WETH9.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

end Fe.Sonatina.Stage3.Place.Examples
