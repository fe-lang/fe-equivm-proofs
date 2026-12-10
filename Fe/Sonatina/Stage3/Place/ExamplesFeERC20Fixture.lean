import Fe.Sonatina.Stage3.Place.Fixture

/-!
# Slice 1 fixture on FeERC20 (`-O0`)

The sidecar, handover object, placement records, and `.bin` bytes of FeERC20 at `-O0`
(`Tests/FeERC20.O0.sidecar.json`), split out of `Examples.lean` so each kernel check runs in its
own lightweight module.
-/

namespace Fe.Sonatina.Stage3.Place.Examples

open Fe.Sonatina Fe.Sonatina.Stage3.Place

slice1_fixture FeERC20 "Fe/Sonatina/Stage3/Place/Tests/FeERC20.O0.sidecar.json"
hex_bytes FeERC20.runtimeBin "Fe/Sonatina/Stage3/Place/Tests/FeERC20.O0.runtime.bin"
hex_bytes FeERC20.initBin "Fe/Sonatina/Stage3/Place/Tests/FeERC20.O0.bin"

theorem FeERC20.code_runtime : FeERC20.s.code "runtime" = FeERC20.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem FeERC20.code_init : FeERC20.s.code "init" = FeERC20.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

end Fe.Sonatina.Stage3.Place.Examples
