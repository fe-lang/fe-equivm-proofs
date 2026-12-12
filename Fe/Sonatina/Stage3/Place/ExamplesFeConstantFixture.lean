import Fe.Sonatina.Stage3.Place.Fixture

/-!
# Slice 1 fixture on FeConstant (`-O0`)

The sidecar, handover object, placement records, and `.bin` bytes of FeConstant at `-O0`
(`Tests/FeConstant.O0.sidecar.json`), split out of `Examples.lean` so each kernel check runs in a
lightweight module.
-/

namespace Fe.Sonatina.Stage3.Place.Examples

open Fe.Sonatina Fe.Sonatina.Stage3.Place

slice1_fixture FeConstant "Fe/Sonatina/Stage3/Place/Tests/FeConstant.O0.sidecar.json"
hex_bytes FeConstant.runtimeBin "Fe/Sonatina/Stage3/Place/Tests/FeConstant.O0.runtime.bin"
hex_bytes FeConstant.initBin "Fe/Sonatina/Stage3/Place/Tests/FeConstant.O0.bin"

theorem FeConstant.code_runtime : FeConstant.s.code "runtime" = FeConstant.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem FeConstant.code_init : FeConstant.s.code "init" = FeConstant.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

end Fe.Sonatina.Stage3.Place.Examples
