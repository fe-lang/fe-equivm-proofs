import Fe.Sonatina.Stage3.Place.Fixture

/-!
# Slice 1 fixture on MultiToken (`-O0`)

The sidecar, handover object, placement records, and `.bin` bytes of MultiToken at `-O0`
(`Tests/MultiToken.O0.sidecar.json`), split out of `ExamplesSpill.lean` so each kernel check runs
in a lightweight module.
-/

namespace Fe.Sonatina.Stage3.Place.ExamplesSpill

open Fe.Sonatina Fe.Sonatina.Stage3.Place

slice1_fixture MultiToken "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json"
hex_bytes MultiToken.runtimeBin "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.runtime.bin"
hex_bytes MultiToken.initBin "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.bin"

theorem MultiToken.code_runtime : MultiToken.s.code "runtime" = MultiToken.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem MultiToken.code_init : MultiToken.s.code "init" = MultiToken.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

end Fe.Sonatina.Stage3.Place.ExamplesSpill
