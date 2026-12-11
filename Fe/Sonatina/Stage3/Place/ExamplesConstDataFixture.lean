import Fe.Sonatina.Stage3.Place.Fixture

/-!
# Slice 1 fixture on FieldProj (`-O0`)

The sidecar, handover object, placement records, and `.bin` bytes of FieldProj at `-O0`
(`Tests/FieldProj.O0.sidecar.json`), split out of `ExamplesConstData.lean` so each kernel check
runs in a lightweight module.
-/

namespace Fe.Sonatina.Stage3.Place.ExamplesConstData

open Fe.Sonatina Fe.Sonatina.Stage3.Place

slice1_fixture FieldProj "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.sidecar.json"
hex_bytes FieldProj.runtimeBin "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.runtime.bin"
hex_bytes FieldProj.initBin "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.bin"

theorem FieldProj.code_runtime : FieldProj.s.code "runtime" = FieldProj.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem FieldProj.code_init : FieldProj.s.code "init" = FieldProj.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

end Fe.Sonatina.Stage3.Place.ExamplesConstData
