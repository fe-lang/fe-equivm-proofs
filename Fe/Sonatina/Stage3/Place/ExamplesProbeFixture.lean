import Fe.Sonatina.Stage3.Place.Fixture

/-!
# Slice 1 fixture on Probe (`-O0`)

The sidecar, handover object, placement records, and `.bin` bytes of Probe at `-O0`
(`Tests/Probe.O0.sidecar.json`), split out of `ExamplesSpill.lean` so each kernel check runs in a
lightweight module.
-/

namespace Fe.Sonatina.Stage3.Place.ExamplesSpill

open Fe.Sonatina Fe.Sonatina.Stage3.Place

slice1_fixture Probe "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.sidecar.json"
hex_bytes Probe.runtimeBin "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.runtime.bin"
hex_bytes Probe.initBin "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.bin"

theorem Probe.code_runtime : Probe.s.code "runtime" = Probe.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem Probe.code_init : Probe.s.code "init" = Probe.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

end Fe.Sonatina.Stage3.Place.ExamplesSpill
