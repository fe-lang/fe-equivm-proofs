import Fe.Sonatina.Stage3.Steps.S13FixtureElab
import Fe.Sonatina.Stage3.Steps.S13Check
import Fe.Sonatina.Stage3.Steps.PreCheck
import Fe.Sonatina.Stage3.Steps.MemCheck

/-!
# S13 fixture and kernel checks on StorageOther (`-O0`)

Split out of `S13Examples.lean` so `StorageOther`'s fixture and kernel checks run without importing
`Slice3b.lean`, `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

s13_fixture StorageOther "Fe/Sonatina/Stage3/Steps/S13Tests/StorageOther.O0.sidecar.json"

theorem StorageOther.mem_core :
    Mem.checkCore StorageOther.mem (StorageOther.pre.before StorageOther.before) = true := by
  decide +kernel

theorem StorageOther.mem_raw_len : StorageOther.mem.rawMemoryCleanup.length = 22 := by
  decide +kernel

theorem StorageOther.mem_raw_empty : Group.allEmpty StorageOther.mem.rawMemoryCleanup = true := by
  decide +kernel

theorem StorageOther.mem_isEmpty : StorageOther.mem.isEmpty = true := by decide +kernel

theorem StorageOther.pre_check : Pre.check StorageOther.pre StorageOther.before = true := by
  decide +kernel

theorem StorageOther.pre_isEmpty : StorageOther.pre.isEmpty = true := by decide +kernel

theorem StorageOther.s13_check : check StorageOther.before StorageOther.after = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
