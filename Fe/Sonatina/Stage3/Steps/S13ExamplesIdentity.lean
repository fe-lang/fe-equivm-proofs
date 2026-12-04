import Fe.Sonatina.Stage3.Steps.S13Examples

/-!
# `Mem.check` on a contract with an aggregate `phi`

`S13ExamplesWETH9.lean` for the `Identity` precompile of the corpus (`top265-O0/Precompiles/Identity`,
corpus v18 at `-O0`, `Place/Tests/Identity.O0.sidecar.json`, the file `Place/ExamplesIdentity.lean`
reads too): the smallest sidecar whose memory legalization has an aggregate `phi` (the function
`try_alloc_bytes` of its runtime: the `phi` of the result of an allocation, a pointer or nothing, taken
from two `agg.make`s, with its copies at the end of the predecessors) and which every check of
`slice3b_sound` accepts.  The kernel decides `Pre.check`,
`S13.check` and `Mem.check` of its record, whose composite step `MemLegTunnel.checkUpdate` checks
11 functions (tier 3), and `Identity.refines_h00` ends at the object before the memory legalization.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

s13_fixture Identity "Fe/Sonatina/Stage3/Place/Tests/Identity.O0.sidecar.json"

/-- The four early passes of Identity are accepted (all of them empty or `keccak_words` by S11a). -/
theorem Identity.pre_check : Pre.check Identity.pre Identity.before = true := by
  decide +kernel

theorem Identity.s13_check : check Identity.before Identity.after = true := by
  decide +kernel

/-- Identity's object before `fold_fresh` refines to the handover object `source_ir` gives. -/
theorem Identity.refines_h0 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (Identity.pre.before Identity.before) Identity.after :=
  (Pre.check_sound rc ic Identity.pre_check).trans (S13.check_sound rc ic Identity.s13_check)

/-- Identity's memory legalization changed 11 functions: `Mem.check` accepts the record, the composite
step by `MemLegTunnel.checkUpdate` (tier 3: aggregate `phi`s and their copies, with the removal of
the empty blocks the cleanup leaves), run by the kernel on the object after the step. -/
theorem Identity.mem_check :
    Mem.check Identity.mem (Identity.pre.before Identity.before) = true := by
  decide +kernel

/-- The object before the memory legalization refines to the handover object `source_ir` gives. -/
theorem Identity.refines_h00 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (Identity.mem.before (Identity.pre.before Identity.before)) Identity.after :=
  (Mem.check_sound rc ic Identity.mem_check).trans (Identity.refines_h0 rc ic)

end Fe.Sonatina.Stage3.Place.S13.Examples
