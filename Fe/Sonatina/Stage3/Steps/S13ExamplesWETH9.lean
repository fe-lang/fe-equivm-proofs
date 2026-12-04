import Fe.Sonatina.Stage3.Steps.S13Examples

/-!
# `Pre.check` on WETH9, with a `keccak_words` step

`S13Examples.lean` for a contract whose `keccak_words` step is not empty: WETH9 as corpus v18 builds
it at `-O0` (`Place/Tests/WETH9.O0.sidecar.json`) has the pass in both sections (the function
`keccak_words`, one word).  The kernel decides `Pre.check` of its record: `checkKeccakWords` is
`S11a.checkUpdate`, which finds the one function the step lists among the 226 of the runtime (and the
init section's) by name and checks it against the object after the pass, without building the object
before the pass or comparing the other functions; and `S13.check` of the edge split, so that
`WETH9.refines_h0` ends at the object before `fold_fresh`, as `FeConstant.refines_h0` does.  Building
the file alone takes about 13 s and 3.8 GB resident, of which `s13_fixture` is 12.7 s and 3.7 GB; the
kernel's check of `WETH9.pre_check` is about 0.3 s.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

s13_fixture WETH9 "Fe/Sonatina/Stage3/Place/Tests/WETH9.O0.sidecar.json"

/-- The four early passes of WETH9 are accepted: `keccak_words` by S11a, the others as empty. -/
theorem WETH9.pre_check : Pre.check WETH9.pre WETH9.before = true := by
  decide +kernel

theorem WETH9.s13_check : check WETH9.before WETH9.after = true := by
  decide +kernel

/-- WETH9's object before `fold_fresh` refines to the handover object `source_ir` gives. -/
theorem WETH9.refines_h0 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (WETH9.pre.before WETH9.before) WETH9.after :=
  (Pre.check_sound rc ic WETH9.pre_check).trans (S13.check_sound rc ic WETH9.s13_check)

/-- WETH9's memory legalization changed 111 functions (14 of the init section, 97 of the runtime):
`Mem.check` accepts the record, the composite step by `MemLeg.checkUpdate` (tier 2b: aggregate
`mload`s and the `extract_value`s, `mstore`s and `agg.make`s that derive from them), run by the
kernel on the object after the step. -/
theorem WETH9.mem_check :
    Mem.check WETH9.mem (WETH9.pre.before WETH9.before) = true := by
  decide +kernel

/-- The object before the memory legalization refines to the handover object `source_ir` gives. -/
theorem WETH9.refines_h00 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (WETH9.mem.before (WETH9.pre.before WETH9.before)) WETH9.after :=
  (Mem.check_sound rc ic WETH9.mem_check).trans (WETH9.refines_h0 rc ic)

end Fe.Sonatina.Stage3.Place.S13.Examples
