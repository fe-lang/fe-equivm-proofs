import Fe.Sonatina.Stage3.Steps.S13
import Fe.Sonatina.Stage3.Steps.Slice3b
import Fe.Sonatina.Stage3.Steps.S13ExamplesWETH9Check

/-!
# `Pre.check` on WETH9, with a `keccak_words` step

`S13Examples.lean` for a contract whose `keccak_words` step is not empty: WETH9 as corpus v18 builds
it at `-O0` (`Place/Tests/WETH9.O0.sidecar.json`) has the pass in both sections (the function
`keccak_words`, one word).  The fixture and kernel checks live in `S13ExamplesWETH9Fixture` and
`S13ExamplesWETH9Check` so they run without importing `Slice3b.lean`, `H.Sem`, `EVMLean`, or
`Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- WETH9's object before `fold_fresh` refines to the handover object `source_ir` gives. -/
theorem WETH9.refines_h0 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (WETH9.pre.before WETH9.before) WETH9.after :=
  (Pre.check_sound rc ic WETH9.pre_check).trans (S13.check_sound rc ic WETH9.s13_check)

/-- WETH9's memory legalization changed 111 functions (14 of the init section, 97 of the runtime):
`Mem.check` accepts the record, the composite step by `MemLeg.checkUpdate` (tier 2b: aggregate
`mload`s and the `extract_value`s, `mstore`s and `agg.make`s that derive from them), run by the
kernel on the object after the step. -/
theorem WETH9.mem_check :
    Mem.check WETH9.mem (WETH9.pre.before WETH9.before) = true :=
  Mem.check_of_checkCore WETH9.mem_core WETH9.mem_raw_len WETH9.mem_raw_empty

/-- The object before the memory legalization refines to the handover object `source_ir` gives. -/
theorem WETH9.refines_h00 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (WETH9.mem.before (WETH9.pre.before WETH9.before)) WETH9.after :=
  (Mem.check_sound rc ic WETH9.mem_check).trans (WETH9.refines_h0 rc ic)

end Fe.Sonatina.Stage3.Place.S13.Examples
