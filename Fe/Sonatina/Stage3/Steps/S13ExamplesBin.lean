import Fe.Sonatina.Stage3.Place.Examples
import Fe.Sonatina.Stage3.Steps.S13Examples

/-!
# FeConstant's bytes to the IR before the memory legalization

`slice3b_sound` for FeConstant as corpus v16 builds it at `-O0`, with every hypothesis decided by the
kernel: the three of `Place.Examples` (`validate`, `check`, `placeCheck`, for the Slice-1 fixture
`Place.Examples.FeConstant`), the split (`S13.check` from `S13.Examples.FeConstant.before` to the
Slice-1 fixture's object: the two fixtures are the same sidecar file), the four early passes
(`Pre.check`, empty) and the memory legalization (`Mem.check`: its composite step, 17 functions of
the runtime, by `MemLeg.checkUpdate`).  The bytes the compiler wrote (the `.bin` files) refine the
object `FeConstant.mem.before (FeConstant.pre.before FeConstant.before)`, the IR as `lowered` records
it, before `legalize_edge_split`, `mem_legalize` and `mem_cleanup`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

/-- The split, from the object before it to the Slice-1 fixture's (the same sidecar file as the S13
fixture's, so it is the object `FeConstant.after` of `S13Examples`). -/
theorem FeConstant.s13_check_h :
    check FeConstant.before _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.h = true := by
  decide +kernel

/-- FeConstant's bytes refine the IR before its memory legalization, on every call and
deployment. -/
theorem FeConstant.refines_code :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.s.code "runtime")
        (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.s.code "init")
        (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)) (fun _ => True)
        CalldataFits :=
  slice3b_sound _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck FeConstant.s13_check_h
    FeConstant.pre_check FeConstant.mem_check

/-- `FeConstant.refines_code` of the bytes of the corpus `.bin` files. -/
theorem FeConstant.refines_bin_h00 :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin
        (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin
        (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)) (fun _ => True)
        CalldataFits := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime,
    ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init]
  exact FeConstant.refines_code

end Fe.Sonatina.Stage3.Place.S13.Examples
