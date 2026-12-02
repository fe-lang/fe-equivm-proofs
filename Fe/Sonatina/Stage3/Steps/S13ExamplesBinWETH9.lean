import Fe.Sonatina.Stage3.Place.ExamplesWETH9
import Fe.Sonatina.Stage3.Steps.S13ExamplesWETH9

/-!
# WETH9's bytes to the IR before the memory legalization

`S13ExamplesBin.lean` for WETH9 as corpus v16 builds it at `-O0`: `slice3b_sound` with every
hypothesis decided by the kernel: the three of `Place.ExamplesWETH9`, the split (`S13.check` from
`S13.Examples.WETH9.before` to the Slice-1 fixture's object: the two fixtures are the same sidecar
file), the four early passes (`Pre.check`: `keccak_words` by `S11a`) and the memory legalization
(`Mem.check`: 111 functions by `MemLeg.checkUpdate`, tier 2b).  The bytes the compiler wrote refine
the object `WETH9.mem.before (WETH9.pre.before WETH9.before)`, the IR as `lowered` records it, before
`legalize_edge_split`, `mem_legalize` and `mem_cleanup`; the deployment and globals links of Slice 3b
are instantiated at the same object.

Not in the default build: `Place.ExamplesWETH9` is not (its kernel checks take about three minutes
and peak at about 21 GB resident).  Build it on its own, with
`lake build Fe.Sonatina.Stage3.Steps.S13ExamplesBinWETH9`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

/-- The split, from the object before it to the Slice-1 fixture's (the same sidecar file as the S13
fixture's). -/
theorem WETH9.s13_check_h :
    check WETH9.before _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.h = true := by
  decide +kernel

/-- WETH9's bytes refine the IR before its memory legalization, on every call and deployment. -/
theorem WETH9.refines_code :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.s.code "runtime")
        (WETH9.mem.before (WETH9.pre.before WETH9.before)) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.s.code "init")
        (WETH9.mem.before (WETH9.pre.before WETH9.before)) (fun _ => True)
        CalldataFits :=
  slice3b_sound _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.placeCheck WETH9.s13_check_h
    WETH9.pre_check WETH9.mem_check

/-- `WETH9.refines_code` of the bytes of the corpus `.bin` files. -/
theorem WETH9.refines_bin_h00 :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.runtimeBin
        (WETH9.mem.before (WETH9.pre.before WETH9.before)) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.initBin
        (WETH9.mem.before (WETH9.pre.before WETH9.before)) (fun _ => True)
        CalldataFits := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_runtime,
    ← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_init]
  exact WETH9.refines_code

theorem WETH9.deploy_code_bin {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.runtimeBin ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧
        ((WETH9.mem.before (WETH9.pre.before WETH9.before)).Deploy args I
            (World.init σ A feed) .ub ∨
          (WETH9.mem.before (WETH9.pre.before WETH9.before)).Deploy args I
            (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_runtime]
  exact slice3b_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.placeCheck
    _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.deployCheck WETH9.s13_check_h
    WETH9.pre_check WETH9.mem_check hI ho hperm hcf hx

theorem WETH9.embedsGlobals :
    _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.s.embedsGlobals
      _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.h = true := by
  decide +kernel

theorem WETH9.globalsRead_mem :
    (WETH9.mem.before (WETH9.pre.before WETH9.before)).runtime.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.runtimeBin ∧
      (WETH9.mem.before (WETH9.pre.before WETH9.before)).init.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_runtime,
    ← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_init]
  exact slice3b_globalsRead (r := WETH9.pre) (m := WETH9.mem) WETH9.s13_check_h
    (embedsGlobals_read WETH9.embedsGlobals)

end Fe.Sonatina.Stage3.Place.S13.Examples
