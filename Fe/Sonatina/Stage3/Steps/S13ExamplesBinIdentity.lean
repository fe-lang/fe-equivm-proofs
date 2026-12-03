import Fe.Sonatina.Stage3.Place.ExamplesIdentity
import Fe.Sonatina.Stage3.Steps.S13ExamplesIdentity

/-!
# Identity's bytes to the IR before the memory legalization

`S13ExamplesBinWETH9.lean` for the `Identity` precompile (`S13ExamplesIdentity.lean`): `slice3b_sound`
with every hypothesis decided by the kernel: the three of `Place.ExamplesIdentity`, the split, the
four early passes and the memory legalization (`Mem.check`: 11 functions by
`MemLegTunnel.checkUpdate`, one with an aggregate `phi`, tier 3).  The bytes the compiler wrote
refine the object `Identity.mem.before (Identity.pre.before Identity.before)`, the IR as `lowered`
records it, before `legalize_edge_split`, `mem_legalize` and `mem_cleanup`; the deployment and
globals links of Slice 3b are instantiated at the same object.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

/-- The split, from the object before it to the Slice-1 fixture's (the same sidecar file as the S13
fixture's). -/
theorem Identity.s13_check_h :
    check Identity.before _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.h = true := by
  decide +kernel

/-- Identity's bytes refine the IR before its memory legalization, on every call and deployment. -/
theorem Identity.refines_code :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.Identity.s.code "runtime")
        (Identity.mem.before (Identity.pre.before Identity.before)) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.Identity.s.code "init")
        (Identity.mem.before (Identity.pre.before Identity.before)) (fun _ => True)
        CalldataFits :=
  slice3b_sound _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.placeCheck Identity.s13_check_h
    Identity.pre_check Identity.mem_check

/-- `Identity.refines_code` of the bytes of the corpus `.bin` files. -/
theorem Identity.refines_bin_h00 :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.runtimeBin
        (Identity.mem.before (Identity.pre.before Identity.before)) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.initBin
        (Identity.mem.before (Identity.pre.before Identity.before)) (fun _ => True)
        CalldataFits := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_runtime,
    ← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_init]
  exact Identity.refines_code

theorem Identity.deploy_code_bin {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.runtimeBin ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧
        ((Identity.mem.before (Identity.pre.before Identity.before)).Deploy args I
            (World.init σ A feed) .ub ∨
          (Identity.mem.before (Identity.pre.before Identity.before)).Deploy args I
            (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_runtime]
  exact slice3b_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.placeCheck
    _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.deployCheck Identity.s13_check_h
    Identity.pre_check Identity.mem_check hI ho hperm hcf hx

theorem Identity.embedsGlobals :
    _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.s.embedsGlobals
      _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.h = true := by
  decide +kernel

theorem Identity.globalsRead_mem :
    (Identity.mem.before (Identity.pre.before Identity.before)).runtime.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.runtimeBin ∧
      (Identity.mem.before (Identity.pre.before Identity.before)).init.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_runtime,
    ← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_init]
  exact slice3b_globalsRead (r := Identity.pre) (m := Identity.mem) Identity.s13_check_h
    (embedsGlobals_read Identity.embedsGlobals)

end Fe.Sonatina.Stage3.Place.S13.Examples
