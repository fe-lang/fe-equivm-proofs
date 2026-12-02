import Fe.Sonatina.Stage3.Place.Examples
import Fe.Sonatina.Stage3.Steps.S13Examples

/-!
# FeConstant's and FeERC20's bytes to the IR before the memory legalization

`slice3b_sound` for FeConstant and FeERC20 as corpus v16 builds them at `-O0`, with every hypothesis
decided by the kernel: the three of `Place.Examples` (`validate`, `check`, `placeCheck`, for the Slice-1 fixture
`Place.Examples.FeConstant`), the split (`S13.check` from `S13.Examples.FeConstant.before` to the
Slice-1 fixture's object: the two fixtures are the same sidecar file), the four early passes
(`Pre.check`, empty) and the memory legalization (`Mem.check`: its composite step, 17 functions of
FeConstant's runtime and 75 functions of FeERC20's, by `MemLeg.checkUpdate`).  The bytes the compiler
wrote (the `.bin` files) refine the object `FeConstant.mem.before (FeConstant.pre.before
FeConstant.before)`, the IR as `lowered` records it, before `legalize_edge_split`, `mem_legalize` and
`mem_cleanup` (and likewise for FeERC20).  The deployment and globals links of Slice 3b are
instantiated at the same objects, with `deployCheck` and `embedsGlobals` decided by the kernel
(`slice3b_deploy_code`, `slice3b_globalsRead`).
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

/-- A deployment by FeConstant's init bytes that succeeds deploys its runtime bytes, unless the init
section of the object before the memory legalization has a run that is `ub` or `exhausted` under the
call's real feed (`slice3b_deploy_code`; `deployCheck` decided by the kernel). -/
theorem FeConstant.deploy_code_bin {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧
        ((FeConstant.mem.before (FeConstant.pre.before FeConstant.before)).Deploy args I
            (World.init σ A feed) .ub ∨
          (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)).Deploy args I
            (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime]
  exact slice3b_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.deployCheck FeConstant.s13_check_h
    FeConstant.pre_check FeConstant.mem_check hI ho hperm hcf hx

/-- The bytes embed the sections' globals, so the code reads each global of the object before the
memory legalization at its symbol (`slice3b_globalsRead`; `embedsGlobals` decided by the kernel). -/
theorem FeConstant.embedsGlobals :
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.s.embedsGlobals
      _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.h = true := by
  decide +kernel

theorem FeConstant.globalsRead_mem :
    (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)).runtime.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin ∧
      (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)).init.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime,
    ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init]
  exact slice3b_globalsRead (r := FeConstant.pre) (m := FeConstant.mem) FeConstant.s13_check_h
    (embedsGlobals_read FeConstant.embedsGlobals)

/-! ## FeERC20 -/

/-- The split, from the object before it to the Slice-1 fixture's (the same sidecar file as the S13
fixture's). -/
theorem FeERC20.s13_check_h :
    check FeERC20.before _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.h = true := by
  decide +kernel

/-- FeERC20's bytes refine the IR before its memory legalization, on every call and deployment. -/
theorem FeERC20.refines_code :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.s.code "runtime")
        (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.s.code "init")
        (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)) (fun _ => True)
        CalldataFits :=
  slice3b_sound _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck FeERC20.s13_check_h
    FeERC20.pre_check FeERC20.mem_check

/-- `FeERC20.refines_code` of the bytes of the corpus `.bin` files. -/
theorem FeERC20.refines_bin_h00 :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin
        (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin
        (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)) (fun _ => True)
        CalldataFits := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime,
    ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init]
  exact FeERC20.refines_code

theorem FeERC20.deploy_code_bin {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧
        ((FeERC20.mem.before (FeERC20.pre.before FeERC20.before)).Deploy args I
            (World.init σ A feed) .ub ∨
          (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)).Deploy args I
            (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime]
  exact slice3b_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.deployCheck FeERC20.s13_check_h
    FeERC20.pre_check FeERC20.mem_check hI ho hperm hcf hx

theorem FeERC20.embedsGlobals :
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.s.embedsGlobals
      _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.h = true := by
  decide +kernel

theorem FeERC20.globalsRead_mem :
    (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)).runtime.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin ∧
      (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)).init.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime,
    ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init]
  exact slice3b_globalsRead (r := FeERC20.pre) (m := FeERC20.mem) FeERC20.s13_check_h
    (embedsGlobals_read FeERC20.embedsGlobals)

end Fe.Sonatina.Stage3.Place.S13.Examples
