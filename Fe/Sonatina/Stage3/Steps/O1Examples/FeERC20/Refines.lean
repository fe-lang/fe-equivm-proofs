import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.Code
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.Validate
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.CheckSpills
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.PlaceCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.S13Check
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.PreCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.MemCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.EarlyCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.HeadCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.FrontCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.SelectCheck

/-!
# FeERC20 at `-O1`: the bytes refine the module `ir` (`slice3f_sound`)

The composed theorem for FeERC20 as corpus v23 builds it at `-O1`: the bytes the compiler wrote (the `.bin` files) refine
the object the module of its own `ir` denotes, on every call and deployment, with each of the ten hypotheses of
`slice3f_sound` decided by the kernel in its own module of this directory.  At `-O1`, `ir` is the module Sonatina's
module optimizer produced, which nothing here relates to `ir_unoptimized`.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

set_option maxRecDepth 1000000

/-- FeERC20's bytes refine the object its module `ir` denotes, on every call and deployment. -/
theorem FeERC20.refines_code_ir :
    RefinesOnH .P1 (FeERC20.s.code "runtime") (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (FeERC20.s.code "init") (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3f_sound FeERC20.validate FeERC20.check FeERC20.placeCheck FeERC20.s13_check_h FeERC20.pre_check FeERC20.mem_check FeERC20.early_check FeERC20.head_check FeERC20.front_check FeERC20.select_check

/-- `FeERC20.refines_code_ir` of the bytes of the corpus `.bin` files. -/
theorem FeERC20.refines_bin_ir :
    RefinesOnH .P1 FeERC20.runtimeBin (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 FeERC20.initBin (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← FeERC20.code_runtime, ← FeERC20.code_init]
  exact FeERC20.refines_code_ir

/-- The code reads each global of the object the module denotes at its symbol (`slice3f_globalsRead`). -/
theorem FeERC20.globalsRead_ir :
    (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols).runtime.GlobalsRead FeERC20.runtimeBin ∧ (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols).init.GlobalsRead FeERC20.initBin := by
  rw [← FeERC20.code_runtime, ← FeERC20.code_init]
  exact slice3f_globalsRead (r := FeERC20.pre) (m := FeERC20.mem) (e := FeERC20.early) (d := FeERC20.head) (f := FeERC20.front)
    FeERC20.placeCheck FeERC20.s13_check_h FeERC20.head_check FeERC20.front_check FeERC20.select_check

end Fe.Sonatina.Stage3.Place.O1Examples
