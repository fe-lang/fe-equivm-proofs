import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.Code
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.Validate
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.CheckSpills
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.PlaceCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.S13Check
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.PreCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.MemCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.EarlyCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.HeadCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.FrontCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.SelectCheck

/-!
# WETH9 at `-O1`: the bytes refine the module `ir` (`slice3f_sound`)

The composed theorem for WETH9 as corpus v23 builds it at `-O1`: the bytes the compiler wrote (the `.bin` files) refine
the object the module of its own `ir` denotes, on every call and deployment, with each of the ten hypotheses of
`slice3f_sound` decided by the kernel in its own module of this directory.  At `-O1`, `ir` is the module Sonatina's
module optimizer produced, which nothing here relates to `ir_unoptimized`.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

set_option maxRecDepth 1000000

/-- WETH9's bytes refine the object its module `ir` denotes, on every call and deployment. -/
theorem WETH9.refines_code_ir :
    RefinesOnH .P1 (WETH9.s.code "runtime") (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (WETH9.s.code "init") (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3f_sound WETH9.validate WETH9.check WETH9.placeCheck WETH9.s13_check_h WETH9.pre_check WETH9.mem_check WETH9.early_check WETH9.head_check WETH9.front_check WETH9.select_check

/-- `WETH9.refines_code_ir` of the bytes of the corpus `.bin` files. -/
theorem WETH9.refines_bin_ir :
    RefinesOnH .P1 WETH9.runtimeBin (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 WETH9.initBin (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← WETH9.code_runtime, ← WETH9.code_init]
  exact WETH9.refines_code_ir

/-- The code reads each global of the object the module denotes at its symbol (`slice3f_globalsRead`). -/
theorem WETH9.globalsRead_ir :
    (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols).runtime.GlobalsRead WETH9.runtimeBin ∧ (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols).init.GlobalsRead WETH9.initBin := by
  rw [← WETH9.code_runtime, ← WETH9.code_init]
  exact slice3f_globalsRead (r := WETH9.pre) (m := WETH9.mem) (e := WETH9.early) (d := WETH9.head) (f := WETH9.front)
    WETH9.placeCheck WETH9.s13_check_h WETH9.head_check WETH9.front_check WETH9.select_check

end Fe.Sonatina.Stage3.Place.O1Examples
