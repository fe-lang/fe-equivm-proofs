import Fe.Sonatina.Link2.Checker
import Fe.Sonatina.Link2.Read
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.IR.Load

/-!
# The heap tier's check of a function accepts `mapping_slot` and refuses altered copies

The program is corpus v25's `top265-O0/for_mut_index_base/C` (`-O0`, fixtures `Link2/Tests/IndexBase.O0.*`).
`heapFuncOk` finds the variants of its `mapping_slot` and walks each beside its body; the function ends with the slice
lent to `keccak256` (`windowOk`) and the buffer's drop (`dropBufOk`).  Each refusal changes one instruction of U, or the
budget.  The kernel decides them all.
-/

namespace Fe.Link2.HeapWalkTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

fe_library lib from "Fe/Sonatina/Link2/Tests/IndexBase.O0.spec-ir.library.json"
fe_program P from "Fe/Sonatina/Link2/Tests/IndexBase.O0.spec-ir.json" using lib

select_fixture ir "Fe/Sonatina/Link2/Tests/IndexBase.O0.sidecar.json"
select_unoptimized irU "Fe/Sonatina/Link2/Tests/IndexBase.O0.sidecar.json" like ir

link2_plan records from "Fe/Sonatina/Link2/Tests/IndexBase.O0.link2.json"
  for P from "Fe/Sonatina/Link2/Tests/IndexBase.O0.spec-ir.json" using lib
  on irU from "Fe/Sonatina/Link2/Tests/IndexBase.O0.sidecar.json"

/-- The records `mapping_slot`'s own reaches. -/
def fns : List FnRec := closure irU.module records records.mapping_slot

/-- The module with the instructions of `mapping_slot` changed by `g`. -/
def withInst (g : HInst → HInst) : HModule :=
  { irU.module with funcs := irU.module.funcs.map fun f =>
      if f.name == "mapping_slot" then
        { f with blocks := f.blocks.map fun b => { b with body := b.body.map fun i => { i with inst := g i.inst } } }
      else f }

/-- The check of `mapping_slot` in the module `U`, given `n` bytes. -/
def ok (U : HModule) (n : Nat) : Bool := heapFuncOk P U [("mapping_slot", n)] fns records.mapping_slot

theorem accept : ok (withInst id) 64 = true := by decide +kernel

/-- It takes 64 bytes. -/
theorem reject_budget : ok (withInst id) 63 = false := by decide +kernel

/-- The slice's length before its address. -/
theorem reject_slice : ok (withInst fun
    | .aggMake ty [x, y] => .aggMake ty [y, x]
    | i => i) 64 = false := by decide +kernel

/-- A slice of 32 bytes. -/
theorem reject_length : ok (withInst fun
    | .aggMake ty [x, _] => .aggMake ty [x, .op (.imm 256 32)]
    | i => i) 64 = false := by decide +kernel

/-- The key written again in the second word. -/
theorem reject_word : ok (withInst fun
    | .base (.mstore p _ ty) => .base (.mstore p (.var 1) ty)
    | i => i) 64 = false := by decide +kernel

/-- The second word written over the first. -/
theorem reject_offset : ok (withInst fun
    | .base (.bin .add x _) => .base (.bin .add x (.imm 256 0))
    | i => i) 64 = false := by decide +kernel

/-- `keccak256` of the buffer, in place of the slice. -/
theorem reject_callee : ok (withInst fun
    | .base (.call "keccak256" _) => .base (.call "keccak256" [.var 11])
    | i => i) 64 = false := by decide +kernel

end Fe.Link2.HeapWalkTests
