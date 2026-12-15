import Fe.Sonatina.Link2.Check
import Fe.Sonatina.Link2.Read
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.IR.Load

/-!
# An immutable field read at runtime: FeCodeScalar's runtime section

FeCodeScalar (corpus v25, `feproofs/O0/FeCodeScalar`) keeps one `u256` in the code, set by `init(value)` and returned by
`get`.  `runtime_hrefines_fe` is link 2 for its whole runtime section: the arm's ABI function computes the field's address
from the end of the code, `s = evm_code_size; a = add s -32`, as fe-spec's `fieldRef` does, and the arm's body reads it with
`evm_code_load a`.
-/

namespace Fe.Link2.FeCodeScalar

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

fe_library lib from "Fe/Sonatina/Link2/Tests/FeCodeScalar.O0.spec-ir.library.json"
fe_program P from "Fe/Sonatina/Link2/Tests/FeCodeScalar.O0.spec-ir.json" using lib

select_fixture ir "Fe/Sonatina/Link2/Tests/FeCodeScalar.O0.sidecar.json"
select_unoptimized irU "Fe/Sonatina/Link2/Tests/FeCodeScalar.O0.sidecar.json" like ir

/- The compiler's lowering record of the same compile. -/
link2_plan records from "Fe/Sonatina/Link2/Tests/FeCodeScalar.O0.link2.json"
  for P from "Fe/Sonatina/Link2/Tests/FeCodeScalar.O0.spec-ir.json" using lib
  on irU from "Fe/Sonatina/Link2/Tests/FeCodeScalar.O0.sidecar.json"

/-- FeCodeScalar's plan table: the compiler's records, no arm left out. -/
def plan : Plan := { fns := records, uncovered := [] }

/-- FeCodeScalar has one immutable word. -/
theorem immutables (initLen runtimeLen : Nat) : (feModel P initLen runtimeLen).immutables = 32 := by
  rfl

theorem runtime_ok : runtimeOk P irU.module irU.runtimeEntry plan = true := by decide +kernel

/-- **Link 2 for FeCodeScalar's runtime section**: every run of it on calldata that fits ends as fe-spec's `runtime` of the
    program does, the immutable field read from the end of the code that runs. -/
theorem runtime_hrefines_fe (si sr : List (String × Nat × Nat)) (initLen runtimeLen : Nat) :
    HRefinesFe (Object.ofModule irU.module irU.initEntry irU.runtimeEntry si sr) (feModel P initLen runtimeLen)
      CalldataFits := by
  intro I σ A feed out ho ha hout
  exact runtimeOk_sound runtime_ok si sr initLen runtimeLen [] I σ A feed out ho
    ⟨ha, fun _ _ hmem => nomatch hmem⟩ hout

/-! ## Refused -/

/-- `irU.module` with every instruction changed by `f`. -/
def mapInsts (f : HInst → HInst) : HModule :=
  { irU.module with funcs := irU.module.funcs.map fun g =>
      { g with blocks := g.blocks.map fun b => { b with body := b.body.map fun s => { s with inst := f s.inst } } } }

/-- The field's address taken 64 bytes before the end of the code, where fe-spec's `fieldRef` takes 32. -/
theorem reject_offset :
    runtimeOk P (mapInsts fun
      | .base (.bin .add x (.imm 256 n)) =>
        .base (.bin .add x (.imm 256 (if n = 2 ^ 256 - 32 then 2 ^ 256 - 64 else n)))
      | i => i) irU.runtimeEntry plan = false := by decide +kernel

/-- The field's address taken from the length of the calldata. -/
theorem reject_base :
    runtimeOk P (mapInsts fun
      | .base (.evm .codeSize []) => .base (.evm .calldataSize [])
      | i => i) irU.runtimeEntry plan = false := by decide +kernel

/-- The arm reads the field's address in storage. -/
theorem reject_read :
    runtimeOk P (mapInsts fun
      | .base (.evm .codeLoad a) => .base (.evm .sload a)
      | i => i) irU.runtimeEntry plan = false := by decide +kernel

/-- The arm's record says the field lies in storage. -/
theorem reject_class :
    checkFns P irU.module [records.«__FeCodeScalar_recv_0_0»] = true ∧
      checkFns P irU.module [{ records.«__FeCodeScalar_recv_0_0» with
        params := [⟨.effect 0, .stateRef .storage⟩] }] = false := by decide +kernel

/-- The rewriting itself changes nothing the checker refuses. -/
theorem accept_mapInsts : runtimeOk P (mapInsts id) irU.runtimeEntry plan = true := by decide +kernel

end Fe.Link2.FeCodeScalar
