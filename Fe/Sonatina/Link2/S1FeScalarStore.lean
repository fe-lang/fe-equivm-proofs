import Fe.Sonatina.Link2.FuncSim
import Fe.Sonatina.Link2.Read
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.IR.Load

/-!
# Slice S1: FeScalarStore's arm and init bodies, as functions (`s4/link2/POC-PLAN.md` §3.3, tip T2c)

`funcSim` for three functions of FeScalarStore's handover module, kernel-checked: the U functions
`__FeScalarStore_recv_0_0` (the `get` arm, `recv0::arm0`), `__FeScalarStore_recv_0_1` (the `set` arm, `recv0::arm1`)
and `__FeScalarStore_init` (`init`), each against the body it lowers.  Function-level theorems: nothing contract-level is
claimed here.

- `P`: the spec-ir of corpus v23-l2's `feproofs/O0/FeScalarStore` (`Tests/FeScalarStore.O0.spec-ir{,.library}.json`),
  loaded by `fe_program`.
- `irU`: the module `ir_unoptimized` of the same compile's sidecar (`Stage3/Steps/S13Tests/FeScalarStore.O0.sidecar.json`,
  byte-identical to corpus v23's and v23-l2's), read by `select_unoptimized` (equal to `ir` at `-O0`).
- The records (`arm0Rec`, `arm1Rec`, `initRec`) are the compiler's (§2.2), read from the same compile's lowering record
  (`Tests/FeScalarStore.O0.link2.json`) by `link2_plan`; the checker verifies every field it reads, so a wrong record
  fails the check, never the soundness.

`decode_error`, whose call of `revert_empty` U's terminal carries, is accepted (C11a's halting builtins, tip T4c7).  The
rejected tests are one per reason the checker refuses: a range cut that does not follow the block's instructions, a root
held by a parameter that does not carry its provider's effect argument, and a U function whose first block is not a
prologue.
-/

namespace Fe.Link2.FeScalarStore

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

fe_library lib from "Fe/Sonatina/Link2/Tests/FeScalarStore.O0.spec-ir.library.json"
fe_program P from "Fe/Sonatina/Link2/Tests/FeScalarStore.O0.spec-ir.json" using lib

select_fixture ir "Fe/Sonatina/Stage3/Steps/S13Tests/FeScalarStore.O0.sidecar.json"
select_unoptimized irU "Fe/Sonatina/Stage3/Steps/S13Tests/FeScalarStore.O0.sidecar.json" like ir

/- The compiler's lowering record of the same compile (`Tests/FeScalarStore.O0.link2.json`, corpus v23-l2's): a record
    per function of `irU` with no gap but located ones in dead code (`Read.gapsWhy`), `plan.«symbol»`. -/
link2_plan plan from "Fe/Sonatina/Link2/Tests/FeScalarStore.O0.link2.json"
  for P from "Fe/Sonatina/Link2/Tests/FeScalarStore.O0.spec-ir.json" using lib
  on irU from "Fe/Sonatina/Stage3/Steps/S13Tests/FeScalarStore.O0.sidecar.json"

/-- The plan of `__FeScalarStore_recv_0_0(v0) -> i256 { jump 1; v2 = evm_sload v0; return v2 }`: the `get` arm, whose
    one statement `define v0 = load (root r0) []` is the `evm_sload` of the field's slot, U parameter `v0`. -/
def arm0Rec : FnRec := plan.«__FeScalarStore_recv_0_0»

/-- The plan of `__FeScalarStore_recv_0_1(v0, v1) { jump 1; evm_sstore v1 v0; return }`: the `set` arm, argument 0 in
    `v0`, the field's slot in `v1`; `store (root r0) [] ← v0` is the `evm_sstore`, `define v1 = const ()` nothing. -/
def arm1Rec : FnRec := plan.«__FeScalarStore_recv_0_1»

/-- The plan of `__FeScalarStore_init(v0, v1) { jump 1; evm_sstore v1 v0; return }`: `define v1 = forward v0` is
    nothing (`v1` held in `v0`), the store the `evm_sstore`, the unit nothing. -/
def initRec : FnRec := plan.«__FeScalarStore_init»

/-- FeScalarStore's `get` arm, as a function: `__FeScalarStore_recv_0_0` simulates `recv0::arm0`. -/
theorem arm0_sim : FuncSim P irU.module arm0Rec :=
  checkFn_sound (fs := [arm0Rec]) (by decide +kernel) (List.mem_singleton_self _)

/-- FeScalarStore's `set` arm, as a function: `__FeScalarStore_recv_0_1` simulates `recv0::arm1`. -/
theorem arm1_sim : FuncSim P irU.module arm1Rec :=
  checkFn_sound (fs := [arm1Rec]) (by decide +kernel) (List.mem_singleton_self _)

/-- FeScalarStore's `init`, as a function: `__FeScalarStore_init` simulates `init`. -/
theorem init_sim : FuncSim P irU.module initRec :=
  checkFn_sound (fs := [initRec]) (by decide +kernel) (List.mem_singleton_self _)

/-- `decode_error`'s `define v0 = call revert_empty()`, `unreachable` after it, against U's terminal `evm_revert 0 0`:
    the halting builtin `RevertEmpty` (`haltOk`, tip T4c7). -/
theorem accept_revertEmpty : checkFns P irU.module [plan.decode_error] = true := by decide +kernel

/-! ## Rejected plans -/

/-- A range cut that does not follow the instructions: the `set` arm's unit statement said to start at instruction 0,
    where the store's range starts. -/
theorem reject_cut :
    checkFns P irU.module [{ arm1Rec with stmts := [(0, [⟨1, 0, 1⟩]), (1, [⟨1, 0, 1⟩])] }] = false := by
  decide +kernel

/-- A root held by a parameter that does not carry its provider's effect argument: the `set` arm's field said to be
    `v0`, which carries argument 0. -/
theorem reject_root : checkFns P irU.module [{ arm1Rec with roots := [(0, .param 0)] }] = false := by
  decide +kernel

/-- The `set` arm with no prologue: its first block is the block that stores. -/
def arm1NoPrologue : HFunc where
  name := "__FeScalarStore_recv_0_1"
  params := [(0, .int 256), (1, .int 256)]
  rets := []
  blocks := [
    { id := 0, phis := [], body := [{ dsts := [], inst := .base (.evm .sstore [.var 1, .var 0]) }],
      term := .base (.ret []) }]

/-- A U function whose first block is not a prologue (no `jump`), the plan otherwise the `set` arm's. -/
theorem reject_noPrologue :
    checkFns P { irU.module with funcs := [arm1NoPrologue] }
      [{ arm1Rec with blocks := [(0, [0])], stmts := [(0, [⟨0, 0, 1⟩]), (1, [⟨0, 1, 1⟩])] }] = false := by
  decide +kernel

end Fe.Link2.FeScalarStore
