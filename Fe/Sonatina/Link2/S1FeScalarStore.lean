import Fe.Sonatina.Link2.FuncSim
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.IR.Load

/-!
# Slice S1: FeScalarStore's arm and init bodies, as functions (`s4/link2/POC-PLAN.md` §3.3, tip T2c)

`funcSim` for three functions of FeScalarStore's handover module, kernel-checked: the U functions
`__FeScalarStore_recv_0_0` (the `get` arm, `recv0::arm0`), `__FeScalarStore_recv_0_1` (the `set` arm, `recv0::arm1`)
and `__FeScalarStore_init` (`init`), each against the body it lowers.  Function-level theorems: nothing contract-level is
claimed here.

- `P`: the spec-ir of corpus v23's `feproofs/O0/FeScalarStore` (`Tests/FeScalarStore.O0.spec-ir{,.library}.json`),
  loaded by `fe_program`.
- `irU`: the module `ir_unoptimized` of the same compile's sidecar (`Stage3/Steps/S13Tests/FeScalarStore.O0.sidecar.json`,
  byte-identical to corpus v23's), read by `select_unoptimized` (equal to `ir` at `-O0`).
- The records (`arm0Rec`, `arm1Rec`, `initRec`) are the plan C2 will write (§2.2), written here by hand; the checker
  verifies every field it reads, so a wrong record fails the check, never the soundness.

The rejected tests are one per reason the checker refuses: a range cut that does not follow the block's instructions, a
statement no template carries (`decode_error`'s call of `revert_empty`, whose U is the block's terminal), a root held by a
parameter that does not carry its provider's effect argument, and a U function whose first block is not a prologue.
-/

namespace Fe.Link2.FeScalarStore

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

fe_library lib from "Fe/Sonatina/Link2/Tests/FeScalarStore.O0.spec-ir.library.json"
fe_program P from "Fe/Sonatina/Link2/Tests/FeScalarStore.O0.spec-ir.json" using lib

select_fixture ir "Fe/Sonatina/Stage3/Steps/S13Tests/FeScalarStore.O0.sidecar.json"
select_unoptimized irU "Fe/Sonatina/Stage3/Steps/S13Tests/FeScalarStore.O0.sidecar.json" like ir

/-- The plan of `__FeScalarStore_recv_0_0(v0) -> i256 { jump 1; v2 = evm_sload v0; return v2 }`: the `get` arm, whose
    one statement `define v0 = load (root r0) []` is the `evm_sload` of the field's slot, U parameter `v0`. -/
def arm0Rec : FnRec where
  symbol := "__FeScalarStore_recv_0_0"
  origin := .body P.fn.«FeScalarStore::FeScalarStore::recv0::arm0».id [] false
  params := [⟨.effect 0, .stateRef .storage⟩]
  ret := .word 256 false
  prologue := []
  blocks := [(0, [1])]
  helpers := []
  values := [(0, .value 2)]
  roots := [(0, .param 0)]
  stmts := [(0, [⟨1, 0, 1⟩])]
  phis := []

/-- The plan of `__FeScalarStore_recv_0_1(v0, v1) { jump 1; evm_sstore v1 v0; return }`: the `set` arm, argument 0 in
    `v0`, the field's slot in `v1`; `store (root r0) [] ← v0` is the `evm_sstore`, `define v1 = const ()` nothing. -/
def arm1Rec : FnRec where
  symbol := "__FeScalarStore_recv_0_1"
  origin := .body P.fn.«FeScalarStore::FeScalarStore::recv0::arm1».id [.word 256 false] false
  params := [⟨.param 0, .word 256 false⟩, ⟨.effect 0, .stateRef .storage⟩]
  ret := .erased
  prologue := []
  blocks := [(0, [1])]
  helpers := []
  values := [(0, .value 0), (1, .erased)]
  roots := [(0, .param 1)]
  stmts := [(0, [⟨1, 0, 1⟩]), (1, [⟨1, 1, 1⟩])]
  phis := []

/-- The plan of `__FeScalarStore_init(v0, v1) { jump 1; evm_sstore v1 v0; return }`: `define v1 = forward v0` is
    nothing (`v1` held in `v0`), the store the `evm_sstore`, the unit nothing. -/
def initRec : FnRec where
  symbol := "__FeScalarStore_init"
  origin := .body P.fn.«FeScalarStore::FeScalarStore::init».id [.word 256 false] false
  params := [⟨.param 0, .word 256 false⟩, ⟨.effect 0, .stateRef .storage⟩]
  ret := .erased
  prologue := []
  blocks := [(0, [1])]
  helpers := []
  values := [(0, .value 0), (1, .value 0), (2, .erased)]
  roots := [(0, .param 1)]
  stmts := [(0, [⟨1, 0, 0⟩]), (1, [⟨1, 0, 1⟩]), (2, [⟨1, 1, 1⟩])]
  phis := []

/-- FeScalarStore's `get` arm, as a function: `__FeScalarStore_recv_0_0` simulates `recv0::arm0`. -/
theorem arm0_sim : FuncSim P irU.module arm0Rec := checkFn_sound (by decide +kernel)

/-- FeScalarStore's `set` arm, as a function: `__FeScalarStore_recv_0_1` simulates `recv0::arm1`. -/
theorem arm1_sim : FuncSim P irU.module arm1Rec := checkFn_sound (by decide +kernel)

/-- FeScalarStore's `init`, as a function: `__FeScalarStore_init` simulates `init`. -/
theorem init_sim : FuncSim P irU.module initRec := checkFn_sound (by decide +kernel)

/-! ## Rejected plans -/

/-- A range cut that does not follow the instructions: the `set` arm's unit statement said to start at instruction 0,
    where the store's range starts. -/
theorem reject_cut :
    checkFn P irU.module { arm1Rec with stmts := [(0, [⟨1, 0, 1⟩]), (1, [⟨1, 0, 1⟩])] } = false := by
  decide +kernel

/-- A statement no template carries: `decode_error`'s `define v0 = call revert_empty()`, its U the block's terminal
    `evm_revert 0 0` (template C2, tip T4). -/
theorem reject_noTemplate :
    checkFn P irU.module
      { symbol := "decode_error", origin := .body lib.fn.«<std::abi::sol::Sol as core::abi::Abi>::decode_error».id [] false,
        params := [], ret := .erased, prologue := [], blocks := [(0, [1])], helpers := [], values := [(0, .erased)],
        roots := [], stmts := [(0, [⟨1, 0, 0⟩])], phis := [] } = false := by
  decide +kernel

/-- A root held by a parameter that does not carry its provider's effect argument: the `set` arm's field said to be
    `v0`, which carries argument 0. -/
theorem reject_root : checkFn P irU.module { arm1Rec with roots := [(0, .param 0)] } = false := by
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
    checkFn P { irU.module with funcs := [arm1NoPrologue] }
      { arm1Rec with blocks := [(0, [0])], stmts := [(0, [⟨0, 0, 1⟩]), (1, [⟨0, 1, 1⟩])] } = false := by
  decide +kernel

end Fe.Link2.FeScalarStore
