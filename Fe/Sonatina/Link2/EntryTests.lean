import Fe.Sonatina.Link2.FeConstant
import Fe.Sonatina.Stage3.Steps.SelectExamples

/-!
# Tests of link 2's checker on a whole compile (tip T3)

`Holder` (corpus v22 `top265-O0/WETH9/Holder`, `-O0`; fixtures in `Link2/Tests/`) exercises what FeConstant does not:
B2 with a user init (a call of `__Holder_init` with no effect argument), payable entries (no guard), B4 with a fallback
arm as the dispatch's default, and B5 on that fallback, whose body `checkFn` accepts.  Its other arm, `cycle`, decodes
its message, so the plan leaves it out.  The instances below are the checker's soundness at Holder's plan; no chain
instance exists for Holder, so they are not composed with one.

The rejected plans and modules are one per reason the checker refuses: an arm that decodes claimed covered (Holder's
`cycle`, FeConstant's `answer`), and an init ABI function that omits the call of `init` when `init`'s body has something
to do (Holder's `init` defines a unit value).
-/

namespace Fe.Link2.Holder

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

fe_library lib from "Fe/Sonatina/Link2/Tests/Holder.O0.spec-ir.library.json"
fe_program P from "Fe/Sonatina/Link2/Tests/Holder.O0.spec-ir.json" using lib

select_fixture ir "Fe/Sonatina/Link2/Tests/Holder.O0.sidecar.json"
select_unoptimized irU "Fe/Sonatina/Link2/Tests/Holder.O0.sidecar.json" like ir

/-- The plan of `__Holder_init() { jump 1; return }`: `define v0 = const ()` is nothing, `return none` the `return`. -/
def initRec : FnRec where
  symbol := "__Holder_init"
  origin := .body P.fn.«weth9::tests::Holder::init».id [] false
  params := []
  ret := .erased
  prologue := []
  blocks := [(0, [1])]
  helpers := []
  values := [(0, .erased)]
  roots := []
  stmts := [(0, [⟨1, 0, 0⟩])]
  phis := []

/-- The plan of the fallback arm's body, `__Holder_recv_1_0() { jump 1; return }`, the same shape. -/
def fallbackRec : FnRec :=
  { initRec with symbol := "__Holder_recv_1_0", origin := .body P.fn.«weth9::tests::Holder::recv1::arm0».id [] false }

/-- Holder's plan table: its entry functions, the two bodies they call, and `cycle` (arm 0) left out. -/
def plan : Plan where
  fns := [
    .ofEntry "contract_init_root_Holder" .initRoot,
    .ofEntry "contract_init_abi_Holder" (.initAbi true),
    initRec,
    .ofEntry "contract_runtime_root_Holder" .runtimeRoot,
    .ofEntry "contract_recv_abi_Holder_1" (.recvAbi 0),
    .ofEntry "contract_recv_abi_Holder_fallback" (.recvAbi 1),
    fallbackRec]
  uncovered := [0]

/-- The checker accepts Holder's plan, by the kernel. -/
theorem check_ok : check P irU plan = true := by decide +kernel

/-- The init section returns the code of the runtime embed. -/
theorem embed : initEmbed? irU.module irU.initEntry = some "&Holder_runtime" := by decide +kernel

/-- Holder's runtime against its program on every call that does not pick `cycle`: the calls the fallback takes. -/
theorem runtime_hrefines_fe (si sr : List (String × Nat × Nat)) :
    HRefinesFe (Object.ofModule irU.module irU.initEntry irU.runtimeEntry si sr) (feModel P 4289 4262)
      (fun I => CalldataFits I ∧ plan.Covers P I) :=
  check_runtime_sound check_ok si sr 4289 4262 []

/-- Holder's deployment against its program, for creation code that holds the runtime bytes at the runtime embed. -/
theorem deploy_hrefines_fe {si sr : List (String × Nat × Nat)} (hsym : si.lookup "&Holder_runtime" = some (27, 4262))
    {creation runtime : ByteArray} (hread : ∀ args, (creation ++ args).readWithPadding 27 4262 = runtime) :
    HRefinesDeployFe (Object.ofModule irU.module irU.initEntry irU.runtimeEntry si sr) (feModel P 4289 4262) creation
      runtime (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  check_deploy_sound check_ok embed hsym hread 4289 4262 [] _ _

/-- A call shorter than a selector takes the fallback, which the plan covers. -/
theorem covers_short {I : ExecutionEnv} (h : I.calldata.size < 4) : plan.Covers P I := by
  intro i hi
  have ha : armOf P I.calldata = some 1 := by
    simp only [armOf, h, ite_true]
    decide +kernel
  rw [ha] at hi
  cases hi
  decide

/-! ## Rejected -/

/-- `cycle` claimed covered: its ABI function decodes its message, which B5 does not take. -/
theorem reject_decode : check P irU { plan with uncovered := [] } = false := by decide +kernel

/-- The init ABI function with the call of `init` omitted. -/
def abiNoCall : HFunc where
  name := "contract_init_abi_Holder"
  params := []
  rets := []
  blocks := [
    { id := 0, phis := [], body := [], term := .base (.jump 1) },
    { id := 1, phis := [], body := [], term := .base (.ret []) }]

/-- The omission of the call of `init` when `init`'s body defines a value: the checker refuses it (POC-PLAN §0.1
    item 3, checked, not assumed). -/
theorem reject_omission :
    check P { irU with module := { irU.module with
        funcs := irU.module.funcs.map fun f => if f.name == "contract_init_abi_Holder" then abiNoCall else f } }
      { plan with fns := plan.fns.map fun r =>
          if r.symbol == "contract_init_abi_Holder" then .ofEntry r.symbol (.initAbi false) else r } = false := by
  decide +kernel

end Fe.Link2.Holder

namespace Fe.Link2.FeConstant

/-- FeConstant's `answer` claimed covered: its ABI function decodes its message and returns a value. -/
theorem reject_decode : check P irU { plan with uncovered := [] } = false := by decide +kernel

end Fe.Link2.FeConstant
