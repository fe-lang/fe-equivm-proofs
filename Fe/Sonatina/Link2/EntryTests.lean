import Fe.Sonatina.Link2.FeConstant
import Fe.Sonatina.Link2.S1FeScalarStore
import Fe.Sonatina.Link2.Read
import Fe.Sonatina.Stage3.Steps.SelectExamples

/-!
# Tests of link 2's checker on a whole compile (tip T3)

`Holder` (corpus v23-l2 `top265-O0/WETH9/Holder`, `-O0`; fixtures in `Link2/Tests/`) exercises what FeConstant does not:
B2 with a user init (a call of `__Holder_init` with no effect argument), payable entries (no guard), B4 with a fallback
arm as the dispatch's default, and B5 on that fallback, whose body `checkFn` accepts.  Its other arm, `cycle`, decodes
its message, so the plan leaves it out.  The instances below are the checker's soundness at Holder's plan; no chain
instance exists for Holder, so they are not composed with one.

The rejected plans and modules are one per reason the checker refuses: an arm that decodes claimed covered (Holder's
`cycle`, FeConstant's `answer`), and an init ABI function that omits the call of `init` when `init`'s body has something
to do (Holder's `init` defines a unit value).

The effect arguments the entry code passes are plain (`EffectsOk`, `ArgsRel`'s last conjunct): `runtime_hrefines_fe`
and `deploy_hrefines_fe` discharge it at Holder's fallback arm and `init`, which take no effect; FeScalarStore's
arms and `init` take its field `stored`, the whole slot 0 of storage, a plain reference.
-/

namespace Fe.Link2.Holder

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

fe_library lib from "Fe/Sonatina/Link2/Tests/Holder.O0.spec-ir.library.json"
fe_program P from "Fe/Sonatina/Link2/Tests/Holder.O0.spec-ir.json" using lib

select_fixture ir "Fe/Sonatina/Link2/Tests/Holder.O0.sidecar.json"
select_unoptimized irU "Fe/Sonatina/Link2/Tests/Holder.O0.sidecar.json" like ir

/- The compiler's lowering record of the same compile (`Tests/Holder.O0.link2.json`, corpus v23-l2's): a record per
    function of `irU` with no gap but located ones in dead code (`Read.gapsWhy`), among them
    `__Holder_init() { jump 1; return }` (`define v0 = const ()` is nothing, `return none` the `return`) and the
    fallback arm's body `__Holder_recv_1_0`, of the same shape. -/
link2_plan records from "Fe/Sonatina/Link2/Tests/Holder.O0.link2.json"
  for P from "Fe/Sonatina/Link2/Tests/Holder.O0.spec-ir.json" using lib
  on irU from "Fe/Sonatina/Link2/Tests/Holder.O0.sidecar.json"

/- The record read against another compile's spec-ir is refused: WETH9's (`Tests/WETH9.O0.spec-ir.json`, the other
    contract of the same compile directory, so it links against `lib`), whose provenance is not `P`'s. -/
/--
error: link2_plan: Fe/Sonatina/Link2/Tests/WETH9.O0.spec-ir.json is not of the compile Fe.Link2.Holder.P was loaded from
-/
#guard_msgs in
link2_plan wrong from "Fe/Sonatina/Link2/Tests/Holder.O0.link2.json"
  for P from "Fe/Sonatina/Link2/Tests/WETH9.O0.spec-ir.json" using lib
  on irU from "Fe/Sonatina/Link2/Tests/Holder.O0.sidecar.json"

/- And against another compile's sidecar: Reader's, whose module is not `irU`'s. -/
/--
error: link2_plan: the module of Fe/Sonatina/Link2/Tests/Reader.O0.sidecar.json is not the value of Fe.Link2.Holder.irU
-/
#guard_msgs in
link2_plan wrong from "Fe/Sonatina/Link2/Tests/Holder.O0.link2.json"
  for P from "Fe/Sonatina/Link2/Tests/Holder.O0.spec-ir.json" using lib
  on irU from "Fe/Sonatina/Link2/Tests/Reader.O0.sidecar.json"

/-- Holder's plan table: the compiler's records, `cycle` (arm 0) left out. -/
def plan : Plan where
  fns := records
  uncovered := [0]

/-- The checker accepts Holder's plan, by the kernel. -/
theorem check_ok : check P irU plan = true := by decide +kernel

/-- The init section returns the code of the runtime embed. -/
theorem embed : initEmbed? irU.module irU.initEntry = some "&Holder_runtime" := by decide +kernel

/-- Holder's runtime against its program on every call that does not pick `cycle`: the calls the fallback takes. -/
theorem runtime_hrefines_fe (si sr : List (String × Nat × Nat)) :
    HRefinesFe (Object.ofModule irU.module irU.initEntry irU.runtimeEntry si sr) (feModel P 4314 4287)
      (fun I => CalldataFits I ∧ plan.Covers P I) :=
  check_runtime_sound check_ok si sr 4314 4287 []

/-- Holder's deployment against its program, for creation code that holds the runtime bytes at the runtime embed. -/
theorem deploy_hrefines_fe {si sr : List (String × Nat × Nat)} (hsym : si.lookup "&Holder_runtime" = some (27, 4287))
    {creation runtime : ByteArray} (hread : ∀ args, (creation ++ args).readWithPadding 27 4287 = runtime) :
    HRefinesDeployFe (Object.ofModule irU.module irU.initEntry irU.runtimeEntry si sr) (feModel P 4314 4287) creation
      runtime (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  check_deploy_sound check_ok embed hsym hread 4314 4287 [] _ _

/-- The effect arguments of the entries `runtime_hrefines_fe` and `deploy_hrefines_fe` go through: plain, none at all
    (`ArgsRel`'s last conjunct). -/
theorem entry_effectsOk : (P.contract.runtime.arms[1]?).map (·.effects.size) = some 0 ∧
    P.contract.init.effects.size = 0 ∧ ∀ arm ∈ P.contract.runtime.arms, EffectsOk (effectArgs P arm.effects) :=
  ⟨by decide +kernel, by decide +kernel, fun _ _ => effectArgs_ok P _⟩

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

namespace Fe.Link2.FeScalarStore

/-- The entry code passes FeScalarStore's `get` and `set` arms and its `init` the field `stored` as their effect
    argument, at the whole slot 0 of storage (`effectSlot?`): a plain reference, so `ArgsRel`'s last conjunct holds there
    (each decodes its input, so no whole-entry instance of them exists yet). -/
theorem entry_effects :
    (P.contract.runtime.arms.toList.map fun arm => arm.effects.toList.map (effectSlot? P)) =
      [[some (.storage, 0)], [some (.storage, 0)]] ∧
    P.contract.init.effects.toList.map (effectSlot? P) = [some (.storage, 0)] := by
  decide +kernel

theorem entry_effectsOk : EffectsOk (effectArgs P P.contract.init.effects) ∧
    ∀ arm ∈ P.contract.runtime.arms, EffectsOk (effectArgs P arm.effects) :=
  ⟨effectArgs_ok P _, fun _ _ => effectArgs_ok P _⟩

end Fe.Link2.FeScalarStore

namespace Fe.Link2.FeConstant

/-- FeConstant's `answer` claimed covered: its ABI function decodes its message and returns a value. -/
theorem reject_decode : check P irU { plan with uncovered := [] } = false := by decide +kernel

end Fe.Link2.FeConstant
