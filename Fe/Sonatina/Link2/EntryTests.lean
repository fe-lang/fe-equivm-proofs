import Fe.Sonatina.Link2.FeConstant
import Fe.Sonatina.Link2.S1FeScalarStore
import Fe.Sonatina.Link2.Read
import Fe.Sonatina.Stage3.Steps.SelectExamples

/-!
# Tests of link 2's checker on a whole compile (tip T3)

`Holder` (corpus v25 `top265-O0/WETH9/Holder`, `-O0`; fixtures in `Link2/Tests/`) exercises what FeConstant does not:
B2 with a user init (a call of `__Holder_init` with no effect argument), payable entries (no guard), B4 with a fallback
arm as the dispatch's default, and B5/S6 on that fallback, whose body `checkFn` accepts.  Its other arm, `cycle`,
calls `decode_runtime_args` whose record is absent (T5 memory-class gaps), so the plan leaves it out.  The instances
below are the checker's soundness at Holder's plan; no chain instance exists for Holder, so they are not composed with
one.

The rejected plans and modules check what the checker refuses: an arm whose `decode` / `return_value` callee has no
record (Holder's `cycle`, FeConstant's `answer`), an init ABI function that omits the call of `init` when `init`'s body
has something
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

/- The compiler's lowering record of the same compile (`Tests/Holder.O0.link2.json`, corpus v25's): a record per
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

/-- `cycle` claimed covered: its `decode` callee has no record (`link2.json` omits it on T5 gaps). -/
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
    argument, at the whole slot 0 of storage (`effectSlot?`): a plain reference, so `ArgsRel`'s last conjunct holds
    there (each decodes its input, so no whole-entry instance of them exists yet). -/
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

/-- FeConstant's `answer` claimed covered: all callees (`validate_runtime_head`, `return_value`, etc.) are accepted. -/
theorem accept_full : check P irU { plan with uncovered := [] } = true := by decide +kernel

/-- FeConstant's `answer` claimed covered with a callee record (`return_value`) omitted: refused. -/
theorem reject_decode :
    check P irU { fns := plan.fns.filter (·.symbol != "return_value"), uncovered := [] } = false := by
  decide +kernel

end Fe.Link2.FeConstant

/-! ## S6 entry glue: decoding, `obj.alloc`, `extract_value`, effects, and `return_value` -/

namespace Fe.Link2.EntryS6

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

def tyInfo (name : String) (kind : TyKind) (mem : Option MemLayout := none) : TypeInfo :=
  { name, kind, memory := mem, storage := none, pinned := none, dynString := false,
    dropGlue := false, needsDrop := false, dropImpl := none }

def mkBody (paramCount : Nat) (inputs : Array Input) (values : Array ValueInfo)
    (stmts : Array Statement) (term : Terminator) : Body :=
  { paramCount, inputs, values, roots := #[], blocks := #[⟨#[], stmts, term⟩], entry := 0,
    unsafeSplits := #[], drops := none, entries := #[], requirements := #[] }

def mkFnRec (symbol : String) (origin : Origin) (params : List ParamRec) (ret : Class)
    (values : List (Nat × ValSrc) := []) (stmts : List (Nat × List URange) := []) : FnRec :=
  { symbol, origin, params, ret, prologue := [], blocks := [(0, [1])], helpers := [],
    values, roots := [], stmts, phis := [], paramStores := [], edges := [], sides := [], terms := [] }

def mkAbiFunc (name : String) (stmts : List HStmt) (term : HTerm) : HFunc :=
  { name, params := [], rets := [], blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(0, .int 256)], .base (.evm .callValue [])⟩,
               ⟨[(1, .int 1)], .base (.cmp .eq (.var 0) (.imm 256 0))⟩,
               ⟨[(2, .int 1)], .base (.isZero (.var 1))⟩], .base (.br (.var 2) 2 3)⟩,
      ⟨2, [], [], .base (.evmRevert (.imm 256 0) (.imm 256 0))⟩,
      ⟨3, [], stmts, term⟩] }

def unitT : Fe.Sonatina.Ty := .struct "Evm"
def msg1T : Fe.Sonatina.Ty := .struct "Msg1"
def msg2T : Fe.Sonatina.Ty := .struct "Msg2"

/-- Synthetic types: 0=`Evm` (empty struct), 1=`u256`, 2=`Msg1`, 3=`Msg2`, 4=`&mut Evm` (`zeroRef`). -/
def types : Array TypeInfo := #[
  tyInfo "Evm" (.struct #[]) (some ⟨0, some (.product (some #[]))⟩),
  tyInfo "u256" (.int 256 false) (some ⟨32, none⟩),
  tyInfo "Msg1" (.struct #[⟨some "a", 1⟩]) (some ⟨32, some (.product (some #[0]))⟩),
  tyInfo "Msg2" (.struct #[⟨some "a", 1⟩, ⟨some "b", 1⟩]) (some ⟨64, some (.product (some #[0, 32]))⟩),
  tyInfo "MutEvm" (.capability .mut 0) none
]

/-- Synthetic funcs:
    0: ReturnWord, 1: init (empty), 2: dec0 (0-field agg), 3: dec1 ({42}), 4: dec2 ({11, 22}),
    5: arm0 (0-arg -> u256), 6: arm1 (1-arg -> u256), 7: arm2 (2-arg -> unit),
    8: ret (2 params, calls ReturnWord, unreachable), 9: retBad (returns instead of noRet),
    10: decNonAgg (returns int instead of agg). -/
def funcs : Array Fe.IR.Func := #[
  { name := "rw", mayReturn := false, kind := .intrinsic (.builtin .ReturnWord) #[1] 0 #[] },
  { name := "init", mayReturn := true, kind := .body .init false false 0 (mkBody 0 #[] #[] #[] (.return none)) },
  { name := "dec0", mayReturn := true, kind := .body .func false false 0
      (mkBody 1 #[] #[⟨0, false, .statement 0 0, none⟩]
        #[⟨0, .define 0 (.aggregateMake 0 #[])⟩] (.return (some ⟨0, .copy⟩))) },
  { name := "dec1", mayReturn := true, kind := .body .func false false 2
      (mkBody 1 #[] #[⟨1, false, .statement 0 0, none⟩, ⟨2, false, .statement 0 1, none⟩]
        #[⟨0, .define 0 (.const (.value (.int 1 ⟨42⟩)))⟩,
          ⟨1, .define 1 (.aggregateMake 2 #[⟨0, .copy⟩])⟩]
        (.return (some ⟨1, .copy⟩))) },
  { name := "dec2", mayReturn := true, kind := .body .func false false 3
      (mkBody 1 #[] #[⟨1, false, .statement 0 0, none⟩, ⟨1, false, .statement 0 1, none⟩,
                      ⟨3, false, .statement 0 2, none⟩]
        #[⟨0, .define 0 (.const (.value (.int 1 ⟨11⟩)))⟩,
          ⟨1, .define 1 (.const (.value (.int 1 ⟨22⟩)))⟩,
          ⟨2, .define 2 (.aggregateMake 3 #[⟨0, .copy⟩, ⟨1, .copy⟩])⟩]
        (.return (some ⟨2, .copy⟩))) },
  { name := "arm0", mayReturn := true, kind := .body .recv false false 1
      (mkBody 0 #[] #[⟨1, false, .statement 0 0, none⟩]
        #[⟨0, .define 0 (.const (.value (.int 1 ⟨7⟩)))⟩] (.return (some ⟨0, .copy⟩))) },
  { name := "arm1", mayReturn := true, kind := .body .recv false false 1
      (mkBody 1 #[⟨.param 0 .storage false, .value 0⟩] #[⟨1, false, .entryParam 0, none⟩]
        #[] (.return (some ⟨0, .copy⟩))) },
  { name := "arm2", mayReturn := true, kind := .body .recv false false 0
      (mkBody 2 #[⟨.param 0 .storage false, .value 0⟩, ⟨.param 1 .storage false, .value 1⟩]
        #[⟨1, false, .entryParam 0, none⟩, ⟨1, false, .entryParam 1, none⟩]
        #[] (.return none)) },
  { name := "ret", mayReturn := false, kind := .body .func false false 0
      (mkBody 2 #[⟨.param 1 .storage false, .value 0⟩]
        #[⟨1, false, .entryParam 0, none⟩, ⟨0, false, .statement 0 0, none⟩]
        #[⟨0, .define 1 (.call "" 0 #[⟨0, .copy⟩] #[])⟩] .unreachable) },
  { name := "retBad", mayReturn := true, kind := .body .func false false 0
      (mkBody 2 #[⟨.param 1 .storage false, .value 0⟩] #[⟨1, false, .entryParam 0, none⟩]
        #[] (.return none)) },
  { name := "decNonAgg", mayReturn := true, kind := .body .func false false 0
      (mkBody 1 #[] #[⟨0, false, .statement 0 0, none⟩]
        #[⟨0, .define 0 (.const (.value .unit))⟩] (.return (some ⟨0, .copy⟩))) }
]

def effRoot : EntryEffect := ⟨0, 0, .rootProvider⟩
def effField : EntryEffect := ⟨1, 1, .contractField 0⟩

def mkArm (name : String) (func : FuncId) (fallback : Bool) (sel : Option Nat)
    (argFields : Array Nat) (decode : Option FuncId) (returnValue : Option FuncId)
    (effects : Array EntryEffect := #[]) : ArmPlan :=
  { name, func, payable := false, fallback, selector := sel, signature := none, argsTy := 0,
    argFields, decode, retTy := if returnValue.isSome then some 1 else none, returnValue, effects }

/-- Arms covering all S6 patterns:
    0: decode1 + 1-arg extract + returnValue = none
    1: decode2 + 2-arg extract + returnValue = none
    2: decode0 (erased) + return_value (ret_1)
    3: decode0 (erased) + return_value (ret_2)
    4: decode1 + 1-arg extract + return_value (ret_2) + rootProvider & contractField effects (fallback) -/
def arms : Array ArmPlan := #[
  mkArm "a_dec1_noret" 6 false (some 1) #[0] (some 3) none,
  mkArm "a_dec2_noret" 7 false (some 2) #[0, 1] (some 4) none,
  mkArm "a_dec0_ret1"  5 false (some 3) #[] (some 2) (some 8),
  mkArm "a_dec0_ret2"  5 false (some 4) #[] (some 2) (some 8),
  mkArm "a_dec1_ret2"  6 true  none     #[0] (some 3) (some 8) #[effRoot, effField]
]

def prog : Program :=
  { version := 1, target := ⟨"evm", 256⟩, types, funcs,
    contract := {
      name := some "S6",
      fields := #[⟨"f0", 1, .storage, true, ⟨0⟩, 1, none⟩],
      codeSlotCount := 0,
      init := ⟨1, false, 0, #[], none, #[]⟩,
      runtime := ⟨some 0, arms⟩ } }

def uFuncs : List HFunc := [
  -- Callees
  { name := "u_dec0", params := [(0, .objRef unitT)], rets := [],
    blocks := [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .base (.ret [])⟩] },
  { name := "u_dec1", params := [(0, .objRef unitT)], rets := [msg1T],
    blocks := [⟨0, [], [], .base (.jump 1)⟩,
               ⟨1, [], [⟨[(1, msg1T)], .aggMake msg1T [.op (.imm 256 42)]⟩], .base (.ret [.var 1])⟩] },
  { name := "u_dec2", params := [(0, .objRef unitT)], rets := [msg2T],
    blocks := [⟨0, [], [], .base (.jump 1)⟩,
               ⟨1, [], [⟨[(2, msg2T)], .aggMake msg2T [.op (.imm 256 11), .op (.imm 256 22)]⟩],
                .base (.ret [.var 2])⟩] },
  { name := "u_arm0", params := [], rets := [.int 256],
    blocks := [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .base (.ret [.imm 256 7])⟩] },
  { name := "u_arm1", params := [(0, .int 256)], rets := [.int 256],
    blocks := [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .base (.ret [.var 0])⟩] },
  { name := "u_arm1_eff", params := [(0, .int 256), (1, .objRef unitT), (2, .int 256)], rets := [.int 256],
    blocks := [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .base (.ret [.var 0])⟩] },
  { name := "u_arm2", params := [(0, .int 256), (1, .int 256)], rets := [],
    blocks := [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .base (.ret [])⟩] },
  { name := "u_ret1", params := [(0, .int 256)], rets := [],
    blocks := [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .returnWord (.var 0)⟩] },
  { name := "u_ret2", params := [(0, .objRef unitT), (1, .int 256)], rets := [],
    blocks := [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .returnWord (.var 1)⟩] },
  { name := "u_ret_hasRet", params := [(0, .int 256)], rets := [],
    blocks := [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .base (.ret [])⟩] },
  { name := "u_decNonAgg", params := [(0, .objRef unitT)], rets := [],
    blocks := [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .base (.ret [])⟩] },
  -- ABI blocks
  mkAbiFunc "abi_0" [
    ⟨[(3, .objRef unitT)], .objAlloc unitT⟩,
    ⟨[(4, msg1T)], .base (.call "u_dec1" [.var 3])⟩,
    ⟨[(5, .int 256)], .extractConst (.var 4) 0⟩,
    ⟨[(6, .int 256)], .base (.call "u_arm1" [.var 5])⟩
  ] (.base (.evmReturn (.imm 256 0) (.imm 256 0))),
  mkAbiFunc "abi_1" [
    ⟨[(3, .objRef unitT)], .objAlloc unitT⟩,
    ⟨[(4, msg2T)], .base (.call "u_dec2" [.var 3])⟩,
    ⟨[(5, .int 256)], .extractConst (.var 4) 0⟩,
    ⟨[(6, .int 256)], .extractConst (.var 4) 1⟩,
    ⟨[], .base (.call "u_arm2" [.var 5, .var 6])⟩
  ] (.base (.evmReturn (.imm 256 0) (.imm 256 0))),
  mkAbiFunc "abi_2" [
    ⟨[(3, .objRef unitT)], .objAlloc unitT⟩,
    ⟨[], .base (.call "u_dec0" [.var 3])⟩,
    ⟨[(4, .int 256)], .base (.call "u_arm0" [])⟩,
    ⟨[], .base (.call "u_ret1" [.var 4])⟩
  ] (.base .unreachable),
  mkAbiFunc "abi_3" [
    ⟨[(3, .objRef unitT)], .objAlloc unitT⟩,
    ⟨[], .base (.call "u_dec0" [.var 3])⟩,
    ⟨[(4, .int 256)], .base (.call "u_arm0" [])⟩,
    ⟨[], .base (.call "u_ret2" [.var 3, .var 4])⟩
  ] (.base .unreachable),
  mkAbiFunc "abi_4" [
    ⟨[(3, .objRef unitT)], .objAlloc unitT⟩,
    ⟨[(4, msg1T)], .base (.call "u_dec1" [.var 3])⟩,
    ⟨[(5, .int 256)], .extractConst (.var 4) 0⟩,
    ⟨[(6, .int 256)], .base (.call "u_arm1_eff" [.var 5, .var 3, .imm 256 0])⟩,
    ⟨[], .base (.call "u_ret2" [.var 3, .var 6])⟩
  ] (.base .unreachable),
  -- Runtime dispatch root (B4)
  { name := "rt_root", params := [], rets := [], blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(0, .int 256)], .base (.evm .calldataSize [])⟩,
               ⟨[(1, .int 1)], .base (.cmp .lt (.var 0) (.imm 256 4))⟩], .base (.br (.var 1) 10 2)⟩,
      ⟨2, [], [⟨[(2, .int 256)], .base (.evm .calldataLoad [.imm 256 0])⟩,
               ⟨[(3, .int 256)], .base (.bin .shr (.imm 256 224) (.var 2))⟩,
               ⟨[(4, .int 32)], .base (.cast .trunc (.var 3) (.int 32))⟩],
          .base (.brTable (.var 4) (some 10) [(.imm 32 1, 11), (.imm 32 2, 12), (.imm 32 3, 13), (.imm 32 4, 14)])⟩,
      ⟨10, [], [⟨[], .base (.call "abi_4" [])⟩], .base .unreachable⟩,
      ⟨11, [], [⟨[], .base (.call "abi_0" [])⟩], .base .unreachable⟩,
      ⟨12, [], [⟨[], .base (.call "abi_1" [])⟩], .base .unreachable⟩,
      ⟨13, [], [⟨[], .base (.call "abi_2" [])⟩], .base .unreachable⟩,
      ⟨14, [], [⟨[], .base (.call "abi_3" [])⟩], .base .unreachable⟩] }
]

def mod : HModule :=
  { structs := [("Evm", []), ("Msg1", [.int 256]), ("Msg2", [.int 256, .int 256])],
    funcs := uFuncs, globals := [], fixedLimit := some 0 }

def fns : List FnRec := [
  mkFnRec "u_dec0" (.body 2 [.zeroRef] false) [⟨.param 0, .zeroRef⟩] .erased [(0, .erased)] [(0, [⟨1, 0, 0⟩])],
  mkFnRec "u_dec1" (.body 3 [.zeroRef] false) [⟨.param 0, .zeroRef⟩] (.agg (.cons (.word 256 false) .nil))
    [(0, .imm 256 42), (1, .value 1)] [(0, [⟨1, 0, 0⟩]), (1, [⟨1, 0, 1⟩])],
  mkFnRec "u_dec2" (.body 4 [.zeroRef] false) [⟨.param 0, .zeroRef⟩]
    (.agg (.cons (.word 256 false) (.cons (.word 256 false) .nil)))
    [(0, .imm 256 11), (1, .imm 256 22), (2, .value 2)] [(0, [⟨1, 0, 0⟩]), (1, [⟨1, 0, 0⟩]), (2, [⟨1, 0, 1⟩])],
  mkFnRec "u_arm0" (.body 5 [] false) [] (.word 256 false) [(0, .imm 256 7)] [(0, [⟨1, 0, 0⟩])],
  mkFnRec "u_arm1" (.body 6 [.word 256 false] false) [⟨.param 0, .word 256 false⟩] (.word 256 false)
    [(0, .value 0)] [],
  mkFnRec "u_arm1_eff" (.body 6 [.word 256 false] false)
    [⟨.param 0, .word 256 false⟩, ⟨.effect 0, .zeroRef⟩, ⟨.effect 1, .stateRef .storage⟩] (.word 256 false)
    [(0, .value 0)] [],
  mkFnRec "u_arm2" (.body 7 [.word 256 false, .word 256 false] false)
    [⟨.param 0, .word 256 false⟩, ⟨.param 1, .word 256 false⟩] .erased
    [(0, .value 0), (1, .value 1)] [],
  mkFnRec "u_ret1" (.body 8 [.zeroRef, .word 256 false] true) [⟨.param 1, .word 256 false⟩] .erased
    [(0, .value 0), (1, .erased)] [(0, [])],
  mkFnRec "u_ret2" (.body 8 [.zeroRef, .word 256 false] true)
    [⟨.param 0, .zeroRef⟩, ⟨.param 1, .word 256 false⟩] .erased [(0, .value 1), (1, .erased)] [(0, [])],
  mkFnRec "u_ret_hasRet" (.body 9 [.zeroRef, .word 256 false] false) [⟨.param 1, .word 256 false⟩] .erased
    [(0, .value 0)] [],
  mkFnRec "u_decNonAgg" (.body 10 [.zeroRef] false) [⟨.param 0, .zeroRef⟩] .erased
    [(0, .erased)] [(0, [⟨1, 0, 0⟩])],
  FnRec.ofEntry "abi_0" (.recvAbi 0),
  FnRec.ofEntry "abi_1" (.recvAbi 1),
  FnRec.ofEntry "abi_2" (.recvAbi 2),
  FnRec.ofEntry "abi_3" (.recvAbi 3),
  FnRec.ofEntry "abi_4" (.recvAbi 4),
  FnRec.ofEntry "rt_root" .runtimeRoot
]

def plan : Plan := ⟨fns, []⟩

def withAbi (w : String) (stmts : List HStmt) (term : HTerm) : HModule :=
  { mod with funcs := mod.funcs.map fun f => if f.name == w then mkAbiFunc w stmts term else f }

def withArmDecode (i : Nat) (dec : Option FuncId) : Program :=
  { prog with contract := { prog.contract with runtime := { prog.contract.runtime with
      arms := prog.contract.runtime.arms.mapIdx fun j a => if j == i then { a with decode := dec } else a } } }

def withArmRet (i : Nat) (ret : Option FuncId) : Program :=
  { prog with contract := { prog.contract with runtime := { prog.contract.runtime with
      arms := prog.contract.runtime.arms.mapIdx fun j a => if j == i then { a with returnValue := ret } else a } } }

/-! ### Positive tests -/

theorem accept_dec1_noRet : recvOk prog mod fns 0 "abi_0" = true := by decide +kernel
theorem accept_dec2_noRet : recvOk prog mod fns 1 "abi_1" = true := by decide +kernel
theorem accept_dec0_ret1  : recvOk prog mod fns 2 "abi_2" = true := by decide +kernel
theorem accept_dec0_ret2  : recvOk prog mod fns 3 "abi_3" = true := by decide +kernel
theorem accept_dec1_ret2  : recvOk prog mod fns 4 "abi_4" = true := by decide +kernel
theorem accept_runtimeOk  : runtimeOk prog mod "rt_root" plan = true := by decide +kernel

theorem runtime_hrefines_fe (si sr : List (String × Nat × Nat)) :
    HRefinesFe (Object.ofModule mod "rt_root" "rt_root" si sr) (feModel prog 0 0 [])
      (fun I => CalldataFits I ∧ plan.Covers prog I) :=
  runtimeOk_sound accept_runtimeOk si sr 0 0 []

/-! ### Negative tests -/

/-- `return_value` callee without `noRet` (ends in `ret`): refused. -/
theorem reject_retHasRet :
    recvOk (withArmRet 2 (some 9))
      (withAbi "abi_2" [
        ⟨[(3, .objRef unitT)], .objAlloc unitT⟩,
        ⟨[], .base (.call "u_dec0" [.var 3])⟩,
        ⟨[(4, .int 256)], .base (.call "u_arm0" [])⟩,
        ⟨[], .base (.call "u_ret_hasRet" [.var 4])⟩
      ] (.base .unreachable)) fns 2 "abi_2" = false := by
  decide +kernel

/-- Wrong `extract_value` field index: refused. -/
theorem reject_wrongExtractIdx :
    recvOk prog
      (withAbi "abi_0" [
        ⟨[(3, .objRef unitT)], .objAlloc unitT⟩,
        ⟨[(4, msg1T)], .base (.call "u_dec1" [.var 3])⟩,
        ⟨[(5, .int 256)], .extractConst (.var 4) 1⟩,
        ⟨[(6, .int 256)], .base (.call "u_arm1" [.var 5])⟩
      ] (.base (.evmReturn (.imm 256 0) (.imm 256 0)))) fns 0 "abi_0" = false := by
  decide +kernel

/-- Mismatched `decode` `FuncId`: refused. -/
theorem reject_wrongDecFid :
    recvOk (withArmDecode 0 (some 2)) mod fns 0 "abi_0" = false := by
  decide +kernel

/-- Mismatched `returnValue` `FuncId`: refused. -/
theorem reject_wrongRetFid :
    recvOk (withArmRet 2 (some 5)) mod fns 2 "abi_2" = false := by
  decide +kernel

/-- Missing `obj.alloc` when `decode` takes `v_root`: refused. -/
theorem reject_missingObjAlloc_dec :
    recvOk prog
      (withAbi "abi_0" [
        ⟨[(4, msg1T)], .base (.call "u_dec1" [.var 3])⟩,
        ⟨[(5, .int 256)], .extractConst (.var 4) 0⟩,
        ⟨[(6, .int 256)], .base (.call "u_arm1" [.var 5])⟩
      ] (.base (.evmReturn (.imm 256 0) (.imm 256 0)))) fns 0 "abi_0" = false := by
  decide +kernel

/-- Missing `obj.alloc` when `ret_2` takes `v_root`: refused. -/
theorem reject_missingObjAlloc_ret2 :
    recvOk prog
      (withAbi "abi_3" [
        ⟨[], .base (.call "u_dec0" [.var 3])⟩,
        ⟨[(4, .int 256)], .base (.call "u_arm0" [])⟩,
        ⟨[], .base (.call "u_ret2" [.var 3, .var 4])⟩
      ] (.base .unreachable)) fns 3 "abi_3" = false := by
  decide +kernel

/-- Passing a variable other than `v_root` to `ret_2`: refused. -/
theorem reject_wrongRootVar :
    recvOk prog
      (withAbi "abi_3" [
        ⟨[(3, .objRef unitT)], .objAlloc unitT⟩,
        ⟨[], .base (.call "u_dec0" [.var 3])⟩,
        ⟨[(4, .int 256)], .base (.call "u_arm0" [])⟩,
        ⟨[], .base (.call "u_ret2" [.var 99, .var 4])⟩
      ] (.base .unreachable)) fns 3 "abi_3" = false := by
  decide +kernel

/-- Erased `decode` whose body does not satisfy `aggRetOk` (returns scalar instead of `.agg`): refused. -/
theorem reject_notAggRet :
    recvOk (withArmDecode 2 (some 10))
      (withAbi "abi_2" [
        ⟨[(3, .objRef unitT)], .objAlloc unitT⟩,
        ⟨[], .base (.call "u_decNonAgg" [.var 3])⟩,
        ⟨[(4, .int 256)], .base (.call "u_arm0" [])⟩,
        ⟨[], .base (.call "u_ret1" [.var 4])⟩
      ] (.base .unreachable)) fns 2 "abi_2" = false := by
  decide +kernel

end Fe.Link2.EntryS6


/-! ## Entry families (`ENTv`, `ENTr`, and boundary refusals) -/

namespace Fe.Link2.EntryFamilies

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

def tyInfo (name : String) (kind : TyKind) (pinned : Option AddressSpace := none) : TypeInfo :=
  { name, kind, memory := none, storage := none, pinned, dynString := false,
    dropGlue := false, needsDrop := false, dropImpl := none }

/-- Synthetic types:
    0: `Evm` (`struct #[]`, has `emptyValue`),
    1: `u256`,
    2: `StorageMap` (pinned empty struct: `fieldClass = agg []`),
    3: `view StorageMap` (`valClass = some (.snap (.agg .nil))`),
    4: `mut StorageMap` (`valClass = none`),
    5: `ref Transient` (`valClass = none`),
    6: `UnitItem` (`TyKind.item`, has `emptyValue`),
    7: `WrapEvm` (`tuple #[0, 6]`, nested `emptyValue`),
    8: `Store` (`struct #[⟨some "m", 2⟩]`). -/
def prog : Program :=
  { (default : Program) with
    types := #[
      tyInfo "Evm" (.struct #[]),
      tyInfo "u256" (.int 256 false),
      tyInfo "StorageMap" (.struct #[]) (some .storage),
      tyInfo "ViewStorageMap" (.capability .view 2),
      tyInfo "MutStorageMap" (.capability .mut 2),
      tyInfo "RefTransient" (.capability .ref 1),
      tyInfo "UnitItem" .item,
      tyInfo "WrapEvm" (.tuple #[0, 6]),
      tyInfo "Store" (.struct #[⟨some "m", 2⟩]) (some .storage)
    ] }

def mkRec (params : List ParamRec) (values : List (Nat × ValSrc)) (roots : List (Nat × RootSrc))
    (arity : Nat := 1) : FnRec :=
  { symbol := "f", origin := .body 0 (List.replicate arity .erased) false, params, ret := .erased,
    prologue := [], blocks := [(0, [1])], helpers := [], values, roots, stmts := [],
    phis := [], paramStores := [], edges := [], sides := [], terms := [] }

def mkBody (paramCount : Nat) (inputs : Array Input) (values : Array ValueInfo) (roots : Array RootInfo) : Body :=
  { paramCount, inputs, values, roots, blocks := #[⟨#[], #[], .return none⟩], entry := 0,
    unsafeSplits := #[], drops := none, entries := #[], requirements := #[] }

def u1 : List (Nat × Fe.Sonatina.Ty) := [(0, .int 256)]

def provBd (q : Nat) (ty : TypeId) (sp : AddressSpace) (src : ProviderSource) : ProviderBinding :=
  { provider := q, ty, «mutable» := true, source := src, kind := .rootObject, space := sp, target := none }

/-! ### `ENTv`: capability value inputs as `.stateRef sp` -/

def viewMapBody : Body :=
  mkBody 1 #[⟨.param 0 .storage false, .value 0⟩] #[⟨3, false, .entryParam 0, none⟩] #[]

def mutMapBody : Body :=
  mkBody 1 #[⟨.param 0 .storage false, .value 0⟩] #[⟨4, false, .entryParam 0, none⟩] #[]

def refTransBody : Body :=
  mkBody 1 #[⟨.param 0 .transient false, .value 0⟩] #[⟨5, false, .entryParam 0, none⟩] #[]

def u256Body : Body :=
  mkBody 1 #[⟨.param 0 .storage false, .value 0⟩] #[⟨1, false, .entryParam 0, none⟩] #[]

def stoRec : FnRec := mkRec [⟨.param 0, .stateRef .storage⟩] [(0, .value 0)] []
def transRec : FnRec := mkRec [⟨.param 0, .stateRef .transient⟩] [(0, .value 0)] []

-- Positive: `view` capability (whose `valClass` is `.snap _`) held as `.stateRef .storage`
theorem accept_entv_view_storage : entryOk prog viewMapBody stoRec u1 = true := by decide +kernel
theorem entv_abs_class : (entryAbs prog viewMapBody stoRec u1).cls 0 = some (.stateRef .storage) := by decide +kernel

-- Positive: `mut` capability (whose `valClass` is `none`) held as `.stateRef .storage`
theorem accept_entv_mut_storage : entryOk prog mutMapBody stoRec u1 = true := by decide +kernel

-- Positive: `ref` capability in transient space held as `.stateRef .transient`
theorem accept_entv_ref_transient : entryOk prog refTransBody transRec u1 = true := by decide +kernel

-- Negative: non-capability value (`u256`) held as `.stateRef .storage` is refused
theorem reject_entv_noncap : entryOk prog u256Body stoRec u1 = false := by decide +kernel

-- Negative: capability value held as `.word 256 false` (not `.stateRef`) is refused
theorem reject_entv_word_cls :
    entryOk prog mutMapBody (mkRec [⟨.param 0, .word 256 false⟩] [(0, .value 0)] []) u1 = false := by
  decide +kernel

-- Negative: capability value with `sessionCopy = true` is refused
theorem reject_entv_session_copy :
    entryOk prog { viewMapBody with inputs := #[⟨.param 0 .storage true, .value 0⟩] } stoRec u1 = false := by
  decide +kernel

-- Negative: capability value as `.stateRef .storage` held nowhere (`r.val 0 = none`) is refused
theorem reject_entv_unheld :
    entryOk prog mutMapBody (mkRec [⟨.param 0, .stateRef .storage⟩] [] []) u1 = false := by
  decide +kernel

/-! ### `ENTr`: `rootProvider` roots -/

def rootProvBody (ty : TypeId) (src : ProviderSource := .rootProvider) (sp : AddressSpace := .memory) : Body :=
  mkBody 0 #[] #[] #[⟨.provider (provBd 0 ty sp src), ty, sp, true⟩]

def rootProvRec : FnRec := mkRec [] [] [(0, .erased)] (arity := 0)

-- Positive: `rootProvider` with empty `struct` (`Evm`), erased in U
theorem accept_entr_evm : entryOk prog (rootProvBody 0) rootProvRec [] = true := by decide +kernel

-- Positive: `rootProvider` with `.item` or nested `.tuple`, erased in U
theorem accept_entr_item : entryOk prog (rootProvBody 6) rootProvRec [] = true := by decide +kernel
theorem accept_entr_nested : entryOk prog (rootProvBody 7) rootProvRec [] = true := by decide +kernel

-- Positive: mixed body with `rootProvider` (erased), `contractField` (param), and `localSlot` (ssa)
def mixedBody : Body :=
  mkBody 0 #[] #[] #[
    ⟨.provider (provBd 0 0 .memory .rootProvider), 0, .memory, true⟩,
    ⟨.provider (provBd 1 8 .storage (.contractField 0)), 8, .storage, true⟩,
    ⟨.localSlot none, 1, .memory, true⟩
  ]

def mixedRec : FnRec :=
  mkRec [⟨.effect 1, .stateRef .storage⟩] [] [(0, .erased), (1, .param 0), (2, .ssa)] (arity := 0)

theorem accept_entr_mixed : entryOk prog mixedBody mixedRec u1 = true := by decide +kernel

-- Negative: `rootProvider` whose type has no `emptyValue` (`u256`) is refused
theorem reject_entr_nonempty : entryOk prog (rootProvBody 1) rootProvRec [] = false := by decide +kernel

-- Negative: `rootProvider` held in a U parameter (even with `.zeroRef` or `.stateRef`) is refused
theorem reject_entr_param_stateRef :
    entryOk prog (rootProvBody 0) (mkRec [⟨.effect 0, .stateRef .memory⟩] [] [(0, .param 0)] (arity := 0)) u1 = false := by
  decide +kernel
theorem reject_entr_param_zeroRef :
    entryOk prog (rootProvBody 0) (mkRec [⟨.effect 0, .zeroRef⟩] [] [(0, .param 0)] (arity := 0)) u1 = false := by
  decide +kernel

-- Negative: non-`rootProvider` (`contractField`, `usesParam`) marked `.erased` is refused
theorem reject_entr_field_erased :
    entryOk prog (rootProvBody 0 (.contractField 0) .storage) rootProvRec [] = false := by decide +kernel
theorem reject_entr_uses_erased :
    entryOk prog (rootProvBody 0 (.usesParam 0) .storage) rootProvRec [] = false := by decide +kernel

-- Negative: `rootProvider` omitted from `r.roots` is refused
theorem reject_entr_missing :
    entryOk prog (rootProvBody 0) (mkRec [] [] [] (arity := 0)) [] = false := by decide +kernel

/-! ### `ENTp`: `paramPlace` and `localSlot` roots held in a U parameter -/

def uAgg1 : List (Nat × Fe.Sonatina.Ty) := [(0, .struct "layout_0")]
def aggCls1 : Class := .agg (.cons (.word 256 false) .nil)

def entpParamWordBody : Body :=
  mkBody 1 #[⟨.param 0 .memory false, .root 0⟩] #[] #[⟨.paramPlace 0, 1, .memory, false⟩]

def entpLocalWordBody : Body :=
  mkBody 1 #[⟨.param 0 .memory false, .root 0⟩] #[] #[⟨.localSlot none, 1, .memory, false⟩]

def entpParamAggBody : Body :=
  mkBody 1 #[⟨.param 0 .memory false, .root 0⟩] #[] #[⟨.paramPlace 0, 7, .memory, false⟩]

def entpLocalAggBody : Body :=
  mkBody 1 #[⟨.param 0 .memory false, .root 0⟩] #[] #[⟨.localSlot (some "x"), 7, .memory, false⟩]

def entpWordRec : FnRec := mkRec [⟨.param 0, .word 256 false⟩] [] [(0, .param 0)]
def entpAggRec : FnRec := mkRec [⟨.param 0, aggCls1⟩] [] [(0, .param 0)]

-- Positive: `paramPlace` and `localSlot` held in a U parameter (word and aggregate carriers)
theorem accept_entp_paramPlace_word : entryOk prog entpParamWordBody entpWordRec u1 = true := by decide +kernel
theorem accept_entp_localSlot_word : entryOk prog entpLocalWordBody entpWordRec u1 = true := by decide +kernel
theorem accept_entp_paramPlace_agg : entryOk prog entpParamAggBody entpAggRec uAgg1 = true := by decide +kernel
theorem accept_entp_localSlot_agg : entryOk prog entpLocalAggBody entpAggRec uAgg1 = true := by decide +kernel

theorem entp_ssaSlot_paramPlace : ssaSlot entpParamAggBody entpAggRec 0 = true := by decide +kernel
theorem entp_ssaSlot_localSlot : ssaSlot entpLocalAggBody entpAggRec 0 = true := by decide +kernel

theorem entp_entryAbs_slots :
    (entryAbs prog entpParamAggBody entpAggRec uAgg1).slots.slots = [(0, .var 0, aggCls1)] := by
  decide +kernel

-- Negative: mismatched U parameter (`r.root 0 = some (.param 0)` while `carrier?` gives `1`) is refused
theorem reject_entp_mismatched_param :
    entryOk prog entpParamWordBody (mkRec [⟨.param 0, .word 256 false⟩] [] [(0, .param 0)]) [(1, .int 256)] = false := by
  decide +kernel

-- Negative: U parameter in `r.root 0` absent from `params` is refused
theorem reject_entp_missing_param :
    entryOk prog entpParamWordBody (mkRec [⟨.param 0, .word 256 false⟩] [] [(0, .param 99)]) u1 = false := by
  decide +kernel

-- Negative: non-`cellFree` carrier class (`.snap _`) is refused
theorem reject_entp_non_cellFree :
    entryOk prog entpParamWordBody (mkRec [⟨.param 0, .snap (.word 256 false)⟩] [] [(0, .param 0)]) u1 = false := by
  decide +kernel

-- Negative: non-plain root type (capability `ViewStorageMap`) is refused
theorem reject_entp_non_plain_ty :
    entryOk prog (mkBody 1 #[⟨.param 0 .memory false, .root 0⟩] #[] #[⟨.paramPlace 0, 3, .memory, false⟩])
      entpWordRec u1 = false := by
  decide +kernel

-- Negative: `sessionCopy = true` on root input is refused
theorem reject_entp_session_copy :
    entryOk prog (mkBody 1 #[⟨.param 0 .memory true, .root 0⟩] #[] #[⟨.paramPlace 0, 1, .memory, false⟩])
      entpWordRec u1 = false := by
  decide +kernel

-- Negative: `.localSlot` held in `.param 0` initialized by `.effect 0` is refused
theorem reject_entp_effect_input :
    entryOk prog (mkBody 0 #[⟨.effect 0, .root 0⟩] #[] #[⟨.localSlot none, 1, .memory, false⟩])
      (mkRec [⟨.effect 0, .word 256 false⟩] [] [(0, .param 0)] (arity := 0)) u1 = false := by
  decide +kernel

-- Negative: provider root confusion (`provider` with `.param` input or `.ssa` root) is refused
theorem reject_entp_provider_param_input :
    entryOk prog (mkBody 1 #[⟨.param 0 .storage false, .root 0⟩] #[] #[⟨.provider (provBd 0 8 .storage (.contractField 0)), 8, .storage, true⟩])
      (mkRec [⟨.param 0, .stateRef .storage⟩] [] [(0, .param 0)]) u1 = false := by
  decide +kernel

theorem reject_entp_provider_ssa :
    entryOk prog (mkBody 0 #[] #[] #[⟨.provider (provBd 0 8 .storage (.contractField 0)), 8, .storage, true⟩])
      (mkRec [] [] [(0, .ssa)] (arity := 0)) [] = false := by
  decide +kernel

/-! ### Unsupported entry families still refused (`ENTf`) -/

-- `ENTf`: effect input by value is refused
theorem reject_entf_effect_val :
    entryOk prog (mkBody 0 #[⟨.effect 0, .value 0⟩] #[⟨1, false, .entryParam 0, none⟩] #[])
      (mkRec [⟨.effect 0, .word 256 false⟩] [(0, .value 0)] [] (arity := 0)) u1 = false := by
  decide +kernel

end Fe.Link2.EntryFamilies
