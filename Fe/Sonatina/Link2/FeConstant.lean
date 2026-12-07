import Fe.Sonatina.Link2.Statement
import Fe.Sonatina.Stage3.Steps.S13ExamplesIr
import Fe.IR.Load
import Fe.Sem.Lemmas.Tactic
import Fe.Sonatina.H.Run

/-!
# Link 2 by hand: FeConstant's deployment (`s4/link2/POC-PLAN.md` §3.2, tip T0)

The first theorem that some bytes behave as the Fe program means: `deploy_refines_fe`, the deployment of FeConstant as
corpus v21 builds it at `-O0`, against fe-spec's `initEntry` of its program (`feModel`), under each deployment's real
feed, with no excuse but running out of gas or of stack.  It is the chain's instance `refines_bin_ir_unoptimized`
(`slice3g_sound`, `S13ExamplesIr.lean`) composed by `RefinesDeployH.toFe` with link 2 for this one object,
`deploy_hrefines_fe`, proved here by hand, with no checker.

- The program `P` is the spec-ir of the same compile as the chain instance's sidecar
  (`S13Tests/FeConstant.O0.sidecar.json` is corpus v21's), loaded by `fe_program`.  `1866` and `1838` are the sizes
  of the symbol `.` in the init and runtime sections' symbol tables; only the first is read on this path.
- H's side (`deploy_out`): the init section's root function calls the ABI function, which reads the call value and
  reverts with no data if it is not zero, and otherwise returns; the root function then stops with the code at the
  runtime symbol, `I.code.readWithPadding 28 1838`.  Every run halts so: none is `ub` or `exhausted`, and the world is
  left as it was.  The two functions are read from the module by the kernel (`func_root`, `func_abi`), and each run is
  taken apart by cases on H's derivations.
- fe-spec's side (`initEntry_run`, on any host): the non-payable check, then the call of the `init` body, then no
  immutable fields.  The body is one block with no statement, input or root, ending `return none`: the call makes no
  cell and no host operation and returns unit, from `enter` in one machine step.  The compiler does not emit that call
  when the contract declares no `init` (`build_contract_init_abi`, POC-PLAN §0.1 item 3); this is what makes the
  omission harmless here: the call is the identity on the cells and the world, and raises no `SpecError`.
- The deployed code: the runtime bytes sit at the runtime symbol of any code that starts with the init bytes
  (`code_read`, from the chain instance's `deployCheck`).

T3's checker replaces this hand proof.
-/

namespace Fe.Link2.FeConstant

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

fe_library lib from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json"
fe_program P from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json" using lib

/-- The init bytes of FeConstant's chain instance. -/
abbrev initBin : ByteArray := Examples.FeConstant.initBin

/-- The runtime bytes of FeConstant's chain instance. -/
abbrev runtimeBin : ByteArray := Examples.FeConstant.runtimeBin

/-- The handover module, `ir_unoptimized`, of FeConstant's chain instance. -/
abbrev irU : Select.Handover := S13.Examples.FeConstant.irU

/-- The root function's second block: the call of the ABI function, then the code at the runtime symbol. -/
def rootB1 : HBlock where
  id := 1
  phis := []
  body := [
    { dsts := [], inst := .base (.call "contract_init_abi_FeConstant" []) },
    { dsts := [(1, .int 256)], inst := .base (.symAddr "&FeConstant_runtime") },
    { dsts := [(2, .int 256)], inst := .base (.symSize "&FeConstant_runtime") }]
  term := .returnCode (.var 1) (.var 2)

/-- The init section's root function, as H reads it. -/
def rootF : HFunc where
  name := "contract_init_root_FeConstant"
  params := []
  rets := []
  blocks := [{ id := 0, phis := [], body := [], term := .base (.jump 1) }, rootB1]

/-- The ABI function's second block: the non-payable check. -/
def abiB1 : HBlock where
  id := 1
  phis := []
  body := [
    { dsts := [(1, .int 256)], inst := .base (.evm .callValue []) },
    { dsts := [(2, .int 1)], inst := .base (.cmp .eq (.var 1) (.imm 256 0)) },
    { dsts := [(3, .int 1)], inst := .base (.isZero (.var 2)) }]
  term := .base (.br (.var 3) 2 3)

/-- The init section's ABI function, as H reads it. -/
def abiF : HFunc where
  name := "contract_init_abi_FeConstant"
  params := []
  rets := []
  blocks := [
    { id := 0, phis := [], body := [], term := .base (.jump 1) },
    abiB1,
    { id := 2, phis := [], body := [], term := .base (.evmRevert (.imm 256 0) (.imm 256 0)) },
    { id := 3, phis := [], body := [], term := .base (.ret []) }]

/-- The init section's entry. -/
theorem initEntry_eq : irU.initEntry = "contract_init_root_FeConstant" := by decide +kernel

/-- The root function, read from the module by the kernel. -/
theorem func_root : irU.module.func? "contract_init_root_FeConstant" = some rootF := by decide +kernel

/-- The ABI function, read from the module by the kernel. -/
theorem func_abi : irU.module.func? "contract_init_abi_FeConstant" = some abiF := by decide +kernel

/-- The runtime symbol in the init symbol table of the chain instance's object. -/
theorem si_runtime :
    (S13.Examples.FeConstant.front.before (S13.Examples.FeConstant.head.before
      (S13.Examples.FeConstant.early.before (S13.Examples.FeConstant.mem.before
      (S13.Examples.FeConstant.pre.before S13.Examples.FeConstant.before))))).init.symbols.lookup
      "&FeConstant_runtime" = some (28, 1838) := by
  decide +kernel

/-! ## Runs of H, by cases -/

section H

variable {P : HSection} {I : ExecutionEnv}

/-- A block with no phis is entered with the environment as it is. -/
theorem enter_noPhis {structs : List (String × List Ty)} {env : HEnv} {prev : Option Nat} {b : HBlock}
    (hp : b.phis = []) : H.enter structs env prev b = some env := by
  simp [H.enter, hp, bindVals]

/-- The runs of a block with no phis. -/
theorem blocks_noPhis {f : HFunc} {env : HEnv} {prev : Option Nat} {id : Nat} {st : H.State} {o : FOut}
    {b : HBlock} (hb : f.block? id = some b) (hp : b.phis = []) (h : ExecBlocks P I f env prev id st o) :
    (∃ env₂ st₂ d, ExecBody P I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .goto d ∧ ExecBlocks P I f env₂ (some id) d st₂ o) ∨
      (∃ env₂ st₂ vals, ExecBody P I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .ret vals ∧ o = .ret vals st₂) ∨
      (∃ env₂ st₂ out, ExecBody P I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .halt out ∧ o = .halt out) ∨
      (∃ out, ExecBody P I env b.body st (.halt out) ∧ o = .halt out) := by
  cases h with
  | goto hb' he hbody ht hr =>
    rw [hb] at hb'; cases hb'; rw [enter_noPhis hp] at he; cases he
    exact .inl ⟨_, _, _, hbody, ht, hr⟩
  | ret hb' he hbody ht =>
    rw [hb] at hb'; cases hb'; rw [enter_noPhis hp] at he; cases he
    exact .inr (.inl ⟨_, _, _, hbody, ht, rfl⟩)
  | halt hb' he hbody ht =>
    rw [hb] at hb'; cases hb'; rw [enter_noPhis hp] at he; cases he
    exact .inr (.inr (.inl ⟨_, _, _, hbody, ht, rfl⟩))
  | bodyHalt hb' he hbody =>
    rw [hb] at hb'; cases hb'; rw [enter_noPhis hp] at he; cases he
    exact .inr (.inr (.inr ⟨_, hbody, rfl⟩))

/-- The runs of a block with no phis and no statements. -/
theorem blocks_empty {f : HFunc} {env : HEnv} {prev : Option Nat} {id : Nat} {st : H.State} {o : FOut}
    {b : HBlock} (hb : f.block? id = some b) (hp : b.phis = []) (hbd : b.body = [])
    (h : ExecBlocks P I f env prev id st o) :
    (∃ d, stepTerm I env st b.term = .goto d ∧ ExecBlocks P I f env (some id) d st o) ∨
      (∃ vals, stepTerm I env st b.term = .ret vals ∧ o = .ret vals st) ∨
      (∃ out, stepTerm I env st b.term = .halt out ∧ o = .halt out) := by
  rcases blocks_noPhis hb hp h with ⟨_, _, d, hbody, ht, hr⟩ | ⟨_, _, vals, hbody, ht, ho⟩ |
      ⟨_, _, out, hbody, ht, ho⟩ | ⟨out, hbody, ho⟩ <;> rw [hbd] at hbody <;> cases hbody
  · exact .inl ⟨d, ht, hr⟩
  · exact .inr (.inl ⟨vals, ht, ho⟩)
  · exact .inr (.inr ⟨out, ht, ho⟩)

/-- A run of statements whose first the relation does not run itself (no allocation, no call). -/
theorem body_cons {env : HEnv} {s : HStmt} {rest : List HStmt} {st : H.State} {o : BOut}
    (hs : s.inst.special = Special.none) (h : ExecBody P I env (s :: rest) st o) :
    (∃ vals st' env', stepInst P.ctx I env st s.inst = .ok vals st' ∧
        bindVals P.module.structs env s.dsts vals = some env' ∧ ExecBody P I env' rest st' o) ∨
      (∃ e, stepInst P.ctx I env st s.inst = .exit e ∧ o = .halt (.ends (.error e))) ∨
      (stepInst P.ctx I env st s.inst = .ub ∧ o = .halt .ub) := by
  cases h with
  | step hi hb hr => exact .inl ⟨_, _, _, hi, hb, hr⟩
  | exit hi => exact .inr (.inl ⟨_, hi, rfl⟩)
  | ub hi => exact .inr (.inr ⟨hi, rfl⟩)
  | alloca hs' => rw [hs'] at hs; cases hs
  | objAlloc hs' => rw [hs'] at hs; cases hs
  | malloc hs' => rw [hs'] at hs; cases hs
  | exhausted hs' => rw [hs'] at hs; cases hs
  | call hs' => rw [hs'] at hs; cases hs
  | callHalt hs' => rw [hs'] at hs; cases hs

/-- A run of statements whose first is a call. -/
theorem body_call {env : HEnv} {dsts : List (Nat × Ty)} {callee : String} {args : List Operand}
    {rest : List HStmt} {st : H.State} {o : BOut}
    (h : ExecBody P I env (⟨dsts, .base (.call callee args)⟩ :: rest) st o) :
    (∃ vs vals st' env', args.mapM (evalOp env) = some vs ∧ ExecFunc P I callee vs st (.ret vals st') ∧
        bindVals P.module.structs env dsts vals = some env' ∧ ExecBody P I env' rest st' o) ∨
      (∃ vs out, args.mapM (evalOp env) = some vs ∧ ExecFunc P I callee vs st (.halt out) ∧
        o = .halt out) := by
  cases h with
  | step hi => simp [stepInst] at hi
  | exit hi => simp [stepInst] at hi
  | ub hi => simp [stepInst] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs
  | call hs ha hc hb hr => cases hs; exact .inl ⟨_, _, _, _, ha, hc, hb, hr⟩
  | callHalt hs ha hc => cases hs; exact .inr ⟨_, _, ha, hc, rfl⟩

end H

/-! ## FeConstant's init section under H -/

section Init

variable {P : HSection} {I : ExecutionEnv}

/-- `evm_call_value`: the call's value, the state unchanged. -/
theorem step_callValue (c : H.Ctx) (env : HEnv) (st : H.State) :
    stepInst c I env st (.base (.evm .callValue [])) = .ok [.int 256 I.weiValue.toNat] st := rfl

/-- `eq v1 0.i256` on the word `n`. -/
theorem step_eq0 (c : H.Ctx) {env : HEnv} (st : H.State) {n : Nat} (h : env[1]? = some (.int 256 n)) :
    stepInst c I env st (.base (.cmp .eq (.var 1) (.imm 256 0))) = .ok [.int 1 (if n = 0 then 1 else 0)] st := by
  simp [stepInst, evalOp, h, H.Val.isScalar, H.Val.bits, CmpOp.eval, State.word, H.Val.word]

/-- `is_zero v2` on the bit `b`. -/
theorem step_isZero (c : H.Ctx) {env : HEnv} (st : H.State) {b : Nat} (h : env[2]? = some (.int 1 b)) :
    stepInst c I env st (.base (.isZero (.var 2))) = .ok [.int 1 (if b = 0 then 1 else 0)] st := by
  simp [stepInst, evalOp, h, H.Val.isScalar, State.word, H.Val.word]

/-- The ABI function's second block up to its branch: `v3` is set when the call moves value. -/
theorem abi_body {env : HEnv} {st : H.State} {o : BOut}
    (h : ExecBody P I env abiB1.body st o) :
    ∃ env', env'[3]? = some (.int 1 (if I.weiValue.toNat = 0 then 0 else 1)) ∧ o = .cont env' st := by
  rcases body_cons rfl h with ⟨vals, st', env', hi, hb, hr⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_callValue] at hi <;> cases hi
  obtain ⟨-, rfl⟩ := bindVals_one hb
  rcases body_cons rfl hr with ⟨vals, st', env', hi, hb, hr⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_eq0 (h := Std.TreeMap.getElem?_insert_self)] at hi <;> cases hi
  obtain ⟨-, rfl⟩ := bindVals_one hb
  rcases body_cons rfl hr with ⟨vals, st', env', hi, hb, hr⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_isZero (h := Std.TreeMap.getElem?_insert_self)] at hi <;> cases hi
  obtain ⟨-, rfl⟩ := bindVals_one hb
  cases hr
  refine ⟨_, ?_, rfl⟩
  rw [Std.TreeMap.getElem?_insert_self]
  by_cases hn : I.weiValue.toNat = 0 <;> simp [hn]

/-- `jump d`. -/
theorem term_jump (env : HEnv) (st : H.State) (d : Nat) : stepTerm I env st (.base (.jump d)) = .goto d := rfl

/-- `return` with no value. -/
theorem term_ret (env : HEnv) (st : H.State) : stepTerm I env st (.base (.ret [])) = .ret [] := rfl

/-- `evm_revert 0 0`: a revert with no data, touching no memory. -/
theorem term_revert (env : HEnv) (st : H.State) :
    stepTerm I env st (.base (.evmRevert (.imm 256 0) (.imm 256 0))) = .halt (.ends (.error (.revert .empty))) :=
  rfl

/-- `br v3 block2 block3` on the bit `c`. -/
theorem term_br {env : HEnv} (st : H.State) {c : Nat} (h : env[3]? = some (.int 1 c)) :
    stepTerm I env st (.base (.br (.var 3) 2 3)) = .goto (if c = 0 then 3 else 2) := by
  simp only [stepTerm, evalOp, h, H.Val.isScalar, ite_true, State.word, H.Val.word]
  by_cases hc : c = 0 <;> simp [hc]

/-- The ABI function returns when the call moves no value, and reverts with no data otherwise. -/
theorem abi_run {st : H.State} {o : FOut} (hf : P.module.func? "contract_init_abi_FeConstant" = some abiF)
    (h : ExecFunc P I "contract_init_abi_FeConstant" [] st o) :
    o = if I.weiValue.toNat = 0 then .ret [] st else .halt (.ends (.error (.revert .empty))) := by
  cases h with
  | mk hf' he hp hr =>
  rw [hf] at hf'
  cases hf'
  simp only [abiF, List.head?_cons, Option.some.injEq] at he
  subst he
  simp [abiF, bindVals] at hp
  subst hp
  rcases blocks_empty (b := ⟨0, [], [], .base (.jump 1)⟩) rfl rfl rfl hr with ⟨d, ht, hr⟩ | ⟨_, ht, -⟩ |
      ⟨_, ht, -⟩ <;> rw [term_jump] at ht <;> cases ht
  rcases blocks_noPhis (b := abiB1) rfl rfl hr with ⟨env₂, st₂, d, hbody, ht, hr⟩ |
      ⟨env₂, st₂, _, hbody, ht, -⟩ | ⟨env₂, st₂, _, hbody, ht, -⟩ | ⟨out, hbody, ho⟩ <;>
    obtain ⟨env', h3, ho'⟩ := abi_body hbody <;> cases ho' <;> dsimp only [abiB1] at ht <;>
    rw [term_br _ h3] at ht <;> cases ht
  by_cases hn : I.weiValue.toNat = 0
  · simp only [hn, ite_true] at hr ⊢
    rcases blocks_empty (b := ⟨3, [], [], .base (.ret [])⟩) rfl rfl rfl hr with ⟨d, ht, -⟩ | ⟨_, ht, ho⟩ |
        ⟨_, ht, -⟩ <;> rw [term_ret] at ht <;> cases ht
    exact ho
  · simp only [hn, ite_false, one_ne_zero] at hr ⊢
    rcases blocks_empty (b := ⟨2, [], [], .base (.evmRevert (.imm 256 0) (.imm 256 0))⟩) rfl rfl rfl hr with
        ⟨d, ht, -⟩ | ⟨_, ht, -⟩ | ⟨_, ht, ho⟩ <;> rw [term_revert] at ht <;> cases ht
    exact ho

/-- `sym_addr` of the runtime symbol. -/
theorem step_symAddr {env : HEnv} (st : H.State) (h : P.symbols.lookup "&FeConstant_runtime" = some (28, 1838)) :
    stepInst P.ctx I env st (.base (.symAddr "&FeConstant_runtime")) = .ok [.int 256 28] st := by
  simp [stepInst, HSection.ctx, h]

/-- `sym_size` of the runtime symbol. -/
theorem step_symSize {env : HEnv} (st : H.State) (h : P.symbols.lookup "&FeConstant_runtime" = some (28, 1838)) :
    stepInst P.ctx I env st (.base (.symSize "&FeConstant_runtime")) = .ok [.int 256 1838] st := by
  simp [stepInst, HSection.ctx, h]

/-- `evm_return_code v1 v2` at the runtime symbol: a stop with the code there, touching no memory. -/
theorem term_returnCode {env : HEnv} (st : H.State) (h1 : env[1]? = some (.int 256 28))
    (h2 : env[2]? = some (.int 256 1838)) :
    stepTerm I env st (.returnCode (.var 1) (.var 2)) =
      .halt (.ends (.error (.stop (I.code.readWithPadding 28 1838) st.world))) := by
  simp [stepTerm, evalOp, h1, h2, H.Val.isScalar, State.word, H.Val.word]

/-- The root function's second block up to its terminator: when the call moves no value, the ABI function returns
    and `v1`, `v2` are the runtime symbol's place and size; otherwise the ABI function's revert ends the run. -/
theorem root_body {env : HEnv} {st : H.State} {o : BOut}
    (hf : P.module.func? "contract_init_abi_FeConstant" = some abiF)
    (hsym : P.symbols.lookup "&FeConstant_runtime" = some (28, 1838)) (h : ExecBody P I env rootB1.body st o) :
    if I.weiValue.toNat = 0 then
      ∃ env', env'[1]? = some (.int 256 28) ∧ env'[2]? = some (.int 256 1838) ∧ o = .cont env' st
    else o = .halt (.ends (.error (.revert .empty))) := by
  rcases body_call h with ⟨vs, vals, st', env', hvs, hc, hb, hr⟩ | ⟨vs, out, hvs, hc, ho⟩ <;>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs <;> subst hvs <;>
    have hrun := abi_run hf hc <;> by_cases hn : I.weiValue.toNat = 0 <;>
    simp only [hn, ite_true, ite_false] at hrun ⊢
  · cases hrun
    simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil, Bool.and_self,
      ite_true, List.foldl_nil, Option.some.injEq] at hb
    subst hb
    rcases body_cons rfl hr with ⟨vals, st', env', hi, hb, hr⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩ <;>
      rw [step_symAddr _ hsym] at hi <;> cases hi
    obtain ⟨-, rfl⟩ := bindVals_one hb
    rcases body_cons rfl hr with ⟨vals, st', env', hi, hb, hr⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩ <;>
      rw [step_symSize _ hsym] at hi <;> cases hi
    obtain ⟨-, rfl⟩ := bindVals_one hb
    cases hr
    refine ⟨_, ?_, Std.TreeMap.getElem?_insert_self, rfl⟩
    rw [Std.TreeMap.getElem?_insert]
    simp
  · cases hrun
  · cases hrun
  · cases hrun
    exact ho

/-- Every run of the root function halts: with the code at the runtime symbol when the call moves no value, and with
    a revert with no data otherwise.  It is never `ub` or `exhausted`, and leaves the world as it was. -/
theorem root_run {st : H.State} {o : FOut} (hfr : P.module.func? "contract_init_root_FeConstant" = some rootF)
    (hfa : P.module.func? "contract_init_abi_FeConstant" = some abiF)
    (hsym : P.symbols.lookup "&FeConstant_runtime" = some (28, 1838))
    (h : ExecFunc P I "contract_init_root_FeConstant" [] st o) :
    o = .halt (.ends (.error
      (if I.weiValue.toNat = 0 then .stop (I.code.readWithPadding 28 1838) st.world else .revert .empty))) := by
  cases h with
  | mk hf' he hp hr =>
  rw [hfr] at hf'
  cases hf'
  simp only [rootF, List.head?_cons, Option.some.injEq] at he
  subst he
  simp [rootF, bindVals] at hp
  subst hp
  rcases blocks_empty (b := ⟨0, [], [], .base (.jump 1)⟩) rfl rfl rfl hr with ⟨d, ht, hr⟩ | ⟨_, ht, -⟩ |
      ⟨_, ht, -⟩ <;> rw [term_jump] at ht <;> cases ht
  rcases blocks_noPhis (b := rootB1) rfl rfl hr with ⟨env₂, st₂, d, hbody, ht, -⟩ |
      ⟨env₂, st₂, _, hbody, ht, -⟩ | ⟨env₂, st₂, out, hbody, ht, ho⟩ | ⟨out, hbody, ho⟩ <;>
    have hb := root_body hfa hsym hbody <;> by_cases hn : I.weiValue.toNat = 0 <;>
    simp only [hn, ite_true, ite_false] at hb ⊢
  all_goals first
    | (obtain ⟨env', h1, h2, ho'⟩ := hb; cases ho'; done)
    | (obtain ⟨env', h1, h2, ho'⟩ := hb; cases ho'; dsimp only [rootB1] at ht;
       rw [term_returnCode _ h1 h2] at ht; cases ht; first | done | exact ho)
    | (cases hb; done)
    | (cases hb; exact ho)

end Init

/-- FeConstant's handover object at the chain instance's symbol tables, or any whose init table has the runtime symbol
    where the chain's has it: every deployment halts, with the code at the runtime symbol when it moves no value and
    with a revert with no data otherwise, the world as it was. -/
theorem deploy_out {si sr : List (String × Nat × Nat)} (hsym : si.lookup "&FeConstant_runtime" = some (28, 1838))
    {args : ByteArray} {I : ExecutionEnv} {w : World} {out : Outcome}
    (h : (Object.ofModule irU.module irU.initEntry irU.runtimeEntry si sr).Deploy args I w out) :
    out = .ends (.error
      (if I.weiValue.toNat = 0 then .stop (I.code.readWithPadding 28 1838) w else .revert .empty)) := by
  unfold Object.Deploy at h
  have hr := root_run (P := ⟨irU.module, irU.initEntry, si⟩) func_root func_abi hsym (initEntry_eq ▸ h)
  cases hr
  rfl

section Spec

open Fe.IR Fe.Sem Fe.Host

/-- fe-spec's deployment entry of FeConstant on any host: the non-payable check, then nothing observable (the empty
    `init` body runs to unit with no cell and no host operation), and no immutable fields. -/
theorem initEntry_run {ρ σ : Type} (host : Host ρ σ) (s : InterpState) :
    ((initEntry P host).run s).run = (do
      if (← host.ctx .callValue) != 0 then Fe.M.revert ByteArray.empty
      else pure (.ok (ByteArray.empty, s))) := by
  fe_simp [initEntry, Sem.nonPayable, callFunc]
  apply bind_congr
  intro cv
  by_cases hcv : cv = 0
  · fe_simp [hcv]
    fe_run
    rfl
  · fe_simp [hcv]

/-- The model's deployment of FeConstant, its result put after `runtime`: a revert with no data when the call moves
    value, and otherwise `runtime` and the world with low memory reserved, nothing else changed. -/
theorem init_exec (I : ExecutionEnv) (w : World) (runtime args : ByteArray) :
    ((feModel P 1866 1838).init args >>= fun tail => pure (runtime ++ tail)).exec I w =
      if I.weiValue.toNat = 0 then some (.ok (runtime, w.reserved)) else some (.error (.revert .empty)) := by
  simp only [feModel, bind_assoc, Fe.M.exec_bind, exec_reserve, initEntry_run, specHost_callValue]
  by_cases hn : I.weiValue.toNat = 0 <;> simp [hn, Fe.EVM.callvalue]

end Spec

/-! ## The link and the end theorem -/

/-- Any code that starts with the init bytes holds the runtime bytes at the runtime symbol: `deployCheck`'s
    `embedsRuntime`, decided by the kernel for the chain instance, and the symbol's place and size. -/
theorem code_read (args : ByteArray) : (initBin ++ args).readWithPadding 28 1838 = runtimeBin := by
  have hd := Examples.FeConstant.deployCheck
  simp only [Sidecar.deployCheck, Bool.and_eq_true] at hd
  obtain ⟨off, size, hat, hread⟩ := embedsRuntime_read hd.1
  have hat' : Examples.FeConstant.s.runtimeAt = some (28, 1838) := by decide +kernel
  rw [hat'] at hat
  cases hat
  rw [Examples.FeConstant.code_init, Examples.FeConstant.code_runtime] at hread
  exact hread args

/-- Link 2 for FeConstant's deployment: every run of the init section of the object its handover module denotes, under
    an init symbol table with the runtime symbol where the chain instance's has it, ends as fe-spec's `initEntry` of
    FeConstant's program does on the EVM host, its result put after the runtime bytes. -/
theorem deploy_hrefines_fe {si sr : List (String × Nat × Nat)}
    (hsym : si.lookup "&FeConstant_runtime" = some (28, 1838)) :
    HRefinesDeployFe (Object.ofModule irU.module irU.initEntry irU.runtimeEntry si sr) (feModel P 1866 1838) initBin
      runtimeBin (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  intro I σ A feed args out _ hc _ _ _ hd
  refine ⟨_, deploy_out hsym hd, ?_⟩
  rw [init_exec]
  by_cases hn : I.weiValue.toNat = 0
  · simp only [hn, ite_true, hc, code_read]
    exact .ok_stop rfl rfl rfl
  · simp only [hn, ite_false]
    exact .exit _

/-- **FeConstant's deployment behaves as the Fe program means**: deployment by the init bytes of corpus v21's
    FeConstant (`-O0`), with any argument bytes, at an account that exists, not in a static frame, with calldata and
    code under `2 ^ 64` bytes, runs out of gas or of stack, or, under the call's real feed, ends as fe-spec's
    `initEntry` of FeConstant's program on the EVM host does, its result put after the runtime bytes.  The chain's
    instance (`refines_bin_ir_unoptimized`, through `slice3g_sound`) composed with link 2 (`deploy_hrefines_fe`). -/
theorem deploy_refines_fe :
    RefinesDeployFutOn .P1 initBin runtimeBin (feModel P 1866 1838) (fun _ => True)
      (fun I => CalldataFits I ∧ CodeFits I) :=
  S13.Examples.FeConstant.refines_bin_ir_unoptimized.2.toFe (deploy_hrefines_fe si_runtime)

end Fe.Link2.FeConstant
