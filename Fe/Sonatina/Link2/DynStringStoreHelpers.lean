import Fe.Sonatina.Link2.DynStringCheck
import Fe.Sonatina.Link2.DynStringReturnHelpers
import Fe.Sonatina.Link2.EventsEncode
import Fe.Sonatina.Link2.RevertError
import Fe.Sonatina.Link2.SlotSteps

/-!
# Link 2 M5b Phase 2: Shared stepping and helper soundness for `SolString::store` and `SolString::load`

Proves:
1. Shared U-IR and N-IR stepping primitives (`u256` wrapping arithmetic/bitwise/comparison,
   `bool` equality, `goto` with 0/1 args, `branch`, `root` load/store, `StRel.sstore`).
2. `SolString` storage head (`.field 0, .field 0`) and dynamic payload entry (`.field 0, .entry k`)
   load/store stepping lemmas (`steps_load_solStringHead`, `steps_store_solStringHead`,
   `steps_load_solStringEntry`, `steps_store_solStringEntry`).
3. Soundness theorems for all `SolString` helpers:
   - `boundedMaxU256N_sound`
   - `keccakWords1_sound`
   - `arrayDataSlot_sound`
   - `wrappingAdd_sound`
   - `payloadLocate_sound`
   - `leadingBytes_sound`
   - `wordCount_sound`
   - `panicFrom_sound`
   - `storedLen_sound`
   - `memSliceWordAt_sound`
   - `payloadWord_sound`
   - `dynStringSpanRefN_sound`
-/

namespace Fe.Link2.DynString

open Ethereum Ethereum.EVM Fe Fe.IR Fe.Sem Fe.EVM Fe.Link2 Fe.Link2.Events
open Fe.Sonatina.H (HStmt HInst HTerm HFunc HBlock HModule HSection HEnv BOut FOut
  ExecBody ExecBlocks ExecFunc stepInst stepTerm evalOp bindVals align32 heapBudget)

/-! ## Section 1: Shared U-IR / N-IR stepping primitives -/

/-- Seal a frame to avoid deep nested `Frame.succ`/`Frame.setVal` terms in Lean's elaborator. -/
theorem frame_seal_ds {fr : Frame} {f : FuncId} {b : Body} {blk st : Nat}
    {rs : Array (Option Ref)} {n : Nat}
    (hf : fr.func = f) (hb : fr.body = b) (hblk : fr.block = blk) (hst : fr.stmt = st)
    (hw : fr.work = []) (hpend : fr.pending = none) (hr : fr.roots = rs) (hsz : fr.env.size = n) :
    ∃ fr' : Frame, fr = fr' ∧
      fr'.func = f ∧ fr'.body = b ∧ fr'.block = blk ∧ fr'.stmt = st ∧
      fr'.work = [] ∧ fr'.pending = none ∧ fr'.roots = rs ∧ fr'.env.size = n ∧
      fr'.env = fr.env ∧ fr'.sessions = fr.sessions ∧ fr'.borrows = fr.borrows ∧
      frameCopies fr' = frameCopies fr :=
  ⟨fr, rfl, hf, hb, hblk, hst, hw, hpend, hr, hsz, rfl, rfl, rfl, rfl⟩

theorem hblocks_jump_next_ds {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {blk : HBlock} {tgt : Nat} {prev : Option Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    (htm : blk.term = .base (.jump tgt))
    (hres : (∃ d, stepTerm I env st blk.term = .goto d ∧ ExecBlocks S I f env prev d st o) ∨
            (∃ vs, stepTerm I env st blk.term = .ret vs ∧ o = .ret vs st) ∨
            (∃ out, stepTerm I env st blk.term = .halt out ∧ o = .halt out)) :
    ExecBlocks S I f env prev tgt st o := by
  rcases hres with ⟨d, ht, hn⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
  · rw [htm] at ht; simp [stepTerm] at ht; subst ht; exact hn
  · rw [htm] at ht; simp [stepTerm] at ht
  · rw [htm] at ht; simp [stepTerm] at ht

theorem hblocks_br_next_ds {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {blk : HBlock} {c : Fe.Sonatina.Operand} {tT tF : Nat} {prev : Option Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {cond : Bool}
    (htm : blk.term = .base (.br c tT tF))
    (hc : evalOp env c = some (.int 1 (if cond then 1 else 0)))
    (hres : (∃ d, stepTerm I env st blk.term = .goto d ∧ ExecBlocks S I f env prev d st o) ∨
            (∃ vs, stepTerm I env st blk.term = .ret vs ∧ o = .ret vs st) ∨
            (∃ out, stepTerm I env st blk.term = .halt out ∧ o = .halt out)) :
    ExecBlocks S I f env prev (if cond then tT else tF) st o := by
  rcases hres with ⟨d, ht, hn⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
  · rw [htm] at ht
    cases cond <;>
    · simp only [stepTerm, hc, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, ↓reduceIte, Bool.false_eq_true] at ht
      cases ht; exact hn
  · rw [htm] at ht
    cases cond <;> simp [stepTerm, hc, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
  · rw [htm] at ht
    cases cond <;> simp [stepTerm, hc, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht

theorem hblocks_ret_vals_ds {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {blk : HBlock} {ops : List Fe.Sonatina.Operand} {vs : List Fe.Sonatina.H.Val}
    {prev : Option Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    (htm : blk.term = .base (.ret ops))
    (hops : ops.mapM (evalOp env) = some vs)
    (hres : (∃ d, stepTerm I env st blk.term = .goto d ∧ ExecBlocks S I f env prev d st o) ∨
            (∃ vs', stepTerm I env st blk.term = .ret vs' ∧ o = .ret vs' st) ∨
            (∃ out, stepTerm I env st blk.term = .halt out ∧ o = .halt out)) :
    o = .ret vs st := by
  rcases hres with ⟨_, ht, _⟩ | ⟨vs', ht, ho⟩ | ⟨_, ht, _⟩
  · rw [htm] at ht; simp [stepTerm, hops] at ht
  · rw [htm] at ht; simp [stepTerm, hops] at ht; subst ht; exact ho
  · rw [htm] at ht; simp [stepTerm, hops] at ht

theorem hbody_call_out_ds {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {g : String} {ops : List Fe.Sonatina.Operand}
    {rest : List HStmt} {st : Fe.Sonatina.H.State} {bo : BOut}
    {vs : List Fe.Sonatina.H.Val}
    (hbm : ExecBody S I env ({ dsts := dsts, inst := .base (.call g ops) } :: rest) st bo)
    (hargs : ops.mapM (evalOp env) = some vs) :
    ∃ o', ExecFunc S I g vs st o' ∧
      match o' with
      | .ret rvs st1 => ∃ env1, bindVals S.module.structs env dsts rvs = some env1 ∧ ExecBody S I env1 rest st1 bo
      | .halt out => bo = .halt out := by
  cases hbm with
  | step hs _ _ => simp [stepInst] at hs
  | exit hs => simp [stepInst] at hs
  | ub hs => simp [stepInst] at hs
  | alloca hs _ _ _ _ _ => cases hs
  | objAlloc hs _ _ _ _ _ => cases hs
  | malloc hs _ _ _ _ _ _ _ => cases hs
  | exhausted hs _ _ _ => cases hs
  | call hs ha hc hb hrest =>
    cases hs; rw [hargs] at ha; cases ha
    exact ⟨_, hc, _, hb, hrest⟩
  | callHalt hs ha hc =>
    cases hs; rw [hargs] at ha; cases ha
    exact ⟨_, hc, rfl⟩

/-- `ExecBlocks` step for a block with a single phi node of 2 incoming entries. -/
theorem hblocks_step_phi1_2 {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {prev : Nat} {bid : Nat} {blk : HBlock} {st : Fe.Sonatina.H.State} {o : FOut}
    {vPhi : Nat} {tyPhi : Fe.Sonatina.Ty} {op1 op2 : Fe.Sonatina.Operand} {p1 p2 : Nat}
    {val : Fe.Sonatina.H.Val}
    (hblk : f.block? bid = some blk)
    (hphi : blk.phis = [⟨vPhi, tyPhi, [(op1, p1), (op2, p2)]⟩])
    (hev : ((if prev == p1 then some op1 else if prev == p2 then some op2 else none).bind (evalOp env)) = some val)
    {hrun : ExecBlocks S I f env (some prev) bid st o} :
    let env' := env.insert vPhi val
    ∃ bo, ExecBody S I env' blk.body st bo ∧
      match bo with
      | .cont env'' st'' =>
        (∃ dst, stepTerm I env'' st'' blk.term = .goto dst ∧
          ExecBlocks S I f env'' (some bid) dst st'' o) ∨
        (∃ vals, stepTerm I env'' st'' blk.term = .ret vals ∧ o = .ret vals st'') ∨
        (∃ out, stepTerm I env'' st'' blk.term = .halt out ∧ o = .halt out)
      | .halt out => o = .halt out := by
  have hEnter : ∀ {env₁ : HEnv},
      Fe.Sonatina.H.enter S.module.structs env (some prev) blk = some env₁ →
      env₁ = env.insert vPhi val := by
    intro env₁ he
    unfold Fe.Sonatina.H.enter at he
    simp only [hphi, List.mapM_cons, List.mapM_nil, List.find?_cons, List.find?_nil,
      List.map_cons, List.map_nil] at he
    have hlookup :
        ((match prev == p1 with
          | true => some (op1, p1)
          | false => match prev == p2 with | true => some (op2, p2) | false => none).bind
          (fun p => evalOp env p.1)) = some val := by
      cases h1 : (prev == p1) <;> cases h2 : (prev == p2) <;> simp [h1, h2] at hev ⊢ <;> exact hev
    have hlookup' :
        (match p1 == prev with
          | true => some (op1, p1)
          | false => match p2 == prev with | true => some (op2, p2) | false => none) >>=
          (fun p => evalOp env p.1) = some val := by
      have h1 : (p1 == prev) = (prev == p1) := by
        by_cases h : p1 = prev
        · subst h; simp
        · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
      have h2 : (p2 == prev) = (prev == p2) := by
        by_cases h : p2 = prev
        · subst h; simp
        · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
      rw [h1, h2]; exact hlookup
    change (((match p1 == prev with
        | true => some (op1, p1)
        | false => match p2 == prev with | true => some (op2, p2) | false => none) >>=
        fun p => evalOp env p.1) >>= fun x => some [x]) >>=
        (fun vals => bindVals S.module.structs env [(vPhi, tyPhi)] vals) = some env₁ at he
    rw [hlookup'] at he
    exact bindVals_one_eq he
  cases hrun with
  | goto hb he hbm ht hr =>
    rw [hblk] at hb; cases hb
    have h1 := hEnter he; subst h1
    exact ⟨_, hbm, .inl ⟨_, ht, hr⟩⟩
  | ret hb he hbm ht =>
    rw [hblk] at hb; cases hb
    have h1 := hEnter he; subst h1
    exact ⟨_, hbm, .inr (.inl ⟨_, ht, rfl⟩)⟩
  | halt hb he hbm ht =>
    rw [hblk] at hb; cases hb
    have h1 := hEnter he; subst h1
    exact ⟨_, hbm, .inr (.inr ⟨_, ht, rfl⟩)⟩
  | bodyHalt hb he hbm =>
    rw [hblk] at hb; cases hb
    have h1 := hEnter he; subst h1
    exact ⟨.halt _, hbm, rfl⟩

theorem hbody_step_ok_ds {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {inst : HInst} {rest : List HStmt}
    {st st1 : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val} {bo : BOut}
    (hbm : ExecBody S I env ({ dsts := dsts, inst := inst } :: rest) st bo)
    (hstep : stepInst S.ctx I env st inst = .ok vals st1) :
    ∃ env1, bindVals S.module.structs env dsts vals = some env1 ∧ ExecBody S I env1 rest st1 bo := by
  cases hbm with
  | step hs hb hrest =>
    rw [hstep] at hs; cases hs
    exact ⟨_, hb, hrest⟩
  | exit hs => rw [hstep] at hs; cases hs
  | ub hs => rw [hstep] at hs; cases hs
  | alloca hsi _ _ _ _ _ => subst hsi; simp [stepInst] at hstep
  | objAlloc hsi _ _ _ _ _ => subst hsi; simp [stepInst] at hstep
  | malloc hsi _ _ _ _ _ _ _ => subst hsi; simp [stepInst] at hstep
  | exhausted hsi _ _ _ => subst hsi; simp [stepInst] at hstep
  | call hsi _ _ _ _ => subst hsi; simp [stepInst] at hstep
  | callHalt hsi _ _ => subst hsi; simp [stepInst] at hstep

theorem hbody_sstore_exit_ds {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {aOp vOp : Fe.Sonatina.Operand} {rest : List HStmt}
    {st : Fe.Sonatina.H.State} {bo : BOut} {a y : Nat}
    (hbm : ExecBody S I env ({ dsts := dsts, inst := .base (.evm .sstore [aOp, vOp]) } :: rest) st bo)
    (ha : evalOp env aOp = some (.int 256 a)) (hv : evalOp env vOp = some (.int 256 y))
    (hperm : I.perm = false) :
    bo = .halt (.ends (.error .static)) := by
  have hm : [aOp, vOp].mapM (evalOp env) = some [.int 256 a, .int 256 y] := by simp [ha, hv]
  have hst : stepInst S.ctx I env st (.base (.evm .sstore [aOp, vOp])) = .exit .static := by
    simp [stepInst, hm, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity,
      Fe.Sonatina.EvmOp.memFree, Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, exec_sstore, hperm,
      Fe.Sonatina.H.State.uword, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
  cases hbm with
  | step hs _ _ => rw [hst] at hs; cases hs
  | exit hs => rw [hst] at hs; cases hs; rfl
  | ub hs => rw [hst] at hs; cases hs
  | alloca hsi _ _ _ _ _ => cases hsi
  | objAlloc hsi _ _ _ _ _ => cases hsi
  | malloc hsi _ _ _ _ _ _ _ => cases hsi
  | exhausted hsi _ _ _ => cases hsi
  | call hsi _ _ _ _ => cases hsi
  | callHalt hsi _ _ => cases hsi

theorem StRel.sstore_world {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {slot val : Nat}
    (hrel : StRel G s w st) :
    StRel G s (stored I w slot val)
      { st with world := { st.world with accounts := storeWord I.codeOwner st.world.accounts (UInt256.ofNat slot) (UInt256.ofNat val) } } :=
  hrel.setWorld
    ⟨by simp [stored, hrel.world.1], hrel.world.2.1, hrel.world.2.2.1, hrel.world.2.2.2.1, hrel.world.2.2.2.2⟩
    rfl rfl rfl

theorem mapM_args_0_ds {fr : Frame} {args : Array Fe.IR.Operand} {effs : Array Fe.IR.EffectArg}
    (hc : callArgsIs args effs [] = true) :
    effs = #[] ∧
    (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[] := by
  unfold callArgsIs argVals at hc
  simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hc
  obtain ⟨he, ha⟩ := hc
  have hnil : args = #[] := by
    cases h : args.toList with
    | nil => exact Array.toList_inj.mp h
    | cons _ _ => simp [h] at ha
  exact ⟨he, by rw [hnil, Array.mapM_empty]⟩

theorem mapM_args_1_ds {fr : Frame} {args : Array Fe.IR.Operand} {effs : Array Fe.IR.EffectArg}
    {v0 : ValueId} {x0 : Value}
    (hc : callArgsIs args effs [v0] = true)
    (h0 : fr.env[v0]? = some (some x0)) :
    effs = #[] ∧
    (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[x0] := by
  unfold callArgsIs argVals at hc
  simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hc
  obtain ⟨he, ha⟩ := hc
  cases h : args.toList with
  | nil => simp [h] at ha
  | cons a0 tl =>
    cases tl with
    | cons _ _ => simp [h] at ha
    | nil =>
      simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
      have hArr : args = #[a0] := by have := congrArg List.toArray h; simpa using this
      exact ⟨he, by rw [hArr, Array.mapM_eq_mapM_toList]; simp [Frame.value, ha, h0]⟩

theorem mapM_args_2_ds {fr : Frame} {args : Array Fe.IR.Operand} {effs : Array Fe.IR.EffectArg}
    {v0 v1 : ValueId} {x0 x1 : Value}
    (hc : callArgsIs args effs [v0, v1] = true)
    (h0 : fr.env[v0]? = some (some x0)) (h1 : fr.env[v1]? = some (some x1)) :
    effs = #[] ∧
    (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[x0, x1] := by
  unfold callArgsIs argVals at hc
  simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hc
  obtain ⟨he, ha⟩ := hc
  cases h : args.toList with
  | nil => simp [h] at ha
  | cons a0 tl =>
    cases tl with
    | nil => simp [h] at ha
    | cons a1 tl2 =>
      cases tl2 with
      | cons _ _ => simp [h] at ha
      | nil =>
        simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
        have hArr : args = #[a0, a1] := by have := congrArg List.toArray h; simpa using this
        exact ⟨he, by rw [hArr, Array.mapM_eq_mapM_toList]; simp [Frame.value, ha.1, ha.2, h0, h1]⟩

theorem step_define_constUnit_ds {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {c : SConst}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.const c)⟩)
    (hc : sconstUnitIs c = true) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v unitValue).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P host hat]
  have hev : (evalExpr P host fr (.const c) : InterpM Env World (Value × Frame)) = pure (unitValue, fr) :=
    evalExpr_sconstUnit hc
  simp only [execStatement, statementWork, hev, pure_bind,
    define_eq (fr := fr) hv, next_eq (fr := fr.setVal v unitValue) hat.flags hat.block hat.stmt,
    StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
    Except.map]

theorem step_define_u256_bin {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {op : Fe.IR.BinOp}
    {lo ro : Fe.IR.Operand} {a b : Nat} {res : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary op lo ro)⟩)
    (hl : fr.env[lo.value]? = some (some (.int a)))
    (hr : fr.env[ro.value]? = some (some (.int b)))
    (htl : isU256Val P fr.body lo.value = true)
    (hev : (binaryValue P (fr.body.values[lo.value]!.ty) op (.int a) (.int b) : InterpM Env World Value) = pure res)
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v res).succ :: rest⟩ s w := by
  obtain ⟨vi, _, hvi, _, _⟩ := isU256Val_spec htl
  have hty : (fr.valueTy lo.value : InterpM Env World TypeId) = pure vi.ty := by
    simp [Frame.valueTy, hvi, expectSome_some]
  have hviBang : fr.body.values[lo.value]! = vi := by
    have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
    have := (Array.getElem?_eq_getElem hlt).symm.trans hvi
    rw [getElem!_pos fr.body.values lo.value hlt]; exact Option.some.inj this
  rw [hviBang] at hev
  unfold StepTo; rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hl, hr, hty, hev, pure_bind,
    define_eq (fr := fr) hv, next_eq (fr := fr.setVal v res) hat.flags hat.block hat.stmt,
    StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
    Except.map]

theorem succ_setVal_env_self {fr : Frame} {v : ValueId} {x : Value} (h : v < fr.env.size) :
    (fr.setVal v x).succ.env[v]? = some (some x) :=
  setVal_env_self h

theorem succ_setVal_env_ne {fr : Frame} {v w : ValueId} {x : Value} (h : v ≠ w) :
    (fr.setVal w x).succ.env[v]? = fr.env[v]? :=
  setVal_env_ne h

@[simp] theorem succ_setVal_env_size {fr : Frame} {v : ValueId} {x : Value} :
    (fr.setVal v x).succ.env.size = fr.env.size :=
  setVal_env_size fr v x

theorem bindVals_two_init {structs : List (String × List Fe.Sonatina.Ty)}
    {v0 v1 : Nat} {t0 t1 : Fe.Sonatina.Ty} {x0 x1 : Fe.Sonatina.H.Val} {env0 : HEnv}
    (h : bindVals structs {} [(v0, t0), (v1, t1)] [x0, x1] = some env0) :
    env0 = (({} : HEnv).insert v0 x0).insert v1 x1 := by
  unfold bindVals at h; split at h <;> cases h; rfl

theorem bindVals_three_init {structs : List (String × List Fe.Sonatina.Ty)}
    {v0 v1 v2 : Nat} {t0 t1 t2 : Fe.Sonatina.Ty} {x0 x1 x2 : Fe.Sonatina.H.Val} {env0 : HEnv}
    (h : bindVals structs {} [(v0, t0), (v1, t1), (v2, t2)] [x0, x1, x2] = some env0) :
    env0 = ((({} : HEnv).insert v0 x0).insert v1 x1).insert v2 x2 := by
  unfold bindVals at h; split at h <;> cases h; rfl

theorem simpleNoFlags_flags_empty {b : Body} (h : simpleNoFlags b = true) :
    (b.drops.map (·.flags)).getD #[] = #[] := by
  unfold simpleNoFlags at h
  cases hd : b.drops with
  | none => rfl
  | some d =>
    rw [hd] at h; simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Array.isEmpty_iff] at h ⊢
    exact h.1

theorem except_pure {ε α} (x : α) : (pure x : Except ε α) = .ok x := rfl

theorem sconstInt?_to_is {P : Program} {c : SConst} {k : Nat} (h : sconstInt? P c = some k) :
    sconstIntIs P c k = true := by
  unfold sconstInt? at h; unfold sconstIntIs
  cases c with
  | value cv =>
    cases cv with
    | int ty lit =>
      dsimp only at h ⊢
      split at h
      · rename_i h1; simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        rw [h1.1, Bool.true_and, beq_iff_eq, Int.toNat_of_nonneg h1.2]
      · cases h
    | _ => cases h
  | ref _ _ ov =>
    cases ov with
    | none => cases h
    | some cv =>
      cases cv with
      | int ty lit =>
        dsimp only at h ⊢
        split at h
        · rename_i h1; simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          rw [h1.1, Bool.true_and, beq_iff_eq, Int.toNat_of_nonneg h1.2]
        · cases h
      | _ => cases h
  | description _ => cases h
  | evidence _ => cases h
  | invalid => cases h

theorem atReturn_some_ds {fr : Frame} {blk : Block} {rr : Fe.IR.Operand} {v : Value}
    (hf : NoFlags fr.body) (hb : fr.body.blocks[fr.block]? = some blk)
    (hs : blk.statements[fr.stmt]? = none) (ht : blk.terminator = .return (some rr))
    (hw : fr.work = []) (hss : fr.sessions = #[]) (hbr : fr.borrows = #[])
    (hv : fr.env[rr.value]? = some (some v)) :
    AtReturn fr v :=
  atReturn_of hf hb hs ht hw hss hbr (by simp [RetVal, hv])

theorem intTyOf_u256 {P : Program} {ty : TypeId}
    (ht : isIntTy P ty 256 false = true) :
    (intTyOf P ty : InterpM Env World Fe.Sem.IntTy) = pure ⟨256, false⟩ := by
  obtain ⟨ti, hti, htk⟩ := isIntTy_spec ht
  cases ti
  simp only [] at htk
  subst htk
  simp [intTyOf, intTy?, hti, expectSome_some]

private theorem u256_ofPattern_pattern (x : Int) :
    (Fe.Sem.IntTy.mk 256 false).ofPattern ((Fe.Sem.IntTy.mk 256 false).pattern x) =
      (((x % (2 ^ 256 : Nat)).toNat : Nat) : Int) := by
  simp only [Fe.Sem.IntTy.pattern, Fe.Sem.IntTy.ofPattern, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hlt : (x % (2 ^ 256 : Nat)).toNat < 2 ^ 256 := by omega
  congr 1; exact Nat.mod_eq_of_lt hlt

theorem binaryValue_u256_addWrap {P : Program} {ty : TypeId} {a b : Nat}
    (ht : isIntTy P ty 256 false = true) :
    (binaryValue P ty (.add .wrapping) (.int a) (.int b) : InterpM Env World Value) =
      pure (.int ((a + b) % 2 ^ 256 : Nat)) := by
  have hint := intTyOf_u256 ht
  have hval : (Fe.Sem.IntTy.mk 256 false).wrap ((a : Int) + (b : Int)) = (((a + b) % 2 ^ 256 : Nat) : Int) := by
    rw [Fe.Sem.IntTy.wrap, u256_ofPattern_pattern]
    have h1 : ((a : Int) + (b : Int)) % (2 ^ 256 : Nat) = (((a + b) % 2 ^ 256 : Nat) : Int) := by
      exact_mod_cast (Int.natCast_emod (a + b) (2 ^ 256)).symm
    rw [h1, Int.toNat_natCast]
  simp only [binaryValue, hint, pure_bind, Fe.Sem.IntTy.arith, hval, liftOp, except_pure, map_pure]

theorem binaryValue_u256_subWrap {P : Program} {ty : TypeId} {a b : Nat}
    (ht : isIntTy P ty 256 false = true) (hb : b < 2 ^ 256) :
    (binaryValue P ty (.sub .wrapping) (.int a) (.int b) : InterpM Env World Value) =
      pure (.int ((a + (2 ^ 256 - b)) % 2 ^ 256 : Nat)) := by
  have hint := intTyOf_u256 ht
  have hval : (Fe.Sem.IntTy.mk 256 false).wrap ((a : Int) - (b : Int)) = (((a + (2 ^ 256 - b)) % 2 ^ 256 : Nat) : Int) := by
    rw [Fe.Sem.IntTy.wrap, u256_ofPattern_pattern]
    have h1 : (a : Int) - (b : Int) + (2 ^ 256 : Nat) = ((a + (2 ^ 256 - b) : Nat) : Int) := by omega
    have h2 : ((a : Int) - (b : Int)) % (2 ^ 256 : Nat) = (((a + (2 ^ 256 - b)) % 2 ^ 256 : Nat) : Int) := by
      rw [← Int.add_emod_right ((a : Int) - (b : Int)) (2 ^ 256 : Nat), h1]
      exact (Int.natCast_emod _ _).symm
    rw [h2, Int.toNat_natCast]
  simp only [binaryValue, hint, pure_bind, Fe.Sem.IntTy.arith, hval, liftOp, except_pure, map_pure]

theorem binaryValue_u256_subWrap_le {P : Program} {ty : TypeId} {a b : Nat}
    (ht : isIntTy P ty 256 false = true) (ha : a < 2 ^ 256) (hle : b ≤ a) :
    (binaryValue P ty (.sub .wrapping) (.int a) (.int b) : InterpM Env World Value) =
      pure (.int ((a - b : Nat) : Int)) := by
  rw [binaryValue_u256_subWrap ht (by omega)]
  have : (a + (2 ^ 256 - b)) % 2 ^ 256 = a - b := by omega
  rw [this]

theorem binaryValue_u256_mulWrap {P : Program} {ty : TypeId} {a b : Nat}
    (ht : isIntTy P ty 256 false = true) :
    (binaryValue P ty (.mul .wrapping) (.int a) (.int b) : InterpM Env World Value) =
      pure (.int ((a * b) % 2 ^ 256 : Nat)) := by
  have hint := intTyOf_u256 ht
  have hval : (Fe.Sem.IntTy.mk 256 false).wrap ((a : Int) * (b : Int)) = (((a * b) % 2 ^ 256 : Nat) : Int) := by
    rw [Fe.Sem.IntTy.wrap, u256_ofPattern_pattern]
    have h1 : ((a : Int) * (b : Int)) % (2 ^ 256 : Nat) = (((a * b) % 2 ^ 256 : Nat) : Int) := by
      exact_mod_cast (Int.natCast_emod (a * b) (2 ^ 256)).symm
    rw [h1, Int.toNat_natCast]
  simp only [binaryValue, hint, pure_bind, Fe.Sem.IntTy.arith, hval, liftOp, except_pure, map_pure]

theorem binaryValue_u256_divWrap {P : Program} {ty : TypeId} {a b : Nat}
    (ht : isIntTy P ty 256 false = true) (ha : a < 2 ^ 256) (hb : b ≠ 0) :
    (binaryValue P ty (.div .wrapping) (.int a) (.int b) : InterpM Env World Value) =
      pure (.int ((a / b : Nat) : Int)) := by
  have hint := intTyOf_u256 ht
  have hb0 : ((b : Int) = 0) = False := by simp [hb]
  have htd : (a : Int).tdiv (b : Int) = ((a / b : Nat) : Int) := rfl
  have hval : (Fe.Sem.IntTy.mk 256 false).wrap ((a : Int).tdiv (b : Int)) = ((a / b : Nat) : Int) := by
    rw [htd, Fe.Sem.IntTy.wrap, u256_ofPattern_pattern]
    have h1 : ((a / b : Nat) : Int) % (2 ^ 256 : Nat) = (((a / b) % 2 ^ 256 : Nat) : Int) :=
      (Int.natCast_emod _ _).symm
    rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)]
  simp only [binaryValue, hint, pure_bind, Fe.Sem.IntTy.arith, hb0, ↓reduceIte, hval, liftOp, except_pure, map_pure]

theorem binaryValue_u256_bitAnd {P : Program} {ty : TypeId} {a b : Nat}
    (ht : isIntTy P ty 256 false = true) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (binaryValue P ty .bitAnd (.int a) (.int b) : InterpM Env World Value) =
      pure (.int ((a &&& b : Nat) : Int)) := by
  have hint := intTyOf_u256 ht
  have hpa : (Fe.Sem.IntTy.mk 256 false).pattern (a : Int) = a := by
    simp only [Fe.Sem.IntTy.pattern]
    have h1 : (a : Int) % (2 ^ 256 : Nat) = ((a % 2 ^ 256 : Nat) : Int) := (Int.natCast_emod _ _).symm
    rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt ha]
  have hpb : (Fe.Sem.IntTy.mk 256 false).pattern (b : Int) = b := by
    simp only [Fe.Sem.IntTy.pattern]
    have h1 : (b : Int) % (2 ^ 256 : Nat) = ((b % 2 ^ 256 : Nat) : Int) := (Int.natCast_emod _ _).symm
    rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt hb]
  have hlt : (a &&& b) < 2 ^ 256 := Nat.and_lt_two_pow a hb
  simp only [binaryValue, hint, pure_bind, Fe.Sem.IntTy.arith, Fe.Sem.IntTy.bitwise, hpa, hpb,
    Fe.Sem.IntTy.ofPattern, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hlt, liftOp,
    except_pure, map_pure]

theorem binaryValue_u256_bitOr {P : Program} {ty : TypeId} {a b : Nat}
    (ht : isIntTy P ty 256 false = true) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (binaryValue P ty .bitOr (.int a) (.int b) : InterpM Env World Value) =
      pure (.int ((a ||| b : Nat) : Int)) := by
  have hint := intTyOf_u256 ht
  have hpa : (Fe.Sem.IntTy.mk 256 false).pattern (a : Int) = a := by
    simp only [Fe.Sem.IntTy.pattern]
    have h1 : (a : Int) % (2 ^ 256 : Nat) = ((a % 2 ^ 256 : Nat) : Int) := (Int.natCast_emod _ _).symm
    rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt ha]
  have hpb : (Fe.Sem.IntTy.mk 256 false).pattern (b : Int) = b := by
    simp only [Fe.Sem.IntTy.pattern]
    have h1 : (b : Int) % (2 ^ 256 : Nat) = ((b % 2 ^ 256 : Nat) : Int) := (Int.natCast_emod _ _).symm
    rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt hb]
  have hlt : (a ||| b) < 2 ^ 256 := Nat.or_lt_two_pow ha hb
  simp only [binaryValue, hint, pure_bind, Fe.Sem.IntTy.arith, Fe.Sem.IntTy.bitwise, hpa, hpb,
    Fe.Sem.IntTy.ofPattern, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hlt, liftOp,
    except_pure, map_pure]

theorem binaryValue_u256_shr {P : Program} {ty : TypeId} {a b : Nat}
    (ht : isIntTy P ty 256 false = true) (_ha : a < 2 ^ 256) (hb : b < 256) :
    (binaryValue P ty .shr (.int a) (.int b) : InterpM Env World Value) =
      pure (.int ((a >>> b : Nat) : Int)) := by
  have hint := intTyOf_u256 ht
  have hpb : (Fe.Sem.IntTy.mk 256 false).pattern (b : Int) = b := by
    simp only [Fe.Sem.IntTy.pattern]
    have h1 : (b : Int) % (2 ^ 256 : Nat) = ((b % 2 ^ 256 : Nat) : Int) := (Int.natCast_emod _ _).symm
    rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  have hbg : ¬ (b ≥ 256) := by omega
  have hdiv : ((a : Int).fdiv ((2 : Int) ^ b)) = ((a >>> b : Nat) : Int) := by
    rw [Nat.shiftRight_eq_div_pow, show ((2 : Int) ^ b) = ((2 ^ b : Nat) : Int) from (Int.natCast_pow 2 b).symm]
    exact (Int.ofNat_fdiv a (2 ^ b)).symm
  simp only [binaryValue, hint, pure_bind, Fe.Sem.IntTy.arith, Fe.Sem.IntTy.shr, hpb, hbg,
    ↓reduceIte, liftOp, except_pure, map_pure]
  rw [hdiv]

theorem step_define_u256_bitNot {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {uo : Fe.IR.Operand} {a : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.unary .bitNot uo)⟩)
    (hu : fr.env[uo.value]? = some (some (.int a)))
    (htu : isU256Val P fr.body uo.value = true)
    (ha : a < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int ((2 ^ 256 - 1 - a : Nat) : Int))).succ :: rest⟩ s w := by
  obtain ⟨vi, ti, hvi, hti, htk⟩ := isU256Val_spec htu
  have hty : (fr.valueTy uo.value : InterpM Env World TypeId) = pure vi.ty := by
    simp [Frame.valueTy, hvi, expectSome_some]
  have htu' : isIntTy P vi.ty 256 false = true := by
    unfold isIntTy; rw [hti]; simp [htk]
  have hint := intTyOf_u256 htu'
  have hnot : (Fe.Sem.IntTy.mk 256 false).bitNot (a : Int) = ((2 ^ 256 - 1 - a : Nat) : Int) := by
    rw [Fe.Sem.IntTy.bitNot, Fe.Sem.IntTy.wrap, u256_ofPattern_pattern]
    have h1 : (-(a : Int) - 1) + (2 ^ 256 : Nat) = ((2 ^ 256 - 1 - a : Nat) : Int) := by omega
    have h2 : (-(a : Int) - 1) % (2 ^ 256 : Nat) = (((2 ^ 256 - 1 - a) % 2 ^ 256 : Nat) : Int) := by
      rw [← Int.add_emod_right (-(a : Int) - 1) (2 ^ 256 : Nat), h1]
      exact (Int.natCast_emod _ _).symm
    rw [h2, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  unfold StepTo; rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hu, hty, unaryValue, hint,
    hnot, pure_bind, define_eq (fr := fr) hv,
    next_eq (fr := fr.setVal v (.int ((2 ^ 256 - 1 - a : Nat) : Int))) hat.flags hat.block hat.stmt,
    StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
    Except.map]

theorem step_define_u256_comp {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {cmp : Fe.IR.CompOp}
    {lo ro : Fe.IR.Operand} {a b : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.comp cmp) lo ro)⟩)
    (hl : fr.env[lo.value]? = some (some (.int a)))
    (hr : fr.env[ro.value]? = some (some (.int b)))
    (htl : isU256Val P fr.body lo.value = true)
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.bool (Fe.Sem.IntTy.compare cmp a b))).succ :: rest⟩ s w :=
  step_define_u256_bin hat hl hr htl (by simp [binaryValue]) hv

theorem step_define_bool_eq {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {lo ro : Fe.IR.Operand} {a b : Bool}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.comp .eq) lo ro)⟩)
    (hl : fr.env[lo.value]? = some (some (.bool a)))
    (hr : fr.env[ro.value]? = some (some (.bool b)))
    (htl : isBoolVal P fr.body lo.value = true)
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.bool (a == b))).succ :: rest⟩ s w := by
  have hvi : ∃ vi, fr.body.values[lo.value]? = some vi := by
    unfold isBoolVal at htl; cases h : fr.body.values[lo.value]? with
    | none => simp [h] at htl | some vi => exact ⟨vi, rfl⟩
  obtain ⟨vi, hvi⟩ := hvi
  have hty : (fr.valueTy lo.value : InterpM Env World TypeId) = pure vi.ty := by
    simp [Frame.valueTy, hvi, expectSome_some]
  unfold StepTo; rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hl, hr, hty, binaryValue, pure_bind,
    define_eq (fr := fr) hv, next_eq (fr := fr.setVal v (.bool (a == b))) hat.flags hat.block hat.stmt,
    StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
    Except.map]

theorem step_goto_empty_ds {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk tgtBlk : Block} {tgt : Fe.IR.Successor}
    {rest : List Frame} {s : InterpState} {w : World}
    (hfl : NoFlags fr.body)
    (hblk : fr.body.blocks[fr.block]? = some blk)
    (hst : blk.statements[fr.stmt]? = none)
    (hw : fr.work = [])
    (htm : blk.terminator = .goto tgt)
    (htblk : fr.body.blocks[tgt.block]? = some tgtBlk)
    (hp : tgtBlk.params = #[]) (ha : tgt.args = #[]) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨{ fr with block := tgt.block, stmt := 0, work := [] } :: rest⟩ s w := by
  unfold StepTo
  have hflB := applyFlags_eq (ρ := Env) (σ := World) (fr := fr) hfl (.beforeTerminator fr.block)
  have hflS := applyFlags_eq (ρ := Env) (σ := World) (fr := { fr with block := tgt.block, stmt := 0, work := [] }) hfl (.blockStart tgt.block)
  simp only [Sem.step, hblk, hst, hw, expectSome_some, pure_bind, hflB, execTerminator, htm,
    jump, htblk, hp, ha, Array.size_empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Array.mapM_empty, ← Array.foldlM_toList, Array.toList_zip, Array.toList_empty,
    List.zip_nil_left, List.foldlM_nil, hflS,
    StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]

theorem step_goto_one_ds {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk tgtBlk : Block} {tgt : Fe.IR.Successor}
    {p0 : ValueId} {argOp : Fe.IR.Operand} {val : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hfl : NoFlags fr.body)
    (hblk : fr.body.blocks[fr.block]? = some blk)
    (hst : blk.statements[fr.stmt]? = none)
    (hw : fr.work = [])
    (htm : blk.terminator = .goto tgt)
    (htblk : fr.body.blocks[tgt.block]? = some tgtBlk)
    (hp : tgtBlk.params = #[p0]) (ha : tgt.args = #[argOp])
    (hev : fr.env[argOp.value]? = some (some val))
    (hpLt : p0 < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr.setVal p0 val with block := tgt.block, stmt := 0, work := [] } :: rest⟩ s w := by
  unfold StepTo
  have hflB := applyFlags_eq (ρ := Env) (σ := World) (fr := fr) hfl (.beforeTerminator fr.block)
  have hflS := applyFlags_eq (ρ := Env) (σ := World)
    (fr := { fr.setVal p0 val with block := tgt.block, stmt := 0, work := [] }) hfl (.blockStart tgt.block)
  have hmap : ((#[argOp] : Array Fe.IR.Operand).mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[val] := by
    rw [Array.mapM_eq_mapM_toList]; simp [Frame.value, hev]
  have hdef : (fr.define p0 val : InterpM Env World Frame) = pure (fr.setVal p0 val) := define_eq hpLt
  simp only [Sem.step, hblk, hst, hw, expectSome_some, pure_bind, hflB, execTerminator, htm,
    jump, htblk, hp, ha, Array.size_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hmap, ← Array.foldlM_toList, Array.toList_zip, List.toList_toArray, List.zip_cons_cons,
    List.zip_nil_left, List.foldlM_cons, List.foldlM_nil, hdef, hflS,
    StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]

theorem step_branch_empty_ds {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk tgtBlk : Block} {cnd : Fe.IR.Operand} {tT tF : Fe.IR.Successor}
    {cond : Bool} {rest : List Frame} {s : InterpState} {w : World}
    (hfl : NoFlags fr.body)
    (hblk : fr.body.blocks[fr.block]? = some blk)
    (hst : blk.statements[fr.stmt]? = none)
    (hw : fr.work = [])
    (htm : blk.terminator = .branch cnd tT tF)
    (hc : fr.env[cnd.value]? = some (some (.bool cond)))
    (htblk : fr.body.blocks[(if cond then tT else tF).block]? = some tgtBlk)
    (hp : tgtBlk.params = #[]) (ha : (if cond then tT else tF).args = #[]) :
    StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with block := (if cond then tT else tF).block, stmt := 0, work := [] } :: rest⟩ s w := by
  unfold StepTo
  have hflB := applyFlags_eq (ρ := Env) (σ := World) (fr := fr) hfl (.beforeTerminator fr.block)
  have hflS := applyFlags_eq (ρ := Env) (σ := World)
    (fr := { fr with block := (if cond then tT else tF).block, stmt := 0, work := [] }) hfl (.blockStart (if cond then tT else tF).block)
  cases cond <;>
  · simp only [↓reduceIte, Bool.false_eq_true] at htblk ha hflS ⊢
    simp only [Sem.step, hblk, hst, hw, expectSome_some, pure_bind, hflB, execTerminator, htm,
      Frame.value, hc, jump, htblk, hp, ha, Array.size_empty, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, Array.mapM_empty, ← Array.foldlM_toList, Array.toList_zip, Array.toList_empty,
      List.zip_nil_left, List.foldlM_nil, hflS,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]

theorem steps_load_rootK_ds {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v k c : Nat} {ty : TypeId} {md : ReadMode}
    {rt : RootInfo} {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.load ⟨.root k, #[], ty⟩ md)⟩)
    (hrt : fr.body.roots[k]? = some rt)
    (hrc : fr.roots[k]? = some (some (.cell c [])))
    (hcell : s.cells[c]? = some (some val))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v val).succ :: rest⟩ s w := by
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.load v ty)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, placeBase, hrt, hrc, expectSome_some, pure_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
    rfl
  have hs2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.load v ty)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v val] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      loadRef, StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, 
      readCell_run (path := []) (x := val) (y := val) hcell rfl,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map]
    rfl
  have hs3 : StepTo P host I
      ⟨{ fr with work := [.define v val] } :: rest⟩ s w
      ⟨(fr.setVal v val).succ :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      define_eq (fr := { fr with work := [.define v val] }) (by simpa using hv),
      next_eq (fr := ({ fr with work := [.define v val] }).setVal v val) hat.flags hat.block hat.stmt,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
    simp [Frame.setVal, Frame.succ]
  exact .step hs1 (.step hs2 (.single hs3))

theorem steps_store_rootK_ds {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid k c : Nat} {ty : TypeId} {op : Fe.IR.Operand}
    {rt : RootInfo} {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .store ⟨.root k, #[], ty⟩ op⟩)
    (hrt : fr.body.roots[k]? = some rt)
    (hrc : fr.roots[k]? = some (some (.cell c [])))
    (hop : fr.env[op.value]? = some (some val))
    (hclt : c < s.cells.size) :
    Steps P host I ⟨fr :: rest⟩ s w
      ⟨fr.succ :: rest⟩ { s with cells := s.cells.set! c (some val) } w := by
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.store ty val)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, placeBase, hrt, hrc, Frame.value, hop, expectSome_some,
      pure_bind, StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure,
      Fe.M.exec_pure, Except.map]
    rfl
  have hwc : (writeCell c [] val : InterpM Env World Unit).run s =
      pure ((), { s with cells := s.cells.set! c (some val) }) := by
    have hsetC : s.cells.set c (some val) hclt = s.cells.set! c (some val) := by
      rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_left hclt]
    have hgetRun : ∀ (st : InterpState), (getThe InterpState : InterpM Env World InterpState).run st = pure (st, st) := fun _ => rfl
    have hsetRun : ∀ (st st' : InterpState), (MonadStateOf.set st' : InterpM Env World Unit).run st = pure ((), st') := fun _ _ => rfl
    cases hcur : s.cells[c]'hclt with
    | none =>
      simp only [writeCell, StateT.run_bind, hgetRun, pure_bind, hclt, ↓reduceDIte, hcur,
        List.isEmpty_nil, ↓reduceIte, hsetRun, hsetC]
    | some v0 =>
      simp only [writeCell, StateT.run_bind, hgetRun, pure_bind, hclt, ↓reduceDIte, hcur,
        Value.set, except_pure, hsetRun, hsetC]
  have hs2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.store ty val)] } :: rest⟩ s w
      ⟨{ fr with work := [.finish] } :: rest⟩ { s with cells := s.cells.set! c (some val) } w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      storeRef, StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, 
      hwc, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map]
    rfl
  have hs3 : StepTo P host I
      ⟨{ fr with work := [.finish] } :: rest⟩ { s with cells := s.cells.set! c (some val) } w
      ⟨fr.succ :: rest⟩ { s with cells := s.cells.set! c (some val) } w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      next_eq (fr := { fr with work := [.finish] }) hat.flags hat.block hat.stmt,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
    simp [Frame.succ]
  exact .step hs1 (.step hs2 (.single hs3))

/-! ## Section 2: `SolString` storage head & payload entry stepping -/

/-- Unpacked storage layout facts from `solStringStorageCapOk P b v payTy = true`. -/
structure SolStringStorageInfo (P : Program) (b : Body) (v : ValueId) (payTy : TypeId) where
  vi : ValueInfo
  ti : TypeInfo
  ck : CapabilityKind
  sty : TypeId
  si : TypeInfo
  pi : TypeInfo
  sfs : Array FieldInfo
  sSt : StorageLayout
  pfs : Array FieldInfo
  pSt : StorageLayout
  sf0 : FieldInfo
  sp0 : Placement
  pf0 : FieldInfo
  pp0 : Placement
  hvi : b.values[v]? = some vi
  hti : P.types[vi.ty]? = some ti
  hck : ti.kind = .capability ck sty
  hsi : P.types[sty]? = some si
  hpi : P.types[payTy]? = some pi
  hsk : si.kind = .struct sfs
  hsSt : si.storage = some sSt
  hpk : pi.kind = .struct pfs
  hpSt : pi.storage = some pSt
  hsLane : sSt.laneBytes = none
  hpLane : pSt.laneBytes = none
  hsPin : si.pinned = none ∨ si.pinned = some .storage
  hpPin : pi.pinned = some .storage
  hsf0 : sfs[0]? = some sf0
  hsp0 : (sSt.fields.bind (·[0]?)) = some sp0
  hsf0Ty : sf0.ty = payTy
  hsp0Slot : sp0.slot = 0
  hsp0Lane : sp0.lane = none
  hsp0Sh : sp0.shared = false
  hsp0Nar : sp0.narrowed = false
  hsp0Part : sp0.partial = false
  hpf0 : pfs[0]? = some pf0
  hpp0 : (pSt.fields.bind (·[0]?)) = some pp0
  hpf0Int : isIntTy P pf0.ty 256 false = true
  hpf0Pin : P.types[pf0.ty]?.map (·.pinned) = some none
  hpp0Slot : pp0.slot = 0
  hpp0Lane : pp0.lane = none
  hpp0Sh : pp0.shared = false
  hpp0Nar : pp0.narrowed = false
  hpp0Part : pp0.partial = false

theorem solStringStorageCapOk_spec {P : Program} {b : Body} {v : ValueId} {payTy : TypeId}
    (h : solStringStorageCapOk P b v payTy = true) :
    Nonempty (SolStringStorageInfo P b v payTy) := by
  unfold solStringStorageCapOk at h
  cases hvi : b.values[v]? with | none => simp [hvi] at h | some vi =>
  rw [hvi] at h; dsimp only at h
  cases hti : P.types[vi.ty]? with | none => simp [hti] at h | some ti =>
  rw [hti] at h; dsimp only at h
  cases hck : ti.kind with | capability ck sty => _ | _ => simp [hck] at h
  rw [hck] at h; dsimp only at h
  cases hsi : P.types[sty]? with | none => simp [hsi] at h | some si =>
  cases hpi : P.types[payTy]? with | none => simp [hsi, hpi] at h | some pi =>
  rw [hsi, hpi] at h; dsimp only at h
  cases hsk : si.kind with | struct sfs => _ | _ => simp [hsk] at h
  cases hsSt : si.storage with | none => simp [hsk, hsSt] at h | some sSt =>
  cases hpk : pi.kind with | struct pfs => _ | _ => simp [hsk, hsSt, hpk] at h
  cases hpSt : pi.storage with | none => simp [hsk, hsSt, hpk, hpSt] at h | some pSt =>
  rw [hsk, hsSt, hpk, hpSt] at h; dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, and_assoc] at h
  obtain ⟨hsLane, hpLane, hsPin, hpPin, hsf, hpf⟩ := h
  cases hsf0 : sfs[0]? with | none => simp [hsf0] at hsf | some sf0 =>
  cases hsp0 : sSt.fields.bind (·[0]?) with | none => simp [hsf0, hsp0] at hsf | some sp0 =>
  rw [hsf0, hsp0] at hsf; dsimp only at hsf
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true', and_assoc] at hsf
  obtain ⟨hsf0Ty, hsp0Slot, hsp0Lane, hsp0Sh, hsp0Nar, hsp0Part⟩ := hsf
  cases hpf0 : pfs[0]? with | none => simp [hpf0] at hpf | some pf0 =>
  cases hpp0 : pSt.fields.bind (·[0]?) with | none => simp [hpf0, hpp0] at hpf | some pp0 =>
  rw [hpf0, hpp0] at hpf; dsimp only at hpf
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true', and_assoc] at hpf
  obtain ⟨hpf0Int, hpf0Pin, hpp0Slot, hpp0Lane, hpp0Sh, hpp0Nar, hpp0Part⟩ := hpf
  exact ⟨⟨vi, ti, ck, sty, si, pi, sfs, sSt, pfs, pSt, sf0, sp0, pf0, pp0,
    hvi, hti, hck, hsi, hpi, hsk, hsSt, hpk, hpSt, hsLane, hpLane, hsPin, hpPin,
    hsf0, hsp0, hsf0Ty, hsp0Slot, hsp0Lane, hsp0Sh, hsp0Nar, hsp0Part,
    hpf0, hpp0, hpf0Int, hpf0Pin, hpp0Slot, hpp0Lane, hpp0Sh, hpp0Nar, hpp0Part⟩⟩

theorem bodyOf_func_kind {P : Program} {g : FuncId} {b : Body} (h : bodyOf P g = some b) :
    ∃ fn o p d r, P.funcs[g]? = some fn ∧ fn.kind = .body o p d r b := by
  unfold bodyOf nBodyOf at h
  cases hfn : P.funcs[g]? with
  | none => simp [hfn] at h
  | some fn =>
    rw [hfn] at h
    cases hfk : fn.kind with
    | body o p d r b' => simp [hfk] at h; subst h; exact ⟨fn, o, p, d, r, rfl, hfk⟩
    | intrinsic _ _ _ _ => simp [hfk] at h

theorem enterSimpleBody0 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {g : FuncId} {b : Body} {s : InterpState} {w : World}
    (hb : bodyOf P g = some b) (hsb : simpleBody P b 0 = true) :
    EnterOk P host I g #[] #[] s w (frame0 g b #[] s.cells.size) s w := by
  obtain ⟨fn, o, p, d, r, hfn, hfk⟩ := bodyOf_func_kind hb
  unfold simpleBody at hsb
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hsb
  obtain ⟨hbEnt, hbPC, hbRoots, hbIn, hbNoFl, _⟩ := hsb
  have hnf : NoFlags b := simpleNoFlags_noFlags hbNoFl
  have hflEmpty : (Option.map (fun x => x.flags) b.drops).getD #[] = #[] := by
    unfold simpleNoFlags at hbNoFl
    cases hd : b.drops with
    | none => rfl
    | some d =>
      rw [hd] at hbNoFl; simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Array.isEmpty_iff] at hbNoFl ⊢
      exact hbNoFl.1
  have hflS := applyFlags_eq (ρ := Env) (σ := World) (fr := frame0 g b #[] s.cells.size) hnf (.blockStart b.entry)
  have hInArr : b.inputs = #[] := Array.isEmpty_iff.mp (by simp [Array.isEmpty, hbIn])
  unfold EnterOk enter
  simp only [hfn, hfk, hbPC, hbRoots, hInArr, Array.size_empty, Array.mapM_empty, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, expectSome_some, pure_bind, StateT.run_bind, ExceptT.run_bind,
    Fe.M.exec_bind, ← Array.foldlM_toList, Array.toList_empty, List.foldlM_nil]
  have hfrInit : Frame.mk g b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] []
      ((Option.map (fun x => x.flags) b.drops).getD #[]) =
      frame0 g b #[] s.cells.size := by simp [frame0, rootsFrom, hbRoots, hflEmpty]
  rw [hfrInit, hflS]
  simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]

theorem pinnedSpace_storage {P : Program} {ty : TypeId}
    (h : match P.types[ty]? with | none => True | some ti => ti.pinned = none ∨ ti.pinned = some .storage) :
    pinnedSpace P ty .storage = .storage := by
  unfold pinnedSpace
  cases ht : P.types[ty]? with
  | none => rfl
  | some ti =>
    rw [ht] at h
    rcases ti with ⟨_, _, _, _, pin, _, _, _, _⟩
    dsimp only at h
    rcases h with hp | hp <;> simp [hp]

theorem SolStringStorageInfo.pinRef_sty {P : Program} {b : Body} {v : ValueId} {payTy : TypeId}
    (info : SolStringStorageInfo P b v payTy) (slot : Nat) :
    pinRef P info.sty (.host .storage slot none) = .host .storage slot none := by
  dsimp only [pinRef]
  rw [pinnedSpace_storage (by rw [info.hsi]; exact info.hsPin)]

theorem SolStringStorageInfo.walkState0_head {P : Program} {b : Body} {v : ValueId} {payTy : TypeId}
    (info : SolStringStorageInfo P b v payTy) :
    walkState0? P .storage info.sty [.field 0, .field 0] = some (.storage, info.pf0.ty) := by
  have hntS : newtype? info.si = none := by simp [newtype?, info.hsSt, info.hsLane]
  have hntP : newtype? info.pi = none := by simp [newtype?, info.hpSt, info.hpLane]
  have hplS : placementLane info.sp0 = none := by
    simp [placementLane, info.hsp0Lane, info.hsp0Sh, info.hsp0Part]
  have hplP : placementLane info.pp0 = none := by
    simp [placementLane, info.hpp0Lane, info.hpp0Sh, info.hpp0Part]
  have hpinPay : pinnedSpace P payTy .storage = .storage :=
    pinnedSpace_storage (by rw [info.hpi]; exact .inr info.hpPin)
  have hpinPf : pinnedSpace P info.pf0.ty .storage = .storage :=
    pinnedSpace_storage (by
      cases h : P.types[info.pf0.ty]? with
      | none => trivial
      | some ti => have hp := info.hpf0Pin; rw [h] at hp; simp at hp; exact .inl hp)
  have hftS : (fieldTys info.si).bind (·[0]?) = some payTy := by
    simp [fieldTys, info.hsk, Array.getElem?_map, info.hsf0, info.hsf0Ty]
  have hftP : (fieldTys info.pi).bind (·[0]?) = some info.pf0.ty := by
    simp [fieldTys, info.hpk, Array.getElem?_map, info.hpf0]
  unfold walkState0?
  simp only [stateSpace, info.hsi, hntS, Option.isNone_none, ↓reduceIte, hftS, info.hsSt,
    Option.bind_some, info.hsp0, info.hsp0Slot, hplS, beq_self_eq_true, and_self, hpinPay]
  unfold walkState0?
  simp only [stateSpace, info.hpi, hntP, Option.isNone_none, ↓reduceIte, hftP, info.hpSt,
    Option.bind_some, info.hpp0, info.hpp0Slot, hplP, beq_self_eq_true, and_self, hpinPf]
  rfl

theorem SolStringStorageInfo.walkPlain_field0 {P : Program} {b : Body} {v : ValueId} {payTy : TypeId}
    (info : SolStringStorageInfo P b v payTy) {fr : Frame} {slot : Nat} {key : ValueId}
    (hslot : slot < 2 ^ 256) :
    (walkPlain P fr (.host .storage slot none) info.sty [.field 0, .entry key] :
      InterpM Env World (Ref × TypeId × List Step)) =
      pure (.host .storage slot none, payTy, [.entry key]) := by
  have hntS : newtype? info.si = none := by simp [newtype?, info.hsSt, info.hsLane]
  have hplS : placementLane info.sp0 = none := by
    simp [placementLane, info.hsp0Lane, info.hsp0Sh, info.hsp0Part]
  have hpinPay : pinnedSpace P payTy .storage = .storage :=
    pinnedSpace_storage (by rw [info.hpi]; exact .inr info.hpPin)
  have hstepTy : (stepTy P info.sty (.field 0) : InterpM Env World TypeId) = pure payTy := by
    simp [stepTy, typeInfo, info.hsi, info.hsk, info.hsf0, info.hsf0Ty, expectSome_some]
  have hsp0' : ∃ ps, info.sSt.fields = some ps ∧ ps[0]? = some info.sp0 := by
    cases h : info.sSt.fields with
    | none => have := info.hsp0; rw [h] at this; cases this
    | some ps => exact ⟨ps, rfl, by simpa [h] using info.hsp0⟩
  obtain ⟨ps, hps, hps0⟩ := hsp0'
  have hmod : (slot + 0) % wordMod = slot := by
    unfold wordMod; rw [Nat.add_zero]; exact Nat.mod_eq_of_lt hslot
  unfold walkPlain
  simp only [refStep, hstepTy, typeInfo, info.hsi, hntS, info.hsSt, Option.bind_some, hps, hps0,
    info.hsp0Slot, hplS, hmod, expectSome_some, pure_bind, pinRef, hpinPay]
  rfl

/-- Load `SolString` head slot (`capabilityTarget 0`, path `[.field 0, .field 0]`). -/
theorem steps_load_solStringHead {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {resV : ValueId}
    {pl : Fe.IR.Place} {md : ReadMode} {payTy : TypeId} {slot : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (info : SolStringStorageInfo P fr.body 0 payTy)
    (hat : AtStmt fr blk ⟨sid, .define resV (.load pl md)⟩)
    (hplB : pl.base = .capabilityTarget 0) (hplP : pl.path.toList = [.field 0, .field 0])
    (hplTy : isIntTy P pl.ty 256 false = true)
    (h0 : fr.env[0]? = some (some (.ref (.host .storage slot none))))
    (hresV : resV < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal resV (.int (slotWord I w.accounts (UInt256.ofNat slot)).toNat)).succ :: rest⟩ s w := by
  obtain ⟨ti, hti, htk⟩ := isIntTy_spec hplTy
  have hbase : (placeBase P fr pl : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host .storage slot none, info.sty, pl.path.toList, fr) := by
    simp [placeBase, hplB, hplP, Frame.value, h0, Frame.valueTy, info.hvi, selectAccess,
      typeInfo, info.hti, info.hck, info.pinRef_sty slot, expectSome_some, map_pure]
  have hwalk : walkState0? P .storage info.sty pl.path.toList = some (.storage, info.pf0.ty) := by
    rw [hplP]; exact info.walkState0_head
  have hst := steps_stateLoad P I (regionLen := regionLen) (creations := creations)
    (rest := rest) (s := s) (w := w) hat hbase hwalk hti htk hresV
  have hval : (Sem.IntTy.mk 256 false).ofPattern (stateVal I .storage w slot % 2 ^ 256) =
      ((slotWord I w.accounts (UInt256.ofNat slot)).toNat : Int) := by
    have hlt : (slotWord I w.accounts (UInt256.ofNat slot)).toNat < 2 ^ 256 :=
      (slotWord I w.accounts (UInt256.ofNat slot)).val.isLt
    simp only [Sem.IntTy.ofPattern, stateVal, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  rw [hval] at hst
  exact hst

/-- Store to `SolString` head slot (`capabilityTarget 0`, path `[.field 0, .field 0]`). -/
theorem steps_store_solStringHead {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat}
    {pl : Fe.IR.Place} {op : Fe.IR.Operand} {payTy : TypeId} {slot val : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (info : SolStringStorageInfo P fr.body 0 payTy)
    (hat : AtStmt fr blk ⟨sid, .store pl op⟩)
    (hplB : pl.base = .capabilityTarget 0) (hplP : pl.path.toList = [.field 0, .field 0])
    (hplTy : isIntTy P pl.ty 256 false = true)
    (h0 : fr.env[0]? = some (some (.ref (.host .storage slot none))))
    (hop : fr.env[op.value]? = some (some (.int val)))
    (hvalLt : val < 2 ^ 256) :
    (I.perm = true → Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨fr.succ :: rest⟩ s (stored I w slot val)) ∧
    (I.perm = false → ∃ m, Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s w ∧
      StepExits P (specHost regionLen creations) I m s w .static) := by
  obtain ⟨ti, hti, htk⟩ := isIntTy_spec hplTy
  have hbase : (placeBase P fr pl : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host .storage slot none, info.sty, pl.path.toList, fr) := by
    simp [placeBase, hplB, hplP, Frame.value, h0, Frame.valueTy, info.hvi, selectAccess,
      typeInfo, info.hti, info.hck, info.pinRef_sty slot, expectSome_some, map_pure]
  have hwalk : walkState0? P .storage info.sty pl.path.toList = some (.storage, info.pf0.ty) := by
    rw [hplP]; exact info.walkState0_head
  have hst := steps_stateStore P I (regionLen := regionLen) (creations := creations)
    (rest := rest) (s := s) (w := w) hat hbase hwalk hti htk hop
  have hpat : (Sem.IntTy.mk 256 false).pattern (val : Int) = val := by
    simp only [Sem.IntTy.pattern, ← Int.natCast_emod, Nat.mod_eq_of_lt hvalLt, Int.toNat_natCast]
  refine ⟨fun hp => ?_, hst.2⟩
  have h1 := hst.1 hp
  simpa [stateStored, hpat] using h1

/-- Common walk+locate step for `.capabilityTarget 0`, path `[.field 0, .entry keyV]`. -/
private theorem steps_solStringEntry_locate {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {entry0 : EntryLocate} {payTy : TypeId}
    {slot key locSlot : Nat} {keyV : ValueId} {then_ : Fe.Sem.Then}
    {rest : List Frame} {s s' : InterpState} {w : World}
    (info : SolStringStorageInfo P fr.body 0 payTy)
    (hblk : fr.body.blocks[fr.block]? = some blk)
    (hpend : fr.pending = none)
    (hent : fr.body.entries.find? (·.collection == payTy) = some entry0)
    (hsp : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (hslot : slot < 2 ^ 256)
    (hkey : fr.env[keyV]? = some (some (.int key)))
    (hlocBody : (bodyOf P entry0.locate).isSome = true)
    (hlocRet : ∀ rest', ReturnsTo P (specHost regionLen creations) I entry0.locate
      #[.ref (.host .storage slot none), .int slot, .int key] #[] rest' s w
      (.agg #[.int locSlot, .int 0]) s' w) :
    Steps P (specHost regionLen creations) I
      ⟨{ fr with work := [.walk (.host .storage slot none) info.sty [.field 0, .entry keyV] then_] } :: rest⟩ s w
      ⟨{ fr with work := [.walk (.host .storage locSlot none) entry0.entryTy [] then_] } :: rest⟩ s' w := by
  have hsWalk : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.walk (.host .storage slot none) info.sty [.field 0, .entry keyV] then_] } :: rest⟩ s w
      ⟨{ fr with work := [.call entry0.locate #[.ref (.host .storage slot none), .int slot, .int key],
                          .located entry0 .storage [] then_] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hblk, expectSome_some, pure_bind, stepWork,
      info.walkPlain_field0 (fr := { fr with work := _ }) hslot, hent, Frame.value, hkey,
      List.cons_append, List.nil_append,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
  obtain ⟨bLoc, hbLoc⟩ := Option.isSome_iff_exists.mp hlocBody
  obtain ⟨fnLoc, oLoc, pLoc, dLoc, rLoc, hfnLoc, hfkLoc⟩ := bodyOf_func_kind hbLoc
  let callerLoc : Frame := { fr with work := [.located entry0 .storage [] then_], pending := some ⟨.item, #[]⟩ }
  obtain ⟨frLoc0, sLoc0, wLoc0, frLocRet, hEntLoc, hStepsLoc, hRetLoc⟩ := hlocRet (callerLoc :: rest)
  have hsPush : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.call entry0.locate #[.ref (.host .storage slot none), .int slot, .int key],
                          .located entry0 .storage [] then_] } :: rest⟩ s w
      ⟨frLoc0 :: callerLoc :: rest⟩ sLoc0 wLoc0 := by
    unfold StepTo
    simp only [Sem.step, hblk, expectSome_some, pure_bind, stepWork, hfnLoc, hfkLoc,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
    unfold EnterOk at hEntLoc
    rw [hEntLoc]
    simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map]
    rfl
  have hpinE' : pinRef P entry0.entryTy (.host .storage locSlot none) = .host .storage locSlot none := by
    dsimp only [pinRef]
    rw [pinnedSpace_storage (by
      cases h : P.types[entry0.entryTy]? with
      | none => trivial
      | some ti => rw [h] at hpinE; simp at hpinE; exact .inl hpinE)]
  have hsDeliver : StepTo P (specHost regionLen creations) I
      ⟨frLocRet :: callerLoc :: rest⟩ s' w
      ⟨{ fr with work := [.walk (.host .storage locSlot none) entry0.entryTy [] then_] } :: rest⟩ s' w := by
    rcases hRetLoc with ⟨hwR, hsesR, hborR, hflR, blkR, retR, hblkR, hstR, htmR, hrvR⟩
    unfold StepTo
    simp only [Sem.step, hblkR, hstR, hwR, expectSome_some, pure_bind, execTerminator,
      hsesR, hborR, Array.isEmpty_empty, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, ExceptT.run_bind, hflR]
    cases retR with
    | none => simp [RetVal, unitValue] at hrvR
    | some rOp =>
      simp only [RetVal] at hrvR
      simp only [htmR, Frame.value, hrvR, pure_bind, callerLoc, deliver, hsp, hcod,
        Option.getD_some, Int.toNat_natCast, hpinE', List.cons_append, List.nil_append,
        StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
        hpend]
  exact .step hsWalk (.step hsPush (hStepsLoc.trans (.single hsDeliver)))

/-- Load a `SolString` payload entry (`capabilityTarget 0`, path `[.field 0, .entry keyV]`). -/
theorem steps_load_solStringEntry {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {resV keyV : ValueId}
    {pl : Fe.IR.Place} {md : ReadMode} {entry0 : EntryLocate} {payTy : TypeId}
    {slot key locSlot : Nat} {rest : List Frame} {s s' : InterpState} {w : World}
    (info : SolStringStorageInfo P fr.body 0 payTy)
    (hat : AtStmt fr blk ⟨sid, .define resV (.load pl md)⟩)
    (hpend : fr.pending = none)
    (hplB : pl.base = .capabilityTarget 0) (hplP : pl.path.toList = [.field 0, .entry keyV])
    (hplTy : isIntTy P pl.ty 256 false = true)
    (hent : fr.body.entries.find? (·.collection == payTy) = some entry0)
    (hsp : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (h0 : fr.env[0]? = some (some (.ref (.host .storage slot none))))
    (hslot : slot < 2 ^ 256)
    (hkey : fr.env[keyV]? = some (some (.int key)))
    (hlocBody : (bodyOf P entry0.locate).isSome = true)
    (hlocRet : ∀ rest', ReturnsTo P (specHost regionLen creations) I entry0.locate
      #[.ref (.host .storage slot none), .int slot, .int key] #[] rest' s w
      (.agg #[.int locSlot, .int 0]) s' w)
    (hresV : resV < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal resV (.int (slotWord I w.accounts (UInt256.ofNat locSlot)).toNat)).succ :: rest⟩ s' w := by
  obtain ⟨ti, hti, htk⟩ := isIntTy_spec hplTy
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.host .storage slot none) info.sty [.field 0, .entry keyV] (.load resV pl.ty)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, hplB, hplP, Frame.value, h0, Frame.valueTy,
      info.hvi, selectAccess, typeInfo, info.hti, info.hck, info.pinRef_sty slot, expectSome_some,
      map_pure, pure_bind, StateT.run_pure, ExceptT.run_pure,
      Fe.M.exec_pure]
  have hsLoc := steps_solStringEntry_locate (then_ := .load resV pl.ty) (rest := rest)
    info hat.block hpend hent hsp hcod hpinE hslot hkey hlocBody hlocRet
  have hsLoad : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.walk (.host .storage locSlot none) entry0.entryTy [] (.load resV pl.ty)] } :: rest⟩ s' w
      ⟨{ fr with work := [.define resV (.int (slotWord I w.accounts (UInt256.ofNat locSlot)).toNat)] } :: rest⟩ s' w := by
    have hlt : (slotWord I w.accounts (UInt256.ofNat locSlot)).toNat < 2 ^ 256 :=
      (slotWord I w.accounts (UInt256.ofNat locSlot)).val.isLt
    have hpat : (Sem.IntTy.mk 256 false).ofPattern ((slotWord I w.accounts (UInt256.ofNat locSlot)).toNat % 2 ^ 256) =
        ((slotWord I w.accounts (UInt256.ofNat locSlot)).toNat : Int) := by
      simp only [Sem.IntTy.ofPattern, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, loadRef]
    rw [loadState]
    simp only [typeInfo, hti, htk, expectSome_some, pure_bind, stateRead, specHost_sload]
    change some (Except.ok (Except.ok (Sum.inl ({ frames := { fr with work := [.define resV (.int ((Sem.IntTy.mk 256 false).ofPattern ((slotWord I w.accounts (UInt256.ofNat locSlot)).toNat % 2 ^ 256)))] } :: rest } : Machine), s'), w)) = _
    rw [hpat]
  have hsDef : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.define resV (.int (slotWord I w.accounts (UInt256.ofNat locSlot)).toNat)] } :: rest⟩ s' w
      ⟨(fr.setVal resV (.int (slotWord I w.accounts (UInt256.ofNat locSlot)).toNat)).succ :: rest⟩ s' w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      define_eq (fr := { fr with work := _ }) (by simpa using hresV),
      next_eq (fr := ({ fr with work := _ }).setVal resV _) hat.flags hat.block hat.stmt,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
    simp [Frame.setVal, Frame.succ]
  exact .step hs1 (hsLoc.trans (.step hsLoad (.single hsDef)))

/-- Store a `SolString` payload entry (`capabilityTarget 0`, path `[.field 0, .entry keyV]`)
    when `I.perm = true`. -/
theorem steps_store_solStringEntry {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {keyV : ValueId}
    {pl : Fe.IR.Place} {op : Fe.IR.Operand} {entry0 : EntryLocate} {payTy : TypeId}
    {slot key locSlot val : Nat} {rest : List Frame} {s s' : InterpState} {w : World}
    (info : SolStringStorageInfo P fr.body 0 payTy)
    (hat : AtStmt fr blk ⟨sid, .store pl op⟩)
    (hpend : fr.pending = none)
    (hplB : pl.base = .capabilityTarget 0) (hplP : pl.path.toList = [.field 0, .entry keyV])
    (hplTy : isIntTy P pl.ty 256 false = true)
    (hent : fr.body.entries.find? (·.collection == payTy) = some entry0)
    (hsp : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (h0 : fr.env[0]? = some (some (.ref (.host .storage slot none))))
    (hslot : slot < 2 ^ 256)
    (hkey : fr.env[keyV]? = some (some (.int key)))
    (hop : fr.env[op.value]? = some (some (.int val)))
    (hvalLt : val < 2 ^ 256)
    (hperm : I.perm = true)
    (hlocBody : (bodyOf P entry0.locate).isSome = true)
    (hlocRet : ∀ rest', ReturnsTo P (specHost regionLen creations) I entry0.locate
      #[.ref (.host .storage slot none), .int slot, .int key] #[] rest' s w
      (.agg #[.int locSlot, .int 0]) s' w) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨fr.succ :: rest⟩ s' (stored I w locSlot val) := by
  obtain ⟨ti, hti, htk⟩ := isIntTy_spec hplTy
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.host .storage slot none) info.sty [.field 0, .entry keyV] (.store pl.ty (.int val))] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, hplB, hplP, Frame.value, h0, hop,
      Frame.valueTy, info.hvi, selectAccess, typeInfo, info.hti, info.hck, info.pinRef_sty slot,
      expectSome_some, map_pure, pure_bind, 
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  have hsLoc := steps_solStringEntry_locate (then_ := .store pl.ty (.int val)) (rest := rest)
    info hat.block hpend hent hsp hcod hpinE hslot hkey hlocBody hlocRet
  have hpat : (Sem.IntTy.mk 256 false).pattern (val : Int) = val := by
    simp only [Sem.IntTy.pattern]
    have h1 : (val : Int) % (2 ^ 256 : Nat) = ((val % 2 ^ 256 : Nat) : Int) := (Int.natCast_emod _ _).symm
    rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt hvalLt]
  have hsStore : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.walk (.host .storage locSlot none) entry0.entryTy [] (.store pl.ty (.int val))] } :: rest⟩ s' w
      ⟨{ fr with work := [.finish] } :: rest⟩ s' (stored I w locSlot val) := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, storeRef]
    rw [storeState]
    simp only [typeInfo, hti, htk, hpat, expectSome_some, pure_bind, stateWrite, specHost_sstore, Fe.EVM.sstore]
    simp [hperm, stored]
    rfl
  have hsFin : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.finish] } :: rest⟩ s' (stored I w locSlot val)
      ⟨fr.succ :: rest⟩ s' (stored I w locSlot val) := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      next_eq (fr := { fr with work := [.finish] }) hat.flags hat.block hat.stmt,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
    simp [Frame.succ]
  exact .step hs1 (hsLoc.trans (.step hsStore (.single hsFin)))

/-! ## Section 3a: `boundedMaxU256N`, `keccakWords1`, `arrayDataSlot`, `wrappingAdd`, `payloadLocate` -/

theorem boundedMaxU256N_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gN : FuncId} {s : InterpState} {w : World} {rest : List Frame}
    (hok : boundedMaxU256NOk P gN = true) :
    ReturnsTo P (specHost regionLen creations) I gN #[] #[] rest s w (.int (2 ^ 256 - 1)) s w := by
  unfold boundedMaxU256NOk at hok
  cases hbn : bodyOf P gN with | none => simp [hbn] at hok | some b =>
  rw [hbn] at hok; dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hblk⟩ := hok
  cases hnb0 : b.blocks[0]? with | none => simp [hnb0] at hblk | some nb0 =>
  rw [hnb0] at hblk; dsimp only at hblk
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
  obtain ⟨_, hst⟩ := hblk
  split at hst; swap; · cases hst
  rename_i sid0 v0 c0 r0 hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
  obtain ⟨⟨⟨hv0Lt, _⟩, hc0⟩, hr0⟩ := hst
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hEnt := enterSimpleBody0 (host := specHost regionLen creations) (I := I) (s := s) (w := w) hbn hsb
  let fr0 := frame0 gN b #[] s.cells.size
  have hSt0 : nb0.statements[0]? = some ⟨sid0, .define v0 (.const c0)⟩ := by rw [← Array.getElem?_toList, hss0]; rfl
  have hStEnd : nb0.statements[1]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  have hS0 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0, rfl⟩
    (by decide : 2 ^ 256 - 1 < 2 ^ 256) (sconstInt?_to_is hc0) (by simp [fr0, frame0, hv0Lt])
  refine ⟨fr0, s, w, (fr0.setVal v0 (.int (2 ^ 256 - 1))).succ, hEnt, .single hS0,
    atReturn_some_ds (blk := nb0) (rr := r0) (hnf) (by simp [fr0, frame0, hbEnt, hnb0])
      (hStEnd) htm0 rfl (rfl) (rfl)
      (by rw [hr0]; simp [fr0, frame0, Frame.setVal, hv0Lt])⟩

theorem keccakWords1_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    {slot c0 : Nat}
    (hok : keccakWords1Ok P S.module gU gN = true)
    (hslot : slot < 2 ^ 256)
    (hc0 : s.cells[c0]? = some (some (.agg #[.int slot])))
    (hrun : ExecFunc S I gU [.agg [.int 256 slot]] st o) :
    let h := fromByteArrayBigEndian (KEC (Fe.Sem.natBytes slot 32)) % 2 ^ 256
    o = .ret [.int 256 h] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c0 [])] #[] rest s w (.int h) s w := by
  intro h
  unfold keccakWords1Ok at hok
  split at hok; swap; · cases hok
  rename_i v0 b1 b hus hbn
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vW a0 vH aW rH nb0 hb1B hb1T hnb0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨⟨ha0, haW⟩, hrH⟩, _⟩, hnb0Ok⟩ := hrest
  subst a0 aW rH
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 vRes cs0 biN args effs rr hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnb0Ok
  obtain ⟨⟨⟨hvResLt, hbiOk⟩, hca⟩, hrr⟩ := hnb0Ok
  cases hfn : P.funcs[biN]? with | none => simp [hfn] at hbiOk | some fn =>
  rw [hfn] at hbiOk; dsimp only at hbiOk
  cases hfk : fn.kind with | intrinsic ik ps res tyArgs => _ | _ => simp [hfk] at hbiOk
  rw [hfk] at hbiOk
  cases ik with | builtin bi => _ | _ => simp at hbiOk
  cases bi with | IntrinsicKeccakWords => _ | _ => simp at hbiOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hbiOk
  obtain ⟨⟨hpsSz, hpsV⟩, hresInt⟩ := hbiOk
  -- U side
  obtain ⟨fU, env0, _, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 : env0 = ({} : HEnv).insert v0 (.agg [.int 256 slot]) := by
    simp [bindVals] at hbind; obtain ⟨_, h1⟩ := hbind; cases h1; rfl
  subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨env1, hbv1, hbm2⟩ := hbody_step_ok_ds (vals := [.int 256 slot]) (st1 := st) hbm1 (by
    simp [stepInst, evalOp])
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hkU := (StRel.keccakWord_stepInst (c := S.ctx) (I := I)
    (env := (({} : HEnv).insert v0 (.agg [.int 256 slot])).insert vW (.int 256 slot))
    (st := st) (op := .var vW) (slot := slot) (regionLen := regionLen) (creations := creations) (w := w)
    hslot (by simp [evalOp])).1
  obtain ⟨env2, hbv2, hbm3⟩ := hbody_step_ok_ds hbm2 hkU
  have henv2 := bindVals_one_eq hbv2; subst henv2
  have hbo1 := hbody_nil_eq hbm3; subst hbo1
  have hoRet : o = .ret [.int 256 h] st :=
    hblocks_ret_vals_ds hb1T (by simp [evalOp, h]) hres1
  -- N side
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv0Lt : 0 < b.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody1 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .ref (.cell c0 [])) hbn hsb (fun i _ hi => by simp at hi; subst hi; exact ⟨.cell c0 [], rfl⟩)
  let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c0 []))
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell c0 []))) := by
    simp [fr0, Frame.setVal, frame0, hv0Lt]
  obtain ⟨he0, hma0⟩ := mapM_args_1_ds (fr := fr0) hca hfr0_0
  subst he0
  have hps0 : ∃ p0, ps = #[p0] := by
    cases h : ps.toList with
    | nil => simp [← Array.length_toList, h] at hpsSz
    | cons p0 tl =>
      cases tl with
      | cons _ _ => simp [← Array.length_toList, h] at hpsSz
      | nil => exact ⟨p0, by have := congrArg List.toArray h; simpa using this⟩
  obtain ⟨p0, rfl⟩ := hps0
  have hpsV : isViewTy P p0 = true := by simpa using hpsV
  have hpsV' : ∃ tiP targetP, P.types[p0]? = some tiP ∧ tiP.kind = .capability .view targetP := by
    unfold isViewTy at hpsV
    cases ht : P.types[p0]? with | none => simp [ht] at hpsV | some tiP =>
    rw [ht] at hpsV; cases hk : tiP.kind with
    | capability ck tgt =>
      cases ck with | view => exact ⟨tiP, tgt, rfl, hk⟩ | _ => simp [hk] at hpsV
    | _ => simp [hk] at hpsV
  obtain ⟨tiP, targetP, htiP, htkP⟩ := hpsV'
  have hscal : ((scalarArgs P (specHost regionLen creations) false #[p0] #[.ref (.cell c0 [])]).run s).run =
      pure (.ok ((#[targetP], #[.agg #[.int slot]]), s)) := by
    simp only [scalarArgs, Array.mapM_eq_mapM_toList, Array.toList_zip, 
      List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil,
      typeInfo, htiP, htkP, expectSome_some, Bool.false_eq_true, ↓reduceIte, loadRef,
      StateT.run_bind, StateT.run_map, 
      readCell_run (path := []) (x := .agg #[.int slot]) (y := .agg #[.int slot]) hc0 rfl,
      pure_bind, map_pure, StateT.run_pure, ExceptT.run_pure]
    have hmap1 : Array.map (fun x : TypeId × Value => x.1) #[(targetP, Value.agg #[Value.int slot])] = #[targetP] := by
      rw [← Array.toList_inj]; simp
    have hmap2 : Array.map (fun x : TypeId × Value => x.2) #[(targetP, Value.agg #[Value.int slot])] = #[Value.agg #[Value.int slot]] := by
      rw [← Array.toList_inj]; simp
    rw [hmap1, hmap2]
  have hSt0 : nb0.statements[0]? = some ⟨sid0, .define vRes (.call cs0 biN args #[])⟩ := by
    rw [← Array.getElem?_toList, hss0]; rfl
  have hStEnd : nb0.statements[1]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  have hat0 : AtStmt fr0 nb0 ⟨sid0, .define vRes (.call cs0 biN args #[])⟩ :=
    ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0, rfl⟩
  have hslotMod : ((slot : Int) % (wordMod : Int)).toNat = slot := by
    unfold wordMod
    have h1 : (slot : Int) % (2 ^ 256 : Nat) = ((slot % 2 ^ 256 : Nat) : Int) := (Int.natCast_emod _ _).symm
    rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt hslot]
  have hofW : (ofWord P (P.types.size + 1) res (fromByteArrayBigEndian (KEC (Fe.Sem.natBytes slot 32))) :
      InterpM Env World Value) = pure (.int h) := by
    obtain ⟨tiR, htiR, htkR⟩ := isIntTy_spec hresInt
    unfold ofWord
    simp only [typeInfo, htiR, htkR, expectSome_some, pure_bind, Sem.IntTy.ofPattern,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, h]
  have hfold : (Array.foldlM (m := InterpM Env World) (init := ByteArray.empty)
      (fun bytes w => match w with
        | .int n => pure (bytes ++ Fe.Sem.natBytes (n % (wordMod : Int)).toNat 32)
        | _ => malformed "keccak of a word that is no integer")
      #[Value.int slot]) = pure (Fe.Sem.natBytes slot 32) := by
    rw [← Array.foldlM_toList]
    simp [hslotMod, ByteArray.empty_append]
  have hkeccakExec : ((intrinsic P (specHost regionLen creations) (.builtin .IntrinsicKeccakWords) #[p0] res tyArgs
      #[.ref (.cell c0 [])]).run s).run.exec I w = some (.ok (.ok (.int h, s), w)) := by
    have hlift : ((liftHost ((specHost regionLen creations).keccak256 (Fe.Sem.natBytes slot 32)) :
        InterpM Env World Nat).run s).run.exec I w =
        some (.ok (.ok (fromByteArrayBigEndian (KEC (Fe.Sem.natBytes slot 32)), s), w)) := rfl
    have hor : (#[targetP][0]? <|> some res) = some targetP := rfl
    have harg0 : (#[Value.agg #[Value.int slot]] : Array Value)[0]? = some (.agg #[.int slot]) := rfl
    unfold intrinsic
    simp only [Array.size_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hscal]
    simp only [hor, harg0, expectSome_some, pure_bind, ← Array.foldlM_toList,
      List.foldlM_cons, List.foldlM_nil, hslotMod, ByteArray.empty_append,
      StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hlift, hofW,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
      ⟨(fr0.setVal vRes (.int h)).succ :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat0]
    have hdef : (fr0.define vRes (.int h) : InterpM Env World Frame) = pure (fr0.setVal vRes (.int h)) :=
      define_eq (fr := fr0) (by simp [fr0, frame0, hvResLt])
    have hnxt : ((fr0.setVal vRes (.int h)).next : InterpM Env World Frame) = pure (fr0.setVal vRes (.int h)).succ :=
      next_eq (fr := fr0.setVal vRes (.int h)) hat0.flags hat0.block hat0.stmt
    simp only [execStatement, statementWork, hfn, hfk, expectSome_some, pure_bind, hma0,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
      StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      hscal, hkeccakExec, hdef, hnxt,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map]
  refine ⟨hoRet, fr0, s, w, (fr0.setVal vRes (.int h)).succ, hEnt, .single hs1,
    atReturn_some_ds (blk := nb0) (rr := rr) (hnf) (by simp [fr0, frame0, hbEnt, hnb0])
      (hStEnd) htm0 rfl (rfl) (rfl)
      (by rw [hrr]; simp [fr0, frame0, Frame.setVal, hvResLt])⟩

theorem arrayDataSlot_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World} {rest : List Frame}
    {slot : Nat}
    (hok : arrayDataSlotOk P S.module gU gN = true)
    (hslot : slot < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 slot] st o) :
    let h := fromByteArrayBigEndian (KEC (Fe.Sem.natBytes slot 32)) % 2 ^ 256
    o = .ret [.int 256 h] st ∧
    ∃ s', CellsKeep s.cells.size s s' G G ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.int slot] #[] rest s w (.int h) s' w := by
  intro h
  unfold arrayDataSlotOk at hok
  split at hok; swap; · cases hok
  rename_i v0 b1 b hus hbn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hbEnt, hbPC, _, hbRootsSz, hbInSz, hbNoFl, hbValsGe, hInR, hRest⟩ := hok
  cases hInL : b.inputs.toList with | nil => simp [hInL] at hInR | cons i0 itl =>
  cases itl with | cons _ _ => simp [hInL] at hInR | nil =>
  cases hRL : b.roots.toList with | nil => simp [hInL, hRL] at hInR | cons r0 rtl =>
  cases rtl with | cons _ _ => simp [hInL, hRL] at hInR | nil =>
  cases hvi0 : b.values[0]? with | none => simp [hInL, hRL, hvi0] at hInR | some vi0 =>
  rw [hInL, hRL, hvi0] at hInR; dsimp only at hInR
  simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hInR
  obtain ⟨hi0, ht0, hr0, htyR0, hty0, hnc0, _⟩ := hInR
  split at hRest; swap; · cases hRest
  rename_i vArr a0 vH kwU aArr rH nb0 hb1B hb1T hnb0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hRest
  obtain ⟨ha0, haArr, hrH, _, hnb0Ok⟩ := hRest
  subst a0 aArr rH
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 v1 f0 sid1 vArrN arrTy flds sid2 plS sv sid3 vView plV sid4 vRes csKw kwN aKw eKw rr hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb0Ok
  obtain ⟨hv1Lt, hvArrLt, hvViewLt, hvResLt, hf0V, hfldsV, hplSB, hplSP, hsvV, hplVB, hplVP, haKw, hrr, hkwOk⟩ := hnb0Ok
  -- U side
  obtain ⟨fU, env0, _, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 : env0 = ({} : HEnv).insert v0 (.int 256 slot) := by
    simp [bindVals] at hbind; obtain ⟨_, h1⟩ := hbind; cases h1; rfl
  subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨env1, hbv1, hbm2⟩ := hbody_step_ok_ds (vals := [.agg [.int 256 slot]]) (st1 := st) hbm1 (by
    simp [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, 
      Fe.Sonatina.H.HSection.ctx, Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, 
      Fe.Sonatina.Ty.fieldTys, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.H.Val.fitsIn,
      Fe.Sonatina.H.widths, List.replicate]; simpa using hslot)
  have henv1 := bindVals_one_eq hbv1; subst henv1
  obtain ⟨oKw, hcKw, hbm3⟩ := hbody_call_out_ds (vs := [.agg [.int 256 slot]]) hbm2 (by simp [evalOp])
  let hs0 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push r0.ty }
  let hs1 : InterpState := { s with cells := s.cells.push (some (.agg #[.int slot])), tys := s.tys.push r0.ty }
  have hs1At : hs1.cells[s.cells.size]? = some (some (.agg #[.int slot])) := by simp [hs1]
  have ⟨hoKw, hKwN⟩ := keccakWords1_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := hs1) (w := w) (rest := []) hkwOk hslot hs1At hcKw
  subst hoKw
  obtain ⟨env2, hbv2, hbm4⟩ := hbm3
  have henv2 := bindVals_one_eq hbv2; subst henv2
  have hbo1 := hbody_nil_eq hbm4; subst hbo1
  have hoRet : o = .ret [.int 256 h] st :=
    hblocks_ret_vals_ds hb1T (by simp [evalOp, h]) hres1
  have hnf : NoFlags b := simpleNoFlags_noFlags hbNoFl
  have hflE : (b.drops.map (·.flags)).getD #[] = #[] := simpleNoFlags_flags_empty hbNoFl
  have hInArr : b.inputs = #[i0] := by have := congrArg List.toArray hInL; simpa using this
  have hRArr : b.roots = #[r0] := by have := congrArg List.toArray hRL; simpa using this
  have hrtK : (∃ nm, r0.kind = .localSlot nm) ∨ (∃ pm, r0.kind = .paramPlace pm) := by
    unfold isRootSlot at hr0; cases hk : r0.kind <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | (rw [hk] at hr0; cases hr0)
  have hmat0 : (materialize P vi0.ty (.int slot) : InterpM Env World Value) = pure (.int slot) := by
    obtain ⟨ti0, hti0⟩ := Option.isSome_iff_exists.mp hty0
    unfold materialize; simp only [typeInfo, hti0, expectSome_some, pure_bind]
    unfold capTy at hnc0; rw [hti0] at hnc0
    cases hk : ti0.kind <;> simp [hk] at hnc0 ⊢
  have hEnt0 : EnterOk P (specHost regionLen creations) I gN #[.int slot] #[] s w
      ((frame0 gN b #[] s.cells.size).setVal 0 (.int slot)) hs0 w := by
    obtain ⟨fn, oFn, pFn, dFn, rFn, hfn, hfk⟩ := bodyOf_func_kind hbn
    have hi0k : ∃ sp0, i0.input = .param 0 sp0 false := by
      cases hk : i0.input with
      | effect _ => rw [hk] at hi0; cases hi0
      | param k sp sc =>
        rw [hk] at hi0
        cases k with | succ _ => cases hi0 | zero => cases sc with | true => cases hi0 | false => exact ⟨sp, rfl⟩
    obtain ⟨sp0, hi0k⟩ := hi0k
    have hflS := applyFlags_eq (ρ := Env) (σ := World) (fr := frame0 gN b #[] s.cells.size) hnf (.blockStart b.entry)
    have hroots0 : (rootsFrom #[] s.cells.size b.roots.toList).toArray = #[some (Ref.cell s.cells.size [])] := by
      rcases hrtK with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [rootsFrom, rootRefAt, hRArr, h]
    have hfr0Eq : Frame.mk gN b b.entry 0 (Array.replicate b.values.size none) #[some (.cell s.cells.size [])] #[] none #[] []
        ((b.drops.map (·.flags)).getD #[]) = frame0 gN b #[] s.cells.size := by
      unfold frame0; rw [hroots0, hflE]
    have hdef0 : ((frame0 gN b #[] s.cells.size).define 0 (.int slot) : InterpM Env World Frame) =
        pure ((frame0 gN b #[] s.cells.size).setVal 0 (.int slot)) :=
      define_eq (fr := frame0 gN b #[] s.cells.size) (by show 0 < (Array.replicate b.values.size none).size; rw [Array.size_replicate]; omega)
    have hnewCell : ((newCell r0.ty none : InterpM Env World Nat).run s).run = pure (.ok (s.cells.size, hs0)) := by
      rfl
    have ht0Eq : i0.target = .value 0 := by
      cases ht : i0.target with
      | value v =>
        rw [ht] at ht0; have hv : v = 0 := beq_iff_eq.mp ht0; subst hv; rfl
      | root _ => rw [ht] at ht0; cases ht0
    have hbd0 : (frame0 gN b #[] s.cells.size).body = b := rfl
    unfold EnterOk enter
    simp only [hfn, hfk, hbPC, Array.size_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      expectSome_some, pure_bind, hRArr, Array.mapM_eq_mapM_toList, List.toList_toArray,
      List.mapM_cons, List.mapM_nil]
    rcases hrtK with ⟨_, hrt⟩ | ⟨_, hrt⟩ <;>
    · simp only [hrt, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
        StateT.run_map, ExceptT.run_map, Fe.M.exec_map, hnewCell,
        StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map,
        hfr0Eq, hflS, hInArr, ← Array.foldlM_toList, 
        List.foldlM_cons, List.foldlM_nil, hi0k, ht0Eq, Frame.valueTy, hbd0, hvi0, hmat0, hdef0,
        show (#[Value.int slot] : Array Value)[0]? = some (.int slot) from rfl, expectSome_some, pure_bind,
        StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int slot)
  have hfr0_0 : fr0.env[0]? = some (some (.int slot)) := by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]
  have hfr0_r0 : fr0.roots[0]? = some (some (.cell s.cells.size [])) := by
    rcases hrtK with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [fr0, Frame.setVal, frame0, rootsFrom, rootRefAt, hRArr, h]
  have hStN : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define v1 (.forward f0)⟩,
        ⟨sid1, .define vArrN (.aggregateMake arrTy flds)⟩,
        ⟨sid2, .store plS sv⟩,
        ⟨sid3, .define vView (.makeView plV .read)⟩,
        ⟨sid4, .define vRes (.call csKw kwN aKw eKw)⟩][k]? = some st_k) → nb0.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  have hS0 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ hs0 w
      ⟨(fr0.setVal v1 (.int slot)).succ :: rest⟩ hs0 w :=
    step_define_forward
      ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hStN 0 _ rfl, rfl⟩
      (by rw [hf0V]; exact hfr0_0) (by simp [fr0, frame0, hv1Lt])
  let fr1 := (fr0.setVal v1 (.int slot)).succ
  have hfldsEq : ∃ o0, flds = #[o0] ∧ o0.value = v1 := by
    unfold argVals at hfldsV
    cases h : flds.toList with
    | nil => simp [h] at hfldsV
    | cons o0 tl =>
      cases tl with
      | cons _ _ => simp [h] at hfldsV
      | nil =>
        simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfldsV
        exact ⟨o0, by have := congrArg List.toArray h; simpa using this, hfldsV⟩
  obtain ⟨o0, hfldsArr, ho0V⟩ := hfldsEq
  have hS1 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ hs0 w
      ⟨(fr1.setVal vArrN (.agg #[.int slot])).succ :: rest⟩ hs0 w :=
    step_define_aggMake
      ⟨hnf, by simp [fr1, fr0, frame0, hbEnt, hnb0], hStN 1 _ rfl, rfl⟩
      (by rw [hfldsArr, Array.mapM_eq_mapM_toList]; simp [Frame.value, ho0V, fr1, fr0, Frame.setVal, frame0, hv1Lt])
      (by simp [fr1, fr0, frame0, hvArrLt])
  let fr2 := (fr1.setVal vArrN (.agg #[.int slot])).succ
  have hsetR : ∀ (fr : Frame) (u : ValueId) (val : Value),
      fr.body = b → fr.roots[0]? = some (some (.cell s.cells.size [])) →
      (fr.setVal u val).roots[0]? = some (some (.cell s.cells.size [])) := by
    intro fr u val hbd hrr0
    have hrt0 : fr.body.roots[0]? = some r0 := by rw [hbd, hRArr]; rfl
    have hz : (fr.roots.zip fr.body.roots)[0]? = some (some (.cell s.cells.size []), r0) :=
      Array.getElem?_zip_eq_some.mpr ⟨hrr0, hrt0⟩
    rcases hrtK with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [Frame.setVal, Array.getElem?_map, hz, h]
  have hfr2_r0 : fr2.roots[0]? = some (some (.cell s.cells.size [])) :=
    hsetR fr1 vArrN (.agg #[.int slot]) rfl (hsetR fr0 v1 (.int slot) rfl hfr0_r0)
  have hhs1Eq : { hs0 with cells := hs0.cells.set! s.cells.size (some (.agg #[.int slot])) } = hs1 := by
    simp only [hs0, hs1]; congr 1
    rw [← Array.toList_inj]
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, Array.toList_push]
    simp
  have hS2 : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ hs0 w ⟨fr2.succ :: rest⟩ hs1 w := by
    rw [← hhs1Eq]
    obtain ⟨pb, pth, pty⟩ := plS; simp only at hplSB hplSP
    have hpb : pb = .root 0 := by
      cases pb with
      | root k => have hk : k = 0 := beq_iff_eq.mp hplSB; subst hk; rfl
      | _ => cases hplSB
    subst hpb hplSP
    exact steps_store_rootK_ds (rt := r0)
      ⟨hnf, by simp [fr2, fr1, fr0, frame0, hbEnt, hnb0], hStN 2 _ rfl, rfl⟩
      (by simp [fr2, fr1, fr0, frame0, hRArr]) hfr2_r0
      (by rw [hsvV]; exact succ_setVal_env_self (fr := fr1) (by simp [fr1, fr0, frame0, hvArrLt]))
      (by simp [hs0])
  let fr3 := fr2.succ
  have hS3 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ hs1 w
      ⟨(fr3.setVal vView (.ref (.cell s.cells.size []))).succ :: rest⟩ hs1 w := by
    obtain ⟨pb, pth, pty⟩ := plV; simp only at hplVB hplVP
    have hpb : pb = .root 0 := by
      cases pb with
      | root k => have hk : k = 0 := beq_iff_eq.mp hplVB; subst hk; rfl
      | _ => cases hplVB
    subst hpb hplVP
    exact steps_makeView_rootK (rt := r0)
      ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0], hStN 3 _ rfl, rfl⟩
      (by simp [fr3, fr2, fr1, fr0, frame0, hRArr]) hfr2_r0
      (by simp [fr3, fr2, fr1, fr0, frame0, hvViewLt])
  let fr4 := (fr3.setVal vView (.ref (.cell s.cells.size []))).succ
  have hkwB : (bodyOf P kwN).isSome = true := by
    unfold keccakWords1Ok at hkwOk; split at hkwOk
    · rename_i hbnKw; simp [hbnKw]
    · cases hkwOk
  obtain ⟨heKw, hmaKw⟩ := mapM_args_1_ds (fr := fr4) haKw
    (succ_setVal_env_self (fr := fr3) (by simp [fr3, fr2, fr1, fr0, frame0, hvViewLt]))
  subst heKw
  have hKwN' := fun r' => (keccakWords1_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := hs1) (w := w) (rest := r') hkwOk hslot hs1At hcKw).2
  have hS4 : Steps P (specHost regionLen creations) I ⟨fr4 :: rest⟩ hs1 w
      ⟨(fr4.setVal vRes (.int h)).succ :: rest⟩ hs1 w :=
    steps_call_body_define
      ⟨hnf, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0], hStN 4 _ rfl, rfl⟩
      hmaKw hkwB (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hvResLt]) rfl (hKwN' _)
  have hStEnd : nb0.statements[5]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  refine ⟨hoRet, hs1, cellsKeep_push s (Nat.le_refl _) G _ _,
    fr0, hs0, w, (fr4.setVal vRes (.int h)).succ, hEnt0,
    .step hS0 (.step hS1 (hS2.trans (hS3.trans hS4))),
    atReturn_some_ds (blk := nb0) (rr := rr) (hnf) (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0])
      (hStEnd) htm0 rfl (rfl) (rfl)
      (by rw [hrr]; exact succ_setVal_env_self (fr := fr4) (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hvResLt]))⟩

private theorem bind_congr_ds {m : Type → Type} [Monad m] {α β : Type} {a a' : m α} {f f' : α → m β}
    (ha : a = a') (hf : ∀ x, f x = f' x) : (a >>= f) = (a' >>= f') := by
  subst ha; congr; funext x; exact hf x

theorem scalarArgs_single_nonref {P : Program} {host : Fe.Host.Host Env World} {keepViews : Bool}
    {p0 : TypeId} {v0 : Value} (hp0 : P.types[p0]?.isSome = true) (hv0 : ∀ r, v0 ≠ .ref r) :
    (scalarArgs P host keepViews #[p0] #[v0] : InterpM Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P p0], #[v0]) := by
  obtain ⟨ti0, hti0⟩ := Option.isSome_iff_exists.mp hp0
  unfold scalarArgs
  rw [Array.mapM_eq_mapM_toList]
  simp only [Array.toList_zip, List.zip_cons_cons, List.zip_nil_left,
    List.mapM_cons, List.mapM_nil, typeInfo, hti0, expectSome_some, pure_bind]
  have h1 : (do
      match ti0.kind, v0 with
      | .capability _ target, .ref r =>
        if keepViews then pure (target, v0) else pure (target, ← loadRef P host r target)
      | .capability _ target, arg => pure (target, arg)
      | _, arg => pure (p0, arg) : InterpM Env World (TypeId × Value)) =
      pure (unwrapViewTy P p0, v0) := by
    simp only [unwrapViewTy, hti0]
    cases v0 with | ref r => exact absurd rfl (hv0 r) | _ => cases ti0.kind <;> rfl
  have hstep : (do
      let a ← (do
        match ti0.kind, v0 with
        | .capability _ target, .ref r =>
          if keepViews then pure (target, v0) else pure (target, ← loadRef P host r target)
        | .capability _ target, arg => pure (target, arg)
        | _, arg => pure (p0, arg) : InterpM Env World (TypeId × Value))
      pure [a]) = pure [(unwrapViewTy P p0, v0)] := by
    rw [bind_congr_ds h1 (fun _ => rfl), pure_bind]
  have hmap1 : Array.map (fun x : TypeId × Value => x.1) #[(unwrapViewTy P p0, v0)] =
      #[unwrapViewTy P p0] := by rw [← Array.toList_inj]; simp
  have hmap2 : Array.map (fun x : TypeId × Value => x.2) #[(unwrapViewTy P p0, v0)] =
      #[v0] := by rw [← Array.toList_inj]; simp
  trans (((List.toArray <$> (pure [(unwrapViewTy P p0, v0)] : InterpM Env World _)) >>=
      fun typed => pure (typed.map Prod.fst, typed.map Prod.snd)) : InterpM Env World (Array TypeId × Array Value))
  · exact bind_congr_ds (congrArg (List.toArray <$> ·) hstep) (fun _ => rfl)
  · simp only [map_pure, pure_bind]
    congr 1; exact Prod.ext hmap1 hmap2

theorem scalarArgs_pair_nonref {P : Program} {host : Fe.Host.Host Env World} {keepViews : Bool}
    {p0 p1 : TypeId} {v0 v1 : Value}
    (hp0 : P.types[p0]?.isSome = true) (hp1 : P.types[p1]?.isSome = true)
    (hv0 : ∀ r, v0 ≠ .ref r) (hv1 : ∀ r, v1 ≠ .ref r) :
    (scalarArgs P host keepViews #[p0, p1] #[v0, v1] : InterpM Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P p0, unwrapViewTy P p1], #[v0, v1]) := by
  obtain ⟨ti0, hti0⟩ := Option.isSome_iff_exists.mp hp0
  obtain ⟨ti1, hti1⟩ := Option.isSome_iff_exists.mp hp1
  unfold scalarArgs
  rw [Array.mapM_eq_mapM_toList]
  simp only [Array.toList_zip, List.zip_cons_cons, List.zip_nil_left,
    List.mapM_cons, List.mapM_nil, typeInfo, hti0, hti1, expectSome_some, pure_bind]
  have h1 : (do
      match ti0.kind, v0 with
      | .capability _ target, .ref r =>
        if keepViews then pure (target, v0) else pure (target, ← loadRef P host r target)
      | .capability _ target, arg => pure (target, arg)
      | _, arg => pure (p0, arg) : InterpM Env World (TypeId × Value)) =
      pure (unwrapViewTy P p0, v0) := by
    simp only [unwrapViewTy, hti0]
    cases v0 with | ref r => exact absurd rfl (hv0 r) | _ => cases ti0.kind <;> rfl
  have h2 : (do
      match ti1.kind, v1 with
      | .capability _ target, .ref r =>
        if keepViews then pure (target, v1) else pure (target, ← loadRef P host r target)
      | .capability _ target, arg => pure (target, arg)
      | _, arg => pure (p1, arg) : InterpM Env World (TypeId × Value)) =
      pure (unwrapViewTy P p1, v1) := by
    simp only [unwrapViewTy, hti1]
    cases v1 with | ref r => exact absurd rfl (hv1 r) | _ => cases ti1.kind <;> rfl
  have hstep : (do
      let a ← (do
        match ti0.kind, v0 with
        | .capability _ target, .ref r =>
          if keepViews then pure (target, v0) else pure (target, ← loadRef P host r target)
        | .capability _ target, arg => pure (target, arg)
        | _, arg => pure (p0, arg) : InterpM Env World (TypeId × Value))
      let tl ← (do
        let b ← (do
          match ti1.kind, v1 with
          | .capability _ target, .ref r =>
            if keepViews then pure (target, v1) else pure (target, ← loadRef P host r target)
          | .capability _ target, arg => pure (target, arg)
          | _, arg => pure (p1, arg) : InterpM Env World (TypeId × Value))
        pure [b])
      pure (a :: tl)) = pure [(unwrapViewTy P p0, v0), (unwrapViewTy P p1, v1)] := by
    rw [bind_congr_ds h1 (fun a => bind_congr_ds (bind_congr_ds h2 (fun _ => rfl)) (fun _ => rfl))]
    simp only [pure_bind]
  have hmap1 : Array.map (fun x : TypeId × Value => x.1) #[(unwrapViewTy P p0, v0), (unwrapViewTy P p1, v1)] =
      #[unwrapViewTy P p0, unwrapViewTy P p1] := by rw [← Array.toList_inj]; simp
  have hmap2 : Array.map (fun x : TypeId × Value => x.2) #[(unwrapViewTy P p0, v0), (unwrapViewTy P p1, v1)] =
      #[v0, v1] := by rw [← Array.toList_inj]; simp
  trans (((List.toArray <$> (pure [(unwrapViewTy P p0, v0), (unwrapViewTy P p1, v1)] : InterpM Env World _)) >>=
      fun typed => pure (typed.map Prod.fst, typed.map Prod.snd)) : InterpM Env World (Array TypeId × Array Value))
  · exact bind_congr_ds (congrArg (List.toArray <$> ·) hstep) (fun _ => rfl)
  · simp only [map_pure, pure_bind]
    congr 1; exact Prod.ext hmap1 hmap2

theorem wrappingAdd_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    {a b_ : Nat}
    (hok : wrappingAddOk P S.module gU gN = true)
    (_ha : a < 2 ^ 256) (_hb : b_ < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 a, .int 256 b_] st o) :
    o = .ret [.int 256 ((a + b_) % 2 ^ 256)] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.int a, .int b_] #[] rest s w
      (.int ((a + b_) % 2 ^ 256 : Nat)) s w := by
  unfold wrappingAddOk at hok
  split at hok; swap; · cases hok
  rename_i v0 v1 b1 body hus hbn
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
  obtain ⟨⟨⟨hsb, _⟩, hv01⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vR a0 a1 rR nb0 hb1B hb1T hnb0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨⟨ha0, ha1⟩, hrR⟩, _⟩, hnb0Ok⟩ := hrest
  subst a0 a1 rR
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 vRes cs0 addN args effs rr hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnb0Ok
  obtain ⟨⟨⟨hvResLt, hca⟩, hrr⟩, haddOk⟩ := hnb0Ok
  cases hfn : P.funcs[addN]? with | none => simp [hfn] at haddOk | some fn =>
  rw [hfn] at haddOk; dsimp only at haddOk
  cases hfk : fn.kind with | intrinsic ik ps res tyArgs => _ | _ => simp [hfk] at haddOk
  rw [hfk] at haddOk
  cases ik with | numeric nk => _ | _ => simp at haddOk
  cases nk with | binary bop => _ | _ => simp at haddOk
  cases bop with | add ov => _ | _ => simp at haddOk
  cases ov with | wrapping => _ | _ => simp at haddOk
  simp only [Bool.and_eq_true, beq_iff_eq] at haddOk
  obtain ⟨⟨⟨⟨hpsSz, hps0⟩, hps1⟩, hps0Int⟩, _⟩ := haddOk
  -- U side
  obtain ⟨fU, env0, _, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 : env0 = (({} : HEnv).insert v0 (.int 256 a)).insert v1 (.int 256 b_) :=
    bindVals_two_init hbind
  subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  have hstAdd : stepInst S.ctx I (({} : HEnv).insert v0 (.int 256 a) |>.insert v1 (.int 256 b_)) st
      (.base (.bin .add (.var v0) (.var v1))) = .ok [.int 256 ((a + b_) % 2 ^ 256)] st := by
    simp only [stepInst, evalOp, env_get_ne hv01.symm, Std.TreeMap.getElem?_insert_self,
      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, 
      bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have h2 : (((a : Int) + (b_ : Int)) % 2 ^ 256).toNat = (a + b_) % 2 ^ 256 := by omega
    rw [h2]
  obtain ⟨env1, hbv1, hbm2⟩ := hbody_step_ok_ds hbm1 hstAdd
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hbo1 := hbody_nil_eq hbm2; subst hbo1
  have hoRet : o = .ret [.int 256 ((a + b_) % 2 ^ 256)] st :=
    hblocks_ret_vals_ds hb1T (by simp [evalOp]) hres1
  -- N side
  have hnf : NoFlags body := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : body.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv1Lt : 1 < body.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody2 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .int a) (v1 := .int b_) hbn hsb (fun i _ hi => by simp at hi)
  let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.int a)).setVal 1 (.int b_)
  have hfr0_0 : fr0.env[0]? = some (some (.int a)) := by
    simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
  have hfr0_1 : fr0.env[1]? = some (some (.int b_)) := by
    simp [fr0, Frame.setVal, frame0, hv1Lt]
  obtain ⟨he0, hma0⟩ := mapM_args_2_ds (fr := fr0) hca hfr0_0 hfr0_1
  subst he0
  have hpsPair : ∃ p0 p1, ps = #[p0, p1] := by
    cases h : ps.toList with
    | nil => simp [← Array.length_toList, h] at hpsSz
    | cons p0 tl =>
      cases tl with
      | nil => simp [← Array.length_toList, h] at hpsSz
      | cons p1 tl2 =>
        cases tl2 with
        | cons _ _ => simp [← Array.length_toList, h] at hpsSz
        | nil => exact ⟨p0, p1, by have := congrArg List.toArray h; simpa using this⟩
  obtain ⟨p0, p1, rfl⟩ := hpsPair
  simp only [Array.getElem!_eq_getD] at hps0 hps1 hps0Int
  have hps0' : P.types[p0]?.isSome = true := by simpa using hps0
  have hps1' : P.types[p1]?.isSome = true := by simpa using hps1
  have hps0Int' : isIntTy P (unwrapViewTy P p0) 256 false = true := by simpa using hps0Int
  have hscal : (scalarArgs P (specHost regionLen creations) false #[p0, p1] #[.int a, .int b_] :
      InterpM Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P p0, unwrapViewTy P p1], #[.int a, .int b_]) :=
    scalarArgs_pair_nonref hps0' hps1' (fun _ h => by cases h) (fun _ h => by cases h)
  have hSt0 : nb0.statements[0]? = some ⟨sid0, .define vRes (.call cs0 addN args #[])⟩ := by
    rw [← Array.getElem?_toList, hss0]; rfl
  have hStEnd : nb0.statements[1]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  have hat0 : AtStmt fr0 nb0 ⟨sid0, .define vRes (.call cs0 addN args #[])⟩ :=
    ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0, rfl⟩
  have hintAdd : (intrinsic P (specHost regionLen creations) (.numeric (.binary (.add .wrapping)))
      #[p0, p1] res tyArgs #[.int a, .int b_] : InterpM Env World Value) =
      pure (.int ((a + b_) % 2 ^ 256 : Nat)) := by
    have hsz2 : (#[p0, p1] : Array TypeId).size = 2 := rfl
    have hsz2v : (#[Value.int a, Value.int b_] : Array Value).size = 2 := rfl
    have hor : (#[unwrapViewTy P p0, unwrapViewTy P p1][0]? <|> some res) = some (unwrapViewTy P p0) := rfl
    unfold intrinsic
    simp only [hsz2, hsz2v, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hscal, pure_bind, hor, expectSome_some,
      binaryValue_u256_addWrap hps0Int']
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
      ⟨(fr0.setVal vRes (.int ((a + b_) % 2 ^ 256 : Nat))).succ :: rest⟩ s w := by
    have hdef : (fr0.define vRes (.int ((a + b_) % 2 ^ 256 : Nat)) : InterpM Env World Frame) =
        pure (fr0.setVal vRes (.int ((a + b_) % 2 ^ 256 : Nat))) :=
      define_eq (fr := fr0) (by simp [fr0, frame0, hvResLt])
    have hnxt : ((fr0.setVal vRes (.int ((a + b_) % 2 ^ 256 : Nat))).next : InterpM Env World Frame) =
        pure (fr0.setVal vRes (.int ((a + b_) % 2 ^ 256 : Nat))).succ :=
      next_eq (fr := fr0.setVal vRes (.int ((a + b_) % 2 ^ 256 : Nat))) hat0.flags hat0.block hat0.stmt
    unfold StepTo; rw [step_atStmt P _ hat0]
    simp only [execStatement, statementWork, hfn, hfk, expectSome_some, pure_bind, hma0, hintAdd,
      hdef, hnxt, map_pure]
    rfl
  refine ⟨hoRet, fr0, s, w, (fr0.setVal vRes (.int ((a + b_) % 2 ^ 256 : Nat))).succ, hEnt, .single hs1,
    atReturn_some_ds (blk := nb0) (rr := rr) (hnf) (by simp [fr0, frame0, hbEnt, hnb0])
      (hStEnd) htm0 rfl (rfl) (rfl)
      (by rw [hrr]; simp [fr0, frame0, Frame.setVal, hvResLt])⟩

theorem payloadLocate_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World} {rest : List Frame}
    {base idx : Nat}
    (hok : payloadLocateOk P S.module gU gN = true)
    (hbase : base < 2 ^ 256) (hidx : idx < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 base, .int 256 base, .int 256 idx] st o) :
    let dataSlot := fromByteArrayBigEndian (KEC (Fe.Sem.natBytes base 32)) % 2 ^ 256
    let locSlot := (dataSlot + idx) % 2 ^ 256
    o = .ret [.agg [.int 256 locSlot, .int 256 0]] st ∧
    ∃ s', CellsKeep s.cells.size s s' G G ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.host .storage base none), .int base, .int idx] #[] rest s w
        (.agg #[.int locSlot, .int 0]) s' w := by
  intro dataSlot locSlot
  unfold payloadLocateOk at hok
  split at hok; swap; · cases hok
  rename_i v0 vBase vIdx b1 b hus hbn
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hbEnt, hbPC, hbRoots0, hbInSz, hbNoFl, _, hndU, hbVals3, hInOk, hRest⟩ := hok
  cases hInL : b.inputs.toList with | nil => simp [hInL] at hInOk | cons i0 it1 =>
  cases it1 with | nil => simp [hInL] at hInOk | cons i1 it2 =>
  cases it2 with | nil => simp [hInL] at hInOk | cons i2 it3 =>
  cases it3 with | cons _ _ => simp [hInL] at hInOk | nil =>
  cases hvi0 : b.values[0]? with | none => simp [hInL, hvi0] at hInOk | some vi0 =>
  cases hvi1 : b.values[1]? with | none => simp [hInL, hvi0, hvi1] at hInOk | some vi1 =>
  cases hvi2 : b.values[2]? with | none => simp [hInL, hvi0, hvi1, hvi2] at hInOk | some vi2 =>
  rw [hInL, hvi0, hvi1, hvi2] at hInOk; dsimp only at hInOk
  simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hInOk
  obtain ⟨hi0, ht0, hi1, ht1, hi2, ht2, hty0, hc0, hty1, hnc1, _, hty2, hnc2, _⟩ := hInOk
  split at hRest; swap; · cases hRest
  rename_i vData adsU aBase vSlot waddU aData aIdx vLoc locTy locTy' aSlot rLoc nb0 hb1B hb1T hnb0
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff, and_assoc] at hRest
  obtain ⟨haBase, haData, haIdx, haSlot, hrLoc, hvDataIdx, hlocPair, hlocTyEq, _, hnb0Ok⟩ := hRest
  subst aBase aData aIdx aSlot rLoc locTy'
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 vDataN csAds adsN aAds eAds sid1 vIdxF fIdx sid2 vSlotN csWa waddN aWa eWa
    sid3 vZero cZero sid4 vLocN locNTy flds rr hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, and_assoc] at hnb0Ok
  obtain ⟨hvDataLt, hvIdxFLt, hvSlotLt, hvZeroLt, hvLocLt, hvData2, hvIdxData, hvZeroSlot,
    haAds, hfIdxV, haWa, hcZero, hfldsV, hrr, hadsOk, hwaOk⟩ := hnb0Ok
  -- U side
  obtain ⟨fU, env0, _, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 : env0 = ((({} : HEnv).insert v0 (.int 256 base)).insert vBase (.int 256 base)).insert vIdx (.int 256 idx) :=
    bindVals_three_init hbind
  subst henv0
  have hvBaseIdx : vBase ≠ vIdx := by simp at hndU; exact hndU.2
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨oAds, hcAds, hbm2⟩ := hbody_call_out_ds (vs := [.int 256 base]) hbm1 (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne hvBaseIdx.symm,
      Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
  obtain ⟨hoAds, s1, hkeep1, hAdsN⟩ := arrayDataSlot_sound (G := G) (regionLen := regionLen)
    (creations := creations) (I := I) (s := s) (w := w) (rest := []) hadsOk hbase hcAds
  subst hoAds
  obtain ⟨env1, hbv1, hbm3⟩ := hbm2
  have henv1 := bindVals_one_eq hbv1; subst henv1
  obtain ⟨oWa, hcWa, hbm4⟩ := hbody_call_out_ds (vs := [.int 256 dataSlot, .int 256 idx]) hbm3 (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne hvDataIdx,
      Std.TreeMap.getElem?_insert_self, pure_bind, dataSlot]; rfl)
  have hdsLt : dataSlot < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have ⟨hoWa, hWaN⟩ := wrappingAdd_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s1) (w := w) (rest := []) hwaOk hdsLt hidx hcWa
  subst hoWa
  obtain ⟨env2, hbv2, hbm5⟩ := hbm4
  have henv2 := bindVals_one_eq hbv2; subst henv2
  obtain ⟨sName, rfl, hlu⟩ := isPairI256Struct_spec hlocPair
  have hlocLt : locSlot < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hlocLt' : (dataSlot + idx) % 2 ^ 256 < 2 ^ 256 := hlocLt
  obtain ⟨env3, hbv3, hbm6⟩ := hbody_step_ok_ds (vals := [.agg [.int 256 locSlot, .int 256 0]]) (st1 := st) hbm5 (by
    simp [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, 
      Fe.Sonatina.H.HSection.ctx, Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, 
      Fe.Sonatina.Ty.fieldTys, hlu, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.H.Val.fitsIn,
      Fe.Sonatina.H.widths, locSlot]
    exact Nat.mod_lt _ (by decide))
  have henv3 := bindVals_one_eq hbv3; subst henv3
  have hbo1 := hbody_nil_eq hbm6; subst hbo1
  have hoRet : o = .ret [.agg [.int 256 locSlot, .int 256 0]] st :=
    hblocks_ret_vals_ds hb1T (by simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self]; rfl) hres1
  -- N side
  have hnf : NoFlags b := simpleNoFlags_noFlags hbNoFl
  have hflE : (b.drops.map (·.flags)).getD #[] = #[] := simpleNoFlags_flags_empty hbNoFl
  have hInArr : b.inputs = #[i0, i1, i2] := by have := congrArg List.toArray hInL; simpa using this
  have hmat0 : (materialize P vi0.ty (.ref (.host .storage base none)) : InterpM Env World Value) =
      pure (.ref (.host .storage base none)) := by
    obtain ⟨ti0, hti0⟩ := Option.isSome_iff_exists.mp hty0
    unfold materialize; simp only [typeInfo, hti0, expectSome_some, pure_bind]
    cases ti0.kind <;> rfl
  have hmat1 : (materialize P vi1.ty (.int base) : InterpM Env World Value) = pure (.int base) := by
    obtain ⟨ti1, hti1⟩ := Option.isSome_iff_exists.mp hty1
    unfold materialize; simp only [typeInfo, hti1, expectSome_some, pure_bind]
    unfold capTy at hnc1; rw [hti1] at hnc1; cases hk : ti1.kind <;> simp [hk] at hnc1 ⊢
  have hmat2 : (materialize P vi2.ty (.int idx) : InterpM Env World Value) = pure (.int idx) := by
    obtain ⟨ti2, hti2⟩ := Option.isSome_iff_exists.mp hty2
    unfold materialize; simp only [typeInfo, hti2, expectSome_some, pure_bind]
    unfold capTy at hnc2; rw [hti2] at hnc2; cases hk : ti2.kind <;> simp [hk] at hnc2 ⊢
  let fr0 := (((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.host .storage base none))).setVal 1 (.int base)).setVal 2 (.int idx)
  have hEnt0 : EnterOk P (specHost regionLen creations) I gN #[.ref (.host .storage base none), .int base, .int idx] #[] s w fr0 s w := by
    obtain ⟨fn, oFn, pFn, dFn, rFn, hfn, hfk⟩ := bodyOf_func_kind hbn
    have hi0k : ∃ sp0, i0.input = .param 0 sp0 false := by
      cases hk : i0.input with | effect _ => rw [hk] at hi0; cases hi0 | param k sp sc =>
        rw [hk] at hi0; cases k with | succ _ => cases hi0 | zero => cases sc with | true => cases hi0 | false => exact ⟨sp, rfl⟩
    have hi1k : ∃ sp1, i1.input = .param 1 sp1 false := by
      cases hk : i1.input with | effect _ => rw [hk] at hi1; cases hi1 | param k sp sc =>
        rw [hk] at hi1; cases k with | zero => cases hi1 | succ m => cases m with | succ _ => cases hi1 | zero => cases sc with | true => cases hi1 | false => exact ⟨sp, rfl⟩
    have hi2k : ∃ sp2, i2.input = .param 2 sp2 false := by
      cases hk : i2.input with | effect _ => rw [hk] at hi2; cases hi2 | param k sp sc =>
        rw [hk] at hi2; cases k with | zero => cases hi2 | succ m => cases m with | zero => cases hi2 | succ m2 => cases m2 with | succ _ => cases hi2 | zero => cases sc with | true => cases hi2 | false => exact ⟨sp, rfl⟩
    obtain ⟨sp0, hi0k⟩ := hi0k; obtain ⟨sp1, hi1k⟩ := hi1k; obtain ⟨sp2, hi2k⟩ := hi2k
    have hflS := applyFlags_eq (ρ := Env) (σ := World) (fr := frame0 gN b #[] s.cells.size) hnf (.blockStart b.entry)
    have hdef0 : ((frame0 gN b #[] s.cells.size).define 0 (.ref (.host .storage base none)) : InterpM Env World Frame) =
        pure ((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.host .storage base none))) :=
      define_eq (fr := frame0 gN b #[] s.cells.size) (by show 0 < (Array.replicate b.values.size none).size; rw [Array.size_replicate]; omega)
    have hdef1 : (((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.host .storage base none))).define 1 (.int base) : InterpM Env World Frame) =
        pure (((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.host .storage base none))).setVal 1 (.int base)) :=
      define_eq (fr := (frame0 gN b #[] s.cells.size).setVal 0 (.ref (.host .storage base none)))
        (by rw [setVal_env_size]; show 1 < (Array.replicate b.values.size none).size; rw [Array.size_replicate]; omega)
    have hdef2 : ((((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.host .storage base none))).setVal 1 (.int base)).define 2 (.int idx) : InterpM Env World Frame) =
        pure fr0 :=
      define_eq (fr := ((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.host .storage base none))).setVal 1 (.int base))
        (by rw [setVal_env_size, setVal_env_size]; show 2 < (Array.replicate b.values.size none).size; rw [Array.size_replicate]; omega)
    have hsz3 : (#[Value.ref (.host .storage base none), Value.int base, Value.int idx] : Array Value).size = 3 := rfl
    have ha0 : (#[Value.ref (.host .storage base none), Value.int base, Value.int idx] : Array Value)[0]? = some (.ref (.host .storage base none)) := rfl
    have ha1 : (#[Value.ref (.host .storage base none), Value.int base, Value.int idx] : Array Value)[1]? = some (.int base) := rfl
    have ha2 : (#[Value.ref (.host .storage base none), Value.int base, Value.int idx] : Array Value)[2]? = some (.int idx) := rfl
    have ht0Eq : i0.target = .value 0 := by
      cases ht : i0.target with
      | value v => rw [ht] at ht0; have hv : v = 0 := beq_iff_eq.mp ht0; subst hv; rfl
      | root _ => rw [ht] at ht0; cases ht0
    have ht1Eq : i1.target = .value 1 := by
      cases ht : i1.target with
      | value v => rw [ht] at ht1; have hv : v = 1 := beq_iff_eq.mp ht1; subst hv; rfl
      | root _ => rw [ht] at ht1; cases ht1
    have ht2Eq : i2.target = .value 2 := by
      cases ht : i2.target with
      | value v => rw [ht] at ht2; have hv : v = 2 := beq_iff_eq.mp ht2; subst hv; rfl
      | root _ => rw [ht] at ht2; cases ht2
    have hbd0 : (frame0 gN b #[] s.cells.size).body = b := rfl
    have hbd1 : ((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.host .storage base none))).body = b := rfl
    have hbd2 : (((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.host .storage base none))).setVal 1 (.int base)).body = b := rfl
    unfold EnterOk enter
    simp only [hfn, hfk, hbPC, hsz3, hbRoots0, Array.mapM_empty, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, expectSome_some, pure_bind, StateT.run_bind, ExceptT.run_bind,
      Fe.M.exec_bind]
    have hfrInit : Frame.mk gN b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] []
        ((b.drops.map (·.flags)).getD #[]) = frame0 gN b #[] s.cells.size := by
      simp [frame0, rootsFrom, hbRoots0, hflE]
    simp only [hfrInit, hflS, hInArr, ← Array.foldlM_toList, 
      List.foldlM_cons, List.foldlM_nil, hi0k, hi1k, hi2k, ht0Eq, ht1Eq, ht2Eq, Frame.valueTy,
      hbd0, hbd1, hbd2, hvi0, hvi1, hvi2,
      ha0, ha1, ha2, expectSome_some, map_pure, pure_bind, hmat0, hmat1, hmat2, hdef0, hdef1, hdef2,
      
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  have hStN : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define vDataN (.call csAds adsN aAds eAds)⟩,
        ⟨sid1, .define vIdxF (.forward fIdx)⟩,
        ⟨sid2, .define vSlotN (.call csWa waddN aWa eWa)⟩,
        ⟨sid3, .define vZero (.const cZero)⟩,
        ⟨sid4, .define vLocN (.aggregateMake locNTy flds)⟩][k]? = some st_k) → nb0.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  have hfr0_1 : fr0.env[1]? = some (some (.int base)) := by simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]
  have hfr0_2 : fr0.env[2]? = some (some (.int idx)) := by simp [fr0, Frame.setVal, frame0, show 2 < b.values.size by omega]
  obtain ⟨heAds, hmaAds⟩ := mapM_args_1_ds (fr := fr0) haAds hfr0_1
  subst heAds
  have hadsB : (bodyOf P adsN).isSome = true := by
    unfold arrayDataSlotOk at hadsOk; split at hadsOk
    · rename_i hbnAds; simp [hbnAds]
    · cases hadsOk
  have hAdsN' := fun r' =>
    have h := arrayDataSlot_sound (G := G) (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := r') hadsOk hbase hcAds
    h
  -- Note: arrayDataSlot_sound produces the SAME s1 regardless of rest!
  -- Actually let's pull s1 directly from arrayDataSlot_sound with rest := { fr0 with ... } :: rest:
  obtain ⟨_, s1', hkeep1', hAdsRet⟩ := arrayDataSlot_sound (G := G) (regionLen := regionLen)
    (creations := creations) (I := I) (s := s) (w := w)
    (rest := { fr0 with work := [], pending := some ⟨.define vDataN, #[]⟩ } :: rest) hadsOk hbase hcAds
  have hS0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
      ⟨(fr0.setVal vDataN (.int dataSlot)).succ :: rest⟩ s1' w :=
    steps_call_body_define
      ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hStN 0 _ rfl, rfl⟩
      hmaAds hadsB (by simp [fr0, frame0, hvDataLt]) rfl hAdsRet
  let fr1 := (fr0.setVal vDataN (.int dataSlot)).succ
  have hS1 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s1' w
      ⟨(fr1.setVal vIdxF (.int idx)).succ :: rest⟩ s1' w :=
    step_define_forward
      ⟨hnf, by simp [fr1, fr0, frame0, hbEnt, hnb0], hStN 1 _ rfl, rfl⟩
      (by rw [hfIdxV, succ_setVal_env_ne hvData2.symm]; exact hfr0_2)
      (by simp [fr1, fr0, frame0, hvIdxFLt])
  let fr2 := (fr1.setVal vIdxF (.int idx)).succ
  obtain ⟨heWa, hmaWa⟩ := mapM_args_2_ds (fr := fr2) haWa
    (by rw [succ_setVal_env_ne hvIdxData.symm]; exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hvDataLt]))
    (succ_setVal_env_self (fr := fr1) (by simp [fr1, fr0, frame0, hvIdxFLt]))
  subst heWa
  have hwaB : (bodyOf P waddN).isSome = true := by
    unfold wrappingAddOk at hwaOk; split at hwaOk
    · rename_i hbnWa; simp [hbnWa]
    · cases hwaOk
  have hWaRet := (wrappingAdd_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s1') (w := w) (rest := { fr2 with work := [], pending := some ⟨.define vSlotN, #[]⟩ } :: rest)
    hwaOk hdsLt hidx hcWa).2
  have hS2 : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s1' w
      ⟨(fr2.setVal vSlotN (.int locSlot)).succ :: rest⟩ s1' w :=
    steps_call_body_define
      ⟨hnf, by simp [fr2, fr1, fr0, frame0, hbEnt, hnb0], hStN 2 _ rfl, rfl⟩
      hmaWa hwaB (by simp [fr2, fr1, fr0, frame0, hvSlotLt]) rfl hWaRet
  let fr3 := (fr2.setVal vSlotN (.int locSlot)).succ
  have hS3 : StepTo P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s1' w
      ⟨(fr3.setVal vZero (.int 0)).succ :: rest⟩ s1' w :=
    step_define_constInt
      ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0], hStN 3 _ rfl, rfl⟩
      (by decide : 0 < 2 ^ 256) (sconstInt?_to_is hcZero) (by simp [fr3, fr2, fr1, fr0, frame0, hvZeroLt])
  let fr4 := (fr3.setVal vZero (.int 0)).succ
  have hfldsPair : ∃ o0 o1, flds = #[o0, o1] ∧ o0.value = vSlotN ∧ o1.value = vZero := by
    unfold argVals at hfldsV
    cases h : flds.toList with
    | nil => simp [h] at hfldsV
    | cons o0 tl =>
      cases tl with
      | nil => simp [h] at hfldsV
      | cons o1 tl2 =>
        cases tl2 with
        | cons _ _ => simp [h] at hfldsV
        | nil =>
          simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfldsV
          exact ⟨o0, o1, by have := congrArg List.toArray h; simpa using this, hfldsV.1, hfldsV.2⟩
  obtain ⟨o0, o1, hfldsArr, ho0V, ho1V⟩ := hfldsPair
  have hS4 : StepTo P (specHost regionLen creations) I ⟨fr4 :: rest⟩ s1' w
      ⟨(fr4.setVal vLocN (.agg #[.int locSlot, .int 0])).succ :: rest⟩ s1' w :=
    step_define_aggMake
      ⟨hnf, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0], hStN 4 _ rfl, rfl⟩
      (by
        rw [hfldsArr, Array.mapM_eq_mapM_toList]
        have h1 : fr4.env[vSlotN]? = some (some (.int locSlot)) := by
          rw [succ_setVal_env_ne hvZeroSlot.symm]; exact succ_setVal_env_self (fr := fr2) (by simp [fr2, fr1, fr0, frame0, hvSlotLt])
        have h2 : fr4.env[vZero]? = some (some (.int 0)) :=
          succ_setVal_env_self (fr := fr3) (by simp [fr3, fr2, fr1, fr0, frame0, hvZeroLt])
        simp [Frame.value, ho0V, ho1V, h1, h2])
      (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hvLocLt])
  have hStEnd : nb0.statements[5]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  refine ⟨hoRet, s1', hkeep1',
    fr0, s, w, (fr4.setVal vLocN (.agg #[.int locSlot, .int 0])).succ, hEnt0,
    hS0.trans (.step hS1 (hS2.trans (.step hS3 (.single hS4)))),
    atReturn_some_ds (blk := nb0) (rr := rr) (hnf) (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0])
      (hStEnd) htm0 rfl (rfl) (rfl)
      (by rw [hrr]; exact succ_setVal_env_self (fr := fr4) (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hvLocLt]))⟩

/-! ## Section 3b: `leadingBytes`, `wordCount`, `panicFrom`, `storedLen` -/

theorem leadingBytes_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    {word n : Nat}
    (hok : leadingBytesOk P S.module gU gN = true)
    (hw : word < 2 ^ 256) (hn : n < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 word, .int 256 n] st o) :
    o = .ret [.int 256 (solStringLeadingBytes word n)] st ∧
    solStringLeadingBytes word n < 2 ^ 256 ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.int word, .int n] #[] rest s w
      (.int (solStringLeadingBytes word n)) s w := by
  have hresLt : solStringLeadingBytes word n < 2 ^ 256 := by
    unfold solStringLeadingBytes
    split
    · rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ hw
    · exact hw
  unfold leadingBytesOk at hok
  split at hok; swap; · cases hok
  rename_i vW vN b1 f b hus huf hbn
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hok
  obtain ⟨hsb, _, hvWN, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vLt aN vGe aLt aGe bidGe bidLt hb1B hb1T
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hrest
  obtain ⟨haN, haLt, haGe, hvLtW, hvLtN, hvGeW, hvGeN, hblksOk⟩ := hrest
  subst aN aLt aGe
  split at hblksOk; swap; · cases hblksOk
  rename_i bGe bLt hbGe hbLt
  simp only [Bool.and_eq_true, List.isEmpty_iff, bne_iff_ne, and_assoc] at hblksOk
  obtain ⟨hbGeP, hbGeB, hbLtP, hbidNe, hblks2⟩ := hblksOk
  split at hblks2; swap; · cases hblks2
  rename_i bidJ1 vBits aN2 vShr aBits allOnes vMask aShr vMasked aW aMask bidJ2 hbGeT hbLtB hbLtT
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hblks2
  obtain ⟨haN2, haBits, hallOnes, haShr, haW, haMask, hbidJ, hvBitsW, hvShrW, hvMaskW, hjOk⟩ := hblks2
  subst aN2 aBits allOnes aShr aW aMask bidJ2
  split at hjOk; swap; · cases hjOk
  rename_i bJoin hbJoin
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hjOk
  obtain ⟨hbJoinB, hjPhi⟩ := hjOk
  split at hjPhi; swap; · cases hjPhi
  rename_i vPhi wA bidA wB bidB rPhi hbJoinP hbJoinT
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] at hjPhi
  obtain ⟨hrPhi, hphiMatch, hnbOk⟩ := hjPhi
  subst rPhi
  split at hnbOk; swap; · cases hnbOk
  rename_i nb0 nb1 nb2 nb3 hnb0 hnb1 hnb2 hnb3
  simp only [Bool.and_eq_true, Array.isEmpty_iff, and_assoc] at hnbOk
  obtain ⟨hp0, hp1, hp2, hnb0Ok, hnb1Ok, hnb2Ok, hnb3Ok⟩ := hnbOk
  -- U execution through b1
  obtain ⟨fU, env0, hfU, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  rw [huf] at hfU; cases hfU
  have henv0 : env0 = (({} : HEnv).insert vW (.int 256 word)).insert vN (.int 256 n) :=
    bindVals_two_init hbind
  subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  have hstLt : stepInst S.ctx I (({} : HEnv).insert vW (.int 256 word) |>.insert vN (.int 256 n)) st
      (.base (.cmp .lt (.var vN) (.imm 256 32))) = .ok [.int 1 (if decide (n < 32) then 1 else 0)] st := by
    by_cases h : n < 32 <;>
      simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
        Fe.Sonatina.CmpOp.eval, h]
  obtain ⟨env1, hbv1, hbm2⟩ := hbody_step_ok_ds hbm1 hstLt
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hstGe : stepInst S.ctx I
      ((({} : HEnv).insert vW (.int 256 word) |>.insert vN (.int 256 n)).insert vLt (.int 1 (if decide (n < 32) then 1 else 0)))
      st (.base (.isZero (.var vLt))) =
      .ok [.int 1 (if decide (32 ≤ n) then 1 else 0)] st := by
    by_cases h : n < 32 <;>
      simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar,
        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, h, show (32 ≤ n) ↔ ¬(n < 32) by omega]
  obtain ⟨env2, hbv2, hbm3⟩ := hbody_step_ok_ds hbm2 hstGe
  have henv2 := bindVals_one_eq hbv2; subst henv2
  have hbo1 := hbody_nil_eq hbm3; subst hbo1
  have hblksBr := hblocks_br_next_ds (cond := decide (32 ≤ n)) hb1T (by simp [evalOp]) hres1
  -- N entry setup
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv1Lt : 1 < b.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody2 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .int word) (v1 := .int n) hbn hsb (fun i _ hi => by simp at hi)
  let fr0 := ((frame0 gN b #[] s.cells.size).setVal 0 (.int word)).setVal 1 (.int n)
  have hfr0_0 : fr0.env[0]? = some (some (.int word)) := by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]
  have hfr0_1 : fr0.env[1]? = some (some (.int n)) := by simp [fr0, Frame.setVal, frame0, hv1Lt]
  -- N nb0
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 vn1 fn1 sid1 v32 c32 sid2 vCmp lhs rhs cnd tGe tLt hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb0Ok
  obtain ⟨hvn1Lt, hv32Lt, hvCmpLt, hnd0, htuN1, _, hfn1V, hc32, hlhsV, hrhsV, hcndV, htGeB, htGeA, htLtB, htLtA⟩ := hnb0Ok
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define vn1 (.forward fn1)⟩, ⟨sid1, .define v32 (.const c32)⟩,
        ⟨sid2, .define vCmp (.binary (.comp .gtEq) lhs rhs)⟩][k]? = some st_k) → nb0.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  have hnd0' : vn1 ≠ 0 ∧ vn1 ≠ 1 ∧ v32 ≠ 0 ∧ v32 ≠ 1 ∧ v32 ≠ vn1 ∧ vCmp ≠ 0 ∧ vCmp ≠ 1 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd0
    refine ⟨Ne.symm hnd0.1.2.1, Ne.symm hnd0.2.1.1, Ne.symm hnd0.1.2.2.1, Ne.symm hnd0.2.1.2.1,
      Ne.symm hnd0.2.2.1.1, Ne.symm hnd0.1.2.2.2, Ne.symm hnd0.2.1.2.2⟩
  have hN0_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0 0 _ rfl, rfl⟩
    (by rw [hfn1V]; exact hfr0_1) (by simp [fr0, frame0, hvn1Lt])
  let fr0_1 := (fr0.setVal vn1 (.int n)).succ
  have hN0_1 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_1) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 1 _ rfl, rfl⟩
    (by decide : 32 < 2 ^ 256) (sconstInt?_to_is hc32) (by simp [fr0_1, fr0, frame0, hv32Lt])
  let fr0_2 := (fr0_1.setVal v32 (.int 32)).succ
  have hN0_2 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_2) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 2 _ rfl, rfl⟩
    (by rw [hlhsV, succ_setVal_env_ne hnd0'.2.2.2.2.1.symm]; exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hvn1Lt]))
    (by rw [hrhsV]; exact succ_setVal_env_self (fr := fr0_1) (by simp [fr0_1, fr0, frame0, hv32Lt]))
    (by rw [hlhsV]; exact htuN1) (by simp [fr0_2, fr0_1, fr0, frame0, hvCmpLt])
  let fr0_3 := (fr0_2.setVal vCmp (.bool (decide (32 ≤ n)))).succ
  have hcmpEq : Fe.Sem.IntTy.compare .gtEq (n : Int) ((32 : Nat) : Int) = decide (32 ≤ n) := by
    simp [Fe.Sem.IntTy.compare]
  rw [hcmpEq] at hN0_2
  have h0_3_0 : fr0_3.env[0]? = some (some (.int word)) := by
    rw [succ_setVal_env_ne hnd0'.2.2.2.2.2.1.symm, succ_setVal_env_ne hnd0'.2.2.1.symm, succ_setVal_env_ne hnd0'.1.symm]; exact hfr0_0
  have h0_3_1 : fr0_3.env[1]? = some (some (.int n)) := by
    rw [succ_setVal_env_ne hnd0'.2.2.2.2.2.2.symm, succ_setVal_env_ne hnd0'.2.2.2.1.symm, succ_setVal_env_ne hnd0'.2.1.symm]; exact hfr0_1
  have hSt0End : nb0.statements[3]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  -- Unpack nb3
  split at hnb3Ok; swap; · cases hnb3Ok
  rename_i p3 r3 hp3 hss3 htm3
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnb3Ok
  obtain ⟨hp3Lt, hr3V⟩ := hnb3Ok
  have hp3Arr : nb3.params = #[p3] := by have := congrArg List.toArray hp3; simpa using this
  have hSt3End : nb3.statements[0]? = none := by rw [← Array.getElem?_toList, hss3]; rfl
  -- Case split on 32 ≤ n
  by_cases hge : 32 ≤ n
  · have hresEq : solStringLeadingBytes word n = word := by simp [solStringLeadingBytes, hge]
    rw [hresEq]
    simp only [decide_eq_true hge, ↓reduceIte] at hblksBr hN0_2
    have hbidGe : bGe.id = bidGe := by
      unfold Fe.Sonatina.H.HFunc.block? at hbGe
      have h := List.find?_some hbGe
      exact beq_iff_eq.mp h
    obtain ⟨boGe, hbmGe, hresGe⟩ := hblocks_step_body hbGe hbGeP hblksBr
    rw [hbGeB] at hbmGe; have hboGe := hbody_nil_eq hbmGe; subst hboGe
    dsimp only at hresGe
    have hblksJ := hblocks_jump_next_ds hbGeT hresGe
    obtain ⟨boJ, hbmJ, hresJ⟩ := hblocks_step_phi1_2 hbJoin hbJoinP (val := .int 256 word) (hrun := hblksJ) (by
      rcases hphiMatch with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp,
          env_get_ne hvGeW, env_get_ne hvLtW, env_get_ne hvWN.symm, Std.TreeMap.getElem?_insert_self]
      · simp only [beq_eq_false_iff_ne.mpr hbidNe, 
          Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp,
          env_get_ne hvGeW, env_get_ne hvLtW, env_get_ne hvWN.symm, Std.TreeMap.getElem?_insert_self])
    rw [hbJoinB] at hbmJ; have hboJ := hbody_nil_eq hbmJ; subst hboJ
    dsimp only at hresJ
    have hoRet : o = .ret [.int 256 word] st := hblocks_ret_vals_ds hbJoinT (by simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl) hresJ
    split at hnb1Ok; swap; · cases hnb1Ok
    rename_i sidA va fa sidB vb fb t3 hss1 htm1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb1Ok
    obtain ⟨hvaLt, hvbLt, hfaV, hfbV, ht3B, ht3A⟩ := hnb1Ok
    obtain ⟨fr0s, hfr0sEq, _, hfr0_3_bd, hfr0_3_blk_id, hfr0_3_st, hfr0_3_wk, _, _, hfr0_3_sz, hfr0_3_env, hfr0_3_sess, hfr0_3_bor, _⟩ :=
      frame_seal_ds (fr := fr0_3) (f := gN) (b := b) (blk := 0) (st := 3) (rs := fr0_3.roots) (n := b.values.size)
        rfl rfl hbEnt rfl rfl rfl rfl (by simp only [fr0_3, fr0_2, fr0_1, fr0, succ_setVal_env_size, setVal_env_size, frame0, Array.size_replicate])
    have hfr0_3_cnd : fr0s.env[cnd.value]? = some (some (.bool true)) := by
      rw [hfr0_3_env, hcndV]
      have h1 : fr0_3.env[vCmp]? = some (some (.bool (decide (32 ≤ n)))) :=
        succ_setVal_env_self (fr := fr0_2) (by simp only [fr0_2, fr0_1, fr0, succ_setVal_env_size, setVal_env_size, frame0, Array.size_replicate]; exact hvCmpLt)
      rw [decide_eq_true hge] at h1; exact h1
    have hfr0_3_blk : fr0s.body.blocks[fr0s.block]? = some nb0 := by
      rw [hfr0_3_bd, hfr0_3_blk_id]; exact hnb0
    have hBrN : StepTo P (specHost regionLen creations) I ⟨fr0s :: rest⟩ s w
        ⟨{ fr0s with block := 1, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0s) (blk := nb0) (tgtBlk := nb1) (cnd := cnd) (tT := tGe) (tF := tLt) (cond := true)
        (rest := rest) (s := s) (w := w)
        (hfr0_3_bd ▸ hnf) hfr0_3_blk (by rw [hfr0_3_st]; exact hSt0End) hfr0_3_wk htm0 hfr0_3_cnd
        (by simp only [↓reduceIte]; rw [hfr0_3_bd, htGeB]; exact hnb1) hp1 (by simp [htGeA])
      simpa [htGeB] using h
    let fr1s : Frame := { fr0s with block := 1, stmt := 0, work := [] }
    have hfr1_0_sz : fr1s.env.size = b.values.size := hfr0_3_sz
    have hfr1_0_env : fr1s.env = fr0_3.env := hfr0_3_env
    have hfr1_0_bd : fr1s.body = b := hfr0_3_bd
    have hfr1_0_blk : fr1s.block = 1 := rfl
    have hfr1_0_st : fr1s.stmt = 0 := rfl
    have hfr1_0_wk : fr1s.work = [] := rfl
    have hSt1 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sidA, .define va (.forward fa)⟩, ⟨sidB, .define vb (.forward fb)⟩][k]? = some st_k) → nb1.statements[k]? = some st_k := by
      intro k st_k hk; rw [← Array.getElem?_toList, hss1]; exact hk
    have hN1_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1s) (blk := nb1) (val := .int word) (rest := rest) (s := s) (w := w)
      ⟨hfr1_0_bd ▸ hnf, by rw [hfr1_0_bd, hfr1_0_blk]; exact hnb1, by rw [hfr1_0_st]; exact hSt1 0 _ rfl, hfr1_0_wk⟩
      (by rw [hfr1_0_env, hfaV]; exact h0_3_0) (by rw [hfr1_0_sz]; exact hvaLt)
    let fr1_1 := (fr1s.setVal va (.int word)).succ
    have hN1_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1_1) (blk := nb1) (val := .int word) (rest := rest) (s := s) (w := w)
      ⟨hfr1_0_bd ▸ hnf, by show fr1s.body.blocks[fr1s.block]? = some nb1; rw [hfr1_0_bd, hfr1_0_blk]; exact hnb1,
        by show nb1.statements[fr1s.stmt + 1]? = _; rw [hfr1_0_st]; exact hSt1 1 _ rfl, rfl⟩
      (by rw [hfbV]; exact succ_setVal_env_self (fr := fr1s) (by rw [hfr1_0_sz]; exact hvaLt))
      (by rw [succ_setVal_env_size, hfr1_0_sz]; exact hvbLt)
    let fr1_2 := (fr1_1.setVal vb (.int word)).succ
    have ht3Args : ∃ opB, t3.args = #[opB] ∧ opB.value = vb := by
      unfold argVals at ht3A
      cases h : t3.args.toList with
      | nil => simp [h] at ht3A
      | cons o tl => cases tl with
        | cons _ _ => simp [h] at ht3A
        | nil => simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ht3A
                 exact ⟨o, by have := congrArg List.toArray h; simpa using this, ht3A⟩
    obtain ⟨opB, ht3Arr, hopBV⟩ := ht3Args
    have hSt1End : nb1.statements[2]? = none := by rw [← Array.getElem?_toList, hss1]; rfl
    have hG3 := step_goto_one_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1_2) (blk := nb1) (tgtBlk := nb3) (tgt := t3) (p0 := p3) (argOp := opB) (val := .int word)
      (rest := rest) (s := s) (w := w)
      (hfr1_0_bd ▸ hnf) (by show fr1s.body.blocks[fr1s.block]? = some nb1; rw [hfr1_0_bd, hfr1_0_blk]; exact hnb1)
      (by show nb1.statements[fr1s.stmt + 1 + 1]? = none; rw [hfr1_0_st]; exact hSt1End) rfl htm1
      (by show fr1s.body.blocks[t3.block]? = some nb3; rw [hfr1_0_bd, ht3B]; exact hnb3) hp3Arr ht3Arr
      (by rw [hopBV]; exact succ_setVal_env_self (fr := fr1_1) (by rw [succ_setVal_env_size, hfr1_0_sz]; exact hvbLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, hfr1_0_sz]; exact hp3Lt)
    have hBrN' : StepTo P (specHost regionLen creations) I ⟨(fr0_2.setVal vCmp (.bool true)).succ :: rest⟩ s w ⟨fr1s :: rest⟩ s w := by
      have hfr0_3_eq_true : fr0_3 = (fr0_2.setVal vCmp (.bool true)).succ := by
        simp only [fr0_3, decide_eq_true hge]
      rw [← hfr0_3_eq_true, hfr0sEq]; exact hBrN
    let fr3_end : Frame := { fr1_2.setVal p3 (.int word) with block := t3.block, stmt := 0, work := [] }
    refine ⟨hoRet, hresEq ▸ hresLt, fr0, s, w, fr3_end, hEnt,
      .step hN0_0 (.step hN0_1 (.step hN0_2 (.step hBrN' (.step hN1_0 (.step hN1_1 (.single hG3)))))),
      atReturn_some_ds (fr := fr3_end) (blk := nb3) (rr := r3)
        (by simp only [fr3_end, fr1_2, fr1_1, fr1s, Frame.setVal, Frame.succ, hfr1_0_bd]; exact hnf)
        (by simp only [fr3_end, fr1_2, fr1_1, fr1s, Frame.setVal, Frame.succ, hfr1_0_bd, ht3B, hnb3])
        hSt3End htm3 rfl
        (by simp only [fr3_end, fr1_2, fr1_1, fr1s, Frame.setVal, Frame.succ, hfr0_3_sess, fr0_3, fr0_2, fr0_1, fr0, frame0])
        (by simp only [fr3_end, fr1_2, fr1_1, fr1s, Frame.setVal, Frame.succ, hfr0_3_bor, fr0_3, fr0_2, fr0_1, fr0, frame0])
        (by simp only [fr3_end, hr3V]; exact setVal_env_self (by rw [succ_setVal_env_size, succ_setVal_env_size, hfr1_0_sz]; exact hp3Lt))⟩
  · have hbitsLt : n * 8 < 256 := by omega
    have hshrEq : (2 ^ 256 - 1) >>> (n * 8) = (2 ^ 256 - 1) / 2 ^ (n * 8) := Nat.shiftRight_eq_div_pow _ _
    have hshrLt : (2 ^ 256 - 1) >>> (n * 8) < 2 ^ 256 := by
      rw [hshrEq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
    have hresEq : solStringLeadingBytes word n = word &&& (2 ^ 256 - 1 - ((2 ^ 256 - 1) >>> (n * 8))) := by
      simp [solStringLeadingBytes, show n < 32 by omega]
    simp only [decide_eq_false hge] at hblksBr hN0_2
    have hbidLt : bLt.id = bidLt := by
      unfold Fe.Sonatina.H.HFunc.block? at hbLt
      have h := List.find?_some hbLt
      exact beq_iff_eq.mp h
    obtain ⟨boLt, hbmLt, hresLtU⟩ := hblocks_step_body hbLt hbLtP hblksBr
    rw [hbLtB] at hbmLt
    have hmulInt : ((n : Int) * ((8 : Nat) : Int) % (2 ^ 256 : Int)).toNat = n * 8 := by omega
    obtain ⟨env3, hbv3, hbmLt1⟩ := hbody_step_ok_ds (vals := [.int 256 (n * 8)]) (st1 := st) hbmLt (by
      simp only [stepInst, evalOp, env_get_ne hvGeN, env_get_ne hvLtN, Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
        Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval,
        Fe.Sonatina.wrap, hmulInt,
        ↓reduceIte]; rfl)
    have henv3 := bindVals_one_eq hbv3; subst henv3
    have hnotGe256 : ¬(n * 8 ≥ 256) := by omega
    obtain ⟨env4, hbv4, hbmLt2⟩ := hbody_step_ok_ds (vals := [.int 256 ((2 ^ 256 - 1) >>> (n * 8))]) (st1 := st) hbmLt1 (by
      simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar,
        Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits,
        Fe.Sonatina.BinOp.eval, hnotGe256, 
        ↓reduceIte]; rfl)
    have henv4 := bindVals_one_eq hbv4; subst henv4
    have hmaskLt : 2 ^ 256 - 1 - ((2 ^ 256 - 1) >>> (n * 8)) < 2 ^ 256 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
    obtain ⟨env5, hbv5, hbmLt3⟩ := hbody_step_ok_ds (vals := [.int 256 (2 ^ 256 - 1 - ((2 ^ 256 - 1) >>> (n * 8)))]) (st1 := st) hbmLt2 (by
      simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
        ↓reduceIte])
    have henv5 := bindVals_one_eq hbv5; subst henv5
    have handLt : (word &&& (2 ^ 256 - 1 - ((2 ^ 256 - 1) >>> (n * 8)))) < 2 ^ 256 :=
      Nat.and_lt_two_pow word (n := 256) (by omega)
    obtain ⟨env6, hbv6, hbmLt4⟩ := hbody_step_ok_ds (vals := [.int 256 (word &&& (2 ^ 256 - 1 - ((2 ^ 256 - 1) >>> (n * 8))))]) (st1 := st) hbmLt3 (by
      simp only [stepInst, evalOp, env_get_ne hvMaskW, env_get_ne hvShrW, env_get_ne hvBitsW,
        env_get_ne hvGeW, env_get_ne hvLtW, env_get_ne hvWN.symm, Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, 
        ↓reduceIte]; rfl)
    have henv6 := bindVals_one_eq hbv6; subst henv6
    have hboLt := hbody_nil_eq hbmLt4; subst hboLt
    dsimp only at hresLtU
    have hblksJ := hblocks_jump_next_ds hbLtT hresLtU
    obtain ⟨boJ, hbmJ, hresJ⟩ := hblocks_step_phi1_2 (val := .int 256 (solStringLeadingBytes word n)) (hrun := hblksJ) hbJoin hbJoinP (by
      rw [hresEq]
      rcases hphiMatch with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · simp only [beq_eq_false_iff_ne.mpr hbidNe.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self])
    rw [hbJoinB] at hbmJ; have hboJ := hbody_nil_eq hbmJ; subst hboJ
    dsimp only at hresJ
    have hoRet : o = .ret [.int 256 (solStringLeadingBytes word n)] st :=
      hblocks_ret_vals_ds hbJoinT (by simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl) hresJ
    -- N nb2
    split at hnb2Ok; swap; · cases hnb2Ok
    rename_i sidW vw fw sidMax vmax csMax maxN aMax eMax sidN vn fn sid8 v8 c8
      sidB vbits l1 r1 sidS vshr l2 r2 sidNot vnot u1 sidAnd vand l3a r3a sidO vout fo t3 hss2 htm2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb2Ok
    obtain ⟨hvwLt, hvmaxLt, hvnLt, hv8Lt, hvbitsLt, hvshrLt, hvnotLt, hvandLt, hvoutLt,
      hnd2, htuW, htuMax, htuN, _, _, htuShr, _, _, hmaxOk, haMax,
      hfwV, hfnV, hc8, hl1V, hr1V, hl2V, hr2V, hu1V, hl3V, hr3aV, hfoV, ht3B, ht3A⟩ := hnb2Ok
    obtain ⟨fr0s, hfr0sEq, _, hfr0sB, hfr0sBlkId, hfr0sSt, hfr0sWk, hfr0sPend, _, hfr0sSz, hfr0sEnv, hfr0sSess, hfr0sBor, _⟩ :=
      frame_seal_ds (fr := fr0_3) (f := gN) (b := b) (blk := 0) (st := 3) (rs := fr0_3.roots) (n := b.values.size)
        rfl rfl hbEnt rfl rfl rfl rfl (by simp only [fr0_3, fr0_2, fr0_1, fr0, succ_setVal_env_size, setVal_env_size, frame0, Array.size_replicate])
    have hfr0_3_eq_false : fr0_3 = (fr0_2.setVal vCmp (.bool false)).succ := by
      simp only [fr0_3, decide_eq_false hge]
    have hBrN : StepTo P (specHost regionLen creations) I ⟨(fr0_2.setVal vCmp (.bool false)).succ :: rest⟩ s w
        ⟨{ fr0s with block := 2, stmt := 0, work := [] } :: rest⟩ s w := by
      rw [← hfr0_3_eq_false, hfr0sEq]
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0s) (blk := nb0) (tgtBlk := nb2) (cnd := cnd) (tT := tGe) (tF := tLt) (cond := false)
        (rest := rest) (s := s) (w := w)
        (hfr0sB ▸ hnf) (by rw [hfr0sB, hfr0sBlkId]; exact hnb0) (by rw [hfr0sSt]; exact hSt0End) hfr0sWk htm0
        (by rw [hfr0sEnv, hcndV, hfr0_3_eq_false]; exact succ_setVal_env_self (fr := fr0_2) (by simp only [fr0_2, fr0_1, fr0, succ_setVal_env_size, setVal_env_size, frame0, Array.size_replicate]; exact hvCmpLt))
        (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hfr0sB, htLtB]; exact hnb2) hp2 (by simp [htLtA])
      simpa [htLtB] using h
    let fr2_0 : Frame := { fr0s with block := 2, stmt := 0, work := [] }
    have hSt2 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sidW, .define vw (.forward fw)⟩, ⟨sidMax, .define vmax (.call csMax maxN aMax eMax)⟩,
          ⟨sidN, .define vn (.forward fn)⟩, ⟨sid8, .define v8 (.const c8)⟩,
          ⟨sidB, .define vbits (.binary (.mul .wrapping) l1 r1)⟩,
          ⟨sidS, .define vshr (.binary .shr l2 r2)⟩,
          ⟨sidNot, .define vnot (.unary .bitNot u1)⟩,
          ⟨sidAnd, .define vand (.binary .bitAnd l3a r3a)⟩,
          ⟨sidO, .define vout (.forward fo)⟩][k]? = some st_k) → nb2.statements[k]? = some st_k := by
      intro k st_k hk; rw [← Array.getElem?_toList, hss2]; exact hk
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd2
    have hvw_ne_1 : vw ≠ 1 := Ne.symm hnd2.2.1.1
    have hvmax_ne_1 : vmax ≠ 1 := Ne.symm hnd2.2.1.2.1
    have hvmax_ne_vw : vmax ≠ vw := Ne.symm hnd2.2.2.1.1
    have hvn_ne_vw : vn ≠ vw := Ne.symm hnd2.2.2.1.2.1
    have hvn_ne_vmax : vn ≠ vmax := Ne.symm hnd2.2.2.2.1.1
    have hv8_ne_vw : v8 ≠ vw := Ne.symm hnd2.2.2.1.2.2.1
    have hv8_ne_vmax : v8 ≠ vmax := Ne.symm hnd2.2.2.2.1.2.1
    have hv8_ne_vn : v8 ≠ vn := Ne.symm hnd2.2.2.2.2.1.1
    have hvbits_ne_vw : vbits ≠ vw := Ne.symm hnd2.2.2.1.2.2.2.1
    have hvbits_ne_vmax : vbits ≠ vmax := Ne.symm hnd2.2.2.2.1.2.2.1
    have hvshr_ne_vw : vshr ≠ vw := Ne.symm hnd2.2.2.1.2.2.2.2.1
    have hvnot_ne_vw : vnot ≠ vw := Ne.symm hnd2.2.2.1.2.2.2.2.2.1
    have hN2_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_0) (rest := rest) (s := s) (w := w)
      ⟨hfr0sB ▸ hnf, by show fr0s.body.blocks[2]? = _; rw [hfr0sB]; exact hnb2, hSt2 0 _ rfl, rfl⟩
      (by rw [hfwV]; show fr0s.env[0]? = _; rw [hfr0sEnv]; exact h0_3_0) (by rw [show fr2_0.env.size = fr0s.env.size from rfl, hfr0sSz]; exact hvwLt)
    let fr2_1 := (fr2_0.setVal vw (.int word)).succ
    obtain ⟨heMax, hmaMax⟩ := mapM_args_0_ds (fr := fr2_1) haMax
    subst heMax
    have hmaxB : (bodyOf P maxN).isSome = true := by unfold boundedMaxU256NOk at hmaxOk; cases h : bodyOf P maxN <;> simp [h] at hmaxOk ⊢
    have hN2_1 : Steps P (specHost regionLen creations) I ⟨fr2_1 :: rest⟩ s w
        ⟨(fr2_1.setVal vmax (.int (2 ^ 256 - 1))).succ :: rest⟩ s w :=
      steps_call_body_define
        ⟨hfr0sB ▸ hnf, by show fr0s.body.blocks[2]? = _; rw [hfr0sB]; exact hnb2, hSt2 1 _ rfl, rfl⟩
        hmaMax hmaxB (by rw [succ_setVal_env_size]; exact hfr0sSz ▸ hvmaxLt) hfr0sPend
        (boundedMaxU256N_sound hmaxOk)
    let fr2_2 := (fr2_1.setVal vmax (.int (2 ^ 256 - 1))).succ
    have hN2_2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_2) (rest := rest) (s := s) (w := w)
      ⟨hfr0sB ▸ hnf, by show fr0s.body.blocks[2]? = _; rw [hfr0sB]; exact hnb2, hSt2 2 _ rfl, rfl⟩
      (by rw [hfnV, succ_setVal_env_ne hvmax_ne_1.symm, succ_setVal_env_ne hvw_ne_1.symm]; show fr0s.env[1]? = _; rw [hfr0sEnv]; exact h0_3_1)
      (by rw [succ_setVal_env_size, succ_setVal_env_size]; exact hfr0sSz ▸ hvnLt)
    let fr2_3 := (fr2_2.setVal vn (.int n)).succ
    have hN2_3 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_3) (rest := rest) (s := s) (w := w)
      ⟨hfr0sB ▸ hnf, by show fr0s.body.blocks[2]? = _; rw [hfr0sB]; exact hnb2, hSt2 3 _ rfl, rfl⟩
      (by decide : 8 < 2 ^ 256) (sconstInt?_to_is hc8) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size]; exact hfr0sSz ▸ hv8Lt)
    let fr2_4_raw := (fr2_3.setVal v8 (.int 8)).succ
    have hsz2_4 : fr2_4_raw.env.size = b.values.size := by
      simp only [fr2_4_raw, fr2_3, fr2_2, fr2_1, succ_setVal_env_size]; exact hfr0sSz
    obtain ⟨fr2_4, hfr2_4Eq, h4F, h4B, h4Blk, h4St, h4W, h4Pend, h4R, h4Sz, h4Env, h4Sess, h4Bor, _⟩ :=
      frame_seal_ds (fr := fr2_4_raw) (f := gN) (b := b) (blk := 2) (st := 4) (rs := fr2_4_raw.roots) (n := b.values.size)
        (by show fr0s.func = gN; rw [← hfr0sEq]; rfl) hfr0sB rfl rfl rfl hfr0sPend rfl hsz2_4
    have h4_vw : fr2_4.env[vw]? = some (some (.int word)) := by
      rw [h4Env, succ_setVal_env_ne hv8_ne_vw.symm, succ_setVal_env_ne hvn_ne_vw.symm, succ_setVal_env_ne hvmax_ne_vw.symm]
      exact succ_setVal_env_self (fr := fr2_0) (by exact hfr0sSz ▸ hvwLt)
    have h4_vmax : fr2_4.env[vmax]? = some (some (.int (2 ^ 256 - 1))) := by
      rw [h4Env, succ_setVal_env_ne hv8_ne_vmax.symm, succ_setVal_env_ne hvn_ne_vmax.symm]
      exact succ_setVal_env_self (fr := fr2_1) (by rw [succ_setVal_env_size]; exact hfr0sSz ▸ hvmaxLt)
    have h4_vn : fr2_4.env[vn]? = some (some (.int n)) := by
      rw [h4Env, succ_setVal_env_ne hv8_ne_vn.symm]
      exact succ_setVal_env_self (fr := fr2_2) (by rw [succ_setVal_env_size, succ_setVal_env_size]; exact hfr0sSz ▸ hvnLt)
    have h4_v8 : fr2_4.env[v8]? = some (some (.int 8)) := by
      rw [h4Env]; exact succ_setVal_env_self (fr := fr2_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size]; exact hfr0sSz ▸ hv8Lt)
    have hN2_4 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_4) (rest := rest) (s := s) (w := w)
      ⟨h4B ▸ hnf, by rw [h4B, h4Blk]; exact hnb2, by rw [h4St]; exact hSt2 4 _ rfl, h4W⟩
      (by rw [hl1V]; exact h4_vn) (by rw [hr1V]; exact h4_v8)
      (by rw [h4B, hl1V]; exact htuN)
      (by
        obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuN
        have hvb : fr2_4.body.values[l1.value]! = vi := by
          rw [h4B, hl1V]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
          simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
          exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
        rw [hvb, binaryValue_u256_mulWrap (by unfold isIntTy; simp [hti, htk]),
          Nat.mod_eq_of_lt (show n * 8 < 2 ^ 256 by omega)])
      (by rw [h4Sz]; exact hvbitsLt)
    let fr2_5 := (fr2_4.setVal vbits (.int ((n * 8 : Nat) : Int))).succ
    have hN2_5 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_5) (rest := rest) (s := s) (w := w)
      ⟨h4B ▸ hnf, by show fr2_4.body.blocks[fr2_4.block]? = _; rw [h4B, h4Blk]; exact hnb2,
       by show nb2.statements[fr2_4.stmt + 1]? = _; rw [h4St]; exact hSt2 5 _ rfl, rfl⟩
      (by rw [hl2V, succ_setVal_env_ne hvbits_ne_vmax.symm]; exact h4_vmax)
      (by rw [hr2V]; exact succ_setVal_env_self (fr := fr2_4) (by rw [h4Sz]; exact hvbitsLt))
      (by show isU256Val P fr2_4.body l2.value = true; rw [h4B, hl2V]; exact htuMax)
      (by
        obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuMax
        have hvb : fr2_5.body.values[l2.value]! = vi := by
          show fr2_4.body.values[l2.value]! = vi
          rw [h4B, hl2V]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
          simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
          exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
        rw [hvb, binaryValue_u256_shr (by unfold isIntTy; simp [hti, htk]) (by decide) hbitsLt])
      (by rw [succ_setVal_env_size, h4Sz]; exact hvshrLt)
    let fr2_6 := (fr2_5.setVal vshr (.int (((2 ^ 256 - 1) >>> (n * 8) : Nat) : Int))).succ
    have hN2_6 := step_define_u256_bitNot (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_6) (rest := rest) (s := s) (w := w)
      ⟨h4B ▸ hnf, by show fr2_4.body.blocks[fr2_4.block]? = _; rw [h4B, h4Blk]; exact hnb2,
       by show nb2.statements[fr2_4.stmt + 1 + 1]? = _; rw [h4St]; exact hSt2 6 _ rfl, rfl⟩
      (by rw [hu1V]; exact succ_setVal_env_self (fr := fr2_5) (by rw [succ_setVal_env_size, h4Sz]; exact hvshrLt))
      (by show isU256Val P fr2_4.body u1.value = true; rw [h4B, hu1V]; exact htuShr)
      hshrLt (by rw [succ_setVal_env_size, succ_setVal_env_size, h4Sz]; exact hvnotLt)
    let fr2_7 := (fr2_6.setVal vnot (.int ((2 ^ 256 - 1 - ((2 ^ 256 - 1) >>> (n * 8)) : Nat) : Int))).succ
    have hN2_7 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_7) (rest := rest) (s := s) (w := w)
      ⟨h4B ▸ hnf, by show fr2_4.body.blocks[fr2_4.block]? = _; rw [h4B, h4Blk]; exact hnb2,
       by show nb2.statements[fr2_4.stmt + 1 + 1 + 1]? = _; rw [h4St]; exact hSt2 7 _ rfl, rfl⟩
      (by rw [hl3V, succ_setVal_env_ne hvnot_ne_vw.symm, succ_setVal_env_ne hvshr_ne_vw.symm, succ_setVal_env_ne hvbits_ne_vw.symm]; exact h4_vw)
      (by rw [hr3aV]; exact succ_setVal_env_self (fr := fr2_6) (by rw [succ_setVal_env_size, succ_setVal_env_size, h4Sz]; exact hvnotLt))
      (by show isU256Val P fr2_4.body l3a.value = true; rw [h4B, hl3V]; exact htuW)
      (by
        obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuW
        have hvb : fr2_7.body.values[l3a.value]! = vi := by
          show fr2_4.body.values[l3a.value]! = vi
          rw [h4B, hl3V]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
          simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
          exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
        rw [hvb, binaryValue_u256_bitAnd (by unfold isIntTy; simp [hti, htk]) hw (by omega), ← hresEq])
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h4Sz]; exact hvandLt)
    let fr2_8 := (fr2_7.setVal vand (.int (solStringLeadingBytes word n))).succ
    have hN2_8 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_8) (rest := rest) (s := s) (w := w)
      ⟨h4B ▸ hnf, by show fr2_4.body.blocks[fr2_4.block]? = _; rw [h4B, h4Blk]; exact hnb2,
       by show nb2.statements[fr2_4.stmt + 1 + 1 + 1 + 1]? = _; rw [h4St]; exact hSt2 8 _ rfl, rfl⟩
      (by rw [hfoV]; exact succ_setVal_env_self (fr := fr2_7) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h4Sz]; exact hvandLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h4Sz]; exact hvoutLt)
    let fr2_9 := (fr2_8.setVal vout (.int (solStringLeadingBytes word n))).succ
    have ht3Args : ∃ opO, t3.args = #[opO] ∧ opO.value = vout := by
      unfold argVals at ht3A
      cases h : t3.args.toList with
      | nil => simp [h] at ht3A
      | cons o tl => cases tl with
        | cons _ _ => simp [h] at ht3A
        | nil => simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ht3A
                 exact ⟨o, by have := congrArg List.toArray h; simpa using this, ht3A⟩
    obtain ⟨opO, ht3Arr, hopOV⟩ := ht3Args
    have hSt2End : nb2.statements[9]? = none := by rw [← Array.getElem?_toList, hss2]; rfl
    have hG3 := step_goto_one_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_9) (blk := nb2) (tgtBlk := nb3) (tgt := t3) (p0 := p3) (argOp := opO) (val := .int (solStringLeadingBytes word n))
      (rest := rest) (s := s) (w := w)
      (h4B ▸ hnf) (by show fr2_4.body.blocks[fr2_4.block]? = _; rw [h4B, h4Blk]; exact hnb2)
      (by show nb2.statements[fr2_4.stmt + 1 + 1 + 1 + 1 + 1]? = none; rw [h4St]; exact hSt2End) rfl htm2
      (by show fr2_4.body.blocks[t3.block]? = some nb3; rw [h4B, ht3B]; exact hnb3) hp3Arr ht3Arr
      (by rw [hopOV]; exact succ_setVal_env_self (fr := fr2_8) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h4Sz]; exact hvoutLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h4Sz]; exact hp3Lt)
    let fr3_end2 : Frame := { fr2_9.setVal p3 (.int (solStringLeadingBytes word n)) with block := t3.block, stmt := 0, work := [] }
    have hSteps2 : Steps P (specHost regionLen creations) I ⟨fr2_0 :: rest⟩ s w ⟨fr3_end2 :: rest⟩ s w := by
      have h04 : Steps P (specHost regionLen creations) I ⟨fr2_0 :: rest⟩ s w ⟨fr2_4 :: rest⟩ s w := by
        rw [← hfr2_4Eq]
        exact .step hN2_0 (hN2_1.trans (.step hN2_2 (.single hN2_3)))
      exact h04.trans (.step hN2_4 (.step hN2_5 (.step hN2_6 (.step hN2_7 (.step hN2_8 (.single hG3))))))
    refine ⟨hoRet, hresLt, fr0, s, w, fr3_end2, hEnt,
      .step hN0_0 (.step hN0_1 (.step hN0_2 (.step hBrN hSteps2))),
      atReturn_some_ds (fr := fr3_end2) (blk := nb3) (rr := r3)
        (by simp only [fr3_end2, fr2_9, fr2_8, fr2_7, fr2_6, fr2_5, Frame.setVal, Frame.succ, h4B]; exact hnf)
        (by simp only [fr3_end2, fr2_9, fr2_8, fr2_7, fr2_6, fr2_5, Frame.setVal, Frame.succ, h4B, ht3B, hnb3])
        hSt3End htm3 rfl
        (by simp only [fr3_end2, fr2_9, fr2_8, fr2_7, fr2_6, fr2_5, Frame.setVal, Frame.succ, h4Sess, fr2_4_raw, fr2_3, fr2_2, fr2_1, fr2_0, hfr0sSess, fr0_3, fr0_2, fr0_1, fr0, frame0])
        (by simp only [fr3_end2, fr2_9, fr2_8, fr2_7, fr2_6, fr2_5, Frame.setVal, Frame.succ, h4Bor, fr2_4_raw, fr2_3, fr2_2, fr2_1, fr2_0, hfr0sBor, fr0_3, fr0_2, fr0_1, fr0, frame0])
        (by simp only [fr3_end2, hr3V]; exact setVal_env_self (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h4Sz]; exact hp3Lt))⟩

theorem wordCount_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    {n : Nat}
    (hok : wordCountOk P S.module gU gN = true)
    (hn : n + 31 < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    o = .ret [.int 256 (wordCount n)] st ∧
    wordCount n < 2 ^ 251 ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int (wordCount n)) s w := by
  have hwcLt : wordCount n < 2 ^ 251 := by unfold wordCount; omega
  unfold wordCountOk at hok
  split at hok; swap; · cases hok
  rename_i v0 b1 f b hus huf hbn
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vAdd a0 vDz aDz bidBad bidOk hb1B hb1T
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hrest
  obtain ⟨ha0, haDz, hvDzAdd, hrest2⟩ := hrest
  subst a0 aDz
  split at hrest2; swap; · cases hrest2
  rename_i bOk nb0 hbOk hnb0
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest2
  obtain ⟨hbOkP, hrest3⟩ := hrest2
  split at hrest3; swap; · cases hrest3
  rename_i vDiv aAdd rDiv hbOkB hbOkT
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hrest3
  obtain ⟨haAdd, hrDiv, _, hnb0Ok⟩ := hrest3
  subst aAdd rDiv
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 vf f0 sid1 v31 c31 sid2 vA l1 r1 sid3 v32 c32 sid4 vD l2 r2 rr hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, and_assoc] at hnb0Ok
  obtain ⟨hvfLt, hv31Lt, hvALt, hv32Lt, hvDLt, hv31f, hv32A, htuF, _, htuA, _,
    hf0V, hc31, hl1V, hr1V, hc32, hl2V, hr2V, hrrV⟩ := hnb0Ok
  -- U side
  obtain ⟨fU, env0, hfU, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  rw [huf] at hfU; cases hfU
  have henv0 : env0 = ({} : HEnv).insert v0 (.int 256 n) := by
    simp [bindVals] at hbind; obtain ⟨_, h1⟩ := hbind; cases h1; rfl
  subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨env1, hbv1, hbm2⟩ := hbody_step_ok_ds (vals := [.int 256 (n + 31)]) (st1 := st) hbm1 (by
    simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar,
      Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits,
      Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap]; omega)
  have henv1 := bindVals_one_eq hbv1; subst henv1
  obtain ⟨env2, hbv2, hbm3⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st) hbm2 (by
    simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval])
  have henv2 := bindVals_one_eq hbv2; subst henv2
  have hbo1 := hbody_nil_eq hbm3; subst hbo1
  have hblksOk := hblocks_br_next_ds (cond := false) hb1T (by simp [evalOp]) hres1
  simp only [Bool.false_eq_true, ↓reduceIte] at hblksOk
  obtain ⟨boOk, hbmOk, hresOk⟩ := hblocks_step_body hbOk hbOkP hblksOk
  rw [hbOkB] at hbmOk
  obtain ⟨env3, hbv3, hbmOk2⟩ := hbody_step_ok_ds (vals := [.int 256 ((n + 31) / 32)]) (st1 := st) hbmOk (by
    have hdivLt : (n + 31) / 32 < 2 ^ 256 := by omega
    simp only [stepInst, evalOp, env_get_ne hvDzAdd, Std.TreeMap.getElem?_insert_self,
      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, 
      bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rfl)
  have henv3 := bindVals_one_eq hbv3; subst henv3
  have hboOk := hbody_nil_eq hbmOk2; subst hboOk
  dsimp only at hresOk
  have hoRet : o = .ret [.int 256 (wordCount n)] st := by
    unfold wordCount
    refine hblocks_ret_vals_ds hbOkT ?_ hresOk
    simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]
    rfl
  -- N side
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv0Lt : 0 < b.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody1 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .int n) hbn hsb (fun i _ hi => by simp at hi)
  let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define vf (.forward f0)⟩, ⟨sid1, .define v31 (.const c31)⟩,
        ⟨sid2, .define vA (.binary (.add .wrapping) l1 r1)⟩, ⟨sid3, .define v32 (.const c32)⟩,
        ⟨sid4, .define vD (.binary (.div .wrapping) l2 r2)⟩][k]? = some st_k) → nb0.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  have hS0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0) (blk := nb0) (val := .int n) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0 0 _ rfl, rfl⟩
    (by rw [hf0V]; simp [fr0, Frame.setVal, frame0, hv0Lt]) (by simp [fr0, frame0, hvfLt])
  let fr1 := (fr0.setVal vf (.int n)).succ
  have hS1 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr1) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr1, fr0, frame0, hbEnt, hnb0], hSt0 1 _ rfl, rfl⟩
    (by decide : 31 < 2 ^ 256) (sconstInt?_to_is hc31) (by simp [fr1, fr0, frame0, hv31Lt])
  let fr2 := (fr1.setVal v31 (.int 31)).succ
  have hS2 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr2) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr2, fr1, fr0, frame0, hbEnt, hnb0], hSt0 2 _ rfl, rfl⟩
    (by rw [hl1V, succ_setVal_env_ne hv31f.symm]; exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hvfLt]))
    (by rw [hr1V]; exact succ_setVal_env_self (fr := fr1) (by simp [fr1, fr0, frame0, hv31Lt]))
    (by rw [hl1V]; exact htuF)
    (by
      obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuF
      have hvb : fr2.body.values[l1.value]! = vi := by
        show b.values[l1.value]! = vi; rw [hl1V]
        simp only [Array.getElem!_eq_getD, Array.getD]
        have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
        simp [hlt, Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)]
      rw [hvb, binaryValue_u256_addWrap (by unfold isIntTy; simp [hti, htk]), Nat.mod_eq_of_lt hn])
    (by simp [fr2, fr1, fr0, frame0, hvALt])
  let fr3 := (fr2.setVal vA (.int (n + 31))).succ
  have hS3 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0], hSt0 3 _ rfl, rfl⟩
    (by decide : 32 < 2 ^ 256) (sconstInt?_to_is hc32) (by simp [fr3, fr2, fr1, fr0, frame0, hv32Lt])
  let fr4 := (fr3.setVal v32 (.int 32)).succ
  have hS4 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr4) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0], hSt0 4 _ rfl, rfl⟩
    (by rw [hl2V, succ_setVal_env_ne hv32A.symm]; exact succ_setVal_env_self (fr := fr2) (by simp [fr2, fr1, fr0, frame0, hvALt]))
    (by rw [hr2V]; exact succ_setVal_env_self (fr := fr3) (by simp [fr3, fr2, fr1, fr0, frame0, hv32Lt]))
    (by rw [hl2V]; exact htuA)
    (by
      obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuA
      have hvb : fr4.body.values[l2.value]! = vi := by
        show b.values[l2.value]! = vi; rw [hl2V]
        simp only [Array.getElem!_eq_getD, Array.getD]
        have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
        simp [hlt, Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)]
      rw [hvb, binaryValue_u256_divWrap (by unfold isIntTy; simp [hti, htk]) hn (by decide)])
    (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hvDLt])
  have hStEnd : nb0.statements[5]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  refine ⟨hoRet, hwcLt, fr0, s, w, (fr4.setVal vD (.int (wordCount n))).succ, hEnt,
    .step hS0 (.step hS1 (.step hS2 (.step hS3 (.single hS4)))),
    atReturn_some_ds (blk := nb0) (rr := rr) (hnf) (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0])
      (hStEnd) htm0 rfl (rfl) (rfl)
      (by rw [hrrV]; exact succ_setVal_env_self (fr := fr4) (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hvDLt]))⟩

theorem panicFrom_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    {code : Nat}
    (hok : panicFromOk P S.module gU gN = true)
    (hcode : code < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 code] st o) :
    o = .ret [.agg [.int 256 code]] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.int code] #[] rest s w (.agg #[.int code]) s w := by
  unfold panicFromOk at hok
  split at hok; swap; · cases hok
  rename_i v0 b1 b hus hbn
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vP pTy pTy' a0 rP nb0 hb1B hb1T hnb0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hrest
  obtain ⟨ha0, hrP, hsing, hpTyEq, _, hnb0Ok⟩ := hrest
  subst a0 rP pTy'
  have ⟨sName, hpEq, hlu⟩ : ∃ sName, pTy = .struct sName ∧ S.module.structs.lookup sName = some [.int 256] := by
    unfold isSingleI256Struct at hsing
    cases pTy with | struct s => simp at hsing; exact ⟨s, rfl, hsing⟩ | _ => simp at hsing
  subst hpEq
  obtain ⟨fU, env0, _, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 : env0 = ({} : HEnv).insert v0 (.int 256 code) := by
    simp [bindVals] at hbind; obtain ⟨_, h1⟩ := hbind; cases h1; rfl
  subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨env1, hbv1, hbm2⟩ := hbody_step_ok_ds (vals := [.agg [.int 256 code]]) (st1 := st) hbm1 (by
    simp [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, 
      Fe.Sonatina.H.HSection.ctx, Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, 
      Fe.Sonatina.Ty.fieldTys, hlu, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.H.Val.fitsIn,
      Fe.Sonatina.H.widths]; simpa using hcode)
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hbo1 := hbody_nil_eq hbm2; subst hbo1
  have hoRet : o = .ret [.agg [.int 256 code]] st := hblocks_ret_vals_ds hb1T (by simp [evalOp]) hres1
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv0Lt : 0 < b.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody1 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .int code) hbn hsb (fun i _ hi => by simp at hi)
  let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int code)
  split at hnb0Ok
  · rename_i sid0 vf f0 sid1 vAgg tyA flds rr hss0 htm0
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb0Ok
    obtain ⟨hvfLt, hvAggLt, hf0V, hfldsV, hrrV⟩ := hnb0Ok
    have hf0Eq : ∃ o0, flds = #[o0] ∧ o0.value = vf := by
      unfold argVals at hfldsV; cases h : flds.toList with | nil => simp [h] at hfldsV | cons o0 tl =>
      cases tl with | cons _ _ => simp [h] at hfldsV | nil =>
      simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfldsV
      exact ⟨o0, by have := congrArg List.toArray h; simpa using this, hfldsV⟩
    obtain ⟨o0, hfldsArr, ho0V⟩ := hf0Eq
    have hS0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr0) (blk := nb0) (val := .int code) (rest := rest) (s := s) (w := w)
      ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], by rw [← Array.getElem?_toList, hss0]; rfl, rfl⟩
      (by rw [hf0V]; simp [fr0, Frame.setVal, frame0, hv0Lt]) (by simp [fr0, frame0, hvfLt])
    let fr1 := (fr0.setVal vf (.int code)).succ
    have hS1 := step_define_aggMake (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1) (blk := nb0) (vals := #[.int code]) (rest := rest) (s := s) (w := w)
      ⟨hnf, by simp [fr1, fr0, frame0, hbEnt, hnb0], by rw [← Array.getElem?_toList, hss0]; rfl, rfl⟩
      (by rw [hfldsArr, Array.mapM_eq_mapM_toList]; simp [Frame.value, ho0V, fr1, fr0, Frame.setVal, frame0, hvfLt])
      (by simp [fr1, fr0, frame0, hvAggLt])
    refine ⟨hoRet, fr0, s, w, (fr1.setVal vAgg (.agg #[.int code])).succ, hEnt, .step hS0 (.single hS1),
      atReturn_some_ds (blk := nb0) (rr := rr) (hnf) (by simp [fr1, fr0, frame0, hbEnt, hnb0])
        (by rw [← Array.getElem?_toList, hss0]; rfl) htm0 rfl (rfl) (rfl)
        (by rw [hrrV]; exact succ_setVal_env_self (fr := fr1) (by simp [fr1, fr0, frame0, hvAggLt]))⟩
  · rename_i sid0 vAgg tyA flds rr hss0 htm0
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb0Ok
    obtain ⟨hvAggLt, hfldsV, hrrV⟩ := hnb0Ok
    have hf0Eq : ∃ o0, flds = #[o0] ∧ o0.value = 0 := by
      unfold argVals at hfldsV; cases h : flds.toList with | nil => simp [h] at hfldsV | cons o0 tl =>
      cases tl with | cons _ _ => simp [h] at hfldsV | nil =>
      simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfldsV
      exact ⟨o0, by have := congrArg List.toArray h; simpa using this, hfldsV⟩
    obtain ⟨o0, hfldsArr, ho0V⟩ := hf0Eq
    have hS0 := step_define_aggMake (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr0) (blk := nb0) (vals := #[.int code]) (rest := rest) (s := s) (w := w)
      ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], by rw [← Array.getElem?_toList, hss0]; rfl, rfl⟩
      (by rw [hfldsArr, Array.mapM_eq_mapM_toList]; simp [Frame.value, ho0V, fr0, Frame.setVal, frame0, hv0Lt])
      (by simp [fr0, frame0, hvAggLt])
    refine ⟨hoRet, fr0, s, w, (fr0.setVal vAgg (.agg #[.int code])).succ, hEnt, .single hS0,
      atReturn_some_ds (blk := nb0) (rr := rr) (hnf) (by simp [fr0, frame0, hbEnt, hnb0])
        (by rw [← Array.getElem?_toList, hss0]; rfl) htm0 rfl (rfl) (rfl)
        (by rw [hrrV]; exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hvAggLt]))⟩
  · cases hnb0Ok

private theorem argsRelB_panic34 {G : W} {s : InterpState} {revU : String} {revN : FuncId} :
    ArgsRelB G s (panicRevertRec revU revN) #[.agg #[.int 34]] #[] [.agg [.int 256 34]] := by
  refine ⟨rfl, rfl, ?_, by simp [EffectsOk]⟩
  intro j p x hp hx
  cases j with
  | zero =>
    simp only [panicRevertRec, List.getElem?_cons_zero, Option.some.injEq] at hp hx
    subst hp hx
    refine ⟨.agg #[.int 34], rfl, ?_⟩
    simp [ValRel, FieldsRel]; decide
  | succ _ => simp [panicRevertRec] at hp

private theorem guard_some_ds {α : Type} {c : Bool} {k : Option α} {x : α}
    (h : (if (!c) = true then none else k) = some x) : c = true ∧ k = some x := by
  cases hc : c with
  | false => simp [hc] at h
  | true => simp [hc] at h; exact ⟨rfl, h⟩

theorem guard_jp_ds {α : Type} {c : Bool} {f : Unit → Option α} {x : α}
    (h : (have __do_jp := f; if (!c) = true then (do let __r ← none; __do_jp __r) else __do_jp ()) = some x) :
    c = true ∧ f () = some x := by
  cases hc : c with
  | false => simp [hc] at h
  | true => simp [hc] at h; exact ⟨rfl, h⟩

private theorem match_param_i256 {α : Type} {ps : List (Nat × Fe.Sonatina.Ty)} {f : Nat → Option α} {x : α}
    (h : (match ps with | [(v0, .int 256)] => f v0 | _ => none) = some x) :
    ∃ v0, ps = [(v0, .int 256)] ∧ f v0 = some x := by
  rcases ps with _ | ⟨⟨v0, ty⟩, _ | _⟩
  · cases h
  · cases ty with
    | int w =>
      by_cases hw : w = 256
      · subst hw; exact ⟨v0, rfl, h⟩
      · simp [hw] at h
    | _ => simp only at h; cases h
  · simp only at h; cases h

private theorem match_b1_storedLen {α : Type} {body : List HStmt} {term : HTerm}
    {f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option α} {x : α}
    (h : (match body, term with
      | [⟨[(vBit, .int 256)], .base (.bin .and (.var a0) (.imm 256 1))⟩,
         ⟨[(vLong, .int 1)], .base (.cmp .eq (.var aBit) (.imm 256 1))⟩],
        .base (.br (.var aLong) bidLong bidShort) => f vBit a0 vLong aBit aLong bidLong bidShort
      | _, _ => none) = some x) :
    ∃ vBit a0 vLong aBit aLong bidLong bidShort,
      body = [⟨[(vBit, .int 256)], .base (.bin .and (.var a0) (.imm 256 1))⟩,
              ⟨[(vLong, .int 1)], .base (.cmp .eq (.var aBit) (.imm 256 1))⟩] ∧
      term = .base (.br (.var aLong) bidLong bidShort) ∧
      f vBit a0 vLong aBit aLong bidLong bidShort = some x := by
  split at h
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, h⟩
  · cases h

private theorem match_bJoin_storedLen {α : Type} {phis : List Fe.Sonatina.Phi} {body : List HStmt} {term : HTerm}
    {f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option α} {x : α}
    (h : (match phis, body, term with
      | [⟨vLen, .int 256, [(.var q1, p1), (.var q2, p2)]⟩],
        [⟨[(vLt, .int 1)], .base (.cmp .lt (.var aLen) (.imm 256 32))⟩,
         ⟨[(vBad, .int 1)], .base (.cmp .eq (.var aLong') (.var aLt))⟩],
        .base (.br (.var aBad) bidBad bidOk) =>
          f vLen q1 p1 q2 p2 vLt aLen vBad aLong' aLt aBad bidBad bidOk
      | _, _, _ => none) = some x) :
    ∃ vLen q1 p1 q2 p2 vLt aLen vBad aLong' aLt aBad bidBad bidOk,
      phis = [⟨vLen, .int 256, [(.var q1, p1), (.var q2, p2)]⟩] ∧
      body = [⟨[(vLt, .int 1)], .base (.cmp .lt (.var aLen) (.imm 256 32))⟩,
              ⟨[(vBad, .int 1)], .base (.cmp .eq (.var aLong') (.var aLt))⟩] ∧
      term = .base (.br (.var aBad) bidBad bidOk) ∧
      f vLen q1 p1 q2 p2 vLt aLen vBad aLong' aLt aBad bidBad bidOk = some x := by
  split at h
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, h⟩
  · cases h

private theorem storedLen_nReachNb3 {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gN : FuncId} {b : Body}
    {nb0 nb1 nb2 nb3 : Block} {fr0_6 : Frame} {rest : List Frame} {s : InterpState} {w : World}
    {slot0 vil p3 : Nat} {cnd0 : Fe.IR.Operand} {tT0 tF0 : Fe.IR.Successor} {isLong : Bool} {lenVal : Nat}
    (hnf : NoFlags b) (hnb0 : b.blocks[0]? = some nb0) (hnb1 : b.blocks[1]? = some nb1)
    (hnb2 : b.blocks[2]? = some nb2) (hnb3 : b.blocks[3]? = some nb3)
    (hp1 : nb1.params = #[]) (hp2 : nb2.params = #[]) (hp3Arr : nb3.params = #[p3])
    (hSt0End : nb0.statements[6]? = none) (htm0 : nb0.terminator = .branch cnd0 tT0 tF0)
    (hcnd0V : cnd0.value = vil) (htT0B : tT0.block = 1) (htT0A : tT0.args = #[])
    (htF0B : tF0.block = 2) (htF0A : tF0.args = #[])
    (h06Func : fr0_6.func = gN) (h06B : fr0_6.body = b) (h06Blk : fr0_6.block = 0)
    (h06St : fr0_6.stmt = 6) (h06W : fr0_6.work = []) (h06Pend : fr0_6.pending = none)
    (h06Sess : fr0_6.sessions = #[]) (h06Bor : fr0_6.borrows = #[])
    (h06Sz : fr0_6.env.size = b.values.size)
    (h06_0 : fr0_6.env[0]? = some (some (.int slot0)))
    (h06_il : fr0_6.env[vil]? = some (some (.bool isLong)))
    (hslot : slot0 < 2 ^ 256) (hp3Lt : p3 < b.values.size) (hneP3Il : vil ≠ p3)
    (hlenDef : lenVal = if isLong then slot0 / 2 else (slot0 &&& 255) / 2)
    (hnb1Ok : (match nb1.statements.toList, nb1.terminator with
      | [⟨_, .define vf0 (.forward f0)⟩, ⟨_, .define v2 (.const c2)⟩,
         ⟨_, .define vd (.binary (.div .wrapping) l1 r1)⟩, ⟨_, .define vdf (.forward fd)⟩], .goto t =>
        vf0 < b.values.size && v2 < b.values.size && vd < b.values.size && vdf < b.values.size &&
        [0, vil, vf0, v2, vd, vdf].Nodup &&
        isU256Val P b vf0 && isU256Val P b v2 && isU256Val P b vd &&
        f0.value == 0 && sconstInt? P c2 == some 2 && l1.value == vf0 && r1.value == v2 &&
        fd.value == vd && t.block == 3 && argVals t.args == [vdf]
      | _, _ => false) = true)
    (hnb2Ok : (match nb2.statements.toList, nb2.terminator with
      | [⟨_, .define vf0 (.forward f0)⟩, ⟨_, .define v255 (.const c255)⟩,
         ⟨_, .define va (.binary .bitAnd l1 r1)⟩, ⟨_, .define v2 (.const c2)⟩,
         ⟨_, .define vd (.binary (.div .wrapping) l2 r2)⟩, ⟨_, .define vdf (.forward fd)⟩], .goto t =>
        vf0 < b.values.size && v255 < b.values.size && va < b.values.size &&
        v2 < b.values.size && vd < b.values.size && vdf < b.values.size &&
        [0, vil, vf0, v255, va, v2, vd, vdf].Nodup &&
        isU256Val P b vf0 && isU256Val P b v255 && isU256Val P b va && isU256Val P b v2 && isU256Val P b vd &&
        f0.value == 0 && sconstInt? P c255 == some 255 && l1.value == vf0 && r1.value == v255 &&
        sconstInt? P c2 == some 2 && l2.value == va && r2.value == v2 &&
        fd.value == vd && t.block == 3 && argVals t.args == [vdf]
      | _, _ => false) = true) :
    ∃ fr3_0 : Frame,
      fr3_0.func = gN ∧ fr3_0.body = b ∧ fr3_0.block = 3 ∧ fr3_0.stmt = 0 ∧
      fr3_0.work = [] ∧ fr3_0.pending = none ∧ fr3_0.sessions = #[] ∧ fr3_0.borrows = #[] ∧
      fr3_0.env.size = b.values.size ∧
      fr3_0.env[vil]? = some (some (.bool isLong)) ∧
      fr3_0.env[p3]? = some (some (.int lenVal)) ∧
      Steps P (specHost regionLen creations) I ⟨fr0_6 :: rest⟩ s w ⟨fr3_0 :: rest⟩ s w := by
  cases his : isLong
  · have hlenEq : lenVal = (slot0 &&& 255) / 2 := by simp [hlenDef, his]
    rw [hlenEq]
    split at hnb2Ok; swap; · cases hnb2Ok
    rename_i sid2_0 vf02 f02 sid2_1 v255 c255 sid2_2 va l2a r2a sid2_3 v2 c2 sid2_4 vd l2d r2d sid2_5 vdf fd t3 hss2 htm2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb2Ok
    obtain ⟨hvf02Lt, hv255Lt, hvaLt, hv2Lt, hvdLt, hvdfLt, hnd2, htuF02, _, htuA2, _, _,
      hf02V, hc255, hl2aV, hr2aV, hc2, hl2dV, hr2dV, hfdV, ht3B, ht3A⟩ := hnb2Ok
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd2
    have hBr : StepTo P (specHost regionLen creations) I ⟨fr0_6 :: rest⟩ s w
        ⟨{ fr0_6 with block := 2, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_6) (blk := nb0) (tgtBlk := nb2) (cnd := cnd0) (tT := tT0) (tF := tF0) (cond := false)
        (rest := rest) (s := s) (w := w)
        (h06B ▸ hnf) (by rw [h06B, h06Blk]; exact hnb0) (by rw [h06St]; exact hSt0End) h06W htm0
        (by rw [hcnd0V, ← his]; exact h06_il) (by simp [h06B, htF0B, hnb2]) hp2 (by simp [htF0A])
      simpa [htF0B] using h
    let fr2_0 : Frame := { fr0_6 with block := 2, stmt := 0, work := [] }
    have hSt2 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid2_0, .define vf02 (.forward f02)⟩, ⟨sid2_1, .define v255 (.const c255)⟩,
          ⟨sid2_2, .define va (.binary .bitAnd l2a r2a)⟩, ⟨sid2_3, .define v2 (.const c2)⟩,
          ⟨sid2_4, .define vd (.binary (.div .wrapping) l2d r2d)⟩, ⟨sid2_5, .define vdf (.forward fd)⟩][k]? = some st_k) →
        nb2.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss2]; exact hk
    have hS0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_0) (rest := rest) (s := s) (w := w)
      ⟨h06B ▸ hnf, by show fr0_6.body.blocks[2]? = _; rw [h06B]; exact hnb2, hSt2 0 _ rfl, rfl⟩
      (by rw [hf02V]; exact h06_0) (by rw [h06Sz]; exact hvf02Lt)
    let fr2_1 := (fr2_0.setVal vf02 (.int slot0)).succ
    have hS1 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_1) (rest := rest) (s := s) (w := w)
      ⟨h06B ▸ hnf, by show fr0_6.body.blocks[2]? = _; rw [h06B]; exact hnb2, hSt2 1 _ rfl, rfl⟩
      (by decide : 255 < 2 ^ 256) (sconstInt?_to_is hc255) (by rw [succ_setVal_env_size, h06Sz]; exact hv255Lt)
    let fr2_2 := (fr2_1.setVal v255 (.int 255)).succ
    have hS2 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_2) (rest := rest) (s := s) (w := w)
      ⟨h06B ▸ hnf, by show fr0_6.body.blocks[2]? = _; rw [h06B]; exact hnb2, hSt2 2 _ rfl, rfl⟩
      (by rw [hl2aV, succ_setVal_env_ne hnd2.2.2.1.1]; exact succ_setVal_env_self (fr := fr2_0) (by rw [h06Sz]; exact hvf02Lt))
      (by rw [hr2aV]; exact succ_setVal_env_self (fr := fr2_1) (by rw [succ_setVal_env_size, h06Sz]; exact hv255Lt))
      (by show isU256Val P fr0_6.body l2a.value = true; rw [h06B, hl2aV]; exact htuF02)
      (by
        obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuF02
        have hvb : fr2_2.body.values[l2a.value]! = vi := by
          show fr0_6.body.values[l2a.value]! = vi; rw [h06B, hl2aV]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
          simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
          exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
        rw [hvb, binaryValue_u256_bitAnd (by unfold isIntTy; simp [hti, htk]) hslot (by decide)])
      (by rw [succ_setVal_env_size, succ_setVal_env_size, h06Sz]; exact hvaLt)
    let fr2_3_raw := (fr2_2.setVal va (.int ((slot0 &&& 255 : Nat) : Int))).succ
    obtain ⟨fr2_3, hfr2_3Eq, _, h23B, h23Blk, h23St, h23W, h23Pend, _, h23Sz, h23Env, _, _, _⟩ :=
      frame_seal_ds (fr := fr2_3_raw) (f := gN) (b := b) (blk := 2) (st := 3) (rs := fr2_3_raw.roots) (n := b.values.size)
        h06Func h06B rfl rfl rfl h06Pend rfl (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h06Sz])
    have hS3 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_3) (rest := rest) (s := s) (w := w)
      ⟨h23B ▸ hnf, by rw [h23B, h23Blk]; exact hnb2, by rw [h23St]; exact hSt2 3 _ rfl, h23W⟩
      (by decide : 2 < 2 ^ 256) (sconstInt?_to_is hc2) (by rw [h23Sz]; exact hv2Lt)
    let fr2_4 := (fr2_3.setVal v2 (.int 2)).succ
    have hloLt : (slot0 &&& 255) < 2 ^ 256 := Nat.and_lt_two_pow slot0 (by decide)
    have hS4 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_4) (rest := rest) (s := s) (w := w)
      ⟨h23B ▸ hnf, by show fr2_3.body.blocks[fr2_3.block]? = _; rw [h23B, h23Blk]; exact hnb2,
       by show nb2.statements[fr2_3.stmt + 1]? = _; rw [h23St]; exact hSt2 4 _ rfl, rfl⟩
      (by rw [hl2dV, succ_setVal_env_ne hnd2.2.2.2.2.1.1, h23Env]; exact succ_setVal_env_self (fr := fr2_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h06Sz]; exact hvaLt))
      (by rw [hr2dV]; exact succ_setVal_env_self (fr := fr2_3) (by rw [h23Sz]; exact hv2Lt))
      (by show isU256Val P fr2_3.body l2d.value = true; rw [h23B, hl2dV]; exact htuA2)
      (by
        obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuA2
        have hvb : fr2_4.body.values[l2d.value]! = vi := by
          show fr2_3.body.values[l2d.value]! = vi; rw [h23B, hl2dV]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
          simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
          exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
        rw [hvb, binaryValue_u256_divWrap (by unfold isIntTy; simp [hti, htk]) hloLt (by decide)])
      (by rw [succ_setVal_env_size, h23Sz]; exact hvdLt)
    let fr2_5 := (fr2_4.setVal vd (.int (((slot0 &&& 255) / 2 : Nat) : Int))).succ
    have hS5 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_5) (rest := rest) (s := s) (w := w)
      ⟨h23B ▸ hnf, by show fr2_3.body.blocks[fr2_3.block]? = _; rw [h23B, h23Blk]; exact hnb2,
       by show nb2.statements[fr2_3.stmt + 1 + 1]? = _; rw [h23St]; exact hSt2 5 _ rfl, rfl⟩
      (by rw [hfdV]; exact succ_setVal_env_self (fr := fr2_4) (by rw [succ_setVal_env_size, h23Sz]; exact hvdLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, h23Sz]; exact hvdfLt)
    let fr2_6 := (fr2_5.setVal vdf (.int (((slot0 &&& 255) / 2 : Nat) : Int))).succ
    have ht3Args : ∃ opD, t3.args = #[opD] ∧ opD.value = vdf := by
      unfold argVals at ht3A; cases h : t3.args.toList with | nil => simp [h] at ht3A | cons o tl =>
      cases tl with | cons _ _ => simp [h] at ht3A | nil =>
      simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ht3A
      exact ⟨o, by have := congrArg List.toArray h; simpa using this, ht3A⟩
    obtain ⟨opD, ht3Arr, hopDV⟩ := ht3Args
    have hSt2End : nb2.statements[6]? = none := by rw [← Array.getElem?_toList, hss2]; rfl
    have hG3 := step_goto_one_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_6) (blk := nb2) (tgtBlk := nb3) (tgt := t3) (p0 := p3) (argOp := opD) (val := .int (((slot0 &&& 255) / 2 : Nat) : Int))
      (rest := rest) (s := s) (w := w)
      (h23B ▸ hnf) (by show fr2_3.body.blocks[fr2_3.block]? = _; rw [h23B, h23Blk]; exact hnb2)
      (by show nb2.statements[fr2_3.stmt + 1 + 1 + 1]? = none; rw [h23St]; exact hSt2End) rfl htm2
      (by show fr2_3.body.blocks[t3.block]? = some nb3; rw [h23B, ht3B]; exact hnb3) hp3Arr ht3Arr
      (by rw [hopDV]; exact succ_setVal_env_self (fr := fr2_5) (by rw [succ_setVal_env_size, succ_setVal_env_size, h23Sz]; exact hvdfLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h23Sz]; exact hp3Lt)
    have hSteps03 : Steps P (specHost regionLen creations) I ⟨fr0_6 :: rest⟩ s w ⟨fr2_3 :: rest⟩ s w := by
      rw [← hfr2_3Eq]; exact .step hBr (.step hS0 (.step hS1 (.single hS2)))
    refine ⟨{ fr2_6.setVal p3 (.int (((slot0 &&& 255) / 2 : Nat) : Int)) with block := t3.block, stmt := 0, work := [] },
      by show fr2_3.func = gN; rw [← hfr2_3Eq]; exact h06Func, h23B, ht3B, rfl, rfl, h23Pend,
      by show fr2_3.sessions = #[]; rw [← hfr2_3Eq]; exact h06Sess,
      by show fr2_3.borrows = #[]; rw [← hfr2_3Eq]; exact h06Bor,
      by simp [fr2_6, fr2_5, fr2_4, h23Sz], ?_, ?_, hSteps03.trans (.step hS3 (.step hS4 (.step hS5 (.single hG3))))⟩
    · rw [setVal_env_ne hneP3Il, succ_setVal_env_ne hnd2.2.1.2.2.2.2.2,
        succ_setVal_env_ne hnd2.2.1.2.2.2.2.1, succ_setVal_env_ne hnd2.2.1.2.2.2.1,
        h23Env, succ_setVal_env_ne hnd2.2.1.2.2.1, succ_setVal_env_ne hnd2.2.1.2.1,
        succ_setVal_env_ne hnd2.2.1.1]
      simpa [his] using h06_il
    · exact setVal_env_self (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h23Sz]; exact hp3Lt)
  · have hlenEq : lenVal = slot0 / 2 := by simp [hlenDef, his]
    rw [hlenEq]
    split at hnb1Ok; swap; · cases hnb1Ok
    rename_i sid1_0 vf01 f01 sid1_1 v2 c2 sid1_2 vd l1d r1d sid1_3 vdf fd t3 hss1 htm1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb1Ok
    obtain ⟨hvf01Lt, hv2Lt, hvdLt, hvdfLt, hnd1, htuF01, _, _, hf01V, hc2, hl1dV, hr1dV, hfdV, ht3B, ht3A⟩ := hnb1Ok
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd1
    have hBr : StepTo P (specHost regionLen creations) I ⟨fr0_6 :: rest⟩ s w
        ⟨{ fr0_6 with block := 1, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_6) (blk := nb0) (tgtBlk := nb1) (cnd := cnd0) (tT := tT0) (tF := tF0) (cond := true)
        (rest := rest) (s := s) (w := w)
        (h06B ▸ hnf) (by rw [h06B, h06Blk]; exact hnb0) (by rw [h06St]; exact hSt0End) h06W htm0
        (by rw [hcnd0V, ← his]; exact h06_il) (by simp [h06B, htT0B, hnb1]) hp1 (by simp [htT0A])
      simpa [htT0B] using h
    let fr1_0 : Frame := { fr0_6 with block := 1, stmt := 0, work := [] }
    have hSt1 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid1_0, .define vf01 (.forward f01)⟩, ⟨sid1_1, .define v2 (.const c2)⟩,
          ⟨sid1_2, .define vd (.binary (.div .wrapping) l1d r1d)⟩, ⟨sid1_3, .define vdf (.forward fd)⟩][k]? = some st_k) →
        nb1.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss1]; exact hk
    have hS0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1_0) (rest := rest) (s := s) (w := w)
      ⟨h06B ▸ hnf, by show fr0_6.body.blocks[1]? = _; rw [h06B]; exact hnb1, hSt1 0 _ rfl, rfl⟩
      (by rw [hf01V]; exact h06_0) (by rw [h06Sz]; exact hvf01Lt)
    let fr1_1 := (fr1_0.setVal vf01 (.int slot0)).succ
    have hS1 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1_1) (rest := rest) (s := s) (w := w)
      ⟨h06B ▸ hnf, by show fr0_6.body.blocks[1]? = _; rw [h06B]; exact hnb1, hSt1 1 _ rfl, rfl⟩
      (by decide : 2 < 2 ^ 256) (sconstInt?_to_is hc2) (by rw [succ_setVal_env_size, h06Sz]; exact hv2Lt)
    let fr1_2 := (fr1_1.setVal v2 (.int 2)).succ
    have hS2 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1_2) (rest := rest) (s := s) (w := w)
      ⟨h06B ▸ hnf, by show fr0_6.body.blocks[1]? = _; rw [h06B]; exact hnb1, hSt1 2 _ rfl, rfl⟩
      (by rw [hl1dV, succ_setVal_env_ne hnd1.2.2.1.1]; exact succ_setVal_env_self (fr := fr1_0) (by rw [h06Sz]; exact hvf01Lt))
      (by rw [hr1dV]; exact succ_setVal_env_self (fr := fr1_1) (by rw [succ_setVal_env_size, h06Sz]; exact hv2Lt))
      (by show isU256Val P fr0_6.body l1d.value = true; rw [h06B, hl1dV]; exact htuF01)
      (by
        obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuF01
        have hvb : fr1_2.body.values[l1d.value]! = vi := by
          show fr0_6.body.values[l1d.value]! = vi; rw [h06B, hl1dV]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
          simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
          exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
        rw [hvb, binaryValue_u256_divWrap (by unfold isIntTy; simp [hti, htk]) hslot (by decide)])
      (by rw [succ_setVal_env_size, succ_setVal_env_size, h06Sz]; exact hvdLt)
    let fr1_3 := (fr1_2.setVal vd (.int ((slot0 / 2 : Nat) : Int))).succ
    have hS3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1_3) (rest := rest) (s := s) (w := w)
      ⟨h06B ▸ hnf, by show fr0_6.body.blocks[1]? = _; rw [h06B]; exact hnb1, hSt1 3 _ rfl, rfl⟩
      (by rw [hfdV]; exact succ_setVal_env_self (fr := fr1_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h06Sz]; exact hvdLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h06Sz]; exact hvdfLt)
    let fr1_4 := (fr1_3.setVal vdf (.int ((slot0 / 2 : Nat) : Int))).succ
    have ht3Args : ∃ opD, t3.args = #[opD] ∧ opD.value = vdf := by
      unfold argVals at ht3A; cases h : t3.args.toList with | nil => simp [h] at ht3A | cons o tl =>
      cases tl with | cons _ _ => simp [h] at ht3A | nil =>
      simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ht3A
      exact ⟨o, by have := congrArg List.toArray h; simpa using this, ht3A⟩
    obtain ⟨opD, ht3Arr, hopDV⟩ := ht3Args
    have hSt1End : nb1.statements[4]? = none := by rw [← Array.getElem?_toList, hss1]; rfl
    have hG3 := step_goto_one_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1_4) (blk := nb1) (tgtBlk := nb3) (tgt := t3) (p0 := p3) (argOp := opD) (val := .int ((slot0 / 2 : Nat) : Int))
      (rest := rest) (s := s) (w := w)
      (h06B ▸ hnf) (by show fr0_6.body.blocks[1]? = _; rw [h06B]; exact hnb1) hSt1End rfl htm1
      (by show fr0_6.body.blocks[t3.block]? = some nb3; rw [h06B, ht3B]; exact hnb3) hp3Arr ht3Arr
      (by rw [hopDV]; exact succ_setVal_env_self (fr := fr1_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h06Sz]; exact hvdfLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h06Sz]; exact hp3Lt)
    refine ⟨{ fr1_4.setVal p3 (.int ((slot0 / 2 : Nat) : Int)) with block := t3.block, stmt := 0, work := [] },
      h06Func, h06B, ht3B, rfl, rfl, h06Pend, h06Sess, h06Bor,
      by simp [fr1_4, fr1_3, fr1_2, fr1_1, fr1_0, h06Sz], ?_, ?_,
      .step hBr (.step hS0 (.step hS1 (.step hS2 (.step hS3 (.single hG3)))))⟩
    · rw [setVal_env_ne hneP3Il, succ_setVal_env_ne hnd1.2.1.2.2.2,
        succ_setVal_env_ne hnd1.2.1.2.2.1, succ_setVal_env_ne hnd1.2.1.2.1,
        succ_setVal_env_ne hnd1.2.1.1]
      simpa [his] using h06_il
    · exact setVal_env_self (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h06Sz]; exact hp3Lt)

private theorem revertError_noRet {S : HSection} {P : Program} {B : Budgets} {r : FnRec}
    {I : ExecutionEnv} {vs : List Fe.Sonatina.H.Val} {st : Fe.Sonatina.H.State}
    {rvs : List Fe.Sonatina.H.Val} {hs' : Fe.Sonatina.H.State}
    (hok : RevertError.revertErrorOk P S.module B r = true)
    (hrun : ExecFunc S I r.symbol vs st (.ret rvs hs')) : False := by
  unfold RevertError.revertErrorOk at hok
  cases horig : r.origin with
  | synthetic _ | heap _ _ _ => simp [horig] at hok
  | body fid nparams unw =>
    cases unw with
    | true => simp [horig] at hok
    | false =>
      rw [horig] at hok; dsimp only at hok
      split at hok; swap; · cases hok
      simp only [Bool.and_eq_true] at hok
      have h1 := hok.2
      cases hu : uSingleBlock? S.module r.symbol with
      | none => simp [hu] at h1
      | some uP =>
        rcases uP with ⟨uParams, b1⟩
        rw [hu] at h1; dsimp only at h1
        have htm : ∃ a3 a4, b1.term = .base (.evmRevert (.var a3) (.var a4)) := by
          split at h1; swap; · cases h1
          rename_i eeU ptrU lenU heq
          cases ht : b1.term with
          | base bt =>
            cases bt with
            | evmRevert o1 o2 =>
              cases o1 with
              | var a3 =>
                cases o2 with
                | var a4 => exact ⟨a3, a4, rfl⟩
                | _ => simp [ht] at heq
              | _ => simp [ht] at heq
            | _ => simp [ht] at heq
          | _ => simp [ht] at heq
        obtain ⟨a3, a4, htm⟩ := htm
        obtain ⟨f, env0, hf, _, _, hb1, hph1, _, hblks⟩ := uSingleBlock_exec hu hrun
        obtain ⟨bo, _, hres⟩ := hblocks_step_body hb1 hph1 hblks
        cases bo with
        | halt out => cases hres
        | cont env2 st2 =>
          rcases hres with ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, _, ho⟩
          · rw [htm] at ht; unfold stepTerm at ht
            cases h1 : evalOp env2 (.var a3) <;> simp only [h1] at ht
            · cases ht
            · cases h2 : evalOp env2 (.var a4) <;> simp only [h2] at ht
              · cases ht
              · split at ht
                · split at ht
                  · split at ht <;> cases ht
                  · cases ht
                · cases ht
          · rw [htm] at ht; unfold stepTerm at ht
            cases h1 : evalOp env2 (.var a3) <;> simp only [h1] at ht
            · cases ht
            · cases h2 : evalOp env2 (.var a4) <;> simp only [h2] at ht
              · cases ht
              · split at ht
                · split at ht
                  · split at ht <;> cases ht
                  · cases ht
                · cases ht
          · cases ho

theorem storedLen_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU revU : String} {gN revN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame} {slot0 : Nat}
    (hok : storedLenOk P S.module gU gN = some (revU, revN))
    (hrel : StRel G s w st)
    (hslot : slot0 < 2 ^ 256)
    (hbud : G.req0 + G.spent + 64 < heapBudget)
    (hrun : ExecFunc S I gU [.int 256 slot0] st o) :
    match solStringStoredLen slot0 with
    | some len =>
      o = .ret [.int 256 len] st ∧
      len < 2 ^ 255 ∧
      (slot0 &&& 1 = 0 → len < 32) ∧
      (slot0 &&& 1 = 1 → 32 ≤ len) ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.int slot0] #[] rest s w (.int len) s w
    | none =>
      ∃ out e, o = .halt out ∧
        ExitsWith P (specHost regionLen creations) I gN #[.int slot0] #[] rest s w e ∧
        OutMatches out e := by
  unfold storedLenOk at hok
  obtain ⟨⟨params, b1⟩, hus, hok1⟩ := Option.bind_eq_some_iff.mp hok
  obtain ⟨f, huf, hok2⟩ := Option.bind_eq_some_iff.mp hok1
  obtain ⟨b, hbn, hok3⟩ := Option.bind_eq_some_iff.mp hok2
  obtain ⟨v0, rfl, hok4⟩ := match_param_i256 hok3
  obtain ⟨hsb7, hok5⟩ := guard_jp_ds hok4
  simp only [Bool.and_eq_true, beq_iff_eq] at hsb7
  obtain ⟨hsb, _⟩ := hsb7
  obtain ⟨vBit, a0, vLong, aBit, aLong, bidLong, bidShort, hb1B, hb1T, hok6⟩ := match_b1_storedLen hok5
  obtain ⟨hb1Eq, hok7⟩ := guard_jp_ds hok6
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb1Eq
  obtain ⟨ha0, haBit, haLong, hvBit0, hvLong0⟩ := hb1Eq
  subst a0 aBit aLong
  obtain ⟨bLong, hbLong, hok8⟩ := Option.bind_eq_some_iff.mp hok7
  obtain ⟨bShort, hbShort, hok9⟩ := Option.bind_eq_some_iff.mp hok8
  obtain ⟨hphLS, hok10⟩ := guard_jp_ds hok9
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hphLS
  obtain ⟨hbLongP, hbShortP⟩ := hphLS
  obtain ⟨⟨bidDivL, vLenL, bidJoinL⟩, hDivL, hok11⟩ := Option.bind_eq_some_iff.mp hok10
  obtain ⟨⟨bidDivS, vLenS, bidJoin⟩, hDivS, hok12⟩ := Option.bind_eq_some_iff.mp hok11
  obtain ⟨hjEqNe, hok13⟩ := guard_jp_ds hok12
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hjEqNe
  obtain ⟨hbidJ, hbidDivNe⟩ := hjEqNe
  subst bidJoinL
  obtain ⟨bJoin, hbJoin, hok14⟩ := Option.bind_eq_some_iff.mp hok13
  obtain ⟨vLen, q1, p1, q2, p2, vLt, aLen, vBad, aLong', aLt, aBad, bidBad, bidOk, hbJoinP, hbJoinB, hbJoinT, hok15⟩ :=
    match_bJoin_storedLen hok14
  obtain ⟨hjCond, hok16⟩ := guard_jp_ds hok15
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hjCond
  obtain ⟨haLen, haLong', haLt, haBad, hndJ, hphiMatch⟩ := hjCond
  subst aLen aLong' aLt aBad
  obtain ⟨bBad, hbBad, hok17⟩ := Option.bind_eq_some_iff.mp hok16
  obtain ⟨bOk, hbOk, hok18⟩ := Option.bind_eq_some_iff.mp hok17
  obtain ⟨hphBO, hok19⟩ := guard_jp_ds hok18
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hphBO
  obtain ⟨hbBadP, hbOkP⟩ := hphBO
  obtain ⟨⟨fromU, revU'⟩, hBadRes, hok20⟩ := Option.bind_eq_some_iff.mp hok19
  obtain ⟨hretOkT, hok21⟩ := guard_jp_ds hok20
  obtain ⟨nb0, hnb0, hok22⟩ := Option.bind_eq_some_iff.mp hok21
  obtain ⟨nb1, hnb1, hok23⟩ := Option.bind_eq_some_iff.mp hok22
  obtain ⟨nb2, hnb2, hok24⟩ := Option.bind_eq_some_iff.mp hok23
  obtain ⟨nb3, hnb3, hok25⟩ := Option.bind_eq_some_iff.mp hok24
  obtain ⟨nb4, hnb4, hok26⟩ := Option.bind_eq_some_iff.mp hok25
  obtain ⟨nb5, hnb5, hok27⟩ := Option.bind_eq_some_iff.mp hok26
  obtain ⟨nb6, hnb6, hok28⟩ := Option.bind_eq_some_iff.mp hok27
  obtain ⟨hnpT, hok29⟩ := guard_jp_ds hok28
  simp only [Bool.and_eq_true, Array.isEmpty_iff, and_assoc] at hnpT
  obtain ⟨hp0, hp1, hp2, hp4, hp5, hp6⟩ := hnpT
  obtain ⟨vIsLong, hnb0R, hok30⟩ := Option.bind_eq_some_iff.mp hok29
  obtain ⟨vLenN, hnb3R, hok31⟩ := Option.bind_eq_some_iff.mp hok30
  obtain ⟨⟨fromN, revN'⟩, hnb4R, hok32⟩ := Option.bind_eq_some_iff.mp hok31
  obtain ⟨htailOk, hok33⟩ := guard_jp_ds hok32
  cases hok33
  simp only [Bool.and_eq_true, and_assoc] at htailOk
  obtain ⟨hnb1Ok, hnb2Ok, hnb5Ok, hnb6Ok, hpfOk, hrevOk⟩ := htailOk
  -- Compute isLong and len
  clear hok hok1 hok2 hok3 hok4 hok5 hok6 hok7 hok8 hok9 hok10 hok11 hok12 hok13 hok14 hok15 hok16 hok17 hok18 hok19 hok20 hok21 hok22 hok23 hok24 hok25 hok26 hok27 hok28 hok29 hok30 hok31 hok32
  let isLong : Bool := (slot0 &&& 1) == 1
  let lenVal : Nat := if isLong then slot0 / 2 else (slot0 &&& 255) / 2
  have hbitLt : (slot0 &&& 1) < 2 ^ 256 := Nat.and_lt_two_pow slot0 (by decide)
  have hbit01 : slot0 &&& 1 = 0 ∨ slot0 &&& 1 = 1 := by
    have : (slot0 &&& 1) = slot0 % 2 := Nat.and_one_is_mod slot0
    omega
  have hlenLt255 : lenVal < 2 ^ 255 := by
    dsimp only [lenVal]; split
    · omega
    · have : (slot0 &&& 255) < 2 ^ 8 := Nat.and_lt_two_pow slot0 (n := 8) (by decide)
      omega
  have hlenLt256 : lenVal < 2 ^ 256 := by omega
  have hstoredEq : solStringStoredLen slot0 =
      if isLong == decide (lenVal < 32) then none else some lenVal := by
    unfold solStringStoredLen
    rcases hbit01 with hb0 | hb1
    · have hisF : isLong = false := by simp [isLong, hb0]
      have hlenS : lenVal = (slot0 &&& 255) / 2 := by simp [lenVal, hisF]
      have hdiv : (slot0 &&& 255) / 2 = (slot0 % 256) / 2 := by
        rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      simp only [hb0, hisF, hlenS, hdiv, Bool.false_beq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      by_cases h : (slot0 % 256) / 2 < 32 <;> simp [h]
    · have hisT : isLong = true := by simp [isLong, hb1]
      have hlenL : lenVal = slot0 / 2 := by simp [lenVal, hisT]
      simp only [hb1, beq_iff_eq, ↓reduceIte, hisT, hlenL, Bool.true_beq, decide_eq_true_eq]
      by_cases h : slot0 / 2 < 32 <;> simp [h]
  -- U side: b1 -> (bLong -> bDivL | bShort -> bDivS) -> bJoin (envJ)
  obtain ⟨fU, env0, hfU, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  rw [huf] at hfU; cases hfU
  have henv0 : env0 = ({} : HEnv).insert v0 (.int 256 slot0) := by
    simp [bindVals] at hbind; obtain ⟨_, h1⟩ := hbind; cases h1; rfl
  subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨env1, hbv1, hbm2⟩ := hbody_step_ok_ds (vals := [.int 256 (slot0 &&& 1)]) (st1 := st) hbm1 (by
    simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar,
      Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits,
      Fe.Sonatina.BinOp.eval, 
      ↓reduceIte]; rfl)
  have henv1 := bindVals_one_eq hbv1; subst henv1
  obtain ⟨env2, hbv2, hbm3⟩ := hbody_step_ok_ds (vals := [.int 1 (if isLong then 1 else 0)]) (st1 := st) hbm2 (by
    simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
      Fe.Sonatina.CmpOp.eval, isLong, ↓reduceIte, beq_self_eq_true]; rfl)
  have henv2 := bindVals_one_eq hbv2; subst henv2
  have hbo1 := hbody_nil_eq hbm3; subst hbo1
  dsimp only at hres1
  have hblksLS := hblocks_br_next_ds (cond := isLong) hb1T (by simp only [evalOp, Std.TreeMap.getElem?_insert_self]) hres1
  -- Reach bJoin in U with envJ containing vLong -> isLong and vLen -> lenVal
  have hU_join : ∃ envJ, envJ[vLong]? = some (.int 1 (if isLong then 1 else 0)) ∧
      envJ[vLen]? = some (.int 256 lenVal) ∧
      ∃ boJ, ExecBody S I envJ bJoin.body st boJ ∧
        match boJ with
        | .cont env'' st'' =>
          (∃ dst, stepTerm I env'' st'' bJoin.term = .goto dst ∧
            ExecBlocks S I f env'' (some bidJoin) dst st'' o) ∨
          (∃ vals, stepTerm I env'' st'' bJoin.term = .ret vals ∧ o = .ret vals st'') ∨
          (∃ out, stepTerm I env'' st'' bJoin.term = .halt out ∧ o = .halt out)
        | .halt out => o = .halt out := by
    cases his : isLong
    · -- Short branch
      simp only [his, Bool.false_eq_true, ↓reduceIte] at hblksLS
      split at hDivS; swap; · cases hDivS
      rename_i vLo a0' vDz aDz bidBadS bidDivS hbSB hbST
      split at hDivS; · cases hDivS
      rename_i hcondS
      have ⟨ha0', haDz, hvLoL, hvDzLo, hvDzL⟩ : a0' = v0 ∧ aDz = vDz ∧ vLo ≠ vLong ∧ vDz ≠ vLo ∧ vDz ≠ vLong := by
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, not_not] at hcondS
        exact ⟨hcondS.1.1.1.1, hcondS.1.1.1.2, hcondS.1.1.2, hcondS.1.2, hcondS.2⟩
      subst a0' aDz
      cases hbDivS : f.block? bidDivS with | none => rw [hbDivS] at hDivS; cases hDivS | some bDivS =>
      rw [hbDivS] at hDivS; simp only [Option.bind_eq_bind, Option.bind_some] at hDivS
      obtain ⟨hbDivSP, hDivS⟩ := guard_jp_ds hDivS
      have hbDivSP' : bDivS.phis = [] := by cases h : bDivS.phis <;> simp [h] at hbDivSP ⊢
      split at hDivS; swap; · cases hDivS
      rename_i vQ aLo bj hbDivSB hbDivST
      split at hDivS; swap; · cases hDivS
      rename_i hcondDivS
      simp only [Option.some.injEq, Prod.mk.injEq] at hDivS
      obtain ⟨rfl, rfl, rfl⟩ := hDivS
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcondDivS
      obtain ⟨rfl, hvQL⟩ := hcondDivS
      obtain ⟨boS, hbmS, hresS⟩ := hblocks_step_body hbShort hbShortP hblksLS
      rw [hbSB] at hbmS
      have hloLt : (slot0 &&& 255) < 2 ^ 256 := Nat.and_lt_two_pow slot0 (n := 256) (by decide)
      obtain ⟨envS1, hbvS1, hbmS2⟩ := hbody_step_ok_ds (vals := [.int 256 (slot0 &&& 255)]) (st1 := st) hbmS (by
        simp only [stepInst, evalOp, env_get_ne hvLong0, env_get_ne hvBit0, Std.TreeMap.getElem?_insert_self,
          Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
          Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval,
          ↓reduceIte]; rfl)
      have henvS1 := bindVals_one_eq hbvS1; subst henvS1
      obtain ⟨envS2, hbvS2, hbmS3⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st) hbmS2 (by
        simp only [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
          Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval,
          ↓reduceIte, beq_self_eq_true, beq_iff_eq]; rfl)
      have henvS2 := bindVals_one_eq hbvS2; subst henvS2
      have hboS := hbody_nil_eq hbmS3; subst hboS
      dsimp only at hresS
      have hblksDS := hblocks_br_next_ds (cond := false) hbST (by simp only [evalOp, Std.TreeMap.getElem?_insert_self]; rfl) hresS
      simp only [Bool.false_eq_true, ↓reduceIte] at hblksDS
      obtain ⟨boDS, hbmDS, hresDS⟩ := hblocks_step_body hbDivS hbDivSP' hblksDS
      rw [hbDivSB] at hbmDS
      have hdivLt : (slot0 &&& 255) / 2 < 2 ^ 256 := by omega
      obtain ⟨envDS, hbvDS, hbmDS2⟩ := hbody_step_ok_ds (vals := [.int 256 ((slot0 &&& 255) / 2)]) (st1 := st) hbmDS (by
        simp only [stepInst, evalOp, env_get_ne hvDzLo, Std.TreeMap.getElem?_insert_self,
          Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
          Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, 
          ↓reduceIte]; rfl)
      have henvDS := bindVals_one_eq hbvDS; subst henvDS
      have hboDS := hbody_nil_eq hbmDS2; subst hboDS
      dsimp only at hresDS
      have hblksJ := hblocks_jump_next_ds hbDivST hresDS
      have hlenEqS : lenVal = (slot0 &&& 255) / 2 := by simp [lenVal, his]
      obtain ⟨boJ, hbmJ, hresJ⟩ := hblocks_step_phi1_2 (val := .int 256 lenVal) (hrun := hblksJ) hbJoin hbJoinP (by
        rw [hlenEqS]
        rcases hphiMatch with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr hbidDivNe.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
        · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self])
      have hvLenNeLong : vLen ≠ vLong := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndJ
        exact Ne.symm hndJ.1.1
      refine ⟨_, ?_, by simp only [Std.TreeMap.getElem?_insert_self], boJ, hbmJ, hresJ⟩
      simp only [env_get_ne hvLenNeLong, env_get_ne hvQL, env_get_ne hvDzL, env_get_ne hvLoL, Std.TreeMap.getElem?_insert_self]; rfl
    · -- Long branch
      simp only [his, ↓reduceIte] at hblksLS
      split at hDivL; swap; · cases hDivL
      rename_i vDz aDz bidBadL bidDivL hbLB hbLT
      split at hDivL; · cases hDivL
      rename_i hcondL
      have ⟨haDz, hvDz0, hvDzL⟩ : aDz = vDz ∧ vDz ≠ v0 ∧ vDz ≠ vLong := by
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, not_not] at hcondL
        exact ⟨hcondL.1.1, hcondL.1.2, hcondL.2⟩
      subst aDz
      cases hbDivL : f.block? bidDivL with | none => rw [hbDivL] at hDivL; cases hDivL | some bDivL =>
      rw [hbDivL] at hDivL; simp only [Option.bind_eq_bind, Option.bind_some] at hDivL
      obtain ⟨hbDivLP, hDivL⟩ := guard_jp_ds hDivL
      have hbDivLP' : bDivL.phis = [] := by cases h : bDivL.phis <;> simp [h] at hbDivLP ⊢
      split at hDivL; swap; · cases hDivL
      rename_i vQ a0' bj hbDivLB hbDivLT
      split at hDivL; swap; · cases hDivL
      rename_i hcondDivL
      simp only [Option.some.injEq, Prod.mk.injEq] at hDivL
      obtain ⟨rfl, rfl, rfl⟩ := hDivL
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcondDivL
      obtain ⟨ha0'L, hvQL⟩ := hcondDivL
      subst a0'
      obtain ⟨boL, hbmL, hresL⟩ := hblocks_step_body hbLong hbLongP hblksLS
      rw [hbLB] at hbmL
      obtain ⟨envL1, hbvL1, hbmL2⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st) hbmL (by
        simp only [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
          Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval,
          ↓reduceIte, beq_self_eq_true, beq_iff_eq]; rfl)
      have henvL1 := bindVals_one_eq hbvL1; subst henvL1
      have hboL := hbody_nil_eq hbmL2; subst hboL
      dsimp only at hresL
      have hblksDL := hblocks_br_next_ds (cond := false) hbLT (by simp only [evalOp, Std.TreeMap.getElem?_insert_self]; rfl) hresL
      simp only [Bool.false_eq_true, ↓reduceIte] at hblksDL
      obtain ⟨boDL, hbmDL, hresDL⟩ := hblocks_step_body hbDivL hbDivLP' hblksDL
      rw [hbDivLB] at hbmDL
      have hdivLt : slot0 / 2 < 2 ^ 256 := by omega
      obtain ⟨envDL, hbvDL, hbmDL2⟩ := hbody_step_ok_ds (vals := [.int 256 (slot0 / 2)]) (st1 := st) hbmDL (by
        simp only [stepInst, evalOp, env_get_ne hvDz0, env_get_ne hvLong0, env_get_ne hvBit0, Std.TreeMap.getElem?_insert_self,
          Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
          Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval,
          ↓reduceIte]; rfl)
      have henvDL := bindVals_one_eq hbvDL; subst henvDL
      have hboDL := hbody_nil_eq hbmDL2; subst hboDL
      dsimp only at hresDL
      have hblksJ := hblocks_jump_next_ds hbDivLT hresDL
      have hlenEqL : lenVal = slot0 / 2 := by simp [lenVal, his]
      obtain ⟨boJ, hbmJ, hresJ⟩ := hblocks_step_phi1_2 (val := .int 256 lenVal) (hrun := hblksJ) hbJoin hbJoinP (by
        rw [hlenEqL]
        rcases hphiMatch with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
        · simp only [beq_eq_false_iff_ne.mpr hbidDivNe, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self])
      have hvLenNeLong : vLen ≠ vLong := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndJ
        exact Ne.symm hndJ.1.1
      refine ⟨_, ?_, by simp only [Std.TreeMap.getElem?_insert_self], boJ, hbmJ, hresJ⟩
      simp only [env_get_ne hvLenNeLong, env_get_ne hvQL, env_get_ne hvDzL, Std.TreeMap.getElem?_insert_self, ↓reduceIte]
  obtain ⟨envJ, henvJLong, henvJLen, boJ, hbmJ, hresJ⟩ := hU_join
  rw [hbJoinB] at hbmJ
  have hltNeLong : vLt ≠ vLong := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndJ
    exact Ne.symm hndJ.1.2.1
  have hltNeLen : vLt ≠ vLen := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndJ
    exact Ne.symm hndJ.2.1.1
  have hbadNeLen : vBad ≠ vLen := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndJ
    exact Ne.symm hndJ.2.1.2
  obtain ⟨envJ1, hbvJ1, hbmJ2⟩ := hbody_step_ok_ds (vals := [.int 1 (if decide (lenVal < 32) then 1 else 0)]) (st1 := st) hbmJ (by
    simp only [stepInst, evalOp, henvJLen, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval,
      ↓reduceIte, beq_self_eq_true]; rfl)
  have henvJ1 := bindVals_one_eq hbvJ1; subst henvJ1
  let isBad : Bool := isLong == decide (lenVal < 32)
  have hcmpBad : ((if isLong then 1 else 0) == (if decide (lenVal < 32) then 1 else 0)) = isBad := by
    dsimp only [isBad]; cases isLong <;> cases decide (lenVal < 32) <;> rfl
  obtain ⟨envJ2, hbvJ2, hbmJ3⟩ := hbody_step_ok_ds (vals := [.int 1 (if isBad then 1 else 0)]) (st1 := st) hbmJ2 (by
    simp only [stepInst, evalOp, env_get_ne hltNeLong, henvJLong, Std.TreeMap.getElem?_insert_self,
      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
      Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, hcmpBad, 
      ↓reduceIte, beq_self_eq_true])
  have henvJ2 := bindVals_one_eq hbvJ2; subst henvJ2
  have hboJ := hbody_nil_eq hbmJ3; subst hboJ
  dsimp only at hresJ
  have hblksBadOk := hblocks_br_next_ds (cond := isBad) hbJoinT (by simp only [evalOp, Std.TreeMap.getElem?_insert_self]) hresJ
  -- N side: enter -> nb0 -> (nb1 | nb2) -> nb3 (fr3_4)
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv0Lt : 0 < b.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody1 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .int slot0) hbn hsb (fun i _ hi => by simp at hi)
  let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int slot0)
  have hfr0_0 : fr0.env[0]? = some (some (.int slot0)) := by simp [fr0, Frame.setVal, frame0, hv0Lt]
  -- Step nb0 -> nb1/nb2 -> nb3 (get fr3_0 at block 3, stmt 0)
  split at hnb0R; swap; · cases hnb0R
  rename_i sid0 vf0 f0 sid1 v1a c1a sid2 vand l1 r1 sid3 v1b c1b sid4 veq l2 r2 sid5 vil feq cnd0 tT0 tF0 hss0 htm0
  split at hnb0R; swap; · cases hnb0R
  rename_i h0Cond
  have hvilEq := Option.some.inj hnb0R; subst vIsLong
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at h0Cond
  obtain ⟨hvf0Lt, hv1aLt, hvandLt, hv1bLt, hveqLt, hvilLt, hnd0,
    htuF0, _, htuAnd, _, _, htbIl, hf0V, hc1a, hl1V, hr1V, hc1b, hl2V, hr2V, hfeqV,
    hcnd0V, htT0B, htT0A, htF0B, htF0A⟩ := h0Cond
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd0
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define vf0 (.forward f0)⟩, ⟨sid1, .define v1a (.const c1a)⟩,
        ⟨sid2, .define vand (.binary .bitAnd l1 r1)⟩, ⟨sid3, .define v1b (.const c1b)⟩,
        ⟨sid4, .define veq (.binary (.comp .eq) l2 r2)⟩, ⟨sid5, .define vil (.forward feq)⟩][k]? = some st_k) →
      nb0.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  have hN0_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0 0 _ rfl, rfl⟩
    (by rw [hf0V]; exact hfr0_0) (by simp [fr0, frame0, hvf0Lt])
  let fr0_1 := (fr0.setVal vf0 (.int slot0)).succ
  have hN0_1 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_1) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 1 _ rfl, rfl⟩
    (by decide : 1 < 2 ^ 256) (sconstInt?_to_is hc1a) (by simp [fr0_1, fr0, frame0, hv1aLt])
  let fr0_2 := (fr0_1.setVal v1a (.int 1)).succ
  have hN0_2 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_2) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 2 _ rfl, rfl⟩
    (by rw [hl1V, succ_setVal_env_ne hnd0.2.1.1]; exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hvf0Lt]))
    (by rw [hr1V]; exact succ_setVal_env_self (fr := fr0_1) (by simp [fr0_1, fr0, frame0, hv1aLt]))
    (by rw [hl1V]; exact htuF0)
    (by
      obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuF0
      have hvb : fr0_2.body.values[l1.value]! = vi := by
        show b.values[l1.value]! = vi; rw [hl1V]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
        simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
        exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
      rw [hvb, binaryValue_u256_bitAnd (by unfold isIntTy; simp [hti, htk]) hslot (by decide)])
    (by simp [fr0_2, fr0_1, fr0, frame0, hvandLt])
  let fr0_3_raw := (fr0_2.setVal vand (.int ((slot0 &&& 1 : Nat) : Int))).succ
  obtain ⟨fr0_3, hfr0_3Eq, _, h03B, h03Blk, h03St, h03W, h03Pend, _, h03Sz, h03Env, _, _, _⟩ :=
    frame_seal_ds (fr := fr0_3_raw) (f := gN) (b := b) (blk := 0) (st := 3) (rs := fr0_3_raw.roots) (n := b.values.size)
      rfl rfl hbEnt rfl rfl rfl rfl (by simp [fr0_3_raw, fr0_2, fr0_1, fr0, frame0])
  have h03_0 : fr0_3.env[0]? = some (some (.int slot0)) := by
    rw [h03Env, succ_setVal_env_ne hnd0.1.2.2.1, succ_setVal_env_ne hnd0.1.2.1, succ_setVal_env_ne hnd0.1.1]
    exact hfr0_0
  have h03_and : fr0_3.env[vand]? = some (some (.int ((slot0 &&& 1 : Nat) : Int))) := by
    rw [h03Env]; exact succ_setVal_env_self (fr := fr0_2) (by simp [fr0_2, fr0_1, fr0, frame0, hvandLt])
  have hN0_3 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_3) (rest := rest) (s := s) (w := w)
    ⟨h03B ▸ hnf, by rw [h03B, h03Blk]; exact hnb0, by rw [h03St]; exact hSt0 3 _ rfl, h03W⟩
    (by decide : 1 < 2 ^ 256) (sconstInt?_to_is hc1b) (by rw [h03Sz]; exact hv1bLt)
  let fr0_4 := (fr0_3.setVal v1b (.int 1)).succ
  have hN0_4 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_4) (rest := rest) (s := s) (w := w)
    ⟨h03B ▸ hnf, by show fr0_3.body.blocks[fr0_3.block]? = _; rw [h03B, h03Blk]; exact hnb0,
     by show nb0.statements[fr0_3.stmt + 1]? = _; rw [h03St]; exact hSt0 4 _ rfl, rfl⟩
    (by rw [hl2V, succ_setVal_env_ne hnd0.2.2.2.1.1]; exact h03_and)
    (by rw [hr2V]; exact succ_setVal_env_self (fr := fr0_3) (by rw [h03Sz]; exact hv1bLt))
    (by show isU256Val P fr0_3.body l2.value = true; rw [h03B, hl2V]; exact htuAnd)
    (by rw [succ_setVal_env_size, h03Sz]; exact hveqLt)
  have hcmpIsL : Fe.Sem.IntTy.compare .eq ((slot0 &&& 1 : Nat) : Int) ((1 : Nat) : Int) = isLong := by
    rcases hbit01 with hb | hb <;> simp [Fe.Sem.IntTy.compare, isLong, hb]
  rw [hcmpIsL] at hN0_4
  let fr0_5 := (fr0_4.setVal veq (.bool isLong)).succ
  have hN0_5 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_5) (rest := rest) (s := s) (w := w)
    ⟨h03B ▸ hnf, by show fr0_3.body.blocks[fr0_3.block]? = _; rw [h03B, h03Blk]; exact hnb0,
     by show nb0.statements[fr0_3.stmt + 1 + 1]? = _; rw [h03St]; exact hSt0 5 _ rfl, rfl⟩
    (by rw [hfeqV]; exact succ_setVal_env_self (fr := fr0_4) (by rw [succ_setVal_env_size, h03Sz]; exact hveqLt))
    (by rw [succ_setVal_env_size, succ_setVal_env_size, h03Sz]; exact hvilLt)
  let fr0_6_raw := (fr0_5.setVal vil (.bool isLong)).succ
  obtain ⟨fr0_6, hfr0_6Eq, _, h06B, h06Blk, h06St, h06W, h06Pend, _, h06Sz, h06Env, _, _, _⟩ :=
    frame_seal_ds (fr := fr0_6_raw) (f := gN) (b := b) (blk := 0) (st := 6) (rs := fr0_6_raw.roots) (n := b.values.size)
      (by show fr0_3.func = gN; rw [← hfr0_3Eq]; rfl) h03B h03Blk (by show fr0_3.stmt + 1 + 1 + 1 = 6; omega)
      rfl h03Pend rfl (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h03Sz])
  have h06_0 : fr0_6.env[0]? = some (some (.int slot0)) := by
    rw [h06Env, succ_setVal_env_ne hnd0.1.2.2.2.2.2, succ_setVal_env_ne hnd0.1.2.2.2.2.1, succ_setVal_env_ne hnd0.1.2.2.2.1]
    exact h03_0
  have h06_il : fr0_6.env[vil]? = some (some (.bool isLong)) := by
    rw [h06Env]; exact succ_setVal_env_self (fr := fr0_5) (by rw [succ_setVal_env_size, succ_setVal_env_size, h03Sz]; exact hvilLt)
  have hSt0End : nb0.statements[6]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  have hN0to6 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr0_6 :: rest⟩ s w := by
    have h03 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr0_3 :: rest⟩ s w := by
      rw [← hfr0_3Eq]; exact .step hN0_0 (.step hN0_1 (.single hN0_2))
    rw [← hfr0_6Eq]; exact h03.trans (.step hN0_3 (.step hN0_4 (.single hN0_5)))
  -- Unpack nb3
  split at hnb3R; swap; · cases hnb3R
  rename_i p3 sid3_0 vlf fp3 sid3_1 v32 c32 sid3_2 vlt l3_1 r3_1 sid3_3 veq3 l3_2 r3_2 cnd3 tBad3 tOk3 hp3 hss3 htm3
  split at hnb3R; swap; · cases hnb3R
  rename_i h3Cond
  have hvlfEq := Option.some.inj hnb3R; subst vLenN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at h3Cond
  obtain ⟨hp3Lt, hvlfLt, hv32Lt, hvltLt, hveq3Lt, hnd3, _, htuLf, _, _, _,
    hfp3V, hc32, hl31V, hr31V, hl32V, hr32V, hcnd3V, htBad3B, htBad3A, htOk3B, htOk3A⟩ := h3Cond
  have hp3Arr : nb3.params = #[p3] := by have := congrArg List.toArray hp3; simpa using this
  -- Step from fr0_6 through nb1 (if isLong) or nb2 (if !isLong) to block 3 with p3 := lenVal, vil := isLong
  have h06Sess : fr0_6.sessions = #[] := by rw [← hfr0_6Eq]; show fr0_3.sessions = #[]; rw [← hfr0_3Eq]; rfl
  have h06Bor : fr0_6.borrows = #[] := by rw [← hfr0_6Eq]; show fr0_3.borrows = #[]; rw [← hfr0_3Eq]; rfl
  have h06Func : fr0_6.func = gN := by rw [← hfr0_6Eq]; show fr0_3.func = gN; rw [← hfr0_3Eq]; rfl
  have hneP3Il : vil ≠ p3 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd3
    exact hnd3.1.1
  obtain ⟨fr3_0, h3F, h3B, h3Blk, h3St, h3W, h3Pend, h3Sess, h3Bor, h3Sz, h3_il, h3_p3, hN6to3S⟩ :=
    storedLen_nReachNb3 hnf hnb0 hnb1 hnb2 hnb3 hp1 hp2 hp3Arr hSt0End htm0 hcnd0V htT0B htT0A htF0B htF0A
      h06Func h06B h06Blk h06St h06W h06Pend h06Sess h06Bor h06Sz h06_0 h06_il hslot hp3Lt hneP3Il rfl hnb1Ok hnb2Ok
  -- Step nb3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd3
  have hSt3 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid3_0, .define vlf (.forward fp3)⟩, ⟨sid3_1, .define v32 (.const c32)⟩,
        ⟨sid3_2, .define vlt (.binary (.comp .lt) l3_1 r3_1)⟩,
        ⟨sid3_3, .define veq3 (.binary (.comp .eq) l3_2 r3_2)⟩][k]? = some st_k) →
      nb3.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss3]; exact hk
  have hN3_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_0) (rest := rest) (s := s) (w := w)
    ⟨h3B ▸ hnf, by rw [h3B, h3Blk]; exact hnb3, by rw [h3St]; exact hSt3 0 _ rfl, h3W⟩
    (by rw [hfp3V]; exact h3_p3) (by rw [h3Sz]; exact hvlfLt)
  let fr3_1 := (fr3_0.setVal vlf (.int lenVal)).succ
  have hN3_1 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_1) (rest := rest) (s := s) (w := w)
    ⟨h3B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h3B, h3Blk]; exact hnb3,
     by show nb3.statements[fr3_0.stmt + 1]? = _; rw [h3St]; exact hSt3 1 _ rfl, rfl⟩
    (by decide : 32 < 2 ^ 256) (sconstInt?_to_is hc32) (by rw [succ_setVal_env_size, h3Sz]; exact hv32Lt)
  let fr3_2 := (fr3_1.setVal v32 (.int 32)).succ
  have hN3_2 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_2) (rest := rest) (s := s) (w := w)
    ⟨h3B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h3B, h3Blk]; exact hnb3,
     by show nb3.statements[fr3_0.stmt + 1 + 1]? = _; rw [h3St]; exact hSt3 2 _ rfl, rfl⟩
    (by rw [hl31V, succ_setVal_env_ne hnd3.2.2.1.1]; exact succ_setVal_env_self (fr := fr3_0) (by rw [h3Sz]; exact hvlfLt))
    (by rw [hr31V]; exact succ_setVal_env_self (fr := fr3_1) (by rw [succ_setVal_env_size, h3Sz]; exact hv32Lt))
    (by show isU256Val P fr3_0.body l3_1.value = true; rw [h3B, hl31V]; exact htuLf)
    (by rw [succ_setVal_env_size, succ_setVal_env_size, h3Sz]; exact hvltLt)
  have hcmpLt : Fe.Sem.IntTy.compare .lt (lenVal : Int) ((32 : Nat) : Int) = decide (lenVal < 32) := by
    simp [Fe.Sem.IntTy.compare]
  rw [hcmpLt] at hN3_2
  let fr3_3 := (fr3_2.setVal vlt (.bool (decide (lenVal < 32)))).succ
  have hN3_3 := step_define_bool_eq (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_3) (rest := rest) (s := s) (w := w)
    ⟨h3B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h3B, h3Blk]; exact hnb3,
     by show nb3.statements[fr3_0.stmt + 1 + 1 + 1]? = _; rw [h3St]; exact hSt3 3 _ rfl, rfl⟩
    (by rw [hl32V, succ_setVal_env_ne hnd3.1.2.2.2.1, succ_setVal_env_ne hnd3.1.2.2.1, succ_setVal_env_ne hnd3.1.2.1]; exact h3_il)
    (by rw [hr32V]; exact succ_setVal_env_self (fr := fr3_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h3Sz]; exact hvltLt))
    (by show isBoolVal P fr3_0.body l3_2.value = true; rw [h3B, hl32V]; exact htbIl)
    (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h3Sz]; exact hveq3Lt)
  let fr3_4_raw := (fr3_3.setVal veq3 (.bool isBad)).succ
  obtain ⟨fr3_4, hfr3_4Eq, h34F, h34B, h34Blk, h34St, h34W, h34Pend, _, h34Sz, h34Env, h34Sess, h34Bor, _⟩ :=
    frame_seal_ds (fr := fr3_4_raw) (f := gN) (b := b) (blk := 3) (st := 4) (rs := fr3_4_raw.roots) (n := b.values.size)
      h3F h3B h3Blk (by show fr3_0.stmt + 1 + 1 + 1 + 1 = 4; omega) rfl h3Pend rfl
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h3Sz])
  have h34_vlf : fr3_4.env[vlf]? = some (some (.int lenVal)) := by
    rw [h34Env, succ_setVal_env_ne hnd3.2.2.1.2.2, succ_setVal_env_ne hnd3.2.2.1.2.1, succ_setVal_env_ne hnd3.2.2.1.1]
    exact succ_setVal_env_self (fr := fr3_0) (by rw [h3Sz]; exact hvlfLt)
  have h34_eq : fr3_4.env[veq3]? = some (some (.bool isBad)) := by
    rw [h34Env]; exact succ_setVal_env_self (fr := fr3_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h3Sz]; exact hveq3Lt)
  have hSt3End : nb3.statements[4]? = none := by rw [← Array.getElem?_toList, hss3]; rfl
  have hN0to34 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr3_4 :: rest⟩ s w := by
    have h3034 : Steps P (specHost regionLen creations) I ⟨fr3_0 :: rest⟩ s w ⟨fr3_4 :: rest⟩ s w := by
      rw [← hfr3_4Eq]; exact .step hN3_0 (.step hN3_1 (.step hN3_2 (.single hN3_3)))
    exact hN0to6.trans (hN6to3S.trans h3034)
  -- Final case split on isBad!
  rw [hstoredEq]
  cases hbad : isBad
  · -- Good case: returns lenVal
    have hbad' : (isLong == decide (lenVal < 32)) = false := hbad
    simp only [hbad, hbad', Bool.false_eq_true, ↓reduceIte] at hblksBadOk ⊢
    -- U: bOk -> (ret | jump bRet -> ret)
    obtain ⟨boOk, hbmOk, hresOk⟩ := hblocks_step_body hbOk hbOkP hblksBadOk
    have hEvLenJ2 : ∀ x y, evalOp ((envJ.insert vLt x).insert vBad y) (.var vLen) = some (.int 256 lenVal) := by
      intro x y; simp only [evalOp, env_get_ne hbadNeLen, env_get_ne hltNeLen, henvJLen]
    have hoRet : o = .ret [.int 256 lenVal] st := by
      cases hbOkB : bOk.body with
      | cons _ _ => simp [hbOkB] at hretOkT
      | nil =>
        rw [hbOkB] at hbmOk; have hboOk := hbody_nil_eq hbmOk; subst hboOk
        dsimp only at hresOk
        cases hbOkT : bOk.term with
        | base bt =>
          cases bt with
          | jump bidRet =>
            rw [hbOkB, hbOkT] at hretOkT; dsimp only at hretOkT
            cases hbRet : f.block? bidRet with | none => simp [hbRet] at hretOkT | some bRet =>
            rw [hbRet] at hretOkT; simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hretOkT
            obtain ⟨⟨hbRetP, hbRetB⟩, hbRetT⟩ := hretOkT
            have hblksRet := hblocks_jump_next_ds hbOkT hresOk
            obtain ⟨boR, hbmR, hresR⟩ := hblocks_step_body hbRet hbRetP hblksRet
            rw [hbRetB] at hbmR; have hboR := hbody_nil_eq hbmR; subst hboR
            dsimp only at hresR
            exact hblocks_ret_vals_ds hbRetT (by simp only [List.mapM_cons, List.mapM_nil, hEvLenJ2, pure_bind]; rfl) hresR
          | ret rvs =>
            rw [hbOkB, hbOkT] at hretOkT
            cases rvs with | nil => simp at hretOkT | cons rv rtl =>
            cases rtl with | cons _ _ => simp at hretOkT | nil =>
            cases rv with | var r => simp at hretOkT; subst r; exact hblocks_ret_vals_ds hbOkT (by simp only [List.mapM_cons, List.mapM_nil, hEvLenJ2, pure_bind]; rfl) hresOk | _ => simp at hretOkT
          | _ => rw [hbOkB, hbOkT] at hretOkT; simp at hretOkT
        | _ => rw [hbOkB, hbOkT] at hretOkT; simp at hretOkT
    -- N: branch -> nb5 -> goto nb6 -> ret vlf
    split at hnb5Ok; swap; · cases hnb5Ok
    rename_i sid5_0 vu cu sid5_1 vuf fu t6 hss5 htm5
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb5Ok
    obtain ⟨hvuLt, hvufLt, hvuNe, hvufNe, hcu, hfuV, ht6B, ht6A⟩ := hnb5Ok
    split at hnb6Ok; swap; · cases hnb6Ok
    rename_i r6 hss6 htm6
    have hr6V : r6.value = vlf := beq_iff_eq.mp hnb6Ok
    have hBrOk : StepTo P (specHost regionLen creations) I ⟨fr3_4 :: rest⟩ s w
        ⟨{ fr3_4 with block := 5, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr3_4) (blk := nb3) (tgtBlk := nb5) (cnd := cnd3) (tT := tBad3) (tF := tOk3) (cond := false)
        (rest := rest) (s := s) (w := w)
        (h34B ▸ hnf) (by rw [h34B, h34Blk]; exact hnb3) (by rw [h34St]; exact hSt3End) h34W htm3
        (by rw [hcnd3V, ← hbad]; exact h34_eq) (by simp [h34B, htOk3B, hnb5]) hp5 (by simp [htOk3A])
      simpa [htOk3B] using h
    let fr5_0 : Frame := { fr3_4 with block := 5, stmt := 0, work := [] }
    have hSt5 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid5_0, .define vu (.const cu)⟩, ⟨sid5_1, .define vuf (.forward fu)⟩][k]? = some st_k) →
        nb5.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss5]; exact hk
    have hN5_0 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr5_0) (rest := rest) (s := s) (w := w)
      ⟨h34B ▸ hnf, by show fr3_4.body.blocks[5]? = _; rw [h34B]; exact hnb5, hSt5 0 _ rfl, rfl⟩
      hcu (by rw [h34Sz]; exact hvuLt)
    let fr5_1 := (fr5_0.setVal vu unitValue).succ
    have hN5_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr5_1) (rest := rest) (s := s) (w := w)
      ⟨h34B ▸ hnf, by show fr3_4.body.blocks[5]? = _; rw [h34B]; exact hnb5, hSt5 1 _ rfl, rfl⟩
      (by rw [hfuV]; exact succ_setVal_env_self (fr := fr5_0) (by rw [h34Sz]; exact hvuLt))
      (by rw [succ_setVal_env_size, h34Sz]; exact hvufLt)
    let fr5_2 := (fr5_1.setVal vuf unitValue).succ
    have hSt5End : nb5.statements[2]? = none := by rw [← Array.getElem?_toList, hss5]; rfl
    have hG6 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr5_2) (blk := nb5) (tgtBlk := nb6) (tgt := t6)
      (rest := rest) (s := s) (w := w)
      (h34B ▸ hnf) (by show fr3_4.body.blocks[5]? = _; rw [h34B]; exact hnb5) hSt5End rfl htm5
      (by show fr3_4.body.blocks[t6.block]? = some nb6; rw [h34B, ht6B]; exact hnb6) hp6 ht6A
    have hSt6End : nb6.statements[0]? = none := by rw [← Array.getElem?_toList, hss6]; rfl
    have h0Lt32 : slot0 &&& 1 = 0 → lenVal < 32 := by
      intro hb0; have hisF : isLong = false := by simp [isLong, hb0]
      simp [isBad, hisF] at hbad; exact hbad
    have h1Ge32 : slot0 &&& 1 = 1 → 32 ≤ lenVal := by
      intro hb1; have hisT : isLong = true := by simp [isLong, hb1]
      simp [isBad, hisT] at hbad; exact hbad
    let fr6_end : Frame := { fr5_2 with block := t6.block, stmt := 0, work := [] }
    refine ⟨hoRet, hlenLt255, h0Lt32, h1Ge32,
      fr0, s, w, fr6_end, hEnt,
      hN0to34.trans (.step hBrOk (.step hN5_0 (.step hN5_1 (.single hG6)))),
      atReturn_some_ds (fr := fr6_end) (blk := nb6) (rr := r6)
        (by simp only [fr6_end, fr5_2, fr5_1, fr5_0, Frame.setVal, Frame.succ, h34B]; exact hnf)
        (by simp only [fr6_end, fr5_2, fr5_1, fr5_0, Frame.setVal, Frame.succ, h34B, ht6B, hnb6])
        hSt6End htm6 rfl
        (by simp only [fr6_end, fr5_2, fr5_1, fr5_0, Frame.setVal, Frame.succ, h34Sess, fr3_4_raw, fr3_3, fr3_2, fr3_1, h3Sess])
        (by simp only [fr6_end, fr5_2, fr5_1, fr5_0, Frame.setVal, Frame.succ, h34Bor, fr3_4_raw, fr3_3, fr3_2, fr3_1, h3Bor])
        (by simp only [fr6_end, hr6V]; rw [succ_setVal_env_ne hvufNe.symm, succ_setVal_env_ne hvuNe.symm]; exact h34_vlf)⟩
  · -- Bad case: Panic::from(34) -> revert_error<Panic>
    have hbad' : (isLong == decide (lenVal < 32)) = true := hbad
    simp only [hbad, hbad', ↓reduceIte] at hblksBadOk ⊢
    split at hBadRes; swap; · cases hBadRes
    rename_i vP _ fU rU aP hbBadB hbBadT
    split at hBadRes; swap; · cases hBadRes
    rename_i haP
    simp only [Option.some.injEq, Prod.mk.injEq] at hBadRes
    obtain ⟨hfUEq, hrUEq⟩ := hBadRes
    subst fU rU
    have haP' : aP = vP := beq_iff_eq.mp haP; subst haP'
    split at hnb4R; swap; · cases hnb4R
    rename_i sid4_0 vc c34 sid4_1 vp csF fN aF eF sid4_2 vr csR rN aR eR hss4 htm4
    split at hnb4R; swap; · cases hnb4R
    rename_i h4Cond
    simp only [Option.some.injEq, Prod.mk.injEq] at hnb4R
    obtain ⟨hfNEq, hrNEq⟩ := hnb4R
    subst fN rN
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h4Cond
    obtain ⟨hvcLt, hvpLt, hvrLt, hc34, haF, haR⟩ := h4Cond
    -- U: bBad calls fromU [34] -> .agg [.int 256 34], then revU -> halts
    obtain ⟨boBad, hbmBad, hresBad⟩ := hblocks_step_body hbBad hbBadP hblksBadOk
    rw [hbBadB] at hbmBad
    obtain ⟨oPf, hcPf, hbmBad2⟩ := hbody_call_out_ds (vs := [.int 256 34]) hbmBad (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, pure_bind]; rfl)
    have ⟨hoPf, hPfN⟩ := panicFrom_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := []) hpfOk (by decide) hcPf
    subst hoPf
    obtain ⟨envP, hbvP, hbmBad3⟩ := hbmBad2
    have henvP := bindVals_one_eq hbvP; subst henvP
    obtain ⟨oRev, hcRev, hbmBad4⟩ := hbody_call_out_ds (vs := [.agg [.int 256 34]]) hbmBad3 (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
    have hbudEq : budgetOf [(revU, 64)] (panicRevertRec revU revN).symbol = 64 := by
      simp only [budgetOf, panicRevertRec, List.lookup, beq_self_eq_true, Option.getD_some]
    have hbudR : G.req0 + G.spent + budgetOf [(revU, 64)] (panicRevertRec revU revN).symbol < heapBudget := by
      rw [hbudEq]; exact hbud
    cases oRev with
    | ret rvs hs' => exact (revertError_noRet hrevOk hcRev).elim
    | halt outRev =>
      subst hbmBad4
      dsimp only at hresBad
      -- N: branch -> nb4 -> const 34 -> call fromN -> call revN (exits!)
      have hBrBad : StepTo P (specHost regionLen creations) I ⟨fr3_4 :: rest⟩ s w
          ⟨{ fr3_4 with block := 4, stmt := 0, work := [] } :: rest⟩ s w := by
        have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
          (fr := fr3_4) (blk := nb3) (tgtBlk := nb4) (cnd := cnd3) (tT := tBad3) (tF := tOk3) (cond := true)
          (rest := rest) (s := s) (w := w)
          (h34B ▸ hnf) (by rw [h34B, h34Blk]; exact hnb3) (by rw [h34St]; exact hSt3End) h34W htm3
          (by rw [hcnd3V, ← hbad]; exact h34_eq) (by simp [h34B, htBad3B, hnb4]) hp4 (by simp [htBad3A])
        simpa [htBad3B] using h
      let fr4_0 : Frame := { fr3_4 with block := 4, stmt := 0, work := [] }
      have hSt4 : ∀ (k : Nat) (st_k : Statement),
          ([⟨sid4_0, .define vc (.const c34)⟩, ⟨sid4_1, .define vp (.call csF fromN aF eF)⟩,
            ⟨sid4_2, .define vr (.call csR revN aR eR)⟩][k]? = some st_k) →
          nb4.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss4]; exact hk
      have hN4_0 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr4_0) (rest := rest) (s := s) (w := w)
        ⟨h34B ▸ hnf, by show fr3_4.body.blocks[4]? = _; rw [h34B]; exact hnb4, hSt4 0 _ rfl, rfl⟩
        (by decide : 34 < 2 ^ 256) (sconstInt?_to_is hc34) (by rw [h34Sz]; exact hvcLt)
      let fr4_1 := (fr4_0.setVal vc (.int 34)).succ
      obtain ⟨heF, hmaF⟩ := mapM_args_1_ds (fr := fr4_1) haF (succ_setVal_env_self (fr := fr4_0) (by rw [h34Sz]; exact hvcLt))
      subst heF
      have hpfB : (bodyOf P fromN).isSome = true := by
        unfold panicFromOk at hpfOk
        split at hpfOk
        · rename_i hbnP; simp [hbnP]
        · cases hpfOk
      have hPfRet := (panicFrom_sound (regionLen := regionLen) (creations := creations) (I := I)
        (s := s) (w := w) (rest := { fr4_1 with work := [], pending := some ⟨.define vp, #[]⟩ } :: rest)
        hpfOk (by decide) hcPf).2
      have hN4_1 : Steps P (specHost regionLen creations) I ⟨fr4_1 :: rest⟩ s w
          ⟨(fr4_1.setVal vp (.agg #[.int 34])).succ :: rest⟩ s w :=
        steps_call_body_define
          ⟨h34B ▸ hnf, by show fr3_4.body.blocks[4]? = _; rw [h34B]; exact hnb4, hSt4 1 _ rfl, rfl⟩
          hmaF hpfB (by rw [succ_setVal_env_size, h34Sz]; exact hvpLt) h34Pend hPfRet
      let fr4_2 := (fr4_1.setVal vp (.agg #[.int 34])).succ
      obtain ⟨heR, hmaR⟩ := mapM_args_1_ds (fr := fr4_2) haR (succ_setVal_env_self (fr := fr4_1) (by rw [succ_setVal_env_size, h34Sz]; exact hvpLt))
      subst heR
      have hrevB : (nBodyOf P revN).isSome = true := by
        obtain ⟨f', func, _, _, _, _, body', hf', hfunc, hfk⟩ := RevertError.revertErrorOk_body hrevOk
        have hfid : f' = revN := Option.some.inj hf'.symm
        subst hfid
        simp [nBodyOf, hfunc, hfk]
      have hRevS' := RevertError.revertError_sound (regionLen := regionLen) (creations := creations) (I := I)
        (B := [(revU, 64)]) (r := panicRevertRec revU revN) (fid := revN) (nparams := [.agg (.cons (.word 256 false) .nil)]) (unw := false)
        (args := #[.agg #[.int 34]]) (effects := #[]) (vs := [.agg [.int 256 34]])
        (rest := { fr4_2 with work := [], pending := some ⟨.define vr, #[]⟩ } :: rest)
        hrevOk rfl hbudR argsRelB_panic34 hrel hcRev
      obtain ⟨eExit', hExRev', hOutRev'⟩ := hRevS'.2 outRev rfl
      obtain ⟨mE, smE, wmE, hStE, hExitE⟩ := steps_call_body_exit
        ⟨h34B ▸ hnf, by show fr3_4.body.blocks[4]? = _; rw [h34B]; exact hnb4, hSt4 2 _ rfl, rfl⟩
        hmaR hrevB hExRev'
      exact ⟨outRev, eExit', hresBad,
        .inr ⟨fr0, s, w, mE, smE, wmE, hEnt,
          hN0to34.trans (.step hBrBad (.step hN4_0 (hN4_1.trans hStE))), hExitE⟩,
        hOutRev'⟩

end Fe.Link2.DynString
