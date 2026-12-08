import Fe.EVM.Invariant

/-!
# A frame's accounts stay present ("Lemma K")

Over EVMLean alone.  `KeepsKeys σ σ'`: every account of `σ` is an account of `σ'`.  Every message
call `Θ` and creation `Lambda`, and every frame `Ξ` that succeeds, keeps the accounts it starts
from, at every depth, whatever the account map, the balances or the code (`theta_keeps`,
`lambda_keeps`, `xi_keeps`).  So the account a frame's storage instructions address, its code
owner, stays present for the whole life of the frame once it is present at its start: a storage
write of the frame is never dropped for a missing account after a call it makes.

Inside a transaction the account map changes only by `insert`: a value transfer (`sendEth`), a
storage write of the running account (`SSTORE`, `TSTORE`, only where it is present), a creation's
nonce increment and new account, the code a creation installs, the balance moves of
`SELFDESTRUCT`.  A call or creation that fails, and a precompile, give back the map it was given
or the one the value transfer made.  The only erasure of accounts is `Υ`'s, after its outermost
call or creation returned.

The proof is the walk of `Fe.EVM.Invariant` with "keeps the accounts" in place of `Holds`:
induction on the depth left below a call (`keeps_core`), each frame step by step (`step_keeps`,
`Xstep_keeps`, `X_keeps`, `Xi_keeps_of`), with the calls and creations it makes one level deeper.
Unlike `Holds`, it needs no bound on the balances and no code at any address, so it covers every
frame the refinement statements quantify over.
-/

namespace Ethereum.EVM.Invariant

/-- Every account of `σ` is an account of `σ'`. -/
def KeepsKeys (σ σ' : AccountMap) : Prop :=
  ∀ (k : AccountAddress) (acc : Account), σ[k]? = some acc → ∃ acc' : Account, σ'[k]? = some acc'

namespace KeepsKeys

theorem refl (σ : AccountMap) : KeepsKeys σ σ := fun _ acc h => ⟨acc, h⟩

theorem of_eq {σ σ' : AccountMap} (h : σ' = σ) : KeepsKeys σ σ' := h ▸ refl σ

theorem trans {σ σ' σ'' : AccountMap} (h₁ : KeepsKeys σ σ') (h₂ : KeepsKeys σ' σ'') :
    KeepsKeys σ σ'' := fun k acc h =>
  let ⟨acc', h'⟩ := h₁ k acc h
  h₂ k acc' h'

theorem insert (σ : AccountMap) (k : AccountAddress) (x : Account) :
    KeepsKeys σ (σ.insert k x) := by
  intro k' acc h
  rw [Std.ExtTreeMap.getElem?_insert]
  split
  · exact ⟨x, rfl⟩
  · exact ⟨acc, h⟩

theorem insert_right {σ σ' : AccountMap} (h : KeepsKeys σ σ') (k : AccountAddress) (x : Account) :
    KeepsKeys σ (σ'.insert k x) :=
  h.trans (insert σ' k x)

theorem ite {σ σ₁ σ₂ : AccountMap} {c : Prop} [Decidable c] (h₁ : KeepsKeys σ σ₁)
    (h₂ : KeepsKeys σ σ₂) : KeepsKeys σ (if c then σ₁ else σ₂) := by
  split
  · exact h₁
  · exact h₂

/-- An account present in `σ` is present in `σ'`. -/
theorem get {σ σ' : AccountMap} (h : KeepsKeys σ σ') {k : AccountAddress}
    (hk : ∃ acc, σ[k]? = some acc) : ∃ acc, σ'[k]? = some acc :=
  let ⟨acc, hacc⟩ := hk
  h k acc hacc

end KeepsKeys

/-- `match σ.get? k with | none => σ | some acc => σ.insert k (f acc)` keeps the accounts. -/
theorem keeps_update (σ : AccountMap) (k : AccountAddress) (f : Account → Account) :
    KeepsKeys σ (match σ.get? k with
      | none => σ
      | some acc => σ.insert k (f acc)) := by
  split
  · exact .refl σ
  · exact .insert _ _ _

theorem sendEth_keeps (r s : AccountAddress) (v : UInt256) (z : Bool) (σ : AccountMap) :
    KeepsKeys σ (sendEth r s v z σ) := by
  unfold sendEth
  split
  · dsimp only
    refine KeepsKeys.trans ?_ (keeps_update _ s _)
    split
    · split
      · exact .insert _ _ _
      · exact .refl σ
    · exact .insert _ _ _
  · exact .refl σ

/-! ## One frame, step by step -/

section Frame

/-- Every message call one level below depth `d` keeps the accounts. -/
def ThetaBelow (d : Fin 1025) : Prop :=
  ∀ σ σ₀ A s o r c g p v v' dt (e : Fin 1025) H bvh blocks w, e.val = d.val + 1 →
    KeepsKeys σ (Θ σ σ₀ A s o r c g p v v' dt e H bvh blocks w).1

/-- Every creation one level below depth `d` keeps the accounts. -/
def LambdaBelow (d : Fin 1025) : Prop :=
  ∀ σ σ₀ A s o g p v i (e : Fin 1025) ζ H bvh blocks w, e.val = d.val + 1 →
    KeepsKeys σ (Lambda σ σ₀ A s o g p v i e ζ H bvh blocks w).2.1

theorem sstore_keeps (state : State) (k v : UInt256) :
    KeepsKeys state.accountMap (state.sstore k v).accountMap := by
  rcases sstore_accountMap state k v with h | ⟨_, _, _, _, _, h⟩
  · exact .of_eq h
  · rw [h]; exact .insert _ _ _

theorem tstore_keeps (state : State) (k v : UInt256) :
    KeepsKeys state.accountMap (state.tstore k v).accountMap := by
  rcases tstore_accountMap state k v with h | ⟨_, _, _, _, _, h⟩
  · exact .of_eq h
  · rw [h]; exact .insert _ _ _

/-- A stack, memory, storage or control-flow instruction keeps the accounts: only `SSTORE` and
    `TSTORE` touch the account map, by an insert. -/
theorem step_stackMemFlow_keeps {op : Operation.SMSFOp} {gasCost : Nat}
    {arg : Option (UInt256 × Nat)} {state state' : State}
    (h : step gasCost (.StackMemFlow op, arg) state = .ok state') :
    KeepsKeys state.accountMap state'.accountMap := by
  have hstore : ∀ {f : State → UInt256 → UInt256 → State},
      (∀ st k v, KeepsKeys st.accountMap (f st k v).accountMap) →
      ∀ {st st' : State}, st.accountMap = state.accountMap → binaryStateOp f st = .ok st' →
        KeepsKeys state.accountMap st'.accountMap := by
    intro f hf st st' hσ hop
    unfold binaryStateOp at hop
    split at hop <;> try contradiction
    rename_i k v _
    injection hop with hst
    subst hst
    rw [← hσ]
    exact hf st k v
  cases op <;> simp [step] at h
  all_goals first
    | exact .of_eq (by simpa using static_binaryMachineStateOp_accountMap_eq h)
    | exact .of_eq (by simpa using static_machineStateOp_accountMap_eq h)
    | exact .of_eq (by simpa using static_ternaryMachineStateOp_accountMap_eq h)
    | exact .of_eq (by
        simpa using static_unaryStateOp_accountMap_eq (f := Ethereum.State.sload)
          (by intro s v; simp [Ethereum.State.sload, Ethereum.State.addAccessedStorageKey,
            Ethereum.State.lookupAccount]) h)
    | exact .of_eq (by
        simpa using static_unaryStateOp_accountMap_eq (f := Ethereum.State.tload)
          (by intro s v; simp [Ethereum.State.tload]) h)
    | exact hstore sstore_keeps (by simp) h
    | exact hstore tstore_keeps (by simp) h
    | (rw [← h]; exact .refl _)
    | (split at h <;> try contradiction
       injection h with hst
       rw [← hst]
       exact .refl _)

/-- A `CALL`-family instruction keeps the accounts when the message call it makes does. -/
theorem call_keeps {gasCost : Nat}
    {gas source recipient t value value' inOffset inSize outOffset outSize x : UInt256}
    {permission : Bool} {evmState state' : State} (hθ : ThetaBelow evmState.executionEnv.depth)
    (h : call gasCost gas source recipient t value value' inOffset inSize outOffset outSize
      permission evmState = .ok (x, state')) :
    KeepsKeys evmState.accountMap state'.accountMap := by
  unfold call at h
  simp at h
  split at h
  · rename_i hcall
    rcases h with ⟨_, hstate⟩
    rw [← hstate]
    exact hθ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (succ_depth_val hcall.2)
  · rcases h with ⟨_, hstate⟩
    rw [← hstate]
    exact .refl _

/-- A `CREATE` or `CREATE2` keeps the accounts when the creation it makes does. -/
theorem create_keeps {value offset size x : UInt256} {salt : Option ByteArray}
    {evmState state' : State} (hl : LambdaBelow evmState.executionEnv.depth)
    (h : create value offset size salt evmState = .ok (x, state')) :
    KeepsKeys evmState.accountMap state'.accountMap := by
  unfold create at h
  simp [bind, Except.bind] at h
  repeat' (split at h <;> try simp at h)
  all_goals
    rcases h with ⟨_, hstate⟩
    rw [← hstate]
    first
    | exact .refl _
    | exact (KeepsKeys.insert _ _ _).trans (hl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl)

/-- A system instruction keeps the accounts when the message calls and creations it makes do. -/
theorem step_system_keeps {op : Operation.SOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State} (hθ : ThetaBelow state.executionEnv.depth)
    (hl : LambdaBelow state.executionEnv.depth)
    (h : step gasCost (.System op, arg) state = .ok state') :
    KeepsKeys state.accountMap state'.accountMap := by
  cases op
  · -- CREATE
    simp [step, bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i res hcreate
    rcases res with ⟨x, createdState⟩
    injection h with hstate
    rw [← hstate]
    exact (create_keeps (h := hcreate)) hl
  · -- CALL
    simp [step, bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i callResult hcall
    rcases callResult with ⟨x, callState⟩
    injection h with hstate
    rw [← hstate]
    exact (call_keeps (h := hcall)) hθ
  · -- CALLCODE
    simp [step, bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i callResult hcall
    rcases callResult with ⟨x, callState⟩
    injection h with hstate
    rw [← hstate]
    exact (call_keeps (h := hcall)) hθ
  · -- RETURN
    simp [step] at h
    exact .of_eq (by simpa using static_binaryMachineStateOp_accountMap_eq h)
  · -- DELEGATECALL
    simp [step, bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i callResult hcall
    rcases callResult with ⟨x, callState⟩
    injection h with hstate
    rw [← hstate]
    exact (call_keeps (h := hcall)) hθ
  · -- CREATE2
    simp [step, bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i res hcreate
    rcases res with ⟨x, createdState⟩
    injection h with hstate
    rw [← hstate]
    exact (create_keeps (h := hcreate)) hl
  · -- STATICCALL
    simp [step, bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i callResult hcall
    rcases callResult with ⟨x, callState⟩
    injection h with hstate
    rw [← hstate]
    exact (call_keeps (h := hcall)) hθ
  · -- REVERT
    simp [step] at h
    exact .of_eq (by simpa using static_binaryMachineStateOp_accountMap_eq h)
  · -- INVALID
    simp [step] at h
  · -- SELFDESTRUCT
    simp [step, Ethereum.State.lookupAccount] at h
    cases hpop : state.machineState.stack.pop with
    | none => simp [hpop] at h
    | some popped =>
      rcases popped with ⟨stack, targetWord⟩
      simp only [hpop] at h
      repeat' (split at h <;> try simp at h)
      all_goals
        rw [← h]
        first
        | exact .refl _
        | exact (KeepsKeys.insert _ _ _).insert_right _ _

/-- One instruction keeps the accounts when the message calls and creations it makes do. -/
theorem step_keeps {gasCost : Nat} {instr : Operation × Option (UInt256 × Nat)}
    {state state' : State} (hθ : ThetaBelow state.executionEnv.depth)
    (hl : LambdaBelow state.executionEnv.depth) (h : step gasCost instr state = .ok state') :
    KeepsKeys state.accountMap state'.accountMap := by
  rcases instr with ⟨op, arg⟩
  cases op with
  | StopArith op => exact .of_eq (static_step_stoparith_accountMap_eq h)
  | CompBit op => exact .of_eq (static_step_compbit_accountMap_eq h)
  | Keccak op => exact .of_eq (static_step_keccak_accountMap_eq h)
  | Env op => exact .of_eq (static_step_env_accountMap_eq h)
  | Block op => exact .of_eq (static_step_block_accountMap_eq h)
  | StackMemFlow op => exact step_stackMemFlow_keeps h
  | Push op => exact .of_eq (static_step_push_accountMap_eq h)
  | Dup op => exact .of_eq (static_step_dup_accountMap_eq h)
  | Exchange op => exact .of_eq (static_step_exchange_accountMap_eq h)
  | Log op => exact .of_eq (static_step_log_accountMap_eq h)
  | System op => exact step_system_keeps hθ hl h

theorem Xstep_keeps {validJumps : Array UInt256} {state state' : State}
    {ret : Option (HaltCause × ByteArray)} (hθ : ThetaBelow state.executionEnv.depth)
    (hl : LambdaBelow state.executionEnv.depth)
    (hXstep : Xstep validJumps state = .ok (state', ret)) :
    KeepsKeys state.accountMap state'.accountMap := by
  set instr : Operation × Option (UInt256 × Nat) :=
    decode state.executionEnv.code state.machineState.pc |>.getD (.STOP, .none) with hinstr
  rcases instr with ⟨op, arg⟩
  simp [Xstep, ← hinstr] at hXstep
  split at hXstep
  · contradiction
  · rename_i stateZ cost hZ
    simp [bind, Except.bind] at hXstep
    split at hXstep
    · contradiction
    · rename_i stepped hStep
      have hZ' : Z validJumps op state = .ok (stateZ, cost) := by
        simpa [← hinstr] using hZ
      have hStep' :
          step cost (op, arg)
            { stateZ with executionEnv.depth := state.executionEnv.depth } = .ok stepped := by
        simpa [← hinstr] using hStep
      obtain ⟨hstateZ, -⟩ := Z_ok_eq_charged_cost hZ'
      subst hstateZ
      have hprefix : KeepsKeys state.accountMap stepped.accountMap :=
        step_keeps (state := { state with
          machineState.gasAvailable :=
            state.machineState.gasAvailable.subNat (memoryExpansionCost state op),
          executionEnv.depth := state.executionEnv.depth }) hθ hl hStep'
      repeat split at hXstep
      all_goals
        try
          injection hXstep with hpair
          have hstateEq : { stepped with executionEnv := state.executionEnv } = state' :=
            congrArg Prod.fst hpair
          rw [← hstateEq]
          exact hprefix
        try
          split at hXstep
          · injection hXstep with hpair
            have hstateEq : { stepped with executionEnv := state.executionEnv } = state' :=
              congrArg Prod.fst hpair
            rw [← hstateEq]
            exact hprefix
          · injection hXstep with hpair
            have hstateEq : { stepped with executionEnv := state.executionEnv } = state' :=
              congrArg Prod.fst hpair
            rw [← hstateEq]
            exact hprefix

theorem X_keeps {f : Nat} {validJumps : Array UInt256} {state state' : State} {o : ByteArray}
    (hθ : ThetaBelow state.executionEnv.depth) (hl : LambdaBelow state.executionEnv.depth)
    (hX : X f validJumps state = .ok (.success state' o)) :
    KeepsKeys state.accountMap state'.accountMap := by
  induction f generalizing state state' o with
  | zero => simp [X] at hX
  | succ f ih =>
      simp [X] at hX
      cases hstep : Xstep validJumps state with
      | error err =>
          rw [hstep] at hX
          change Except.error err = Except.ok (ExecutionResult.success state' o) at hX
          contradiction
      | ok stepRes =>
          rcases stepRes with ⟨state₁, ret⟩
          have h₁ := Xstep_keeps hθ hl hstep
          rw [hstep] at hX
          cases ret with
          | none =>
              change
                X f validJumps
                    { state₁ with executionEnv.depth := state.executionEnv.depth } =
                  Except.ok (ExecutionResult.success state' o) at hX
              exact h₁.trans (ih (state := { state₁ with executionEnv.depth := state.executionEnv.depth }) hθ hl hX)
          | some retVal =>
              rcases retVal with ⟨cause, out⟩
              cases cause with
              | success =>
                change
                  Except.ok (ExecutionResult.success state₁ out) =
                    Except.ok (ExecutionResult.success state' o) at hX
                injection hX with hres
                injection hres with hstate _hout
                rw [← hstate]
                exact h₁
              | revert =>
                change
                  Except.ok
                      (ExecutionResult.revert state₁.machineState.gasAvailable.toUInt256 out) =
                    Except.ok (ExecutionResult.success state' o) at hX
                injection hX with hres
                cases hres

/-- A frame that succeeds keeps the accounts, when the calls and creations one level below it
    do. -/
theorem Xi_keeps_of {σ σ₀ σ' : AccountMap} {g g' : UInt256} {A A' : Substate}
    {I : ExecutionEnv} {o : ByteArray} (hθ : ThetaBelow I.depth) (hl : LambdaBelow I.depth)
    (hXi : Ξ σ σ₀ g A I = .ok (.success (σ', g', A') o)) : KeepsKeys σ σ' := by
  simp [Ξ] at hXi
  change Except.bind (X (g.toNat + 1) (D_J I.code 0) (xiState σ σ₀ g A I))
      (fun result =>
        match result with
        | ExecutionResult.success evmState' o =>
            Except.ok (ExecutionResult.success
              (evmState'.accountMap,
                evmState'.machineState.gasAvailable.toUInt256, evmState'.substate) o)
        | ExecutionResult.revert g' o => Except.ok (ExecutionResult.revert g' o)) =
        Except.ok (ExecutionResult.success (σ', g', A') o) at hXi
  cases hX : X (g.toNat + 1) (D_J I.code 0) (xiState σ σ₀ g A I) with
  | error err => simp [hX, Except.bind] at hXi
  | ok res =>
      cases res with
      | revert gas out => simp [hX, Except.bind] at hXi
      | success evmState' out =>
          simp [hX, Except.bind] at hXi
          rcases hXi with ⟨⟨hσ, -, -⟩, -⟩
          rw [← hσ]
          exact X_keeps (state := xiState σ σ₀ g A I) hθ hl hX

end Frame

/-! ## Calls and creations, by depth -/

section Depth

/-- Every message call and creation deeper than `d` keeps the accounts. -/
def KeepsBelow (d : Fin 1025) : Prop :=
  ∀ e : Fin 1025, d < e → (∀ T : ThetaCall, T.e = e → KeepsKeys T.σ T.run.1) ∧
    ∀ L : LambdaCall, L.e = e → KeepsKeys L.σ L.run.2.1

theorem KeepsBelow.theta {d : Fin 1025} (h : KeepsBelow d) : ThetaBelow d :=
  fun σ σ₀ A s o r c g p v v' dt e H bvh blocks w he =>
    (h e (by rw [Fin.lt_def]; omega)).1 ⟨σ, σ₀, A, s, o, r, c, g, p, v, v', dt, e, H, bvh, blocks, w⟩
      rfl

theorem KeepsBelow.lambda {d : Fin 1025} (h : KeepsBelow d) : LambdaBelow d :=
  fun σ σ₀ A s o g p v i e ζ H bvh blocks w he =>
    (h e (by rw [Fin.lt_def]; omega)).2 ⟨σ, σ₀, A, s, o, g, p, v, i, e, ζ, H, bvh, blocks, w⟩ rfl

/-- `Θ`'s account map after a run of code keeps the accounts it started from, if the run, when
    it succeeds, keeps those of the account map after the value moved. -/
theorem KeepsKeys.thetaXi {σ σ₁ : AccountMap} {A : Substate}
    {xi : Except ExecutionException (ExecutionResult (AccountMap × UInt256 × Substate))}
    (h₁ : KeepsKeys σ σ₁)
    (hxi : ∀ {σ' g' A' out}, xi = .ok (.success (σ', g', A') out) → KeepsKeys σ₁ σ') :
    KeepsKeys σ (thetaXiAccountMap σ A xi) := by
  unfold thetaXiAccountMap thetaXiResult
  split
  · simpa using KeepsKeys.refl σ
  · simpa using KeepsKeys.refl σ
  · exact .ite (.refl σ) (h₁.trans (hxi rfl))

/-- The account map a creation's init code runs on keeps the creation's. -/
theorem LambdaCall.frame_keeps (L : LambdaCall) : KeepsKeys L.σ L.frame.1 := by
  unfold LambdaCall.frame
  simp only
  split
  · exact .refl _
  · exact (KeepsKeys.insert _ _ _).insert_right _ _

theorem theta_keeps_of {e : Fin 1025} (hdeep : KeepsBelow e) (T : ThetaCall) (he : T.e = e) :
    KeepsKeys T.σ T.run.1 := by
  subst he
  obtain ⟨σ, σ₀, A, s, o, r, c, g, p, v, v', d, e, H, bvh, blocks, w⟩ := T
  show KeepsKeys σ (Θ σ σ₀ A s o r c g p v v' d e H bvh blocks w).1
  cases c with
  | Precompiled pc =>
    rw [precompiled_Theta_accountMap_eq]
    rcases precompiled_result_accountMap_empty_or_self pc (sendEth r s v true σ) g A
      { codeOwner := r, sender := o, source := s, weiValue := v', calldata := d,
        code := default, gasPrice := p.toNat, header := H, depth := e, perm := w,
        blobVersionedHashes := bvh, blocks := blocks } with h | h
    · simp only [h]
      simpa using KeepsKeys.refl σ
    · simp only [h]
      exact .ite (.refl σ) (sendEth_keeps _ _ _ _ σ)
  | Code code =>
    rw [code_Theta_accountMap_eq']
    exact KeepsKeys.thetaXi (sendEth_keeps _ _ _ _ σ) fun hxi =>
      Xi_keeps_of (KeepsBelow.theta hdeep) (KeepsBelow.lambda hdeep) hxi

theorem lambda_keeps_of {e : Fin 1025} (hdeep : KeepsBelow e) (L : LambdaCall) (he : L.e = e) :
    KeepsKeys L.σ L.run.2.1 := by
  subst he
  have hfr := L.frame_keeps
  obtain ⟨σ, σ₀, A, s, o, g, p, v, i, e, ζ, H, bvh, blocks, w⟩ := L
  show KeepsKeys σ (Lambda σ σ₀ A s o g p v i e ζ H bvh blocks w).2.1
  generalize hr : Lambda σ σ₀ A s o g p v i e ζ H bvh blocks w = r
  unfold Lambda at hr
  simp only at hr
  split at hr
  · subst hr
    exact .refl σ
  · subst hr
    exact .refl σ
  · rename_i σSS gSS ASS out hXi
    subst hr
    exact .ite (.refl σ) ((hfr.trans (Xi_keeps_of (KeepsBelow.theta hdeep)
      (KeepsBelow.lambda hdeep) hXi)).insert_right _ _)

/-- The induction on the depth left below a call. -/
theorem keeps_core (e : Fin 1025) :
    (∀ T : ThetaCall, T.e = e → KeepsKeys T.σ T.run.1) ∧
      ∀ L : LambdaCall, L.e = e → KeepsKeys L.σ L.run.2.1 := by
  suffices key : ∀ n, ∀ e : Fin 1025, 1024 - e.val ≤ n →
      (∀ T : ThetaCall, T.e = e → KeepsKeys T.σ T.run.1) ∧
        ∀ L : LambdaCall, L.e = e → KeepsKeys L.σ L.run.2.1 from
    key _ e le_rfl
  intro n
  induction n with
  | zero =>
    intro e he
    have hdeep : KeepsBelow e := fun e' he' => by
      have := e'.isLt
      rw [Fin.lt_def] at he'
      omega
    exact ⟨theta_keeps_of hdeep, lambda_keeps_of hdeep⟩
  | succ n ih =>
    intro e he
    have hdeep : KeepsBelow e := fun e' he' => ih e' (by
      have := e'.isLt
      rw [Fin.lt_def] at he'
      omega)
    exact ⟨theta_keeps_of hdeep, lambda_keeps_of hdeep⟩

end Depth

/-! ## Lemma K -/

/-- **A message call keeps every account it starts with**, at any depth, on any account map. -/
theorem theta_keeps (T : ThetaCall) : KeepsKeys T.σ T.run.1 :=
  (keeps_core T.e).1 T rfl

/-- **A creation keeps every account it starts with**, at any depth, on any account map. -/
theorem lambda_keeps (L : LambdaCall) : KeepsKeys L.σ L.run.2.1 :=
  (keeps_core L.e).2 L rfl

/-- **A frame that succeeds keeps every account it starts with**, at any depth, on any account
    map. -/
theorem xi_keeps {σ σ₀ σ' : AccountMap} {g g' : UInt256} {A A' : Substate} {I : ExecutionEnv}
    {o : ByteArray} (h : Ξ σ σ₀ g A I = .ok (.success (σ', g', A') o)) : KeepsKeys σ σ' := by
  have hdeep : KeepsBelow I.depth := fun e _ => keeps_core e
  exact Xi_keeps_of hdeep.theta hdeep.lambda h

/-- `theta_keeps`, from the account map the call starts from. -/
theorem ThetaCall.keeps {T : ThetaCall} {σ : AccountMap} (h : T.σ = σ) : KeepsKeys σ T.run.1 :=
  h ▸ theta_keeps T

/-- `lambda_keeps`, from the account map the creation starts from. -/
theorem LambdaCall.keeps {L : LambdaCall} {σ : AccountMap} (h : L.σ = σ) : KeepsKeys σ L.run.2.1 :=
  h ▸ lambda_keeps L

end Ethereum.EVM.Invariant
