import Fe.Sonatina.Cfg.FrameRun

/-!
# Pointer validity along a run

`HStep.valid`, `ExecBodyO.valid`, `OneBlock.valid`, `ExecBlocksO.valid`, `depth_valid`,
`ExecFunc.valid_calls`: the pattern of `Cfg/RunFacts.lean` (`State.Ext` along a run), with the
environment and memory validity of `PtrValid.lean`.  Calls are answered by a relation `C` with
`CallValid C`: from valid arguments and valid memory, a result is in a state that has every block
of the one the call was made in (`State.Ext`), holds valid values and valid memory, and keeps the blocks
no argument and no memory reaches (`FrameAt`, `FrameRun.lean`: `ExecBodyO.frame`, `OneBlock.frame`,
`ExecBlocksO.frame`).  The module's own `ExecFunc`s are such (`ExecFunc.valid_calls`: by the depth of
the call).
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

section run

variable {c : H.Ctx} {I : ExecutionEnv}

/-- A statement of H that goes on gives valid values in a state with valid memory. -/
theorem HStep.valid {env : H.HEnv} {st st' : H.State} {s : H.HStmt} {vals : List H.Val}
    (h : HStep c I env st s (.ok vals st')) (he : EnvValid st.blocks.size env) (hm : MemValid st) :
    (∀ v ∈ vals, v.Valid st'.blocks.size) ∧ MemValid st' := by
  cases h with
  | ok h =>
    have := stepInst_valid (c := c) (I := I) he hm s.inst
    rw [h] at this
    obtain ⟨hv, hsz, hm'⟩ := this
    rw [hsz]
    exact ⟨hv, hm'⟩
  | alloca hs hn ha hf =>
    refine ⟨fun v hv => ?_, hm.alloc _ _ _ _⟩
    simp only [List.mem_singleton] at hv
    subst hv
    show st.blocks.size < (st.alloc _ _ _ _).blocks.size
    simp [State.alloc]
  | objAlloc hs hn ha hf =>
    refine ⟨fun v hv => ?_, hm.allocObj _ _ _⟩
    simp only [List.mem_singleton] at hv
    subst hv
    show st.blocks.size < (st.allocObj _ _ _).blocks.size
    rw [allocObj_size]
    omega
  | malloc hs hv hsc hbud ha hf =>
    refine ⟨fun v hv => ?_, (hm.alloc _ _ _ _).heapReq _⟩
    simp only [List.mem_singleton] at hv
    subst hv
    show st.blocks.size < (st.alloc _ _ _ _).blocks.size
    simp [State.alloc]

/-- A call relation that keeps pointers valid and the blocks a call does not reach. -/
def CallValid (C : CallRel (HLang c I)) : Prop :=
  ∀ g vs st rs st', C g vs st (.ret rs st') → (∀ v ∈ vs, v.Valid st.blocks.size) → MemValid st →
    st.Ext st' ∧ (∀ v ∈ rs, v.Valid st'.blocks.size) ∧ MemValid st' ∧ FrameAt vs st rs st'

/-- A run of statements keeps the environment and the memory valid. -/
theorem ExecBodyO.valid {C : CallRel (HLang c I)} (hC : CallValid C) {env : (HLang c I).Env}
    {body : List H.HStmt} {st : (HLang c I).St} {o : (HLang c I).BO}
    (h : ExecBodyO (HLang c I) C env body st o) :
    EnvValid st.blocks.size env → MemValid st → ∀ env' st', o = .cont env' st' →
      EnvValid st'.blocks.size env' ∧ MemValid st' ∧ st.Ext st' := by
  induction h with
  | nil =>
    intro he hm env' st' ho
    cases ho
    exact ⟨he, hm, H.State.Ext.refl _⟩
  | step hs hb hr ih =>
    rename_i env0 envN s rest st0 stN vs o0
    intro he hm env' st' ho
    obtain ⟨hv, hm1⟩ := HStep.valid hs he hm
    have hext := HStep.ext hs
    have he1 : EnvValid stN.blocks.size envN :=
      bindVals_valid (he.mono hext.size_le) hv hb
    obtain ⟨he2, hm2, hext2⟩ := ih he1 hm1 env' st' ho
    exact ⟨he2, hm2, hext.trans hext2⟩
  | halt hs => intro he hm env' st' ho; cases ho
  | call hs ha hc hb hr ih =>
    rename_i env0 envN s rest st0 stN g as vs rs o0
    intro he hm env' st' ho
    have hargs : ∀ v ∈ vs, v.Valid st0.blocks.size := mapM_evalOp_valid he ha
    obtain ⟨hext, hrs, hm1, -⟩ := hC g vs st0 rs stN hc hargs hm
    have he1 : EnvValid stN.blocks.size envN :=
      bindVals_valid (he.mono hext.size_le) hrs hb
    obtain ⟨he2, hm2, hext2⟩ := ih he1 hm1 env' st' ho
    exact ⟨he2, hm2, hext.trans hext2⟩
  | callHalt hs ha hc => intro he hm env' st' ho; cases ho

/-- Entering a block from a valid environment gives a valid one. -/
theorem enter_valid {n : Nat} {structs : List (String × List Ty)} {env env₁ : H.HEnv} {prev : Option Nat}
    {b : H.HBlock} (he : EnvValid n env) (h : H.enter structs env prev b = some env₁) : EnvValid n env₁ := by
  unfold H.enter at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vals, hv, hb⟩ := h
  refine bindVals_valid he ?_ hb
  refine mapM_some_forall hv fun phi _ v hphi => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hphi
  obtain ⟨p, -, ⟨o, k⟩, -, hev⟩ := hphi
  exact evalOp_valid he hev

/-- A terminator that returns returns valid values. -/
theorem stepTerm_ret_valid {n : Nat} {I : ExecutionEnv} {env : H.HEnv} {st : H.State} {t : H.HTerm}
    {vs : List H.Val} (he : EnvValid n env) (h : H.stepTerm I env st t = .ret vs) : ∀ v ∈ vs, v.Valid n := by
  cases t with
  | base t =>
    cases t with
    | ret os =>
      simp only [H.stepTerm] at h
      split at h
      · next vals hvals =>
        simp only [H.TRes.ret.injEq] at h
        subst h
        exact mapM_evalOp_valid he hvals
      · cases h
    | _ =>
      simp only [H.stepTerm] at h
      repeat' split at h
      all_goals simp_all
  | returnCode o l =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals simp_all
  | revertWord s w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals simp_all
  | returnWord w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals simp_all
  | revertBareWord w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals simp_all

/-- A block of the function that goes on or returns keeps the environment and memory valid, and
    returns valid values. -/
theorem OneBlock.valid {C : CallRel (HLang c I)} (hC : CallValid C) {f : H.HFunc}
    {s : (HLang c I).BState} {n : Next (HLang c I)} (h : OneBlock (HLang c I) C f s n) :
    EnvValid s.2.2.2.blocks.size s.1 → MemValid s.2.2.2 →
      (∀ t, n = .next t → EnvValid t.2.2.2.blocks.size t.1 ∧ MemValid t.2.2.2 ∧ s.2.2.2.Ext t.2.2.2) ∧
      (∀ vs st', n = .done (.ret vs st') → (∀ v ∈ vs, v.Valid st'.blocks.size) ∧ MemValid st' ∧
        s.2.2.2.Ext st') := by
  intro he hm
  cases h with
  | goto hb hen hbody ht =>
    refine ⟨fun t ht' => ?_, fun vs st' h => (by cases h)⟩
    cases ht'
    rw [← enter_eq c I] at hen
    obtain ⟨he2, hm2, hext⟩ := ExecBodyO.valid hC hbody (enter_valid he hen) hm _ _ rfl
    rw [(hTRes_goto ht).2]
    exact ⟨he2, hm2, hext⟩
  | ret hb hen hbody ht =>
    refine ⟨fun t h => (by cases h), fun vs st' h => ?_⟩
    cases h
    rw [← enter_eq c I] at hen
    obtain ⟨he2, hm2, hext⟩ := ExecBodyO.valid hC hbody (enter_valid he hen) hm _ _ rfl
    obtain ⟨hr, hst⟩ := hTRes_ret ht
    subst hst
    exact ⟨stepTerm_ret_valid he2 hr, hm2, hext⟩
  | halt hb hen hbody ht => exact ⟨fun t h => (by cases h), fun vs st' h => (by cases h)⟩
  | bodyHalt hb hen hbody => exact ⟨fun t h => (by cases h), fun vs st' h => (by cases h)⟩

theorem ExecBlocksO.valid {C : CallRel (HLang c I)} (hC : CallValid C) {f : H.HFunc}
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f s o) :
    EnvValid s.2.2.2.blocks.size s.1 → MemValid s.2.2.2 → ∀ rs st', o = .ret rs st' →
      (∀ v ∈ rs, v.Valid st'.blocks.size) ∧ MemValid st' ∧ s.2.2.2.Ext st' := by
  induction h with
  | next h₁ _ ih =>
    intro he hm rs st' ho
    obtain ⟨he1, hm1, hext1⟩ := (OneBlock.valid hC h₁ he hm).1 _ rfl
    obtain ⟨hv, hm2, hext2⟩ := ih he1 hm1 rs st' ho
    exact ⟨hv, hm2, hext1.trans hext2⟩
  | done h₁ =>
    intro he hm rs st' ho
    subst ho
    exact (OneBlock.valid hC h₁ he hm).2 _ _ rfl

/-- A run of statements, from a valid environment and valid memory that avoid the existing blocks `U`,
    keeps the blocks of `U`, and the environment and the memory avoid `U`. -/
theorem ExecBodyO.frame {C : CallRel (HLang c I)} (hC : CallValid C) {U : Nat → Prop} {env : (HLang c I).Env}
    {body : List H.HStmt} {st : (HLang c I).St} {o : (HLang c I).BO}
    (h : ExecBodyO (HLang c I) C env body st o) :
    (∀ b, U b → b < st.blocks.size) → EnvValid st.blocks.size env → MemValid st → EnvAvoids U env →
      MemAvoids U st → ∀ env' st', o = .cont env' st' →
        EnvAvoids U env' ∧ MemAvoids U st' ∧ ∀ b, U b → st'.blocks[b]? = st.blocks[b]? := by
  induction h with
  | nil =>
    intro _ _ _ hea hma env' st' ho
    cases ho
    exact ⟨hea, hma, fun _ _ => rfl⟩
  | step hs hb hr ih =>
    rename_i env0 envN s rest st0 stN vs o0
    intro hU he hm hea hma env' st' ho
    obtain ⟨hv, hm1⟩ := HStep.valid hs he hm
    have hext := HStep.ext hs
    obtain ⟨ha, hma1, hk1⟩ := HStep.frame hs hU he hm hea hma
    obtain ⟨hea2, hma2, hk2⟩ := ih (fun b hu => Nat.lt_of_lt_of_le (hU b hu) hext.size_le)
      (bindVals_valid (he.mono hext.size_le) hv hb) hm1 (hea.bindVals ha hb) hma1 env' st' ho
    exact ⟨hea2, hma2, fun b hu => (hk2 b hu).trans (hk1 b hu)⟩
  | halt hs => intro _ _ _ _ _ _ _ ho; cases ho
  | call hs ha hc hb hr ih =>
    rename_i env0 envN s rest st0 stN g as vs rs o0
    intro hU he hm hea hma env' st' ho
    obtain ⟨hext, hrs, hm1, hF⟩ := hC g vs st0 rs stN hc (mapM_evalOp_valid he ha) hm
    obtain ⟨hk1, hra, hma1⟩ := hF U hU (mapM_evalOp_avoids hea ha) hma
    obtain ⟨hea2, hma2, hk2⟩ := ih (fun b hu => Nat.lt_of_lt_of_le (hU b hu) hext.size_le)
      (bindVals_valid (he.mono hext.size_le) hrs hb) hm1 (hea.bindVals hra hb) hma1 env' st' ho
    exact ⟨hea2, hma2, fun b hu => (hk2 b hu).trans (hk1 b hu)⟩
  | callHalt hs ha hc => intro _ _ _ _ _ _ _ ho; cases ho

/-- A block of the function that goes on or returns, from a valid environment and valid memory that avoid the existing
    blocks `U`, keeps the blocks of `U`; the environment, the memory and the values it returns avoid `U`. -/
theorem OneBlock.frame {C : CallRel (HLang c I)} (hC : CallValid C) {U : Nat → Prop} {f : H.HFunc}
    {s : (HLang c I).BState} {n : Next (HLang c I)} (h : OneBlock (HLang c I) C f s n) :
    (∀ b, U b → b < s.2.2.2.blocks.size) → EnvValid s.2.2.2.blocks.size s.1 → MemValid s.2.2.2 →
      EnvAvoids U s.1 → MemAvoids U s.2.2.2 →
      (∀ t, n = .next t →
        EnvAvoids U t.1 ∧ MemAvoids U t.2.2.2 ∧ ∀ b, U b → t.2.2.2.blocks[b]? = s.2.2.2.blocks[b]?) ∧
      (∀ vs st', n = .done (.ret vs st') →
        (∀ v ∈ vs, v.Avoids U) ∧ MemAvoids U st' ∧ ∀ b, U b → st'.blocks[b]? = s.2.2.2.blocks[b]?) := by
  intro hU he hm hea hma
  cases h with
  | goto hb hen hbody ht =>
    refine ⟨fun t ht' => ?_, fun vs st' h => (by cases h)⟩
    cases ht'
    rw [← enter_eq c I] at hen
    obtain ⟨hea2, hma2, hk⟩ := ExecBodyO.frame hC hbody hU (enter_valid he hen) hm (hea.enter hen) hma _ _ rfl
    rw [(hTRes_goto ht).2]
    exact ⟨hea2, hma2, hk⟩
  | ret hb hen hbody ht =>
    refine ⟨fun t h => (by cases h), fun vs st' h => ?_⟩
    cases h
    rw [← enter_eq c I] at hen
    obtain ⟨he2, hm2, -⟩ := ExecBodyO.valid hC hbody (enter_valid he hen) hm _ _ rfl
    obtain ⟨hea2, hma2, hk⟩ := ExecBodyO.frame hC hbody hU (enter_valid he hen) hm (hea.enter hen) hma _ _ rfl
    obtain ⟨hr, hst⟩ := hTRes_ret ht
    subst hst
    exact ⟨stepTerm_ret_avoids he2 hm2 hea2 hma2 hr, hma2, hk⟩
  | halt hb hen hbody ht => exact ⟨fun t h => (by cases h), fun vs st' h => (by cases h)⟩
  | bodyHalt hb hen hbody => exact ⟨fun t h => (by cases h), fun vs st' h => (by cases h)⟩

/-- The blocks of a function, from a valid environment and valid memory that avoid the existing blocks `U`,
    keep the blocks of `U` to the return, and the values returned and the memory avoid `U`. -/
theorem ExecBlocksO.frame {C : CallRel (HLang c I)} (hC : CallValid C) {U : Nat → Prop} {f : H.HFunc}
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f s o) :
    (∀ b, U b → b < s.2.2.2.blocks.size) → EnvValid s.2.2.2.blocks.size s.1 → MemValid s.2.2.2 →
      EnvAvoids U s.1 → MemAvoids U s.2.2.2 → ∀ rs st', o = .ret rs st' →
        (∀ v ∈ rs, v.Avoids U) ∧ MemAvoids U st' ∧ ∀ b, U b → st'.blocks[b]? = s.2.2.2.blocks[b]? := by
  induction h with
  | next h₁ _ ih =>
    intro hU he hm hea hma rs st' ho
    obtain ⟨he1, hm1, hext1⟩ := (OneBlock.valid hC h₁ he hm).1 _ rfl
    obtain ⟨hea1, hma1, hk1⟩ := (OneBlock.frame hC h₁ hU he hm hea hma).1 _ rfl
    obtain ⟨hv, hma2, hk2⟩ :=
      ih (fun b hu => Nat.lt_of_lt_of_le (hU b hu) hext1.size_le) he1 hm1 hea1 hma1 rs st' ho
    exact ⟨hv, hma2, fun b hu => (hk2 b hu).trans (hk1 b hu)⟩
  | done h₁ =>
    intro hU he hm hea hma rs st' ho
    subst ho
    exact (OneBlock.frame hC h₁ hU he hm hea hma).2 _ _ rfl

/-- Calls of the module `P` answered within depth `n` keep pointers valid and the blocks they do not reach. -/
theorem depth_valid {P : String → Option H.HFunc} :
    ∀ n, CallValid (c := c) (I := I) (Depth (HLang c I) P n)
  | 0, _, _, _, _, _, h => h.elim
  | n + 1, g, vs, st, rs, st', ⟨f, hf, e, env, he, hp, hr⟩ => by
    intro hvs hm
    have henv : EnvValid st.blocks.size env := bindVals_valid (EnvValid.empty _) hvs hp
    obtain ⟨hv, hm', hext⟩ := ExecBlocksO.valid (depth_valid n) hr henv hm rs st' rfl
    refine ⟨hext, hv, hm', fun U hU hva hma => ?_⟩
    obtain ⟨ha, hma', hk⟩ :=
      ExecBlocksO.frame (depth_valid n) hr hU henv hm ((EnvAvoids.empty U).bindVals hva hp) hma rs st' rfl
    exact ⟨hk, ha, hma'⟩

/-- The module's own runs keep pointers valid, in the state a call is made in. -/
theorem ExecFunc.valid_calls {P : String → Option H.HFunc} :
    CallValid (c := c) (I := I) (ExecFunc (HLang c I) P) := by
  intro g vs st rs st' h
  obtain ⟨n, hd⟩ := h.depth
  exact depth_valid n g vs st rs st' hd

/-! ## The words of valid values, and the section's entry -/

/-- A valid value keeps its word along a run of statements. -/
theorem ExecBodyO.word_valid {C : CallRel (HLang c I)} (hC : CallValid C) {env : (HLang c I).Env}
    {body : List H.HStmt} {st : (HLang c I).St} {o : (HLang c I).BO}
    (h : ExecBodyO (HLang c I) C env body st o) (he : EnvValid st.blocks.size env) (hm : MemValid st)
    {env' : (HLang c I).Env} {st' : (HLang c I).St} (ho : o = .cont env' st') {v : H.Val}
    (hv : v.Valid st.blocks.size) : st'.word v = st.word v :=
  (ExecBodyO.valid hC h he hm env' st' ho).2.2.word hv.inBlocks

/-- Every value of a valid environment keeps its word along a run of statements. -/
theorem ExecBodyO.env_word {C : CallRel (HLang c I)} (hC : CallValid C) {env : (HLang c I).Env}
    {body : List H.HStmt} {st : (HLang c I).St} {o : (HLang c I).BO}
    (h : ExecBodyO (HLang c I) C env body st o) (he : EnvValid st.blocks.size env) (hm : MemValid st)
    {env' : (HLang c I).Env} {st' : (HLang c I).St} (ho : o = .cont env' st') :
    ∀ (x : Nat) (v : H.Val), env[x]? = some v → st'.word v = st.word v :=
  fun x v hx => ExecBodyO.word_valid hC h he hm ho (he x v hx)

/-- A valid value keeps its word to the return of the blocks of a function. -/
theorem ExecBlocksO.word_valid {C : CallRel (HLang c I)} (hC : CallValid C) {f : H.HFunc}
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f s o)
    (he : EnvValid s.2.2.2.blocks.size s.1) (hm : MemValid s.2.2.2) {rs : List H.Val}
    {st' : (HLang c I).St} (ho : o = .ret rs st') {v : H.Val} (hv : v.Valid s.2.2.2.blocks.size) :
    st'.word v = s.2.2.2.word v :=
  (ExecBlocksO.valid hC h he hm rs st' ho).2.2.word hv.inBlocks

/-- H's own `ExecFunc` keeps pointers valid: from valid arguments and valid memory, a function that
    returns is in a state that has every block of the one it was called in, returns valid values and
    leaves valid memory. -/
theorem execFunc_valid {P : H.HSection} {g : String} {vs : List H.Val} {st : H.State}
    {rs : List H.Val} {st' : H.State} (h : H.ExecFunc P I g vs st (.ret rs st'))
    (hv : ∀ v ∈ vs, v.Valid st.blocks.size) (hm : MemValid st) :
    st.Ext st' ∧ (∀ v ∈ rs, v.Valid st'.blocks.size) ∧ MemValid st' :=
  let ⟨hext, hrs, hm', _⟩ :=
    ExecFunc.valid_calls (c := P.ctx) (P := P.module.func?) g vs st rs st' (execFunc_gen h) hv hm
  ⟨hext, hrs, hm'⟩

end run

/-- The state a section's run starts in has no block, so its memory is valid. -/
theorem MemValid.init (w : World) : MemValid (State.init w) := by
  intro b blk hb
  simp [State.init] at hb

/-- A section's entry takes no pointer (its parameters are none, and the state has no block): every
    value a run of it returns is valid, and the memory it leaves. -/
theorem entry_valid {P : H.HSection} {I : ExecutionEnv} {name : String} {w : World} {rs : List H.Val}
    {st' : H.State} (h : H.ExecFunc P I name [] (State.init w) (.ret rs st')) :
    (∀ v ∈ rs, v.Valid st'.blocks.size) ∧ MemValid st' := by
  have := execFunc_valid h (by simp) (MemValid.init w)
  exact ⟨this.2.1, this.2.2⟩

end Fe.Sonatina.Cfg
