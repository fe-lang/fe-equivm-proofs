import Fe.Sonatina.Stage3.Steps.ObjLowerInv

/-!
# Running the windows of the object lowering (`s3/s4d`)

For each statement of the input and the output's window for it: the output's run of the window
(and what follows) from the erased state is matched by the input's step.  `StepSim` is the relation
between the one step of the output and the input's (`ResRel`: the values related at the declared
types, the states `erase`d), `WinRes` what the body simulation takes of a window: the input halts
(`ub` excuses), or the output halts as it does, or both go on with related environments.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-- The output's result of a step against the input's. -/
def ResRel (ds : List (Nat × Ty)) :
    SRes H.Val H.State H.Outcome → SRes H.Val H.State H.Outcome → Prop
  | .ok vs' st', .ok vs st => VTs ds vs' vs ∧ st' = st.erase
  | .halt x', .halt x => x' = x
  | _, _ => False

/-- One step of the output from `(env', st.erase)` is matched by the input's from `(env, st)`. -/
def StepSim (c : H.Ctx) (I : ExecutionEnv) (env' env : HEnv) (st : H.State) (s s' : HStmt) : Prop :=
  ∀ r', HStep c I env' st.erase s' r' →
    (∃ x, (HLang c I).Excuse x ∧ HStep c I env st s (.halt x)) ∨
      ∃ r, HStep c I env st s r ∧ ResRel s.dsts r' r

/-- What the body simulation takes of one window. -/
def WinRes (c : H.Ctx) (I : ExecutionEnv) (C' : CallRel (HLang c I)) (f : HFunc) (b k : Nat)
    (s : HStmt) (rest : List HStmt) (env : HEnv) (st : H.State) (bo : (HLang c I).BO) : Prop :=
  (∃ x, (HLang c I).Excuse x ∧ HStep c I env st s (.halt x)) ∨
  (∃ x, bo = .halt x ∧ HStep c I env st s (.halt x)) ∨
  ∃ (vs : List H.Val) (st₁ : H.State) (env₁ env₁' : HEnv), HStep c I env st s (.ok vs st₁) ∧
    H.bindVals c.structs env s.dsts vs = some env₁ ∧ EnvT f (inferRen f) b (k + 1) env₁' env₁ ∧
    ExecBodyO (HLang c I) C' env₁' rest st₁.erase bo

theorem exec_cons_nocall {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}
    {env : (HLang c I).Env} {st : (HLang c I).St} {s : HStmt} {rest : List HStmt} {bo : (HLang c I).BO}
    (hnc : ∀ g as, s.inst ≠ .base (.call g as))
    (h : ExecBodyO (HLang c I) C env (s :: rest) st bo) :
    (∃ (vs : List H.Val) (st₁ : H.State) (env₁ : HEnv), HStep c I env st s (.ok vs st₁) ∧
        H.bindVals c.structs env s.dsts vs = some env₁ ∧ ExecBodyO (HLang c I) C env₁ rest st₁ bo) ∨
      ∃ x, HStep c I env st s (.halt x) ∧ bo = .halt x := by
  cases h with
  | step h hb hr => exact .inl ⟨_, _, _, h, hb, hr⟩
  | halt h => exact .inr ⟨_, h, rfl⟩
  | call hs => exact absurd (hSyn_call.mp hs) (hnc _ _)
  | callHalt hs => exact absurd (hSyn_call.mp hs) (hnc _ _)

/-! ## Sizes -/

theorem sizeOf_lowerTy (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty), H.sizeOf structs fuel (lowerTy T) = H.sizeOf structs fuel T
  | _, .int _ => by simp [lowerTy, H.sizeOf]
  | _, .ptr _ => by simp [lowerTy, H.sizeOf]
  | _, .objRef _ => by simp [lowerTy, H.sizeOf]
  | _, .constRef _ => by simp [lowerTy, H.sizeOf]
  | _, .unit => by simp [lowerTy, H.sizeOf]
  | 0, .array _ _ => by simp [lowerTy, H.sizeOf]
  | 0, .struct _ => by simp [lowerTy, H.sizeOf]
  | fuel + 1, .array e n => by simp [lowerTy, H.sizeOf, sizeOf_lowerTy structs fuel e]
  | fuel + 1, .struct _ => by simp [lowerTy, H.sizeOf]

/-! ## The windows -/

theorem stepSim_alloc {c : H.Ctx} {I : ExecutionEnv} {env' env : HEnv} {st : H.State} {v : Nat} {T : Ty} :
    StepSim c I env' env st ⟨[(v, .objRef T)], .objAlloc T⟩
      ⟨[(v, .ptr (lowerTy T))], .base (.alloca (lowerTy T))⟩ := by
  intro r' h
  cases h with
  | ok hi => simp [H.stepInst] at hi
  | exit hi => simp [H.stepInst] at hi
  | ub hi => simp [H.stepInst] at hi
  | alloca hs hn ha hf =>
    injection hs with hs
    injection hs with hs
    subst hs
    rw [sizeOf_lowerTy] at hn
    refine .inr ⟨_, .objAlloc rfl hn ha hf, ?_⟩
    simp only [ResRel]
    refine ⟨.cons (Or.inl ?_) .nil, State.erase_allocObj st _ _ _⟩
    simp only [State.erase_blocks_size]
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

theorem gepOffset_head {structs : List (String × List Ty)} {w : H.Val → Nat} (T : Ty) {i i' : H.Val}
    (h : w i = w i') (rest : List H.Val) :
    gepOffset structs w T (i :: rest) = gepOffset structs w T (i' :: rest) := by
  cases T <;> simp [gepOffset, h]

theorem stepInst_gep_cases (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) (ty : Ty)
    (b : Operand) (idxs : List Operand) :
    (∃ vs, H.stepInst c I env st (.gep ty b idxs) = .ok vs st) ∨
      ∃ w, H.stepInst c I env st (.gep ty b idxs) = .stuck w := by
  simp only [H.stepInst]
  (repeat' split) <;> first | (left; exact ⟨_, rfl⟩) | (right; exact ⟨_, rfl⟩)

theorem stepSim_proj {c : H.Ctx} {I : ExecutionEnv} {env' env : HEnv} {st : H.State} {v : Nat} {R baseTy : Ty}
    {base base' : Operand} {idxs idxs' : List Operand} (hm : mentionsRef baseTy = false)
    {vb vb' : H.Val} {is : List H.Val} (hvb : H.evalOp env base = some vb)
    (hvb' : H.evalOp env' base' = some vb') (hrel : RefRel vb' vb)
    (hvi : idxs.mapM (H.evalOp env) = some is) (hvi' : idxs'.mapM (H.evalOp env') = some is) :
    StepSim c I env' env st ⟨[(v, .objRef R)], .objProj baseTy base idxs⟩
      ⟨[(v, .ptr (lowerTy R))], .gep (.ptr (lowerTy baseTy)) base' (.imm 64 0 :: idxs')⟩ := by
  intro r' h
  rw [lowerTy_of_mentionsRef hm] at h
  have hmap' : (Operand.imm 64 0 :: idxs').mapM (H.evalOp env') = some (.int 64 0 :: is) := by
    simp only [List.mapM_cons, hvi', H.evalOp]; rfl
  cases h with
  | ok hi =>
    simp only [H.stepInst, State.erase_word', hvb', hmap'] at hi
    split at hi
    · rename_i hsc
      simp only [Bool.and_eq_true, List.all_cons] at hsc
      have hall : is.all H.Val.isScalar = true := hsc.2.2
      split at hi
      · rename_i off pointee hoff hty
        have hoff' : gepOffset c.structs st.word (.ptr baseTy) (.int 256 0 :: is) = some off := by
          rw [gepOffset_head (structs := c.structs) (w := st.word) (.ptr baseTy) (i := .int 256 0)
            (i' := .int 64 0) rfl is]
          exact hoff
        have hvbs : vb.isScalar = true := by
          rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
          · exact hsc.1
          · rfl
        rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
        · cases vb' with
          | ptr blk o =>
            simp only [IRes.ok.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            refine .inr ⟨.ok [H.Val.ptr blk ((o + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
            · simp only [H.stepInst, hvb, hvi, hvbs, hall, Bool.and_self, if_true, hoff', Bool.and_true]
            · exact ⟨.cons (Or.inl rfl) .nil, rfl⟩
          | int bits n =>
            simp only [IRes.ok.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            refine .inr ⟨.ok [H.Val.int 256 ((n + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
            · simp only [H.stepInst, hvb, hvi, hvbs, hall, Bool.and_self, if_true, hoff', Bool.and_true]
            · exact ⟨.cons (Or.inl rfl) .nil, rfl⟩
          | agg fs => simp [H.Val.isScalar] at hvbs
        · simp only [IRes.ok.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          refine .inr ⟨.ok [H.Val.int 256 ((w0 + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
          · simp only [H.stepInst, hvb, hvi, hvbs, hall, Bool.and_self, if_true, hoff', Bool.and_true]
          · exact ⟨.cons (Or.inr ⟨b0, (o0 + off) % 2 ^ 256, (w0 + off) % 2 ^ 256, rfl, rfl,
              Nat.mod_lt _ (by positivity)⟩) .nil, rfl⟩
      · simp at hi
    · simp at hi
  | exit hi =>
    rcases stepInst_gep_cases c I env' st.erase (.ptr baseTy) base' (.imm 64 0 :: idxs') with ⟨vs, h2⟩ | ⟨w, h2⟩ <;>
      simp [h2] at hi
  | ub hi =>
    rcases stepInst_gep_cases c I env' st.erase (.ptr baseTy) base' (.imm 64 0 :: idxs') with ⟨vs, h2⟩ | ⟨w, h2⟩ <;>
      simp [h2] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

theorem gepOffset_index {structs : List (String × List Ty)} {w : H.Val → Nat} (e : Ty) (len : Nat)
    {i₀ i₀' i : H.Val} (h : w i₀ = w i₀') :
    gepOffset structs w (.ptr (lowerTy (.array e len))) [i₀, i] =
      gepOffset structs w (.ptr (.array e len)) [i₀', i] := by
  have h1 := sizeOf_lowerTy structs sizeFuel (.array e len)
  have h2 := sizeOf_lowerTy structs sizeFuel e
  simp only [lowerTy] at h1 ⊢
  simp [gepOffset, h, h1, h2]

theorem stepSim_index {c : H.Ctx} {I : ExecutionEnv} {env' env : HEnv} {st : H.State} {v : Nat} {E e : Ty}
    {len : Nat} {base base' idx idx' : Operand} {vb vb' vi : H.Val} (hvb : H.evalOp env base = some vb)
    (hvb' : H.evalOp env' base' = some vb') (hrel : RefRel vb' vb) (hvi : H.evalOp env idx = some vi)
    (hvi' : H.evalOp env' idx' = some vi) :
    StepSim c I env' env st ⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩
      ⟨[(v, .ptr (lowerTy E))], .gep (.ptr (lowerTy (.array e len))) base' [.imm 64 0, idx']⟩ := by
  intro r' h
  have hmap' : [Operand.imm 64 0, idx'].mapM (H.evalOp env') = some [.int 64 0, vi] := by
    have h0 : H.evalOp env' (.imm 64 0) = some (.int 64 0) := rfl
    simp [List.mapM_cons, h0, hvi']
  cases h with
  | ok hi =>
    simp only [H.stepInst, State.erase_word', hvb', hmap'] at hi
    split at hi
    · rename_i hsc
      simp only [Bool.and_eq_true, List.all_cons, List.all_nil] at hsc
      split at hi
      · rename_i off pointee hoff hty
        have hoff' : gepOffset c.structs st.word (.ptr (.array e len)) [.int 256 0, vi] = some off := by
          rw [← gepOffset_index (structs := c.structs) (w := st.word) e len (i₀ := .int 64 0) (i₀' := .int 256 0)
            (i := vi) rfl]
          exact hoff
        have hvbs : vb.isScalar = true := by
          rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
          · exact hsc.1
          · rfl
        have hvis : vi.isScalar = true := by simpa using hsc.2.2
        rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
        · cases vb' with
          | ptr blk o =>
            simp only [IRes.ok.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            by_cases hin : st.word vi < len
            · refine .inr ⟨.ok [H.Val.ptr blk ((o + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
              · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff', hin]
              · exact ⟨.cons (Or.inl rfl) .nil, rfl⟩
            · refine .inr ⟨.ok [H.Val.int 256 ((st.word (.ptr blk o) + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
              · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff', hin]
              · exact ⟨.cons (Or.inr ⟨blk, (o + off) % 2 ^ 256, (st.word (.ptr blk o) + off) % 2 ^ 256, rfl,
                  rfl, Nat.mod_lt _ (by positivity)⟩) .nil, rfl⟩
          | int bits n =>
            simp only [IRes.ok.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            refine .inr ⟨.ok [H.Val.int 256 ((n + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
            · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff']
            · exact ⟨.cons (Or.inl rfl) .nil, rfl⟩
          | agg fs => simp [H.Val.isScalar] at hvbs
        · simp only [IRes.ok.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          refine .inr ⟨.ok [H.Val.int 256 ((w0 + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
          · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff']
          · exact ⟨.cons (Or.inr ⟨b0, (o0 + off) % 2 ^ 256, (w0 + off) % 2 ^ 256, rfl, rfl,
              Nat.mod_lt _ (by positivity)⟩) .nil, rfl⟩
      · simp at hi
    · simp at hi
  | exit hi =>
    rcases stepInst_gep_cases c I env' st.erase (.ptr (lowerTy (.array e len))) base' [.imm 64 0, idx'] with
      ⟨vs, h2⟩ | ⟨w, h2⟩ <;> simp [h2] at hi
  | ub hi =>
    rcases stepInst_gep_cases c I env' st.erase (.ptr (lowerTy (.array e len))) base' [.imm 64 0, idx'] with
      ⟨vs, h2⟩ | ⟨w, h2⟩ <;> simp [h2] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

end Fe.Sonatina.Stage3.Place.ObjLower
