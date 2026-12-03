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
  | .ok vs' st', .ok vs st => (vs'.length = ds.length → VTs ds vs' vs) ∧ st' = st.erase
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

/-- A window of one output statement against one input statement, from the step relation. -/
theorem win_one {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c I)} {f : HFunc}
    (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s s' : HStmt} {rest : List HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hnm : ∀ ty o, s.inst ≠ .objMaterializeStack ty o) (htier : ∀ d ∈ s.dsts, tierTy c.structs d.2 = true)
    {env' env : HEnv} {st : H.State} (hE : EnvT f (inferRen f) b k env' env)
    (hd : s'.dsts = s.dsts.map lowerDst) (hnc : ∀ g as, s'.inst ≠ .base (.call g as))
    {bo : (HLang c I).BO} (hrun : ExecBodyO (HLang c I) C' env' (s' :: rest) st.erase bo)
    (hsim : StepSim c I env' env st s s') : WinRes c I C' f b k s rest env st bo := by
  rcases exec_cons_nocall hnc hrun with ⟨vs', st₁', env₁', hst', hbind', hrest⟩ | ⟨x, hst', rfl⟩
  · rcases hsim _ hst' with hx | ⟨r, hst, hrel⟩
    · exact .inl hx
    · cases r with
      | halt x => simp [ResRel] at hrel
      | ok vs st₁ =>
        obtain ⟨hv, rfl⟩ := hrel
        rw [hd] at hbind'
        have hl := (Cfg.AdceH.bindVals_iff.mp hbind').1
        rw [List.length_map] at hl
        obtain ⟨env₁, hbind, hE₁⟩ := EnvT.bind hP hb hr hs hnm htier hE (hv hl.symm) hbind'
        exact .inr (.inr ⟨vs, st₁, env₁, env₁', hst, hbind, hE₁, hrest⟩)
  · rcases hsim _ hst' with hx | ⟨r, hst, hrel⟩
    · exact .inl hx
    · cases r with
      | ok vs₂ st₂ => simp [ResRel] at hrel
      | halt x₂ =>
        have h2 : x = x₂ := hrel
        subst h2
        exact .inr (.inl ⟨x, rfl, hst⟩)

/-! ## Sizes -/

theorem sizeOf_lowerTy (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty), H.sizeOf structs fuel (lowerTy T) = H.sizeOf structs fuel T
  | _, .int _ => by simp [lowerTy, H.sizeOf]
  | _, .ptr _ => by simp [lowerTy, H.sizeOf]
  | _, .objRef _ => by simp [lowerTy, H.sizeOf]
  | _, .constRef _ => by simp [lowerTy, H.sizeOf]
  | _, .unit => by simp [lowerTy, H.sizeOf]
  | _, .enum _ => rfl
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
    refine ⟨fun _ => .cons (Or.inl ?_) .nil, State.erase_allocObj st _ _ _⟩
    simp only [State.erase_blocks_size]
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | objStoreEnum hs => cases hs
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
            · exact ⟨fun _ => .cons (Or.inl rfl) .nil, rfl⟩
          | int bits n =>
            simp only [IRes.ok.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            refine .inr ⟨.ok [H.Val.int 256 ((n + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
            · simp only [H.stepInst, hvb, hvi, hvbs, hall, Bool.and_self, if_true, hoff', Bool.and_true]
            · exact ⟨fun _ => .cons (Or.inl rfl) .nil, rfl⟩
          | agg fs => simp [H.Val.isScalar] at hvbs
          | cref t g p => simp [H.Val.isScalar] at hvbs
        · simp only [IRes.ok.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          refine .inr ⟨.ok [H.Val.int 256 ((w0 + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
          · simp only [H.stepInst, hvb, hvi, hvbs, hall, Bool.and_self, if_true, hoff', Bool.and_true]
          · exact ⟨fun _ => .cons (Or.inr ⟨b0, (o0 + off) % 2 ^ 256, (w0 + off) % 2 ^ 256, rfl, rfl,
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
  | objStoreEnum hs => cases hs
  | exhausted hs => cases hs

theorem gepOffset_index {structs : List (String × List Ty)} {w : H.Val → Nat} (e : Ty) (len : Nat)
    {i₀ i₀' i i' : H.Val} (h : w i₀ = w i₀') (h' : w i = w i') :
    gepOffset structs w (.ptr (lowerTy (.array e len))) [i₀, i] =
      gepOffset structs w (.ptr (.array e len)) [i₀', i'] := by
  have h1 := sizeOf_lowerTy structs sizeFuel (.array e len)
  have h2 := sizeOf_lowerTy structs sizeFuel e
  simp only [lowerTy] at h1 ⊢
  simp [gepOffset, h, h', h1, h2]

theorem stepSim_index {c : H.Ctx} {I : ExecutionEnv} {env' env : HEnv} {st : H.State} {v : Nat} {E e : Ty}
    {len : Nat} {base base' idx idx' : Operand} {vb vb' vi vi' : H.Val} (hvb : H.evalOp env base = some vb)
    (hvb' : H.evalOp env' base' = some vb') (hrel : RefRel vb' vb) (hvi : H.evalOp env idx = some vi)
    (hvi' : H.evalOp env' idx' = some vi') (hwi : st.word vi' = st.word vi)
    (hsi : vi'.isScalar = vi.isScalar) :
    StepSim c I env' env st ⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩
      ⟨[(v, .ptr (lowerTy E))], .gep (.ptr (lowerTy (.array e len))) base' [.imm 64 0, idx']⟩ := by
  intro r' h
  have hmap' : [Operand.imm 64 0, idx'].mapM (H.evalOp env') = some [.int 64 0, vi'] := by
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
            (i := vi') (i' := vi) rfl hwi]
          exact hoff
        have hvbs : vb.isScalar = true := by
          rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
          · exact hsc.1
          · rfl
        have hvis : vi.isScalar = true := by rw [← hsi]; simpa using hsc.2.2
        rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
        · cases vb' with
          | ptr blk o =>
            simp only [IRes.ok.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            by_cases hin : st.word vi < len
            · refine .inr ⟨.ok [H.Val.ptr blk ((o + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
              · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff', hin]
              · exact ⟨fun _ => .cons (Or.inl rfl) .nil, rfl⟩
            · refine .inr ⟨.ok [H.Val.int 256 ((st.word (.ptr blk o) + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
              · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff', hin]
              · exact ⟨fun _ => .cons (Or.inr ⟨blk, (o + off) % 2 ^ 256, (st.word (.ptr blk o) + off) % 2 ^ 256, rfl,
                  rfl, Nat.mod_lt _ (by positivity)⟩) .nil, rfl⟩
          | int bits n =>
            simp only [IRes.ok.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            refine .inr ⟨.ok [H.Val.int 256 ((n + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
            · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff']
            · exact ⟨fun _ => .cons (Or.inl rfl) .nil, rfl⟩
          | agg fs => simp [H.Val.isScalar] at hvbs
          | cref t g p => simp [H.Val.isScalar] at hvbs
        · simp only [IRes.ok.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          refine .inr ⟨.ok [H.Val.int 256 ((w0 + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
          · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff']
          · exact ⟨fun _ => .cons (Or.inr ⟨b0, (o0 + off) % 2 ^ 256, (w0 + off) % 2 ^ 256, rfl, rfl,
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
  | objStoreEnum hs => cases hs
  | exhausted hs => cases hs

theorem VTs_refl : ∀ (ds : List (Nat × Ty)) (vs : List H.Val), ds.length = vs.length → VTs ds vs vs
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: ds, v :: vs, h => .cons (VT_refl v) (VTs_refl ds vs (by simpa using h))

theorem range_int_none (st : H.State) {b w n : Nat} (hn : 0 < n) : st.range (.int b w) n = none := by
  unfold State.range
  rw [if_neg (by omega)]

theorem mload_stuck_of_not_hType (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) (a : Operand)
    {ty : Ty} (hT : Ty.hType c.structs sizeFuel ty = false) :
    ∃ w, H.stepInst c I env st (.base (.mload a ty)) = .stuck w := by
  have hv : Ty.value ty = false := by
    by_contra hh
    simp only [Bool.not_eq_false] at hh
    rw [Ty.hType_value hh] at hT
    cases hT
  simp only [H.stepInst, hv, hT]
  (repeat' split) <;> first | exact ⟨_, rfl⟩ | simp_all

theorem stepInst_objLoad_int {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {ty : Ty}
    {obj : Operand} {b w n : Nat} (hv : H.evalOp env obj = some (.int b w))
    (hT : Ty.hType c.structs sizeFuel ty = true) (hsz : H.sizeOf c.structs sizeFuel ty = some n)
    (hn : 0 < n) : H.stepInst c I env st (.objLoad ty obj) = .ub := by
  simp [H.stepInst, hv, hT, hsz, range_int_none st hn, H.Val.isScalar]

theorem stepSim_load {c : H.Ctx} {I : ExecutionEnv} {env' env : HEnv} {st : H.State} {v : Nat} {ty : Ty}
    {obj obj' : Operand} {vo vo' : H.Val} {n : Nat} (hsz : H.sizeOf c.structs sizeFuel ty = some n)
    (hn : 0 < n) (hvo : H.evalOp env obj = some vo) (hvo' : H.evalOp env' obj' = some vo')
    (hrel : RefRel vo' vo) :
    StepSim c I env' env st ⟨[(v, ty)], .objLoad ty obj⟩ ⟨[(v, ty)], .base (.mload obj' ty)⟩ := by
  intro r' h
  rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
  · have hop : H.evalOp env' obj' = H.evalOp env obj := by rw [hvo, hvo']
    cases h with
    | ok hi =>
      rcases objLoad_back hop hi with hub | ⟨hok, rfl⟩
      · exact .inl ⟨.ub, Or.inl rfl, .ub hub⟩
      · exact .inr ⟨.ok _ st, .ok hok, fun hl => VTs_refl _ _ hl.symm, rfl⟩
    | exit hi => exact (mload_not_exit hi).elim
    | ub hi => exact .inl ⟨.ub, Or.inl rfl, .ub (objLoad_back_ub hop hi)⟩
    | alloca hs => cases hs
    | objAlloc hs => cases hs
    | malloc hs => cases hs
    | objStoreEnum hs => cases hs
    | exhausted hs => cases hs
  · by_cases hT : Ty.hType c.structs sizeFuel ty = true
    · exact .inl ⟨.ub, Or.inl rfl, .ub (stepInst_objLoad_int hvo hT hsz hn)⟩
    · have hT' : Ty.hType c.structs sizeFuel ty = false := by simpa using hT
      obtain ⟨w, hw⟩ := mload_stuck_of_not_hType c I env' st.erase obj' hT'
      cases h with
      | ok hi => simp [hw] at hi
      | exit hi => simp [hw] at hi
      | ub hi => simp [hw] at hi
      | alloca hs => cases hs
      | objAlloc hs => cases hs
      | malloc hs => cases hs
      | objStoreEnum hs => cases hs
      | exhausted hs => cases hs

theorem objStore_mixed {c : H.Ctx} {I : ExecutionEnv} {env' env : HEnv} {st : H.State} {ty : Ty}
    {obj obj' val val' : Operand} {b w b0 o0 n : Nat} {vv : H.Val}
    (hsz : H.sizeOf c.structs sizeFuel ty = some n) (hn : 0 < n)
    (hvo : H.evalOp env obj = some (.int b w)) (hvv : H.evalOp env val = some vv)
    (hvo' : H.evalOp env' obj' = some (.ptr b0 o0)) (hvv' : H.evalOp env' val' = some vv) :
    H.stepInst c I env st (.objStore ty obj val) = .ub ∨
      ∀ st', ∃ w, H.stepInst c I env' st' (.base (.mstore obj' val' ty)) = .stuck w := by
  by_cases hc : Ty.hType c.structs sizeFuel ty = true ∧ vv.fitsIn c.structs ty = true
  · left
    simp [H.stepInst, hvo, hvv, hc.1, hc.2, hsz, range_int_none st hn, H.Val.isScalar]
  · right
    intro st'
    by_cases hv : Ty.value ty = true
    · have hfit : vv.fitsIn c.structs ty = vv.fits ty := Val.fitsIn_eq_fits_of_value hv vv
      have hnf : vv.fits ty = false := by
        by_contra hh
        exact hc ⟨Ty.hType_value hv, by rw [hfit]; simpa using hh⟩
      exact ⟨"a store of a type that is not a value, or of a value not of its type",
        by simp [H.stepInst, hvo', hvv', hv, hnf, H.Val.isScalar]⟩
    · have hv' : Ty.value ty = false := by simpa using hv
      refine ⟨"a store of a type that is not a value, or of a value not of its type", ?_⟩
      simp only [H.stepInst, hvo', hvv', hv', H.Val.isScalar, Bool.false_and, if_false, Bool.not_false,
        Bool.true_and, if_true]
      by_cases hT : Ty.hType c.structs sizeFuel ty = true
      · have hf : vv.fitsIn c.structs ty = false := by
          by_contra hh; exact hc ⟨hT, by simpa using hh⟩
        simp [hT, hf]
      · simp [hT]

theorem stepSim_store {c : H.Ctx} {I : ExecutionEnv} {env' env : HEnv} {st : H.State} {ty : Ty}
    {obj obj' val val' : Operand} {vo vo' vv : H.Val} {n : Nat}
    (hsz : H.sizeOf c.structs sizeFuel ty = some n) (hn : 0 < n)
    (hvo : H.evalOp env obj = some vo) (hvo' : H.evalOp env' obj' = some vo')
    (hrel : RefRel vo' vo) (hvv : H.evalOp env val = some vv) (hvv' : H.evalOp env' val' = some vv) :
    StepSim c I env' env st ⟨[], .objStore ty obj val⟩ ⟨[], .base (.mstore obj' val' ty)⟩ := by
  intro r' h
  rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
  · have hop : H.evalOp env' obj' = H.evalOp env obj := by rw [hvo, hvo']
    have hv : H.evalOp env' val' = H.evalOp env val := by rw [hvv, hvv']
    have hE := stepInst_erase c I env' st (.base (.mstore obj' val' ty)) (by intro t o h; cases h)
      (by intro n o h; cases h) (by intro n o v h; cases h)
    have hS := stepInst_objStore' c I st ty hop hv
    cases h with
    | ok hi =>
      rw [hE] at hi
      obtain ⟨st₁, h1, rfl⟩ := IRes.erase_eq_ok hi
      rw [hS] at h1
      exact .inr ⟨.ok _ st₁, .ok h1, fun hl => VTs_refl _ _ hl.symm, rfl⟩
    | exit hi =>
      rw [hE] at hi
      have h1 := IRes.erase_eq_exit hi
      rw [hS] at h1
      exact .inr ⟨.halt _, .exit h1, rfl⟩
    | ub hi =>
      rw [hE] at hi
      have h1 := IRes.erase_eq_ub hi
      rw [hS] at h1
      exact .inl ⟨.ub, Or.inl rfl, .ub h1⟩
    | alloca hs => cases hs
    | objAlloc hs => cases hs
    | malloc hs => cases hs
    | objStoreEnum hs => cases hs
    | exhausted hs => cases hs
  · rcases objStore_mixed (st := st) (I := I) hsz hn hvo hvv hvo' hvv' with hub | hstuck
    · exact .inl ⟨.ub, Or.inl rfl, .ub hub⟩
    · obtain ⟨w, hw⟩ := hstuck st.erase
      cases h with
      | ok hi => simp [hw] at hi
      | exit hi => simp [hw] at hi
      | ub hi => simp [hw] at hi
      | alloca hs => cases hs
      | objAlloc hs => cases hs
      | malloc hs => cases hs
      | objStoreEnum hs => cases hs
      | exhausted hs => cases hs

/-! ## The narrow index -/

theorem wrap_of_lt {n bits : Nat} (h : n < 2 ^ bits) : wrap bits n = n := by
  have : (n : Int) < 2 ^ bits := by exact_mod_cast h
  simp [wrap, Int.emod_eq_of_lt (by positivity) this]

theorem stepInst_cast_zext (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) {idx : Operand}
    {n w : Nat} (hv : H.evalOp env idx = some (.int w n)) (hn : n < 2 ^ 256) :
    H.stepInst c I env st (.base (.cast .zext idx (.int 256))) = .ok [.int 256 n] st := by
  have h256 : Ty.value (.int 256) = true := by simp [Ty.value, widths]
  simp [H.stepInst, hv, H.Val.isScalar, castVal, h256, CastOp.eval, H.Val.bits, Ty.bits, H.State.word,
    H.Val.word, wrap_of_lt hn]

theorem hstep_cast_zext {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {z : Nat} {idx : Operand}
    {n w : Nat} (hv : H.evalOp env idx = some (.int w n)) (hn : n < 2 ^ 256) {r : SRes H.Val H.State H.Outcome}
    (h : HStep c I env st ⟨[(z, .int 256)], .base (.cast .zext idx (.int 256))⟩ r) :
    r = .ok [.int 256 n] st := by
  have hi := stepInst_cast_zext c I env st hv hn
  cases h with
  | ok h' => simp only [] at h'; rw [hi] at h'; cases h'; rfl
  | exit h' => simp only [] at h'; rw [hi] at h'; cases h'
  | ub h' => simp only [] at h'; rw [hi] at h'; cases h'
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | objStoreEnum hs => cases hs
  | exhausted hs => cases hs

/-- A narrow `obj.index`: the output casts the index and then indexes. -/
theorem win_narrow {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c I)} {f : HFunc}
    (hP : hPre f = true) {b k : Nat} {blk : HBlock} {rest : List HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    {v z : Nat} {E e : Ty} {len w : Nat} {base idx : Operand}
    (hs : blk.body[k]? = some ⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩)
    {env' env : HEnv} {st : H.State} (hE : EnvT f (inferRen f) b k env' env)
    (hz : Fresh f z) (hTb : ∀ x, base = .var x → f.Decl x (.objRef (.array e len)))
    (hTi : ∀ x, idx = .var x → f.Decl x (.int w))
    (hdb : ∀ x, base = .var x → DomAt f.skel f.dom b k x)
    (hdi : ∀ x, idx = .var x → DomAt f.skel f.dom b k x)
    {vb : H.Val} (hvb : H.evalOp env base = some vb) {n : Nat} (hvi : H.evalOp env idx = some (.int w n))
    (hn : n < 2 ^ w) (hw : w < 256) {bo : (HLang c I).BO}
    (hrun : ExecBodyO (HLang c I) C' env'
      (⟨[(z, .int 256)], .base (.cast .zext (renOp (S11a.renId (inferRen f)) idx) (.int 256))⟩ ::
        ⟨[(v, .ptr (lowerTy E))], .gep (.ptr (lowerTy (.array e len)))
          (renOp (S11a.renId (inferRen f)) base) [.imm 64 0, .var z]⟩ :: rest) st.erase bo) :
    WinRes c I C' f b k ⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩ rest env st bo := by
  have hn256 : n < 2 ^ 256 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨vi', hvi', hVT⟩ := hE.eval hTi hdi hvi
  have hvi'' : vi' = .int w n := (VT_eq (T := .int w) (by intro U hU; cases hU)).mp hVT
  subst hvi''
  rcases exec_cons_nocall (by intro g as h; cases h) hrun with ⟨vs₁, st₁', env₁', hst', hbind', hrest⟩ |
    ⟨x, hst', rfl⟩
  · have h1 := hstep_cast_zext hvi' hn256 hst'
    cases h1
    obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbind'
    simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil] at hrest
    have hE₁ := hE.fresh hz (.int 256 n)
    obtain ⟨vb', hvb', hrel⟩ := hE₁.eval hTb hdb hvb
    refine win_one hP hb hr hs (by intro ty o h; cases h) (by intro d hd; simp at hd; subst hd; rfl) hE₁
      rfl (by intro g as h; cases h) hrest ?_
    refine stepSim_index (vi' := .int 256 n) hvb hvb' hrel hvi ?_ rfl rfl
    simp [H.evalOp, insert_get]
  · have h1 := hstep_cast_zext hvi' hn256 hst'
    cases h1

/-! ## The deleted `obj.materialize.stack` -/

theorem win_mat {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c I)} {f : HFunc}
    (hP : hPre f = true) {b k : Nat} {blk : HBlock} {vR vO : Nat} {ty : Ty} {rest : List HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(vR, .ptr ty)], .objMaterializeStack ty (.var vO)⟩)
    (hmem : (vR, vO) ∈ inferRen f) (hnd : ((inferRen f).map (·.1)).Nodup)
    (hD : f.Decl vO (.objRef ty)) (hl : (inferRen f).lookup vO = none)
    {env' env : HEnv} {st : H.State} (hE : EnvT f (inferRen f) b k env' env)
    (hpi : PointInv f c.structs b k env) {bo : (HLang c I).BO}
    (hrun : ExecBodyO (HLang c I) C' env' rest st.erase bo) :
    WinRes c I C' f b k ⟨[(vR, .ptr ty)], .objMaterializeStack ty (.var vO)⟩ rest env st bo := by
  obtain ⟨val, hval, hfit⟩ := stmt_uses hP hb hr hs hpi (.var vO)
    (by simp [H.HInst.args, H.HInst.skel, Inst.args])
  have hfit' := hfit vO (.objRef ty) rfl hD
  cases val with
  | int bb w => exact .inl ⟨.ub, Or.inl rfl, .ub (by simp [H.stepInst, hval])⟩
  | agg fs => simp [H.Val.fitsIn, Ty.fieldTys] at hfit'
  | cref t g p => simp [H.Val.fitsIn] at hfit'
  | ptr bb o =>
    have ho : o < 2 ^ 256 := by simpa [H.Val.fitsIn] using hfit'
    have hx : env[vO]? = some (.ptr bb o) := hval
    have hst : H.stepInst c I env st (.objMaterializeStack ty (.var vO)) = .ok [.ptr bb o] st := by
      simp [H.stepInst, hval, H.Val.isScalar]
    refine .inr (.inr ⟨[.ptr bb o], st, env.insert vR (.ptr bb o), env', .ok hst, ?_, ?_, hrun⟩)
    · refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
      intro z hz
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hz
      subst hz
      simp only [H.Val.fitsIn, decide_eq_true_eq]
      exact ho
    · exact hE.mat hP hb hs rfl hmem hnd hD hl hx

/-! ## The statements the pass leaves -/

theorem Inst.mapTy_id {i : Inst} (h : ∀ T ∈ i.tys, lowerTy T = T) : i.mapTy lowerTy = i := by
  cases i <;> simp_all [Inst.mapTy, Inst.tys]

theorem AggArg.mapTy_id {a : AggArg} (h : ∀ T, a = .zero T → lowerTy T = T) : a.mapTy lowerTy = a := by
  cases a with
  | op o => rfl
  | zero T => simp [AggArg.mapTy, h T rfl]

theorem HInst.mapTy_id {i : HInst} (h : ∀ T ∈ i.tys, lowerTy T = T) : i.mapTy lowerTy = i := by
  cases i with
  | base i => simp only [HInst.mapTy, HInst.base.injEq]; exact Inst.mapTy_id (by simpa [HInst.tys] using h)
  | aggMake ty args =>
    simp only [HInst.tys, List.mem_cons, forall_eq_or_imp] at h
    have hargs : args.map (AggArg.mapTy lowerTy) = args := by
      conv_rhs => rw [← List.map_id args]
      refine List.map_congr_left fun a ha => ?_
      exact AggArg.mapTy_id (fun T hT => h.2 T (List.mem_filterMap.mpr ⟨a, ha, by rw [hT]⟩))
    simp only [HInst.mapTy, hargs, h.1]
  | _ => simp_all [HInst.mapTy, HInst.tys]

theorem AggArg.mapTy_mapOp (g : Ty → Ty) (h : Operand → Operand) (a : AggArg) :
    (a.mapOp h).mapTy g = (a.mapTy g).mapOp h := by
  cases a <;> rfl

theorem HInst.mapTy_mapOps (g : Ty → Ty) (h : Operand → Operand) (i : HInst) :
    (i.mapOps h).mapTy g = (i.mapTy g).mapOps h := by
  cases i with
  | base i => cases i <;> rfl
  | aggMake ty args =>
    simp only [HInst.mapOps, HInst.mapTy, HInst.aggMake.injEq, true_and, List.map_map]
    exact List.map_congr_left fun a _ => AggArg.mapTy_mapOp g h a
  | _ => rfl

theorem HInst.mapOps_ne_call {g : Operand → Operand} {i : HInst}
    (h : ∀ n as, i ≠ .base (.call n as)) : ∀ n as, i.mapOps g ≠ .base (.call n as) := by
  intro n as hh
  cases i with
  | base i =>
    cases i <;> simp_all [HInst.mapOps, Inst.mapOps]
  | _ => simp [HInst.mapOps] at hh

theorem HInst.mapTy_ne_call {g : Ty → Ty} {i : HInst}
    (h : ∀ n as, i ≠ .base (.call n as)) : ∀ n as, i.mapTy g ≠ .base (.call n as) := by
  intro n as hh
  cases i with
  | base i =>
    cases i <;> simp_all [HInst.mapTy, Inst.mapTy]
  | _ => simp [HInst.mapTy] at hh

/-- A step on the erased state is the step on the state, with the state erased. -/
theorem hstep_erase {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt}
    {r' : SRes H.Val H.State H.Outcome} (hna : ∀ ty, s.inst ≠ .objAlloc ty)
    (hnl : ∀ ty o, s.inst ≠ .objLoad ty o) (hnt : ∀ n o, s.inst ≠ .enumGetTag n o)
    (hnv : ∀ n o v, s.inst ≠ .enumAssertVariantRef n o v) (hns : ∀ ty o v, s.inst ≠ .objStoreV ty o v)
    (h : HStep c I env st.erase s r') :
    ∃ r, HStep c I env st s r ∧ (match r', r with
      | .ok vs' st', .ok vs st₁ => vs' = vs ∧ st' = st₁.erase
      | .halt x', .halt x => x' = x
      | _, _ => False) := by
  have hE := stepInst_erase c I env st s.inst hnl hnt hnv
  cases h with
  | ok hi =>
    rw [hE] at hi
    obtain ⟨st₁, h1, rfl⟩ := IRes.erase_eq_ok hi
    exact ⟨.ok _ st₁, .ok h1, rfl, rfl⟩
  | exit hi =>
    rw [hE] at hi
    exact ⟨.halt _, .exit (IRes.erase_eq_exit hi), rfl⟩
  | ub hi =>
    rw [hE] at hi
    exact ⟨.halt _, .ub (IRes.erase_eq_ub hi), rfl⟩
  | alloca hs hn ha hf =>
    exact ⟨_, .alloca hs hn ha hf, by rw [State.erase_blocks_size], State.erase_alloc st .alloca _ _ _⟩
  | objAlloc hs hn ha hf => exact absurd hs (hna _)
  | objStoreEnum hs => exact absurd hs (hns _ _ _)
  | malloc hs hv hsc hbud ha hf =>
    rw [State.erase_word] at hbud ha hf
    refine ⟨_, .malloc hs hv hsc hbud ha hf, by rw [State.erase_blocks_size], ?_⟩
    simp only [State.erase_word, State.erase_heapReq]
    exact State.erase_alloc_heapReq st .malloc _ _ _ _
  | exhausted hs hv hsc hbud =>
    rw [State.erase_word] at hbud
    exact ⟨.halt _, .exhausted hs hv hsc hbud, rfl⟩

theorem isObj_false {i : HInst} (h : HInst.isObj i = false) :
    (∀ ty, i ≠ .objAlloc ty) ∧ (∀ ty o, i ≠ .objLoad ty o) ∧ (∀ ty o, i ≠ .objMaterializeStack ty o) ∧
      (∀ n o, i ≠ .enumGetTag n o) ∧ (∀ n o v, i ≠ .enumAssertVariantRef n o v) ∧
      (∀ ty o v, i ≠ .objStoreV ty o v) := by
  cases i <;> simp_all [HInst.isObj]

/-- A statement the pass leaves (no reference in it, no object instruction, no call): the output's is the
    input's with its operands renamed. -/
theorem win_plain {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c I)} {f : HFunc}
    (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} {rest : List HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hno : HInst.isObj s.inst = false) (hnc : ∀ g as, s.inst ≠ .base (.call g as))
    (htier : ∀ d ∈ s.dsts, tierTy c.structs d.2 = true) (hdd : s.dsts.map lowerDst = s.dsts)
    (hty : s.inst.mapTy lowerTy = s.inst) {env' env : HEnv} {st : H.State}
    (hE : EnvT f (inferRen f) b k env' env)
    (hag : ∀ o ∈ s.inst.ops, H.evalOp env' (renOp (S11a.renId (inferRen f)) o) = H.evalOp env o)
    {bo : (HLang c I).BO}
    (hrun : ExecBodyO (HLang c I) C' env' (lowerStmt (inferRen f) s :: rest) st.erase bo) :
    WinRes c I C' f b k s rest env st bo := by
  obtain ⟨hna, hnl, hnm, hnt, hnv, hns⟩ := isObj_false hno
  have hlow : lowerStmt (inferRen f) s = s.mapOps (renOp (S11a.renId (inferRen f))) := by
    simp only [lowerStmt, HStmt.mapOps, HInst.mapTy_mapOps, hty, hdd]
  rw [hlow] at hrun
  refine win_one hP hb hr hs hnm htier hE (by simp [HStmt.mapOps, hdd]) ?_ hrun ?_
  · exact HInst.mapOps_ne_call hnc
  · intro r' h
    have h1 := hstep_mapOps hag h
    obtain ⟨r, hst, hrel⟩ := hstep_erase hna hnl hnt hnv hns h1
    refine .inr ⟨r, hst, ?_⟩
    cases r' <;> cases r <;> simp only [ResRel] at hrel ⊢
    · obtain ⟨rfl, rfl⟩ := hrel
      exact ⟨fun hl => VTs_refl _ _ hl.symm, rfl⟩
    · exact hrel

/-! ## `select` of references -/

theorem VT_isScalar {T : Ty} {v' v : H.Val} (h : VT T v' v) : v'.isScalar = v.isScalar := by
  cases T with
  | objRef U =>
    rcases h with rfl | ⟨b, o, w, rfl, rfl, -⟩ <;> rfl
  | _ => simp only [VT] at h; subst h; rfl

theorem stepInst_select_cases (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) (x a b : Operand) :
    (∃ vs, H.stepInst c I env st (.base (.select x a b)) = .ok vs st) ∨
      ∃ w, H.stepInst c I env st (.base (.select x a b)) = .stuck w := by
  simp only [H.stepInst]
  (repeat' split) <;> first | (left; exact ⟨_, rfl⟩) | (right; exact ⟨_, rfl⟩)

theorem stepSim_select {c : H.Ctx} {I : ExecutionEnv} {env' env : HEnv} {st : H.State} {v : Nat} {D : Ty}
    {cnd cnd' a a' b b' : Operand} {x va va' vb vb' : H.Val} (hx : H.evalOp env cnd = some x)
    (hx' : H.evalOp env' cnd' = some x) (ha : H.evalOp env a = some va) (ha' : H.evalOp env' a' = some va')
    (hb : H.evalOp env b = some vb) (hb' : H.evalOp env' b' = some vb') (hVa : VT D va' va)
    (hVb : VT D vb' vb) :
    StepSim c I env' env st ⟨[(v, D)], .base (.select cnd a b)⟩
      ⟨[(v, lowerTy D)], .base (.select cnd' a' b')⟩ := by
  intro r' h
  have hsa := VT_isScalar hVa
  have hsb := VT_isScalar hVb
  cases h with
  | ok hi =>
    simp only [H.stepInst, hx', ha', hb', State.erase_word] at hi
    split at hi
    · rename_i hxs
      split at hi
      · rename_i has
        split at hi
        · rename_i hbs
          simp only [IRes.ok.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have hin : H.stepInst c I env st (.base (.select cnd a b)) =
              .ok [if st.word x != 0 then va else vb] st := by
            simp only [H.stepInst, hx, ha, hb, hxs, if_true]
            rw [hsa] at has; rw [hsb] at hbs
            simp [has, hbs]
          refine .inr ⟨.ok [if st.word x != 0 then va else vb] st, .ok hin, fun _ => ?_, rfl⟩
          refine .cons ?_ .nil
          by_cases hz : (st.word x != 0) = true
          · simp [hz, hVa]
          · simp [hz, hVb]
        · simp at hi
      · simp at hi
    · simp at hi
  | exit hi =>
    rcases stepInst_select_cases c I env' st.erase cnd' a' b' with ⟨vs, h2⟩ | ⟨w, h2⟩ <;> simp [h2] at hi
  | ub hi =>
    rcases stepInst_select_cases c I env' st.erase cnd' a' b' with ⟨vs, h2⟩ | ⟨w, h2⟩ <;> simp [h2] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | objStoreEnum hs => cases hs
  | exhausted hs => cases hs

end Fe.Sonatina.Stage3.Place.ObjLower
