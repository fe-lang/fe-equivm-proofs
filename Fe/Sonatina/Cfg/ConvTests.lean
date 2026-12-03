import Fe.Sonatina.Cfg.ConvInjW
import Fe.Sonatina.Cfg.InjWTests

/-!
# Tests of the convention framework (`Cfg/Conv.lean`, `Cfg/ConvInjW.lean`)
-/

namespace Fe.Sonatina.Cfg.ConvTests

open Ethereum Fe.Sonatina

variable {F B S T : Type} {Y : Syn F B S T}

/-! ## One block, by parts -/

theorem single_iff {L : Lang Y} {C : CallRel L}
    {f : F} {b : B} (hbl : Y.blocks f = [b]) (hph : Y.phis b = [])
    (hbn : ∀ e, L.bindV e [] [] = some e)
    (hng : ∀ env st d st₃, ¬ L.term env st (Y.term b) (.goto d st₃)) {args : List L.V}
    {st : L.St} {o : L.FO} :
    ExecFuncO L C f args st o ↔ ∃ env, L.bindV {} (Y.params f) args = some env ∧
      ((∃ x, ExecBodyO L C env (Y.body b) st (.halt x) ∧ o = .halt x) ∨
       ∃ env₂ st₂, ExecBodyO L C env (Y.body b) st (.cont env₂ st₂) ∧
         ((∃ vs st₃, L.term env₂ st₂ (Y.term b) (.ret vs st₃) ∧ o = .ret vs st₃) ∨
          ∃ x, L.term env₂ st₂ (Y.term b) (.halt x) ∧ o = .halt x)) := by
  have hblk : Y.block? f (Y.bid b) = some b := by simp [Syn.block?, hbl]
  have hent : ∀ env, L.enter env none b = some env := by
    intro env
    unfold Lang.enter
    simp [hph, hbn]
  constructor
  · rintro ⟨e, env, he, hp, hr⟩
    rw [hbl] at he
    simp only [List.head?_cons, Option.some.injEq] at he
    subst he
    refine ⟨env, hp, ?_⟩
    cases hr with
    | next h₁ _ =>
      obtain ⟨b₁, e₁, hb, he₁, hrest⟩ := h₁.parts
      rcases hrest with ⟨x, -, hn⟩ | ⟨e₂, st₂, r, hbody, ht, hn⟩
      · cases hn
      · cases r with
        | goto d st₃ =>
          rw [hblk] at hb
          cases hb
          rw [hent] at he₁
          cases he₁
          exact (hng _ _ _ _ ht).elim
        | ret vs st₃ => cases hn
        | halt x => cases hn
    | done h₁ =>
      obtain ⟨b₁, e₁, hb, he₁, hrest⟩ := h₁.parts
      rw [hblk] at hb
      cases hb
      rw [hent] at he₁
      cases he₁
      rcases hrest with ⟨x, hbody, hn⟩ | ⟨e₂, st₂, r, hbody, ht, hn⟩
      · cases hn
        exact .inl ⟨x, hbody, rfl⟩
      · cases r with
        | goto d st₃ => cases hn
        | ret vs st₃ =>
          cases hn
          exact .inr ⟨e₂, st₂, hbody, .inl ⟨vs, st₃, ht, rfl⟩⟩
        | halt x =>
          cases hn
          exact .inr ⟨e₂, st₂, hbody, .inr ⟨x, ht, rfl⟩⟩
  · rintro ⟨env, hp, h⟩
    refine ⟨b, env, by simp [hbl], hp, ?_⟩
    rcases h with ⟨x, hbody, rfl⟩ | ⟨e₂, st₂, hbody, ⟨vs, st₃, ht, rfl⟩ | ⟨x, ht, rfl⟩⟩
    · exact .done (.bodyHalt hblk (hent env) hbody)
    · exact .done (.ret hblk (hent env) hbody ht)
    · exact .done (.halt hblk (hent env) hbody ht)


/-! ## H: statements that neither allocate, call nor halt -/

section plain

open Fe.Sonatina.Cfg

/-- A statement the tests run in the body of a function: it does not allocate or call, and
    `stepInst` never ends the run on it. -/
def Plain (s : H.HStmt) : Prop :=
  (∀ ty, s.inst ≠ .base (.alloca ty)) ∧ (∀ a, s.inst ≠ .base (.malloc a)) ∧
  (∀ g as, s.inst ≠ .base (.call g as)) ∧ (∀ ty, s.inst ≠ .objAlloc ty) ∧
  (∀ ty o v, s.inst ≠ .objStoreV ty o v) ∧
  ∀ (c : H.Ctx) I env st, (∀ e, H.stepInst c I env st s.inst ≠ .exit e) ∧
    H.stepInst c I env st s.inst ≠ .ub

theorem hstep_plain {c : H.Ctx} {I : ExecutionEnv} {env : H.HEnv} {st : H.State} {s : H.HStmt}
    {r : SRes H.Val H.State H.Outcome} (hs : Plain s) :
    HStep c I env st s r ↔ ∃ vs st₁, H.stepInst c I env st s.inst = .ok vs st₁ ∧ r = .ok vs st₁ := by
  constructor
  · intro h
    cases h with
    | ok hi => exact ⟨_, _, hi, rfl⟩
    | exit hi => exact absurd hi ((hs.2.2.2.2.2 c I env st).1 _)
    | ub hi => exact absurd hi (hs.2.2.2.2.2 c I env st).2
    | alloca hs' => exact absurd hs' (hs.1 _)
    | objAlloc hs' => exact absurd hs' (hs.2.2.2.1 _)
    | objStoreEnum hs' => exact absurd hs' (hs.2.2.2.2.1 _ _ _)
    | malloc hs' => exact absurd hs' (hs.2.1 _)
    | exhausted hs' => exact absurd hs' (hs.2.1 _)
  · rintro ⟨vs, st₁, hi, rfl⟩
    exact .ok hi

theorem execBodyO_cons {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}
    {env : (HLang c I).Env} {s : H.HStmt} {rest : List H.HStmt} {st : (HLang c I).St}
    {o : (HLang c I).BO} (hs : Plain s) :
    ExecBodyO (HLang c I) C env (s :: rest) st o ↔ ∃ vs st₁ env₁,
      H.stepInst c I env st s.inst = .ok vs st₁ ∧ H.bindVals c.structs env s.dsts vs = some env₁ ∧
        ExecBodyO (HLang c I) C env₁ rest st₁ o := by
  constructor
  · intro h
    cases h with
    | step h hb hr =>
      obtain ⟨vs, st₁, hi, he⟩ := (hstep_plain hs).mp h
      cases he
      exact ⟨_, _, _, hi, hb, hr⟩
    | halt h =>
      obtain ⟨vs, st₁, hi, he⟩ := (hstep_plain hs).mp h
      cases he
    | call hc => exact absurd (hSyn_call.mp hc) (hs.2.2.1 _ _)
    | callHalt hc => exact absurd (hSyn_call.mp hc) (hs.2.2.1 _ _)
  · rintro ⟨vs, st₁, env₁, hi, hb, hr⟩
    exact .step (.ok hi) hb hr

theorem hstep_call_none {c : H.Ctx} {I : ExecutionEnv} {env : H.HEnv} {st : H.State}
    {d : List (Nat × Ty)} {g : String} {as : List Operand} {r : SRes H.Val H.State H.Outcome} :
    ¬ HStep c I env st ⟨d, .base (.call g as)⟩ r := by
  intro h
  cases h with
  | ok hi => simp [H.stepInst] at hi
  | exit hi => simp [H.stepInst] at hi
  | ub hi => simp [H.stepInst] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | objStoreEnum hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

theorem execBodyO_call {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}
    {env : (HLang c I).Env} {d : List (Nat × Ty)} {g : String} {as : List Operand}
    {rest : List H.HStmt} {st : (HLang c I).St} {o : (HLang c I).BO} :
    ExecBodyO (HLang c I) C env (⟨d, .base (.call g as)⟩ :: rest) st o ↔
      ∃ vs, as.mapM (H.evalOp env) = some vs ∧
        ((∃ rs st₁ env₁, C g vs st (.ret rs st₁) ∧ H.bindVals c.structs env d rs = some env₁ ∧
            ExecBodyO (HLang c I) C env₁ rest st₁ o) ∨
          ∃ x, C g vs st (.halt x) ∧ o = .halt x) := by
  constructor
  · intro h
    cases h with
    | step h => exact (hstep_call_none h).elim
    | halt h => exact (hstep_call_none h).elim
    | @call _ _ _ _ _ _ g₁ as₁ _ _ _ hs ha hc hb hr =>
      have h₁ : H.HInst.base (Inst.call g as) = .base (.call g₁ as₁) := hSyn_call.mp hs
      injection h₁ with h₂
      injection h₂ with h₃ h₄
      subst h₃ h₄
      exact ⟨_, ha, .inl ⟨_, _, _, hc, hb, hr⟩⟩
    | @callHalt _ _ _ _ g₁ as₁ _ _ hs ha hc =>
      have h₁ : H.HInst.base (Inst.call g as) = .base (.call g₁ as₁) := hSyn_call.mp hs
      injection h₁ with h₂
      injection h₂ with h₃ h₄
      subst h₃ h₄
      exact ⟨_, ha, .inr ⟨_, hc, rfl⟩⟩
  · rintro ⟨vs, ha, ⟨rs, st₁, env₁, hc, hb, hr⟩ | ⟨x, hc, rfl⟩⟩
    · exact .call (hSyn_call.mpr rfl) ha hc hb hr
    · exact .callHalt (hSyn_call.mpr rfl) ha hc

theorem execBodyO_nil {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}
    {env : (HLang c I).Env} {st : (HLang c I).St} {o : (HLang c I).BO} :
    ExecBodyO (HLang c I) C env [] st o ↔ o = .cont env st := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil

theorem plain_extract (d : List (Nat × Ty)) (a : Operand) (k : Nat) :
    Plain ⟨d, .extractConst a k⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun c I env st => ⟨fun e h => ?_, fun h => ?_⟩⟩
  · intro ty h; cases h
  · intro a h; cases h
  · intro g as h; cases h
  · intro ty h; cases h
  · intro ty o v h; cases h
  · simp only [H.stepInst] at h
    (repeat' split at h) <;> simp at h
  · simp only [H.stepInst] at h
    (repeat' split at h) <;> simp at h

theorem plain_aggMake (d : List (Nat × Ty)) (ty : Ty) (args : List H.AggArg) :
    Plain ⟨d, .aggMake ty args⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun c I env st => ⟨fun e h => ?_, fun h => ?_⟩⟩
  · intro ty h; cases h
  · intro a h; cases h
  · intro g as h; cases h
  · intro ty h; cases h
  · intro ty o v h; cases h
  · simp only [H.stepInst] at h
    (repeat' split at h) <;> simp at h
  · simp only [H.stepInst] at h
    (repeat' split at h) <;> simp at h

theorem plain_add (d : List (Nat × Ty)) (a b : Operand) :
    Plain ⟨d, .base (.bin .add a b)⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun c I env st => ⟨fun e h => ?_, fun h => ?_⟩⟩
  · intro ty h; cases h
  · intro a h; cases h
  · intro g as h; cases h
  · intro ty h; cases h
  · intro ty o v h; cases h
  · simp only [H.stepInst] at h
    (repeat' split at h) <;> simp at h
  · simp only [H.stepInst] at h
    (repeat' split at h) <;> simp at h

theorem hSyn_body (b : H.HBlock) : hSyn.body b = b.body := rfl

theorem hSyn_term (b : H.HBlock) : hSyn.term b = b.term := rfl

theorem hSyn_params (f : H.HFunc) : hSyn.params f = f.params := rfl

theorem execBodyO_extract {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}
    {env : (HLang c I).Env} {d : List (Nat × Ty)} {a : Operand} {k : Nat} {rest : List H.HStmt}
    {st : (HLang c I).St} {o : (HLang c I).BO} :
    ExecBodyO (HLang c I) C env (⟨d, .extractConst a k⟩ :: rest) st o ↔ ∃ vs st₁ env₁,
      H.stepInst c I env st (.extractConst a k) = .ok vs st₁ ∧
        H.bindVals c.structs env d vs = some env₁ ∧ ExecBodyO (HLang c I) C env₁ rest st₁ o :=
  execBodyO_cons (plain_extract d a k)

theorem execBodyO_aggMake {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}
    {env : (HLang c I).Env} {d : List (Nat × Ty)} {ty : Ty} {args : List H.AggArg}
    {rest : List H.HStmt} {st : (HLang c I).St} {o : (HLang c I).BO} :
    ExecBodyO (HLang c I) C env (⟨d, .aggMake ty args⟩ :: rest) st o ↔ ∃ vs st₁ env₁,
      H.stepInst c I env st (.aggMake ty args) = .ok vs st₁ ∧
        H.bindVals c.structs env d vs = some env₁ ∧ ExecBodyO (HLang c I) C env₁ rest st₁ o :=
  execBodyO_cons (plain_aggMake d ty args)

theorem execBodyO_add {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}
    {env : (HLang c I).Env} {d : List (Nat × Ty)} {a b : Operand}
    {rest : List H.HStmt} {st : (HLang c I).St} {o : (HLang c I).BO} :
    ExecBodyO (HLang c I) C env (⟨d, .base (.bin .add a b)⟩ :: rest) st o ↔ ∃ vs st₁ env₁,
      H.stepInst c I env st (.base (.bin .add a b)) = .ok vs st₁ ∧
        H.bindVals c.structs env d vs = some env₁ ∧ ExecBodyO (HLang c I) C env₁ rest st₁ o :=
  execBodyO_cons (plain_add d a b)

theorem term_ret_nogoto (c : H.Ctx) (I : ExecutionEnv) (os : List Operand)
    (env : (HLang c I).Env) (st : (HLang c I).St) (d : Nat) (st₃ : (HLang c I).St) :
    ¬ (HLang c I).term env st (.base (.ret os)) (.goto d st₃) := by
  intro h
  simp only [HLang, H.stepTerm] at h
  split at h <;> (try split at h) <;> simp [hTRes] at h

theorem term_ret (I : ExecutionEnv) (os : List Operand) (env : H.HEnv) (st : H.State)
    (r : TRes H.Val H.State H.Outcome) :
    hTRes st (H.stepTerm I env st (.base (.ret os))) = some r ↔
      ∃ vs, os.mapM (H.evalOp env) = some vs ∧ r = .ret vs st := by
  simp only [H.stepTerm]
  constructor
  · intro h
    split at h
    · next vs hvs =>
      simp only [hTRes, Option.some.injEq] at h
      exact ⟨vs, hvs, h.symm⟩
    · simp [hTRes] at h
  · rintro ⟨vs, hvs, rfl⟩
    simp [hvs, hTRes]

theorem step_extract_iff {c : H.Ctx} {I : ExecutionEnv} {env : H.HEnv} {st : H.State} {a k : Nat}
    {vs : List H.Val} {st₁ : H.State} :
    H.stepInst c I env st (.extractConst (.var a) k) = .ok vs st₁ ↔
      ∃ fs v, env[a]? = some (.agg fs) ∧ fs[k]? = some v ∧ vs = [v] ∧ st₁ = st := by
  simp only [H.stepInst, H.evalOp]
  constructor
  · intro h
    split at h
    · next fs hfs =>
      split at h
      · next v hv =>
        cases h
        exact ⟨fs, v, hfs, hv, rfl, rfl⟩
      · cases h
    · cases h
    · cases h
  · rintro ⟨fs, v, hfs, hv, rfl, rfl⟩
    simp [hfs, hv]

theorem step_add_iff {c : H.Ctx} {I : ExecutionEnv} {env : H.HEnv} {st : H.State} {a b : Nat}
    {vs : List H.Val} {st₁ : H.State} :
    H.stepInst c I env st (.base (.bin .add (.var a) (.var b))) = .ok vs st₁ ↔
      ∃ x y v, env[a]? = some x ∧ env[b]? = some y ∧ x.isScalar = true ∧ y.isScalar = true ∧
        H.binVal st .add x y = some v ∧ vs = [v] ∧ st₁ = st := by
  simp only [H.stepInst, H.evalOp]
  constructor
  · intro h
    split at h
    · next x hx =>
      split at h
      · next hxs =>
        split at h
        · next y hy =>
          split at h
          · next hys =>
            split at h
            · next v hv =>
              cases h
              exact ⟨x, y, v, hx, hy, hxs, hys, hv, rfl, rfl⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · rintro ⟨x, y, v, hx, hy, hxs, hys, hv, rfl, rfl⟩
    simp [hx, hy, hxs, hys, hv]

theorem bindVals_one_iff {structs : List (String × List Ty)} {env env₁ : H.HEnv} {d : Nat}
    {ty : Ty} {vs : List H.Val} :
    H.bindVals structs env [(d, ty)] vs = some env₁ ↔
      ∃ v, vs = [v] ∧ v.fitsIn structs ty = true ∧ env₁ = env.insert d v := by
  unfold H.bindVals
  constructor
  · intro h
    split at h
    · next hc =>
      cases vs with
      | nil => simp at hc
      | cons v rest =>
        cases rest with
        | nil =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.zip_cons_cons, List.zip_nil_right,
            List.all_cons, List.all_nil, Bool.and_true, List.length_cons, List.length_nil] at hc h
          cases h
          exact ⟨v, rfl, hc.2, rfl⟩
        | cons w rest => simp at hc
    · cases h
  · rintro ⟨v, rfl, hv, rfl⟩
    simp [hv]

theorem step_aggMake2_iff {c : H.Ctx} {I : ExecutionEnv} {env : H.HEnv} {st : H.State}
    {ty : Ty} {a b : Operand} {vs : List H.Val} {st₁ : H.State} :
    H.stepInst c I env st (.aggMake ty [.op a, .op b]) = .ok vs st₁ ↔
      ∃ x y, H.evalOp env a = some x ∧ H.evalOp env b = some y ∧
        ((H.Ty.hType c.structs H.sizeFuel ty && H.Val.fitsIn c.structs (.agg [x, y]) ty) ||
          (!H.Ty.hType c.structs H.sizeFuel ty && H.Ty.vType c.structs H.sizeFuel ty &&
            H.Val.fitsIn c.structs (.agg [x, y]) ty)) = true ∧
        vs = [.agg [x, y]] ∧ st₁ = st := by
  simp only [H.stepInst, List.mapM_cons, List.mapM_nil, H.evalAggArg]
  rcases hx : H.evalOp env a with _ | x
  · simp
  rcases hy : H.evalOp env b with _ | y
  · simp
  by_cases hf : (H.Ty.hType c.structs H.sizeFuel ty && H.Val.fitsIn c.structs (.agg [x, y]) ty) = true
  · have hf' := hf
    simp only [Bool.and_eq_true] at hf'
    simp [hf']
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
  · by_cases hg : (!H.Ty.hType c.structs H.sizeFuel ty && H.Ty.vType c.structs H.sizeFuel ty &&
        H.Val.fitsIn c.structs (.agg [x, y]) ty) = true
    · have hg' := hg
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg' hf
      simp [hg'.1.1, hg'.1.2, hg'.2]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf hg
      simp [hf, hg]

theorem step_aggMake1_iff {c : H.Ctx} {I : ExecutionEnv} {env : H.HEnv} {st : H.State}
    {ty : Ty} {a : Operand} {vs : List H.Val} {st₁ : H.State} :
    H.stepInst c I env st (.aggMake ty [.op a]) = .ok vs st₁ ↔
      ∃ x, H.evalOp env a = some x ∧
        ((H.Ty.hType c.structs H.sizeFuel ty && H.Val.fitsIn c.structs (.agg [x]) ty) ||
          (!H.Ty.hType c.structs H.sizeFuel ty && H.Ty.vType c.structs H.sizeFuel ty &&
            H.Val.fitsIn c.structs (.agg [x]) ty)) = true ∧
        vs = [.agg [x]] ∧ st₁ = st := by
  simp only [H.stepInst, List.mapM_cons, List.mapM_nil, H.evalAggArg]
  rcases hx : H.evalOp env a with _ | x
  · simp
  by_cases hf : (H.Ty.hType c.structs H.sizeFuel ty && H.Val.fitsIn c.structs (.agg [x]) ty) = true
  · have hf' := hf
    simp only [Bool.and_eq_true] at hf'
    simp [hf']
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
  · by_cases hg : (!H.Ty.hType c.structs H.sizeFuel ty && H.Ty.vType c.structs H.sizeFuel ty &&
        H.Val.fitsIn c.structs (.agg [x]) ty) = true
    · have hg' := hg
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg' hf
      simp [hg'.1.1, hg'.1.2, hg'.2]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf hg
      simp [hf, hg]

theorem bindVals_nil_iff {structs : List (String × List Ty)} {env env₁ : H.HEnv}
    {vs : List H.Val} :
    H.bindVals structs env [] vs = some env₁ ↔ vs = [] ∧ env₁ = env := by
  unfold H.bindVals
  cases vs with
  | nil => simp [eq_comm]
  | cons v rest => simp

theorem bindVals_two_iff {structs : List (String × List Ty)} {env env₁ : H.HEnv}
    {d₁ d₂ : Nat} {t₁ t₂ : Ty} {vs : List H.Val} :
    H.bindVals structs env [(d₁, t₁), (d₂, t₂)] vs = some env₁ ↔
      ∃ v₁ v₂, vs = [v₁, v₂] ∧ v₁.fitsIn structs t₁ = true ∧ v₂.fitsIn structs t₂ = true ∧
        env₁ = (env.insert d₁ v₁).insert d₂ v₂ := by
  unfold H.bindVals
  constructor
  · intro h
    split at h
    · next hc =>
      match vs, hc with
      | [v₁, v₂], hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.zip_cons_cons, List.zip_nil_right,
          List.all_cons, List.all_nil, Bool.and_true, List.length_cons, List.length_nil] at hc h
        cases h
        exact ⟨v₁, v₂, rfl, hc.2.1, hc.2.2, rfl⟩
    · cases h
  · rintro ⟨v₁, v₂, rfl, h₁, h₂, rfl⟩
    simp [h₁, h₂]

theorem isScalar_of_fitsIn {structs : List (String × List Ty)} {v : H.Val} {ty : Ty}
    (hty : H.Ty.value ty = true) (h : v.fitsIn structs ty = true) : v.isScalar = true :=
  H.Val.isScalar_of_fits (by rwa [H.Val.fitsIn_eq_fits_of_value hty] at h)

theorem term_stop_nogoto (c : H.Ctx) (I : ExecutionEnv)
    (env : (HLang c I).Env) (st : (HLang c I).St) (d : Nat) (st₃ : (HLang c I).St) :
    ¬ (HLang c I).term env st (.base .evmStop) (.goto d st₃) := by
  intro h
  simp [HLang, H.stepTerm, hTRes] at h

theorem term_stop (I : ExecutionEnv) (env : H.HEnv) (st : H.State)
    (r : TRes H.Val H.State H.Outcome) :
    hTRes st (H.stepTerm I env st (.base .evmStop)) = some r ↔
      r = .halt (.ends (.error (.stop .empty st.world))) := by
  simp [H.stepTerm, hTRes, eq_comm]

end plain

/-! ## Test A: an aggregate parameter becomes its leaves (S5 `expand_abi`) -/

namespace ExA

abbrev i256 : Ty := .int 256
abbrev tyP : Ty := .struct "P"

def structsP : List (String × List Ty) := [("P", [i256, i256])]

def stmt (d : Nat) (ty : Ty) (i : H.HInst) : H.HStmt := ⟨[(d, ty)], i⟩

/-- `sum(p: @P) -> i256`: the sum of the two fields. -/
def sumInBlk : H.HBlock :=
  ⟨0, [], [stmt 1 i256 (.extractConst (.var 0) 0), stmt 2 i256 (.extractConst (.var 0) 1),
    stmt 3 i256 (.base (.bin .add (.var 1) (.var 2)))], .base (.ret [.var 3])⟩

def sumIn : H.HFunc := ⟨"sum", [(0, tyP)], [i256], [sumInBlk]⟩

/-- `main`: make a pair, call `sum` on it, stop. -/
def mainInBlk : H.HBlock :=
  ⟨0, [], [stmt 0 tyP (.aggMake tyP [.op (.imm 256 3), .op (.imm 256 4)]),
    stmt 1 i256 (.base (.call "sum" [.var 0]))], .base .evmStop⟩

def mainIn : H.HFunc := ⟨"main", [], [], [mainInBlk]⟩

/-- `sum(x: i256, y: i256) -> i256`: the callee rebuilds its aggregate at its entry and runs the
    input's body. -/
def sumOutBlk : H.HBlock :=
  ⟨0, [], [stmt 0 tyP (.aggMake tyP [.op (.var 5), .op (.var 6)]),
    stmt 1 i256 (.extractConst (.var 0) 0), stmt 2 i256 (.extractConst (.var 0) 1),
    stmt 3 i256 (.base (.bin .add (.var 1) (.var 2)))], .base (.ret [.var 3])⟩

def sumOut : H.HFunc := ⟨"sum", [(5, i256), (6, i256)], [i256], [sumOutBlk]⟩

/-- The caller extracts the leaves and passes them. -/
def mainOutBlk : H.HBlock :=
  ⟨0, [], [stmt 0 tyP (.aggMake tyP [.op (.imm 256 3), .op (.imm 256 4)]),
    stmt 5 i256 (.extractConst (.var 0) 0), stmt 6 i256 (.extractConst (.var 0) 1),
    stmt 1 i256 (.base (.call "sum" [.var 5, .var 6]))], .base .evmStop⟩

def mainOut : H.HFunc := ⟨"main", [], [], [mainOutBlk]⟩

def secIn : H.HSection := ⟨⟨structsP, [sumIn, mainIn], none, []⟩, "main", [(".", 0, 0)]⟩
def secOut : H.HSection := ⟨⟨structsP, [sumOut, mainOut], none, []⟩, "main", [(".", 0, 0)]⟩

def cA : H.Ctx := secIn.ctx

theorem cA_structs : cA.structs = structsP := rfl

theorem fitsIn_pair (x y : H.Val) :
    H.Val.fitsIn structsP (.agg [x, y]) tyP = true ↔
      x.fitsIn structsP i256 = true ∧ y.fitsIn structsP i256 = true := by
  simp [H.Val.fitsIn, H.Val.fitsEach, structsP, Ty.fieldTys]

theorem sumIn_run (I : ExecutionEnv) (C : CallRel (HLang cA I)) (x y : H.Val) (st : H.State)
    (o : (HLang cA I).FO) :
    ExecFuncO (HLang cA I) C sumIn [.agg [x, y]] st o ↔
      (x.fitsIn structsP i256 = true ∧ y.fitsIn structsP i256 = true) ∧
        ∃ r, H.binVal st .add x y = some r ∧ r.fitsIn structsP i256 = true ∧
          o = .ret [r] st := by
  rw [single_iff (b := sumInBlk) rfl rfl (esLangH cA I).bindV_nil
    (fun _ _ _ _ => term_ret_nogoto cA I _ _ _ _ _)]
  simp only [hSyn_body, hSyn_term, hSyn_params, sumIn, sumInBlk, stmt, execBodyO_extract,
    execBodyO_add, execBodyO_nil, term_ret, step_extract_iff, step_add_iff, bindVals_one_iff]
  simp [cA_structs, insert_get, fitsIn_pair, H.evalOp, -getElem?_pos, List.getElem?_cons_zero]
  intro hx hy
  refine ⟨fun ⟨r, ⟨_, _, ⟨_, _, hb⟩, hr⟩, ho⟩ => ⟨r, hb, hr, ho⟩,
    fun ⟨r, hb, hr, ho⟩ => ⟨r, ⟨hx, hy, ⟨isScalar_of_fitsIn (by decide) hx, isScalar_of_fitsIn (by decide) hy, hb⟩, hr⟩,
      ho⟩⟩

theorem hType_P : H.Ty.hType structsP H.sizeFuel tyP = true := by decide

theorem sumOut_run (I : ExecutionEnv) (C : CallRel (HLang cA I)) (x y : H.Val) (st : H.State)
    (o : (HLang cA I).FO) :
    ExecFuncO (HLang cA I) C sumOut [x, y] st o ↔
      (x.fitsIn structsP i256 = true ∧ y.fitsIn structsP i256 = true) ∧
        ∃ r, H.binVal st .add x y = some r ∧ r.fitsIn structsP i256 = true ∧
          o = .ret [r] st := by
  rw [single_iff (b := sumOutBlk) rfl rfl (esLangH cA I).bindV_nil
    (fun _ _ _ _ => term_ret_nogoto cA I _ _ _ _ _)]
  simp only [hSyn_body, hSyn_term, hSyn_params, sumOut, sumOutBlk, stmt, execBodyO_aggMake,
    execBodyO_extract, execBodyO_add, execBodyO_nil, term_ret, step_aggMake2_iff,
    step_extract_iff, step_add_iff, bindVals_one_iff, bindVals_two_iff]
  simp [cA_structs, insert_get, fitsIn_pair, H.evalOp, -getElem?_pos, List.getElem?_cons_zero,
    hType_P]
  intro hx hy
  exact ⟨fun ⟨r, ⟨_, _, _, ⟨_, _, hb⟩, hr⟩, ho⟩ => ⟨r, hb, hr, ho⟩,
    fun ⟨r, hb, hr, ho⟩ => ⟨r, ⟨⟨hx, hy⟩, hx, hy, ⟨isScalar_of_fitsIn (by decide) hx, isScalar_of_fitsIn (by decide) hy, hb⟩,
      hr⟩, ho⟩⟩

def pairV : H.Val := .agg [.int 256 3, .int 256 4]

theorem fits3 : H.Val.fitsIn structsP (.int 256 3) i256 = true := by decide

theorem fits4 : H.Val.fitsIn structsP (.int 256 4) i256 = true := by decide

theorem mainIn_run (I : ExecutionEnv) (C : CallRel (HLang cA I)) (args : List H.Val)
    (st : H.State) (o : (HLang cA I).FO) :
    ExecFuncO (HLang cA I) C mainIn args st o ↔ args = [] ∧
      ((∃ r st₁, C "sum" [pairV] st (.ret [r] st₁) ∧ r.fitsIn structsP i256 = true ∧
        o = .halt (.ends (.error (.stop .empty st₁.world)))) ∨
      ∃ x, C "sum" [pairV] st (.halt x) ∧ o = .halt x) := by
  rw [single_iff (b := mainInBlk) rfl rfl (esLangH cA I).bindV_nil
    (fun _ _ _ _ => term_stop_nogoto cA I _ _ _ _)]
  simp only [hSyn_body, hSyn_term, hSyn_params, mainIn, mainInBlk, stmt, execBodyO_aggMake,
    execBodyO_call, execBodyO_nil, term_stop, step_aggMake2_iff, bindVals_one_iff,
    bindVals_nil_iff]
  simp [cA_structs, fitsIn_pair, H.evalOp, -getElem?_pos, hType_P, fits3, fits4, pairV]
  intro _
  constructor
  · rintro (⟨x, hc, rfl⟩ | ⟨st₂, ⟨r, hc, hr⟩, rfl⟩)
    · exact .inr ⟨x, hc, rfl⟩
    · exact .inl ⟨r, st₂, hc, hr, rfl⟩
  · rintro (⟨r, st₁, hc, hr, rfl⟩ | ⟨x, hc, rfl⟩)
    · exact .inr ⟨st₁, ⟨r, hc, hr⟩, rfl⟩
    · exact .inl ⟨x, hc, rfl⟩

theorem mainOut_run (I : ExecutionEnv) (C : CallRel (HLang cA I)) (args : List H.Val)
    (st : H.State) (o : (HLang cA I).FO) :
    ExecFuncO (HLang cA I) C mainOut args st o ↔ args = [] ∧
      ((∃ r st₁, C "sum" [.int 256 3, .int 256 4] st (.ret [r] st₁) ∧ r.fitsIn structsP i256 = true ∧
        o = .halt (.ends (.error (.stop .empty st₁.world)))) ∨
      ∃ x, C "sum" [.int 256 3, .int 256 4] st (.halt x) ∧ o = .halt x) := by
  rw [single_iff (b := mainOutBlk) rfl rfl (esLangH cA I).bindV_nil
    (fun _ _ _ _ => term_stop_nogoto cA I _ _ _ _)]
  simp only [hSyn_body, hSyn_term, hSyn_params, mainOut, mainOutBlk, stmt, execBodyO_aggMake,
    execBodyO_extract, execBodyO_call, execBodyO_nil, term_stop, step_aggMake2_iff,
    step_extract_iff, bindVals_one_iff, bindVals_nil_iff]
  simp [cA_structs, insert_get, fitsIn_pair, H.evalOp, -getElem?_pos, List.getElem?_cons_zero,
    hType_P, fits3, fits4]
  intro _
  constructor
  · rintro (⟨x, hc, rfl⟩ | ⟨st₂, ⟨r, hc, hr⟩, rfl⟩)
    · exact .inr ⟨x, hc, rfl⟩
    · exact .inl ⟨r, st₂, hc, hr, rfl⟩
  · rintro (⟨r, st₁, hc, hr, rfl⟩ | ⟨x, hc, rfl⟩)
    · exact .inr ⟨st₁, ⟨r, hc, hr⟩, rfl⟩
    · exact .inl ⟨x, hc, rfl⟩

/-! The conventions: `sum` takes an aggregate in the input and its two leaves in the output. -/

theorem forall₂_eq {α : Type} : ∀ {l₁ l₂ : List α}, List.Forall₂ Eq l₁ l₂ → l₁ = l₂
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [h, forall₂_eq hs]

def leafConv (I : ExecutionEnv) : Conv (Rel2.eqH cA cA I) where
  pre _ cl := ∃ x y, cl.args' = [x, y] ∧ cl.args = [.agg [x, y]] ∧ cl.st' = cl.st
  rv _ _ _ r := r.vals' = r.vals

def kA (I : ExecutionEnv) (g : String) : Conv (Rel2.eqH cA cA I) :=
  if g = "sum" then leafConv I else Conv.id _

theorem kA_sum (I : ExecutionEnv) : kA I "sum" = leafConv I := by simp [kA]

theorem kA_main (I : ExecutionEnv) : kA I "main" = Conv.id _ := by simp [kA]

theorem sum_sim (I : ExecutionEnv) {K : String → Conv (Rel2.eqH cA cA I)}
    (hsum : K "sum" = leafConv I) (C : CallRel (HLang cA I)) :
    FuncSimConv K "sum" C sumOut sumIn := by
  intro C' hC ρ c o' hpre h
  rw [hsum] at hpre
  rcases c with ⟨args', st', args, st⟩
  dsimp only at hpre h ⊢
  obtain ⟨x, y, rfl, rfl, hst⟩ := hpre
  obtain rfl : st' = st := hst
  obtain ⟨⟨hx, hy⟩, r, hb, hr, rfl⟩ := (sumOut_run I C' x y st' o').mp h
  refine ⟨.ret [r] st', (sumIn_run I C x y st' _).mpr ⟨⟨hx, hy⟩, r, hb, hr, rfl⟩, ?_⟩
  rw [hsum]
  exact .inr ⟨(), trivial, rfl, rfl⟩

theorem main_sim (I : ExecutionEnv) {K : String → Conv (Rel2.eqH cA cA I)}
    (hsum : K "sum" = leafConv I) (hmain : K "main" = Conv.id _) (C : CallRel (HLang cA I)) :
    FuncSimConv K "main" C mainOut mainIn := by
  intro C' hC ρ c o' hpre h
  rw [hmain] at hpre
  rw [hmain]
  rcases c with ⟨args', st', args, st⟩
  dsimp only at hpre h ⊢
  obtain ⟨hv, hs⟩ := hpre
  obtain rfl : args' = args := forall₂_eq hv
  obtain rfl : st' = st := hs
  have hpre : (K "sum").pre ρ ⟨[.int 256 3, .int 256 4], st', [pairV], st'⟩ := by
    rw [hsum]
    exact ⟨_, _, rfl, rfl, rfl⟩
  obtain ⟨rfl, hrun⟩ := (mainOut_run I C' _ st' o').mp h
  rcases hrun with ⟨r, st₁, hc, hr, rfl⟩ | ⟨x, hc, rfl⟩
  · obtain ⟨o₁, ho₁, hr₁⟩ := hC "sum" ρ _ _ hpre hc
    rw [hsum] at hr₁
    rcases hr₁ with ⟨y, rfl, hy⟩ | hpost
    · exact ⟨.halt y, (mainIn_run I C _ st' _).mpr ⟨rfl, .inr ⟨y, ho₁, rfl⟩⟩, .inl ⟨y, rfl, hy⟩⟩
    · cases o₁ with
      | ret rs st₂ =>
        obtain ⟨ρ₁, -, hst, hrv⟩ := hpost
        obtain rfl : st₁ = st₂ := hst
        obtain rfl : [r] = rs := hrv
        exact ⟨_, (mainIn_run I C _ st' _).mpr ⟨rfl, .inl ⟨r, st₁, ho₁, hr, rfl⟩⟩, .inr rfl⟩
      | halt y => exact hpost.elim
  · obtain ⟨o₁, ho₁, hr₁⟩ := hC "sum" ρ _ _ hpre hc
    rw [hsum] at hr₁
    rcases hr₁ with ⟨y, rfl, hy⟩ | hpost
    · exact ⟨.halt y, (mainIn_run I C _ st' _).mpr ⟨rfl, .inr ⟨y, ho₁, rfl⟩⟩, .inl ⟨y, rfl, hy⟩⟩
    · cases o₁ with
      | ret rs st₂ => exact hpost.elim
      | halt y =>
        obtain rfl : x = y := hpost
        exact ⟨_, (mainIn_run I C _ st' _).mpr ⟨rfl, .inr ⟨x, ho₁, rfl⟩⟩, .inr rfl⟩

/-- Test A: the section with the leaves refines the section with the aggregate, by
    `secRefinesH_of_conv`. -/
theorem exA_secRefines : H.SecRefines secIn secOut := by
  refine secRefinesH_of_conv (c' := cA) (c := cA) rfl rfl (R := fun I => Rel2.eqH cA cA I) kA
    (fun _ _ => ()) (fun I w => ?_) (fun I out out₀ h => ?_) rfl fun g f' hg => ?_
  · rw [show secIn.entry = "main" from rfl, kA_main]
    exact ⟨.nil, rfl⟩
  · obtain rfl : out = out₀ := h
    exact H.OutRefines.refl _
  · refine .inr ?_
    by_cases hs : g = "sum"
    · subst hs
      obtain rfl : sumOut = f' := Option.some.inj hg
      exact ⟨sumIn, rfl, fun I => sum_sim I (kA_sum I) _⟩
    by_cases hm : g = "main"
    · subst hm
      obtain rfl : mainOut = f' := Option.some.inj (by simpa [secOut, H.HModule.func?, sumOut, mainOut] using hg)
      exact ⟨mainIn, rfl, fun I => main_sim I (kA_sum I) (kA_main I) _⟩
    · exfalso
      have hs' : ¬"sum" = g := fun h => hs h.symm
      have hm' : ¬"main" = g := fun h => hm h.symm
      simp [secOut, H.HModule.func?, sumOut, mainOut, hs', hm'] at hg

/-! A function the output adds that nobody calls (its convention is `Dead`), and an unchanged
function checked by the fundamental lemma at its identity convention. -/

def helper : H.HFunc := ⟨"helper", [], [], [⟨0, [], [], .base .evmStop⟩]⟩

def extra : H.HFunc := ⟨"extra", [], [], [⟨0, [], [], .base .evmInvalid⟩]⟩

def secIn2 : H.HSection :=
  ⟨⟨structsP, [sumIn, mainIn, helper], none, []⟩, "main", [(".", 0, 0)]⟩

def secOut2 : H.HSection :=
  ⟨⟨structsP, [sumOut, mainOut, helper, extra], none, []⟩, "main", [(".", 0, 0)]⟩

/-- Nobody can call it. -/
def deadConv (I : ExecutionEnv) : Conv (Rel2.eqH cA cA I) where
  pre _ _ := False
  rv _ _ _ _ := False

def kA2 (I : ExecutionEnv) (g : String) : Conv (Rel2.eqH cA cA I) :=
  if g = "extra" then deadConv I else kA I g

theorem kA2_sum (I : ExecutionEnv) : kA2 I "sum" = leafConv I := by simp [kA2, kA]

theorem kA2_main (I : ExecutionEnv) : kA2 I "main" = Conv.id _ := by simp [kA2, kA]

theorem kA2_extra (I : ExecutionEnv) : kA2 I "extra" = deadConv I := by simp [kA2]

theorem kA2_helper (I : ExecutionEnv) : kA2 I "helper" = Conv.id _ := by simp [kA2, kA]

theorem helper_sim (I : ExecutionEnv) (C : CallRel (HLang cA I)) :
    FuncSimConv (kA2 I) "helper" C helper helper := by
  refine funcSimConv_refl (G := fun _ => False) (fundEqH cA I) ?_ (fun g' hg' => hg'.elim) ?_
  · rw [kA2_helper]
    exact Conv.Serves.refl _
  · intro b hb s hs
    simp only [hSyn, helper, List.mem_singleton] at hb
    subst hb
    exact (List.not_mem_nil (a := s) hs).elim

theorem exA_variants : H.SecRefines secIn2 secOut2 := by
  refine secRefinesH_of_conv (c' := cA) (c := cA) rfl rfl (R := fun I => Rel2.eqH cA cA I) kA2
    (fun _ _ => ()) (fun I w => ?_) (fun I out out₀ h => ?_) rfl fun g f' hg => ?_
  · rw [show secIn2.entry = "main" from rfl, kA2_main]
    exact ⟨.nil, rfl⟩
  · obtain rfl : out = out₀ := h
    exact H.OutRefines.refl _
  · by_cases hs : g = "sum"
    · subst hs
      obtain rfl : sumOut = f' := Option.some.inj hg
      exact .inr ⟨sumIn, rfl, fun I => sum_sim I (kA2_sum I) _⟩
    by_cases hm : g = "main"
    · subst hm
      obtain rfl : mainOut = f' :=
        Option.some.inj (by simpa [secOut2, H.HModule.func?, sumOut, mainOut] using hg)
      exact .inr ⟨mainIn, rfl, fun I => main_sim I (kA2_sum I) (kA2_main I) _⟩
    by_cases hh : g = "helper"
    · subst hh
      obtain rfl : helper = f' :=
        Option.some.inj (by simpa [secOut2, H.HModule.func?, sumOut, mainOut, helper] using hg)
      exact .inr ⟨helper, rfl, fun I => helper_sim I _⟩
    by_cases he : g = "extra"
    · subst he
      exact .inl fun I ρ c hpre => by rw [kA2_extra] at hpre; exact hpre
    · exfalso
      have hs' : ¬"sum" = g := fun h => hs h.symm
      have hm' : ¬"main" = g := fun h => hm h.symm
      have hh' : ¬"helper" = g := fun h => hh h.symm
      have he' : ¬"extra" = g := fun h => he h.symm
      simp [secOut2, H.HModule.func?, sumOut, mainOut, helper, extra, hs', hm', hh', he'] at hg

end ExA

/-! ## Test B: a struct field `i8` becomes `i256` (S7a `evm_legalize`) -/

namespace ExB

abbrev i8 : Ty := .int 8
abbrev i256 : Ty := .int 256
abbrev tyS : Ty := .struct "S"

/-- The input's struct table: one `i8` field. -/
def structs8 : List (String × List Ty) := [("S", [i8])]

/-- The output's: the field is widened in place. -/
def structs256 : List (String × List Ty) := [("S", [i256])]

def stmt (d : Nat) (ty : Ty) (i : H.HInst) : H.HStmt := ⟨[(d, ty)], i⟩

/-- `h(v: i8) -> i8`: through a struct. -/
def hInBlk : H.HBlock :=
  ⟨0, [], [stmt 1 tyS (.aggMake tyS [.op (.var 0)]), stmt 2 i8 (.extractConst (.var 1) 0)],
    .base (.ret [.var 2])⟩

def hIn : H.HFunc := ⟨"h", [(0, i8)], [i8], [hInBlk]⟩

def mainInBlk : H.HBlock :=
  ⟨0, [], [stmt 0 i8 (.base (.call "h" [.imm 8 5]))], .base .evmStop⟩

def mainIn : H.HFunc := ⟨"main", [], [], [mainInBlk]⟩

def hOutBlk : H.HBlock :=
  ⟨0, [], [stmt 1 tyS (.aggMake tyS [.op (.var 0)]), stmt 2 i256 (.extractConst (.var 1) 0)],
    .base (.ret [.var 2])⟩

def hOut : H.HFunc := ⟨"h", [(0, i256)], [i256], [hOutBlk]⟩

def mainOutBlk : H.HBlock :=
  ⟨0, [], [stmt 0 i256 (.base (.call "h" [.imm 256 5]))], .base .evmStop⟩

def mainOut : H.HFunc := ⟨"main", [], [], [mainOutBlk]⟩

def secIn : H.HSection := ⟨⟨structs8, [hIn, mainIn], none, []⟩, "main", [(".", 0, 0)]⟩
def secOut : H.HSection := ⟨⟨structs256, [hOut, mainOut], none, []⟩, "main", [(".", 0, 0)]⟩

/-- The two sections have different struct tables, so different contexts. -/
example : secOut.module.structs ≠ secIn.module.structs := by decide

def c8 : H.Ctx := secIn.ctx
def c256 : H.Ctx := secOut.ctx

theorem c8_structs : c8.structs = structs8 := rfl
theorem c256_structs : c256.structs = structs256 := rfl

/-- The output's `i256` is the input's `i8`, which fits in 8 bits. -/
def Wid (v' v : H.Val) : Prop := ∃ x, x < 2 ^ 8 ∧ v' = .int 256 x ∧ v = .int 8 x

/-- One world; values related by `Wid`, states and outcomes equal. -/
def widRel (I : ExecutionEnv) : Rel2 (HLang c256 I) (HLang c8 I) where
  W := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  val _ := Wid
  st _ := Eq
  halt := Eq
  env _ e' e := ∀ (k : Nat) (v' : H.Val), e'[k]? = some v' → ∃ v, e[k]? = some v ∧ Wid v' v
  val_mono _ h := h

theorem hType_S8 : H.Ty.hType structs8 H.sizeFuel tyS = true := by decide

theorem hType_S256 : H.Ty.hType structs256 H.sizeFuel tyS = true := by decide

theorem fitsIn_S8 (v : H.Val) :
    H.Val.fitsIn structs8 (.agg [v]) tyS = true ↔ v.fitsIn structs8 i8 = true := by
  simp [H.Val.fitsIn, H.Val.fitsEach, structs8, Ty.fieldTys]

theorem fitsIn_S256 (v : H.Val) :
    H.Val.fitsIn structs256 (.agg [v]) tyS = true ↔ v.fitsIn structs256 i256 = true := by
  simp [H.Val.fitsIn, H.Val.fitsEach, structs256, Ty.fieldTys]

theorem hIn_run (I : ExecutionEnv) (C : CallRel (HLang c8 I)) (args : List H.Val)
    (st : H.State) (o : (HLang c8 I).FO) :
    ExecFuncO (HLang c8 I) C hIn args st o ↔
      ∃ v, args = [v] ∧ v.fitsIn structs8 i8 = true ∧ o = .ret [v] st := by
  rw [single_iff (b := hInBlk) rfl rfl (esLangH c8 I).bindV_nil
    (fun _ _ _ _ => term_ret_nogoto c8 I _ _ _ _ _)]
  simp only [hSyn_body, hSyn_term, hSyn_params, hIn, hInBlk, stmt, execBodyO_aggMake,
    execBodyO_extract, execBodyO_nil, term_ret, step_aggMake1_iff, step_extract_iff,
    bindVals_one_iff]
  simp [c8_structs, fitsIn_S8, H.evalOp, -getElem?_pos, List.getElem?_cons_zero,
    hType_S8]
  exact ⟨fun ⟨v, ⟨h₁, h₂⟩, _, h₃⟩ => ⟨v, h₁, h₂, h₃⟩,
    fun ⟨v, h₁, h₂, h₃⟩ => ⟨v, ⟨h₁, h₂⟩, h₂, h₃⟩⟩

theorem hOut_run (I : ExecutionEnv) (C : CallRel (HLang c256 I)) (args : List H.Val)
    (st : H.State) (o : (HLang c256 I).FO) :
    ExecFuncO (HLang c256 I) C hOut args st o ↔
      ∃ v, args = [v] ∧ v.fitsIn structs256 i256 = true ∧ o = .ret [v] st := by
  rw [single_iff (b := hOutBlk) rfl rfl (esLangH c256 I).bindV_nil
    (fun _ _ _ _ => term_ret_nogoto c256 I _ _ _ _ _)]
  simp only [hSyn_body, hSyn_term, hSyn_params, hOut, hOutBlk, stmt, execBodyO_aggMake,
    execBodyO_extract, execBodyO_nil, term_ret, step_aggMake1_iff, step_extract_iff,
    bindVals_one_iff]
  simp [c256_structs, fitsIn_S256, H.evalOp, -getElem?_pos, List.getElem?_cons_zero,
    hType_S256]
  exact ⟨fun ⟨v, ⟨h₁, h₂⟩, _, h₃⟩ => ⟨v, h₁, h₂, h₃⟩,
    fun ⟨v, h₁, h₂, h₃⟩ => ⟨v, ⟨h₁, h₂⟩, h₂, h₃⟩⟩

theorem mainIn_run (I : ExecutionEnv) (C : CallRel (HLang c8 I)) (args : List H.Val)
    (st : H.State) (o : (HLang c8 I).FO) :
    ExecFuncO (HLang c8 I) C mainIn args st o ↔ args = [] ∧
      ((∃ r st₁, C "h" [.int 8 5] st (.ret [r] st₁) ∧ r.fitsIn structs8 i8 = true ∧
        o = .halt (.ends (.error (.stop .empty st₁.world)))) ∨
      ∃ x, C "h" [.int 8 5] st (.halt x) ∧ o = .halt x) := by
  rw [single_iff (b := mainInBlk) rfl rfl (esLangH c8 I).bindV_nil
    (fun _ _ _ _ => term_stop_nogoto c8 I _ _ _ _)]
  simp only [hSyn_body, hSyn_term, hSyn_params, mainIn, mainInBlk, stmt, execBodyO_call,
    execBodyO_nil, term_stop, bindVals_one_iff, bindVals_nil_iff]
  simp [c8_structs, H.evalOp, -getElem?_pos]
  intro _
  constructor
  · rintro (⟨x, hc, rfl⟩ | ⟨st₂, ⟨r, hc, hr⟩, rfl⟩)
    · exact .inr ⟨x, hc, rfl⟩
    · exact .inl ⟨r, st₂, hc, hr, rfl⟩
  · rintro (⟨r, st₁, hc, hr, rfl⟩ | ⟨x, hc, rfl⟩)
    · exact .inr ⟨st₁, ⟨r, hc, hr⟩, rfl⟩
    · exact .inl ⟨x, hc, rfl⟩

theorem mainOut_run (I : ExecutionEnv) (C : CallRel (HLang c256 I)) (args : List H.Val)
    (st : H.State) (o : (HLang c256 I).FO) :
    ExecFuncO (HLang c256 I) C mainOut args st o ↔ args = [] ∧
      ((∃ r st₁, C "h" [.int 256 5] st (.ret [r] st₁) ∧ r.fitsIn structs256 i256 = true ∧
        o = .halt (.ends (.error (.stop .empty st₁.world)))) ∨
      ∃ x, C "h" [.int 256 5] st (.halt x) ∧ o = .halt x) := by
  rw [single_iff (b := mainOutBlk) rfl rfl (esLangH c256 I).bindV_nil
    (fun _ _ _ _ => term_stop_nogoto c256 I _ _ _ _)]
  simp only [hSyn_body, hSyn_term, hSyn_params, mainOut, mainOutBlk, stmt, execBodyO_call,
    execBodyO_nil, term_stop, bindVals_one_iff, bindVals_nil_iff]
  simp [c256_structs, H.evalOp, -getElem?_pos]
  intro _
  constructor
  · rintro (⟨x, hc, rfl⟩ | ⟨st₂, ⟨r, hc, hr⟩, rfl⟩)
    · exact .inr ⟨x, hc, rfl⟩
    · exact .inl ⟨r, st₂, hc, hr, rfl⟩
  · rintro (⟨r, st₁, hc, hr, rfl⟩ | ⟨x, hc, rfl⟩)
    · exact .inr ⟨st₁, ⟨r, hc, hr⟩, rfl⟩
    · exact .inl ⟨x, hc, rfl⟩

/-- Every function has the identity convention of `widRel`: signatures change, values are related. -/
def kB (I : ExecutionEnv) (_ : String) : Conv (widRel I) := Conv.id _

theorem wid_int8 : Wid (.int 256 5) (.int 8 5) := ⟨5, by decide, rfl, rfl⟩

theorem h_sim (I : ExecutionEnv) (C : CallRel (HLang c8 I)) :
    FuncSimConv (kB I) "h" C hOut hIn := by
  intro C' hC ρ c o' hpre h
  rcases c with ⟨args', st', args, st⟩
  dsimp only at hpre h ⊢
  obtain ⟨hv, hs⟩ := hpre
  obtain rfl : st' = st := hs
  obtain ⟨v', rfl, hfit, rfl⟩ := (hOut_run I C' args' st' o').mp h
  obtain _ | ⟨hw, hrest⟩ := hv
  obtain ⟨x, hx, rfl, rfl⟩ := hw
  cases hrest
  refine ⟨.ret [.int 8 x] st', (hIn_run I C _ st' _).mpr ⟨_, rfl, ?_, rfl⟩, .inr ?_⟩
  · simp [H.Val.fitsIn]
    omega
  · exact ⟨(), trivial, rfl, .cons ⟨x, hx, rfl, rfl⟩ .nil⟩

theorem main_sim (I : ExecutionEnv) (C : CallRel (HLang c8 I)) :
    FuncSimConv (kB I) "main" C mainOut mainIn := by
  intro C' hC ρ c o' hpre h
  rcases c with ⟨args', st', args, st⟩
  dsimp only at hpre h ⊢
  obtain ⟨hv, hs⟩ := hpre
  obtain rfl : st' = st := hs
  obtain ⟨rfl, hrun⟩ := (mainOut_run I C' _ st' o').mp h
  obtain rfl : args = [] := by cases hv; rfl
  have hpre : (kB I "h").pre ρ ⟨[.int 256 5], st', [.int 8 5], st'⟩ :=
    ⟨.cons wid_int8 .nil, rfl⟩
  rcases hrun with ⟨r, st₁, hc, hr, rfl⟩ | ⟨x, hc, rfl⟩
  · obtain ⟨o₁, ho₁, hr₁⟩ := hC "h" ρ _ _ hpre hc
    rcases hr₁ with ⟨y, rfl, hy⟩ | hpost
    · exact ⟨.halt y, (mainIn_run I C _ st' _).mpr ⟨rfl, .inr ⟨y, ho₁, rfl⟩⟩, .inl ⟨y, rfl, hy⟩⟩
    · cases o₁ with
      | ret rs st₂ =>
        obtain ⟨ρ₁, -, hst, hrv⟩ := hpost
        obtain rfl : st₁ = st₂ := hst
        obtain _ | ⟨⟨x, hx, rfl, rfl⟩, hrest⟩ := hrv
        cases hrest
        exact ⟨_, (mainIn_run I C _ st' _).mpr ⟨rfl, .inl ⟨.int 8 x, st₁, ho₁,
          by simp [H.Val.fitsIn]; omega, rfl⟩⟩, .inr rfl⟩
      | halt y => exact hpost.elim
  · obtain ⟨o₁, ho₁, hr₁⟩ := hC "h" ρ _ _ hpre hc
    rcases hr₁ with ⟨y, rfl, hy⟩ | hpost
    · exact ⟨.halt y, (mainIn_run I C _ st' _).mpr ⟨rfl, .inr ⟨y, ho₁, rfl⟩⟩, .inl ⟨y, rfl, hy⟩⟩
    · cases o₁ with
      | ret rs st₂ => exact hpost.elim
      | halt y =>
        obtain rfl : x = y := hpost
        exact ⟨_, (mainIn_run I C _ st' _).mpr ⟨rfl, .inr ⟨x, ho₁, rfl⟩⟩, .inr rfl⟩

/-- Test B: the section with the widened struct refines the section with the narrow one, by
    `secRefinesH_of_conv`, with contexts that differ in the struct table. -/
theorem exB_secRefines : H.SecRefines secIn secOut := by
  refine secRefinesH_of_conv (c' := c256) (c := c8) rfl rfl (R := widRel) kB (fun _ _ => ())
    (fun I w => ⟨.nil, rfl⟩) (fun I out out₀ h => ?_) rfl fun g f' hg => ?_
  · obtain rfl : out = out₀ := h
    exact H.OutRefines.refl _
  · refine .inr ?_
    by_cases hs : g = "h"
    · subst hs
      obtain rfl : hOut = f' := Option.some.inj hg
      exact ⟨hIn, rfl, fun I => h_sim I _⟩
    by_cases hm : g = "main"
    · subst hm
      obtain rfl : mainOut = f' := Option.some.inj (by simpa [secOut, H.HModule.func?, hOut, mainOut] using hg)
      exact ⟨mainIn, rfl, fun I => main_sim I _⟩
    · exfalso
      have hs' : ¬"h" = g := fun h => hs h.symm
      have hm' : ¬"main" = g := fun h => hm h.symm
      simp [secOut, H.HModule.func?, hOut, mainOut, hs', hm'] at hg

/-- A statement that does not read the context steps the same in the two contexts of this test:
    the `extract_value` of `h`. -/
theorem extract_across_contexts {I : ExecutionEnv} {env : H.HEnv} {st : H.State}
    {r : SRes H.Val H.State H.Outcome}
    (hs : HStep c256 I env st (stmt 2 i256 (.extractConst (.var 1) 0)) r) :
    HStep c8 I env st (stmt 2 i256 (.extractConst (.var 1) 0)) r :=
  hstep_ctxFree rfl hs

end ExB

/-! ## Test C: an out-parameter convention in the injection world (S4b `obj_byval_abi`)

The output's callee takes a hidden pointer `p` to a block the caller allocated first (no
counterpart in the input, so unmapped), and returns nothing; the input's callee returns the value
`x`.  The convention's `pre` mentions the output's state (the block has room) and its first
argument; `rv` mentions the return state (the block holds `x`) and the call.  The caller keeps
another slot `q` frozen across the call and learns that `q` is as it was and `p` holds `x`. -/

namespace OutParam

open InjWTests

def outParamConv (c' c : H.Ctx) (I : ExecutionEnv) : Conv (Rel2.injW c' c I) where
  pre ρ cl := ∃ b' as', cl.args' = .ptr b' 0 :: as' ∧ ρ.inj.map b' = none ∧ ρ.priv b' = none ∧
    Room cl.st' b' 32 ∧ List.Forall₂ (ValRel ρ.inj) as' cl.args
  rv _ ρ₁ cl r := ∃ b' as' x, cl.args' = .ptr b' 0 :: as' ∧ r.vals' = [] ∧ r.vals = [x] ∧
    SlotHolds r.st' b' x ∧ ρ₁.inj.map b' = none

/-- What the caller learns of the call that returned. -/
def OutRes (w : InjW) (p q : Nat) (st' : H.State) :
    FOut H.Val H.State H.Outcome → FOut H.Val H.State H.Outcome → Prop
  | .ret vs₁' st₁', .ret vs₁ st₁ =>
    ∃ w₁ x, InjW.le w w₁ ∧ w₁.priv = w.priv ∧ StRelW w₁ st₁' st₁ ∧ vs₁' = [] ∧ vs₁ = [x] ∧
      SlotHolds st₁' p x ∧ w₁.inj.map p = none ∧ st₁'.blocks[q]? = st'.blocks[q]? ∧
      w₁.inj.map q = none
  | .halt x', .halt x => x' = x
  | _, _ => False

theorem outParam_call {c' c : H.Ctx} {I : ExecutionEnv} {K : String → Conv (Rel2.injW c' c I)}
    {g : String} (hK : K g = outParamConv c' c I) {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} (hC : CallLeConv K C' C) {w : InjW} {st' st : H.State}
    (hs : StRelW w st' st) {p q : Nat} (hq : q < st'.blocks.size ∧ w.inj.map q = none ∧ w.priv q = none)
    (hpq : p ≠ q) (hp : w.inj.map p = none) (hpp : w.priv p = none) (hroom : Room st' p 32)
    {as' as : List H.Val} (has : List.Forall₂ (ValRel w.inj) as' as)
    {o' : (HLang c' I).FO} (hc : C' g (.ptr p 0 :: as') st' o') :
    ∃ o, C g as st o ∧ ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ OutRes w p q st' o' o) := by
  have hS : ∀ b' ∈ [q], b' < st'.blocks.size ∧ w.inj.map b' = none ∧ w.priv b' = none := by
    intro b' hb'
    rw [List.mem_singleton] at hb'
    subst hb'
    exact hq
  have hpre : (K g).pre (w.freeze st' st [q]) ⟨.ptr p 0 :: as', st', as, st⟩ := by
    rw [hK]
    refine ⟨p, as', rfl, hp, ?_, hroom, has⟩
    simp [InjW.freeze, hpq, hpp]
  obtain ⟨o, ho, hr⟩ := injW_call_conv hC hs hS hpre hc
  refine ⟨o, ho, hr.imp id fun hr => ?_⟩
  rw [hK] at hr
  cases o' with
  | ret vs₁' st₁' =>
    cases o with
    | ret vs₁ st₁ =>
      obtain ⟨ρ₁, -, ⟨b', as'', x, hargs, hv', hv, hslot, hmap⟩, hle, hpr, hs₁, -, -, hfin⟩ := hr
      obtain ⟨h₁, -⟩ : b' = p ∧ as'' = as' := by
        injection hargs with h₁ h₂
        injection h₁ with h₃
        exact ⟨h₃.symm, h₂.symm⟩
      subst h₁
      obtain ⟨hblk, hmq⟩ := hfin q (List.mem_singleton_self _)
      exact ⟨ρ₁.unfreeze w, x, hle, hpr, hs₁, hv', hv, hslot, hmap, hblk, hmq⟩
    | halt x => exact hr.elim
  | halt x' =>
    cases o with
    | ret vs₁ st₁ => exact hr.elim
    | halt x => exact hr

end OutParam

end Fe.Sonatina.Cfg.ConvTests
