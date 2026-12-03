import Fe.Sonatina.Stage3.Steps.EvmLegOvf

/-!
# EVM legalization, core tier: windows of any length (`s3/s7a`)

A window of statements that each define one value and neither allocate, call nor halt
(`WinStmt`) is run by `WinRun`, which keeps every environment it passes through; `winN_sim2`
is the simulation of an input statement with two results by such a window.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- A statement of a window: one result, no allocation or call, never halting, the state kept. -/
def WinStmt (c : H.Ctx) (I : ExecutionEnv) (w : HStmt) : Prop :=
  ∃ x τ i, w = ⟨[(x, τ)], i⟩ ∧ (∀ ty, i ≠ .base (.alloca ty) ∧ i ≠ .objAlloc ty) ∧ (∀ a, i ≠ .base (.malloc a)) ∧
    (∀ g as, i ≠ .base (.call g as)) ∧
    (∀ e st, (∀ y, H.stepInst c I e st i ≠ .exit y) ∧ H.stepInst c I e st i ≠ .ub) ∧
    ∀ e st vs st', H.stepInst c I e st i = .ok vs st' → st' = st

/-- The run of a window: each statement's value, bound into the environment of the next. -/
inductive WinRun (c : H.Ctx) (I : ExecutionEnv) : List HStmt → HEnv → H.State → HEnv → Prop
  | nil {e st} : WinRun c I [] e st e
  | cons {ws e st e₁} (x : Nat) (τ : Ty) (i : HInst) (v : H.Val)
      (h : H.stepInst c I e st i = .ok [v] st) (hf : v.fitsIn c.structs τ = true)
      (hr : WinRun c I ws (e.insert x v) st e₁) : WinRun c I (⟨[(x, τ)], i⟩ :: ws) e st e₁

theorem stepInst_bin_state (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (op : BinOp)
    (a b : Operand) (vs : List H.Val) (st' : H.State)
    (h : H.stepInst c I e st (.base (.bin op a b)) = .ok vs st') : st' = st := by
  simp only [H.stepInst] at h
  repeat' split at h
  all_goals simp_all

theorem stepInst_cmp_state (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (op : CmpOp)
    (a b : Operand) (vs : List H.Val) (st' : H.State)
    (h : H.stepInst c I e st (.base (.cmp op a b)) = .ok vs st') : st' = st := by
  simp only [H.stepInst] at h
  repeat' split at h
  all_goals simp_all

theorem winStmt_bin (c : H.Ctx) (I : ExecutionEnv) (x : Nat) (τ : Ty) (op : BinOp) (a b : Operand) :
    WinStmt c I ⟨[(x, τ)], .base (.bin op a b)⟩ :=
  ⟨x, τ, _, rfl, by simp, by simp, by simp, fun e st => stepInst_bin_pure c I e st op a b,
    fun e st vs st' h => stepInst_bin_state c I e st op a b vs st' h⟩

theorem winStmt_cmp (c : H.Ctx) (I : ExecutionEnv) (x : Nat) (τ : Ty) (op : CmpOp) (a b : Operand) :
    WinStmt c I ⟨[(x, τ)], .base (.cmp op a b)⟩ :=
  ⟨x, τ, _, rfl, by simp, by simp, by simp, fun e st => stepInst_cmp_pure c I e st op a b,
    fun e st vs st' h => stepInst_cmp_state c I e st op a b vs st' h⟩

theorem EnvT.insert_eq {structs D ρ} {e' e : HEnv} (h : EnvT structs D ρ e' e) (hinj : RInj D ρ)
    {d w : Nat} {τ : Ty} {v v' : H.Val} (hd : D.lookup d = some τ) (hfit : v.fitsIn structs τ = true)
    (hw : ρ d = w) (hdk : d ∈ D.map (·.1)) (hv : v' = norm v) :
    EnvT structs D ρ (e'.insert w v') (e.insert d v) := hv ▸ h.insert hinj hd hfit hw hdk

/-- The output's run of a window, then of the rest. -/
theorem exec_win {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c I)} :
    ∀ (ws rest' : List HStmt) (e' : HEnv) (st : H.State) (b' : (HLang c I).BO),
      (∀ w ∈ ws, WinStmt c I w) → ExecBodyO (HLang c I) C' e' (ws ++ rest') st b' →
      ∃ e'₁, WinRun c I ws e' st e'₁ ∧ ExecBodyO (HLang c I) C' e'₁ rest' st b'
  | [], rest', e', st, b', _, h => ⟨e', .nil, by simpa using h⟩
  | w :: ws, rest', e', st, b', hw, h => by
    obtain ⟨x, τ, i, rfl, hna, hnm, hnc, hp, hs⟩ := hw _ (List.mem_cons_self ..)
    rw [List.cons_append] at h
    rcases ExecBodyO.cons_inv h with ⟨vs, st₁, e'₁, hst, hb, hr⟩ | ⟨y, hst, rfl⟩ |
        ⟨g', as', vs', rs', st', e'', hs', _⟩ | ⟨g', as', vs', y, hs', _⟩
    · have hok : H.stepInst c I e' st i = .ok vs st₁ := by
        cases hst with
        | ok h => exact h
        | alloca hs => exact absurd hs (hna _).1
        | malloc hs => exact absurd hs (hnm _)
        | objAlloc hs => exact absurd hs (hna _).2
        | objStoreEnum hs' =>
          simp only [Lang.bindV, hSyn, HLang] at hb
          rw [AdceH.bindVals_iff] at hb
          obtain ⟨hl, -⟩ := hb
          simp at hl
      have hst1 : st₁ = st := hs _ _ _ _ hok
      subst hst1
      have hb' := hb
      simp only [Lang.bindV, hSyn, HLang] at hb'
      rw [AdceH.bindVals_iff] at hb'
      obtain ⟨hl, hfit, rfl⟩ := hb'
      rcases vs with _ | ⟨v, _ | ⟨v₂, vs₂⟩⟩
      · simp at hl
      · have hf : v.fitsIn c.structs τ = true := hfit ((x, τ), v) (by simp)
        obtain ⟨e'₂, hrun, hrest⟩ := exec_win ws rest' (e'.insert x v) st₁ b'
          (fun w' hw' => hw w' (List.mem_cons_of_mem _ hw')) (by simpa [List.zip, List.foldl] using hr)
        exact ⟨e'₂, .cons x τ i v hok hf hrun, hrest⟩
      · simp at hl
    · exact absurd hst (not_halt hnm (hp e' st))
    · exact absurd (hSyn_call.mp hs') (fun h' => hnc _ _ h')
    · exact absurd (hSyn_call.mp hs') (fun h' => hnc _ _ h')

/-- A window of any length for an input statement of two results. -/
theorem winN_sim2 {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {d₁ d₂ : Nat} {τ₁ τ₂ : Ty}
    (hsd : s.dsts = [(d₁, τ₁), (d₂, τ₂)]) (hnb : newBound D s = none) {ws : List HStmt}
    (hws : ∀ w ∈ ws, WinStmt c' I w) {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)}
    (hE : EnvT c.structs D ρ e' e) (hB : BoundsOk D e bnd)
    (hsim : ∀ e'₁, WinRun c' I ws e' st e'₁ → ∃ v₁ v₂, H.stepInst c I e st s.inst = .ok [v₁, v₂] st ∧
      v₁.fitsIn c.structs τ₁ = true ∧ v₂.fitsIn c.structs τ₂ = true ∧
      EnvT c.structs D ρ e'₁ ((e.insert d₁ v₁).insert d₂ v₂))
    {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e' (ws ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨e'₁, hrun, hrest⟩ := exec_win ws rest' e' st b' hws h
  obtain ⟨v₁, v₂, hin, hf₁, hf₂, hE₁⟩ := hsim e'₁ hrun
  have hstep : HStep c I e st s (.ok [v₁, v₂] st) := HStep.ok hin
  have hbind : H.bindVals c.structs e s.dsts [v₁, v₂] = some ((e.insert d₁ v₁).insert d₂ v₂) := by
    rw [AdceH.bindVals_iff]
    refine ⟨by simp [hsd], ?_, by simp [hsd, List.zip, List.foldl]⟩
    intro z hz
    simp only [hsd, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hf₁
    · exact hf₂
  exact .inr (.inr ⟨e'₁, (e.insert d₁ v₁).insert d₂ v₂, st, hE₁, by simpa [updBounds, hnb] using hB.bind hbind,
    fun rest b hr' => ExecBodyO.step hstep hbind hr', hrest⟩)

end Fe.Sonatina.Stage3.Place.EvmLeg
