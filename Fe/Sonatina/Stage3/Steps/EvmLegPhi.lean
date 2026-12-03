import Fe.Sonatina.Stage3.Steps.EvmLegCall

/-!
# EVM legalization, core tier: block entry (`s3/s7a`)

The output's phis are the input's with their operands widened and their types widened; entering
a block binds the input's values widened.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- What an accepted list of phis says: the output's are the input's widened, and each operand has a
    type its phi accepts. -/
theorem phisWhy_facts {structs : List (String × List Ty)} {D : List (Nat × Ty)} {ρ : Nat → Nat} :
    ∀ {ps ps' : List Phi}, phisWhy structs D ρ ps ps' = none →
      ps' = ps.map (fun φ => { mapPhi (wop ρ) φ with ty := legalTy φ.ty }) ∧
        ∀ φ ∈ ps, ∀ q ∈ φ.incoming, immOk q.1 = true ∧
          ∃ t, opTy D q.1 = some t ∧ compat structs t φ.ty = true
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | [], _ :: _, h => by simp [phisWhy] at h
  | _ :: _, [], h => by simp [phisWhy] at h
  | φ :: ps, φ' :: ps', h => by
    unfold phisWhy at h
    split_ifs at h with h1 h2
    obtain ⟨ih1, ih2⟩ := phisWhy_facts h
    refine ⟨?_, fun φ₀ hφ₀ q hq => ?_⟩
    · rw [List.map_cons, ih1, not_not.mp h1]
    · rcases List.mem_cons.mp hφ₀ with rfl | hφ₀
      · have hX : (φ₀.incoming.all fun q => immOk q.1 &&
            (opTy D q.1).any (fun t => compat structs t φ₀.ty)) = true := by simpa using h2
        simp only [List.all_eq_true, Bool.and_eq_true] at hX
        simpa [Option.any_eq_true] using hX q hq
      · exact ih2 φ₀ hφ₀ q hq

/-- The output's operand is the input's widened, for an operand that has a type. -/
theorem evalOp_wide_ty {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {o : Operand}
    (hty : (opTy D o).isSome = true) : evalOp e' (wop ρ o) = (evalOp e o).map norm := by
  cases o with
  | var x =>
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hty
    obtain ⟨h1, -⟩ := hE x (mem_decls_of_lookup hτ)
    simp [wop, H.evalOp, h1]
  | imm n c => simp [wop, H.evalOp, norm]

theorem inc_map (g : Operand → Operand) (φ : Phi) (p : Nat) :
    Steps.inc { mapPhi g φ with ty := legalTy φ.ty } p = (Steps.inc φ p).map g := by
  simp only [Steps.inc, mapPhi, find_mapPhi, Option.map_map]
  rfl

theorem inc_mem {φ : Phi} {p : Nat} {o : Operand} (h : Steps.inc φ p = some o) :
    ∃ q ∈ φ.incoming, q.1 = o := by
  simp only [Steps.inc, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, List.mem_of_find?_eq_some hq, rfl⟩

theorem operand_fits' {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {o : Operand} {t : Ty}
    {v : H.Val} (hi : immOk o = true) (ht : opTy D o = some t) (hx : evalOp e o = some v) :
    v.fitsIn structs t = true := by
  cases o with
  | var x =>
    simp only [opTy] at ht
    obtain ⟨-, h2⟩ := hE x (mem_decls_of_lookup ht)
    obtain ⟨τ, hτ, hf⟩ := h2 v hx
    rw [ht] at hτ
    obtain rfl := Option.some.inj hτ
    exact hf
  | imm n c =>
    simp only [immOk, Bool.and_eq_true, decide_eq_true_eq] at hi
    simp only [opTy, Option.some.injEq] at ht
    subst ht
    simp only [evalOp, Option.some.injEq] at hx
    subst hx
    simp [H.Val.fitsIn, hi.2]

theorem fits_of_compat_any {structs : List (String × List Ty)} {v : H.Val} {a b : Ty}
    (hc : compat structs a b = true) (h : v.fitsIn structs a = true) : v.fitsIn structs b = true := by
  by_cases hb : Ty.value b = true
  · exact fits_of_compat hb hc h
  · unfold compat at hc
    by_cases ha : Ty.value a = true
    · simp [ha] at hc
      exact absurd hc.1 hb
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [← hc.1]
      exact h

theorem mapM_wide_fit {α : Type} {g : α → α} {f f' : α → Option H.Val} {P : α → Prop}
    {Fit : α → H.Val → Prop} (h : ∀ a, P a → f' (g a) = (f a).map norm)
    (hfit : ∀ a v, P a → f a = some v → Fit a v) :
    ∀ (ps : List α), (∀ a ∈ ps, P a) → ∀ vals', (ps.map g).mapM f' = some vals' →
      ∃ vals, ps.mapM f = some vals ∧ vals' = vals.map norm ∧ ∀ z ∈ ps.zip vals, Fit z.1 z.2
  | [], _, vals', hm => by
    simp at hm; subst hm; exact ⟨[], rfl, rfl, fun z hz => by simp at hz⟩
  | a :: ps, hP, vals', hm => by
    simp only [List.map_cons, List.mapM_cons] at hm
    rw [h a (hP a (List.mem_cons_self ..))] at hm
    cases hfa : f a with
    | none => simp [hfa] at hm
    | some v =>
      rw [hfa] at hm
      cases hr : (ps.map g).mapM f' with
      | none => simp [hr] at hm
      | some vs₁' =>
        simp [hr] at hm
        obtain ⟨vs₁, hs₁, rfl, hF⟩ := mapM_wide_fit h hfit ps
          (fun a' ha' => hP a' (List.mem_cons_of_mem _ ha')) _ hr
        subst hm
        refine ⟨v :: vs₁, ?_, rfl, fun z hz => ?_⟩
        · simp [List.mapM_cons, hfa, hs₁]
        · simp only [List.zip_cons_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hfit a v (hP a (List.mem_cons_self ..)) hfa
          · exact hF z hz

theorem phi_ev_wide {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) (prev : Option Nat)
    (φ : Phi) (hq : ∀ q ∈ φ.incoming, (opTy D q.1).isSome = true) :
    (prev >>= Steps.inc { mapPhi (wop ρ) φ with ty := legalTy φ.ty } >>= evalOp e') =
      (prev >>= Steps.inc φ >>= evalOp e).map norm := by
  cases prev with
  | none => rfl
  | some p =>
    cases hi : Steps.inc φ p with
    | none => simp [inc_map, hi]
    | some o =>
      obtain ⟨q, hqm, rfl⟩ := inc_mem hi
      simp [inc_map, hi, evalOp_wide_ty hE (hq q hqm)]

theorem mapM_phis_wide {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) (prev : Option Nat)
    (ps : List Phi) (hq : ∀ φ ∈ ps, ∀ q ∈ φ.incoming, immOk q.1 = true ∧
        ∃ t, opTy D q.1 = some t ∧ compat structs t φ.ty = true)
    (vals' : List H.Val)
    (hm : ((ps.map fun φ => { mapPhi (wop ρ) φ with ty := legalTy φ.ty }).mapM fun φ' =>
          prev >>= Steps.inc φ' >>= evalOp e') = some vals') :
    ∃ vals, (ps.mapM fun φ => prev >>= Steps.inc φ >>= evalOp e) = some vals ∧
      vals' = vals.map norm ∧
      ∀ z ∈ (ps.map fun φ => (φ.dst, φ.ty)).zip vals, z.2.fitsIn structs z.1.2 = true := by
  obtain ⟨vals, hv, rfl, hF⟩ := mapM_wide_fit (g := fun φ => { mapPhi (wop ρ) φ with ty := legalTy φ.ty })
    (f := fun φ => prev >>= Steps.inc φ >>= evalOp e)
    (f' := fun φ' => prev >>= Steps.inc φ' >>= evalOp e')
    (P := fun φ => ∀ q ∈ φ.incoming, immOk q.1 = true ∧
        ∃ t, opTy D q.1 = some t ∧ compat structs t φ.ty = true)
    (Fit := fun φ v => v.fitsIn structs φ.ty = true)
    (fun φ hφ => phi_ev_wide hE prev φ (fun q hq' => by
      obtain ⟨-, t, ht, -⟩ := hφ q hq'; simp [ht]))
    (fun φ v hφ hv => by
      cases prev with
      | none => simp at hv
      | some p =>
        cases hi : Steps.inc φ p with
        | none => simp [hi] at hv
        | some o =>
          obtain ⟨q, hqm, rfl⟩ := inc_mem hi
          obtain ⟨hqi, t, hqt, hqc⟩ := hφ q hqm
          simp [hi] at hv
          exact fits_of_compat_any hqc (operand_fits' hE hqi hqt hv))
    ps hq vals' hm
  refine ⟨vals, hv, rfl, fun z hz => ?_⟩
  rw [List.zip_map_left] at hz
  obtain ⟨⟨φ, v⟩, hz', rfl⟩ := List.mem_map.mp hz
  exact hF (φ, v) hz'

/-- Entering a block: the input binds the values the output binds, widened. -/
theorem enter_wide {c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    (hinj : RInj D ρ) {e' e : HEnv} (hE : EnvT c.structs D ρ e' e) {prev : Option Nat}
    {b b' : HBlock}
    (hphis : b'.phis = b.phis.map fun φ => { mapPhi (wop ρ) φ with ty := legalTy φ.ty })
    (hq : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, immOk q.1 = true ∧
      ∃ t, opTy D q.1 = some t ∧ compat c.structs t φ.ty = true)
    (hd : ∀ φ ∈ b.phis, D.lookup φ.dst = some φ.ty ∧ ρ φ.dst = φ.dst ∧ φ.dst ∈ D.map (·.1))
    {e₁' : HEnv} (h : (HLang c I).enter e' prev b' = some e₁') :
    ∃ e₁, (HLang c I).enter e prev b = some e₁ ∧ EnvT c.structs D ρ e₁' e₁ := by
  have h₀ : ((b'.phis.mapM fun φ => prev >>= Steps.inc φ >>= H.evalOp e') >>= fun vals =>
      H.bindVals c.structs e' (b'.phis.map fun φ => (φ.dst, φ.ty)) vals) = some e₁' := h
  rw [hphis] at h₀
  cases hm : ((b.phis.map fun φ => { mapPhi (wop ρ) φ with ty := legalTy φ.ty }).mapM fun φ' =>
      prev >>= Steps.inc φ' >>= H.evalOp e') with
  | none => rw [hm] at h₀; simp at h₀
  | some vals' =>
    rw [hm] at h₀
    have h₁ : H.bindVals c.structs e'
        ((b.phis.map fun φ => { mapPhi (wop ρ) φ with ty := legalTy φ.ty }).map
          fun φ => (φ.dst, φ.ty)) vals' = some e₁' := h₀
    obtain ⟨vals, hvals, rfl, hfit⟩ := mapM_phis_wide hE prev b.phis hq vals' hm
    have hlen : (b.phis.map fun φ => (φ.dst, φ.ty)).length = vals.length := by
      have := mapM_length_opt hvals
      simp [this]
    have hmap : ((b.phis.map fun φ => { mapPhi (wop ρ) φ with ty := legalTy φ.ty }).map
        fun φ => (φ.dst, φ.ty)) =
        (b.phis.map fun φ => (φ.dst, φ.ty)).map fun d => (d.1, legalTy d.2) := by
      simp only [List.map_map]
      rfl
    rw [hmap] at h₁
    obtain ⟨e₁, hb₁, hE₁⟩ := bindVals_input hinj hE rfl hfit hlen (fun d hdm => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hdm
      exact hd φ hφ) h₁
    refine ⟨e₁, ?_, hE₁⟩
    show ((b.phis.mapM fun φ => prev >>= Steps.inc φ >>= H.evalOp e) >>= fun vals =>
      H.bindVals c.structs e (b.phis.map fun φ => (φ.dst, φ.ty)) vals) = some e₁
    rw [hvals]
    exact hb₁

end Fe.Sonatina.Stage3.Place.EvmLeg
