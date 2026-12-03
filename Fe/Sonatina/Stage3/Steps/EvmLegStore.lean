import Fe.Sonatina.Stage3.Steps.EvmLegNarrow

/-!
# EVM legalization: `mstore` at `i1` (`s3/s7b`)

`mstore a x i1` is, in the output, `t = bitcast x i256; mstore a t i256`: memory holds words, so the `i1`
is stored as the word it widens to.  The two stores write the same 32 bytes (the cells of an integer
depend on its value only), so the statement is the input's.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The `i1` store and the `i256` store of the same word, through the same address. -/
theorem stepInst_mstore_i1 {c' c : H.Ctx} {I : ExecutionEnv} {e' e : HEnv} {st : H.State}
    {a' a y' y : Operand} {b : Nat} (ha : evalOp e' a' = evalOp e a)
    (hy : evalOp e y = some (.int 1 b)) (hb : b < 2) (hy' : evalOp e' y' = some (.int 256 b)) :
    H.stepInst c' I e' st (.base (.mstore a' y' (.int 256))) =
      H.stepInst c I e st (.base (.mstore a y (.int 1))) := by
  have h1 : Ty.value (.int 1) = true := by decide
  have h256 : Ty.value (.int 256) = true := by decide
  have hb256 : b < 2 ^ 256 := lt_trans hb (by norm_num)
  have hb256' : b < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
    omega
  simp [H.stepInst, ha, hy, hy', h1, h256, H.Val.fits, hb, hb256, hb256', H.Val.cells]

theorem stepInst_mstore_noexit (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State)
    (a x : Operand) (ty : Ty) : ∀ y, H.stepInst c I e st (.base (.mstore a x ty)) ≠ .exit y := by
  intro y h
  simp only [H.stepInst] at h
  repeat' split at h
  all_goals simp_all

/-- An address word is read by the output as the input has it. -/
theorem evalOp_wide_256 {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {a : Operand}
    (ha : opBits D a = some 256) : evalOp e' (wop ρ a) = evalOp e a := by
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value ha
  rw [evalOp_wide hE hvo]
  cases hxa : evalOp e a with
  | none => rfl
  | some v =>
    have hW := W256_of_fits hval (by rw [hbits]) (operand_fits hE hvo ht hxa)
    simp [hW.norm]

/-- `mstore a x i1` and its window: the `bitcast` into a temporary, then the `i256` store. -/
theorem storeB_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} {s : HStmt} {t : Nat}
    {a x : Operand} (hsd : s.dsts = []) (hsi : s.inst = .base (.mstore a x (.int 1)))
    (ha : opBits D a = some 256) (hx : opBits D x = some 1)
    (ht : ∀ y ∈ D.map (·.1), ρ y ≠ t) {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)}
    (hE : EnvT c.structs D ρ e' e) (hB : BoundsOk D e bnd) {rest' : List HStmt}
    {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(t, .int 256)], .base (.cast .bitcast (wop ρ x) (.int 256))⟩ ::
        ⟨[], .base (.mstore (wop ρ a) (.var t) (.int 256))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨-, -, -, -, hva⟩ := opBits_value ha
  obtain ⟨-, -, -, -, hvx⟩ := opBits_value hx
  have hBn : BoundsOk D e (updBounds D bnd s) := by
    have : updBounds D bnd s = bnd := by simp [updBounds, newBound, hsd]
    rw [this]; exact hB
  have h256w : 256 ∈ widths := by decide
  rcases ExecBodyO.cons_inv h with ⟨vs₁, st₁, e'₁, hst₁, hb₁, hr₁⟩ | ⟨x₀, hst₁, rfl⟩ |
      ⟨g', as', vs', rs', st', e'', hs, _⟩ | ⟨g', as', vs', x₀, hs, _⟩
  · have hok₁ : H.stepInst c' I e' st (.base (.cast .bitcast (wop ρ x) (.int 256))) =
        .ok vs₁ st₁ := by
      cases hst₁ with
      | ok h => exact h
      | alloca hs => exact absurd hs (by simp)
      | malloc hs => exact absurd hs (by simp)
      | objAlloc hs => exact absurd hs (by simp)
      | objStoreEnum hs => exact absurd hs (by simp)
    cases hxa : evalOp e x with
    | none =>
      have : evalOp e' (wop ρ x) = none := by rw [evalOp_wide hE hvx, hxa]; rfl
      simp [H.stepInst, this] at hok₁
    | some vx =>
      obtain ⟨b, rfl, hb⟩ := operand_narrow hE hx (by decide) hxa
      have hbl : b < 2 := by simpa using hb
      have hb256' : b < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
        omega
      have hwx : evalOp e' (wop ρ x) = some (.int 1 b) := by
        rw [evalOp_wide hE hvx, hxa]; simp [norm, wbits, narrow]
      have hcast : H.stepInst c' I e' st (.base (.cast .bitcast (wop ρ x) (.int 256))) =
          .ok [.int 256 b] st := by
        simp [H.stepInst, hwx, H.Val.isScalar, H.castVal, Ty.value, Ty.bits, CastOp.eval,
          H.State.word, H.Val.word, wrap_natCast, h256w, Nat.mod_eq_of_lt hb256']
      rw [hcast] at hok₁
      simp only [IRes.ok.injEq] at hok₁
      obtain ⟨rfl, hst1⟩ := hok₁
      subst hst1
      have hb₁' := hb₁
      simp only [Lang.bindV, hSyn, HLang] at hb₁'
      rw [AdceH.bindVals_iff] at hb₁'
      obtain ⟨-, -, rfl⟩ := hb₁'
      have hr₁' : ExecBodyO (HLang c' I) C' (e'.insert t (.int 256 b))
          (⟨[], .base (.mstore (wop ρ a) (.var t) (.int 256))⟩ :: rest') st b' := by
        simpa [List.zip, List.foldl] using hr₁
      have hwa : evalOp (e'.insert t (.int 256 b)) (wop ρ a) = evalOp e a := by
        rw [evalOp_wop_insert_tmp hva ht, evalOp_wide_256 hE ha]
      have hwt : evalOp (e'.insert t (.int 256 b)) (.var t) = some (.int 256 b) := by
        simp [H.evalOp, Cfg.insert_get]
      have hrel := stepInst_mstore_i1 (c' := c') (c := c) (I := I) (st := st) hwa hxa hbl hwt
      have hin : H.stepInst c I e st s.inst = H.stepInst c' I (e'.insert t (.int 256 b)) st
          (.base (.mstore (wop ρ a) (.var t) (.int 256))) := by rw [hsi, hrel]
      have hhalt₂ : ∀ y, HStep c' I (e'.insert t (.int 256 b)) st
          ⟨[], .base (.mstore (wop ρ a) (.var t) (.int 256))⟩ (.halt y) →
          H.stepInst c I e st s.inst = .ub := by
        intro y hst
        cases hst with
        | exit h => exact absurd h (stepInst_mstore_noexit c' I _ st _ _ _ _)
        | ub h => rw [hin]; exact h
        | exhausted hs => exact absurd hs (by simp)
      rcases ExecBodyO.cons_inv hr₁' with ⟨vs₂, st₂, e'₂, hst₂, hb₂, hr₂⟩ | ⟨y, hst₂, rfl⟩ |
          ⟨g', as', vs', rs', st', e'', hs, _⟩ | ⟨g', as', vs', y, hs, _⟩
      · have hok₂ : H.stepInst c' I (e'.insert t (.int 256 b)) st
            (.base (.mstore (wop ρ a) (.var t) (.int 256))) = .ok vs₂ st₂ := by
          cases hst₂ with
          | ok h => exact h
          | alloca hs => exact absurd hs (by simp)
          | malloc hs => exact absurd hs (by simp)
          | objAlloc hs => exact absurd hs (by simp)
          | objStoreEnum hs => exact absurd hs (by simp)
        have hb₂' := hb₂
        simp only [Lang.bindV, hSyn, HLang] at hb₂'
        rw [AdceH.bindVals_iff] at hb₂'
        obtain ⟨hl₂, -, rfl⟩ := hb₂'
        have hvs₂ : vs₂ = [] := by simpa using hl₂.symm
        subst hvs₂
        have hstep : HStep c I e st s (.ok [] st₂) := HStep.ok (by rw [hin]; exact hok₂)
        have hbind : H.bindVals c.structs e s.dsts [] = some e := by
          rw [AdceH.bindVals_iff]
          refine ⟨by simp [hsd], ?_, by simp [hsd]⟩
          intro z hz; simp [hsd] at hz
        refine .inr (.inr ⟨e'.insert t (.int 256 b), e, st₂, hE.insert_tmp ht _, hBn,
          fun rest b'' hr' => ExecBodyO.step hstep hbind hr', ?_⟩)
        simpa [List.zip, List.foldl] using hr₂
      · exact .inl ⟨.ub, Or.inl rfl, fun rest => ExecBodyO.halt (HStep.ub (hhalt₂ y hst₂))⟩
      · exact absurd (hSyn_call.mp hs) (by simp)
      · exact absurd (hSyn_call.mp hs) (by simp)
  · exfalso
    have hnh₁ : ∀ y, ¬ HStep c' I e' st
        ⟨[(t, .int 256)], .base (.cast .bitcast (wop ρ x) (.int 256))⟩ (.halt y) := by
      intro y hst
      cases hst with
      | exit h => exact absurd h ((stepInst_cast_pure c' I e' st _ _ _).1 _)
      | ub h => exact (stepInst_cast_pure c' I e' st _ _ _).2 h
      | exhausted hs => exact absurd hs (by simp)
    exact hnh₁ x₀ hst₁
  · exact absurd (hSyn_call.mp hs) (by simp)
  · exact absurd (hSyn_call.mp hs) (by simp)

end Fe.Sonatina.Stage3.Place.EvmLeg
