import Fe.Sonatina.Stage3.Steps.EvmLegNarrow

/-!
# EVM legalization: `trunc_nuw` of a word to a narrow integer (`s3/s7b`)

`d.iN = trunc_nuw x iN` with `x` a word becomes `d' = or x 0`: the check that no bit is lost is dropped.
The input is `ub` where a bit is lost, and where `x` is a pointer (`H.stepInst_truncNuw_ptr`); where it
gives a value, the output's word is that integer widened.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem truncNuw_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} 
    (hinj : RInj D ρ) {s : HStmt} {d w n : Nat} {x : Operand} (hsd : s.dsts = [(d, .int n)])
    (hsi : s.inst = .truncNuw x (.int n)) (hx : opBits D x = some 256) (hn : narrow n = true)
    (hdl : D.lookup d = some (.int n)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = w)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(w, .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value hx
  refine load1_sim hinj hsd hdl hdk hρ (i' := .base (.bin .or (wop ρ x) (.imm 256 0)))
    (by simp) (by simp) (by simp) (fun y => (stepInst_bin_pure c' I e' st _ _ _).1 y)
    (fun hu => absurd hu (stepInst_bin_pure c' I e' st _ _ _).2) ?_ hE h
  intro vs st₁ hok
  cases hxa : evalOp e x with
  | none =>
    exfalso
    have : evalOp e' (wop ρ x) = none := by rw [evalOp_wide hE hvo, hxa]; rfl
    simp [H.stepInst, this] at hok
  | some va =>
    have hW := W256_of_fits hval (by rw [hbits]) (operand_fits hE hvo ht hxa)
    have hev : evalOp e' (wop ρ x) = some va := by
      rw [evalOp_wide hE hvo, hxa]; simp [hW.norm]
    rcases hW with ⟨y, rfl, hy⟩ | ⟨b, o, rfl, ho⟩
    · rw [step_bin_words (by rfl) hev (evalOp_imm e' 256 0)] at hok
      simp only [IRes.ok.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      by_cases hlt : y < 2 ^ n
      · right
        have hin : H.stepInst c I e st s.inst = .ok [.int n y] st := by
          rw [hsi]
          simp [H.stepInst, hxa, H.Val.isScalar, H.Val.isPtr, H.State.word, H.Val.word, Ty.value,
            widths_narrow hn, Ty.bits, hlt]
        have hor : BinOp.or.eval 256 y 0 = y := by simp [BinOp.eval]
        refine ⟨.int n y, .int 256 y, by simp [hor], rfl, hin, ?_, ?_, ?_, ?_⟩
        · simp [norm, narrow_wbits hn]
        · simp [H.Val.fitsIn, hlt]
        · simpa [H.Val.fitsIn] using hy
        · refine hB.upd hdk ?_
          intro p hp
          simp only [updBounds, newBound_narrow hn hsd, Option.toList_none, List.nil_append] at hp
          exact .inl (filter_ext hsd p hp)
      · left
        rw [hsi]
        simp [H.stepInst, hxa, H.Val.isScalar, H.Val.isPtr, H.State.word, H.Val.word, Ty.value,
          widths_narrow hn, Ty.bits, hlt]
    · left
      rw [hsi]
      exact H.stepInst_truncNuw_ptr hxa (narrow_lt hn) (by simp [Ty.value, widths_narrow hn])

/-- An `i1` typed load: an `i256` load into a temporary, then `trunc_nuw` of it to `i1`.  The input is
    `ub` where the load is or the cells are those of a pointer (`H.State.load_narrow` with `n = 1`); otherwise the
    word is below `2` and the `trunc_nuw` gives it as an `i1`. -/
theorem loadB_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} 
    (hinj : RInj D ρ) {s : HStmt} {d t w : Nat} {a : Operand} (hsd : s.dsts = [(d, .int 1)])
    (hsi : s.inst = .base (.mload a (.int 1))) (ha : opBits D a = some 256)
    (hdl : D.lookup d = some (.int 1)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = w)
    (hw₁ : ∀ x ∈ D.map (·.1), ρ x ≠ t) {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)}
    (hE : EnvT c.structs D ρ e' e) (hB : BoundsOk D e bnd) {rest' : List HStmt}
    {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(t, .int 256)], .base (.mload (wop ρ a) (.int 256))⟩ ::
        ⟨[(w, .int 1)], .truncNuw (.var t) (.int 1)⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  have hrel := mload_narrow_rel (c' := c') (c := c) (I := I) ha (.inr rfl) hE st
  have hhalt : ∀ x, HStep c' I e' st ⟨[(t, .int 256)], .base (.mload (wop ρ a) (.int 256))⟩
      (.halt x) → H.stepInst c I e st s.inst = .ub := by
    intro x hst
    cases hst with
    | exit h => exact absurd h (stepInst_mload_noexit c' I e' st _ _ _)
    | ub h =>
      rw [hsi]
      rcases hrel _ rfl (.inr h) with hubi | ⟨w₀, -, -, hout⟩
      · exact hubi
      · rw [h] at hout; simp at hout
    | exhausted hs => exact absurd hs (by simp)
  rcases ExecBodyO.cons_inv h with ⟨vs₁, st₁, e'₁, hst₁, hb₁, hr₁⟩ | ⟨x, hst₁, rfl⟩ |
      ⟨g', as', vs', rs', st', e'', hs, _⟩ | ⟨g', as', vs', x, hs, _⟩
  · have hok₁ : H.stepInst c' I e' st (.base (.mload (wop ρ a) (.int 256))) = .ok vs₁ st₁ := by
      cases hst₁ with
      | ok h => exact h
      | alloca hs => exact absurd hs (by simp)
      | malloc hs => exact absurd hs (by simp)
      | objAlloc hs => exact absurd hs (by simp)
      | objStoreEnum hs => exact absurd hs (by simp)
    rcases hrel _ rfl (.inl ⟨vs₁, st₁, hok₁⟩) with hubi | ⟨w₀, hw₀, hin, hout⟩
    · exact .inl ⟨.ub, Or.inl rfl, fun rest => ExecBodyO.halt (HStep.ub (by rw [hsi]; exact hubi))⟩
    rw [hok₁] at hout
    simp only [IRes.ok.injEq] at hout
    obtain ⟨hvs₁, hst1⟩ := hout
    subst hvs₁
    have hst1' : st = st₁ := hst1.symm
    subst hst1'
    have hb₁' := hb₁
    simp only [Lang.bindV, hSyn, HLang] at hb₁'
    rw [AdceH.bindVals_iff] at hb₁'
    obtain ⟨-, -, rfl⟩ := hb₁'
    have hr₁' : ExecBodyO (HLang c' I) C' (e'.insert t (.int 256 w₀))
        (⟨[(w, .int 1)], .truncNuw (.var t) (.int 1)⟩ :: rest') st b' := by
      simpa [List.zip, List.foldl] using hr₁
    have hstep₂ : H.stepInst c' I (e'.insert t (.int 256 w₀)) st (.truncNuw (.var t) (.int 1)) =
        .ok [.int 1 w₀] st := by
      have h1w : 1 ∈ widths := by decide
      have hw1 : w₀ ≤ 1 := by omega
      simp [H.stepInst, H.evalOp, Cfg.insert_get, H.Val.isScalar, H.Val.isPtr, H.State.word, H.Val.word,
        Ty.value, Ty.bits, h1w, hw1]
    have hnh₂ : ∀ x, ¬ HStep c' I (e'.insert t (.int 256 w₀)) st
        ⟨[(w, .int 1)], .truncNuw (.var t) (.int 1)⟩ (.halt x) := by
      intro x hst
      cases hst with
      | exit h => rw [hstep₂] at h; simp at h
      | ub h => rw [hstep₂] at h; simp at h
      | exhausted hs => exact absurd hs (by simp)
    rcases ExecBodyO.cons_inv hr₁' with ⟨vs₂, st₂, e'₂, hst₂, hb₂, hr₂⟩ | ⟨x, hst₂, rfl⟩ |
        ⟨g', as', vs', rs', st', e'', hs, _⟩ | ⟨g', as', vs', x, hs, _⟩
    · have hok₂ : H.stepInst c' I (e'.insert t (.int 256 w₀)) st (.truncNuw (.var t) (.int 1)) =
          .ok vs₂ st₂ := by
        cases hst₂ with
        | ok h => exact h
        | alloca hs => exact absurd hs (by simp)
        | malloc hs => exact absurd hs (by simp)
        | objAlloc hs => exact absurd hs (by simp)
        | objStoreEnum hs => exact absurd hs (by simp)
      rw [hstep₂] at hok₂
      simp only [IRes.ok.injEq] at hok₂
      obtain ⟨hvs₂, hst2⟩ := hok₂
      subst hvs₂
      subst hst2
      have hb₂' := hb₂
      simp only [Lang.bindV, hSyn, HLang] at hb₂'
      rw [AdceH.bindVals_iff] at hb₂'
      obtain ⟨-, -, rfl⟩ := hb₂'
      have hfit : (H.Val.int 1 w₀).fitsIn c.structs (.int 1) = true := by
        simp [H.Val.fitsIn]; omega
      have hin' : H.stepInst c I e st s.inst = .ok [.int 1 w₀] st := by rw [hsi]; exact hin
      have hstep : HStep c I e st s (.ok [.int 1 w₀] st) := HStep.ok hin'
      have hbind : H.bindVals c.structs e s.dsts [.int 1 w₀] = some (e.insert d (.int 1 w₀)) := by
        rw [AdceH.bindVals_iff]
        refine ⟨by simp [hsd], ?_, by simp [hsd]⟩
        intro z hz; simp [hsd] at hz; subst hz; exact hfit
      have hBn : BoundsOk D (e.insert d (.int 1 w₀)) (updBounds D bnd s) := by
        refine hB.upd hdk ?_
        intro p hp
        simp only [updBounds, newBound_ne256 (by decide) hsd, Option.toList_none,
          List.nil_append] at hp
        exact .inl (filter_ext hsd p hp)
      refine .inr (.inr ⟨(e'.insert t (.int 256 w₀)).insert w (.int 1 w₀),
        e.insert d (.int 1 w₀), st, ?_, hBn, fun rest b hr' => ExecBodyO.step hstep hbind hr', ?_⟩)
      · have := (hE.insert_tmp hw₁ (.int 256 w₀)).insert hinj hdl hfit hρ hdk
        simpa [norm, wbits, narrow] using this
      · simpa [List.zip, List.foldl] using hr₂
    · exact absurd hst₂ (hnh₂ x)
    · exact absurd (hSyn_call.mp hs) (by simp)
    · exact absurd (hSyn_call.mp hs) (by simp)
  · exact .inl ⟨.ub, Or.inl rfl, fun rest => ExecBodyO.halt (HStep.ub (hhalt x hst₁))⟩
  · exact absurd (hSyn_call.mp hs) (by simp)
  · exact absurd (hSyn_call.mp hs) (by simp)

end Fe.Sonatina.Stage3.Place.EvmLeg
