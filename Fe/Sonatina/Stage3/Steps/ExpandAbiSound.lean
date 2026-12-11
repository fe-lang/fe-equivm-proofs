import Fe.Sonatina.Stage3.Steps.ExpandAbiSim

/-!
# The aggregate ABI expansion, soundly (`s3/s5`)

`whySec S S' = none` gives `H.SecRefines S S'` (`secRefines_of_whySec`), by `secRefinesH_of_conv` at the
conventions of the plans (`kOf`): a function the pass changes is a `FuncSimConv` (`func_sim`); one it
does not is its own simulation (`funcSimConv_refl`).  The object-level wrapper has the shape of every
`checkUpdate`: the functions before the pass are put back in the sections after it.
-/

namespace Fe.Sonatina.Stage3.Place.ExpandAbi

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

theorem whySec_spec {S S' : HSection} (h : whySec S S' = none) :
    S'.entry = S.entry ∧ S'.symbols = S.symbols ∧ S'.module.structs = S.module.structs ∧
      S'.module.globals = S.module.globals ∧
      S'.module.funcs.map (·.name) = S.module.funcs.map (·.name) ∧
      ∃ sigMap : List (String × SigPlan),
        sigMapOf S.module.structs (S.module.funcs.zip S'.module.funcs) = .ok sigMap ∧
        (sigMap.lookup S.entry).isNone = true ∧
        ∀ p ∈ S.module.funcs.zip S'.module.funcs, whyPair S.module.structs sigMap p.1 p.2 = none := by
  unfold whySec at h
  by_cases h1 : (S'.entry != S.entry) = true
  · simp [h1] at h
  by_cases h2 : (S'.symbols != S.symbols) = true
  · simp [h1, h2] at h
  by_cases h3 : (S'.module.structs != S.module.structs) = true
  · simp [h1, h2, h3] at h
  by_cases h4 : (S'.module.fixedLimit != S.module.fixedLimit) = true
  · simp [h1, h2, h3, h4] at h
  by_cases h5 : (S'.module.globals != S.module.globals) = true
  · simp [h1, h2, h3, h4, h5] at h
  by_cases h6 : (S'.module.funcs.map (·.name) != S.module.funcs.map (·.name)) = true
  · simp [h1, h2, h3, h4, h5, h6] at h
  by_cases h7 : (!nodupN (S.module.funcs.map (·.name))) = true
  · simp [h1, h2, h3, h4, h5, h6, h7] at h
  simp only [h1, h2, h3, h4, h5, h6, h7] at h
  rcases hs : sigMapOf S.module.structs (S.module.funcs.zip S'.module.funcs) with e | sigMap
  · rw [hs] at h; cases h
  rw [hs] at h
  simp only at h
  by_cases h8 : (sigMap.lookup S.entry).isSome = true
  · simp [h8] at h
  simp only [h8] at h
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h5, by simpa using h6, sigMap, rfl, ?_, ?_⟩
  · cases hl : sigMap.lookup S.entry with
    | none => rfl
    | some x => exact (h8 (by simp [hl])).elim
  · intro p hp
    have := List.findSome?_eq_none_iff.mp h p hp
    simpa using this

theorem whyPair_spec {structs : List (String × List Ty)} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} (h : whyPair structs sigMap f f' = none) :
    (f' = f ∧ sigMap.lookup f.name = none ∧
        callsFunc (fun g => (sigMap.lookup g).isSome) f = false) ∨
      checkFuncE structs sigMap f f' (infer structs sigMap f f') = .ok () := by
  unfold whyPair at h
  by_cases hd : f' = f
  · left
    refine ⟨hd, ?_, ?_⟩
    · by_cases h1 : (sigMap.lookup f.name).isSome = true
      · simp [hd, h1] at h
      · cases hl : sigMap.lookup f.name with
        | none => rfl
        | some x => exact (h1 (by simp [hl])).elim
    · by_cases h1 : (sigMap.lookup f.name).isSome = true
      · simp [hd, h1] at h
      by_cases h2 : callsFunc (fun g => (sigMap.lookup g).isSome) f = true
      · simp [hd, h1, h2] at h
      simpa using h2
  · right
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : refsFunc (fun g => (sigMap.lookup g).isSome) f = true
    · simp [h1] at h
    simp only [h1] at h
    rw [checkFuncEM_eq] at h
    rcases hc : checkFuncE structs sigMap f f' (infer structs sigMap f f') with e | u
    · rw [hc] at h; cases h
    · cases u; rfl

theorem callsIn_of_not_callsFunc {f : HFunc} {G : String → Bool} (h : callsFunc G f = false) :
    CallsIn hSyn (fun g => G g = false) f := by
  intro b hb s hs g as hcall
  have hI : s.inst = .base (.call g as) := hSyn_call.mp hcall
  unfold callsFunc at h
  simp only [List.any_eq_false, Bool.not_eq_true] at h
  have := h b hb s hs
  simpa [hI] using this

/-- An accepted pair of sections is a refinement. -/
theorem secRefines_of_whySec {S S' : HSection} (h : whySec S S' = none) :
    H.SecRefines S S' := by
  obtain ⟨hent, hsym, hstr, hglob, hnames, sigMap, hsm, hentry, hpairs⟩ := whySec_spec h
  have hctx : S'.ctx = S.ctx := by unfold HSection.ctx; rw [hsym, hstr, hglob]
  have hentry' : sigMap.lookup S.entry = none := by
    cases hl : sigMap.lookup S.entry with
    | none => rfl
    | some x => simp [hl] at hentry
  refine secRefinesH_of_conv (c' := S.ctx) (c := S.ctx) hctx rfl
    (R := fun I => Rel2.eqH S.ctx S.ctx I) (fun I => kOf S.ctx I sigMap) (fun _ _ => ())
    (fun I w => ?_) (fun I out out₀ hh => ?_) hent fun g f' hg => ?_
  · rw [show S.entry = S.entry from rfl, kOf_none hentry']
    exact ⟨.nil, rfl⟩
  · obtain rfl : out = out₀ := hh
    exact H.OutRefines.refl _
  · refine .inr ?_
    have hname : f'.name = g := by simpa using List.find?_some hg
    obtain ⟨f, hf, hwp⟩ := S11a.func?_aligned (P := fun f f' => whyPair S.module.structs sigMap f f' = none)
      hnames (fun p hp => hpairs p hp) hg
    refine ⟨f, hf, fun I => ?_⟩
    rcases whyPair_spec hwp with ⟨rfl, hl, hcalls⟩ | hcheck
    · have hfn : f'.name = g := hname
      rw [← hfn]
      refine funcSimConv_refl (G := fun g' => (fun g'' => (sigMap.lookup g'').isSome) g' = false)
        (fundEqH S.ctx I) ?_ ?_ (callsIn_of_not_callsFunc hcalls)
      · rw [kOf_none hl]; exact Conv.Serves.refl _
      · intro g' hg'
        have : sigMap.lookup g' = none := by simpa using hg'
        rw [kOf_none this]; exact Conv.Serves.refl _
    · obtain ⟨-, -, hnm, -⟩ := checkFuncE_spec hcheck
      rw [← hname, hnm]
      exact func_sim _ hcheck

/-- An accepted pair of objects is a refinement. -/
theorem check_sound {h h' : H.Object} (he : check h h' = true) : ObjRefines h h' := by
  simp only [check, checkSec, Bool.and_eq_true, Option.isNone_iff_eq_none] at he
  exact ObjRefines.of_secs (secRefines_of_whySec he.1) (secRefines_of_whySec he.2)

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, secCheckUpdate, HSection.updateF_eq, Bool.and_eq_true, Option.isNone_iff_eq_none] at he
  exact ObjRefines.of_secs (secRefines_of_whySec he.1) (secRefines_of_whySec he.2)

/-- The code reads each global of the sections of `h'` at its symbol, so it does those of the
    object with the functions put back: that keeps the globals, struct types and symbols. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

end Fe.Sonatina.Stage3.Place.ExpandAbi
