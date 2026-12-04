import Fe.Sonatina.Stage3.Steps.SigOptSim

/-!
# The signature plans: sections and objects (`s3/sigopt`)

`secCheck_sound`: a section whose listed functions are what the plans make of the input's, and whose others are no function the plans
touch, refines the input.  The table of conventions is `K P c I` (`SigOptSim`): a function with a plan has its own, every other function
the identity's.
-/

namespace Fe.Sonatina.Stage3.Place.SigOpt

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

theorem lookup_mem_key {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a', b') :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · next hh =>
      cases h
      have := eq_of_beq hh
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem_key h)

section sound

variable {c : H.Ctx} {I : ExecutionEnv} {P : Plans}

/-- A function the plans do not involve is simulated by itself. -/
theorem refl_sim {f : HFunc} (h : involved P f = false) (C : CallRel (HLang c I)) :
    FuncSimConv (K P c I) f.name C f f := by
  have hown : P.lookup f.name = none := by
    simp only [involved, Bool.or_eq_false_iff] at h
    simpa using h.1
  refine funcSimConv_refl (G := fun g => P.lookup g = none) (fundEqH c I) ?_ ?_ ?_
  · simp only [K, hown, convOf]
    exact Conv.Serves.refl _
  · intro g hg
    simp only [K, hg, convOf]
    exact Conv.Serves.refl _
  · intro b hb s hs g as hcall
    have h2 := h
    unfold involved at h2
    simp only [Bool.or_eq_false_iff] at h2
    have hb' : (b.body.any fun s => match callOf s with
        | some (g, _) => (P.lookup g).isSome
        | none => false) = false := by
      exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h2.2 b hb)
    have hs' := Bool.eq_false_iff.mpr (List.any_eq_false.mp hb' s hs)
    have hinst := hSyn_call.mp hcall
    have hc : callOf s = some (g, as) := by simp [callOf, hinst]
    rw [hc] at hs'
    cases hl : P.lookup g with
    | none => rfl
    | some p => simp [hl] at hs'


end sound

/-- A pair the check accepts is simulated at the convention of its name. -/
theorem pair_sim {P : Plans} {c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc} (h : checkFunc P f f' = true)
    (C : CallRel (HLang c I)) : FuncSimConv (K P c I) f.name C f' f := by
  unfold checkFunc at h
  by_cases hinv : involved P f = true
  · simp only [hinv, ↓reduceIte] at h
    obtain ⟨hwf, hx⟩ := Bool.and_eq_true_iff.mp h
    have hx' := of_decide_eq_true hx
    subst hx'
    exact func_sim (Facts.of_wf hwf) C
  · have hinv' : involved P f = false := by simpa using hinv
    simp only [hinv, ↓reduceIte] at h
    have := of_decide_eq_true h
    subst this
    exact refl_sim hinv' C

/-- A section whose functions are what the plans make of the input's refines the input. -/
theorem secCheck_sound {P : Plans} {S' : HSection} {pre : List HFunc} (h : secCheck P S' pre = true) :
    H.SecRefines (S'.update pre) S' := by
  simp only [secCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hent, hP⟩, hpre⟩, hrest⟩ := h
  have hnone : P.lookup S'.entry = none := by simpa using hent
  refine secRefinesH_of_conv (S := S'.update pre) (S' := S') (c' := S'.ctx) (c := S'.ctx) rfl rfl
    (R := fun I => Rel2.eqH S'.ctx S'.ctx I) (K := fun I => K P S'.ctx I) (fun _ _ => ()) ?_ ?_ rfl ?_
  · intro I w
    show (K P S'.ctx I S'.entry).pre () ⟨[], H.State.init w, [], H.State.init w⟩
    simp only [K, hnone, convOf, Conv.id]
    exact ⟨.nil, rfl⟩
  · intro I out out₀ hh
    have : out = out₀ := hh
    subst this
    exact H.OutRefines.refl _
  · intro g f' hg
    right
    have hname : f'.name = g := by
      have := List.find?_some hg
      simpa using this
    subst hname
    have hup : (S'.update pre).module.func? f'.name = some ((pre.find? (·.name == f'.name)).getD f') := by
      simp only [HSection.update, HModule.update_func?, hg, Option.map_some]
    cases hf : pre.find? (·.name == f'.name) with
    | none =>
      rw [hf] at hup
      refine ⟨f', hup, fun I => ?_⟩
      have hmem : f' ∈ S'.module.funcs := List.mem_of_find?_eq_some hg
      have h2 := List.all_eq_true.mp hrest f' hmem
      have hnp : pre.any (·.name == f'.name) = false := by
        have := List.find?_eq_none.mp hf
        refine List.any_eq_false.mpr fun x hx => ?_
        have := this x hx
        simpa using this
      rw [hnp, Bool.false_or] at h2
      exact pair_sim h2 _
    | some f =>
      rw [hf] at hup
      refine ⟨f, hup, fun I => ?_⟩
      have hmem := List.mem_of_find?_eq_some hf
      have hfn : f.name = f'.name := by simpa using List.find?_some hf
      have hok := List.all_eq_true.mp hpre f hmem
      simp only [hfn, hg] at hok
      rw [← hfn]
      exact pair_sim hok _

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' := secCheck_sound h

theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

end Fe.Sonatina.Stage3.Place.SigOpt
