import Fe.Sonatina.Stage3.Steps.MemLegFunc

/-!
# Soundness of the memory legalization check (`s3/memleg2a`)

`checkFunc_sound`: an accepted pair of functions is a refinement at every call relation, through
the injection with private blocks (`Rel.injW`).  `secCheckUpdate_sound` and `checkUpdate_sound`:
the same for the functions a step records, in a section and an object, as `S11a`.

The one place a bound on addresses is used is the aggregate `mstore`: the output's `gep`s add the
fields' offsets modulo `2 ^ 256` to the pointer, and the access the input resolves does not wrap
(`State.range_no_wrap`).
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

theorem checkFunc_spec {structs : List (String × List Ty)} {f f' : HFunc}
    (h : checkFunc structs f f' = true) : ∃ m geps lds, Spec structs f f' m geps lds := by
  simp only [checkFunc, Option.isNone_iff_eq_none] at h
  unfold whyFunc at h
  split at h
  · simp at h
  split at h
  · simp at h
  rcases hi : infer structs f f' true with _ | m
  · rw [hi] at h
    simp at h
  · rw [hi] at h
    simp only [whyWithF_eq] at h
    rcases hw : whyWith structs f f' m with _ | r
    · obtain ⟨geps, lds, hs⟩ := whyWith_spec hw
      exact ⟨m, geps, lds, hs⟩
    · rw [hw] at h
      simp only at h
      rcases hi' : infer structs f f' false with _ | m'
      · rw [hi'] at h
        simp at h
      · rw [hi'] at h
        simp only [whyWithF_eq] at h
        rcases hw' : whyWith structs f f' m' with _ | r'
        · obtain ⟨geps, lds, hs⟩ := whyWith_spec hw'
          exact ⟨m', geps, lds, hs⟩
        · rw [hw'] at h
          simp at h

/-- An accepted pair of functions is a refinement, at every call relation. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {f f' : HFunc}
    (h : checkFunc structs f f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) : FuncSim (HLang c I) (Rel.injW c I) f' f := by
  obtain ⟨m, geps, lds, G⟩ := checkFunc_spec h
  exact fun C => memleg_funcSimAt G hc C

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.injW (S'.update pre).ctx I)
    (fun _ _ => InjW.empty) (fun _ w => StRelW.init w)
    (fun I _ _ hh => Rel.injW_halt (S'.update pre).ctx I hh) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundInjW (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    have hok' : (match S'.module.func? g with
        | none => false
        | some f' => decide (f' = f) || checkFunc S'.module.structs f f') = true := by
      simp only [hfn, S13.lookupName_nameMap] at hok
      exact hok
    simp only [hg] at hok'
    replace hok := hok'
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundInjW (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-- The code reads each global of the sections of `h'` at its symbol, so it does those of the
    object with the functions put back: that keeps the globals, struct types and symbols. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

end Fe.Sonatina.Stage3.Place.MemLeg
