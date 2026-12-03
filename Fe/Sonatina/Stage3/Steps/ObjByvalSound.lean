import Fe.Sonatina.Stage3.Steps.ObjByvalFuncSim

/-!
# The by-value object ABI, soundly (`s3/s4b`)

`whySec S S' = none` gives `H.SecRefines S S'` (`secRefines_of_whySec`), by `secRefinesH_of_conv` at the
conventions of the plans (`kOf`) over the injection with private blocks: a function the pass changes is a
`FuncSimConv` (`func_sim`); one it does not is its own simulation (`funcSimConv_refl`).  The object-level
wrapper has the shape of every `checkUpdate`: the functions before the pass are put back in the sections
after it.
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

theorem callsIn_of_not_callsFunc {f : HFunc} {G : String → Bool} (h : ExpandAbi.callsFunc G f = false) :
    CallsIn hSyn (fun g => G g = false) f := by
  intro b hb s hs g as hcall
  have hI : s.inst = .base (.call g as) := hSyn_call.mp hcall
  unfold ExpandAbi.callsFunc at h
  simp only [List.any_eq_false, Bool.not_eq_true] at h
  have := h b hb s hs
  simpa [hI] using this

theorem kOf_none {sigMap : List (String × SigPlan)} {c : H.Ctx} {I : ExecutionEnv} {g : String}
    (h : sigMap.lookup g = none) : kOf sigMap c I g = Conv.id (Rel2.injW c c I) := by
  simp [kOf, h]

/-- An accepted pair of sections is a refinement. -/
theorem secRefines_of_whySec {S S' : HSection} (h : whySec S S' = none) :
    H.SecRefines S S' := by
  obtain ⟨hent, hsym, hstr, hglob, hnames, sigMap, hsm, hentry, hpairs⟩ := whySec_spec h
  have hctx : S'.ctx = S.ctx := by unfold HSection.ctx; rw [hsym, hstr, hglob]
  have hPlans : ∀ g gp, sigMap.lookup g = some gp → PlanOk S.ctx.structs gp := fun g gp hl =>
    sigMapOf_planOk hsm g gp hl
  refine secRefinesH_of_conv (c' := S.ctx) (c := S.ctx) hctx rfl
    (R := fun I => Rel2.injW S.ctx S.ctx I) (fun I => kOf sigMap S.ctx I) (fun _ _ => InjW.empty)
    (fun I w => ?_) (fun I out out₀ hh => ?_) hent fun g f' hg => ?_
  · rw [kOf_none hentry]
    exact ⟨.nil, StRelW.init w⟩
  · obtain rfl : out = out₀ := hh
    exact H.OutRefines.refl _
  · refine .inr ?_
    have hname : f'.name = g := by simpa using List.find?_some hg
    obtain ⟨f, hf, hwp⟩ := S11a.func?_aligned (P := fun f f' => whyPair S.module.structs sigMap f f' = none)
      hnames (fun p hp => hpairs p hp) hg
    refine ⟨f, hf, fun I => ?_⟩
    rcases whyPair_spec hwp with ⟨rfl, hl, hcalls⟩ | hcheck
    · rw [← hname]
      refine funcSimConv_refl (G := fun g' => (fun g'' => (sigMap.lookup g'').isSome) g' = false)
        (fundInjW2 S.ctx I) ?_ ?_ (callsIn_of_not_callsFunc hcalls)
      · rw [kOf_none hl]; exact Conv.Serves.refl _
      · intro g' hg'
        have : sigMap.lookup g' = none := by simpa using hg'
        rw [kOf_none this]; exact Conv.Serves.refl _
    · obtain ⟨cx, a, zs, us, F⟩ := whyFn_good hcheck
      have : f.name = g := F.name.symm.trans hname
      rw [← this]
      exact func_sim F hPlans _

/-- An accepted pair of objects is a refinement. -/
theorem check_sound {h h' : H.Object} (he : check h h' = true) : ObjRefines h h' := by
  simp only [check, checkSec, Bool.and_eq_true, Option.isNone_iff_eq_none] at he
  exact ObjRefines.of_secs (secRefines_of_whySec he.1) (secRefines_of_whySec he.2)

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`,
    when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, secCheckUpdate, HSection.updateF_eq, Bool.and_eq_true, Option.isNone_iff_eq_none] at he
  exact ObjRefines.of_secs (secRefines_of_whySec he.1) (secRefines_of_whySec he.2)

/-- The code reads each global of the sections of `h'` at its symbol, so it does those of the object with
    the functions put back: that keeps the globals, struct types and symbols. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

end Fe.Sonatina.Stage3.Place.ObjByval
