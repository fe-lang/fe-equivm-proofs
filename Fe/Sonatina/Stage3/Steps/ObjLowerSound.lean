import Fe.Sonatina.Stage3.Steps.ObjLowerSim

/-!
# The object lowering, soundly (`s3/s4d`)

`whySec S S' = none` gives `H.SecRefines S S'` (`secRefines_of_whySec`), by `secRefinesH_of_conv` at the
conventions `objK`, with one context (the struct table is the same on both sides), under `MatInt`:
H's `obj.materialize.stack` of an integer is `ub` (`chain-h1b`).  The object-level wrapper has the shape of
every `checkUpdate`: the functions before the pass are put back in the sections after it.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- An accepted pair of sections is a refinement. -/
theorem secRefines_of_whySec (hMat : MatInt) {S S' : HSection} (h : whySec S S' = none) :
    H.SecRefines S S' := by
  obtain ⟨hent, hsym, hstr, hlow, hnames, hnd, hentryP, hpairs⟩ := whySec_spec h
  have hctx : S'.ctx = S.ctx := by unfold HSection.ctx; rw [hsym, hstr]
  refine secRefinesH_of_conv (c' := S.ctx) (c := S.ctx) hctx rfl (R := fun I => objR S.ctx I)
    (fun I => objK S S.ctx I) (fun _ _ => ()) (fun I w => ?_) (fun I out out₀ hh => ?_) hent
    fun g f' hg => ?_
  · refine ⟨?_, by simp [State.erase, State.init]⟩
    simp only [objK]
    cases hf : S.module.func? S.entry with
    | none => trivial
    | some fg =>
      have hmem := List.mem_of_find?_eq_some hf
      have hname : fg.name = S.entry := by simpa using List.find?_some hf
      have := hentryP fg hmem hname
      show VTl (fg.params.map (·.2)) [] []
      rw [this]
      exact .nil
  · obtain rfl : out = out₀ := hh
    exact H.OutRefines.refl _
  · refine .inr ?_
    have hname : f'.name = g := by simpa using List.find?_some hg
    obtain ⟨f, hf, hwf⟩ := S11a.func?_aligned (P := fun f f' => whyFn S.module.structs (sigsOf S) f f' = .ok ())
      hnames (fun p hp => hpairs p hp) hg
    exact ⟨f, hf, fun I => func_sim hMat (whyFn_good hwf) hf⟩

/-- An accepted pair of objects is a refinement. -/
theorem check_sound (hMat : MatInt) {h h' : H.Object} (he : check h h' = true) : ObjRefines h h' := by
  simp only [check, checkSec, Bool.and_eq_true, Option.isNone_iff_eq_none] at he
  exact ObjRefines.of_secs (secRefines_of_whySec hMat he.1) (secRefines_of_whySec hMat he.2)

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`,
    when `checkUpdate` accepts them. -/
theorem checkUpdate_sound (hMat : MatInt) {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, secCheckUpdate, Bool.and_eq_true, Option.isNone_iff_eq_none] at he
  exact ObjRefines.of_secs (secRefines_of_whySec hMat he.1) (secRefines_of_whySec hMat he.2)

/-- The code reads each global of the sections of `h'` at its symbol, so it does those of the object with
    the functions put back: that keeps the globals, struct types and symbols. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

end Fe.Sonatina.Stage3.Place.ObjLower
