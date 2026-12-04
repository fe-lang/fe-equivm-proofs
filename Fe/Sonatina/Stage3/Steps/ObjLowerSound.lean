import Fe.Sonatina.Stage3.Steps.ObjLowerSim

/-!
# The object lowering, soundly (`s3/s4d`, `s3/enumtier`)

`whySec S S' = none` gives `H.SecRefines S S'` (`secRefines_of_whySec`), by `secRefinesH_of_conv` at the conventions
`objK`, over the two contexts (the struct table of the input and the one after the pass), the relation `objR` (states
related by `StP` and `FragFit`).  The object-level wrapper has the shape of every `checkUpdate`: the functions and the
declarations before the pass are put back in the sections after it (`Early.Head.DChanged.before`).

The window lemmas (`WinSim`, `FoldSim` of `ObjLowerSim`) are a hypothesis of the theorems here, `WinFacts`.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- The window lemmas for every function, once and for all: what `ObjLowerWins` proves from the per-window lemmas. -/
def WinFacts : Prop :=
  ∀ (tb : Tab) (S : HSection) (c' c : H.Ctx) (I : ExecutionEnv) (f f' : HFunc)
    (C' : CallRel (HLang c' I)) (C : CallRel (HLang c I)),
    WinSim tb S c' c I f f' C' C ∧ FoldSim tb S c' c I f f' C' C

theorem stP_init (w : World) : StP (State.init w) (State.init w) :=
  ⟨rfl, rfl, rfl, fun b blk hb => by simp [State.init] at hb, State.PoisonFree.init w⟩

/-- An accepted pair of sections is a refinement. -/
theorem secRefines_of_whySec (hW : WinFacts) {S S' : HSection} (h : whySec S S' = none) :
    H.SecRefines S S' := by
  obtain ⟨r, hh, hTab, hpairs⟩ := whySec_spec h
  obtain ⟨hent, hsym, hfix, hglob, htab, hnames, hnd, hentryP⟩ := whyHead_spec hh
  have hT : TableOk S.ctx.structs S'.ctx.structs r.1 r.2.1 r.2.2 := tableOk_spec htab
  refine secRefinesH_of_conv (c' := S'.ctx) (c := S.ctx) rfl rfl (R := fun I => objR S'.ctx S.ctx I)
    (fun I => objK S S'.ctx S.ctx r.1 r.2.2 I) (fun _ _ => ()) (fun I w => ?_) (fun I out out₀ hh => ?_) hent
    fun g f' hg => ?_
  · refine ⟨?_, stP_init w, State.FragFit.init w⟩
    simp only [objK]
    cases hf : S.module.func? S.entry with
    | none => trivial
    | some fg =>
      have hmem := List.mem_of_find?_eq_some hf
      have hname : fg.name = S.entry := by simpa using List.find?_some hf
      have := hentryP fg hmem hname
      show VTl _ _ _ _ (fg.params.map (·.2)) [] []
      rw [this]
      exact .nil
  · obtain rfl : out = out₀ := hh
    exact H.OutRefines.refl _
  · refine .inr ?_
    have hname : f'.name = g := by simpa using List.find?_some hg
    obtain ⟨f, hf, hwf⟩ := S11a.func?_aligned (P := fun f f' => whyFn (Tab.ofHead S S' r) f f' = .ok ())
      hnames (fun p hp => hpairs p hp) hg
    exact ⟨f, hf, fun I => func_sim (fun C' => (hW _ S S'.ctx S.ctx I f f' C' _).1)
      (fun C' => (hW _ S S'.ctx S.ctx I f f' C' _).2) (whyFn_good hwf) hT rfl rfl rfl
      (by simp only [HSection.ctx, hsym]) hglob hf⟩


/-- An accepted pair of objects is a refinement. -/
theorem check_sound (hW : WinFacts) {h h' : H.Object} (he : check h h' = true) : ObjRefines h h' := by
  simp only [check, checkSec, Bool.and_eq_true, Option.isNone_iff_eq_none] at he
  exact ObjRefines.of_secs (secRefines_of_whySec hW he.1) (secRefines_of_whySec hW he.2)

/-- The object before the pass, put back in the object `h'` after it (the functions the step lists and the
    declarations it changed), is refined by `h'` when `checkUpdate` accepts the step. -/
theorem checkUpdate_sound (hW : WinFacts) {h' : H.Object} {c : Early.Head.DChanged}
    (he : checkUpdate h' c = true) : ObjRefines (c.before h') h' := by
  simp only [checkUpdate, secCheckUpdate, Bool.and_eq_true, Option.isNone_iff_eq_none] at he
  exact ObjRefines.of_secs (secRefines_of_whySec hW he.1.1) (secRefines_of_whySec hW he.1.2)

/-- The code that reads each global of the sections of `h'` at its symbol reads those of the object before the pass:
    the step's declarations leave the globals as they were (`globalsOk`). -/
theorem checkUpdate_globalsRead {h' : H.Object} {c : Early.Head.DChanged} {rc ic : ByteArray}
    (he : checkUpdate h' c = true) (hr : Early.Head.GlobalsReadBoth h' rc ic) :
    Early.Head.GlobalsReadBoth (c.before h') rc ic := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact c.globalsRead_before he.2 hr

end Fe.Sonatina.Stage3.Place.ObjLower
