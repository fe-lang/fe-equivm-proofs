import Fe.Sonatina.Cfg.Conv
import Fe.Sonatina.H.Refines

/-!
# `secRefinesH_of_conv` for a refinement on the calls whose code satisfies `P` (`s3/constdata`)

`secRefinesOnH_of_conv` is `Cfg.secRefinesH_of_conv` with the condition on the code the call runs threaded through the relation and the
conventions (`R I hP`, `K I hP`): the relation of a pass that reads the code (`const_data` reads the bytes of the blobs the code embeds)
holds only for the code the call runs (`P I.code`).  The statement and the proof are those of `secRefinesH_of_conv`, with `hP` in each
quantifier over the environment `I`.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

theorem secRefinesOnH_of_conv {P : ByteArray → Prop} {S S' : H.HSection} {c' c : H.Ctx} (hc' : S'.ctx = c')
    (hc : S.ctx = c) {R : ∀ I, P I.code → Rel2 (HLang c' I) (HLang c I)}
    (K : ∀ I (hP : P I.code), String → Conv (R I hP))
    (ρ₀ : ∀ I (hP : P I.code) (_ : World), (R I hP).W)
    (hρ₀ : ∀ I (hP : P I.code) (w : World), (K I hP S.entry).pre (ρ₀ I hP w)
      ⟨[], H.State.init w, [], H.State.init w⟩)
    (hres : ∀ I (hP : P I.code) (out out₀ : H.Outcome), (R I hP).halt out out₀ → H.OutRefines out₀ out)
    (hentry : S'.entry = S.entry)
    (hf : ∀ g f', S'.module.func? g = some f' → (∀ I hP, (K I hP g).Dead) ∨
      ∃ f, S.module.func? g = some f ∧
        ∀ I hP, FuncSimConv (K I hP) g (ExecFunc (HLang c I) S.module.func?) f' f) :
    H.SecRefinesOn P S S' := by
  subst hc' hc
  intro I w out hP h
  have h' := execFunc_gen h
  rw [hentry] at h'
  have hC := ExecFunc.of_funcs_conv (K := K I hP) (P := S.module.func?) (P' := S'.module.func?)
    fun g f' hg => (hf g f' hg).imp (fun hd => hd I hP) fun ⟨f, hfS, hsim⟩ => ⟨f, hfS, hsim I hP⟩
  obtain ⟨o₀, h₀, hr⟩ := hC S.entry (ρ₀ I hP w) ⟨[], H.State.init w, [], H.State.init w⟩ (.halt out)
    (hρ₀ I hP w) h'
  rcases hr with ⟨x, rfl, rfl | rfl⟩ | hr
  · exact ⟨.ub, gen_execFunc h₀, .inl rfl⟩
  · exact ⟨.exhausted, gen_execFunc h₀, .inr (.inl rfl)⟩
  · cases o₀ with
    | ret _ _ => exact hr.elim
    | halt out₀ => exact ⟨out₀, gen_execFunc h₀, hres I hP out out₀ hr⟩

end Fe.Sonatina.Cfg
