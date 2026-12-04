import Fe.Sonatina.Cfg.Conv
import Fe.Sonatina.H.Refines

/-!
# `secRefinesH_of_conv` for a refinement under a condition on the execution environment (`s3/constdata`)

`secRefinesIfH_of_conv` is `Cfg.secRefinesH_of_conv` with the condition `Q I` on the environment of the call threaded through the
relation and the conventions (`R I hQ`, `K I hQ`): the relation of a pass that reads the code (`const_data` reads the bytes of
the blobs the code embeds) holds only for the code the call runs (`Q I := P I.code`), and a pass that uses a bound on the calldata
holds only where it is `CalldataFits`.  The statement and the proof are those of `secRefinesH_of_conv`, with `hQ` in each
quantifier over the environment `I`.  `secRefinesIfH_of_funcSim_conv` is `secRefinesH_of_funcSim_conv` likewise.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

theorem secRefinesIfH_of_conv {Q : ExecutionEnv → Prop} {S S' : H.HSection} {c' c : H.Ctx} (hc' : S'.ctx = c')
    (hc : S.ctx = c) {R : ∀ I, Q I → Rel2 (HLang c' I) (HLang c I)}
    (K : ∀ I (hQ : Q I), String → Conv (R I hQ))
    (ρ₀ : ∀ I (hQ : Q I) (_ : World), (R I hQ).W)
    (hρ₀ : ∀ I (hQ : Q I) (w : World), (K I hQ S.entry).pre (ρ₀ I hQ w)
      ⟨[], H.State.init w, [], H.State.init w⟩)
    (hres : ∀ I (hQ : Q I) (out out₀ : H.Outcome), (R I hQ).halt out out₀ → H.OutRefines out₀ out)
    (hentry : S'.entry = S.entry)
    (hf : ∀ g f', S'.module.func? g = some f' → (∀ I hQ, (K I hQ g).Dead) ∨
      ∃ f, S.module.func? g = some f ∧
        ∀ I hQ, FuncSimConv (K I hQ) g (ExecFunc (HLang c I) S.module.func?) f' f) :
    H.SecRefinesIf Q S S' := by
  subst hc' hc
  intro I w out hQ h
  have h' := execFunc_gen h
  rw [hentry] at h'
  have hC := ExecFunc.of_funcs_conv (K := K I hQ) (P := S.module.func?) (P' := S'.module.func?)
    fun g f' hg => (hf g f' hg).imp (fun hd => hd I hQ) fun ⟨f, hfS, hsim⟩ => ⟨f, hfS, hsim I hQ⟩
  obtain ⟨o₀, h₀, hr⟩ := hC S.entry (ρ₀ I hQ w) ⟨[], H.State.init w, [], H.State.init w⟩ (.halt out)
    (hρ₀ I hQ w) h'
  rcases hr with ⟨x, rfl, rfl | rfl⟩ | hr
  · exact ⟨.ub, gen_execFunc h₀, .inl rfl⟩
  · exact ⟨.exhausted, gen_execFunc h₀, .inr (.inl rfl)⟩
  · cases o₀ with
    | ret _ _ => exact hr.elim
    | halt out₀ => exact ⟨out₀, gen_execFunc h₀, hres I hQ out out₀ hr⟩

/-- `secRefinesH_of_funcSim_conv` under a condition on the execution environment: one relation, the identity convention for every
    function, and the same context. -/
theorem secRefinesIfH_of_funcSim_conv {Q : ExecutionEnv → Prop} {S S' : H.HSection}
    {R : ∀ I, Q I → Rel (HLang S.ctx I)} (ρ₀ : ∀ I (hQ : Q I) (_ : World), (R I hQ).W)
    (hρ₀ : ∀ I (hQ : Q I) (w : World), (R I hQ).st (ρ₀ I hQ w) (H.State.init w) (H.State.init w))
    (hres : ∀ I (hQ : Q I) (out out₀ : H.Outcome), (R I hQ).halt out out₀ → H.OutRefines out₀ out)
    (hentry : S'.entry = S.entry) (hsym : S'.symbols = S.symbols) (hstr : S'.module.structs = S.module.structs)
    (hglob : S'.module.globals = S.module.globals)
    (hf : ∀ g f', S'.module.func? g = some f' → ∃ f, S.module.func? g = some f ∧
      ∀ I (hQ : Q I), FuncSimAt (HLang S.ctx I) (R I hQ) (ExecFunc (HLang S.ctx I) S.module.func?) f' f) :
    H.SecRefinesIf Q S S' := by
  have hctx : S'.ctx = S.ctx := by simp only [H.HSection.ctx, hsym, hstr, hglob]
  refine secRefinesIfH_of_conv (R := fun I hQ => (R I hQ).toRel2)
    (K := fun I hQ _ => Conv.id (R I hQ).toRel2) hctx rfl ρ₀ (fun I hQ w => ⟨.nil, hρ₀ I hQ w⟩) hres hentry
    fun g f' hg => ?_
  obtain ⟨f, hfS, hsim⟩ := hf g f' hg
  exact .inr ⟨f, hfS, fun I hQ => (funcSimAt_iff (R I hQ) g _ f' f).mpr (hsim I hQ)⟩

end Fe.Sonatina.Cfg
