import Fe.Sonatina.Steps.SpillBranchCanon
import Fe.Sonatina.Steps.SpillCfgCleanup
import Fe.Sonatina.Steps.SpillSchemas
import Fe.Sonatina.Steps.GvnRewriteSound
import Fe.Sonatina.Steps.AdceSound
import Fe.Sonatina.Steps.GvnPruneSound
import Fe.Sonatina.Steps.LowerSwitchesSound
import Fe.Sonatina.Steps.SccpPruneSound
import Fe.Sonatina.SpillLink

/-!
# Link 4 on `ExecSp`

`validate_execSp`: a record that validates and uses only the step kinds the spill route handles
(`spillKindsOk`: the kinds of `spillKinds`, each with a simulation against `ExecSp`, `StepSp`)
takes a run of the sidecar's machine IR with spills (`ExecSp`), in a context with the section's
symbols, to a run of the module right after lowering, which is the module `Place` is checked
against: the same result in related worlds, or the panic `spillClobbered`.
-/

namespace Fe.Sonatina

open Fe.Sonatina.Steps

theorem validateWith_of_kinds {allowed allowed' : List StepKind} {syms : List String}
    {r : MachineSteps} {final : Module} (hk : r.kinds.all allowed'.contains = true)
    (h : validateWith allowed syms r final = true) : validateWith allowed' syms r final = true := by
  simp only [validateWith, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨hk, h2⟩, h3⟩, h4⟩

/-- Each kind the spill route handles has a simulation against `ExecSp`. -/
theorem spillKinds_stepSp : ∀ k ∈ spillKinds, StepSp k := by
  intro k hk
  simp only [spillKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coalesceCopies_stepSp
  · exact edgeSplit_stepSp
  · exact cfgCleanup_stepSp
  · exact branchCanon_stepSp
  · exact branchConditions_stepSp
  · exact Schemas.sccpFold_stepSp
  · exact Schemas.knownBitsSimplify_stepSp
  · exact Schemas.scalarCanonicalize_stepSp
  · exact Schemas.gvnRewrite_stepSp
  · exact adce_stepSp
  · exact Schemas.gvnPrune_stepSp
  · exact Schemas.sccpPrune_stepSp
  · exact lowerSwitches_stepSp

theorem validate_execSp {syms : List String} {r : MachineSteps} {final : Module}
    (hk : spillKindsOk r = true) (hv : validate syms r final = true) :
    ExecLift syms final (r.module final.structs) :=
  validate_execLift spillKinds_stepSp (validateWith_of_kinds (allowed' := spillKinds) hk hv)

end Fe.Sonatina
