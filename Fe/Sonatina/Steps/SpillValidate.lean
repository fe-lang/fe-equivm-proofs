import Fe.Sonatina.Steps.SpillBranchCanon
import Fe.Sonatina.Steps.SpillCfgCleanup
import Fe.Sonatina.Steps.SpillSchemas
import Fe.Sonatina.Steps.GvnRewriteSound
import Fe.Sonatina.Steps.AdceSound
import Fe.Sonatina.Steps.GvnPruneSound
import Fe.Sonatina.Steps.LowerSwitchesSound
import Fe.Sonatina.Steps.SccpPruneSound
import Fe.Sonatina.Steps.ConstCallArgs

/-!
# Link 4 on `ExecSp`

`validate_execSp`: a record that validates takes a run of the sidecar's machine IR with spills
(`ExecSp`), in a context with the section's symbols, to a run of the module right after lowering,
which is the module `Place` is checked against: the same result in related worlds, or the panic
`spillClobbered`.  Every step kind has a simulation against `ExecSp` (`stepSp_all`: `StepSp`), so
no kind is excluded.
-/

namespace Fe.Sonatina

open Fe.Sonatina.Steps

theorem constCallArgs_stepSp : StepSp .constCallArgs :=
  StepSp.of_func fun _ _ _ _ _ _ _ _ _ _ hc _ => by simp [checkFunc] at hc

theorem scheduleHashStores_stepSp : StepSp .scheduleHashStores :=
  StepSp.of_func fun _ _ _ _ f _ s F _ hwf hc _ => by
    simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [hc.2]
    exact ⟨_, fun _ _ hcl _ => FuncSimSp.refl hcl (Func.wf_machine hwf)⟩

/-- Every step kind has a simulation against `ExecSp`. -/
theorem stepSp_all : ∀ k, StepSp k := by
  intro k
  cases k
  · exact cfgCleanup_stepSp
  · exact branchCanon_stepSp
  · exact Schemas.scalarCanonicalize_stepSp
  · exact Schemas.knownBitsSimplify_stepSp
  · exact Schemas.sccpPrune_stepSp
  · exact Schemas.sccpFold_stepSp
  · exact adce_stepSp
  · exact Schemas.gvnPrune_stepSp
  · exact Schemas.gvnRewrite_stepSp
  · exact lowerSwitches_stepSp
  · exact branchConditions_stepSp
  · exact coalesceCopies_stepSp
  · exact edgeSplit_stepSp
  · exact constCallArgs_stepSp
  · exact scheduleHashStores_stepSp

theorem validate_execSp {syms : List String} {r : MachineSteps} {final : Module}
    (hv : validate syms r final = true) :
    ExecLift syms final (r.module final.structs) :=
  validate_execLift (fun k _ => stepSp_all k) hv

theorem validateRoot_execSp {roots syms : List String} {r : MachineSteps} {final : Module}
    (hv : validateRoot roots syms r final = true) :
    ExecLiftAt roots syms final (r.module final.structs) :=
  (validateWithRoots_execLiftAt (fun k _ => Or.inr (stepSp_all k)) hv).2.2

end Fe.Sonatina
