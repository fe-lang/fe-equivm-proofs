import Fe.Sonatina.Steps.SpillCoalesce
import Fe.Sonatina.Steps.SpillEdgeSplit
import Fe.Sonatina.SpillLink

/-!
# Link 4 on `ExecSp`

`validate_execSp`: a record that validates and uses only the step kinds the spill route handles
(`spillKindsOk`: `edge_split` and `coalesce_copies`) takes a run of the sidecar's machine IR with
spills (`ExecSp`) to a run of the module right after lowering, which is the module `Place` is
checked against: the same result in related worlds, or the panic `spillClobbered`.
-/

namespace Fe.Sonatina

open Fe.Sonatina.Steps

theorem validateWith_of_kinds {allowed allowed' : List StepKind} {syms : List String}
    {r : MachineSteps} {final : Module} (hk : r.kinds.all allowed'.contains = true)
    (h : validateWith allowed syms r final = true) : validateWith allowed' syms r final = true := by
  simp only [validateWith, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨hk, h2⟩, h3⟩, h4⟩

theorem spillKinds_contains {r : MachineSteps} (h : spillKindsOk r = true) :
    r.kinds.all [StepKind.coalesceCopies, StepKind.edgeSplit].contains = true := by
  simp only [spillKindsOk, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  intro k hk
  rcases h k hk with rfl | rfl <;> simp

theorem validate_execSp {syms : List String} {r : MachineSteps} {final : Module}
    (hk : spillKindsOk r = true) (hv : validate syms r final = true) :
    ExecLift final (r.module final.structs) :=
  validate_execLift (allowed := [.coalesceCopies, .edgeSplit])
    (fun k hk' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl
      · exact coalesceCopies_stepSp
      · exact edgeSplit_stepSp)
    (validateWith_of_kinds (spillKinds_contains hk) hv)

end Fe.Sonatina
