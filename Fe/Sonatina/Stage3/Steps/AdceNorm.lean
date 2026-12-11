import Fe.Sonatina.Cfg.AdceNorm
import Fe.Sonatina.Stage3.Steps.AdceNormCheck
import Fe.Sonatina.Stage3.Steps.AdceVia

/-!
# The pass `evm_legalize_adce` as a step (`s3/adce3`)

`Cfg.AdceNorm.checkFunc` (rounds of a collapse of branches to one block and a dead code step, then the
removal of the empty blocks and the dead `alloca`s and `evm_malloc`s) as a step, in the shape of `AdceHUpdate`, `AdceVia` and
`AdceAlloc`: `secCheckUpdate S' pre`, `checkUpdate h' init runtime`, `checkUpdate_sound : … → ObjRefines …`,
`checkUpdate_globalsRead`.  It accepts every pair `AdceH.checkFunc`, `AdceVia.checkFunc` and
`AdceAlloc.Via.checkFunc` accept, and the pairs in which the pass also collapsed a branch.  The relation is
the block injection with the input's heap counter at least the output's (`Rel.injLeSub`), the world the empty bijection at the start of a section's run, as in
`AdceAlloc`'s step.  `whyFunc` is the diagnostic, for the tests and the corpus counts.
-/

namespace Fe.Sonatina.Stage3.Place.AdceNorm

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.injLeSub (S'.update pre).ctx I)
    (fun _ _ => Inj.empty) (fun _ w => StRelH.init_le w)
    (fun I _ _ hh => Rel.injLeSub_halt (S'.update pre).ctx I hh) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundInjLeSub (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundInjLeSub (S'.update pre).ctx I) f' _
    · exact Cfg.AdceNorm.checkFunc_sound hc (S'.update pre).ctx I rfl rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-- The code reads each global of the sections of `h'` at its symbol, so it does those of the object
    with the functions put back: that keeps the globals, struct types and symbols. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

end Fe.Sonatina.Stage3.Place.AdceNorm
