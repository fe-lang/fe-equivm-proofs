import Fe.Sonatina.Cfg.AdceAllocVia
import Fe.Sonatina.Stage3.Steps.AdceVia

/-!
# Dead code elimination with dead `alloca`s and `evm_malloc`s, per function a step records (`s3/adce2`, `s3/adcex`)

`Cfg.AdceAlloc.Via.checkFunc` (the dead code check, the removal of `alloca`s and `evm_malloc`s no one uses, and of the
blocks the step empties) as a step, in the shape of `S11a`'s and `MemLeg`'s: `secCheckUpdate S' pre`,
`checkUpdate h' init runtime`, `checkUpdate_sound : … → ObjRefines …`, `checkUpdate_globalsRead`.  It
accepts every pair `AdceVia.checkUpdate` accepts, and a pair with dead allocations too.  The relation is
the block injection with the input's heap counter at least the output's (`Rel.injLeSub`), the world the empty bijection at the start of a section's run, as
`S11a.secCheckUpdate_sound`: an output without the allocation has blocks of other ids than the input.
-/

namespace Fe.Sonatina.Stage3.Place.AdceAlloc

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is a dead code step of it
    that may also remove dead `alloca`s and the blocks it empties. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || Cfg.AdceAlloc.Via.checkFunc S'.module.structs S'.module.globals f f'

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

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
    · exact Cfg.AdceAlloc.Via.checkFunc_sound hc (S'.update pre).ctx I rfl rfl _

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

/-- Why a pair is refused: the first hop's reason, the second's, or the third's. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  let gp := (Cfg.AdceAlloc.infer f f').1
  let g := (Cfg.AdceAlloc.infer f f').2
  ((AdceH.whyFunc structs globals f gp).map fun w => s!"statements: {w}") <|>
    ((Cfg.AdceAlloc.whyFunc structs gp g).map fun w => s!"allocas: {w}") <|>
    (if f.blocks.length == f'.blocks.length then
      (if g = f' then none else some "blocks: the output is not the function without the dead statements")
     else (Tunnel.whyFunc g f').map fun (c, d) => s!"blocks: {c} ({d})")

end Fe.Sonatina.Stage3.Place.AdceAlloc
