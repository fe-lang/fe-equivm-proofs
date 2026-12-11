import Fe.Sonatina.Stage3.Steps.MergeCheck
import Fe.Sonatina.Stage3.Steps.PairStep

/-!
# Merging and removing blocks as a step (`s3/merge`)

`Cfg/MergeCheck.lean` checks one function pair: the output is the input with blocks merged into their
single predecessors and forwarding blocks (empty, perhaps with phis) removed, edges retargeted and phis
composed (`Cfg.checkMergeH`; its `FuncSim` at `Rel.eqSub` is `Cfg.mergeH_funcSim`).  This file is the step
in the shape of `Tunnel.checkUpdate` (through `PairStep`): the functions a pass lists, each as it was
before the pass, against the function of its name in the object after it.  `evm_legalize_cfg_cleanup` is
this at `-O0`.

- `secCheckUpdate S' pre`, `checkUpdate h' init runtime`, `checkUpdate_sound`,
  `checkUpdate_globalsRead`: as `Tunnel`'s.
- `whyFunc f f'`, `whyUpdate h' init runtime`: why a pair, or a step, is refused, as a category and a
  detail, for the tests and the corpus counts (nothing is proved about them; the tests check that they
  agree with the check).
-/

namespace Fe.Sonatina.Stage3.Place.Merge

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The step -/

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' :=
  PairStep.secCheckUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ hc I => mergeH_funcSim hc _ I) h

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' :=
  PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ _ hc I => mergeH_funcSim hc _ I) he

/-- Putting functions back keeps the globals, struct types and symbols that `GlobalsRead` reads. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic :=
  PairStep.checkUpdateWith_globalsRead hr

end Fe.Sonatina.Stage3.Place.Merge
