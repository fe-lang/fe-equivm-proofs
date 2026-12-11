import Fe.Sonatina.Cfg.Tunnel
import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Stage3.Steps.TunnelCheck

/-!
# The removal of empty blocks as a step (`s3/cfgsteps`)

`Cfg/Tunnel.lean` checks one function pair: the output is the input with some blocks that only forward
(`jump t`, no phi, no statement) removed and the edges into them retargeted (`Cfg.checkTunnelH`, its
`FuncSim` at equality `Cfg.tunnelH_funcSim`).  This file is the step, in the shape of `S11a.checkUpdate`
and `MemLeg.checkUpdate`: the functions a pass lists, each as it was before the pass, against the
function of its name in the object after it.

- `secCheckUpdate S' pre`: each function of `pre` is the function of its name in `S'` (an empty pair) or
  `S'`'s is its removal of empty blocks; `checkUpdate h' init runtime` asks it of both sections, and
  `checkUpdate_sound` says that `h'` with those functions put back is refined by `h'`
  (`H.SecRefines` per section: `secRefinesH_of_funcSim` at the relation `Rel.eq`).  An unlisted function
  is `S'`'s own.  The pair `(f, f')` can as well be one another checker builds (the function before a
  pass and an intermediate function it infers): `checkTunnelH f f'` and `tunnelH_funcSim` are the
  function-level interface.
- `checkUpdate_globalsRead`: putting functions back keeps the globals, struct types and symbols that
  `GlobalsRead` reads, so the code reads those of the object before the step.
- `whyFunc f f'`, `whyUpdate h' init runtime`: why a pair, or a step, is refused, as a category and a
  detail, for the tests and the corpus counts (nothing is proved about them; the tests check that they
  agree with the check).
-/

namespace Fe.Sonatina.Stage3.Place.Tunnel

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The step -/

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eq (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl) (fun _ out out₀ hh => ?_) rfl rfl rfl rfl fun g f' hg => ?_
  · obtain rfl : out = out₀ := hh
    exact OutRefines.refl out
  have hname : f'.name = g := by simpa using List.find?_some hg
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (Rel.eq_fund _) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (Rel.eq_fund _) f' _
    · exact tunnelH_funcSim hc (S'.update pre).ctx I _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-- The code reads each global of `h'`'s sections at its symbol, so it does those of `h'` with the
    functions put back: putting functions back keeps the globals, struct types and symbols (the three
    things `GlobalsRead` reads), whatever they are. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

end Fe.Sonatina.Stage3.Place.Tunnel
