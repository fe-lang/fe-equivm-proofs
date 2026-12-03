import Fe.Sonatina.Cfg.Trim
import Fe.Sonatina.Stage3.Place.Globals

/-!
# Cutting blocks after calls that never return, as a step (`s3/merge`)

`Cfg.checkTrimH` checks one function pair (`Cfg/Trim.lean`); this is the step in the shape of
`Tunnel.checkUpdate`: the functions a pass lists, each as it was before the pass, against the function of
its name in the object after it.  The functions that never return are those of the section before the pass
(`S'.update pre`) that have no `return` terminator: `post_evm_legalize_cfg_cleanup` at `-O0` is this step.

- `secCheckUpdate S' pre`, `checkUpdate h' init runtime`, `checkUpdate_sound`, `checkUpdate_globalsRead`;
- `whyFunc nr f f'`, `whyUpdate h' init runtime`: why a pair, or a step, is refused.
-/

namespace Fe.Sonatina.Stage3.Place.Trim

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem neverReturns_spec {M : HModule} {g : String} (h : neverReturns M g = true) :
    ∃ f, M.func? g = some f ∧ f.blocks.all (fun b => noRet b.term) = true := by
  unfold neverReturns at h
  rcases hf : M.func? g with _ | f
  · rw [hf] at h; cases h
  · rw [hf] at h; exact ⟨f, rfl, h⟩

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its cutting after calls to the
    functions of the section before the pass that never return. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkTrimH (neverReturns (S'.update pre).module) f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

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
    · exact trim_funcSimAt hc (neverRet_module fun g' hg' => neverReturns_spec hg')

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-- Putting functions back keeps the globals, struct types and symbols that `GlobalsRead` reads. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why the output block `b'` is not the input's `b` cut after a call to a function that never returns. -/
def whyBlock (nr : String → Bool) (b b' : HBlock) : Option (String × String) :=
  if decide (b' = b) then none
  else if b'.id != b.id then some ("block ids differ", s!"block{b.id} and block{b'.id}")
  else if !decide (b'.phis = b.phis) then some ("phis differ", s!"block{b.id}")
  else if !decide (b'.term = .base .unreachable) then
    some ("the terminator is not `unreachable`", s!"block{b.id}")
  else if !decide (b.body.take b'.body.length = b'.body) then
    some ("the statements are not a prefix of the input's", s!"block{b.id}")
  else match b'.body.getLast?.bind Cfg.calleeOf with
    | some g => if nr g then none else some ("the call is to a function that may return", s!"block{b.id}: %{g}")
    | none => some ("the block does not end in a call", s!"block{b.id}")

/-- Why `checkTrimH nr f f'` fails, as a category and a detail. -/
def whyFunc (nr : String → Bool) (f f' : HFunc) : Option (String × String) :=
  if f'.name != f.name then some ("function name", f'.name)
  else if !decide (f'.params = f.params) then some ("parameters differ", f'.name)
  else if !decide (f'.rets = f.rets) then some ("return types differ", f'.name)
  else if f'.blocks.length != f.blocks.length then some ("number of blocks differs", f'.name)
  else (f.blocks.zip f'.blocks).findSome? fun (b, b') => whyBlock nr b b'

def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else (whyFunc (neverReturns (S'.update pre).module) f f').map fun (cat, d) =>
        s!"{f.name}: {cat} ({d})"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map fun d => ("init", d)) <|>
    ((whySec h'.runtime runtime).map fun d => ("runtime", d))

end Fe.Sonatina.Stage3.Place.Trim
