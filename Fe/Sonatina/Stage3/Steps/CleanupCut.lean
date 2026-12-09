import Fe.Sonatina.Stage3.Steps.CleanupX
import Fe.Sonatina.Stage3.Steps.Trim
import Fe.Sonatina.Stage3.Steps.MemLegTunnel

/-!
# The cut after a call that never returns, then the block cleanup, in one step (`DESIGN-EXT-CONTROL.md` §4.1, CC4, tip C5)

`CfgCleanup`'s `trim_after_noreturn_call` (`optim/cfg_cleanup.rs`) cuts a block after a call to a function that never returns and
ends it in `unreachable`; in the module optimizer the same step also merges blocks, among them the one with the call into its
predecessors, and removes the blocks the cut leaves unreachable.  The pair `(f, f')` is checked through the intermediate function
`cutAll nr f` (untrusted): `f` with each block cut after its first call to a function `nr` names, `nr` being `neverReturns` of the
section before the step (`Cfg/Trim.lean`).  Two landed hops: `Cfg.checkTrimH nr f (cutAll nr f)` (`Trim`, at `Rel.eq`) and
`CleanupX.checkFunc S' (cutAll nr f) f'`.  A `FuncSim` does not compose with `Trim`'s `FuncSimAt`, so the hops compose at the
sections, as `MemLegTunnel` does: the section with the cut functions in place of the output's is refined by the output's
(`CleanupX.secCheckUpdate_sound`), and the section with the input's functions put back by it (`Trim.secCheckUpdate_sound`).
-/

namespace Fe.Sonatina.Stage3.Place.CleanupCut

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The intermediate function (untrusted) -/

/-- `b` cut after its first call to a function `nr` names and ended in `unreachable`, or `b`. -/
def cutBlock (nr : String → Bool) (b : HBlock) : HBlock :=
  match b.body.findIdx? fun s => (Cfg.calleeOf s).any nr with
  | some k => { b with body := b.body.take (k + 1), term := .base .unreachable }
  | none => b

/-- `f` with every block cut after its first call to a function `nr` names. -/
def cutAll (nr : String → Bool) (f : HFunc) : HFunc := { f with blocks := f.blocks.map (cutBlock nr) }

/-- The function the pair is checked through: the output when the step left the function as it was, else the input cut. -/
def mid (nr : String → Bool) (f f' : HFunc) : HFunc := if f' = f then f' else cutAll nr f

theorem mid_name (nr : String → Bool) {f f' : HFunc} (h : f'.name = f.name) : (mid nr f f').name = f.name := by
  unfold mid
  split
  · exact h
  · rfl

/-! ## The check -/

/-- `f'` is `f`, or `f` cut (`Trim`) and then cleaned up (`CleanupX`). -/
def checkPair (nr : String → Bool) (S' : HSection) (f f' : HFunc) : Bool :=
  decide (f' = f) || (checkTrimH nr f (cutAll nr f) && CleanupX.checkFunc S' (cutAll nr f) f')

/-- The functions of `pre` have distinct names, and each is checked against the function of its name in `S'`, the functions that
    never return being those of the section before the step. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  decide (pre.map (·.name)).Nodup &&
    pre.all fun f => match S'.module.func? f.name with
      | none => false
      | some f' => checkPair (neverReturns (S'.update pre).module) S' f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' := by
  unfold secCheckUpdate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hnd, hall⟩ := h
  set nr := neverReturns (S'.update pre).module with hnr
  have hinfo : ∀ f ∈ pre, ∃ f', S'.module.func? f.name = some f' ∧
      (f' = f ∨ (checkTrimH nr f (cutAll nr f) = true ∧ CleanupX.checkFunc S' (cutAll nr f) f' = true)) := by
    intro f hfm
    have := hall f hfm
    cases hfn : S'.module.func? f.name with
    | none => rw [hfn] at this; simp at this
    | some f' =>
      rw [hfn] at this
      simp only [checkPair, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at this
      exact ⟨f', rfl, this⟩
  let hf : HFunc → HFunc := fun f => match S'.module.func? f.name with
    | some f' => mid nr f f'
    | none => f
  let mids := pre.map hf
  have hfval : ∀ f ∈ pre, ∀ f', S'.module.func? f.name = some f' → hf f = mid nr f f' := by
    intro f _ f' hfn
    simp [hf, hfn]
  have hfname : ∀ f ∈ pre, (hf f).name = f.name := by
    intro f hfm
    obtain ⟨f', hfn, -⟩ := hinfo f hfm
    rw [hfval f hfm f' hfn]
    exact mid_name nr (by simpa using List.find?_some hfn)
  have hmnd : (mids.map (·.name)).Nodup := by
    have : mids.map (·.name) = pre.map (·.name) := by
      simp only [mids, List.map_map]
      exact List.map_congr_left (fun f hfm => hfname f hfm)
    rw [this]
    exact hnd
  have hmfind : ∀ f ∈ pre, mids.find? (·.name == f.name) = some (hf f) := by
    intro f hfm
    have := MemLegTunnel.find?_name_nodup hmnd (List.mem_map_of_mem (f := hf) hfm)
    rwa [hfname f hfm] at this
  have hmn : ∀ g ∈ mids, ∃ f ∈ pre, f.name = g.name := fun g hg => by
    obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hg
    exact ⟨f, hfm, (hfname f hfm).symm⟩
  -- the cleanup: the section with the cut functions is refined by `S'`
  have hSA : H.SecRefines (S'.update mids) S' := by
    refine CleanupX.secCheckUpdate_sound ?_
    simp only [CleanupX.secCheckUpdate, PairStep.secCheckUpdateWith, List.all_eq_true]
    intro g hgm
    obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hgm
    obtain ⟨f', hfn, hcase⟩ := hinfo f hfm
    rw [hfname f hfm, hfn, hfval f hfm f' hfn]
    show (decide (f' = mid nr f f') || CleanupX.checkFunc S' (mid nr f f') f') = true
    unfold mid
    split
    · simp
    · next hne =>
      rcases hcase with heq | ⟨-, hc⟩
      · exact absurd heq hne
      · simp [hc]
  -- the cut: the section with the input's functions put back is refined by the one with the cut functions
  have hSB : H.SecRefines ((S'.update mids).update pre) (S'.update mids) := by
    refine Trim.secCheckUpdate_sound ?_
    unfold Trim.secCheckUpdate
    rw [MemLegTunnel.update_update hmn, ← hnr]
    simp only [List.all_eq_true]
    intro f hfm
    obtain ⟨f', hfn, hcase⟩ := hinfo f hfm
    have hfn' : f'.name = f.name := by simpa using List.find?_some hfn
    have hfunc : (S'.update mids).module.func? f.name = some (mid nr f f') := by
      change (S'.module.update mids).func? f.name = _
      rw [HModule.update_func?, hfn]
      simp only [Option.map_some]
      rw [hfn', hmfind f hfm, hfval f hfm f' hfn]
      rfl
    rw [hfunc]
    show (decide (mid nr f f' = f) || checkTrimH nr f (mid nr f f')) = true
    unfold mid
    split
    · next heq => subst heq; simp
    · next hne =>
      rcases hcase with heq | ⟨ht, -⟩
      · exact absurd heq hne
      · simp [ht]
  rw [← MemLegTunnel.update_update hmn]
  exact hSB.trans hSA

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why `checkPair` refuses the pair: the cut, or the cleanup after it with `CleanupX`'s reason. -/
def whyPair (nr : String → Bool) (S' : HSection) (f f' : HFunc) : Option String :=
  if decide (f' = f) then none
  else if !checkTrimH nr f (cutAll nr f) then some "the input cut after its calls that never return is not a cut `Trim` accepts"
  else (CleanupX.whyFunc S' (cutAll nr f) f').map ("after the cut, " ++ ·)

/-- Why `secCheckUpdate S' pre` fails. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  if !decide (pre.map (·.name)).Nodup then some "two functions of the step have one name"
  else pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the step"
    | some f' => (whyPair (neverReturns (S'.update pre).module) S' f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map ("init", ·)) <|> ((whySec h'.runtime runtime).map ("runtime", ·))

end Fe.Sonatina.Stage3.Place.CleanupCut
