import Fe.Sonatina.Cfg.MergeH
import Fe.Sonatina.Stage3.Place.Globals

/-!
# A step from a checker of function pairs (`s3/merge`)

`Tunnel.lean`'s, `MemLeg`'s and `AdceHUpdate.lean`'s step shape for any function-pair checker `chk` that
is sound for `FuncSim` at a relation by equality (`Rel.eqWith`, whatever its environments): the functions
a pass lists, each as it was before the pass, against the function of its name in the object after it.

- `secCheckUpdateWith chk S' pre`: each function of `pre` is the function of its name in `S'` (an empty
  pair) or `chk S' f f'` accepts the pair (the checker may read the section, as `AdceH`'s reads its struct
  types).  `checkUpdateWith chk h' init runtime`: both sections.
- `checkUpdateWith_sound`: `h'` with those functions put back is refined by `h'`; the same soundness
  for composed checkers (`Cfg.checkVia`) too, since the hypothesis is the `FuncSim` of an accepted pair.
- `checkUpdateWith_globalsRead`: putting functions back keeps what `GlobalsRead` reads.
-/

namespace Fe.Sonatina.Stage3.Place.PairStep

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Each function of `pre` is the function of its name in `S'`, or `chk` accepts the pair. -/
def secCheckUpdateWith (chk : HSection → HFunc → HFunc → Bool) (S' : HSection) (pre : List HFunc) :
    Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || chk S' f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdateWith (chk : HSection → HFunc → HFunc → Bool) (h' : H.Object) (init runtime : List HFunc) :
    Bool :=
  secCheckUpdateWith chk h'.init init && secCheckUpdateWith chk h'.runtime runtime

/-- A pair-checker that is sound at the relation by equality of `E`, in the context of the section it
    checks, gives a step. -/
theorem secCheckUpdateWith_sound
    {E : ∀ (c : H.Ctx) (I : Ethereum.ExecutionEnv), (HLang c I).Env → (HLang c I).Env → Prop}
    (hF : ∀ c I, (Rel.eqWith (HLang c I) (E c I)).Fund)
    {chk : HSection → HFunc → HFunc → Bool} {S' : HSection} {pre : List HFunc}
    (hchk : ∀ f f', chk S' f f' = true → ∀ I,
      FuncSim (HLang S'.ctx I) (Rel.eqWith (HLang S'.ctx I) (E S'.ctx I)) f' f)
    (h : secCheckUpdateWith chk S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eqWith (HLang (S'.update pre).ctx I)
      (E (S'.update pre).ctx I)) (fun _ _ => ()) (fun _ _ => rfl) (fun _ out out₀ hh => ?_)
    rfl rfl rfl rfl fun g f' hg => ?_
  · obtain rfl : out = out₀ := hh
    exact OutRefines.refl out
  have hname : f'.name = g := by simpa using List.find?_some hg
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (hF _ I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (hF _ I) f' _
    · exact hchk f f' hc I _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when the checker accepts them. -/
theorem checkUpdateWith_sound
    {E : ∀ (c : H.Ctx) (I : Ethereum.ExecutionEnv), (HLang c I).Env → (HLang c I).Env → Prop}
    (hF : ∀ c I, (Rel.eqWith (HLang c I) (E c I)).Fund)
    {chk : HSection → HFunc → HFunc → Bool} {h' : H.Object} {init runtime : List HFunc}
    (hchk : ∀ (S' : HSection) f f', chk S' f f' = true → ∀ I,
      FuncSim (HLang S'.ctx I) (Rel.eqWith (HLang S'.ctx I) (E S'.ctx I)) f' f)
    (he : checkUpdateWith chk h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdateWith, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdateWith_sound hF (fun f f' hc => hchk _ f f' hc) he.1)
    (secCheckUpdateWith_sound hF (fun f f' hc => hchk _ f f' hc) he.2)

/-- The code reads each global of `h'`'s sections at its symbol, so it does those of `h'` with the
    functions put back: putting functions back keeps the globals, struct types and symbols. -/
theorem checkUpdateWith_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

end Fe.Sonatina.Stage3.Place.PairStep
