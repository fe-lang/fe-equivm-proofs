import Fe.Sonatina.Stage3.Steps.Lsr
import Fe.Sonatina.Cfg.PreheaderSplit

/-!
# `loop_strength_reduce` with created preheaders (`s3/loops`, tier 2)

`Lsr.checkFunc` checks a `loop_strength_reduce` step whose loops each have a preheader in the input.  When a loop has none, the pass
first creates one (as `licm` does, `LicmP`): a new block `P` in front of the header `H`, with a phi `ψ` for each header phi that has an
entry from outside the loop, to which the header's outside predecessors are retargeted, and the header's phis take `P`'s in place of the
outside entries; then it adds the recurrences exactly as for an existing preheader, with the init chain (`ptr_to_int base`, `mul ψ K`,
`add`) in the body of `P`.  `LsrP.checkFunc structs fams f f'` accepts such steps too, in two hops, the output refining the input at each:

1. `fP := preheaders f f'`: `f'` with the statements of `f` in every block `f` has (no new statements) and its phis restricted to those
   `f` names (the new phis `p` of the recurrences are additions of the second hop), and nothing in the new blocks.  So `fP` is `f` with
   the control flow of `f'`: `PreheaderSplit.preheaderOk f fP` says the new blocks are preheaders created in front of blocks of `f`, and
   `fP` refines `f` (`PreheaderSplit.preheaderSplit_sim`);
2. `Lsr.checkFunc structs fams fP f'`: `f'` is `fP` with the new phis and statements added (the new blocks' bodies included) and the old
   addresses replaced, as before; `f'` refines `fP` (`Lsr.checkFunc_sound`).  The iv's entry from a created preheader is the preheader's
   phi `ψ`, a variable of the integer variables (`LsrAlias.Fam.init`); the init chain is read with `ψ` as its induction variable.

When `f'` has no new block and `f` and `f'` have the same control flow, `preheaders f f'` has the blocks of `f` and the check is `Lsr`'s.

Wiring it in: `Group.lsrAs` is `.ofUpdateFacts kind LsrP.checkUpdate … LsrP.whyUpdate` (`Lsr` replaced by `LsrP`).
-/

namespace Fe.Sonatina.Stage3.Place.LsrP

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.LsrAlias (Fam)

/-- `f'` with the statements of `f` in each block `f` has (and the phis of `f'` that `f` names), and none in the others: `f` with the
    control flow of `f'`. -/
def preheaders (f f' : HFunc) : HFunc :=
  let B := Steps.NatMap.ofListBy (·.id) f.blocks
  let ids := f.ids
  { f' with blocks := f'.blocks.map fun b' => match B.find? b'.id with
      | some b => { b' with phis := b'.phis.filter (ids.contains ·.dst), body := b.body }
      | none => { b' with body := [] } }

/-- The recurrences of a function step: the recorded ones that `Lsr.famOf` reads off `Lsr`'s intermediate function of the pair
    `preheaders f f'`, `f'`. -/
def famsFor (F : List OptFacts.FuncFacts) (f f' : HFunc) : List Fam := Lsr.famsFor F (preheaders f f') f'

/-- The check of a pair: `f` is in strict SSA form, `f'`'s new blocks are preheaders created in front of blocks of `f`, and `f'` is an
    `Lsr` step of `fP`, the pair with its statements put back. -/
def checkFunc (structs : List (String × List Ty)) (fams : List Fam) (f f' : HFunc) : Bool :=
  hPre f && PreheaderSplit.preheaderOk f (preheaders f f') && Lsr.checkFunc structs fams (preheaders f f') f'

/-- A pair `checkFunc` accepts is a refinement: `f'` refines `fP`, which refines `f`. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {fams : List Fam} {f f' : HFunc}
    (h : checkFunc structs fams f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  simp only [checkFunc, Bool.and_eq_true] at h
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
    (E₃ := Rel.subEnv (HLang c I)) (Lsr.checkFunc_sound h.2 c I hc) (PreheaderSplit.preheaderSplit_sim h.1.2)

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts, with the recurrences the
    compiler recorded for it in `F`. -/
def secCheckUpdate (S' : HSection) (F : List OptFacts.FuncFacts) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs (famsFor F f f') f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (h' : H.Object) (F : OptFacts.SubFacts) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init F.init init && secCheckUpdate h'.runtime F.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {F : List OptFacts.FuncFacts} {pre : List HFunc}
    (h : secCheckUpdate S' F pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eqSub (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl)
    (fun I out out₀ hh => by
      have : out = out₀ := hh
      subst this
      exact H.OutRefines.refl _) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundH (S'.update pre).ctx I) f' _⟩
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
      exact FuncSim.refl (fundH (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them.  Unconditional: no fact about the calldata or the code, and the facts `F` are claims the check proves. -/
theorem checkUpdate_sound {h' : H.Object} {F : OptFacts.SubFacts} {init runtime : List HFunc}
    (he : checkUpdate h' F init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused

For the tests and the corpus counts; nothing is proved about it (the tests check that it agrees with the check). -/

/-- Why `checkFunc structs fams f f'` refuses the pair, as a short reason. -/
def whyFunc (structs : List (String × List Ty)) (fams : List Fam) (f f' : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else if !PreheaderSplit.preheaderOk f (preheaders f f') then
    some "the control flow of the output is not the input's with preheaders created in front of its blocks"
  else Lsr.whyFunc structs fams (preheaders f f') f'

/-- Why `secCheckUpdate S' F pre` fails: the first function of `pre` that `S'` lacks, or whose pair `whyFunc` refuses. -/
def whySec (S' : HSection) (F : List OptFacts.FuncFacts) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else (whyFunc S'.module.structs (famsFor F f f') f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate h' F init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (F : OptFacts.SubFacts) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init F.init init).map fun d => ("init", d)) <|> ((whySec h'.runtime F.runtime runtime).map fun d => ("runtime", d))

end Fe.Sonatina.Stage3.Place.LsrP
