import Fe.Sonatina.Stage3.Steps.Licm
import Fe.Sonatina.Cfg.PreheaderSplit

/-!
# `licm` with created preheaders (`s3/licm`)

`Licm.checkFunc` checks a `licm` step whose loops each have a preheader in the input.  When a loop has none, the pass first creates
one: a new block `P` in front of the header `H`, with a phi for each header phi that has an entry from outside the loop, to which the
header's outside predecessors are retargeted, and the header's phis take `P`'s in place of the outside entries; then it moves the
statements into the end of `P` exactly as for an existing preheader.  `LicmP.checkFunc structs globals syms f f'` accepts such steps too,
in two hops, the output refining the input at each:

1. `fP := preheaders f f'`: `f'` with the statements of `f` in every block `f` has (the loop blocks get back what was hoisted out of
   them, and the preheaders lose what was moved into them) and nothing in the new blocks.  So `fP` is `f` with the control flow of `f'`:
   `PreheaderSplit.preheaderOk f fP` says the new blocks are preheaders created in front of blocks of `f`, and `fP` refines `f`
   (`PreheaderSplit.preheaderSplit_sim`);
2. `Licm.checkFunc structs globals syms fP f'`: the statements `f'` has moved are a hoist into the end of the blocks, the new ones
   included, as before; `f'` refines `fP` (`Licm.checkFunc_sound`).

When `f'` has no new block and `f` and `f'` have the same control flow, `fP = f` and `preheaderOk f f` holds, so the check is `Licm`'s
(`hPre f` twice).  A step that changes anything else is refused by `Licm.checkFunc` in the second hop (the output is not `fP` with the
moves), whatever it does to the control flow `preheaderOk` accepts.

Wiring it in: `Group.licmAs` is `.ofUpdate kind LicmP.checkUpdate LicmP.checkUpdate_sound LicmP.whyUpdate` (`Licm` replaced by `LicmP`).
-/

namespace Fe.Sonatina.Stage3.Place.LicmP

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- `f'` with the statements of `f` in each block `f` has, and none in the others: `f` with the control flow of `f'`. -/
def preheaders (f f' : HFunc) : HFunc :=
  let B := Steps.NatMap.ofListBy (·.id) f.blocks
  { f' with blocks := f'.blocks.map fun b' => { b' with body := ((B.find? b'.id).map (·.body)).getD [] } }

/-- The check of a pair: `f` is in strict SSA form, `f'`'s new blocks are preheaders created in front of blocks of `f`, and `f'` is a
    `licm` step of `fP`, the pair with its statements put back. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (f f' : HFunc) : Bool :=
  hPre f && PreheaderSplit.preheaderOk f (preheaders f f') && Licm.checkFunc structs globals syms (preheaders f f') f'

/-- A pair `checkFunc` accepts is a refinement: `f'` refines `fP`, which refines `f`. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {syms : List String} {f f' : HFunc}
    (h : checkFunc structs globals syms f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) (hsyms : AdceH.SymsDeclared c syms) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  simp only [checkFunc, Bool.and_eq_true] at h
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
    (E₃ := Rel.subEnv (HLang c I)) (Licm.checkFunc_sound h.2 c I hc hg hsyms)
    (PreheaderSplit.preheaderSplit_sim h.1.2)

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts, with the symbols the section
    declares (`HSection.declared`). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals S'.declared f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' := by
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
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl (AdceH.declared_symbols S') _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate` accepts
    them.  Unconditional: no fact about the calldata or the code. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused

For the tests and the corpus counts; nothing is proved about it (the tests check that it agrees with the check). -/

/-- Why `checkFunc structs globals syms f f'` refuses the pair, as a short reason. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (f f' : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else if !PreheaderSplit.preheaderOk f (preheaders f f') then
    some "the control flow of the output is not the input's with preheaders created in front of its blocks"
  else Licm.whyFunc structs globals syms (preheaders f f') f'

/-- Why `secCheckUpdate S' pre` fails: the first function of `pre` that `S'` lacks, or whose pair `whyFunc` refuses, as the function's
    name and the reason. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else (whyFunc S'.module.structs S'.module.globals S'.declared f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map fun d => ("init", d)) <|> ((whySec h'.runtime runtime).map fun d => ("runtime", d))

end Fe.Sonatina.Stage3.Place.LicmP
