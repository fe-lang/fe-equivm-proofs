import Fe.Sonatina.Stage3.Steps.CleanupXCheck
import Fe.Sonatina.Stage3.Steps.TrivPhi
import Fe.Sonatina.Stage3.Steps.Merge
import Fe.Sonatina.Stage3.Steps.MapFuncPre
import Fe.Sonatina.Cfg.AdceNorm

/-!
# The block cleanup of the module optimizer: `CleanupX` (`s4/passes/DESIGN-EXT-CONTROL.md` §4.1, tip C4)

`CfgCleanup` (`optim/cfg_cleanup.rs`) does more in one step than `Merge` (the merging and removal of blocks, `Cfg/MergeCheck.lean`) or
`TrivPhi` (trivial phis in place) accepts alone: it forwards blocks whose phis nothing uses (CC1d), substitutes trivial phis while it
merges (CC2), and makes a branch whose targets reach one block a `jump` (CC3).  `checkFunc S f f'` is four landed hops through
functions it infers from the pair (untrusted; each hop is checked by its own proved checker):

* **hop A** (`AliasGen.enterSim`, as `TrivPhi`): each phi `f'` lacks whose operands are one operand is aliased to it (`TrivPhi.infer`;
  `AliasGen.atEnterB` checks each entry at its block's entry): `f₁ = ImmFold.mapFunc L f` (`aliased`);
* **hop B** (`AdceH`): `f₂` is `f₁` without the phis and statements whose results `f'` does not name and that no item left names
  (`dropDead`, a fixpoint): the aliased phis, the dead phis of the forwarding blocks `f'` lacks, and any other dead phi or statement;
  `AdceH` checks each is removable and named nowhere in `f₂`;
* **hop C** (`Collapse`): `f₃` is `f₂` with each `br`/`br_table` whose targets reach one block through empty blocks made a `jump` to
  it (`collapseAll?`, where `Collapse.termOk` accepts it and the block of `f'` it ends up in does not keep the branch);
* **hop D** (`Merge`): `f'` is `f₃` with blocks merged into their single predecessors and forwarding blocks removed.

Hops A and B are skipped when they change nothing (`f₂ = f`), hop A alone when there is no trivial phi (`f₁ = f`; `AdceH` checks
`hPre` of its input itself), hop C when no branch collapses (`f₃ = f₂`), so a pair `Merge` accepts is accepted without `hPre`; a pair
`TrivPhi` accepts is hops A and B with `f₂ = f'`.  The relation is `Rel.eqSub` (`FuncSim.trans_eqWith`).
-/

namespace Fe.Sonatina.Stage3.Place.CleanupX

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)

/-! ## Soundness -/

theorem hopsAB_sound {S : HSection} {f f₂ : HFunc} {L : List (Nat × Operand)} (h : hopsAB S f f₂ L = true) (I : ExecutionEnv) :
    FuncSim (HLang S.ctx I) (Rel.eqSub (HLang S.ctx I)) f₂ f := by
  unfold hopsAB at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact FuncSim.refl (fundH S.ctx I) f₂
  cases L with
  | nil =>
    dsimp only at h
    exact AdceH.checkFunc_sound h S.ctx I rfl rfl
  | cons p L =>
    simp only [DomScope.hPreWith_of, DomScope.defs_of, DomScope.dom_of, ImmFold.mapFuncM_eq,
      Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hL, hA⟩, hP⟩ := h
    have hEnt : ∀ v o, (p :: L).lookup v = some o → ∃ ba, AliasGen.AtEnter f (p :: L) ba v o :=
      fun v o hl => AliasGen.atEnter_of_BM hP (hL (v, o) (Steps.mem_of_lookup hl))
    have hP' := MapFuncPre.hPreWith_mapFunc hP (AliasGen.LocatedMixW.covered hP fun v o hl =>
      .inr (hEnt v o hl))
    exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
      (E₃ := Rel.subEnv (HLang S.ctx I)) (AdceH.checkFuncNoPre_sound hP' hA S.ctx I rfl rfl)
      (AliasGen.enterSim hP hEnt)

theorem collapse_sound {f₂ : HFunc} {c₃ : Option HFunc} (h : c₃.all (Collapse.checkFunc f₂) = true) (c : H.Ctx)
    (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (c₃.getD f₂) f₂ := by
  cases c₃ with
  | none => exact FuncSim.refl (fundH c I) f₂
  | some f₃ =>
    dsimp only [Option.all, Option.getD] at h ⊢
    exact FuncSim.trans_eqWith (E₁ := Eq) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (Collapse.collapse_funcSim h c I) (FuncSim.refl (fundH c I) f₂)

/-- An accepted pair is a refinement: `f'` refines `f` at `Rel.eqSub`, in the context of the section. -/
theorem checkFunc_sound {S : HSection} {f f' : HFunc} (h : checkFunc S f f' = true) (I : ExecutionEnv) :
    FuncSim (HLang S.ctx I) (Rel.eqSub (HLang S.ctx I)) f' f := by
  dsimp only [checkFunc] at h
  rw [hopsABWith_eq] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hCD, hAB⟩ := h
  rcases hCD with ⟨hD, hC⟩ | hDom
  · exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
      (E₃ := Rel.subEnv (HLang S.ctx I)) (mergeH_funcSim hD S.ctx I)
      (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
        (E₃ := Rel.subEnv (HLang S.ctx I)) (collapse_sound hC S.ctx I) (hopsAB_sound hAB I))
  · cases hc : collapseAllDom? (dropDead (aliased (TrivPhi.infer f f') f) f') f' with
    | none => rw [hc] at hDom; cases hDom
    | some f₃ =>
      rw [hc] at hDom
      simp only [Bool.and_eq_true] at hDom
      obtain ⟨hD, hC⟩ := hDom
      exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
        (E₃ := Rel.subEnv (HLang S.ctx I)) (mergeH_funcSim hD S.ctx I)
        (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
          (E₃ := Rel.subEnv (HLang S.ctx I))
          (FuncSim.trans_eqWith (E₁ := Eq) (E₂ := Rel.subEnv (HLang S.ctx I))
            (E₃ := Rel.subEnv (HLang S.ctx I)) (Collapse.collapseDom_funcSim hC S.ctx I)
            (FuncSim.refl (fundH S.ctx I) _))
          (hopsAB_sound hAB I))

/-- Soundness of `checkWitness`. -/
theorem checkWitness_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' f₂ f₃ : HFunc} {L : List (Nat × Operand)}
    (h : checkWitness structs globals f f' L f₂ f₃ = true) (S : HSection) (I : ExecutionEnv)
    (hs : S.module.structs = structs) (hg : S.module.globals = globals) :
    FuncSim (HLang S.ctx I) (Rel.eqSub (HLang S.ctx I)) f' f := by
  unfold checkWitness at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hD, hC⟩, hAB⟩ := h
  have hAB' : hopsAB S f f₂ L = true := by
    unfold hopsAB at hAB ⊢
    rw [hs, hg]
    exact hAB
  have hCsim : FuncSim (HLang S.ctx I) (Rel.eqSub (HLang S.ctx I)) f₃ f₂ := by
    rcases hC with (rfl | hC) | hC
    · exact FuncSim.refl (fundH S.ctx I) f₃
    · exact FuncSim.trans_eqWith (E₁ := Eq) (E₂ := Rel.subEnv (HLang S.ctx I))
        (E₃ := Rel.subEnv (HLang S.ctx I)) (Collapse.collapse_funcSim hC S.ctx I) (FuncSim.refl (fundH S.ctx I) f₂)
    · exact FuncSim.trans_eqWith (E₁ := Eq) (E₂ := Rel.subEnv (HLang S.ctx I))
        (E₃ := Rel.subEnv (HLang S.ctx I)) (Collapse.collapseDom_funcSim hC S.ctx I) (FuncSim.refl (fundH S.ctx I) f₂)
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
    (E₃ := Rel.subEnv (HLang S.ctx I)) (mergeH_funcSim hD S.ctx I)
    (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
      (E₃ := Rel.subEnv (HLang S.ctx I)) hCsim (hopsAB_sound hAB' I))

/-- Soundness of `hopsABWithDom` for any supplied dominator tree `T`. -/
theorem hopsABWithDom_sound {S : HSection} {T : Steps.DomTree} {f f₂ : HFunc} {L : List (Nat × Operand)}
    (h : hopsABWithDom S T f f₂ L = true) (I : ExecutionEnv) :
    FuncSim (HLang S.ctx I) (Rel.eqSub (HLang S.ctx I)) f₂ f := by
  unfold hopsABWithDom at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact FuncSim.refl (fundH S.ctx I) f₂
  cases L with
  | nil =>
    dsimp only at h
    exact AdceH.checkFuncWithDom_sound h S.ctx I rfl rfl
  | cons p L =>
    simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hL, hA⟩, hP⟩ := h
    have hEnt : ∀ v o, (p :: L).lookup v = some o → ∃ ba, AliasGen.AtEnterW f T (p :: L) ba v o :=
      fun v o hl => AliasGen.atEnter_of_BMW hP (hL (v, o) (Steps.mem_of_lookup hl))
    have hP' := MapFuncPre.hPreWith_mapFunc hP (AliasGen.LocatedMixW.covered hP fun v o hl => .inr (hEnt v o hl))
    exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
      (E₃ := Rel.subEnv (HLang S.ctx I)) (AdceH.checkFuncNoPre_sound hP' hA S.ctx I rfl rfl)
      (AliasGen.enterSimW hP hEnt)

/-- Soundness of `checkWitnessWithDom`. -/
theorem checkWitnessWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {T : Steps.DomTree} {f f' f₂ f₃ : HFunc} {L : List (Nat × Operand)}
    (h : checkWitnessWithDom structs globals T f f' L f₂ f₃ = true) (S : HSection) (I : ExecutionEnv)
    (hs : S.module.structs = structs) (hg : S.module.globals = globals) :
    FuncSim (HLang S.ctx I) (Rel.eqSub (HLang S.ctx I)) f' f := by
  unfold checkWitnessWithDom at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hD, hC⟩, hAB⟩ := h
  have hAB' : hopsABWithDom S T f f₂ L = true := by
    unfold hopsABWithDom at hAB ⊢
    rw [hs, hg]
    exact hAB
  have hCsim : FuncSim (HLang S.ctx I) (Rel.eqSub (HLang S.ctx I)) f₃ f₂ := by
    rcases hC with (rfl | hC) | hC
    · exact FuncSim.refl (fundH S.ctx I) f₃
    · exact FuncSim.trans_eqWith (E₁ := Eq) (E₂ := Rel.subEnv (HLang S.ctx I))
        (E₃ := Rel.subEnv (HLang S.ctx I)) (Collapse.collapse_funcSim hC S.ctx I) (FuncSim.refl (fundH S.ctx I) f₂)
    · exact FuncSim.trans_eqWith (E₁ := Eq) (E₂ := Rel.subEnv (HLang S.ctx I))
        (E₃ := Rel.subEnv (HLang S.ctx I)) (Collapse.collapseDomWith_funcSim hC S.ctx I) (FuncSim.refl (fundH S.ctx I) f₂)
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
    (E₃ := Rel.subEnv (HLang S.ctx I)) (mergeH_funcSim hD S.ctx I)
    (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
      (E₃ := Rel.subEnv (HLang S.ctx I)) hCsim (hopsABWithDom_sound hAB' I))

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its cleanup (`checkFunc`). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool := PairStep.secCheckUpdateWith checkFunc S' pre

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool := PairStep.checkUpdateWith checkFunc h' init runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' :=
  PairStep.secCheckUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ hc I => checkFunc_sound hc I) h

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' :=
  PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ _ hc I => checkFunc_sound hc I) he

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why `checkFunc` refuses the pair: the first conjunct of `checkFunc` that refuses, with its checker's reason. -/
def whyFunc (S : HSection) (f f' : HFunc) : Option String :=
  let L := TrivPhi.infer f f'
  let f₁ := aliased L f
  let f₂ := dropDead f₁ f'
  let c := collapseAll? f₂ f'
  let f₃ := c.getD f₂
  let cDomOk := match collapseAllDom? f₂ f' with
    | some f₃d => checkMergeH f₃d f' && Collapse.checkFuncDom f₂ f₃d
    | none => false
  let skipAB := decide (f₂ = f)
  if !cDomOk && !checkMergeH f₃ f' then
    some s!"hop D: {((Merge.whyFunc f₃ f').map fun (c, d) => s!"{c} ({d})").getD ""}"
  else if !cDomOk && !c.all (Collapse.checkFunc f₂) then
    some s!"hop C: {(Collapse.whyFunc f₂ f₃).getD ""}"
  else if !skipAB && !L.isEmpty && (let Sc := DomScope.of f; !L.all (fun p => AliasGen.atEnterB f Sc.defs Sc.dom L p.1 p.2)) then
    some "hop A: a trivial phi is not aliased to an operand located at its block's entry"
  else if !skipAB && !AdceH.checkFunc S.module.structs S.module.globals f₁ f₂ then
    some s!"hop B: {(AdceH.whyFunc S.module.structs S.module.globals f₁ f₂).getD ""}"
  else if !skipAB && !L.isEmpty && !hPre f then
    some s!"hop A: the input fails hPre: {((hWhy f).map fun (r, w) => s!"{r} ({w})").getD ""}"
  else none

/-- Why `secCheckUpdate S' pre` fails: the first function of `pre` that `S'` lacks or whose pair `whyFunc` refuses. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the step"
    | some f' => if decide (f' = f) then none else (whyFunc S' f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map ("init", ·)) <|> ((whySec h'.runtime runtime).map ("runtime", ·))

end Fe.Sonatina.Stage3.Place.CleanupX
