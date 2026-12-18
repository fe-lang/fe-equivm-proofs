import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Stage3.Steps.GroupWitnessCheck
import Fe.Sonatina.Stage3.Steps.CastAlias
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.Slice3b

/-!
# Soundness of lightweight witness-passing `Group.Step` checks

Connects `Group.checkStepWitness` (`GroupWitnessCheck.lean`, Mathlib-free) to `ObjRefinesQ` and
provides `Group.refines_of_nonActiveEmpty`, `Early.refines_of_core_and_group`, and
`Mem.refines_of_core_and_group` so generated contracts can split every pass index of
`aggregateCleanup` and `rawMemoryCleanup` into independent light-tier modules.
-/

namespace Fe.Sonatina.Stage3.Place.Group

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

private theorem func?_update_of_not_mem {M : HModule} {fs : List HFunc} {nm : String}
    (h : ∀ g ∈ fs, g.name ≠ nm) : (M.update fs).func? nm = M.func? nm := by
  rw [HModule.update_func?]
  cases hm : M.func? nm with
  | none => rfl
  | some g₀ =>
    have hname : g₀.name = nm := by simpa using List.find?_some hm
    have hnone : fs.find? (·.name == g₀.name) = none := by
      rw [List.find?_eq_none]
      intro g hg
      have hne : g.name ≠ g₀.name := by rw [hname]; exact h g hg
      simp [hne]
    simp [hnone]

private theorem secRefinesIf_singleton_of_funcSimV {Q : ExecutionEnv → Prop} {S' : HSection}
    {f f' : HFunc} (hfn : S'.module.func? f.name = some f')
    (hsim : ∀ I, Q I → FuncSimV (S'.update [f]).ctx I f' f) :
    H.SecRefinesIf Q (S'.update [f]) S' := by
  refine secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g g' hg => ?_
  have hgname : g'.name = g := by simpa using List.find?_some hg
  have hup : (S'.update [f]).module.func? g = some (([f].find? (·.name == g)).getD g') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hgname]
  by_cases heq : f.name = g
  · subst heq
    have hff : g' = f' := Option.some.inj (hg.symm.trans hfn)
    subst hff
    simp only [List.find?_cons, beq_self_eq_true, Option.getD_some] at hup
    exact ⟨f, hup, hsim⟩
  · have hbf : (f.name == g) = false := beq_false_of_ne heq
    simp only [List.find?_cons, hbf, List.find?_nil, Option.getD_none] at hup
    exact ⟨g', hup, fun I _ => FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update [f]).ctx I) g')⟩

/-- Soundness of verifying a single function update `[f]` in section `S'` with a `FuncWitness`. -/
theorem checkFuncWitness_sound {allowCode : Bool} {Q : ExecutionEnv → Prop}
    (hcf : ∀ I, Q I → CalldataFits I) (hcode : allowCode = true → ∀ I, Q I → CodeFits I)
    {S' : HSection} {f f' : HFunc} {w : FuncWitness}
    (hfn : S'.module.func? f.name = some f')
    (hw : checkFuncWitness allowCode S'.module.structs S'.module.globals S'.declared f f' w = true) :
    H.SecRefinesQ Q (S'.update [f]) S' := by
  have hctx_s : (S'.update [f]).ctx.structs = S'.module.structs := rfl
  have hctx_g : (S'.update [f]).ctx.globals = S'.module.globals := rfl
  have hsyms : AdceH.SymsDeclared (S'.update [f]).ctx S'.declared := AdceH.declared_symbols S'
  cases w with
  | same =>
    have heq : f' = f := of_decide_eq_true hw
    subst heq
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update [f']).ctx I) f')).toQ
  | adceNorm =>
    have hsec : AdceNorm.secCheckUpdate S' [f] = true := by
      simp [AdceNorm.secCheckUpdate, hfn]; exact Or.inr hw
    exact (AdceNorm.secCheckUpdate_sound hsec).toIf.toQ
  | merge =>
    have hsec : Merge.secCheckUpdate S' [f] = true := by
      simp [Merge.secCheckUpdate, PairStep.secCheckUpdateWith, hfn]; exact Or.inr hw
    exact (Merge.secCheckUpdate_sound hsec).toIf.toQ
  | trivPhi =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (TrivPhi.checkFunc_sound hw (S'.update [f]).ctx I hctx_s hctx_g)).toQ
  | gepFold =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (GepFold.checkFunc_sound hw (S'.update [f]).ctx I hctx_s)).toQ
  | branchPrunePure =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (BranchPrune.checkFuncPure_sound hw (S'.update [f]).ctx I hctx_s hctx_g)).toQ
  | scalarCanon =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (ScalarCanon.checkFunc_sound hw (S'.update [f]).ctx I hctx_s hctx_g)).toQ
  | loadStore =>
    have hsec : LoadStore.secCheckUpdate S' [f] = true := by
      simp [LoadStore.secCheckUpdate, hfn]; exact Or.inr hw
    exact LoadStore.secCheckUpdate_sound hsec
  | castAlias =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (CastAlias.checkFunc_sound hw (S'.update [f]).ctx I hctx_s hctx_g)).toQ
  | aggAlias L =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (AggAlias.checkWitness_combined_sound hw (S'.update [f]).ctx I hctx_s hctx_g)).toQ
  | aggSplit =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (AggSplit.checkFunc_sound hw (S'.update [f]).ctx I hctx_s hctx_g)).toQ
  | aggComb =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (AggComb.checkFunc_sound hw (S'.update [f]).ctx I hctx_s hctx_g)).toQ
  | kbDemand =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      KbDemand.checkFunc_sound hw (S'.update [f]).ctx I hctx_s hctx_g).toQ
  | kbAlias code R RW L =>
    simp only [checkFuncWitness, Bool.and_eq_true] at hw
    refine (secRefinesIf_singleton_of_funcSimV hfn fun I hQ =>
      KbAlias.checkWitness_sound hw.2 (S'.update [f]).ctx I hctx_s hctx_g (hcf I hQ) fun hc => ?_).toQ
    have ha : allowCode = true := by
      cases allowCode
      · simp [hc] at hw
      · rfl
    exact hcode ha I hQ
  | sccpAlias useIntCls L =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (SccpAlias.checkWitness_sound hw (S'.update [f]).ctx I hctx_s hctx_g)).toQ
  | rangeR L R RW =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I hQ =>
      BranchPrune.checkWitnessR_sound hw (S'.update [f]).ctx I hctx_s hctx_g (hcf I hQ)).toQ
  | rangeZ L RI RW RZ =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I hQ =>
      BranchPrune.checkWitnessZ_sound hw (S'.update [f]).ctx I hctx_s hctx_g (hcf I hQ)).toQ
  | gvn L Φ =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      Gvn.checkWitnessPure_sound hw (S'.update [f]).ctx I hctx_s hctx_g hsyms).toQ
  | adceNormW doms =>
    refine (secRefinesH_of_funcSim (S := S'.update [f]) (S' := S') (R := fun I => Rel.injLeSub (S'.update [f]).ctx I)
      (fun _ _ => Inj.empty) (fun _ w => StRelH.init_le w)
      (fun I _ _ hh => Rel.injLeSub_halt (S'.update [f]).ctx I hh) rfl rfl rfl rfl fun g g' hg => ?_).toIf.toQ
    have hgname : g'.name = g := by simpa using List.find?_some hg
    have hup : (S'.update [f]).module.func? g = some (([f].find? (·.name == g)).getD g') := by
      simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hgname]
    by_cases heq : f.name = g
    · subst heq
      have hff : g' = f' := Option.some.inj (hg.symm.trans hfn)
      subst hff
      simp only [List.find?_cons, beq_self_eq_true, Option.getD_some] at hup
      exact ⟨f, hup, fun I => Cfg.AdceNorm.checkFuncWithDom_sound hw (S'.update [f]).ctx I hctx_s hctx_g _⟩
    · have hbf : (f.name == g) = false := beq_false_of_ne heq
      simp only [List.find?_cons, hbf, List.find?_nil, Option.getD_none] at hup
      exact ⟨g', hup, fun I => FuncSim.refl (fundInjLeSub (S'.update [f]).ctx I) g' _⟩
  | loadStoreW RM RS R doms3 =>
    exact LoadStore.checkWitness_sound hfn hw
  | aggAliasW dom L =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (AggAlias.checkWitnessWithDom_sound hw (S'.update [f]).ctx I hctx_s hctx_g)).toQ
  | kbAliasW code dom R RW L =>
    simp only [checkFuncWitness, Bool.and_eq_true] at hw
    refine (secRefinesIf_singleton_of_funcSimV hfn fun I hQ =>
      KbAlias.checkWitnessWithDom_sound hw.2 (S'.update [f]).ctx I hctx_s hctx_g (hcf I hQ) fun hc => ?_).toQ
    have ha : allowCode = true := by
      cases allowCode
      · simp [hc] at hw
      · rfl
    exact hcode ha I hQ
  | sccpAliasW dom useIntCls L =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (SccpAlias.checkWitnessWithDom_sound hw (S'.update [f]).ctx I hctx_s hctx_g)).toQ
  | rangeRW dom L R RW =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I hQ =>
      BranchPrune.checkWitnessRWithDom_sound hw (S'.update [f]).ctx I hctx_s hctx_g (hcf I hQ)).toQ
  | rangeZW dom L RI RW RZ =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I hQ =>
      BranchPrune.checkWitnessZWithDom_sound hw (S'.update [f]).ctx I hctx_s hctx_g (hcf I hQ)).toQ
  | gvnPrune L L2s =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      GvnPrune.checkWitnessPure_sound hw (S'.update [f]).ctx I hctx_s hctx_g).toQ
  | scalarCanonW dom =>
    exact (secRefinesIf_singleton_of_funcSimV hfn fun I _ =>
      FuncSim.ofEqSub (ScalarCanon.checkFuncWithDom_sound hw (S'.update [f]).ctx I hctx_s hctx_g)).toQ

/-- Soundness of `checkSecWitness`: updating `S'` with `pre` is a `SecRefinesQ Q` refinement. -/
theorem checkSecWitness_sound {allowCode : Bool} {Q : ExecutionEnv → Prop}
    (hcf : ∀ I, Q I → CalldataFits I) (hcode : allowCode = true → ∀ I, Q I → CodeFits I)
    {S' : HSection} : ∀ {pre : List HFunc} {ws : List FuncWitness},
    checkSecWitness allowCode S' pre ws = true → H.SecRefinesQ Q (S'.update pre) S'
  | [], [], _ => by
    rw [HSection.update_nil]
    exact (H.SecRefines.refl S').toIf.toQ
  | f :: fs, w :: ws, h => by
    simp only [checkSecWitness, Bool.and_eq_true] at h
    obtain ⟨⟨hnot, hfw⟩, hrest⟩ := h
    have hih : H.SecRefinesQ Q (S'.update fs) S' := checkSecWitness_sound hcf hcode hrest
    cases hfn : S'.module.func? f.name with
    | none => simp [hfn] at hfw
    | some f' =>
      simp only [hfn] at hfw
      have hne : ∀ g ∈ fs, g.name ≠ f.name := by
        intro g hg heq
        have hany : fs.any (·.name == f.name) = true := List.any_eq_true.mpr ⟨g, hg, by simp [heq]⟩
        simp [hany] at hnot
      have hfn' : (S'.update fs).module.func? f.name = some f' := by
        simpa [HSection.update, func?_update_of_not_mem hne] using hfn
      have h1 : H.SecRefinesQ Q ((S'.update fs).update [f]) (S'.update fs) :=
        checkFuncWitness_sound hcf hcode hfn' hfw
      rw [← HSection.update_cons] at h1
      exact h1.trans hih
  | [], _ :: _, h => by simp [checkSecWitness] at h
  | _ :: _, [], h => by simp [checkSecWitness] at h

/-- Soundness of `checkSubWitness` for a single sub-step `s` ending at `h`. -/
theorem checkSubWitness_sound (rc ic : ByteArray) {h : H.Object} {s : Sub}
    {w : List FuncWitness × List FuncWitness} (hw : checkSubWitness h s w = true) :
    ObjRefinesQ rc ic (s.changed.before h) h := by
  simp only [checkSubWitness, Bool.and_eq_true] at hw
  rw [Pre.Changed.before_eq]
  exact ObjRefinesQ.of_secs
    (checkSecWitness_sound (fun _ hI => hI.1) (fun _ _ hI => hI.2.1) hw.1)
    (checkSecWitness_sound (fun _ hI => hI.1) (fun hc => by cases hc) hw.2)

private theorem checkSubsWitnessGo_sound (rc ic : ByteArray) :
    ∀ {ss : List Sub} {h : H.Object} {ws : List (List FuncWitness × List FuncWitness)} {h₀ : H.Object},
    checkSubsWitnessGo ss h ws = some h₀ → h₀ = subsBefore ss h ∧ ObjRefinesQ rc ic (subsBefore ss h) h
  | [], h, [], h₀, heq => by
    cases heq
    exact ⟨rfl, ObjRefinesQ.refl rc ic h⟩
  | s :: ss, h, w :: ws, h₀, heq => by
    unfold checkSubsWitnessGo at heq
    cases hgo : checkSubsWitnessGo ss h ws with
    | none => simp [hgo] at heq
    | some h' =>
      simp only [hgo] at heq
      split at heq
      · rename_i hsub
        cases heq
        obtain ⟨rfl, hih⟩ := checkSubsWitnessGo_sound rc ic hgo
        exact ⟨rfl, (checkSubWitness_sound rc ic hsub).trans hih⟩
      · cases heq
  | [], _, _ :: _, _, heq => by simp [checkSubsWitnessGo] at heq
  | _ :: _, _, [], _, heq => by simp [checkSubsWitnessGo] at heq

/-- Soundness of `checkStepWitness`: an accepted `Group.Step` is an `ObjRefinesQ` refinement. -/
theorem checkStepWitness_sound (rc ic : ByteArray) {h : H.Object} {c : Step}
    {ws : List (List FuncWitness × List FuncWitness)} (hw : checkStepWitness h c ws = true) :
    ObjRefinesQ rc ic (c.apply Changed.before h) h := by
  cases c with
  | unread _ => simp [checkStepWitness] at hw
  | step c =>
    simp only [checkStepWitness, Bool.and_eq_true, Option.isSome_iff_exists] at hw
    obtain ⟨⟨ha, hd⟩, h₀, hgo⟩ := hw
    have ⟨_, href⟩ := checkSubsWitnessGo_sound rc ic hgo
    show ObjRefinesQ rc ic (c.added.before (subsBefore c.steps (c.dropped.before h))) h
    rw [Clone.Added.before_of_isEmpty ha, Prune.Dropped.before_of_isEmpty hd]
    exact href

/-- Per-index refinement predicate for combining pure, witness-checked, and heavy group steps. -/
def AllStepRefines (rc ic : ByteArray) (cs : List Step) (h : H.Object) (idxs : List Nat) : Prop :=
  ∀ i ∈ idxs, ObjRefinesQ rc ic ((stepAt cs i).apply Changed.before (stepBefore cs i h)) (stepBefore cs i h)

/-- Empty active-index refinement list. -/
theorem AllStepRefines.nil (rc ic : ByteArray) (cs : List Step) (h : H.Object) :
    AllStepRefines rc ic cs h [] := fun _ hi => by cases hi

/-- Prepend a single step's `ObjRefinesQ` proof to an `AllStepRefines` list. -/
theorem AllStepRefines.cons {rc ic : ByteArray} {cs : List Step} {h : H.Object} {i : Nat} {rest : List Nat}
    (h1 : ObjRefinesQ rc ic ((stepAt cs i).apply Changed.before (stepBefore cs i h)) (stepBefore cs i h))
    (h2 : AllStepRefines rc ic cs h rest) :
    AllStepRefines rc ic cs h (i :: rest) := fun j hj => by
  rcases List.mem_cons.mp hj with rfl | hmem
  · exact h1
  · exact h2 j hmem

/-- Derive a single step's `ObjRefinesQ` proof from a single-index `checkIndices pureAggregateCheckAt`. -/
theorem stepRefines_of_pureAggregate (rc ic : ByteArray) {cs : List Step} {h : H.Object} {i : Nat}
    (hi : i < aggregatePasses.length)
    (hp : checkIndices pureAggregateCheckAt [i] cs h = true) :
    ObjRefinesQ rc ic ((stepAt cs i).apply Changed.before (stepBefore cs i h)) (stepBefore cs i h) := by
  simp only [checkIndices, List.all_cons, List.all_nil, Bool.and_true] at hp
  exact (aggregatePasses[i]'hi).soundIf rc ic (pureAggregateCheckAt_sound i hi _ _ hp)

/-- Derive a single step's `ObjRefinesQ` proof from a single-index `checkIndices pureRawCheckAt`. -/
theorem stepRefines_of_pureRaw (rc ic : ByteArray) {cs : List Step} {h : H.Object} {i : Nat}
    (hi : i < rawPasses.length)
    (hp : checkIndices pureRawCheckAt [i] cs h = true) :
    ObjRefinesQ rc ic ((stepAt cs i).apply Changed.before (stepBefore cs i h)) (stepBefore cs i h) := by
  simp only [checkIndices, List.all_cons, List.all_nil, Bool.and_true] at hp
  exact (rawPasses[i]'hi).soundIf rc ic (pureRawCheckAt_sound i hi _ _ hp)

theorem stepRefines_of_pureRawV17 (rc ic : ByteArray) {cs : List Step} {h : H.Object} {i : Nat}
    (hi : i < rawPassesV17.length)
    (hp : checkIndices pureRawCheckAtV17 [i] cs h = true) :
    ObjRefinesQ rc ic ((stepAt cs i).apply Changed.before (stepBefore cs i h)) (stepBefore cs i h) := by
  simp only [checkIndices, List.all_cons, List.all_nil, Bool.and_true] at hp
  exact (rawPassesV17[i]'hi).soundIf rc ic (pureRawCheckAtV17_sound i hi _ _ hp)

/-- Derive a single step's `ObjRefinesQ` proof from a single-index `checkPassIndices`. -/
theorem stepRefines_of_heavy (rc ic : ByteArray) {pcs : List PassCheck} {cs : List Step} {h : H.Object} {i : Nat}
    (hp : checkPassIndices pcs [i] cs h = true) :
    ObjRefinesQ rc ic ((stepAt cs i).apply Changed.before (stepBefore cs i h)) (stepBefore cs i h) := by
  simp only [checkPassIndices, List.all_cons, List.all_nil, Bool.and_true] at hp
  cases hpc : pcs[i]? with
  | none => simp [hpc] at hp
  | some pc =>
    simp only [hpc] at hp
    exact pc.soundIf rc ic hp

private theorem refines_drop_aux (rc ic : ByteArray) (cs : List Step) (h : H.Object) (active : List Nat)
    (hnon : nonActiveEmpty active cs = true) (href : AllStepRefines rc ic cs h active) :
    ∀ k, k ≤ cs.length → ObjRefinesQ rc ic (before (cs.drop k) h) h := by
  intro k
  induction k' : cs.length - k generalizing k with
  | zero =>
    intro hle
    have hk : cs.drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [hk]
    exact ObjRefinesQ.refl rc ic h
  | succ m ih =>
    intro hle
    have hlt : k < cs.length := by omega
    have hdrop : cs.drop k = (cs[k]'hlt) :: cs.drop (k + 1) := List.drop_eq_getElem_cons hlt
    rw [hdrop]
    have hrest : ObjRefinesQ rc ic (before (cs.drop (k + 1)) h) h := ih (k + 1) (by omega) (by omega)
    have hmem_zip : (cs[k]'hlt, k) ∈ cs.zipIdx := by
      exact List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hlt])
    have hna := List.all_eq_true.mp hnon (cs[k]'hlt, k) hmem_zip
    simp only [Bool.or_eq_true] at hna
    have hstepAt : stepAt cs k = cs[k]'hlt := by
      simp [stepAt, List.getD_eq_getElem?_getD, hlt]
    have hstepBefore : stepBefore cs k h = before (cs.drop (k + 1)) h := rfl
    rcases hna with hact | hemp
    · have hk_mem : k ∈ active := List.contains_iff_mem.mp hact
      have h1 := href k hk_mem
      rw [hstepAt, hstepBefore] at h1
      exact h1.trans hrest
    · cases hc : cs[k]'hlt with
      | unread _ => simp [hc, emptyStep] at hemp
      | step c =>
        simp only [hc, emptyStep] at hemp
        simp only [before, Early.Head.Slot.apply, Changed.before_of_isEmpty hemp]
        exact hrest

/-- Full group refinement `ObjRefinesQ rc ic (before cs h) h` from `nonActiveEmpty` and per-index
    `AllStepRefines` proofs for every active index. -/
theorem refines_of_nonActiveEmpty {rc ic : ByteArray} {cs : List Step} {h : H.Object} {active : List Nat}
    (hnon : nonActiveEmpty active cs = true)
    (href : AllStepRefines rc ic cs h active) :
    ObjRefinesQ rc ic (before cs h) h := by
  simpa using refines_drop_aux rc ic cs h active hnon href 0 (Nat.zero_le _)

end Fe.Sonatina.Stage3.Place.Group

namespace Fe.Sonatina.Stage3.Place.Early

open Fe.Sonatina Fe.Sonatina.H

/-- Refinement of `Early.Rec.before` from `Early.checkCore` and an explicit `ObjRefinesQ` proof for
    `aggregateCleanup` (supporting mixed pure + witness-checked + heavy passes). -/
theorem refines_of_core_and_group (rc ic : ByteArray) {e : Rec} {h₀ : H.Object}
    (hc : checkCore e h₀ = true)
    (hg : ObjRefinesQ rc ic (Group.before e.aggregateCleanup (e.postValidatePrune.before h₀))
      (e.postValidatePrune.before h₀)) :
    ObjRefinesQ rc ic (e.before h₀) h₀ := by
  simp only [checkCore, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₅⟩ := hc
  exact (checkRounds_sound h₁).toQ.trans ((checkCfgCleanup_sound h₂).toQ.trans
    ((checkPostCfgCleanup_sound h₃).toQ.trans (hg.trans (checkPrune_sound h₅).toQ)))

end Fe.Sonatina.Stage3.Place.Early

namespace Fe.Sonatina.Stage3.Place.Mem

open Fe.Sonatina Fe.Sonatina.H

/-- Refinement of `Mem.Rec.before` from `Mem.checkCore` and an explicit `ObjRefinesQ` proof for
    `rawMemoryCleanup` (supporting mixed pure + witness-checked + heavy passes). -/
theorem refines_of_core_and_group (rc ic : ByteArray) {m : Rec} {h₀ : H.Object}
    (hc : checkCore m h₀ = true)
    (hg : ObjRefinesQ rc ic (Group.before m.rawMemoryCleanup h₀) h₀) :
    ObjRefinesQ rc ic (m.before h₀) h₀ := by
  simp only [checkCore, Bool.and_eq_true] at hc
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
  exact (checkLegalizeEdgeSplit_sound h₁).toQ.trans
    ((checkMemLegalize_sound h₂).toQ.trans ((checkMemCfgCleanup_sound h₃).toQ.trans hg))

end Fe.Sonatina.Stage3.Place.Mem
