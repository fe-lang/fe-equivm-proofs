import Fe.Sonatina.Stage3.Steps.BranchPrune
import Fe.Sonatina.Stage3.Steps.OvfFold
import Fe.Sonatina.Cfg.BrConstX

/-!
# Branches the compiler decided, extended (`DESIGN-EXT-CONTROL.md` §4.4, P0 and P1, tip C8)

`BranchPrune`'s three hops, with two more decisions:

* P0: a `br_table` on an immediate, with immediate keys, made the `jump` to the target it takes (`BrConstX` in place of `BrConst`);
* P1: a branch on the flag of an overflow operation on immediates, after the constants are substituted for its operands
  (`ImmFold.ovfOf`): the decided condition is located at that statement, which gives the flag (`condK`).  The constants
  themselves (`constsOf`, `KOk`) are `BranchPrune`'s: the overflow's value is not among them.

The client of hop A is `BranchPrune`'s (`PointInv` and `ConstInv`) with the entries of `WfDO`: each decided condition is given by
its statement, a fold (`foldK`) or an overflow flag.  `checkFunc` accepts what `BranchPrune.checkFunc` does and these; the module
table enters it after `BranchPrune` (`ModOpt.branchPruneXAs`).
-/

namespace Fe.Sonatina.Stage3.Place.BranchPruneX

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.BranchPrune
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedDef same_stmt mem_of_idx completes_of_idx stmt_dsts_nodup)

/-! ## The decided conditions -/

/-- The flag `(o, 1, flag)` of an overflow operation on immediates, once the constants `K` are substituted for its operands. -/
def flagK (K : Konst) (s : HStmt) : Option (Nat × Nat × Nat) := (ovfOf (s.mapOps (aliasOp K.alias))).map (·.2)

/-- `flagK` reading constants from a precomputed `NatMap`. -/
def flagKM (KM : Steps.NatMap Operand) (s : HStmt) : Option (Nat × Nat × Nat) :=
  (ovfOf (s.mapOps (aliasOpM KM))).map (·.2)

/-- The constant a decided condition has, from its statement: a fold (`foldK`), or an overflow flag (`flagK`). -/
def condK (K : Konst) (s : HStmt) : Option (Nat × Nat × Nat) := (foldK K s).or (flagK K s)

/-- `condK` reading constants from a precomputed `NatMap` (`condKM_eq`). -/
def condKM (KM : Steps.NatMap Operand) (s : HStmt) : Option (Nat × Nat × Nat) :=
  (foldAM KM s).or (flagKM KM s)

theorem condKM_eq (K : Konst) (s : HStmt) : condKM (Steps.NatMap.ofList K.alias) s = condK K s := by
  simp only [condKM, condK, flagKM, flagK, foldAM_eq, aliasOpM_eq]

theorem flagK_mem {K : Konst} {s : HStmt} {v w n : Nat} (h : flagK K s = some (v, w, n)) : v ∈ s.dsts.map (·.1) := by
  obtain ⟨⟨r₁, r₂⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨t₁, t₂, hd⟩ := ovfOf_dsts hr
  have : (s.mapOps (aliasOp K.alias)).dsts = s.dsts := rfl
  simp [← this, hd]

theorem condK_mem {K : Konst} {s : HStmt} {v w n : Nat} (h : condK K s = some (v, w, n)) : v ∈ s.dsts.map (·.1) := by
  unfold condK at h
  cases hf : foldK K s with
  | some e =>
    rw [hf] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    obtain ⟨ty, hty⟩ := foldK_dsts hf
    simp [hty]
  | none =>
    rw [hf, Option.none_or] at h
    exact flagK_mem h

/-- A call gives no decided condition. -/
theorem condK_call {K : Konst} {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as)) :
    condK K s = none := by
  unfold condK flagK
  rw [foldK_eq_none (fun op a b h => by rw [hsi] at h; cases h) (fun op a b h => by rw [hsi] at h; cases h)
    (fun a h => by rw [hsi] at h; cases h) (fun op a ty h => by rw [hsi] at h; cases h)
    (fun ws h => by rw [hsi] at h; cases h),
    ovfOf_mapOps_eq_none (fun op a b h => by rw [hsi] at h; cases h)]
  rfl

/-- The entries of `L`: each `v ↦ imm w n` is the constant the statement of `f` that defines `v` gives (`condK`). -/
def WfDO (f : HFunc) (K : Konst) (L : List (Nat × Operand)) : Prop :=
  ∀ (v : Nat) (o : Operand), L.lookup v = some o → ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (w n : Nat),
    f.block? b = some blk ∧ blk.body[k]? = some s ∧ condK K s = some (v, w, n) ∧ o = .imm w n

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {K : Konst} {L : List (Nat × Operand)}

theorem WfDO.locatedDef (hW : WfDO f K L) : LocatedDef f L := fun v o hl => by
  obtain ⟨b, k, blk, s, w, n, hb, hs, hf, rfl⟩ := hW v o hl
  exact ⟨b, k, blk, s, hb, hs, condK_mem hf, fun x hx => by cases hx⟩

/-- A statement that runs where the constants hold and its operands are bound gives, at the index of the decided condition `v`
    among its results, the constant `condK` says. -/
theorem val_of_cond (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State}
    {vals : List H.Val} (hpi : PointInv f c.structs b k e) (hci : ConstInv K e) (h : HStep c I e st s (.ok vals st'))
    {v w n : Nat} (hf : condK K s = some (v, w, n)) {j : Nat} (hj : (s.dsts[j]?).map (·.1) = some v) :
    vals[j]? = some (.int w n) := by
  have hag := agree_ops hci (stmt_uses hP hb hr hs hpi)
  unfold condK at hf
  cases hfo : foldK K s with
  | some e' =>
    rw [hfo] at hf
    simp only [Option.some_or, Option.some.injEq] at hf
    subst hf
    obtain ⟨ty, hty⟩ := foldK_dsts hfo
    have hvals := hstep_foldK h hfo hag
    subst hvals
    rw [hty] at hj
    cases j with
    | zero => rfl
    | succ j => simp at hj
  | none =>
    rw [hfo, Option.none_or] at hf
    obtain ⟨⟨r₁, r₂⟩, hr₂, hr⟩ := Option.map_eq_some_iff.mp hf
    simp only at hr
    subst hr
    obtain ⟨t₁, t₂, hd⟩ := ovfOf_dsts hr₂
    have hd' : s.dsts = [(r₁.1, t₁), (v, t₂)] := hd
    -- the statement with the constants substituted runs as the statement does
    have h' : HStep c I e st (s.mapOps (aliasOp K.alias)) (.ok vals st') := by
      cases h with
      | ok hi =>
        refine .ok ?_
        show H.stepInst c I e st (s.inst.mapOps (aliasOp K.alias)) = _
        rw [stepInst_mapOps c I st (aliasOp K.alias) s.inst hag]
        exact hi
      | alloca hsi _ _ _ => rw [ovfOf_mapOps_eq_none (fun _ _ _ h => by rw [hsi] at h; cases h)] at hr₂; cases hr₂
      | objAlloc hsi _ _ _ => rw [ovfOf_mapOps_eq_none (fun _ _ _ h => by rw [hsi] at h; cases h)] at hr₂; cases hr₂
      | malloc hsi _ _ _ _ _ => rw [ovfOf_mapOps_eq_none (fun _ _ _ h => by rw [hsi] at h; cases h)] at hr₂; cases hr₂
    obtain ⟨rfl, -⟩ := hstep_ovf h' hr₂
    have hnd := stmt_dsts_nodup hP hb hs
    rw [hd'] at hj hnd
    match j, hj with
    | 1, _ => rfl
    | 0, hj =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hj
      subst hj
      simp at hnd
    | j + 2, hj => simp at hj

/-- The constants along the statements of a block, with the entries of `WfDO`. -/
def constBodyO (hP : hPre f = true) (hK : KOk f K) (hW : WfDO f K L) : AliasGen.BodyClient f L c I where
  P b k e := PointInv f c.structs b k e ∧ ConstInv K e
  stepOk hb hr hs _ hPk hst hbv :=
    ⟨point_succ hP hb hs hPk.1 hbv, constInv_step hP hK hb hr hs hPk.1 hPk.2 hst hbv⟩
  stepCall hb hr hs _ hPk hsi hbv := ⟨point_succ hP hb hs hPk.1 hbv, constInv_call hK hb hs hsi hPk.2 hbv⟩
  hidStep hb hr hs _ hPk hst hbv := by
    refine completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v o hl j hj => ?_
    obtain ⟨ba, ka, bk, sv, w, n, hbl, hsv, hf, rfl⟩ := hW v o hl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (condK_mem hf) hb hs (mem_of_idx hj)
    exact ⟨.int w n, val_of_cond hP hb hr hs hPk.1 hPk.2 hst hf hj, rfl⟩
  hidCall hb hr hs _ _ hsi hbv := by
    refine completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v o hl j hj => ?_
    obtain ⟨ba, ka, bk, sv, w, n, hbl, hsv, hf, rfl⟩ := hW v o hl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (condK_mem hf) hb hs (mem_of_idx hj)
    rw [condK_call hsi] at hf
    cases hf

/-- The constants along a run, with the entries of `WfDO`. -/
def constClientO (hP : hPre f = true) (hK : KOk f K) (hW : WfDO f K L) : AliasGen.Client f L c I where
  toBodyClient := constBodyO hP hK hW
  Pb env _ _ := ConstInv K env
  zero hb hi _ hpb he := by
    refine ⟨point_zero hP hi hb (by rw [← enter_eq c I]; exact he), fun v w n hm => ?_⟩
    rw [enter_get he v (fun hv => by
      obtain ⟨φ, hφ, hφv⟩ := List.mem_map.mp hv
      exact hK.phi hb hφ hm hφv)]
    exact hpb v w n hm
  edge hb _ _ hPk _ := hPk.2
  init hb hbv := fun v w n hm => Or.inl (by
    rw [(bindVals_get hbv).1 v (fun hv => by
      obtain ⟨p, hp, hpv⟩ := List.mem_map.mp hv
      exact hK.param hp hm hpv)]
    simp)

/-- Hop A: the conditions decided as constants or overflow flags are replaced by them. -/
theorem constSimO (hP : hPre f = true) (hK : KOk f K) (hW : WfDO f K L) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  AliasGen.aliasSim_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (constClientO hP hK hW)

end sim

/-! ## The check -/

/-- `WfDO f K L` as a check: the statement that defines each decided condition gives it. -/
def wfDOB (f : HFunc) (K : Konst) (L : List (Nat × Operand)) : Bool :=
  let KM := Steps.NatMap.ofList K.alias
  let dm := f.defMap
  L.all fun p => match p.2 with
    | .imm w n => match dm.find? p.1 with
      | some (_, _, s) => condKM KM s == some (p.1, w, n)
      | none => false
    | .var _ => false

theorem wfDO_of_wfDOB {f : HFunc} (hP : hPre f = true) {K : Konst} {L : List (Nat × Operand)} (h : wfDOB f K L = true) :
    WfDO f K L := by
  intro v o hl
  have hm : (v, o) ∈ L := Steps.mem_of_lookup hl
  have := List.all_eq_true.mp h (v, o) hm
  cases o with
  | var x => simp at this
  | imm w n =>
    simp only at this
    cases hdm : f.defMap.find? v with
    | none => rw [hdm] at this; cases this
    | some q =>
      rcases q with ⟨ba, ka, s⟩
      rw [hdm] at this
      simp only [beq_iff_eq, condKM_eq] at this
      obtain ⟨blk, hbm, rfl, hk, _⟩ := HFunc.defMap_mem hdm
      exact ⟨blk.id, ka, blk, s, w, n, hblock?_of_mem hP hbm, hk, this, rfl⟩

/-- `f₁` with the terminators `f'` has where they are a branch or table on an immediate made the jump it takes. -/
def jumpsOf (f₁ f' : HFunc) : HFunc :=
  let bm' := f'.blockMap
  { f₁ with blocks := f₁.blocks.map fun b => match bm'.find? b.id with
    | some b' => if BrConstX.termOkX b b'.term then { b with term := b'.term } else b
    | none => b }

/-- `BranchPrune.tailOk` with `BrConstX`. -/
def tailOk (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f' : HFunc) : Bool :=
  let f₁j := jumpsOf f₁ f'
  let f₂ := restrictF f₁j f'
  BrConstX.checkFunc f₁ f₁j && checkTunnelH f₁j f₂ &&
    foldPhis structs globals (f₂.blocks.foldl (fun n b => n + b.phis.length) 0) f₂ f'

/-- The check of a pair decided by constants, overflow flags of immediates and tables on immediates (`sccp_prune`). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  hPre f &&
    match decideOf f f' with
    | none => false
    | some L =>
      let K := constsOf f
      kOkB f K && wfDOB f K L && tailOk structs globals (mapFuncM L f) f'

/-! ## Soundness -/

theorem tail_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f' : HFunc}
    (h : tailOk structs globals f₁ f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f₁ := by
  unfold tailOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hb, ht⟩, hf⟩ := h
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (foldPhis_sound c I hc hg _ hf)
    (FuncSim.trans_eqWith (E₁ := Eq) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (tunnelH_funcSim ht c I) (BrConstX.brConstX_funcSim hb c I))

/-- An accepted pair is a refinement. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  unfold checkFunc at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hP, h⟩ := h
  rcases hd : decideOf f f' with _ | L
  · rw [hd] at h; cases h
  rw [hd] at h
  simp only [Bool.and_eq_true, mapFuncM_eq] at h
  obtain ⟨⟨hk, hw⟩, ht⟩ := h
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (tail_sound ht c I hc hg) (constSimO hP (kOk_of_kOkB hk) (wfDO_of_wfDOB hP hw) c I)

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals f f'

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
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why `checkFunc` refuses the pair, as a short reason (nothing is proved about it). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else match decideOf f f' with
    | none => some "a condition is decided both ways"
    | some L =>
      let K := constsOf f
      if !kOkB f K then some "the constants of the input are not each defined by one folding statement"
      else if !wfDOB f K L then
        some ("a decided condition is not a constant: its definition does not fold from immediates, constants or a value against " ++
          "itself, nor is it the flag of an overflow operation on them")
      else
        let f₁ := mapFuncM L f
        let f₁j := jumpsOf f₁ f'
        let f₂ := restrictF f₁j f'
        -- a branch or table the output made a jump that `jumpsOf` did not take, which the checks below then refuse
        let jump := (f₁.blocks.findSome? fun b => (f'.block? b.id).bind (BrConstX.whyJump b ·.term)).map
          ("a branch or table on an immediate: " ++ ·)
        if !BrConstX.checkFunc f₁ f₁j then (BrConstX.whyFunc f₁ f₁j).map ("a branch or table on an immediate: " ++ ·)
        else if !checkTunnelH f₁j f₂ then
          jump.getD "the output is not the input without the blocks it does not reach (or a phi differs on an edge)"
        else if !foldPhis structs globals (f₂.blocks.foldl (fun n b => n + b.phis.length) 0) f₂ f' then
          jump.getD "the output is not the input with the phis left with one operand folded into it (a statement or phi differs)"
        else none

end Fe.Sonatina.Stage3.Place.BranchPruneX
