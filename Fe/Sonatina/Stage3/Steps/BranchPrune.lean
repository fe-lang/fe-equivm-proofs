import Fe.Sonatina.Stage3.Steps.BranchPruneC
import Fe.Sonatina.Stage3.Steps.BranchPruneConst
import Fe.Sonatina.Stage3.Steps.MemLegLoad
import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Cfg.BrConst
import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Cfg.Tunnel

/-!
# Branches the compiler decided (`s3/prune`)

`sccp_prune`, `gvn_prune` and `range_branch_simplify` turn a `br c nz z` whose condition they decided into a `jump` to the target
the condition takes, remove the blocks that are then unreachable and drop the phi entries of the predecessors that are gone.  The
check is three hops over the pair `f`, `f'`, through functions it infers:

* **hop A** (`AliasGen`): the condition `c` of each decided branch is replaced by the immediate `imm 1 k` it has.  The aliases are
  `c ↦ imm 1 k`, each located at the statement that defines `c`; the client says why that statement gives `k`
  (`BranchPruneConst.constSim`: the constants).  The result `f₁` is `mapFunc L f`;
* the branches on an immediate are made jumps to the target they take (`BrConst`): `f₁ⱼ` is `f₁` with the terminators of `f'` where
  that is such a rewrite;
* **hop B** (`Tunnel`): `f₂` is `f₁ⱼ` without the blocks it no longer reaches, its phis with the entries of the predecessors that are
  gone dropped (`restrictF`), and the phis of a block it enters agree with `f₁ⱼ`'s on the edges it has (`Cfg.checkTunnelH`);
* **hop C** (`AliasGen`, `BranchPruneC`): `f'` is `f₂` with the phis left with one operand replaced by it and removed.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem)

/-! ## What the pair decided -/

/-- The conditions the pass decided: `c ↦ imm 1 k` for each block where `f` has `br c nz z`, `nz ≠ z`, and `f'` has the `jump` to the
    target the value `k` of `c` takes (`k = 1` for `nz`).  A condition decided both ways makes no list. -/
def decideOf (f f' : HFunc) : Option (List (Nat × Operand)) :=
  let bm' := f'.blockMap
  f.blocks.foldlM (fun L b =>
    match b.term, (bm'.find? b.id).map (·.term) with
    | .base (.br (.var c) nz z), some (.base (.jump t)) =>
      if nz != z && (t == nz || t == z) then
        let k := if t == nz then 1 else 0
        match L.lookup c with
        | none => some ((c, .imm 1 k) :: L)
        | some o => if o == .imm 1 k then some L else none
      else some L
    | _, _ => some L) []

/-- The constants of `f`: each statement that folds, from immediates and the constants before it. -/
def constsOf (f : HFunc) : Konst :=
  (f.blocks.foldl (fun (acc : Konst × Steps.NatMap Operand) b =>
    b.body.foldl (fun (acc : Konst × Steps.NatMap Operand) s =>
      match foldAM acc.2 s with
      | some e =>
        let km := if (acc.2.find? e.1).isNone then acc.2.insert e.1 (.imm e.2.1 e.2.2) else acc.2
        (e :: acc.1, km)
      | none => acc) acc) ([], .empty)).1.reverse

/-- Group entries of `K` by variable id in a `NatMap` for O(1) lookup in `kOkB`. -/
private def konstByVar (K : Konst) : Steps.NatMap (List (Nat × Nat × Nat)) :=
  K.foldl (fun m e => m.insert e.1 (e :: (m.find? e.1).getD [])) .empty

private theorem mem_konstByVar_aux : ∀ (K : Konst) (m : Steps.NatMap (List (Nat × Nat × Nat)))
    (e : Nat × Nat × Nat), (e ∈ (m.find? e.1).getD [] ∨ e ∈ K) →
      e ∈ ((K.foldl (fun m e => m.insert e.1 (e :: (m.find? e.1).getD [])) m).find? e.1).getD []
  | [], m, e, h => by simpa using h
  | x :: xs, m, e, h => by
    apply mem_konstByVar_aux xs (m.insert x.1 (x :: (m.find? x.1).getD [])) e
    rcases h with hm | hm
    · left
      rw [Steps.NatMap.find?_insert]
      split
      · rename_i heq; simp [heq.symm, hm]
      · exact hm
    · simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · left; simp [Steps.NatMap.find?_insert]
      · exact .inr hm

private theorem mem_konstByVar {K : Konst} {e : Nat × Nat × Nat} (h : e ∈ K) :
    e ∈ ((konstByVar K).find? e.1).getD [] :=
  mem_konstByVar_aux K .empty e (.inr h)

/-- `KOk f K` as a check. -/
def kOkB (f : HFunc) (K : Konst) : Bool :=
  let KM := Steps.NatMap.ofList K.alias
  let KV := konstByVar K
  f.blocks.all (fun b => b.body.all fun s =>
      s.dsts.all fun d => ((KV.find? d.1).getD []).all fun e => foldAM KM s == some e) &&
    f.blocks.all (fun b => b.phis.all fun φ => (KV.find? φ.dst).isNone) &&
    f.params.all fun p => (KV.find? p.1).isNone

/-- `WfD f K L` as a check: the statement that defines each decided condition folds to it. -/
def wfDB (f : HFunc) (K : Konst) (L : List (Nat × Operand)) : Bool :=
  let KM := Steps.NatMap.ofList K.alias
  let dm := f.defMap
  L.all fun p => match p.2 with
    | .imm w n => match dm.find? p.1 with
      | some (_, _, s) => foldAM KM s == some (p.1, w, n)
      | none => false
    | .var _ => false

/-- `f₁` with the terminators `f'` has where they are a branch on an immediate made the jump it takes. -/
def jumpsOf (f₁ f' : HFunc) : HFunc :=
  let bm' := f'.blockMap
  { f₁ with blocks := f₁.blocks.map fun b => match bm'.find? b.id with
    | some b' => if BrConst.termOk b b'.term then { b with term := b'.term } else b
    | none => b }

/-- `f₁` without the blocks `f'` lacks, and each phi with the entries of the predecessors that are gone dropped. -/
def restrictF (f₁ f' : HFunc) : HFunc :=
  let bm' := f'.blockMap
  let bs := f₁.blocks.filter fun b => (bm'.find? b.id).isSome
  let liveMap : Steps.NatMap (Steps.NatMap Unit) :=
    bs.foldl (fun m p =>
      p.term.succs.foldl (fun m s =>
        let ps := (m.find? s).getD .empty
        m.insert s (ps.insert p.id ())) m) .empty
  { f₁ with blocks := bs.map fun b =>
    if b.phis.isEmpty then b
    else
      let ps := (liveMap.find? b.id).getD .empty
      { b with phis := b.phis.map fun φ => { φ with incoming := φ.incoming.filter fun q => (ps.find? q.2).isSome } } }

/-- What comes after hop A, whichever way the conditions were decided: `f'` is `f₁`, the function with the decided conditions
    replaced by their immediates, with the branches on immediates made jumps, the blocks that leaves unreachable removed, the phi
    entries of the predecessors that are gone dropped and the phis left with one operand folded into it. -/
def tailOk (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f' : HFunc) : Bool :=
  let f₁j := jumpsOf f₁ f'
  let f₂ := restrictF f₁j f'
  BrConst.checkFunc f₁ f₁j && checkTunnelH f₁j f₂ &&
    foldPhis structs globals (f₂.blocks.foldl (fun n b => n + b.phis.length) 0) f₂ f'

/-- The check of a pair decided by constants (`sccp_prune`). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  hPre f &&
    match decideOf f f' with
    | none => false
    | some L =>
      let K := constsOf f
      kOkB f K && wfDB f K L && tailOk structs globals (mapFuncM L f) f'

/-! ## Soundness -/

theorem kOk_of_kOkB {f : HFunc} {K : Konst} (h : kOkB f K = true) : KOk f K := by
  simp only [kOkB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hs, hp⟩, hq⟩ := h
  refine ⟨fun {b blk k s v w n} hb hsk hm hv => ?_, fun {b blk φ v w n} hb hφ hm => ?_, fun {p v w n} hp' hm => ?_⟩
  · have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
    obtain ⟨d, hd, hdv⟩ := List.mem_map.mp hv
    subst hdv
    have he : (d.1, w, n) ∈ ((konstByVar K).find? d.1).getD [] := mem_konstByVar hm
    have hfold := hs blk hbm s (List.mem_of_getElem? hsk) d hd (d.1, w, n) he
    simpa [foldAM_eq] using hfold
  · have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
    have hnone := Option.isNone_iff_eq_none.mp (hp blk hbm φ hφ)
    intro heq
    have he := mem_konstByVar hm
    rw [← heq, hnone] at he
    cases he
  · have hnone := Option.isNone_iff_eq_none.mp (hq p hp')
    intro heq
    have he := mem_konstByVar hm
    rw [← heq, hnone] at he
    cases he

theorem wfD_of_wfDB {f : HFunc} (hP : hPre f = true) {K : Konst} {L : List (Nat × Operand)} (h : wfDB f K L = true) :
    WfD f K L := by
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
      simp only [beq_iff_eq, foldAM_eq] at this
      obtain ⟨blk, hbm, rfl, hk, _⟩ := HFunc.defMap_mem hdm
      exact ⟨blk.id, ka, blk, s, w, n, hblock?_of_mem hP hbm, hk, this, rfl⟩

/-- The hops after A are a refinement of `f₁`. -/
theorem tail_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f' : HFunc}
    (h : tailOk structs globals f₁ f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f₁ := by
  unfold tailOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hb, ht⟩, hf⟩ := h
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (foldPhis_sound c I hc hg _ hf)
    (FuncSim.trans_eqWith (E₁ := Eq) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (tunnelH_funcSim ht c I) (BrConst.brConst_funcSim hb c I))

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
    (tail_sound ht c I hc hg) (constSim hP (kOk_of_kOkB hk) (wfD_of_wfDB hP hw) c I)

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

/-- The code reads each global of the sections of `h'` at its symbol, so it does those of the object with the functions put back. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why `checkFunc` refuses the pair, as a short reason (nothing is proved about it). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else match decideOf f f' with
    | none => some "a condition is decided both ways"
    | some L =>
      let K := constsOf f
      if !kOkB f K then some "the constants of the input are not each defined by one folding statement"
      else if !wfDB f K L then
        some "a decided condition is not a constant: its definition does not fold from immediates, constants or a value against itself"
      else
        let f₁ := mapFuncM L f
        let f₁j := jumpsOf f₁ f'
        let f₂ := restrictF f₁j f'
        if !BrConst.checkFunc f₁ f₁j then (BrConst.whyFunc f₁ f₁j).map ("a branch on an immediate: " ++ ·)
        else if !checkTunnelH f₁j f₂ then
          some "the output is not the input without the blocks it does not reach (or a phi differs on an edge)"
        else if !foldPhis structs globals (f₂.blocks.foldl (fun n b => n + b.phis.length) 0) f₂ f' then
          some "the output is not the input with the phis left with one operand folded into it (a statement or phi differs)"
        else none

end Fe.Sonatina.Stage3.Place.BranchPrune
