import Fe.Sonatina.Stage3.Steps.BranchPruneCheck
import Fe.Sonatina.Stage3.Steps.BranchPruneC
import Fe.Sonatina.Stage3.Steps.BranchPruneCheck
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

/-! ## Helper lemmas for `konstByVar` -/

/-- The constants of `f`: each statement that folds, from immediates and the constants before it. -/
def constsOf (f : HFunc) : Konst :=
  (f.blocks.foldl (fun (acc : Konst × Steps.NatMap Operand) b =>
    b.body.foldl (fun (acc : Konst × Steps.NatMap Operand) s =>
      match foldAM acc.2 s with
      | some e =>
        let km := if (acc.2.find? e.1).isNone then acc.2.insert e.1 (.imm e.2.1 e.2.2) else acc.2
        (e :: acc.1, km)
      | none => acc) acc) ([], .empty)).1.reverse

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

/-- The check of a pair decided by constants (`sccp_prune`). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  hPre f &&
    match decideOf f f' with
    | none => false
    | some L =>
      let K := constsOf f
      kOkB f K && wfDB f K L && tailOk structs globals (mapFuncM L f) f'

private theorem foldOfPure_eq_of_safe {s : HStmt} (hs : foldPureSafe s = true) :
    foldOfPure s = ImmFold.foldOf s := by
  cases hp : foldOfPure s with
  | some r => exact (foldOfPure_sound hp).symm
  | none =>
    rcases s with ⟨ds, i⟩
    rcases ds with _ | ⟨⟨v, ty⟩, _ | ⟨_, _⟩⟩
    · simp [ImmFold.foldOf]
    · cases i with
      | base bi =>
        cases bi with
        | bin op a b =>
          cases a <;> cases b <;> try (simp [ImmFold.foldOf]; done)
          rename_i w a w' b
          simp only [foldPureSafe, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
          simp only [foldOfPure] at hp
          simp only [ImmFold.foldOf]
          by_cases hcond : (w == w' && !op.generic) = true
          · simp only [hcond, ↓reduceIte, Option.map_eq_none_iff] at hp
            cases op <;> simp [evalBinPure] at hp <;> simp_all
          · simp [hcond]
        | cmp op a b =>
          cases a <;> cases b <;> try (simp [ImmFold.foldOf]; done)
          rename_i w a w' b
          simp only [foldOfPure] at hp
          by_cases hw : (w == w') = true
          · simp [hw] at hp
          · simp [ImmFold.foldOf, hw]
        | isZero a =>
          cases a <;> simp [foldOfPure, ImmFold.foldOf] at hp ⊢
        | cast op a t =>
          cases a <;> cases t <;> try (simp [ImmFold.foldOf]; done)
          · rename_i w a tb
            simp only [foldOfPure] at hp
            simp only [ImmFold.foldOf]
            have hic : intCastPure op = ImmFold.intCast op := by cases op <;> rfl
            rw [← hic]
            split at hp
            · cases hp
            · rename_i hne; simp [hne]
          · rename_i w a pt
            simp only [foldOfPure] at hp
            simp only [ImmFold.foldOf]
            have hpc : ptrCastPure op = ImmFold.ptrCast op := by cases op <;> rfl
            rw [← hpc]
            split at hp
            · cases hp
            · rename_i hne; simp [hne]
        | keccakWords ws =>
          simp only [foldPureSafe, Bool.not_eq_true', List.all_eq_false] at hs
          simp only [ImmFold.foldOf]
          obtain ⟨o, ho, hni⟩ := hs
          have himm : ∀ (xs : List Operand) (l : List Nat),
              xs.mapM ImmFold.immWord = some l → ∀ x ∈ xs, ∃ n, ImmFold.immWord x = some n := by
            intro xs
            induction xs with
            | nil => intro _ _ _ h; cases h
            | cons y ys ih =>
              intro l hm x hx
              simp only [List.mapM_cons] at hm
              cases hy : ImmFold.immWord y with
              | none => simp [hy] at hm
              | some n =>
                cases hys : ys.mapM ImmFold.immWord with
                | none => simp [hy, hys] at hm
                | some ls =>
                  rcases List.mem_cons.mp hx with rfl | hxm
                  · exact ⟨n, hy⟩
                  · exact ih ls hys x hxm
          cases hm : ws.mapM ImmFold.immWord with
          | none => rfl
          | some l =>
            obtain ⟨n, hn⟩ := himm ws l hm o ho
            cases o with
            | var _ => simp [ImmFold.immWord] at hn
            | imm _ _ => simp at hni
        | _ => simp [ImmFold.foldOf]
      | _ => simp [ImmFold.foldOf]
    · simp [ImmFold.foldOf]

private theorem foldAMPure_sound {LM : Steps.NatMap Operand} {s : HStmt} {r : Nat × Nat × Nat}
    (h : foldAMPure LM s = some r) : foldAM LM s = some r := by
  unfold foldAMPure at h
  unfold foldAM
  cases hp : foldOfPure (s.mapOps (aliasOpM LM)) with
  | some q =>
    rw [hp] at h; cases h
    rw [foldOfPure_sound hp]; rfl
  | none =>
    rw [hp] at h; simp only [Option.none_or] at h
    have hsafe : foldPureSafe (s.mapOps (aliasOpM LM)) = true := by
      rcases s with ⟨ds, i⟩
      rcases ds with _ | ⟨⟨v, ty⟩, _ | ⟨_, _⟩⟩
      · simp [selfOf] at h
      · cases i with
        | base bi =>
          cases bi <;> try (simp [selfOf] at h; done)
          rfl
        | _ => simp [selfOf] at h
      · simp [selfOf] at h
    rw [← foldOfPure_eq_of_safe hsafe, hp]; simpa using h

private theorem constsOfPure_eq {f : HFunc} {K : Konst} (h : constsOfPure f = some K) :
    K = constsOf f := by
  unfold constsOfPure at h
  obtain ⟨acc, hacc, rfl⟩ := Option.map_eq_some_iff.mp h
  have hbody : ∀ (ss : List HStmt) (a a' : Konst × Steps.NatMap Operand),
      ss.foldlM (fun acc s =>
        if !foldPureSafe (s.mapOps (aliasOpM acc.2)) then none
        else match foldAMPure acc.2 s with
          | some e =>
            let km := if (acc.2.find? e.1).isNone then acc.2.insert e.1 (.imm e.2.1 e.2.2) else acc.2
            some (e :: acc.1, km)
          | none => some acc) a = some a' →
      a' = ss.foldl (fun acc s =>
        match foldAM acc.2 s with
        | some e =>
          let km := if (acc.2.find? e.1).isNone then acc.2.insert e.1 (.imm e.2.1 e.2.2) else acc.2
          (e :: acc.1, km)
        | none => acc) a := by
    intro ss
    induction ss with
    | nil => intro a a' hm; simpa using hm.symm
    | cons s ss ih =>
      intro a a' hm
      simp only [List.foldlM_cons, List.foldl_cons] at hm ⊢
      by_cases hs : foldPureSafe (s.mapOps (aliasOpM a.2)) = true
      · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
        have heq : foldAMPure a.2 s = foldAM a.2 s := by
          unfold foldAMPure foldAM; rw [foldOfPure_eq_of_safe hs]
        rw [heq] at hm
        cases hf : foldAM a.2 s with
        | none => rw [hf] at hm; exact ih a a' hm
        | some e => rw [hf] at hm; exact ih _ a' hm
      · simp only [hs, Bool.not_false, ↓reduceIte] at hm; cases hm
  have hblks : ∀ (bs : List HBlock) (a a' : Konst × Steps.NatMap Operand),
      bs.foldlM (fun acc b => b.body.foldlM (fun acc s =>
        if !foldPureSafe (s.mapOps (aliasOpM acc.2)) then none
        else match foldAMPure acc.2 s with
          | some e =>
            let km := if (acc.2.find? e.1).isNone then acc.2.insert e.1 (.imm e.2.1 e.2.2) else acc.2
            some (e :: acc.1, km)
          | none => some acc) acc) a = some a' →
      a' = bs.foldl (fun acc b => b.body.foldl (fun acc s =>
        match foldAM acc.2 s with
        | some e =>
          let km := if (acc.2.find? e.1).isNone then acc.2.insert e.1 (.imm e.2.1 e.2.2) else acc.2
          (e :: acc.1, km)
        | none => acc) acc) a := by
    intro bs
    induction bs with
    | nil => intro a a' hm; simpa using hm.symm
    | cons b bs ih =>
      intro a a' hm
      simp only [List.foldlM_cons, List.foldl_cons] at hm ⊢
      cases hmid : b.body.foldlM (fun acc s =>
        if !foldPureSafe (s.mapOps (aliasOpM acc.2)) then none
        else match foldAMPure acc.2 s with
          | some e =>
            let km := if (acc.2.find? e.1).isNone then acc.2.insert e.1 (.imm e.2.1 e.2.2) else acc.2
            some (e :: acc.1, km)
          | none => some acc) a with
      | none => rw [hmid] at hm; cases hm
      | some mid =>
        rw [hmid] at hm
        dsimp only [Bind.bind, Option.bind] at hm
        rw [← hbody b.body a mid hmid]
        exact ih mid a' hm
  have := hblks f.blocks ([], .empty) acc hacc
  rw [this]; rfl

/-- `checkFuncPure` implies `checkFunc` (so every pair accepted by the pure Mathlib-free checker is
    accepted by `BranchPrune.checkFunc`). -/
theorem checkFunc_of_checkFuncPure {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' : HFunc} (h : checkFuncPure structs globals f f' = true) :
    checkFunc structs globals f f' = true := by
  unfold checkFuncPure at h
  unfold checkFunc
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases hd : decideOf f f' with
  | none => rw [hd] at h; cases h.2
  | some L =>
    simp only [hd] at h ⊢
    cases hk : constsOfPure f with
    | none => rw [hk] at h; cases h.2
    | some K =>
      simp only [hk, Bool.and_eq_true] at h
      have hK := constsOfPure_eq hk
      subst hK
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, h.2.2⟩
      · have h1 := h.2.1.1
        simp only [kOkBPure, kOkB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h1 ⊢
        refine ⟨⟨fun b hb s hs d hd' e he => foldAMPure_sound (h1.1.1 b hb s hs d hd' e he), h1.1.2⟩, h1.2⟩
      · have h2 := h.2.1.2
        simp only [wfDBPure, wfDB, List.all_eq_true] at h2 ⊢
        intro p hp
        have hp' := h2 p hp
        cases hp2 : p.2 with
        | var _ => simp [hp2] at hp'
        | imm w n =>
          simp only [hp2] at hp' ⊢
          cases hdm : f.defMap.find? p.1 with
          | none => simp [hdm] at hp'
          | some q =>
            simp only [hdm, beq_iff_eq] at hp' ⊢
            exact foldAMPure_sound hp'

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

/-- Soundness of `tailOkWithDom` for any supplied validated dominator tree `T₂`. -/
theorem tailWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal} {T₂ : Steps.DomTree}
    {f₁ f' : HFunc} (h : tailOkWithDom structs globals T₂ f₁ f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f₁ := by
  unfold tailOkWithDom at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hb, ht⟩, hf⟩ := h
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (foldPhisWithDom_sound c I hc hg _ hf)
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

/-- Soundness of the pure Mathlib-free `BranchPrune.checkFuncPure`. -/
theorem checkFuncPure_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' : HFunc} (h : checkFuncPure structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f :=
  checkFunc_sound (checkFunc_of_checkFuncPure h) c I hc hg

end Fe.Sonatina.Stage3.Place.BranchPrune
