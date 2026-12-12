import Fe.Sonatina.Stage3.Steps.LoadStoreCheck
import Fe.Sonatina.Stage3.Steps.LsFwd
import Fe.Sonatina.Stage3.Steps.LsDeadSim
import Fe.Sonatina.Stage3.Steps.AdceNorm
import Fe.Sonatina.Stage3.Steps.LsCoverSim
import Fe.Sonatina.Stage3.Steps.StoFwdSim
import Fe.Sonatina.Stage3.Steps.StoDeadSim
import Fe.Sonatina.Stage3.Steps.MemFwdSim

/-!
# The pass `load_store` as a step (`s3/loops`, tiers A and B; E1, E2, N0)

`checkFunc structs globals f f'` accepts the pair when `f'` is `f` with, in eight hops:

0m. the memory loads `f'` lacks that an earlier load of the same address operand and type forwards, with no write, call or
   allocation between (`MemFwd.fwdList`: in the load's block or, from the facts claimed at the block's entry, `MemFwd.memHint`,
   which `MemFwd.hintOk` checks inductive over the edges, in the blocks before it) replaced by that load's result in their uses
   (`mapFunc Lm f`, aliases of `AliasGen` at `Rel.eqSubV`: `MemFwd.fwdSim`);
0. the storage loads `f'` lacks that an earlier store or load of the same kind and slot forwards (`StoFwd.fwdList true`: in
   the load's block or, from the facts claimed at the block's entry, `StoFwd.stoHint`, which `StoFwd.hintOk` checks inductive
   over the edges, in the blocks before it; a store's value of the integer class, chains resolved) replaced by the stored value
   or that load's result in their uses (`mapFunc Ls f`, aliases of `AliasGen` at `Rel.eqSubVO`, which keeps the code owner's
   account: `StoFwd.fwdSim`);
1. the memory loads `f'` lacks that a fact forwards (`MemAvailHint.fwdOf`: the facts of the load's block before it, from the facts
   claimed at the block's entry, `availHint`, which `hintOk` checks inductive over the edges; chains resolved, `StoFwd.resolve`: a
   load forwarded to another forwarded load's result gets that load's value) replaced by the fact's value in their uses
   (`mapFunc L g`, the aliases of `AliasGen`, a refinement at `Rel.eqSubV`: `LsFwd.fwdSim`);
2. the loads of hops 0m, 0 and 1 removed (`AdceH.checkFunc`, at `Rel.eqSub`);
2b. the `memzero`s and `mstore`s `f'` lacks whose bytes the statements after them, in their block or the blocks after it,
   rewrite before memory can be read, or that no run reads before an exit that reads no memory (the zero-fill of a buffer the
   stores after it fill; windows carried over edges to the claims of the blocks they go to), and the `memzero`s of no bytes,
   removed (`LsCover.covOk`, at `Rel.eqSubV`: `LsCover.covSim`);
2c. the `evm_sstore`s and `evm_tstore`s `f'` lacks that a later store of the same kind and slot overwrites in their block before
   anything may read the slot or end the run (`StoDead.deadOk`, at `Rel.eqSub`: `StoDead.deadSim`);
3. the stores into write-only roots, that `f'` lacks, removed (`LsDead.deadOk`, at the injection with private blocks `Rel.injW`);
4. the statements and allocations nothing names removed (`AdceNorm.checkFunc`, at `Rel.injLeSub`).

The functions between the hops are built from the pair (`MemFwd`, `LsPlan`, `StoFwd`, `StoDead.dropSto`, untrusted); nothing of the
compiler's record is read.  The hops up to 2c compose at the function level at `Rel.eqSubVO` (`FuncSimVO.trans`; the hops at
`Rel.eqSubV` lifted by `FuncSimV.toVO`), the others at the level of the sections (`H.SecRefines.trans`: `Rel.injW` and
`Rel.injLeSub` do not compose with each other).  A store's value forwarded to a storage load after it needs the code owner's
account: `Fe.EVM.storeWord` drops a store when the account is missing, and the load then reads 0.  So the step refines under
the conditions of the frame, which give the account (`H.SecRefinesQ`, `H.ObjRefinesQ`; `secRefinesQH_of_funcSimVO`).
-/

namespace Fe.Sonatina.Stage3.Place.LoadStore

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Stage3.Place.LsPlan Fe.Sonatina.Stage3.Place.LsDead Fe.Sonatina.Stage3.Place.LsFwd
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc mapFuncM mapFuncM_eq mapFunc_nil)

/-! ## The functions between the hops (untrusted) -/

/-- The memory loads of `f` that `f'` lacks and an earlier load of the same address forwards, from the claims of
    `MemFwd.memHint`, with the values. -/
def memOfPair (f f' : HFunc) : List (Nat × Operand) := MemFwd.fwdList f f' (MemFwd.memHint f)

/-- After hop 0m. -/
def stage0m (f f' : HFunc) : HFunc := mapFunc (memOfPair f f') f

/-- The storage loads of the function after hop 0m that `f'` lacks and an earlier store or load forwards, from the claims of
    `StoFwd.stoHint`, with the values. -/
def stoOfPair (f f' : HFunc) : List (Nat × Operand) :=
  StoFwd.fwdList true (stage0m f f') f' (StoFwd.stoHint true (stage0m f f'))

/-- After hop 0. -/
def stage0 (f f' : HFunc) : HFunc := mapFunc (stoOfPair f f') (stage0m f f')

/-- The memory loads of the function after hop 0 that `f'` lacks and the scan forwards, with the values, chains resolved. -/
def fwdOfPair (structs : List (String × List Ty)) (f f' : HFunc) : List (Nat × Operand) :=
  StoFwd.resolve (fwdList structs (stage0 f f') f')

/-- After hops 1 and 2, from the function `g` after hop 0, with the forwarded memory loads `L` and the loads `Ls` the hops
    before forward. -/
def stage2With (L Ls : List (Nat × Operand)) (g : HFunc) : HFunc := dropDefs (L ++ Ls) (mapFuncM L g)

/-- After hops 0m to 2b. -/
def stage2b (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  LsCover.dropCov structs (stage2With (fwdOfPair structs f f') (stoOfPair f f' ++ memOfPair f f') (stage0 f f')) f'

/-- After hops 0m to 2c. -/
def stage2 (structs : List (String × List Ty)) (f f' : HFunc) : HFunc := StoDead.dropSto (stage2b structs f f') f'

/-- The values of the write-only roots of the function after hop 2c. -/
def deadOf (structs : List (String × List Ty)) (f f' : HFunc) : List Nat := deadVals structs (stage2 structs f f') f'

/-- After hop 3. -/
def stage3 (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  dropStores (deadOf structs f f') (stage2 structs f f') f'

theorem stage2_name (structs : List (String × List Ty)) (f f' : HFunc) : (stage2 structs f f').name = f.name := by
  simp only [stage2, StoDead.dropSto, stage2b, LsCover.dropCov_name, stage2With, dropDefs_name, mapFuncM_eq]
  rfl

theorem stage3_name (structs : List (String × List Ty)) (f f' : HFunc) : (stage3 structs f f').name = f.name := by
  rw [stage3, dropStores_name, stage2_name]

/-! ## The check -/

theorem locatedBM_sound {f : HFunc} {L : List (Nat × Operand)} (hP : hPre f = true)
    (h : locatedBM f.defMap (Steps.defsOf f.skel) f.dom L = true) :
    AliasGen.LocatedDef f L := fun v o hl => by
  have hm := Steps.mem_of_lookup hl
  have h1 := List.all_eq_true.mp h (v, o) hm
  cases hdm : f.defMap.find? v with
  | none => rw [hdm] at h1; cases h1
  | some q =>
    rcases q with ⟨b, k, s⟩
    rw [hdm] at h1
    obtain ⟨blk, hbm, rfl, hk, hmem⟩ := HFunc.defMap_mem hdm
    refine ⟨blk.id, k, blk, s, MemLeg.hblock?_of_mem hP hbm, hk, hmem, fun x hx => ?_⟩
    subst hx
    exact Steps.useOkE_sound (DefinedH.hPre_ids hP) (hPre_valid hP) h1

theorem locatedB_sound {f : HFunc} {L : List (Nat × Operand)} (hP : hPre f = true) (h : locatedB f L = true) :
    AliasGen.LocatedDef f L :=
  locatedBM_sound hP h

/-- `checkFunc` with the facts `R` claimed at the entry of each block of the function after hop 0 (found once: `availHint` is
    the costly part of the planner). -/
def checkFuncFrom (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) (R : Entry) : Bool :=
  let RM := MemFwd.memHint f
  let Lm := MemFwd.fwdList f f' RM
  let f₀ := mapFuncM Lm f
  let RS := StoFwd.stoHint true f₀
  let Ls := StoFwd.fwdList true f₀ f' RS
  let g := mapFuncM Ls f₀
  let L := StoFwd.resolve (fwdListFrom structs g f' R)
  let f₁ := stage2With L (Ls ++ Lm) g
  let f₂ := LsCover.dropCov structs f₁ f'
  let f₂s := StoDead.dropSto f₂ f'
  let D := deadVals structs f₂s f'
  let f₃ := dropStores D f₂s f'
  hPre f && MemFwd.hintOk f RM && locatedB f Lm && hPre f₀ && StoFwd.hintOk true f₀ RS && locatedB f₀ Ls && hPre g &&
    hintOk structs g R && locatedB g L && Cfg.AdceH.checkFunc structs globals (mapFuncM L g) f₁ &&
    LsCover.covOk structs f₁ f₂ && StoDead.deadOk f₂ f₂s && deadOk structs D f₂s f₃ &&
    Cfg.AdceNorm.checkFunc structs globals f₃ f'

/-- `f'` is `f` with memory loads merged with an earlier load of the same address aliased (hop 0m), forwarded storage loads
    aliased (0), forwarded memory loads aliased (1), all three removed (2), then overwritten `memzero`s (2b), then overwritten
    storage stores (2c), then dead stores (3), then dead code (4); the facts claimed at the entry of each block are inductive. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  let S := DomScope.of f
  let RM := MemFwd.memHintWith f S
  let Lm := MemFwd.fwdList f f' RM
  let f₀ := if Lm.isEmpty then f else mapFuncM Lm f
  let S₀ := if Lm.isEmpty then S else DomScope.ofWithDom f₀ S.dom
  let RS := StoFwd.stoHintWith true f₀ S₀
  let Ls := StoFwd.fwdList true f₀ f' RS
  let g := if Ls.isEmpty then f₀ else mapFuncM Ls f₀
  let Sg := if Ls.isEmpty then S₀ else DomScope.ofWithDom g S.dom
  let dmG := g.defMap
  let R := availHintFast g Sg (accessM structs dmG)
  let L := StoFwd.resolve (fwdListFrom structs g f' R)
  let f₁ := stage2With L (Ls ++ Lm) g
  let f₂ := LsCover.dropCov structs f₁ f'
  let f₂s := StoDead.dropSto f₂ f'
  let D := deadVals structs f₂s f'
  let f₃ := dropStores D f₂s f'
  if !Cfg.AdceNorm.checkFunc structs globals f₃ f' then false
  else
    let hop0m := Lm.isEmpty || (hPreWith S.skel S.dom && MemFwd.hintOkWith f S.defs S.dom RM &&
      locatedBM f.defMap S.defs S.dom Lm)
    let hop0 := Ls.isEmpty || (hPreWith S₀.skel S₀.dom && StoFwd.hintOkWith true f₀ S₀.defs S₀.dom RS &&
      locatedBM f₀.defMap S₀.defs S₀.dom Ls)
    let hop1 := L.isEmpty || (hPreWith Sg.skel Sg.dom && hintOkM structs g dmG Sg.defs Sg.dom R &&
      locatedBM dmG Sg.defs Sg.dom L)
    let hop2 := (L.isEmpty && Ls.isEmpty && Lm.isEmpty) ||
      Cfg.AdceH.checkFuncWithDom structs globals S.dom (mapFuncM L g) f₁
    let hop2b := decide (f₂ = f₁) || LsCover.covOk structs f₁ f₂
    let hop2c := decide (f₂s = f₂) || StoDead.deadOk f₂ f₂s
    let hop3 := D.isEmpty || deadOk structs D f₂s f₃
    hop0m && hop0 && hop1 && hop2 && hop2b && hop2c && hop3

/-! ## Soundness of one function -/

theorem fwdWf {c : H.Ctx} {g f' : HFunc} (hP : hPre g = true)
    (hL : locatedB g (StoFwd.resolve (fwdList c.structs g f')) = true) :
    FwdWf c g [] (availHint c.structs g) (StoFwd.resolve (fwdList c.structs g f')) :=
  fwdWf_chain hP (locatedB_sound hP hL) fun _ _ hl => StoFwd.resolve_spec hl

theorem checkFunc_spec {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) :
    (memOfPair f f' = [] ∨ hPre f = true ∧ MemFwd.hintOk f (MemFwd.memHint f) = true ∧ locatedB f (memOfPair f f') = true) ∧
      (stoOfPair f f' = [] ∨ hPre (stage0m f f') = true ∧
        StoFwd.hintOk true (stage0m f f') (StoFwd.stoHint true (stage0m f f')) = true ∧
        locatedB (stage0m f f') (stoOfPair f f') = true) ∧
      (fwdOfPair structs f f' = [] ∨ hPre (stage0 f f') = true ∧
        hintOk structs (stage0 f f') (availHint structs (stage0 f f')) = true ∧
        locatedB (stage0 f f') (fwdOfPair structs f f') = true) ∧
      ((fwdOfPair structs f f' = [] ∧ stoOfPair f f' = [] ∧ memOfPair f f' = []) ∨
        Cfg.AdceH.checkFunc structs globals (mapFunc (fwdOfPair structs f f') (stage0 f f'))
          (stage2With (fwdOfPair structs f f') (stoOfPair f f' ++ memOfPair f f') (stage0 f f')) = true) ∧
      (stage2b structs f f' = stage2With (fwdOfPair structs f f') (stoOfPair f f' ++ memOfPair f f') (stage0 f f') ∨
        LsCover.covOk structs (stage2With (fwdOfPair structs f f') (stoOfPair f f' ++ memOfPair f f') (stage0 f f'))
          (stage2b structs f f') = true) ∧
      (stage2 structs f f' = stage2b structs f f' ∨
        StoDead.deadOk (stage2b structs f f') (stage2 structs f f') = true) ∧
      (deadOf structs f f' = [] ∨
        deadOk structs (deadOf structs f f') (stage2 structs f f') (stage3 structs f f') = true) ∧
      Cfg.AdceNorm.checkFunc structs globals (stage3 structs f f') f' = true := by
  dsimp only [checkFunc] at h
  have hRM : MemFwd.memHintWith f (DomScope.of f) = MemFwd.memHint f := by
    unfold MemFwd.memHint MemFwd.memHintWith; split <;> rfl
  have hf₀ : (if (MemFwd.fwdList f f' (MemFwd.memHint f)).isEmpty then f
      else mapFuncM (MemFwd.fwdList f f' (MemFwd.memHint f)) f) = stage0m f f' := by
    unfold stage0m memOfPair
    rw [mapFuncM_eq]
    cases hl : MemFwd.fwdList f f' (MemFwd.memHint f) with
    | nil => simp [mapFunc_nil]
    | cons _ _ => rfl
  have hdom0m : (stage0m f f').dom = f.dom := ImmFold.dom_mapFunc _ f
  have hdom0 : (stage0 f f').dom = f.dom := (ImmFold.dom_mapFunc _ _).trans hdom0m
  have hS₀ : (if (MemFwd.fwdList f f' (MemFwd.memHint f)).isEmpty then DomScope.of f
      else DomScope.ofWithDom (stage0m f f') (DomScope.of f).dom) = DomScope.of (stage0m f f') := by
    cases hl : MemFwd.fwdList f f' (MemFwd.memHint f) with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      have : stage0m f f' = f := by simp [stage0m, memOfPair, hl, mapFunc_nil]
      rw [this]
    | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, DomScope.ofWithDom, DomScope.of]
      exact congrArg (DomScope.mk _ _) hdom0m.symm
  have hRS : StoFwd.stoHintWith true (stage0m f f') (DomScope.of (stage0m f f')) = StoFwd.stoHint true (stage0m f f') := by
    unfold StoFwd.stoHint StoFwd.stoHintWith; split <;> rfl
  have hg : (if (StoFwd.fwdList true (stage0m f f') f' (StoFwd.stoHint true (stage0m f f'))).isEmpty then stage0m f f'
      else mapFuncM (StoFwd.fwdList true (stage0m f f') f' (StoFwd.stoHint true (stage0m f f'))) (stage0m f f')) =
      stage0 f f' := by
    unfold stage0 stoOfPair
    rw [mapFuncM_eq]
    cases hl : StoFwd.fwdList true (stage0m f f') f' (StoFwd.stoHint true (stage0m f f')) with
    | nil => simp [mapFunc_nil]
    | cons _ _ => rfl
  have hSg : (if (StoFwd.fwdList true (stage0m f f') f' (StoFwd.stoHint true (stage0m f f'))).isEmpty then DomScope.of (stage0m f f')
      else DomScope.ofWithDom (stage0 f f') (DomScope.of f).dom) = DomScope.of (stage0 f f') := by
    cases hl : StoFwd.fwdList true (stage0m f f') f' (StoFwd.stoHint true (stage0m f f')) with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      have : stage0 f f' = stage0m f f' := by simp [stage0, stoOfPair, hl, mapFunc_nil]
      rw [this]
    | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, DomScope.ofWithDom, DomScope.of]
      exact congrArg (DomScope.mk _ _) hdom0.symm
  rw [hRM, hf₀, hS₀, hRS, hg, hSg] at h
  have hR : availHintFast (stage0 f f') (DomScope.of (stage0 f f')) (accessM structs (stage0 f f').defMap) =
      availHint structs (stage0 f f') := rfl
  rw [hR] at h
  have hL : StoFwd.resolve (fwdListFrom structs (stage0 f f') f' (availHint structs (stage0 f f'))) = fwdOfPair structs f f' := rfl
  rw [hL] at h
  cases hn : Cfg.AdceNorm.checkFunc structs globals (stage3 structs f f') f' with
  | false =>
    change (if !Cfg.AdceNorm.checkFunc structs globals (stage3 structs f f') f' then false else _) = true at h
    rw [hn] at h; cases h
  | true =>
    change (if !Cfg.AdceNorm.checkFunc structs globals (stage3 structs f f') f' then false else _) = true at h
    rw [hn] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, DomScope.of, mapFuncM_eq,
      Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h0m, h0⟩, h1⟩, h2⟩, h2b⟩, h2c⟩, h3⟩ := h
    refine ⟨?_, ?_, ?_, ?_, h2b, h2c, h3, rfl⟩
    · rcases h0m with hem | ⟨⟨a, b⟩, c⟩
      · exact Or.inl hem
      · exact Or.inr ⟨a, b, c⟩
    · rcases h0 with hem | ⟨⟨a, b⟩, c⟩
      · exact Or.inl hem
      · exact Or.inr ⟨a, b, c⟩
    · rcases h1 with hem | ⟨⟨a, b⟩, c⟩
      · exact Or.inl hem
      · exact Or.inr ⟨a, b, c⟩
    · rcases h2 with ⟨⟨a, b⟩, c⟩ | hc
      · exact Or.inl ⟨a, b, c⟩
      · have hdom2 : (mapFunc (fwdOfPair structs f f') (stage0 f f')).dom = f.dom :=
          (ImmFold.dom_mapFunc _ _).trans hdom0
        rw [Cfg.AdceH.checkFuncWithDom_eq hdom2.symm] at hc
        exact Or.inr hc

/-- Hops 0m to 2c: the output refines the input at the relation that carries pointer validity and the code owner's account. -/
theorem hopV {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSimVO c I (stage2 structs f f') f := by
  obtain ⟨h0m, h0, h1, h2, h2b, h2c, -, -⟩ := checkFunc_spec h
  subst hc
  have s0m : FuncSimVO c I (stage0m f f') f := by
    rcases h0m with hem | ⟨hP, hRM, hLm⟩
    · have : stage0m f f' = f := by simp [stage0m, hem, mapFunc_nil]
      rw [this]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)).toVO
    · exact (MemFwd.fwdSim hP hRM (MemFwd.fwdWf_of hP (locatedB_sound hP hLm))).toVO
  have s0 : FuncSimVO c I (stage0 f f') (stage0m f f') := by
    rcases h0 with hem | ⟨hP0, hRS, hLs⟩
    · have : stage0 f f' = stage0m f f' := by simp [stage0, hem, mapFunc_nil]
      rw [this]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)).toVO
    · exact StoFwd.fwdSim hP0 hRS (StoFwd.fwdWf_of hP0 (locatedB_sound hP0 hLs))
  have s1 : FuncSimVO c I (mapFunc (fwdOfPair c.structs f f') (stage0 f f')) (stage0 f f') := by
    rcases h1 with hem | ⟨hPg, hR, hL⟩
    · rw [hem, mapFunc_nil]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)).toVO
    · exact (fwdSim hPg hR (fwdWf hPg hL)).toVO
  have s2 : FuncSimVO c I (stage2With (fwdOfPair c.structs f f') (stoOfPair f f' ++ memOfPair f f') (stage0 f f'))
      (mapFunc (fwdOfPair c.structs f f') (stage0 f f')) := by
    rcases h2 with ⟨hl, hs, hm⟩ | hA
    · have : stage2With (fwdOfPair c.structs f f') (stoOfPair f f' ++ memOfPair f f') (stage0 f f') =
          mapFunc (fwdOfPair c.structs f f') (stage0 f f') := by
        simp [stage2With, hl, hs, hm, dropDefs_nil, mapFuncM_eq, mapFunc_nil]
      rw [this]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)).toVO
    · exact (FuncSim.ofEqSub (Cfg.AdceH.checkFunc_sound hA c I rfl hg)).toVO
  have s2b : FuncSimVO c I (stage2b c.structs f f')
      (stage2With (fwdOfPair c.structs f f') (stoOfPair f f' ++ memOfPair f f') (stage0 f f')) := by
    rcases h2b with heq | hC
    · rw [heq]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)).toVO
    · exact (LsCover.covSim hC).toVO
  have s2c : FuncSimVO c I (stage2 c.structs f f') (stage2b c.structs f f') := by
    rcases h2c with heq | hS
    · rw [heq]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)).toVO
    · exact (FuncSim.ofEqSub (StoDead.deadSim hS c I)).toVO
  exact FuncSimVO.trans s2c (FuncSimVO.trans s2b (FuncSimVO.trans s2 (FuncSimVO.trans s1 (FuncSimVO.trans s0 s0m))))

/-- Hop 3. -/
theorem hopInj {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) :
    FuncSim (HLang c I) (Rel.injW c I) (stage3 structs f f') (stage2 structs f f') := by
  obtain ⟨-, -, -, -, -, -, hD, -⟩ := checkFunc_spec h
  subst hc
  rcases hD with hem | hD
  · have : stage3 c.structs f f' = stage2 c.structs f f' := by simp [stage3, hem, dropStores_nil]
    rw [this]; exact FuncSim.refl (fundInjW c I) _
  · exact LsDeadSim.deadOk_sound hD

/-! ## The sections -/

theorem find_map_name {p : HFunc → HFunc} (hn : ∀ f, (p f).name = f.name) (pre : List HFunc) (g : String) :
    (pre.map p).find? (·.name == g) = (pre.find? (·.name == g)).map p := by
  have : ((fun x : HFunc => x.name == g) ∘ p) = fun x => x.name == g := funext fun f => by simp [Function.comp, hn]
  rw [List.find?_map, this]

/-- The function of `g` in the section with `pre.map p` put back: `p f` where `pre` lists `f`, else the section's own. -/
theorem update_map_func {S' : HSection} {p : HFunc → HFunc} (hn : ∀ f, (p f).name = f.name) (pre : List HFunc)
    {g : String} {g₀ : HFunc} (hg₀ : S'.module.func? g = some g₀) :
    (S'.update (pre.map p)).module.func? g = some ((pre.find? (·.name == g)).map p |>.getD g₀) := by
  have hname : g₀.name = g := by
    have := List.find?_some hg₀
    simpa using this
  have := HModule.update_func? S'.module (pre.map p) g
  rw [hg₀] at this
  simp only [Option.map_some, find_map_name hn, hname] at this
  exact this

/-- The functions of the section with `pre.map p'` put back, each with the function of its name in the section with `pre.map p`
    put back: `p f` where `pre` lists `f`, related to `p' f` by `P`, else the section's own, related to itself. -/
theorem update_funcs {S' : HSection} {pre : List HFunc} {p p' : HFunc → HFunc} {P : HFunc → HFunc → Prop}
    (hn : ∀ f, (p f).name = f.name) (hn' : ∀ f, (p' f).name = f.name) (hrefl : ∀ g, P g g)
    (hsim : ∀ f ∈ pre, P (p' f) (p f)) {g : String} {f' : HFunc}
    (hg : (S'.update (pre.map p')).module.func? g = some f') :
    ∃ f, (S'.update (pre.map p)).module.func? g = some f ∧ P f' f := by
  have hg' := HModule.update_func? S'.module (pre.map p') g
  have hg'' : (S'.module.func? g).map (fun g₀ => ((pre.map p').find? (·.name == g₀.name)).getD g₀) = some f' := by
    rw [← hg']; exact hg
  obtain ⟨g₀, hg₀, rfl⟩ := Option.map_eq_some_iff.mp hg''
  have hname : g₀.name = g := by
    have := List.find?_some hg₀
    simpa using this
  have hup := update_map_func hn pre hg₀
  simp only [find_map_name hn', hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨g₀, hup, hrefl g₀⟩
  | some f =>
    rw [hf] at hup
    exact ⟨p f, hup, hsim f (List.mem_of_find?_eq_some hf)⟩

/-- A hop at the relation `Rel.eqSubV`, the functions listed in the section. -/
theorem secV {S' : HSection} {pre : List HFunc} {p p' : HFunc → HFunc} (hn : ∀ f, (p f).name = f.name)
    (hn' : ∀ f, (p' f).name = f.name) (hsim : ∀ f ∈ pre, ∀ I, FuncSimV S'.ctx I (p' f) (p f)) :
    H.SecRefines (S'.update (pre.map p)) (S'.update (pre.map p')) :=
  H.SecRefines.ofIfTrue (secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun _ _ hg =>
    (update_funcs (P := fun a b => ∀ I, FuncSimV S'.ctx I a b) hn hn'
      (fun g I => FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) g)) hsim hg).imp
      fun _ h => ⟨h.1, fun I _ => h.2 I⟩)

/-- A hop at the relation `Rel.eqSubVO`, the functions listed in the section: under any condition on the call, at an account
    that exists. -/
theorem secVO {Q : ExecutionEnv → Prop} {S' : HSection} {pre : List HFunc} {p p' : HFunc → HFunc}
    (hn : ∀ f, (p f).name = f.name) (hn' : ∀ f, (p' f).name = f.name)
    (hsim : ∀ f ∈ pre, ∀ I, FuncSimVO S'.ctx I (p' f) (p f)) :
    H.SecRefinesQ Q (S'.update (pre.map p)) (S'.update (pre.map p')) :=
  secRefinesQH_of_funcSimVO rfl rfl rfl rfl fun _ _ hg =>
    (update_funcs (P := fun a b => ∀ I, FuncSimVO S'.ctx I a b) hn hn'
      (fun g I => (FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) g)).toVO) hsim hg).imp
      fun _ h => ⟨h.1, fun I _ => h.2 I⟩

/-- A hop at the injection with private blocks, the functions listed in the section. -/
theorem secInj {S' : HSection} {pre : List HFunc} {p p' : HFunc → HFunc} (hn : ∀ f, (p f).name = f.name)
    (hn' : ∀ f, (p' f).name = f.name)
    (hsim : ∀ f ∈ pre, ∀ I, FuncSim (HLang S'.ctx I) (Rel.injW S'.ctx I) (p' f) (p f)) :
    H.SecRefines (S'.update (pre.map p)) (S'.update (pre.map p')) :=
  secRefinesH_of_funcSim (R := fun I => Rel.injW (S'.update (pre.map p)).ctx I)
    (fun _ _ => InjW.empty) (fun _ w => StRelW.init w)
    (fun I _ _ hh => Rel.injW_halt (S'.update (pre.map p)).ctx I hh) rfl rfl rfl rfl fun _ _ hg =>
    (update_funcs (P := fun a b => ∀ I, FuncSim (HLang S'.ctx I) (Rel.injW S'.ctx I) a b) hn hn'
      (fun g I => FuncSim.refl (fundInjW S'.ctx I) g) hsim hg).imp fun _ h => ⟨h.1, fun I => h.2 I _⟩

/-- The function `st f f'` where the section has a function `f'` other than `f`, else `f`. -/
def pick (S' : HSection) (st : HFunc → HFunc → HFunc) (f : HFunc) : HFunc :=
  match S'.module.func? f.name with
  | some f' => if f' = f then f else st f f'
  | none => f

theorem pick_name {S' : HSection} {st : HFunc → HFunc → HFunc} (hst : ∀ f f', (st f f').name = f.name) (f : HFunc) :
    (pick S' st f).name = f.name := by
  unfold pick
  split
  · split <;> simp [hst]
  · rfl

/-- `pick` of the first function is the function. -/
theorem pick_fst (S' : HSection) (f : HFunc) : pick S' (fun f _ => f) f = f := by
  unfold pick
  split
  · split <;> rfl
  · rfl

/-- Each function `pre` lists is the function of its name in `S'`, or `S'`'s is a pair `ok` accepts. -/
def secOk (ok : HFunc → HFunc → Bool) (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || ok f f'

/-- Where `secOk` accepts, the picks of two stages of the pairs are related as the stages are, and a function as itself. -/
theorem pick_rel {ok : HFunc → HFunc → Bool} {S' : HSection} {pre : List HFunc} (h : secOk ok S' pre = true)
    {st st' : HFunc → HFunc → HFunc} {P : HFunc → HFunc → Prop} (hrefl : ∀ g, P g g)
    (hst : ∀ f f', ok f f' = true → P (st f f') (st' f f')) : ∀ f ∈ pre, P (pick S' st f) (pick S' st' f) := by
  intro f hf
  have hok := List.all_eq_true.mp h f hf
  unfold pick
  cases hl : S'.module.func? f.name with
  | none => rw [hl] at hok; cases hok
  | some f' =>
    rw [hl] at hok
    dsimp only
    by_cases hff : f' = f
    · simp only [hff, ↓reduceIte]
      exact hrefl f
    · simp only [hff, ↓reduceIte]
      exact hst f f' ((Bool.or_eq_true_iff.1 hok).resolve_left (by simpa using hff))

/-- The hops after the first (`secSound`, `secSoundO`): at the injection with private blocks (`st₃ f f'` refines `st₂ f f'`),
    then the dead code check (`f'` against `st₃ f f'`). -/
theorem secTail {ok : HFunc → HFunc → Bool} {S' : HSection} {pre : List HFunc} (st₂ st₃ : HFunc → HFunc → HFunc)
    (hn₂ : ∀ f f', (st₂ f f').name = f.name) (hn₃ : ∀ f f', (st₃ f f').name = f.name)
    (hI : ∀ f f', ok f f' = true → ∀ I, FuncSim (HLang S'.ctx I) (Rel.injW S'.ctx I) (st₃ f f') (st₂ f f'))
    (hN : ∀ f f', ok f f' = true → AdceNorm.checkFunc S'.module.structs S'.module.globals (st₃ f f') f' = true)
    (h : secOk ok S' pre = true) : H.SecRefines (S'.update (pre.map (pick S' st₂))) S' := by
  refine (secInj (pick_name hn₂) (pick_name hn₃)
    (pick_rel (P := fun a b => ∀ I, FuncSim (HLang S'.ctx I) (Rel.injW S'.ctx I) a b) h
      (fun g I => FuncSim.refl (fundInjW S'.ctx I) g) hI)).trans
    (AdceNorm.secCheckUpdate_sound (List.all_eq_true.mpr fun f₃ hf₃ => ?_))
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf₃
  have hok := List.all_eq_true.mp h f hf
  simp only [pick_name hn₃]
  unfold pick
  cases hl : S'.module.func? f.name with
  | none => rw [hl] at hok; cases hok
  | some f' =>
    rw [hl] at hok
    dsimp only
    by_cases hff : f' = f
    · simp [hff]
    · simp only [hff, ↓reduceIte]
      exact Bool.or_eq_true_iff.2 (.inr (hN f f' ((Bool.or_eq_true_iff.1 hok).resolve_left (by simpa using hff))))

/-- A checker `ok` of the pairs of a section that each pass through hops at `Rel.eqSubV` (the output's `st₂ f f'` refines
    `f`), at the injection with private blocks (`st₃ f f'` refines `st₂ f f'`), and the dead code check (`f'` against
    `st₃ f f'`): the section with the listed functions put back is refined by `S'`, where each is `S'`'s or a pair `ok` accepts. -/
theorem secSound {S' : HSection} {pre : List HFunc} (ok : HFunc → HFunc → Bool) (st₂ st₃ : HFunc → HFunc → HFunc)
    (hn₂ : ∀ f f', (st₂ f f').name = f.name) (hn₃ : ∀ f f', (st₃ f f').name = f.name)
    (hV : ∀ f f', ok f f' = true → ∀ I, FuncSimV S'.ctx I (st₂ f f') f)
    (hI : ∀ f f', ok f f' = true → ∀ I, FuncSim (HLang S'.ctx I) (Rel.injW S'.ctx I) (st₃ f f') (st₂ f f'))
    (hN : ∀ f f', ok f f' = true → AdceNorm.checkFunc S'.module.structs S'.module.globals (st₃ f f') f' = true)
    (h : pre.all (fun f => match S'.module.func? f.name with
      | none => false
      | some f' => decide (f' = f) || ok f f') = true) :
    H.SecRefines (S'.update pre) S' := by
  have h₁ := secV (S' := S') (pre := pre) (p := pick S' fun f _ => f) (p' := pick S' st₂) (pick_name fun _ _ => rfl)
    (pick_name hn₂) (pick_rel (P := fun a b => ∀ I, FuncSimV S'.ctx I a b) h
      (fun g I => FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) g)) hV)
  rw [show pre.map (pick S' fun f _ => f) = pre from List.map_id'' (pick_fst S') pre] at h₁
  exact h₁.trans (secTail st₂ st₃ hn₂ hn₃ hI hN h)

/-- `secSound` with the first hops at `Rel.eqSubVO`: the refinement holds at an account that exists, under any condition. -/
theorem secSoundO {Q : ExecutionEnv → Prop} {S' : HSection} {pre : List HFunc} (ok : HFunc → HFunc → Bool)
    (st₂ st₃ : HFunc → HFunc → HFunc)
    (hn₂ : ∀ f f', (st₂ f f').name = f.name) (hn₃ : ∀ f f', (st₃ f f').name = f.name)
    (hV : ∀ f f', ok f f' = true → ∀ I, FuncSimVO S'.ctx I (st₂ f f') f)
    (hI : ∀ f f', ok f f' = true → ∀ I, FuncSim (HLang S'.ctx I) (Rel.injW S'.ctx I) (st₃ f f') (st₂ f f'))
    (hN : ∀ f f', ok f f' = true → AdceNorm.checkFunc S'.module.structs S'.module.globals (st₃ f f') f' = true)
    (h : secOk ok S' pre = true) :
    H.SecRefinesQ Q (S'.update pre) S' := by
  have h₁ := secVO (Q := Q) (S' := S') (pre := pre) (p := pick S' fun f _ => f) (p' := pick S' st₂)
    (pick_name fun _ _ => rfl) (pick_name hn₂)
    (pick_rel (P := fun a b => ∀ I, FuncSimVO S'.ctx I a b) h
      (fun g I => (FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) g)).toVO) hV)
  rw [show pre.map (pick S' fun f _ => f) = pre from List.map_id'' (pick_fst S') pre] at h₁
  exact h₁.trans (secTail st₂ st₃ hn₂ hn₃ hI hN h).toIf.toQ

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals f f'

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {Q : ExecutionEnv → Prop} {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefinesQ Q (S'.update pre) S' :=
  secSoundO (checkFunc S'.module.structs S'.module.globals) (stage2 S'.module.structs) (stage3 S'.module.structs)
    (stage2_name _) (stage3_name _) (fun _ _ hc I => hopV hc S'.ctx I rfl rfl) (fun _ _ hc I => hopInj hc S'.ctx I rfl)
    (fun _ _ hc => (checkFunc_spec hc).2.2.2.2.2.2.2) h

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'` under the conditions of
    the frame, when `checkUpdate` accepts them.  Of the conditions it uses only the code owner's account (a store's value
    forwarded to a load), no fact about the calldata or the code. -/
theorem checkUpdate_sound (rc ic : ByteArray) {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefinesQ rc ic ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefinesQ.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why `checkFunc` fails: the first hop that is refused. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  let RM := MemFwd.memHint f
  let Lm := MemFwd.fwdList f f' RM
  let f₀ := mapFunc Lm f
  let RS := StoFwd.stoHint true f₀
  let Ls := StoFwd.fwdList true f₀ f' RS
  let g := mapFunc Ls f₀
  let R := availHint structs g
  let L := StoFwd.resolve (fwdListFrom structs g f' R)
  let f₁ := stage2With L (Ls ++ Lm) g
  let f₂ := LsCover.dropCov structs f₁ f'
  let f₂s := StoDead.dropSto f₂ f'
  let D := deadVals structs f₂s f'
  let f₃ := dropStores D f₂s f'
  if !hPre f then some "the input is not in strict SSA form"
  else if !MemFwd.hintOk f RM then some "the memory load facts claimed at the entry of a block are not inductive"
  else if !locatedB f Lm then some "a merged memory load's value is not in scope at the load"
  else if !hPre f₀ then some "the input with merged memory loads aliased is not in strict SSA form"
  else if !StoFwd.hintOk true f₀ RS then some "the storage facts claimed at the entry of a block are not inductive"
  else if !locatedB f₀ Ls then some "a forwarded storage load's value is not in scope at the load"
  else if !hPre g then some "the input with forwarded storage loads aliased is not in strict SSA form"
  else if !hintOk structs g R then some "the facts claimed at the entry of a block are not inductive"
  else if !locatedB g L then some "a forwarded load's value is not in scope at the load"
  else
    ((Cfg.AdceH.whyFunc structs globals (mapFunc L g) f₁).map fun w => s!"forwarded loads: {w}") <|>
      ((LsCover.whyCov structs f₁ f₂).map fun w => s!"overwritten memzeros: {w}") <|>
      (if StoDead.deadOk f₂ f₂s then none
        else some "storage stores: a store the output lacks is not overwritten in its block before the slot may be read") <|>
      (if deadOk structs D f₂s f₃ then none
        else some "stores: a store the output lacks is not into a private root nothing reads, or the output keeps a store there") <|>
      ((AdceNorm.whyFunc structs globals f₃ f').map fun w => s!"dead code: {w}")

end Fe.Sonatina.Stage3.Place.LoadStore
