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
   claimed at the block's entry, `availHint`, which `hintOk` checks inductive over the edges; a call or a write the scan cannot
   read keeps the facts at the private roots none of its operands is derived from, `privRoots`, computed once; chains resolved,
   `StoFwd.resolve`: a load forwarded to another forwarded load's result gets that load's value) replaced by the fact's value in
   their uses (`mapFunc L g`, the aliases of `AliasGen`, a refinement at `Rel.eqSubV`: `LsFwd.fwdSim`);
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

/-! ## Soundness of one function -/

theorem fwdWf {c : H.Ctx} {g f' : HFunc} (hP : hPre g = true)
    (hL : locatedB g (StoFwd.resolve (fwdList c.structs g f')) = true) :
    FwdWf c g (privRoots c.structs g) [] (availHint c.structs g (privRoots c.structs g))
      (StoFwd.resolve (fwdList c.structs g f')) :=
  fwdWf_chain hP (locatedB_sound hP hL) fun _ _ hl => StoFwd.resolve_spec hl

theorem checkFunc_spec {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) :
    (memOfPair f f' = [] ∨ hPre f = true ∧ MemFwd.hintOk f (MemFwd.memHint f) = true ∧ locatedB f (memOfPair f f') = true) ∧
      (stoOfPair f f' = [] ∨ hPre (stage0m f f') = true ∧
        StoFwd.hintOk true (stage0m f f') (StoFwd.stoHint true (stage0m f f')) = true ∧
        locatedB (stage0m f f') (stoOfPair f f') = true) ∧
      (fwdOfPair structs f f' = [] ∨ hPre (stage0 f f') = true ∧
        hintOk structs (stage0 f f') (privRoots structs (stage0 f f'))
          (availHint structs (stage0 f f') (privRoots structs (stage0 f f'))) = true ∧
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
  have hR : availHintFast (stage0 f f') (DomScope.of (stage0 f f')) (accessM structs (stage0 f f').defMap)
      (rootOfM structs (stage0 f f').defMap) (inPriv (privRootsM structs (stage0 f f').defMap (stage0 f f'))) =
      availHint structs (stage0 f f') (privRoots structs (stage0 f f')) := rfl
  rw [hR] at h
  have hL : StoFwd.resolve (fwdListFrom structs (stage0 f f') f' (privRootsM structs (stage0 f f').defMap (stage0 f f'))
      (availHint structs (stage0 f f') (privRoots structs (stage0 f f')))) = fwdOfPair structs f f' := rfl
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
    · exact (fwdSim hPg (LsFacts.privRoots_ok hPg) hR (fwdWf hPg hL)).toVO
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

private theorem secRefines_singleton_adceNorm {S' : HSection} {f₃ f' : HFunc}
    (hfn : S'.module.func? f₃.name = some f')
    (hsim : ∀ I, FuncSim (HLang (S'.update [f₃]).ctx I) (Rel.injLeSub (S'.update [f₃]).ctx I) f' f₃) :
    H.SecRefines (S'.update [f₃]) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.injLeSub (S'.update [f₃]).ctx I)
    (fun _ _ => Inj.empty) (fun _ w => StRelH.init_le w)
    (fun I _ _ hh => Rel.injLeSub_halt (S'.update [f₃]).ctx I hh) rfl rfl rfl rfl fun g g' hg => ?_
  have hname : g'.name = g := by simpa using List.find?_some hg
  have hup : (S'.update [f₃]).module.func? g = some (([f₃].find? (·.name == g)).getD g') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  by_cases heq : f₃.name = g
  · subst heq
    have hgg : g' = f' := Option.some.inj (hg.symm.trans hfn)
    subst hgg
    simp only [List.find?_cons, beq_self_eq_true, Option.getD_some] at hup
    exact ⟨f₃, hup, fun I => hsim I _⟩
  · have hbf : (f₃.name == g) = false := beq_false_of_ne heq
    simp only [List.find?_cons, hbf, List.find?_nil, Option.getD_none] at hup
    exact ⟨g', hup, fun I => FuncSim.refl (fundInjLeSub (S'.update [f₃]).ctx I) g' _⟩

private theorem adceNorm_of_check {structs : List (String × List Ty)} {globals : List HGlobal}
    {f₃ f' : HFunc} {doms3 : List Steps.DomTree}
    (h : (if doms3.isEmpty then Cfg.AdceNorm.checkFunc structs globals f₃ f'
      else Cfg.AdceNorm.checkFuncWithDom structs globals doms3 f₃ f') = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.injLeSub c I) f' f₃ := by
  cases doms3 with
  | nil => exact Cfg.AdceNorm.checkFunc_sound h c I hc hg
  | cons d ds => exact Cfg.AdceNorm.checkFuncWithDom_sound h c I hc hg

private theorem secVO_singleton {Q : ExecutionEnv → Prop} {S' : HSection} {f g : HFunc}
    (hname : g.name = f.name) (hsim : ∀ I, FuncSimVO S'.ctx I g f) :
    H.SecRefinesQ Q (S'.update [f]) (S'.update [g]) := by
  have h1 := secVO (Q := Q) (S' := S') (pre := [f]) (p := id)
    (p' := fun x => if x.name = f.name then g else x)
    (fun _ => rfl) (fun x => by split <;> simp_all)
    (fun x hx I => by
      simp only [List.mem_singleton] at hx; subst hx
      simp only [↓reduceIte, id_eq]; exact hsim I)
  simpa using h1

private theorem secInj_singleton {S' : HSection} {f g : HFunc}
    (hname : g.name = f.name) (hsim : ∀ I, FuncSim (HLang S'.ctx I) (Rel.injW S'.ctx I) g f) :
    H.SecRefines (S'.update [f]) (S'.update [g]) := by
  have h1 := secInj (S' := S') (pre := [f]) (p := id)
    (p' := fun x => if x.name = f.name then g else x)
    (fun _ => rfl) (fun x => by split <;> simp_all)
    (fun x hx I => by
      simp only [List.mem_singleton] at hx; subst hx
      simp only [↓reduceIte, id_eq]; exact hsim I)
  simpa using h1

/-- Soundness of witness-verified `LoadStore.checkWitness` for a single function update `[f]` in section `S'`. -/
theorem checkWitness_sound {Q : ExecutionEnv → Prop} {S' : HSection} {f f' : HFunc}
    {RM : MemFwd.Entry} {RS : StoFwd.Entry} {R : Entry} {doms3 : List Steps.DomTree}
    (hfn : S'.module.func? f.name = some f')
    (h : checkWitness S'.module.structs S'.module.globals f f' RM RS R doms3 = true) :
    H.SecRefinesQ Q (S'.update [f]) S' := by
  unfold checkWitness at h
  dsimp only at h
  generalize hLm : MemFwd.fwdList f f' RM = Lm at h
  generalize hf₀ : (if Lm.isEmpty then f else mapFuncM Lm f) = f₀ at h
  have hLs_eq : (if StoFwd.hasStoLoad f₀ then
      StoFwd.resolve ((StoFwd.fwdListBK true f₀ f'
        (if StoFwd.hasStoLoad f₀ then f₀.tyMap else .empty)
        (if StoFwd.hasStoLoad f₀ then
          StoFwd.classFixM (if StoFwd.hasStoLoad f₀ then f₀.tyMap else .empty) f₀
            (f₀.blocks.foldl (fun n b => n + b.body.length) 1) .empty
        else .empty) RS).map fun p => (p.1, p.2.1)) else []) = StoFwd.fwdList true f₀ f' RS := by
    cases hst : StoFwd.hasStoLoad f₀ with
    | false => simp [StoFwd.fwdList, StoFwd.fwdListB, hst, StoFwd.resolve, StoFwd.chainOk]
    | true => simp [StoFwd.fwdList, StoFwd.fwdListB, hst]
  generalize hLs : (if StoFwd.hasStoLoad f₀ then
      StoFwd.resolve ((StoFwd.fwdListBK true f₀ f'
        (if StoFwd.hasStoLoad f₀ then f₀.tyMap else .empty)
        (if StoFwd.hasStoLoad f₀ then
          StoFwd.classFixM (if StoFwd.hasStoLoad f₀ then f₀.tyMap else .empty) f₀
            (f₀.blocks.foldl (fun n b => n + b.body.length) 1) .empty
        else .empty) RS).map fun p => (p.1, p.2.1)) else []) = Ls at h hLs_eq
  generalize hg : (if Ls.isEmpty then f₀ else mapFuncM Ls f₀) = g at h
  generalize hL : StoFwd.resolve (fwdListFrom S'.module.structs g f' (privRootsM S'.module.structs g.defMap g) R) = L at h
  generalize hf₁ : stage2With L (Ls ++ Lm) g = f₁ at h
  generalize hf₂ : LsCover.dropCov S'.module.structs f₁ f' = f₂ at h
  generalize hf₂s : StoDead.dropSto f₂ f' = f₂s at h
  generalize hD : deadVals S'.module.structs f₂s f' = D at h
  generalize hf₃ : dropStores D f₂s f' = f₃ at h
  have hf₀_eq : f₀ = mapFunc Lm f := by
    rw [← hf₀, mapFuncM_eq]
    cases Lm <;> simp [mapFunc_nil]
  have hg_eq : g = mapFunc Ls f₀ := by
    rw [← hg, mapFuncM_eq]
    cases Ls <;> simp [mapFunc_nil]
  have hf₀_name : f₀.name = f.name := by rw [hf₀_eq]; rfl
  have hg_name : g.name = f.name := by rw [hg_eq]; exact hf₀_name
  have hf₂s_name : f₂s.name = f.name := by
    rw [← hf₂s, StoDead.dropSto_name, ← hf₂, LsCover.dropCov_name, ← hf₁, stage2With, dropDefs_name, mapFuncM_eq]
    exact hg_name
  have hf₃_name : f₃.name = f.name := by rw [← hf₃, dropStores_name, hf₂s_name]
  cases hna : (if doms3.isEmpty then Cfg.AdceNorm.checkFunc S'.module.structs S'.module.globals f₃ f'
      else Cfg.AdceNorm.checkFuncWithDom S'.module.structs S'.module.globals doms3 f₃ f') with
  | false => rw [hna] at h; simp at h
  | true =>
    rw [hna] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have href_adce : H.SecRefines (S'.update [f₃]) S' :=
      secRefines_singleton_adceNorm (hf₃_name.symm ▸ hfn)
        (fun I => adceNorm_of_check hna (S'.update [f₃]).ctx I rfl rfl)
    have buildRef :
        (∀ I, FuncSimVO S'.ctx I f₂s f) →
        (D = [] ∨ deadOk S'.module.structs D f₂s f₃ = true) →
        H.SecRefinesQ Q (S'.update [f]) S' := fun hvo hDok => by
      have href1 : H.SecRefinesQ Q (S'.update [f]) (S'.update [f₂s]) :=
        secVO_singleton hf₂s_name hvo
      have href2 : H.SecRefines (S'.update [f₂s]) (S'.update [f₃]) := by
        refine secInj_singleton (hf₃_name.trans hf₂s_name.symm) fun I => ?_
        rcases hDok with hDe | hD1
        · have : f₃ = f₂s := by rw [← hf₃, hDe, dropStores_nil]
          rw [this]; exact FuncSim.refl (fundInjW S'.ctx I) _
        · exact LsDeadSim.deadOk_sound hD1
      exact href1.trans (href2.trans href_adce).toIf.toQ
    by_cases hall : (Lm.isEmpty && Ls.isEmpty && L.isEmpty) = true
    · simp only [hall, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
      obtain ⟨⟨h2b, h2c⟩, h3⟩ := h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hall
      obtain ⟨⟨hLmE, hLsE⟩, hLE⟩ := hall
      have hf₁_eq : f₁ = f := by
        rw [← hf₁, stage2With, hLE, hLsE, hLmE, List.nil_append, List.nil_append, dropDefs_nil, mapFuncM_eq, mapFunc_nil, hg_eq, hLsE, mapFunc_nil, hf₀_eq, hLmE, mapFunc_nil]
      refine buildRef (fun I => ?_) h3
      have s2b : FuncSimVO S'.ctx I f₂ f₁ := by
        rcases h2b with heq | hC
        · rw [heq]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) _)).toVO
        · exact (LsCover.covSim hC).toVO
      have s2c : FuncSimVO S'.ctx I f₂s f₂ := by
        rcases h2c with heq | hS
        · rw [heq]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) _)).toVO
        · exact (FuncSim.ofEqSub (StoDead.deadSim hS S'.ctx I)).toVO
      rw [← hf₁_eq]
      exact FuncSimVO.trans s2c s2b
    · simp only [hall, Bool.false_eq_true, ↓reduceIte, DomScope.of, Bool.and_eq_true, Bool.or_eq_true,
        List.isEmpty_iff, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨h0m, h0⟩, h1⟩, h2⟩, h2b⟩, h2c⟩, h3⟩ := h
      have hdom0m : f₀.dom = f.dom := by rw [hf₀_eq]; exact ImmFold.dom_mapFunc _ f
      have hdom0 : g.dom = f.dom := by rw [hg_eq]; exact (ImmFold.dom_mapFunc _ _).trans hdom0m
      have hdom2 : (mapFunc L g).dom = f.dom := (ImmFold.dom_mapFunc _ _).trans hdom0
      have hS₀ : (if Lm = [] then (⟨f.skel, Steps.defsOf f.skel, Steps.domTree f.skel⟩ : DomScope)
          else DomScope.ofWithDom f₀ (Steps.domTree f.skel)) = DomScope.of f₀ := by
        cases Lm with
        | nil =>
          simp only [↓reduceIte]
          have : f₀ = f := by simp [hf₀_eq, mapFunc_nil]
          rw [this]; rfl
        | cons _ _ =>
          simp only [List.cons_ne_nil, ↓reduceIte, DomScope.ofWithDom, DomScope.of]
          exact congrArg (DomScope.mk _ _) hdom0m.symm
      have hSg : (if Ls = [] then (if Lm = [] then (⟨f.skel, Steps.defsOf f.skel, Steps.domTree f.skel⟩ : DomScope)
          else DomScope.ofWithDom f₀ (Steps.domTree f.skel))
          else DomScope.ofWithDom g (Steps.domTree f.skel)) = DomScope.of g := by
        rw [hS₀]
        cases Ls with
        | nil =>
          simp only [↓reduceIte]
          have : g = f₀ := by simp [hg_eq, mapFunc_nil]
          rw [this]
        | cons _ _ =>
          simp only [List.cons_ne_nil, ↓reduceIte, DomScope.ofWithDom, DomScope.of]
          exact congrArg (DomScope.mk _ _) hdom0.symm
      refine buildRef (fun I => ?_) h3
      have s0m : FuncSimVO S'.ctx I f₀ f := by
        rcases h0m with hem | ⟨⟨hP, hRM⟩, hLmOk⟩
        · have : f₀ = f := by simp [hf₀_eq, hem, mapFunc_nil]
          rw [this]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) _)).toVO
        · rw [hf₀_eq, ← hLm]
          exact (MemFwd.fwdSim hP hRM (MemFwd.fwdWf_of hP (hLm ▸ locatedBM_sound hP hLmOk))).toVO
      have s0 : FuncSimVO S'.ctx I g f₀ := by
        by_cases hem : Ls = []
        · have : g = f₀ := by simp [hg_eq, hem, mapFunc_nil]
          rw [this]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) _)).toVO
        · rcases h0 with hem' | ⟨⟨hP0, hRS⟩, hLsOk⟩
          · exact absurd hem' hem
          · rw [hS₀] at hP0 hRS hLsOk
            have hst : StoFwd.hasStoLoad f₀ = true := by
              cases hst' : StoFwd.hasStoLoad f₀ with
              | true => rfl
              | false => simp [hst'] at hLs; exact absurd hLs hem
            simp only [hst, ↓reduceIte] at hRS
            have hRS' : StoFwd.hintOk true f₀ RS = true := hRS
            rw [hg_eq, hLs_eq]
            exact StoFwd.fwdSim hP0 hRS' (StoFwd.fwdWf_of hP0 (hLs_eq ▸ locatedBM_sound hP0 hLsOk))
      have s1 : FuncSimVO S'.ctx I (mapFunc L g) g := by
        rcases h1 with hem | ⟨⟨hPg, hROk⟩, hLOk⟩
        · rw [hem, mapFunc_nil]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) _)).toVO
        · rw [hSg] at hPg hROk hLOk
          dsimp only [DomScope.of] at hPg hROk hLOk
          have hR' : hintOk S'.ctx.structs g (privRoots S'.ctx.structs g) R = true := hROk
          have hLwf : FwdWf S'.ctx g (privRoots S'.ctx.structs g) [] R L := by
            refine fwdWf_chain (c := S'.ctx) (P := privRoots S'.ctx.structs g) (X := []) (R := R)
              (rm := fun y => !f'.ids.contains y) hPg (locatedBM_sound hPg hLOk) fun v o hl => ?_
            rw [← hL] at hl ⊢
            exact StoFwd.resolve_spec hl
          exact (fwdSim hPg (LsFacts.privRoots_ok hPg) hR' hLwf).toVO
      have s2 : FuncSimVO S'.ctx I f₁ (mapFunc L g) := by
        rw [mapFuncM_eq, Cfg.AdceH.checkFuncWithDom_eq hdom2.symm] at h2
        exact (FuncSim.ofEqSub (Cfg.AdceH.checkFunc_sound h2 S'.ctx I rfl rfl)).toVO
      have s2b : FuncSimVO S'.ctx I f₂ f₁ := by
        rcases h2b with heq | hC
        · rw [heq]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) _)).toVO
        · exact (LsCover.covSim hC).toVO
      have s2c : FuncSimVO S'.ctx I f₂s f₂ := by
        rcases h2c with heq | hS
        · rw [heq]; exact (FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) _)).toVO
        · exact (FuncSim.ofEqSub (StoDead.deadSim hS S'.ctx I)).toVO
      exact FuncSimVO.trans s2c (FuncSimVO.trans s2b (FuncSimVO.trans s2 (FuncSimVO.trans s1 (FuncSimVO.trans s0 s0m))))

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
  let P := privRoots structs g
  let R := availHint structs g P
  let L := StoFwd.resolve (fwdListFrom structs g f' P R)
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
  else if !hintOk structs g P R then some "the facts claimed at the entry of a block are not inductive"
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
