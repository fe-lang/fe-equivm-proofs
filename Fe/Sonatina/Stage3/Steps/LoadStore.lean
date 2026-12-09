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
   read keeps the facts at the private roots none of its operands is derived from, `privRoots`, computed once) replaced by the
   fact's value in their uses (`mapFunc L g`, the aliases of `AliasGen`, a refinement at `Rel.eqSubV`: `LsFwd.fwdSim`);
2. the loads of hops 0m, 0 and 1 removed (`AdceH.checkFunc`, at `Rel.eqSub`);
2b. the `memzero`s `f'` lacks that the statements after them in their block rewrite before memory can be read (the zero-fill of
   a buffer the stores after it fill), and the `memzero`s of no bytes, removed (`LsCover.covOk`, at `Rel.eqSub`: `LsCover.covSim`);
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
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)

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

/-- The memory loads of the function after hop 0 that `f'` lacks and the scan forwards, with the values. -/
def fwdOfPair (structs : List (String × List Ty)) (f f' : HFunc) : List (Nat × Operand) := fwdList structs (stage0 f f') f'

/-- After hops 1 and 2, from the function `g` after hop 0, with the forwarded memory loads `L` and the loads `Ls` the hops
    before forward. -/
def stage2With (L Ls : List (Nat × Operand)) (g : HFunc) : HFunc := dropDefs (L ++ Ls) (mapFunc L g)

/-- After hops 0m to 2b. -/
def stage2b (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  LsCover.dropCov (stage2With (fwdOfPair structs f f') (stoOfPair f f' ++ memOfPair f f') (stage0 f f')) f'

/-- After hops 0m to 2c. -/
def stage2 (structs : List (String × List Ty)) (f f' : HFunc) : HFunc := StoDead.dropSto (stage2b structs f f') f'

/-- The values of the write-only roots of the function after hop 2c. -/
def deadOf (structs : List (String × List Ty)) (f f' : HFunc) : List Nat := deadVals structs (stage2 structs f f')

/-- After hop 3. -/
def stage3 (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  dropStores (deadOf structs f f') (stage2 structs f f') f'

theorem stage2_name (structs : List (String × List Ty)) (f f' : HFunc) : (stage2 structs f f').name = f.name := rfl

theorem stage3_name (structs : List (String × List Ty)) (f f' : HFunc) : (stage3 structs f f').name = f.name := rfl

/-! ## The check -/

/-- Each entry of `L` is the result of a statement of `f`, and its value, if it is one, is in scope there. -/
def locatedB (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let D := Steps.defsOf f.skel
  L.all fun p => f.blocks.any fun b => b.body.zipIdx.any fun q =>
    q.1.dsts.any (·.1 == p.1) && Steps.useOk D f.dom b.id q.2 p.2

theorem locatedB_sound {f : HFunc} {L : List (Nat × Operand)} (hP : hPre f = true) (h : locatedB f L = true) :
    AliasGen.LocatedDef f L := fun v o hl => by
  have hm := Steps.mem_of_lookup hl
  have h1 := List.all_eq_true.mp h (v, o) hm
  obtain ⟨b, hbm, h2⟩ := List.any_eq_true.mp h1
  obtain ⟨⟨s, k⟩, hsk, h3⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h3
  obtain ⟨⟨d, hd, hdv⟩, hu⟩ := h3
  refine ⟨b.id, k, b, s, MemLeg.hblock?_of_mem hP hbm, List.mem_zipIdx_iff_getElem?.mp hsk,
    List.mem_map.mpr ⟨d, hd, hdv⟩, fun x hx => ?_⟩
  subst hx
  exact Steps.useOk_sound (DefinedH.hPre_ids hP) hu

/-- `checkFunc` with the private roots `P` of the function after hop 0 and the facts `R` claimed at the entry of each of its
    blocks (each found once: `availHint` is the costly part of the planner).  Sound when `P` is `privRoots` of that function,
    as `checkFunc` passes it. -/
def checkFuncFrom (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) (P : Steps.NatMap Unit)
    (R : Entry) : Bool :=
  let RM := MemFwd.memHint f
  let Lm := MemFwd.fwdList f f' RM
  let f₀ := mapFunc Lm f
  let RS := StoFwd.stoHint true f₀
  let Ls := StoFwd.fwdList true f₀ f' RS
  let g := mapFunc Ls f₀
  let L := fwdListFrom structs g f' P R
  let f₁ := stage2With L (Ls ++ Lm) g
  let f₂ := LsCover.dropCov f₁ f'
  let f₂s := StoDead.dropSto f₂ f'
  let D := deadVals structs f₂s
  let f₃ := dropStores D f₂s f'
  hPre f && MemFwd.hintOk f RM && locatedB f Lm && hPre f₀ && StoFwd.hintOk true f₀ RS && locatedB f₀ Ls && hPre g &&
    hintOk structs g P R && locatedB g L && Cfg.AdceH.checkFunc structs globals (mapFunc L g) f₁ && LsCover.covOk f₁ f₂ &&
    StoDead.deadOk f₂ f₂s && deadOk structs D f₂s f₃ && Cfg.AdceNorm.checkFunc structs globals f₃ f'

/-- `f'` is `f` with memory loads merged with an earlier load of the same address aliased (hop 0m), forwarded storage loads
    aliased (0), forwarded memory loads aliased (1), all three removed (2), then overwritten `memzero`s (2b), then overwritten
    storage stores (2c), then dead stores (3), then dead code (4); the facts claimed at the entry of each block are inductive. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  let g := stage0 f f'
  let P := privRoots structs g
  checkFuncFrom structs globals f f' P (availHint structs g P)

/-! ## Soundness of one function -/

theorem fwdWf {c : H.Ctx} {g f' : HFunc} (hP : hPre g = true) (hL : locatedB g (fwdList c.structs g f') = true) :
    FwdWf c g (privRoots c.structs g) [] (availHint c.structs g (privRoots c.structs g)) (fwdList c.structs g f') :=
  fwdWf_of hP (locatedB_sound hP hL)

theorem checkFunc_spec {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) :
    hPre f = true ∧ MemFwd.hintOk f (MemFwd.memHint f) = true ∧ locatedB f (memOfPair f f') = true ∧
      hPre (stage0m f f') = true ∧
      StoFwd.hintOk true (stage0m f f') (StoFwd.stoHint true (stage0m f f')) = true ∧
      locatedB (stage0m f f') (stoOfPair f f') = true ∧
      hPre (stage0 f f') = true ∧
      hintOk structs (stage0 f f') (privRoots structs (stage0 f f'))
        (availHint structs (stage0 f f') (privRoots structs (stage0 f f'))) = true ∧
      locatedB (stage0 f f') (fwdOfPair structs f f') = true ∧
      Cfg.AdceH.checkFunc structs globals (mapFunc (fwdOfPair structs f f') (stage0 f f'))
        (stage2With (fwdOfPair structs f f') (stoOfPair f f' ++ memOfPair f f') (stage0 f f')) = true ∧
      LsCover.covOk (stage2With (fwdOfPair structs f f') (stoOfPair f f' ++ memOfPair f f') (stage0 f f'))
        (stage2b structs f f') = true ∧
      StoDead.deadOk (stage2b structs f f') (stage2 structs f f') = true ∧
      deadOk structs (deadOf structs f f') (stage2 structs f f') (stage3 structs f f') = true ∧
      Cfg.AdceNorm.checkFunc structs globals (stage3 structs f f') f' = true := by
  simp only [checkFunc, checkFuncFrom, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hm⟩, hlm⟩, hp0⟩, hs⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h0, hm, hlm, hp0, hs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Hops 0m to 2c: the output refines the input at the relation that carries pointer validity and the code owner's account. -/
theorem hopV {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSimVO c I (stage2 structs f f') f := by
  obtain ⟨hP, hRM, hLm, hP0, hRS, hLs, hPg, hR, hL, hA, hC, hS, -, -⟩ := checkFunc_spec h
  subst hc
  exact FuncSimVO.trans (FuncSim.ofEqSub (StoDead.deadSim hS c I)).toVO
    (FuncSimVO.trans (FuncSim.ofEqSub (LsCover.covSim hC c I)).toVO
      (FuncSimVO.trans (FuncSim.ofEqSub (Cfg.AdceH.checkFunc_sound hA c I rfl hg)).toVO
        (FuncSimVO.trans (fwdSim hPg (privRoots_ok hPg) hR (fwdWf hPg hL)).toVO
          (FuncSimVO.trans (StoFwd.fwdSim hP0 hRS (StoFwd.fwdWf_of hP0 (locatedB_sound hP0 hLs)))
            (MemFwd.fwdSim hP hRM (MemFwd.fwdWf_of hP (locatedB_sound hP hLm))).toVO))))

/-- Hop 3. -/
theorem hopInj {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) :
    FuncSim (HLang c I) (Rel.injW c I) (stage3 structs f f') (stage2 structs f f') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hD, -⟩ := checkFunc_spec h
  subst hc
  exact LsDeadSim.deadOk_sound hD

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
    (fun _ _ hc => (checkFunc_spec hc).2.2.2.2.2.2.2.2.2.2.2.2.2) h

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
  let L := fwdListFrom structs g f' P R
  let f₁ := stage2With L (Ls ++ Lm) g
  let f₂ := LsCover.dropCov f₁ f'
  let f₂s := StoDead.dropSto f₂ f'
  let D := deadVals structs f₂s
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
      ((LsCover.whyCov f₁ f₂).map fun w => s!"overwritten memzeros: {w}") <|>
      (if StoDead.deadOk f₂ f₂s then none
        else some "storage stores: a store the output lacks is not overwritten in its block before the slot may be read") <|>
      (if deadOk structs D f₂s f₃ then none
        else some "stores: a store the output lacks is not into a private root nothing reads, or the output keeps a store there") <|>
      ((AdceNorm.whyFunc structs globals f₃ f').map fun w => s!"dead code: {w}")

end Fe.Sonatina.Stage3.Place.LoadStore
