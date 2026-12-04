import Fe.Sonatina.Stage3.Steps.BranchPruneConst
import Fe.Sonatina.Stage3.Steps.GepFold
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Compose

/-!
# The folds of `sccp_fold` (`s3/sccp`)

Sonatina's `sccp` replaces a statement whose value it knows by the value: a statement computed from immediates is its constant
(`ImmFold.foldOf`: a binary operation, a comparison, `is_zero`, `zext`, `sext`, `trunc`, `bitcast` of immediates, and chains of them), a
comparison of a value with itself is a constant (`BranchPrune.selfOf`), and a `gep` with zero indices is a `bitcast` of its base
(`GepFold`).  The check of a pair `f`, `f₂` is three hops through functions it infers:

* **hop A** (`AliasGen`): the uses of each statement of `f` that `f₂` lacks and that folds are replaced by its constant.  The aliases
  `v ↦ imm w n` are in the order of the statements, each folding from the immediates and the aliases before it (`foldA`), and each is
  located at the statement that defines it (`WfA`); `foldClient` owes nothing but that the statement gives the constant, which its
  operands, read through the aliases (`AliasGen.stmt_agree`), give;
* **hop B** (`AdceH`): the statements that became dead are removed;
* **hop C** (`GepFold`): the `gep`s with zero indices that `f₂` has as `bitcast`s.
-/

namespace Fe.Sonatina.Stage3.Place.SccpAlias

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedDef AliasPoint same_stmt mem_of_idx completes_of_idx)
open Fe.Sonatina.Stage3.Place.BranchPrune (foldA foldA_dsts foldA_eq_none hstep_foldA)
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem)

/-! ## The aliases of a pair -/

/-- The aliases of a pair, in the order of the statements: each statement of `f` that `f₂` lacks and that folds, from immediates and
    the aliases before it. -/
def aliasesOf (f f₂ : HFunc) : List (Nat × Operand) :=
  f.blocks.foldl (fun L b => b.body.foldl (fun L s =>
    match s.dsts with
    | [(v, _)] =>
      if f₂.ids.contains v then L else
      match foldA L s with
      | some (v', w, n) => L ++ [(v', .imm w n)]
      | none => L
    | _ => L) L) []

/-- Each entry `v ↦ imm w n` of `L` is the constant of the statement of `f` that defines `v`. -/
def WfA (f : HFunc) (L : List (Nat × Operand)) : Prop :=
  ∀ (v : Nat) (o : Operand), L.lookup v = some o → ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (w n : Nat),
    f.block? b = some blk ∧ blk.body[k]? = some s ∧ foldA L s = some (v, w, n) ∧ o = .imm w n

def wfAB (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  L.all fun p => match p.2 with
    | .imm w n => f.blocks.any fun b => b.body.any fun s => foldA L s == some (p.1, w, n)
    | .var _ => false

theorem wfA_of_wfAB {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)} (h : wfAB f L = true) : WfA f L := by
  intro v o hl
  have hm : (v, o) ∈ L := Steps.mem_of_lookup hl
  have := List.all_eq_true.mp h (v, o) hm
  cases o with
  | var x => simp at this
  | imm w n =>
    simp only [List.any_eq_true, beq_iff_eq] at this
    obtain ⟨b, hbm, s, hsm, hf⟩ := this
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hsm
    exact ⟨b.id, k, b, s, w, n, hblock?_of_mem hP hbm, hk, hf, rfl⟩

/-! ## Hop A -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}

theorem WfA.locatedDef (hW : WfA f L) : LocatedDef f L := fun v o hl => by
  obtain ⟨b, k, blk, s, w, n, hb, hs, hf, rfl⟩ := hW v o hl
  obtain ⟨ty, hty⟩ := foldA_dsts hf
  exact ⟨b, k, blk, s, hb, hs, by simp [hty], fun x hx => by cases hx⟩

/-- The folds along a run: the client of the aliases, which owes nothing. -/
def foldClient (hP : hPre f = true) (hW : WfA f L) : AliasGen.Client f L c I where
  P _ _ _ := True
  stepOk _ _ _ _ _ _ _ := trivial
  stepCall _ _ _ _ _ _ _ := trivial
  hidStep hb hr hs hα _ hst hbv := by
    refine completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v o hl j hj => ?_
    obtain ⟨ba, ka, bk, sv, w, n, hbl, hsv, hf, rfl⟩ := hW v o hl
    obtain ⟨ty, hty⟩ := foldA_dsts hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
    have hvals := hstep_foldA hst hf (AliasGen.stmt_agree hP (hW.locatedDef.covered hP) hb hr hs hα)
    subst hvals
    obtain rfl : j = 0 := by
      rw [hty] at hj
      cases j with
      | zero => rfl
      | succ j => simp at hj
    exact ⟨.int w n, rfl, rfl⟩
  hidCall hb hr hs _ _ hsi hbv := by
    refine completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v o hl j hj => ?_
    obtain ⟨ba, ka, bk, sv, w, n, hbl, hsv, hf, rfl⟩ := hW v o hl
    obtain ⟨ty, hty⟩ := foldA_dsts hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
    rw [foldA_eq_none (fun op a b h => by rw [hsi] at h; cases h) (fun op a b h => by rw [hsi] at h; cases h)
      (fun a h => by rw [hsi] at h; cases h) (fun op a ty h => by rw [hsi] at h; cases h)] at hf
    cases hf
  Pb _ _ _ := True
  zero _ _ _ _ _ := trivial
  edge _ _ _ _ _ := trivial
  init _ _ := trivial

/-- Hop A: the statements that fold are replaced by their constants. -/
theorem foldSim (hP : hPre f = true) (hW : WfA f L) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  AliasGen.aliasSim_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (foldClient hP hW)

end sim

/-! ## The check -/

/-- `g` without the statements that define a value of `ks`. -/
def dropDefs (g : HFunc) (ks : List Nat) : HFunc :=
  { g with blocks := g.blocks.map fun b => { b with body := b.body.filter fun s => !(s.dsts.any fun d => ks.contains d.1) } }

/-- The check of a pair: hop A, the dead statements removed, and the `gep`s with zero indices made `bitcast`s. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f₂ : HFunc) : Bool :=
  hPre f &&
    let L := aliasesOf f f₂
    wfAB f L &&
      let g := mapFunc L f
      let fa := dropDefs g (L.map (·.1))
      AdceH.checkFunc structs globals g fa && GepFold.checkFunc structs fa f₂

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f₂ : HFunc}
    (h : checkFunc structs globals f f₂ = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f := by
  unfold checkFunc at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hP, hw, hA, hG⟩ := h
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (GepFold.checkFunc_sound hG c I hc)
    (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (AdceH.checkFunc_sound hA c I hc hg) (foldSim hP (wfA_of_wfAB hP hw) c I))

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

/-- Why `checkFunc` refuses the pair, as a short reason (nothing is proved about it). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f₂ : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else
    let L := aliasesOf f f₂
    if !wfAB f L then some "an alias is not the constant of the statement that defines it"
    else
      let g := mapFunc L f
      let fa := dropDefs g (L.map (·.1))
      if !AdceH.checkFunc structs globals g fa then
        some "a statement the output lacks is not a fold, or its value is still used"
      else if !GepFold.checkFunc structs fa f₂ then
        some "the output is not the input with the folds, the dead statements removed and the zero-index geps made bitcasts"
      else none

end Fe.Sonatina.Stage3.Place.SccpAlias
