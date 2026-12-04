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
* **hop B** (`Tunnel`): `f'` is `f₁ⱼ` without the blocks it no longer reaches, and the phis of a block it enters agree on the edges
  it has (`Cfg.checkTunnelH`).

Hop C, the phis left with one operand folded into it, is not here yet: a pair that needs it is refused.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem)

/-! ## What the pair decided -/

/-- The conditions the pass decided: `c ↦ imm 1 k` for each block where `f` has `br c nz z`, `nz ≠ z`, and `f'` has the `jump` to the
    target the value `k` of `c` takes (`k = 1` for `nz`).  A condition decided both ways makes no list. -/
def decideOf (f f' : HFunc) : Option (List (Nat × Operand)) :=
  f.blocks.foldlM (fun L b =>
    match b.term, (f'.block? b.id).map (·.term) with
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
  f.blocks.foldl (fun K b => b.body.foldl (fun K s => match foldK K s with
    | some e => K ++ [e]
    | none => K) K) []

/-- `KOk f K` as a check. -/
def kOkB (f : HFunc) (K : Konst) : Bool :=
  f.blocks.all (fun b => b.body.all fun s => K.all fun e => !(s.dsts.any (·.1 == e.1)) || foldK K s == some e) &&
    f.blocks.all (fun b => b.phis.all fun φ => K.all fun e => φ.dst != e.1) &&
    f.params.all fun p => K.all fun e => p.1 != e.1

/-- `WfD f K L` as a check: the statement that defines each decided condition folds to it. -/
def wfDB (f : HFunc) (K : Konst) (L : List (Nat × Operand)) : Bool :=
  L.all fun p => match p.2 with
    | .imm w n => f.blocks.any fun b => b.body.any fun s => foldK K s == some (p.1, w, n)
    | .var _ => false

/-- `f₁` with the terminators `f'` has where they are a branch on an immediate made the jump it takes. -/
def jumpsOf (f₁ f' : HFunc) : HFunc :=
  { f₁ with blocks := f₁.blocks.map fun b => match f'.block? b.id with
    | some b' => if BrConst.termOk b b'.term then { b with term := b'.term } else b
    | none => b }

/-- The check of a pair: `f'` is `f` with the branches the constants decide made jumps, the blocks that leaves unreachable removed
    and the phi entries of the predecessors that are gone dropped. -/
def checkFunc (f f' : HFunc) : Bool :=
  hPre f &&
    match decideOf f f' with
    | none => false
    | some L =>
      let K := constsOf f
      kOkB f K && wfDB f K L &&
        let f₁ := mapFunc L f
        let f₁j := jumpsOf f₁ f'
        BrConst.checkFunc f₁ f₁j && checkTunnelH f₁j f'

/-! ## Soundness -/

theorem kOk_of_kOkB {f : HFunc} {K : Konst} (h : kOkB f K = true) : KOk f K := by
  simp only [kOkB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hs, hp⟩, hq⟩ := h
  refine ⟨fun {b blk k s v w n} hb hsk hm hv => ?_, fun {b blk φ v w n} hb hφ hm => ?_, fun {p v w n} hp' hm => ?_⟩
  · have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
    have := hs blk hbm s (List.mem_of_getElem? hsk) (v, w, n) hm
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
    rcases this with h1 | h1
    · obtain ⟨d, hd, hdv⟩ := List.mem_map.mp hv
      exact absurd hdv (h1 d hd)
    · exact h1
  · have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
    have := hp blk hbm φ hφ (v, w, n) hm
    simpa using this
  · have := hq p hp' (v, w, n) hm
    simpa using this

theorem wfD_of_wfDB {f : HFunc} (hP : hPre f = true) {K : Konst} {L : List (Nat × Operand)} (h : wfDB f K L = true) :
    WfD f K L := by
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

/-- An accepted pair is a refinement. -/
theorem checkFunc_sound {f f' : HFunc} (h : checkFunc f f' = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  unfold checkFunc at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hP, h⟩ := h
  rcases hd : decideOf f f' with _ | L
  · rw [hd] at h; cases h
  rw [hd] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hk, hw⟩, hb, ht⟩ := h
  exact FuncSim.trans_eqWith (E₁ := Eq) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (tunnelH_funcSim ht c I)
    (FuncSim.trans_eqWith (E₁ := Eq) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (BrConst.brConst_funcSim hb c I)
      (constSim hP (kOk_of_kOkB hk) (wfD_of_wfDB hP hw) c I))

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc f f'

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
    · exact checkFunc_sound hc (S'.update pre).ctx I _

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
def whyFunc (f f' : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else match decideOf f f' with
    | none => some "a condition is decided both ways"
    | some L =>
      let K := constsOf f
      if !kOkB f K then some "the constants of the input are not each defined by one folding statement"
      else if !wfDB f K L then
        some "a decided condition is not a constant: its definition does not fold from immediates, constants or a value against itself"
      else
        let f₁ := mapFunc L f
        let f₁j := jumpsOf f₁ f'
        if !BrConst.checkFunc f₁ f₁j then (BrConst.whyFunc f₁ f₁j).map ("a branch on an immediate: " ++ ·)
        else if !checkTunnelH f₁j f' then
          some "the output is not the input without the blocks it does not reach (or a phi differs on an edge, or a phi is folded)"
        else none

end Fe.Sonatina.Stage3.Place.BranchPrune
