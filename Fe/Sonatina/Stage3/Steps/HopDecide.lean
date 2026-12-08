import Fe.Sonatina.Cfg.HopSim
import Fe.Sonatina.Stage3.Steps.BranchPruneConst

/-!
# The branches a threaded hop decides (`s4/passes/DESIGN-CFG.md` §3.3, tip T4)

`jump_thread` moves a slot of a predecessor `P` past a block `B` whose branch `P` knows: the copies of `B`'s statements at the end
of `P` fold to the condition's value, or the condition is compared with zero in a way that is always false, or `P`'s own branch is
on the condition.  `hopKb` is the knowledge `Cfg.Hop.checkFunc` decides those branches by:

- an immediate is its word;
- a copy of the output block (`poolConsts`) whose operands are immediates or earlier such copies folds to a constant (`foldK`,
  `ImmFold.foldOf`, and a comparison of a value with itself, `selfOf`), or is `gt 0 x` or `lt x 0` (false whatever `x` is);
- on the slot the output block's `br` on `r` takes, `r` is not zero (the first slot) or zero (the second).

`hopKb_ok`: the knowledge is sound (`KbOk`): each copy ran in the state the block ends in, and its results are the names it binds
(`CopiesOk`), so a copy that folds binds its constant; the slot the output block takes is the one its branch's word selects
(`TakesSlot`).  It reads neither the output function nor the run that reached the block.
-/

namespace Fe.Sonatina.Stage3.Place.HopDecide

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.Hop
open Fe.Sonatina.Stage3.Place.BranchPrune (Konst foldK foldK_dsts hstep_foldK lookup_alias)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp evalOp_aliasOp)

/-- `v = gt 0 x` or `v = lt x 0`: false, whatever `x` is. -/
def zeroCmp (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cmp .gt (.imm _ 0) _) => some (v, 1, 0)
  | [(v, _)], .base (.cmp .lt _ (.imm _ 0)) => some (v, 1, 0)
  | _, _ => none

/-- The constant a copy computes from the constants `K` of the copies before it: a fold, or a comparison with zero that is
    false once the constants are substituted. -/
def knownOf (K : Konst) (s : HStmt) : Option (Nat × Nat × Nat) :=
  (foldK K s).or (zeroCmp (s.mapOps (aliasOp K.alias)))

/-- The constants of the copies, the last copy first. -/
def poolConsts (pool : List HStmt) : Konst :=
  pool.foldl (fun K s => (knownOf K s).toList ++ K) []

/-- What the output block's own branch says of its condition on the slot `i` it takes. -/
def pinOf (t' : HTerm) (i y : Nat) : Option Fact :=
  match t' with
  | .base (.br (.var r) _ _) => if r == y then some (if i == 0 then .nonzero else .word 0) else none
  | _ => none

/-- The knowledge of `jump_thread`'s branches: immediates, the constants of the copies, the output block's own branch. -/
def hopKb : KB := fun _ _ pool t' i o => match o with
  | .imm _ n => some (.word n)
  | .var y => (pinOf t' i y).or (((poolConsts pool).find? (·.1 == y)).map fun e => .word e.2.2)

/-! ## Soundness -/

theorem zeroCmp_spec {s : HStmt} {v w n : Nat} (h : zeroCmp s = some (v, w, n)) :
    ∃ ty b a, s.dsts = [(v, ty)] ∧ w = 1 ∧ n = 0 ∧
      (s.inst = .base (.cmp .gt (.imm b 0) a) ∨ s.inst = .base (.cmp .lt a (.imm b 0))) := by
  unfold zeroCmp at h
  split at h
  · rename_i v' ty b a hd hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨ty, b, a, hd, rfl, rfl, .inl hi⟩
  · rename_i v' ty a b hd hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨ty, b, a, hd, rfl, rfl, .inr hi⟩
  · cases h

/-- A copy whose constant `knownOf` finds binds it, where the constants `K` hold. -/
theorem knownOf_holds {cx : H.Ctx} {I : ExecutionEnv} {env' : HEnv} {st : H.State} {K : Konst} {s : HStmt} {v w n : Nat}
    (hK : ∀ e ∈ K, env'[e.1]? = some (.int e.2.1 e.2.2)) (hp : pureCopy s.inst = true) (hc : CopyOk cx I env' st s)
    (h : knownOf K s = some (v, w, n)) : env'[v]? = some (.int w n) := by
  obtain ⟨vs, hs, hfa, -⟩ := hc
  have hag : ∀ o ∈ s.inst.ops, H.evalOp env' (aliasOp K.alias o) = H.evalOp env' o := fun _ _ =>
    evalOp_aliasOp fun _ _ _ hl => by
      obtain ⟨_, _, hm, rfl⟩ := lookup_alias hl
      exact ⟨_, hK _ hm, rfl⟩
  have hvs : vs = [.int w n] ∧ ∃ ty, s.dsts = [(v, ty)] := by
    unfold knownOf at h
    cases hf : foldK K s with
    | some r =>
      rw [hf, Option.some_or, Option.some.injEq] at h
      subst h
      exact ⟨hstep_foldK hs hf hag, foldK_dsts hf⟩
    | none =>
      rw [hf, Option.none_or] at h
      obtain ⟨ty, b, a, hd, rfl, rfl, hi⟩ := zeroCmp_spec h
      obtain ⟨vs', hr, hi'⟩ := hstep_pure hp hs
      cases hr
      rw [← stepInst_mapOps cx I st (aliasOp K.alias) s.inst hag] at hi'
      refine ⟨?_, ty, hd⟩
      change H.stepInst cx I env' st (s.mapOps (aliasOp K.alias)).inst = _ at hi'
      rcases hi with hi | hi <;> rw [hi] at hi'
      · obtain ⟨x, y, hx, -, rfl⟩ := RangeH.stepInst_cmp hi'
        cases hx
        have hw : st.word (H.Val.int b 0) = 0 := rfl
        simp [CmpOp.eval, hw]
      · obtain ⟨x, y, -, hy, rfl⟩ := RangeH.stepInst_cmp hi'
        cases hy
        have hw : st.word (H.Val.int b 0) = 0 := rfl
        simp [CmpOp.eval, hw]
  obtain ⟨rfl, ty, hd⟩ := hvs
  rw [hd] at hfa
  cases hfa with
  | cons h _ => exact h

/-- The constants of the copies hold where the copies have run. -/
theorem poolConsts_holds {cx : H.Ctx} {I : ExecutionEnv} {env' : HEnv} {st : H.State} :
    ∀ {pool : List HStmt} {K : Konst}, CopiesOk cx I env' st pool → (∀ e ∈ K, env'[e.1]? = some (.int e.2.1 e.2.2)) →
      ∀ e ∈ pool.foldl (fun K s => (knownOf K s).toList ++ K) K, env'[e.1]? = some (.int e.2.1 e.2.2)
  | [], _, _, hK => hK
  | s :: pool, K, hc, hK => by
    rw [List.foldl_cons]
    refine poolConsts_holds (fun s' hs' => hc s' (List.mem_cons_of_mem _ hs')) fun e he => ?_
    obtain ⟨hp, hs⟩ := hc s (List.mem_cons_self ..)
    rcases List.mem_append.mp he with he | he
    · obtain ⟨v, w, n⟩ := e
      exact knownOf_holds hK hp hs (by simpa using he)
    · exact hK e he

theorem hopKb_ok : KbOk hopKb := by
  intro cx I C' f' s blk' envE' env' st pool i _ _ _ _ hc hts o fact h
  generalize blk'.term = t' at hts h
  cases o with
  | imm b n =>
    simp only [hopKb, Option.some.injEq] at h
    subst h
    exact ⟨.int b n, rfl, rfl, rfl⟩
  | var y =>
    simp only [hopKb] at h
    cases hp : pinOf t' i y with
    | some f₀ =>
      rw [hp, Option.some_or, Option.some.injEq] at h
      subst h
      unfold pinOf at hp
      split at hp
      · rename_i r _ _
        obtain ⟨v, hv, hsc, hi⟩ := hts
        by_cases hry : r = y
        · subst hry
          by_cases h0 : st.word v = 0 <;> simp [h0] at hi <;> subst hi <;> simp at hp <;> subst hp
          · exact ⟨v, hv, hsc, h0⟩
          · exact ⟨v, hv, hsc, h0⟩
        · simp [hry] at hp
      · cases hp
    | none =>
      rw [hp, Option.none_or] at h
      obtain ⟨⟨y', w, n⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      have hy : y' = y := by simpa using List.find?_some hf
      subst hy
      exact ⟨_, poolConsts_holds hc (fun _ h => by cases h) _ (List.mem_of_find?_eq_some hf), rfl, rfl⟩

end Fe.Sonatina.Stage3.Place.HopDecide
