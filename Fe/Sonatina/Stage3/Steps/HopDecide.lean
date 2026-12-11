import Fe.Sonatina.Cfg.HopSim
import Fe.Sonatina.Cfg.EnvFacts
import Fe.Sonatina.Cfg.CollapseSim
import Fe.Sonatina.Stage3.Steps.BranchPruneConst

/-!
# The branches a threaded hop decides (`s4/passes/DESIGN-CFG.md` §3.3, tips T4 and T5)

`jump_thread` moves a slot of a predecessor `P` past a block `B` whose branch `P` knows: the copies of `B`'s statements at the end
of `P` fold to the condition's value, or the condition is compared with zero in a way that is always false, or `P`'s own branch is
on the condition, or `P` makes the enum value whose tag the condition reads, or the edges into `P` branch on the condition.
`hopKb` is the knowledge `Cfg.Hop.checkFunc` decides those branches by:

- an immediate is its word;
- a copy of the output block (`poolConsts`) whose operands are immediates or earlier such copies folds to a constant (`foldK`,
  `ImmFold.foldOf`, and a comparison of a value with itself, `selfOf`), or is `gt 0 x` or `lt x 0` (false whatever `x` is);
- on the slot the output block's `br` on `r` takes, `r` is not zero (the first slot) or zero (the second);
- a copy `y = enum.tag x` or `y = enum.is_variant x #j` (`variantOf`), where the block's statements bind `x` last by
  `x = enum.make @E #k …` (`variants`): `y` is `k`, or whether `j = k`;
- `r` at the block `X` (`edgePin`): `X` is not the entry, its phis and statements do not bind `r`, every declaration of `r` is of
  an integer type narrower than a word (no pointer fits it, so its word does not depend on the state), and every block that
  goes to `X` ends in `br r X z` with `z ≠ X` (then `r` is not zero), or every one in `br r n X` with `n ≠ X` (then zero).

`hopKb_ok`: the knowledge is sound (`KbOk`): each copy ran in the state the block ends in, and its results are the names it binds
(`CopiesOk`), so a copy that folds binds its constant; the slot the output block takes is the one its branch's word selects
(`TakesSlot`).  The variants hold where the block's statements end (`variants_holds`, along their run), and a copy reads them
there.  The run that reached the block (`OutReach`) ended with a block that went to `X`, so on the side of its `br` the edge pin
names; `r` holds an integer along the run (`reaches_intAt`, from `bindVals`, which binds only values that fit), and the same one
at the end of `X`.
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

/-- The variant `s` makes: `x = enum.make @E #k …`. -/
def makeOf (s : HStmt) : List (Nat × Nat) :=
  match s.inst, s.dsts with
  | .enumMake _ k _, [(x, _)] => [(x, k)]
  | _, _ => []

/-- The variants of the enum values a block's statements make, at the block's end: each statement drops the names it binds,
    then adds the one it makes. -/
def variants (body : List HStmt) : List (Nat × Nat) :=
  body.foldl (fun M s => makeOf s ++ M.filter fun e => !(s.dsts.map (·.1)).contains e.1) []

/-- The word of `y` a copy `y = enum.tag x` or `y = enum.is_variant x #j` gives, `x` of a variant `M` lists. -/
def variantOf (M : List (Nat × Nat)) (y : Nat) (s : HStmt) : Option Nat :=
  match s.inst, s.dsts with
  | .enumTag (.var x), [(y', _)] => if y' == y then (M.find? (·.1 == x)).map (·.2) else none
  | .enumIsVariant (.var x) j, [(y', _)] =>
    if y' == y then (M.find? (·.1 == x)).map fun e => if e.2 == j then 1 else 0 else none
  | _, _ => none

/-- `t` is `br r X z` with `z ≠ X` (`nz`), or `br r n X` with `n ≠ X` (not `nz`). -/
def brOn (r X : Nat) (nz : Bool) : HTerm → Bool
  | .base (.br (.var r') a b) => r' == r && if nz then a == X && b != X else b == X && a != X
  | _ => false

/-- An integer type narrower than a word: no pointer fits it (`Val.fitsIn`). -/
def narrow : Ty → Bool
  | .int n => n != 256
  | _ => false

/-- What the edges into the block `X` of `f'` say of `r`: `X` is not the entry, its phis and statements do not bind `r`, every
    declaration of `r` is of a narrow integer type, and every block that goes to `X` branches on `r` to `X` on the same side
    only. -/
def edgePin (f' : HFunc) (X r : Nat) : Option Fact :=
  match f'.blocks.head?, f'.block? X with
  | some e, some blk =>
    if e.id != X && blk.phis.all (·.dst != r) && (blk.body.flatMap (·.dsts)).all (·.1 != r) &&
        (Cfg.declsOf f').all (fun d => d.1 != r || narrow d.2) then
      let ts := (f'.blocks.filter fun b => b.term.succs.contains X).map (·.term)
      if ts.all (brOn r X true) then some .nonzero
      else if ts.all (brOn r X false) then some (.word 0) else none
    else none
  | _, _ => none

/-- Precompute incoming terminators for each block id in a single pass over `f'.blocks`. -/
private def predTermsOf (f' : HFunc) : Steps.NatMap (List HTerm) :=
  f'.blocks.foldl (fun m b => b.term.succs.foldl (fun m s => m.insert s (b.term :: (m.find? s).getD [])) m) .empty

/-- Precompute the set of variables that have any non-narrow declaration in `f'`. -/
private def nonNarrowOf (f' : HFunc) : Steps.NatMap Unit :=
  (Cfg.declsOf f').foldl (fun m d => if narrow d.2 then m else m.insert d.1 ()) .empty

private theorem mem_predTerms_succs (t : HTerm) : ∀ (ss : List Nat) (m : Steps.NatMap (List HTerm)) (X : Nat) (x : HTerm),
    x ∈ ((ss.foldl (fun m s => m.insert s (t :: (m.find? s).getD [])) m).find? X).getD [] ↔
      x ∈ (m.find? X).getD [] ∨ (X ∈ ss ∧ x = t)
  | [], m, X, x => by simp
  | s :: ss, m, X, x => by
    rw [List.foldl_cons, mem_predTerms_succs t ss, Steps.NatMap.find?_insert]
    by_cases hX : X = s
    · subst hX
      simp only [↓reduceIte, Option.getD_some, List.mem_cons, true_or, true_and]
      constructor
      · rintro ((rfl | hm) | ⟨_, rfl⟩)
        · exact .inr rfl
        · exact .inl hm
        · exact .inr rfl
      · rintro (hm | rfl)
        · exact .inl (.inr hm)
        · exact .inl (.inl rfl)
    · simp only [hX, ↓reduceIte, List.mem_cons, false_or]

private theorem mem_predTerms_blocks : ∀ (bs : List HBlock) (m : Steps.NatMap (List HTerm)) (X : Nat) (x : HTerm),
    x ∈ ((bs.foldl (fun m b => b.term.succs.foldl (fun m s => m.insert s (b.term :: (m.find? s).getD [])) m) m).find? X).getD [] ↔
      x ∈ (m.find? X).getD [] ∨ ∃ b ∈ bs, X ∈ b.term.succs ∧ x = b.term
  | [], m, X, x => by simp
  | b :: bs, m, X, x => by
    rw [List.foldl_cons, mem_predTerms_blocks bs, mem_predTerms_succs]
    simp only [List.mem_cons]
    constructor
    · rintro ((hm | ⟨hs, rfl⟩) | ⟨b', hb', hs', rfl⟩)
      · exact .inl hm
      · exact .inr ⟨b, .inl rfl, hs, rfl⟩
      · exact .inr ⟨b', .inr hb', hs', rfl⟩
    · rintro (hm | ⟨b', (rfl | hb'), hs, rfl⟩)
      · exact .inl (.inl hm)
      · exact .inl (.inr ⟨hs, rfl⟩)
      · exact .inr ⟨b', hb', hs, rfl⟩

private theorem predTermsOf_all (f' : HFunc) (X : Nat) (p : HTerm → Bool) :
    (((predTermsOf f').find? X).getD []).all p =
      ((f'.blocks.filter fun b => b.term.succs.contains X).map (·.term)).all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, predTermsOf, mem_predTerms_blocks, Steps.NatMap.find?_empty,
    Option.getD_none, List.not_mem_nil, false_or, List.mem_map, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro h _ ⟨b, ⟨hb, hs⟩, rfl⟩
    exact h b.term ⟨b, hb, hs, rfl⟩
  · rintro h _ ⟨b, hb, hs, rfl⟩
    exact h b.term ⟨b, ⟨hb, hs⟩, rfl⟩

private theorem nonNarrow_aux : ∀ (ds : List (Nat × Ty)) (m : Steps.NatMap Unit) (r : Nat),
    ((ds.foldl (fun m d => if narrow d.2 then m else m.insert d.1 ()) m).find? r).isNone = true ↔
      (m.find? r).isNone = true ∧ ∀ d ∈ ds, d.1 ≠ r ∨ narrow d.2 = true
  | [], m, r => by simp
  | d :: ds, m, r => by
    rw [List.foldl_cons, nonNarrow_aux ds]
    by_cases hn : narrow d.2 = true
    · simp only [hn, ↓reduceIte, List.mem_cons, forall_eq_or_imp, or_true, true_and]
    · have hnf : narrow d.2 = false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, Steps.NatMap.find?_insert, List.mem_cons, forall_eq_or_imp, or_false]
      by_cases hdr : r = d.1
      · subst hdr
        simp
      · have hne : d.1 ≠ r := Ne.symm hdr
        simp [hdr, hne]

private theorem nonNarrowOf_eq (f' : HFunc) (r : Nat) :
    ((nonNarrowOf f').find? r).isNone = (Cfg.declsOf f').all (fun d => d.1 != r || narrow d.2) := by
  apply Bool.eq_iff_iff.mpr
  rw [nonNarrowOf, nonNarrow_aux]
  simp [List.all_eq_true]

/-- Fast `edgePin` using precomputed `headId`, `B'`, `predTerms`, and `nonNarrow`, checking the
    incoming branch terminators first so non-pinned queries reject in O(1). -/
private def edgePinFast (headId : Option Nat) (B' : Steps.NatMap HBlock)
    (predTerms : Steps.NatMap (List HTerm)) (nonNarrow : Steps.NatMap Unit) (X r : Nat) : Option Fact :=
  match headId, B'.find? X with
  | some eid, some blk =>
    if eid == X then none
    else
      let ts := (predTerms.find? X).getD []
      let f? := if ts.all (brOn r X true) then some .nonzero
        else if ts.all (brOn r X false) then some (.word 0) else none
      match f? with
      | none => none
      | some fact =>
        if (nonNarrow.find? r).isNone && blk.phis.all (·.dst != r) && (blk.body.flatMap (·.dsts)).all (·.1 != r) then
          some fact
        else none
  | _, _ => none

private theorem edgePinFast_eq (f' : HFunc) (X r : Nat) :
    edgePinFast (f'.blocks.head?.map (·.id)) f'.blockMap (predTermsOf f') (nonNarrowOf f') X r =
      edgePin f' X r := by
  unfold edgePinFast edgePin
  rw [HFunc.blockMap_find?]
  cases hhead : f'.blocks.head? with
  | none => rfl
  | some e =>
    cases hblk : f'.block? X with
    | none => rfl
    | some blk =>
      simp only [Option.map_some, predTermsOf_all, nonNarrowOf_eq]
      by_cases he : e.id = X
      · subst he; simp
      · have hne : (e.id == X) = false := beq_false_of_ne he
        have hne' : (e.id != X) = true := by simp [bne, hne]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hne', Bool.true_and]
        cases h1 : ((f'.blocks.filter fun b => b.term.succs.contains X).map (·.term)).all (brOn r X true) <;>
        cases h2 : ((f'.blocks.filter fun b => b.term.succs.contains X).map (·.term)).all (brOn r X false) <;>
        cases h3 : blk.phis.all (·.dst != r) <;>
        cases h4 : (blk.body.flatMap (·.dsts)).all (·.1 != r) <;>
        cases h5 : (Cfg.declsOf f').all (fun d => d.1 != r || narrow d.2) <;>
        rfl

/-- Whether `pool` contains an `enum.tag` or `enum.is_variant` defining `y`. -/
private def poolHasVariant (pool : List HStmt) (y : Nat) : Bool :=
  pool.any fun s => match s.inst, s.dsts with
    | .enumTag (.var _), [(y', _)] => y' == y
    | .enumIsVariant (.var _) _, [(y', _)] => y' == y
    | _, _ => false

private theorem variantOf_none_of_not_has {M : List (Nat × Nat)} {pool : List HStmt} {y : Nat}
    (h : poolHasVariant pool y = false) : pool.findSome? (variantOf M y) = none := by
  induction pool with
  | nil => rfl
  | cons s rest ih =>
    simp only [poolHasVariant, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.findSome?_cons]
    have hnone : variantOf M y s = none := by
      rcases s with ⟨ds, inst⟩
      unfold variantOf
      cases inst <;> try rfl
      · rename_i a
        cases a <;> try rfl
        cases ds with
        | nil => rfl
        | cons d ds' =>
          cases ds' with
          | cons _ _ => rfl
          | nil =>
            have hne : (d.1 == y) = false := h.1
            simp [hne]
      · rename_i a j
        cases a <;> try rfl
        cases ds with
        | nil => rfl
        | cons d ds' =>
          cases ds' with
          | cons _ _ => rfl
          | nil =>
            have hne : (d.1 == y) = false := h.1
            simp [hne]
    rw [hnone, ih h.2]

/-- Precomputed per-function tables for `hopKb`, stored in a structure so Lean evaluates `HopKbCtx.of f'`
    once per function rather than re-running it on every branch query. -/
structure HopKbCtx where
  headId : Option Nat
  B' : Steps.NatMap HBlock
  predTerms : Steps.NatMap (List HTerm)
  nonNarrow : Steps.NatMap Unit

/-- Precompute the `HopKbCtx` tables for `f'` in a single pass over its blocks and declarations. -/
def HopKbCtx.of (f' : HFunc) : HopKbCtx :=
  ⟨f'.blocks.head?.map (·.id), f'.blockMap, predTermsOf f', nonNarrowOf f'⟩

/-- Query branch knowledge using precomputed `HopKbCtx` and lazy fallback order. -/
def HopKbCtx.query (ctx : HopKbCtx) (b : Nat) (pool : List HStmt) (t' : HTerm) (i : Nat) (o : Operand) :
    Option Fact :=
  match o with
  | .imm _ n => some (.word n)
  | .var y =>
    (pinOf t' i y).orElse fun _ =>
      (if pool.isEmpty then none else ((poolConsts pool).find? (·.1 == y)).map fun e => .word e.2.2).orElse fun _ =>
        (if !poolHasVariant pool y then none else
          ((ctx.B'.find? b).bind fun blk => pool.findSome? (variantOf (variants blk.body) y)).map .word).orElse fun _ =>
            edgePinFast ctx.headId ctx.B' ctx.predTerms ctx.nonNarrow b y

/-- Spec definition of `hopKb` (proved equal to the precomputed `hopKb` below). -/
private def hopKbSpec : KB := fun f' b pool t' i o => match o with
  | .imm _ n => some (.word n)
  | .var y => (pinOf t' i y).or <| (((poolConsts pool).find? (·.1 == y)).map fun e => .word e.2.2).or <|
      (((f'.block? b).bind fun blk => pool.findSome? (variantOf (variants blk.body) y)).map .word).or (edgePin f' b y)

/-- The knowledge of `jump_thread`'s branches: immediates, the constants of the copies, the output block's own branch, the
    variants of the enum values the block makes, the edges into the block. -/
def hopKb : KB := fun f' => (HopKbCtx.of f').query

private theorem orElse_eq_or {α : Type} (a b : Option α) : a.orElse (fun _ => b) = a.or b := by
  cases a <;> rfl

private theorem hopKb_eq_spec : hopKb = hopKbSpec := by
  funext f' b pool t' i o
  cases o with
  | imm _ _ => rfl
  | var y =>
    simp only [hopKb, HopKbCtx.of, HopKbCtx.query, hopKbSpec, orElse_eq_or, HFunc.blockMap_find?, edgePinFast_eq]
    congr 1
    congr 1
    · cases pool <;> rfl
    · congr 1
      cases hv : poolHasVariant pool y with
      | true => simp
      | false =>
        simp only [Bool.not_false, ↓reduceIte, variantOf_none_of_not_has hv]
        cases f'.block? b <;> rfl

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

/-! ### The variants of the enum values a block makes -/

/-- The value of each name `M` lists is an enum value of the variant it lists. -/
def VariantsHold (M : List (Nat × Nat)) (env : HEnv) : Prop :=
  ∀ e ∈ M, ∃ bits fs, env[e.1]? = some (.agg [.int bits e.2, .agg fs])

/-- A statement that gives values binds the variant it makes. -/
theorem makeOf_holds {cx : H.Ctx} {I : ExecutionEnv} {env₀ env₁ : HEnv} {st₀ st₁ : H.State} {s : HStmt}
    {vs : List H.Val} (hs : HStep cx I env₀ st₀ s (.ok vs st₁)) (hbv : H.bindVals cx.structs env₀ s.dsts vs = some env₁) :
    VariantsHold (makeOf s) env₁ := by
  intro e he
  unfold makeOf at he
  split at he
  · next n k args x ty hi hd =>
    simp only [List.mem_singleton] at he
    subst he
    cases hs with
    | ok h =>
      rw [hi] at h
      simp only [H.stepInst] at h
      split at h
      · next vals _ =>
        split at h
        · next tb _ =>
          split at h
          · simp only [H.IRes.ok.injEq] at h
            obtain ⟨rfl, -⟩ := h
            rw [hd] at hbv
            rw [RangeH.bindVals_single_env hbv]
            exact ⟨tb, vals, by simp⟩
          · cases h
        · cases h
      · cases h
    | alloca h => rw [hi] at h; cases h
    | objAlloc h => rw [hi] at h; cases h
    | malloc h => rw [hi] at h; cases h
  · simp at he

/-- The variants `variants` lists hold at the end of the block's statements. -/
theorem variants_holds {cx : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang cx I)} {env env' : (HLang cx I).Env}
    {ss : List HStmt} {st st' : (HLang cx I).St} (h : ExecBodyO (HLang cx I) C' env ss st (.cont env' st')) :
    ∀ M, VariantsHold M env →
      VariantsHold (ss.foldl (fun M s => makeOf s ++ M.filter fun e => !(s.dsts.map (·.1)).contains e.1) M) env' := by
  generalize hbo : (Cfg.BOut.cont env' st' : (HLang cx I).BO) = bo at h
  induction h with
  | nil => intro M hM; cases hbo; exact hM
  | @step env₀ env₁ s rest st₀ st₁ vs o hs hbv hr ih =>
    intro M hM
    rw [List.foldl_cons]
    refine ih hbo _ fun e he => ?_
    rcases List.mem_append.mp he with he | he
    · exact makeOf_holds hs hbv e he
    · obtain ⟨he, hn⟩ := List.mem_filter.mp he
      rw [(DefinedH.bindVals_get hbv).1 e.1 (by show e.1 ∉ s.dsts.map (·.1); simpa using hn)]
      exact hM e he
  | halt => cases hbo
  | @call env₀ env₁ s rest st₀ st₁ g as vs rs o hs ha hc hbv hr ih =>
    intro M hM
    rw [List.foldl_cons]
    refine ih hbo _ fun e he => ?_
    rcases List.mem_append.mp he with he | he
    · simp [makeOf, hSyn_call.mp hs] at he
    · obtain ⟨he, hn⟩ := List.mem_filter.mp he
      rw [(DefinedH.bindVals_get hbv).1 e.1 (by show e.1 ∉ s.dsts.map (·.1); simpa using hn)]
      exact hM e he
  | callHalt => cases hbo

/-- A copy `y = enum.tag x` or `y = enum.is_variant x #j`, `x` of a variant `M` lists, binds the integer `variantOf` gives. -/
theorem variantOf_holds {cx : H.Ctx} {I : ExecutionEnv} {env' : HEnv} {st : H.State} {M : List (Nat × Nat)}
    (hM : VariantsHold M env') {s : HStmt} (hc : CopyOk cx I env' st s) {y n : Nat} (h : variantOf M y s = some n) :
    ∃ b, env'[y]? = some (.int b n) := by
  obtain ⟨vs, hs, hfa, -⟩ := hc
  unfold variantOf at h
  split at h
  · next x y' ty hi hd =>
    by_cases hy : y' = y
    · subst hy
      simp only [beq_self_eq_true, ite_true] at h
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
      have hex : e.1 = x := by simpa using List.find?_some he
      obtain ⟨bits, fs, hv⟩ := hM e (List.mem_of_find?_eq_some he)
      rw [hex] at hv
      obtain ⟨vs', hr, h'⟩ := hstep_pure (by rw [hi]; rfl) hs
      cases hr
      rw [hi] at h'
      simp [H.stepInst, H.evalOp, hv, H.Val.enumParts] at h'
      subst h'
      rw [hd] at hfa
      cases hfa with
      | cons h₁ _ => exact ⟨bits, h₁⟩
    · simp [hy] at h
  · next x j y' ty hi hd =>
    by_cases hy : y' = y
    · subst hy
      simp only [beq_self_eq_true, ite_true] at h
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
      have hex : e.1 = x := by simpa using List.find?_some he
      obtain ⟨bits, fs, hv⟩ := hM e (List.mem_of_find?_eq_some he)
      rw [hex] at hv
      obtain ⟨vs', hr, h'⟩ := hstep_pure (by rw [hi]; rfl) hs
      cases hr
      rw [hi] at h'
      simp [H.stepInst, H.evalOp, hv, H.Val.enumParts] at h'
      subst h'
      rw [hd] at hfa
      cases hfa with
      | cons h₁ _ => exact ⟨1, by simpa using h₁⟩
    · simp [hy] at h
  · cases h

/-! ### The edges into a block -/

/-- `r` holds an integer where it is bound. -/
def IntAt (r : Nat) (env : HEnv) : Prop := ∀ v, env[r]? = some v → ∃ b n, v = .int b n

/-- A value of a narrow integer type is an integer. -/
theorem fits_narrow {structs : List (String × List Ty)} {v : H.Val} {ty : Ty} (hf : v.fitsIn structs ty = true)
    (hn : narrow ty = true) : ∃ b n, v = .int b n := by
  cases ty <;> simp only [narrow, bne_iff_ne, ne_eq, Bool.false_eq_true] at hn
  rename_i w
  cases v with
  | int b n => exact ⟨b, n, rfl⟩
  | ptr _ o => simp [H.Val.fitsIn, hn] at hf
  | agg fs =>
    rw [H.Val.fitsIn_agg_of_ne_enum (by intro _ h; cases h)] at hf
    simp [Ty.fieldTys] at hf
  | cref => simp [H.Val.fitsIn] at hf

/-- Binding declared names keeps `IntAt` of a name every declaration of which is narrow. -/
theorem intAt_bind {f' : HFunc} {r : Nat} (hd : (Cfg.declsOf f').all (fun d => d.1 != r || narrow d.2) = true)
    {structs : List (String × List Ty)} {env env₁ : HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (hds : ∀ d ∈ ds, d ∈ Cfg.declsOf f') (h : IntAt r env) (hb : H.bindVals structs env ds vs = some env₁) :
    IntAt r env₁ := by
  intro v hv
  unfold H.bindVals at hb
  split at hb
  · next hc =>
    cases hb
    rcases Cfg.foldl_insert_get _ _ r v hv with ⟨p, hp, hpx, rfl⟩ | h0
    · simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have hn := List.all_eq_true.mp hd p.1 (hds _ (List.of_mem_zip hp).1)
      simp only [hpx, bne_self_eq_false, Bool.false_or] at hn
      exact fits_narrow (hc.2 p hp) hn
    · exact h v h0
  · cases hb

section run

variable {cx : H.Ctx} {I : ExecutionEnv} {f' : HFunc} {r : Nat}

theorem intAt_enter (hd : (Cfg.declsOf f').all (fun d => d.1 != r || narrow d.2) = true) {b : HBlock} (hb : b ∈ f'.blocks)
    {env env₁ : HEnv} {prev : Option Nat} (h : IntAt r env) (he : (HLang cx I).enter env prev b = some env₁) :
    IntAt r env₁ := by
  unfold Lang.enter at he
  obtain ⟨vals, -, hbv⟩ := Option.bind_eq_some_iff.mp he
  refine intAt_bind hd (fun d hd' => ?_) h hbv
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd'
  exact Cfg.declsOf_phi hb hφ

theorem intAt_body (hd : (Cfg.declsOf f').all (fun d => d.1 != r || narrow d.2) = true) {C' : CallRel (HLang cx I)}
    {b : HBlock} (hb : b ∈ f'.blocks) {env : (HLang cx I).Env} {ss : List HStmt} {st : (HLang cx I).St} {o : (HLang cx I).BO}
    (h : ExecBodyO (HLang cx I) C' env ss st o) :
    (∀ s ∈ ss, s ∈ b.body) → IntAt r env → ∀ env' st', o = .cont env' st' → IntAt r env' := by
  induction h with
  | nil => intro _ hf env' st' h; cases h; exact hf
  | step _ hb' _ ih =>
    intro hss hf env' st' h
    exact ih (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs'))
      (intAt_bind hd (fun d hd' => Cfg.declsOf_dst hb (hss _ (List.mem_cons_self ..)) hd') hf hb') env' st' h
  | halt => intro _ _ env' st' h; cases h
  | call _ _ _ hb' _ ih =>
    intro hss hf env' st' h
    exact ih (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs'))
      (intAt_bind hd (fun d hd' => Cfg.declsOf_dst hb (hss _ (List.mem_cons_self ..)) hd') hf hb') env' st' h
  | callHalt => intro _ _ env' st' h; cases h

/-- Along a run of `f'`, a name every declaration of which is narrow holds an integer. -/
theorem reaches_intAt (hd : (Cfg.declsOf f').all (fun d => d.1 != r || narrow d.2) = true) {C' : CallRel (HLang cx I)}
    {s₀ s : (HLang cx I).BState} (hr : DefinedH.Reaches C' f' s₀ s) (h₀ : IntAt r s₀.1) : IntAt r s.1 := by
  induction hr with
  | start => exact h₀
  | step _ hone ih =>
    cases hone with
    | goto hb he hbody _ =>
      have hbm := List.mem_of_find?_eq_some hb
      exact intAt_body hd hbm hbody (fun _ h => h) (intAt_enter hd hbm ih he) _ _ rfl

end run

/-- A `br` that `brOn` accepts and that goes to `X` took the side `nz` says. -/
theorem brOn_goto {I : ExecutionEnv} {env : HEnv} {st : H.State} {r X : Nat} {nz : Bool} {t : HTerm}
    (h : brOn r X nz t = true) (hg : H.stepTerm I env st t = .goto X) :
    ∃ v, env[r]? = some v ∧ v.isScalar = true ∧ (st.word v != 0) = nz := by
  unfold brOn at h
  split at h
  · next r' a b =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [H.stepTerm] at hg
    split at hg
    · next v hv =>
      split at hg
      · next hsc =>
        simp only [H.TRes.goto.injEq] at hg
        refine ⟨v, hv, hsc, ?_⟩
        cases nz <;> simp at h <;> split at hg <;> simp_all
      · cases hg
    · cases hg
  · cases h

/-- What `edgePin` says of `r` holds at the end of the block: the run reached the block from a block that branched on `r`,
    `r` holds the same integer since. -/
theorem edgePin_holds {cx : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang cx I)} {f' : HFunc}
    {s : (HLang cx I).BState} {blk' : HBlock} {envE' env' : HEnv} {st : H.State} {r : Nat} {fact : Fact}
    (hreach : OutReach cx I C' f' s) (hblk : f'.block? s.2.2.1 = some blk')
    (hen : (HLang cx I).enter s.1 s.2.1 blk' = some envE')
    (hbo : ExecBodyO (HLang cx I) C' envE' blk'.body s.2.2.2 (.cont env' st)) (h : edgePin f' s.2.2.1 r = some fact) :
    fact.Holds st env' (.var r) := by
  obtain ⟨e', args, env₀, st₀, hhead, hp, hr⟩ := hreach
  unfold edgePin at h
  rw [hhead, hblk] at h
  simp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hne, hph⟩, hbd⟩, hdl⟩ := hc
    have hfr : env'[r]? = s.1[r]? := by
      rw [Collapse.body_frame (v := r) hbo (List.filter_eq_nil_iff.mpr fun d hd => by
        simpa using List.all_eq_true.mp hbd d hd)]
      unfold Lang.enter at hen
      obtain ⟨vals, -, hbv⟩ := Option.bind_eq_some_iff.mp hen
      refine (DefinedH.bindVals_get hbv).1 r fun hm => ?_
      simp only [List.map_map, List.mem_map, Function.comp_def] at hm
      obtain ⟨φ, hφ, rfl⟩ := hm
      simpa using List.all_eq_true.mp hph φ hφ
    have hint := reaches_intAt hdl hr (intAt_bind hdl (fun _ hd => Cfg.declsOf_param hd) (fun v hv => by simp at hv) hp)
    cases hr with
    | start => simp at hne
    | step _ hone =>
      cases hone with
      | @goto u₀ u₁ u₂ p₀ i₀ t₀ t₂ t₃ b d hb _ _ ht =>
        obtain ⟨hg, -⟩ := hTRes_goto ht
        have hmem : b.term ∈ (f'.blocks.filter fun b => b.term.succs.contains d).map (·.term) :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hb,
            List.contains_iff_mem.mpr (DefinedH.stepTerm_goto hg)⟩)
        split at h
        · next hall =>
          cases h
          obtain ⟨v, hv, hsc, hw⟩ := brOn_goto (List.all_eq_true.mp hall _ hmem) hg
          obtain ⟨w, n, rfl⟩ := hint _ hv
          exact ⟨.int w n, by simpa [H.evalOp, hfr] using hv, hsc, by simpa [H.State.word, H.Val.word] using hw⟩
        · split at h
          · next hall =>
            cases h
            obtain ⟨v, hv, hsc, hw⟩ := brOn_goto (List.all_eq_true.mp hall _ hmem) hg
            obtain ⟨w, n, rfl⟩ := hint _ hv
            exact ⟨.int w n, by simpa [H.evalOp, hfr] using hv, hsc, by simpa [H.State.word, H.Val.word] using hw⟩
          · cases h
  · cases h

theorem hopKb_ok : KbOk hopKb := by
  rw [hopKb_eq_spec]
  intro cx I C' f' s blk' envE' env' st pool i hreach hblk hen hbo hc hts o fact h
  generalize blk'.term = t' at hts h
  cases o with
  | imm b n =>
    simp only [hopKbSpec, Option.some.injEq] at h
    subst h
    exact ⟨.int b n, rfl, rfl, rfl⟩
  | var y =>
    simp only [hopKbSpec] at h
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
      cases hk : (poolConsts pool).find? (·.1 == y) with
      | some e =>
        rw [hk, Option.map_some, Option.some_or, Option.some.injEq] at h
        subst h
        obtain ⟨y', w, n⟩ := e
        have hy : y' = y := by simpa using List.find?_some hk
        subst hy
        exact ⟨_, poolConsts_holds hc (fun _ h => by cases h) _ (List.mem_of_find?_eq_some hk), rfl, rfl⟩
      | none =>
        rw [hk, Option.map_none, Option.none_or] at h
        cases hv : (f'.block? s.2.2.1).bind fun blk => pool.findSome? (variantOf (variants blk.body) y) with
        | some n =>
          rw [hv, Option.map_some, Option.some_or, Option.some.injEq] at h
          subst h
          rw [hblk, Option.bind_some] at hv
          obtain ⟨s', hs', hvs⟩ := List.exists_of_findSome?_eq_some hv
          obtain ⟨b, hy⟩ := variantOf_holds (variants_holds hbo [] fun _ h => by cases h) (hc s' hs').2 hvs
          exact ⟨_, hy, rfl, rfl⟩
        | none =>
          rw [hv, Option.map_none, Option.none_or] at h
          exact edgePin_holds hreach hblk hen hbo h

end Fe.Sonatina.Stage3.Place.HopDecide
