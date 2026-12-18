import Fe.Sonatina.Stage3.Steps.Gvn
import Fe.Sonatina.Stage3.Steps.BranchPrune
import Fe.Sonatina.Stage3.Steps.GvnPruneCheck

/-!
# `gvn_prune`: the branches the pass decides (`s3/gvn`, stage G4)

`gvn_prune` turns a `br c nz z` into a `jump` when value numbering knows the value of `c` and removes the blocks that leaves unreachable.
Like `sccp_prune` and `range_branch_simplify` it is checked as a client of `BranchPrune` (`BranchPrune.decideOf`: the conditions `c ↦ imm 1 k`
the output decided, located at the statement that defines `c`; hop A, `AliasGen`; then `BranchPrune.tailOk`, which makes the branches on
immediates jumps, removes the blocks no longer reached, drops the phi entries of the predecessors that are gone and folds the phis left
with one operand).  The record of the pass (`dead_edges`, `preds`) is not read, and `k` is the slot the output's jump takes.  What this
file adds is why the statement that defines a decided condition gives `k` (`DecWf`), by three rules:

* **a pin** (`decPin`): the condition has the instruction of an earlier `i1` `r` that a dominating `br r nz z` fixes, both read through
  the aliases `L₂` below.  `(T, r, v)` is a pin (`pinOk`) when `T` is the target of `br r nz z` that `r = v` takes (`nz ≠ z`), no other
  block lists `T` (the edge is the ONLY in-edge, counted over every block), `T` is not the entry block, and `r` is an `i1` that a
  statement defines in a block strictly above `T`.  Then wherever `T` is an ancestor-or-self of the block, `r` holds `v` (`PinInv`): it
  holds on the edge into `T` (the branch took that slot and `r` fits `i1`, so its value is the word of the integer `v`), it is kept
  inside the region (no statement or phi of a block `T` dominates defines `r`: its block is strictly above `T`; a block entered from
  outside the region by an edge is entered from a block inside it, `DomTree.anc_of_edge`), and no pin holds at the entry block.  The
  condition is the same instruction at the same state on the same operand values (`DefFacts`, the state `stab` of `Gvn.pureSpec`), so it
  is `v`. A pin on an `i256` (`≠ 0` read as `= 1`) is not built: `r` must be declared `i1`.
* **a pinned equality** (`decEq`, `hid_decEq`): the condition is a comparison or an `is_zero` (`wordRead`), and an earlier `i1` that a
  pin gives 1 is `eq a (imm w n)` (read through `L₂`).  Where the pin holds that `eq` gave 1 at the same state, so `a` is a scalar
  with the immediate's bits and word (H compares values of one width), which is all a comparison or an `is_zero` reads of an
  operand: with `a` read as the immediate, the condition folds (`Gvn.constOf`) to its value.  GVN's propagation of an `eq` edge:
  `eq v199 32` pinned, then `is_zero v263` with `v263 ≡ v199`.  Any other instruction may read more of `a` (an `i256` may hold a
  pointer, which an `add` keeps).
* **a value against itself** (`decSelf`): once the instruction is read through `L₂` it is `Gvn.constOf` (a comparison of one value with
  itself, `BranchPrune.selfOf`, or a fold of immediates).

`L₂` are the aliases that make the two sides equal, each justified by the entries after it, read as aliases (`l2Ok`): a value is the
operand a G2c rule gives its definition (`Gvn.ruleEntryOk`: `y = sub (add x k) k` is `x`), or the result of an earlier statement of the
same instruction of `Gvn.pureCls` (`LicmHoist.entryOkBy`: a pure instruction, an `agg.make`, an `extract_value` with an immediate index,
an address computation), so `v9 = extract_value v8 1` is `v5 = extract_value v4 1` through a later entry `v8 ↦ v4`.  They are applied
to the operands of the condition and of the pinned `i1` only to compare, never to `f` (`gvn_rewrite`, the next step, does that), and
each holds at the condition's point from the definition facts there (`l2_val`, by induction on `L₂`: `DefPoint` of `Gvn.pureSpec`, the
fit of the environment and `IntVars`; the operand of an entry is in scope wherever its value is), so no alias invariant is carried
for them.  `l2For` infers them (untrusted).

The client carries `EnvFits`, `DefPoint (Gvn.pureSpec c)`, `IntVars (Gvn.intSrcs f)` and `PinInv`, at `SimInv.eqSubV` (the pure facts need
the state).  Hop A: `aliasSimV`; the tail is `BranchPrune.tail_sound`; `checkFunc_sound : FuncSimV`; the step is unconditional
(`checkUpdate_sound`).
-/

namespace Fe.Sonatina.Stage3.Place.GvnPrune

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (NatMap DomAt)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc foldOf)
open Fe.Sonatina.Stage3.Place.SccpAlias (orderOf tysOf identR identR_eq fitAt_tysOf declsNodup_of_hPre)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.DefFacts (DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.Gvn (pureSpec pureVal intSrcs defInst DefVals intSrcs_step intSrcs_call intSrcs_enter intSrcs_init pureSpec_not_call)
open Fe.Sonatina.Stage3.Place.AliasGen (same_stmt mem_of_idx completes_of_idx)
open Fe.Sonatina.Cfg.IntVars (IntVars)

/-- The condition and the two targets of a terminator `br r nz z` on a variable. -/
def brOf : HTerm → Option (Nat × Nat × Nat)
  | .base (.br (.var r) nz z) => some (r, nz, z)
  | _ => none

/-- A terminator `brOf` reads is that `br`. -/
theorem brOf_eq {t : HTerm} {r nz z : Nat} (h : brOf t = some (r, nz, z)) : t = .base (.br (.var r) nz z) := by
  rcases t with t | _ | _ | _ | _ <;> simp only [brOf, reduceCtorEq] at h
  rcases t with _ | ⟨_ | r', _, _⟩ <;> simp only [reduceCtorEq] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Only the block `P` lists `T` in its terminator. -/
def onlyFrom (f : HFunc) (P T : Nat) : Bool := f.blocks.all fun b => b.id == P || !(b.term.succs.contains T)

/-- The pin `(T, r, v)` is well formed in `f`: `r` is an `i1` that a statement of `f` defines in a block strictly above `T`; a block `P`
    ends in `br r nz z` with `nz ≠ z` and `T` the target that `r = v` takes (`nz` for `v = 1`, `z` for `v = 0`), and no other block lists
    `T`; `T` is not the entry block.  `G` is what the rules read of `f` (`Gvn.Scope.of f`: the declared types, the dominator tree). -/
def pinOk (G : Gvn.Scope) (f : HFunc) (T r v : Nat) : Bool :=
  decide (G.ty r = some (.int 1)) && (f.blocks.head?.map (·.id)) != some T &&
    f.blocks.any (fun P => match brOf P.term with
      | some (r', nz, z) => r' == r && nz != z && ((T == nz && v == 1) || (T == z && v == 0)) && onlyFrom f P.id T
      | none => false) &&
    f.blocks.any fun b => b.body.any fun s => s.dsts.map (·.1) == [r] && G.dom.anc b.id T && b.id != T

/-- What `pinOk` says. -/
def PinWf (f : HFunc) (T r v : Nat) : Prop :=
  tysOf f r = some (.int 1) ∧ (f.blocks.head?.map (·.id)) ≠ some T ∧
    (∃ (P : Nat) (blk : HBlock) (nz z : Nat), f.block? P = some blk ∧ blk.term = .base (.br (.var r) nz z) ∧ nz ≠ z ∧
      ((T = nz ∧ v = 1) ∨ (T = z ∧ v = 0)) ∧ ∀ b blk', f.block? b = some blk' → T ∈ blk'.term.succs → b = P) ∧
    ∃ (bR kR : Nat) (blkR : HBlock) (sR : HStmt), f.block? bR = some blkR ∧ blkR.body[kR]? = some sR ∧
      r ∈ sR.dsts.map (·.1) ∧ f.dom.Anc bR T ∧ bR ≠ T

/-- `pinOk` as a proposition (`f` in strict SSA form, so a block is found by its id). -/
theorem pinWf_of_pinOk {f : HFunc} (hP : hPre f = true) {T r v : Nat} (h : pinOk (Gvn.Scope.of f) f T r v = true) :
    PinWf f T r v := by
  simp only [pinOk, Gvn.Scope.ty_of, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨hty, hent⟩, P, hPm, hP'⟩, bR, hbR, s, hs, hsr⟩ := h
  refine ⟨hty, hent, ?_, ?_⟩
  · rcases hbo : brOf P.term with _ | ⟨r', nz, z⟩
    · rw [hbo] at hP'; cases hP'
    rw [hbo] at hP'
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true] at hP'
    obtain ⟨⟨⟨rfl, hnz⟩, hv⟩, honly⟩ := hP'
    refine ⟨P.id, P, nz, z, hblock?_of_mem hP hPm, brOf_eq hbo, hnz, hv, fun b blk' hb hT => ?_⟩
    have hbm := List.mem_of_find?_eq_some hb
    have hid : blk'.id = b := by simpa using List.find?_some hb
    simp only [onlyFrom, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at honly
    rcases honly blk' hbm with h | h
    · rw [← hid, h]
    · simp [hT] at h
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨⟨hd, hanc⟩, hne⟩ := hsr
    refine ⟨bR.id, k, bR, s, hblock?_of_mem hP hbR, hk, ?_, Steps.DomTree.anc_sound hanc, hne⟩
    have : s.dsts.map (·.1) = [r] := by simpa using hd
    rw [this]; simp

/-- The pins of `f`: one from each slot of each branch on a variable. -/
def rawPins (f : HFunc) : List (Nat × Nat × Nat) :=
  f.blocks.flatMap fun P => match brOf P.term with
    | some (r, nz, z) => [(nz, r, 1), (z, r, 0)]
    | none => []

/-- The well formed pins of `f` (`G`, what the rules read of `f`). -/
def pinsOf (f : HFunc) (G : Gvn.Scope := Gvn.Scope.of f) : List (Nat × Nat × Nat) :=
  (rawPins f).filter fun p => pinOk G f p.1 p.2.1 p.2.2

private def onlyPredStep (bId : Nat) (m : NatMap (Option Nat)) (T : Nat) : NatMap (Option Nat) :=
  match m.find? T with
  | none => m.insert T (some bId)
  | some (some P) => if P == bId then m else m.insert T none
  | some none => m

/-- Precomputed unique-predecessor map: maps target block `T` to `some P` when `P` is the only block
    whose terminator lists `T`, or `none` when multiple distinct blocks list `T`. -/
def onlyPredMap (f : HFunc) : NatMap (Option Nat) :=
  f.blocks.foldl (fun m b => b.term.succs.foldl (onlyPredStep b.id) m) .empty

private theorem onlyPredStep_find?_ne {bId s T : Nat} (m : NatMap (Option Nat)) (hne : T ≠ s) :
    (onlyPredStep bId m s).find? T = m.find? T := by
  unfold onlyPredStep
  cases hm : m.find? s with
  | none =>
    dsimp only
    rw [Steps.NatMap.find?_insert, if_neg hne]
  | some op =>
    cases op with
    | none => rfl
    | some Q =>
      dsimp only
      by_cases hQb : Q = bId
      · subst hQb; simp only [beq_self_eq_true, ↓reduceIte]
      · simp only [beq_false_of_ne hQb, Bool.false_eq_true, ↓reduceIte, Steps.NatMap.find?_insert, if_neg hne]

private theorem onlyPredMap_succs_none {bId T : Nat} :
    ∀ (ss : List Nat) (m : NatMap (Option Nat)),
      (ss.foldl (onlyPredStep bId) m).find? T = none →
      m.find? T = none ∧ T ∉ ss
  | [], m, h => ⟨h, fun hm => by cases hm⟩
  | s :: ss, m, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨hm1, hss⟩ := onlyPredMap_succs_none ss _ h
    by_cases hTs : T = s
    · subst hTs
      unfold onlyPredStep at hm1
      cases hm : m.find? T with
      | none => rw [hm] at hm1; dsimp only at hm1; rw [Steps.NatMap.find?_insert] at hm1; simp at hm1
      | some op =>
        cases op with
        | none => rw [hm] at hm1; dsimp only at hm1; rw [hm] at hm1; cases hm1
        | some Q =>
          rw [hm] at hm1; dsimp only at hm1
          by_cases hQb : Q = bId
          · subst hQb; simp only [beq_self_eq_true, ↓reduceIte, hm] at hm1; cases hm1
          · simp only [beq_false_of_ne hQb, Bool.false_eq_true, ↓reduceIte, Steps.NatMap.find?_insert] at hm1; simp at hm1
    · rw [onlyPredStep_find?_ne m hTs] at hm1
      exact ⟨hm1, fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hTs rfl
        · exact hss hm⟩

private theorem onlyPredMap_succs {bId T P : Nat} :
    ∀ (ss : List Nat) (m : NatMap (Option Nat)),
      (ss.foldl (onlyPredStep bId) m).find? T = some (some P) →
      (m.find? T = some (some P) ∨ m.find? T = none) ∧ (T ∈ ss → bId = P)
  | [], m, h => ⟨.inl h, fun hm => by cases hm⟩
  | s :: ss, m, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := onlyPredMap_succs ss _ h
    by_cases hTs : T = s
    · subst hTs
      unfold onlyPredStep at h1
      cases hm : m.find? T with
      | none =>
        rw [hm, Steps.NatMap.find?_insert] at h1
        simp only [↓reduceIte] at h1
        rcases h1 with h1 | h1
        · have hbP : bId = P := Option.some.inj (Option.some.inj h1)
          exact ⟨.inr rfl, fun _ => hbP⟩
        · cases h1
      | some op =>
        cases op with
        | none =>
          rw [hm] at h1
          rcases h1 with h1 | h1 <;> rw [hm] at h1 <;> cases h1
        | some Q =>
          rw [hm] at h1
          by_cases hQb : Q = bId
          · subst hQb
            simp only [beq_self_eq_true, ↓reduceIte] at h1
            rcases h1 with h1 | h1
            · rw [hm] at h1
              have hQP : Q = P := Option.some.inj (Option.some.inj h1)
              exact ⟨.inl (by rw [hQP]), fun _ => hQP⟩
            · rw [hm] at h1; cases h1
          · have hbf : (Q == bId) = false := beq_false_of_ne hQb
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Steps.NatMap.find?_insert] at h1
            rcases h1 with h1 | h1 <;> cases h1
    · rw [onlyPredStep_find?_ne m hTs] at h1
      exact ⟨h1, fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd rfl hTs
        · exact h2 hm⟩

private theorem onlyPredMap_blocks {T P : Nat} :
    ∀ (bs : List HBlock) (m : NatMap (Option Nat)),
      (bs.foldl (fun m b => b.term.succs.foldl (onlyPredStep b.id) m) m).find? T = some (some P) →
      (m.find? T = some (some P) ∨ m.find? T = none) ∧
      ∀ b ∈ bs, T ∈ b.term.succs → b.id = P
  | [], m, h => ⟨.inl h, fun _ hb => by cases hb⟩
  | b :: bs, m, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := onlyPredMap_blocks bs _ h
    rcases h1 with h1 | h1
    · obtain ⟨h0, hb⟩ := onlyPredMap_succs b.term.succs m h1
      exact ⟨h0, fun b' hb' hT => by
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hb hT
        · exact h2 b' hb' hT⟩
    · obtain ⟨hmn, hnt⟩ := onlyPredMap_succs_none b.term.succs m h1
      exact ⟨.inr hmn, fun b' hb' hT => by
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact absurd hT hnt
        · exact h2 b' hb' hT⟩

theorem onlyFrom_of_onlyPredMap {f : HFunc} {P T : Nat} (h : (onlyPredMap f).find? T = some (some P)) :
    onlyFrom f P T = true := by
  have hall := (onlyPredMap_blocks f.blocks .empty h).2
  refine List.all_eq_true.mpr fun b hb => ?_
  by_cases hT : T ∈ b.term.succs
  · simp [hall b hb hT]
  · simp [hT]

/-- Fast `O(B log B)` computation of well-formed pins of `f`, using `onlyPredMap` and `G.stmtDefs`
    (`pinsOfFast_mem`). -/
def pinsOfFast (f : HFunc) (G : Gvn.Scope) : List (Nat × Nat × Nat) :=
  let headId := f.blocks.head?.map (·.id)
  let onlyP := onlyPredMap f
  let checkPin (P : HBlock) (T r v : Nat) : Option (Nat × Nat × Nat) :=
    if decide (G.ty r = some (.int 1)) && headId != some T &&
        onlyP.find? T == some (some P.id) &&
        (match G.stmtDefs.find? r with
          | some (bR, _, sR) => sR.dsts.map (·.1) == [r] && G.dom.anc bR T && bR != T
          | none => false) then some (T, r, v) else none
  f.blocks.flatMap fun P => match brOf P.term with
    | some (r, nz, z) =>
      if nz == z then [] else
      ([checkPin P nz r 1, checkPin P z r 0]).filterMap id
    | none => []

theorem pinsOfFast_mem {f : HFunc} {p : Nat × Nat × Nat} (hp : p ∈ pinsOfFast f (Gvn.Scope.of f)) :
    p ∈ pinsOf f (Gvn.Scope.of f) := by
  unfold pinsOfFast at hp
  obtain ⟨P, hPm, hP⟩ := List.mem_flatMap.mp hp
  cases hbo : brOf P.term with
  | none => rw [hbo] at hP; cases hP
  | some q =>
    obtain ⟨r, nz, z⟩ := q
    rw [hbo] at hP
    dsimp only at hP
    by_cases hnz : (nz == z) = true
    · rw [hnz] at hP; simp at hP
    · have hnzf : (nz == z) = false := Bool.eq_false_iff.mpr hnz
      have hnzNe : (nz != z) = true := by simp [bne, hnzf]
      rw [hnzf] at hP
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_cons, List.not_mem_nil,
        or_false, id_eq] at hP
      obtain ⟨op, hop, hpeq⟩ := hP
      have hcheck : ∀ T v,
          (if decide ((Gvn.Scope.of f).ty r = some (.int 1)) &&
              f.blocks.head?.map (·.id) != some T &&
              (onlyPredMap f).find? T == some (some P.id) &&
              (match (Gvn.Scope.of f).stmtDefs.find? r with
                | some (bR, _, sR) => sR.dsts.map (·.1) == [r] && (Gvn.Scope.of f).dom.anc bR T && bR != T
                | none => false) then some (T, r, v) else none) = some p →
          ((T = nz ∧ v = 1) ∨ (T = z ∧ v = 0)) →
          p ∈ pinsOf f (Gvn.Scope.of f) := by
        intro T v hc hTv
        cases hdm : (Gvn.Scope.of f).stmtDefs.find? r with
        | none => simp [hdm] at hc
        | some d =>
          obtain ⟨bR, kR, sR⟩ := d
          rw [hdm] at hc
          dsimp only at hc
          split at hc
          · rename_i hcond
            obtain rfl := Option.some.inj hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨⟨⟨hty, hhead⟩, honly⟩, hdef⟩ := hcond
            refine List.mem_filter.mpr ⟨?_, ?_⟩
            · refine List.mem_flatMap.mpr ⟨P, hPm, ?_⟩
              rw [hbo]
              rcases hTv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            · unfold pinOk
              simp only [Bool.and_eq_true, List.any_eq_true]
              refine ⟨⟨⟨hty, hhead⟩, ⟨P, hPm, ?_⟩⟩, ?_⟩
              · rw [hbo]
                have hTvB : ((T == nz && v == 1) || (T == z && v == 0)) = true := by
                  rcases hTv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                simp only [beq_self_eq_true, hnzNe, hTvB, onlyFrom_of_onlyPredMap honly, Bool.and_self]
              · obtain ⟨blk, hbm, hbId, hs, -⟩ := HFunc.defMap_mem hdm
                refine ⟨blk, hbm, sR, List.mem_of_getElem? hs, ?_⟩
                rw [hbId]; simp only [beq_iff_eq]; exact hdef
          · cases hc
      rcases hop with rfl | rfl
      · exact hcheck nz 1 hpeq (.inl ⟨rfl, rfl⟩)
      · exact hcheck z 0 hpeq (.inr ⟨rfl, rfl⟩)

/-- What the decisions read of a function, bound once (`Scope.of`): what the rules read, and the pins.  Every check binds it once per
    function and passes it (or its `Gvn.Scope`) to each call it makes; the defaults `Scope.of f` of `decPin`, `decEq` and
    `Gvn.Scope.of f` of `pinsOf`, `l2Ok` serve only the statements of the proofs (audited texts) and the tests, never a check. -/
structure Scope extends Gvn.Scope where
  /-- The well formed pins. -/
  pins : List (Nat × Nat × Nat)

/-- What the decisions read of `f`. -/
def Scope.of (f : HFunc) : Scope :=
  let G := Gvn.Scope.of f
  ⟨G, pinsOf f G⟩

/-- The pins of `f` are well formed. -/
theorem pinWf_of_mem {f : HFunc} (hP : hPre f = true) {p : Nat × Nat × Nat} (hp : p ∈ pinsOf f) :
    PinWf f p.1 p.2.1 p.2.2 :=
  pinWf_of_pinOk hP (List.mem_filter.mp hp).2

/-! ## The pins hold in the region their target dominates -/

section pins

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc}

/-- At block `b`, each pin whose target is an ancestor-or-self of `b` holds: its value is the integer it is pinned to. -/
def PinInv (f : HFunc) (e : HEnv) (b : Nat) : Prop :=
  ∀ p ∈ pinsOf f, f.dom.Anc p.1 b → e[p.2.1]? = some (.int 1 p.2.2)

/-- A statement of a block the target of a pin dominates does not define the pinned value. -/
theorem pin_not_def (hP : hPre f = true) {p : Nat × Nat × Nat} (hp : p ∈ pinsOf f) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hanc : f.dom.Anc p.1 b) : p.2.1 ∉ s.dsts.map (·.1) := by
  intro hrs
  obtain ⟨-, -, -, bR, kR, blkR, sR, hbR, hsR, hrR, hRT, hne⟩ := pinWf_of_mem hP hp
  obtain ⟨rfl, -, -, -⟩ := AliasGen.same_stmt hP hbR hsR hrR hb hs hrs
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
  exact hne (Steps.DomTree.anc_antisymm hroot hre hanc hRT).symm

/-- A statement keeps the pins. -/
theorem pinInv_step (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} {structs : List (String × List Ty)}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {vals : List H.Val} (hI : PinInv f e b) (hbv : H.bindVals structs e s.dsts vals = some e₁) :
    PinInv f e₁ b := fun p hp hanc => by
  rw [(bindVals_get hbv).1 p.2.1 (pin_not_def hP hp hb hr hs hanc)]
  exact hI p hp hanc

/-- Entering a block keeps the pins: a pinned value is no phi. -/
theorem pinInv_enter (hP : hPre f = true) {b : Nat} {blk : HBlock} {structs : List (String × List Ty)}
    (hb : f.block? b = some blk) {env env₁ : HEnv} {prev : Option Nat} (hI : PinInv f env b)
    (he : H.enter structs env prev blk = some env₁) : PinInv f env₁ b := fun p hp hanc => by
  obtain ⟨-, -, -, bR, kR, blkR, sR, hbR, hsR, hrR, -, -⟩ := pinWf_of_mem hP hp
  rw [enter_get he p.2.1 (fun hx => by
    obtain ⟨φ, hφ, hφv⟩ := List.mem_map.mp hx
    have hph := AliasGen.phiAt_of_hblock hb hφ
    rw [hφv] at hph
    exact hph.not_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hbR hsR hrR))]
  exact hI p hp hanc

/-- The terminator `br r nz z` that goes to `dest`: `r` is a scalar and `dest` is `nz` when its word is not zero. -/
theorem stepTerm_br_goto {I : ExecutionEnv} {e : HEnv} {st : H.State} {r nz z dest : Nat}
    (h : H.stepTerm I e st (.base (.br (.var r) nz z)) = .goto dest) :
    ∃ X, e[r]? = some X ∧ X.isScalar = true ∧ dest = (if st.word X != 0 then nz else z) := by
  simp only [H.stepTerm, H.evalOp] at h
  rcases hX : e[r]? with _ | X
  · rw [hX] at h; cases h
  · rw [hX] at h
    by_cases hs : X.isScalar = true
    · simp only [hs, ite_true, H.TRes.goto.injEq] at h
      exact ⟨X, rfl, hs, h.symm⟩
    · simp [hs] at h

/-- A block end keeps the pins: the pin whose target the edge enters holds by the branch that takes it (the edge is the only one that
    enters the target, and the pinned value is an `i1`), and the others by the pins at the end of the block. -/
theorem pinInv_edge (hP : hPre f = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State} {dest : Nat} (hI : PinInv f e b)
    (hfit : EnvFits c.structs f e) (ht : H.stepTerm I e st blk.term = .goto dest) : PinInv f e dest := by
  rintro ⟨T, r, v⟩ hp hanc
  simp only at hanc ⊢
  have hsucc : dest ∈ blk.term.succs := stepTerm_goto ht
  by_cases hd : T = dest
  · obtain ⟨hty, -, ⟨P, blkP, nz, z, hPb, hPt, hnz, hv, honly⟩, -⟩ := pinWf_of_mem hP hp
    obtain rfl : b = P := honly b blk hb (hd ▸ hsucc)
    obtain rfl : blk = blkP := Option.some.inj (hb.symm.trans hPb)
    rw [hPt] at ht
    obtain ⟨X, hX, hXs, hdest⟩ := stepTerm_br_goto ht
    obtain ⟨k, rfl, hk⟩ := FoldRules.fit_int (hfit r _ X (Steps.mem_of_lookup (l := Cfg.declsOf f) hty) hX) (by decide)
    simp only [H.State.word, H.Val.word] at hdest
    rw [hX]
    by_cases h0 : k = 0
    · subst h0
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdest
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (by omega) hnz
      · rw [show v = 0 from h2]
    · have h1 : k = 1 := by omega
      subst h1
      simp only [bne_iff_ne, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte] at hdest
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [show v = 1 from h2]
      · exact absurd (by omega) hnz
  · rcases Steps.DomTree.anc_of_edge (hPre_valid hP) hr (edge_skel.mpr ⟨blk, hb, hsucc⟩) hanc with h | h
    · exact absurd h hd
    · exact hI _ hp h

/-- The entry block: no pin holds there, since its target is no ancestor of the entry but the entry itself. -/
theorem pinInv_init (hP : hPre f = true) {blk : HBlock} {structs : List (String × List Ty)} {args : List H.Val} {env : HEnv}
    (hb : f.blocks.head? = some blk) (hp : H.bindVals structs {} f.params args = some env) : PinInv f env blk.id := by
  intro p hp' hanc
  obtain ⟨-, hent, -⟩ := pinWf_of_mem hP hp'
  have hroot : f.dom.idom.find? blk.id = none := (entry_inv hP hb hp).2.2
  rcases hanc.inv with h | ⟨i, hi, -⟩
  · exact absurd (by rw [hb]; simp [h]) hent
  · rw [hroot] at hi; cases hi

end pins

/-! ## The decided conditions -/

/-- The entries of `L₂`, each justified by the entries after it, read as aliases: a value `y` is the operand a G2c rule gives its
    definition (`Gvn.ruleEntryOk`), or the result of an earlier statement of the same `Gvn.pureCls` instruction (`LicmHoist.entryOkBy`).
    So an entry may rest on later ones: `v9 = extract_value v8 1` is `v5 = extract_value v4 1` through `v8 ↦ v4`.  `G` is what the
    rules read of `f`, bound by the caller once per function. -/
def l2Ok (f : HFunc) (L₂ : List (Nat × Operand)) (G : Gvn.Scope := Gvn.Scope.of f) : Bool :=
  match L₂ with
  | [] => true
  | p :: L => l2Ok f L G && ((match p.2 with
      | .var r => LicmHoist.entryOkBy Gvn.pureCls G.stmtDefs G.defs G.dom L p.1 r
      | .imm .. => false) || Gvn.ruleEntryOk G f L p.1 p.2)

/-- The pure statement `s` compares a value with itself or folds, once its instruction is read through `L₂`: to `t`. -/
def decSelf (L₂ : List (Nat × Operand)) (s : HStmt) (t : Operand) : Bool :=
  Gvn.pureOne s.inst && Gvn.constOf s.dsts (s.inst.mapOps (aliasOp L₂)) == some t

/-- The pure statement `s` at `(B, k)` and an earlier `i1` that a pin gives the value `t` at `B` have one instruction, both read through
    `L₂`.  `S` is what the decisions read of `f`, bound by the caller once per function. -/
def decPin (f : HFunc) (L₂ : List (Nat × Operand)) (B k : Nat) (s : HStmt) (t : Operand) (S : Scope := Scope.of f) : Bool :=
  Gvn.pureOne s.inst && S.pins.any fun p =>
    t == .imm 1 p.2.2 && S.dom.anc p.1 B && Steps.useOk S.defs S.dom B k (.var p.2.1) &&
      f.blocks.any fun B' => B'.body.any fun sr => sr.dsts.map (·.1) == [p.2.1] && Gvn.pureOne sr.inst &&
        decide (sr.inst.mapOps (aliasOp L₂) = s.inst.mapOps (aliasOp L₂))

/-- `eq a (imm w n)` or `eq (imm w n) a` on a variable `a`: `(a, w, n)`. -/
def eqImmOf : HInst → Option (Nat × Nat × Nat)
  | .base (.cmp .eq (.var a) (.imm w n)) => some (a, w, n)
  | .base (.cmp .eq (.imm w n) (.var a)) => some (a, w, n)
  | _ => none

/-- A comparison or an `is_zero`: an instruction that reads of each operand only whether it is a scalar, its width and its word. -/
def wordRead : HInst → Bool
  | .base (.cmp ..) => true
  | .base (.isZero _) => true
  | _ => false

/-- The comparison or `is_zero` `s` at `(B, k)` folds to `t` once read through `L₂` and with `a` read as the immediate `imm w n`, where
    an earlier `i1` that a pin gives 1 at `B` is `eq a (imm w n)` (read through `L₂`).  There the `eq` gave 1, so `a`'s value is a
    scalar of the immediate's bits and word (H compares values of one width), which is all `s` reads of it. -/
def decEq (f : HFunc) (L₂ : List (Nat × Operand)) (B k : Nat) (s : HStmt) (t : Operand) (S : Scope := Scope.of f) : Bool :=
  wordRead s.inst && S.pins.any fun p =>
    p.2.2 == 1 && S.dom.anc p.1 B && Steps.useOk S.defs S.dom B k (.var p.2.1) &&
      f.blocks.any fun B' => B'.body.any fun sr => sr.dsts.map (·.1) == [p.2.1] && Gvn.pureOne sr.inst &&
        match eqImmOf (sr.inst.mapOps (aliasOp L₂)) with
        | some (a, w, n) => Gvn.constOf s.dsts ((s.inst.mapOps (aliasOp L₂)).mapOps (aliasOp [(a, .imm w n)])) == some t
        | none => false

/-- Fast `decPin` using `S.stmtDefs` (`O(log S)`) and pre-mapping `s.inst` once (`decPin_of_decPinM`). -/
def decPinM (L₂ : List (Nat × Operand)) (B k : Nat) (s : HStmt) (t : Operand)
    (G : Gvn.Scope) (pins : List (Nat × Nat × Nat)) : Bool :=
  if !Gvn.pureOne s.inst then false
  else
    let LM : Steps.NatMap Operand := .ofList L₂
    let sm := s.inst.mapOps (ImmFold.aliasOpM LM)
    pins.any fun p =>
      t == .imm 1 p.2.2 && G.dom.anc p.1 B && Steps.useOk G.defs G.dom B k (.var p.2.1) &&
        match G.stmtDefs.find? p.2.1 with
        | some (_, _, sr) => sr.dsts.map (·.1) == [p.2.1] && Gvn.pureOne sr.inst &&
            decide (sr.inst.mapOps (ImmFold.aliasOpM LM) = sm)
        | none => false

theorem decPin_of_decPinM {f : HFunc} {L₂ : List (Nat × Operand)} {B k : Nat} {s : HStmt} {t : Operand}
    {pins : List (Nat × Nat × Nat)} (hpins : ∀ p ∈ pins, p ∈ pinsOf f (Gvn.Scope.of f))
    (h : decPinM L₂ B k s t (Gvn.Scope.of f) pins = true) :
    decPin f L₂ B k s t (Scope.of f) = true := by
  unfold decPinM at h
  cases hp1 : Gvn.pureOne s.inst with
  | false => rw [hp1] at h; simp at h
  | true =>
    rw [hp1] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨p, hpm, ⟨⟨⟨ht, hanc⟩, hu⟩, hdef⟩⟩ := h
    unfold decPin
    simp only [hp1, Bool.true_and, List.any_eq_true, Bool.and_eq_true]
    refine ⟨p, hpins p hpm, ⟨⟨⟨ht, hanc⟩, hu⟩, ?_⟩⟩
    cases hdm : (Gvn.Scope.of f).stmtDefs.find? p.2.1 with
    | none => rw [hdm] at hdef; cases hdef
    | some d =>
      obtain ⟨bR, kR, sr⟩ := d
      rw [hdm] at hdef
      obtain ⟨blk, hbm, -, hs, -⟩ := HFunc.defMap_mem hdm
      refine ⟨blk, hbm, sr, List.mem_of_getElem? hs, ?_⟩
      simpa only [ImmFold.aliasOpM_eq, Bool.and_eq_true] using hdef

/-- Fast `decEq` using `S.stmtDefs` (`O(log S)`) and pre-mapping `s.inst` once (`decEq_of_decEqM`). -/
def decEqM (L₂ : List (Nat × Operand)) (B k : Nat) (s : HStmt) (t : Operand)
    (G : Gvn.Scope) (pins : List (Nat × Nat × Nat)) : Bool :=
  if !wordRead s.inst then false
  else
    let LM : Steps.NatMap Operand := .ofList L₂
    let sm := s.inst.mapOps (ImmFold.aliasOpM LM)
    pins.any fun p =>
      p.2.2 == 1 && G.dom.anc p.1 B && Steps.useOk G.defs G.dom B k (.var p.2.1) &&
        match G.stmtDefs.find? p.2.1 with
        | some (_, _, sr) => sr.dsts.map (·.1) == [p.2.1] && Gvn.pureOne sr.inst &&
            match eqImmOf (sr.inst.mapOps (ImmFold.aliasOpM LM)) with
            | some (a, w, n) => Gvn.constOf s.dsts (sm.mapOps (aliasOp [(a, .imm w n)])) == some t
            | none => false
        | none => false

theorem decEq_of_decEqM {f : HFunc} {L₂ : List (Nat × Operand)} {B k : Nat} {s : HStmt} {t : Operand}
    {pins : List (Nat × Nat × Nat)} (hpins : ∀ p ∈ pins, p ∈ pinsOf f (Gvn.Scope.of f))
    (h : decEqM L₂ B k s t (Gvn.Scope.of f) pins = true) :
    decEq f L₂ B k s t (Scope.of f) = true := by
  unfold decEqM at h
  cases hwr : wordRead s.inst with
  | false => rw [hwr] at h; simp at h
  | true =>
    rw [hwr] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨p, hpm, ⟨⟨⟨hv, hanc⟩, hu⟩, hdef⟩⟩ := h
    unfold decEq
    simp only [hwr, Bool.true_and, List.any_eq_true, Bool.and_eq_true]
    refine ⟨p, hpins p hpm, ⟨⟨⟨hv, hanc⟩, hu⟩, ?_⟩⟩
    cases hdm : (Gvn.Scope.of f).stmtDefs.find? p.2.1 with
    | none => rw [hdm] at hdef; cases hdef
    | some d =>
      obtain ⟨bR, kR, sr⟩ := d
      rw [hdm] at hdef
      obtain ⟨blk, hbm, -, hs, -⟩ := HFunc.defMap_mem hdm
      refine ⟨blk, hbm, sr, List.mem_of_getElem? hs, ?_⟩
      simpa only [ImmFold.aliasOpM_eq, Bool.and_eq_true] using hdef

section dec

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc}

theorem aliasOp_nil (o : Operand) : aliasOp [] o = o := by
  cases o <;> rfl

theorem mapOps_aliasOp_nil (i : HInst) : i.mapOps (aliasOp []) = i := by
  have : aliasOp [] = fun o => o := funext aliasOp_nil
  rw [this]
  exact hinst_mapOps_id i

/-- What a `pureVal` is: the instruction runs to that value, whatever the execution environment. -/
theorem pureVal_ok {e : HEnv} {st : H.State} {i : HInst} {w : H.Val} (hp : Gvn.pureOne i = true)
    (h : pureVal c e st i = some w) : ∃ st', H.stepInst c I e st i = .ok [w] st' := by
  unfold pureVal at h
  rw [Gvn.stepInst_pureOne_env (I := I) (I' := default) hp]
  split at h
  · next w' st' hs =>
    cases h
    exact ⟨st', hs⟩
  · cases h

/-- The value of a variable `y` in scope at the point whose definition is the pure statement `i`: `pureVal` of `i`. -/
theorem def_val_at (hP : hPre f = true) {b k : Nat} {e : HEnv} {st : H.State} (hd : DefPoint (pureSpec c) f b k e st)
    {y : Nat} {i : HInst} (hdom : DomAt f.skel f.dom b k y) (hi : defInst f y = some i) (hpi : Gvn.pureOne i = true) :
    ∃ Y, e[y]? = some Y ∧ pureVal c e st i = some Y := by
  obtain ⟨by', ky, blky, sy, ty, hby, hsy, hdy, rfl⟩ := Gvn.defInst_spec hP hi
  have hsupp : (pureSpec c).supp sy = true := by simp [Gvn.pureSpec, Gvn.pureSupp, hdy, hpi]
  obtain ⟨-, Y, hY, hv⟩ := hd by' ky blky sy hby hsy hsupp y (by simp [hdy]) hdom
  exact ⟨Y, hY, hv⟩

/-- A statement `s₁` a G2c rule gives the operand `t` once read through `L`, whose operands read through `L` as they are, and the
    definitions of whose operands so read hold (`DefVals`): its value at the point (`pureVal`) is `t`'s. -/
theorem rule_val_at {L : List (Nat × Operand)} {s₁ : HStmt} {t : Operand} (hok : Gvn.ruleOk (Gvn.Scope.of f) L s₁ t = true) {e : HEnv}
    {st : H.State} (hag : ∀ o ∈ s₁.inst.ops, H.evalOp e (aliasOp L o) = H.evalOp e o)
    (hD : DefVals c f (s₁.inst.mapOps (aliasOp L)) e st) (hfit : EnvFits c.structs f e) (hX : IntVars (intSrcs f) e)
    {Y : H.Val} (hY : pureVal c e st s₁.inst = some Y) : H.evalOp e t = some Y := by
  simp only [Gvn.ruleOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hp, hmem⟩ := hok
  obtain ⟨st', hm⟩ := pureVal_ok (c := c) (I := default) hp hY
  have hm' : H.stepInst c default e st (s₁.inst.mapOps (aliasOp L)) = .ok [Y] st' := by
    rw [Cfg.stepInst_mapOps c default st (aliasOp L) s₁.inst hag]; exact hm
  have hft := fitAt_tysOf hfit
  simp only [Gvn.ruleTargets_of, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · obtain ⟨x, hx, hxe⟩ := Gvn.const_val h.symm hm'
    obtain rfl := List.singleton_inj.mp hx
    exact hxe
  · obtain ⟨⟨v', o⟩, hid, he⟩ := Option.map_eq_some_iff.mp h.symm
    obtain rfl : o = t := he
    obtain ⟨t', op, a, a', hse, hrec⟩ := identR_eq hid
    have hst : HStep c default e st s₁ (.ok [Y] st') := HStep.ok hm
    subst hse
    obtain ⟨x, hx, hxe⟩ := FoldRules.hid_identity hft (hag a (by simp [HInst.ops, Inst.args]))
      (hag a' (by simp [HInst.ops, Inst.args])) hrec hst
    obtain rfl := List.singleton_inj.mp hx
    exact hxe
  · obtain ⟨x, hx, hxe⟩ := Gvn.cancel_val h.symm hm' hD hft
    obtain rfl := List.singleton_inj.mp hx
    exact hxe
  · obtain ⟨x, hx, hxe⟩ := Gvn.subSelf_val h.symm hm' hD hft
    obtain rfl := List.singleton_inj.mp hx
    exact hxe
  · obtain ⟨x, hx, hxe⟩ := Gvn.shift_val h.symm hm' hX hft
    obtain rfl := List.singleton_inj.mp hx
    exact hxe

/-- Operands in scope at a point read as they are through aliases whose entries hold there. -/
theorem agree_of_vals {L : List (Nat × Operand)} {b k : Nat} {e : HEnv}
    (hv : ∀ y t, L.lookup y = some t → DomAt f.skel f.dom b k y → ∃ Y, e[y]? = some Y ∧ H.evalOp e t = some Y) {i : HInst}
    (hsc : ∀ y, Operand.var y ∈ i.ops → DomAt f.skel f.dom b k y) : ∀ o ∈ i.ops, H.evalOp e (aliasOp L o) = H.evalOp e o := by
  intro o ho
  cases o with
  | imm w n => rfl
  | var y =>
    show H.evalOp e ((L.lookup y).getD (.var y)) = H.evalOp e (.var y)
    cases hl : L.lookup y with
    | none => rfl
    | some t =>
      obtain ⟨Y, hY, ht⟩ := hv y t hl (hsc y ho)
      show H.evalOp e t = e[y]?
      rw [ht, hY]

/-- An entry of `L₂` holds at a point where the entered value is in scope, and its operand is in scope there: by the statement that
    defines the value, which is a `pureCls` instruction an earlier statement repeats once read through the later entries, or a G2c rule
    gives an operand once read through them.  By induction on `L₂`. -/
theorem l2_val_scope (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State} (hd : DefPoint (pureSpec c) f b k e st)
    (hfit : EnvFits c.structs f e) (hX : IntVars (intSrcs f) e) :
    ∀ (L₂ : List (Nat × Operand)), l2Ok f L₂ = true → ∀ (y : Nat) (t : Operand), L₂.lookup y = some t →
      DomAt f.skel f.dom b k y → (∃ Y, e[y]? = some Y ∧ H.evalOp e t = some Y) ∧ ∀ x, t = .var x → DomAt f.skel f.dom b k x
  | [], _, _, _, hl, _ => by cases hl
  | (w, o) :: L, hL, y, t, hl, hy => by
    simp only [l2Ok, Bool.and_eq_true] at hL
    obtain ⟨hL', h⟩ := hL
    have ih := l2_val_scope hP hb hr hd hfit hX L hL'
    have hag : ∀ i : HInst, (∀ y', Operand.var y' ∈ i.ops → DomAt f.skel f.dom b k y') →
        ∀ o' ∈ i.ops, H.evalOp e (aliasOp L o') = H.evalOp e o' := fun _ hsc =>
      agree_of_vals (fun y' t' hl' hy' => (ih y' t' hl' hy').1) hsc
    have hsc' : ∀ i : HInst, (∀ y', Operand.var y' ∈ i.ops → DomAt f.skel f.dom b k y') →
        ∀ y', Operand.var y' ∈ (i.mapOps (aliasOp L)).ops → DomAt f.skel f.dom b k y' := fun i hsc y' hy' => by
      rw [RenameDef.ops_mapOps] at hy'
      obtain ⟨o', ho', he⟩ := List.mem_map.mp hy'
      cases o' with
      | imm w n => cases he
      | var z =>
        change (L.lookup z).getD (.var z) = .var y' at he
        cases hl' : L.lookup z with
        | none =>
          rw [hl'] at he
          cases he
          exact hsc _ ho'
        | some t' =>
          rw [hl'] at he
          exact (ih z t' hl' (hsc z ho')).2 y' he
    obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
    simp only [List.lookup] at hl
    cases hyw : (y == w) with
    | false =>
      simp only [hyw] at hl
      exact ih y t hl hy
    | true =>
      simp only [hyw, Option.some.injEq] at hl
      rw [← hl]
      have hyw' : y = w := by simpa using hyw
      rw [← hyw'] at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · cases o with
        | imm w n => cases h
        | var r =>
          obtain ⟨b₁, k₁, blk₁, sw, bv, kv, blkv, sv, ty, hb₁, hs₁, hdw, hcw, hdom, hbv, hsv, hdv, hiv, hcv⟩ :=
            LicmHoist.entryWfBy_of_entryOkBy hP h
          have hSw : StmtAt f.skel b₁ k₁ y := stmtAt_of_hblock hb₁ hs₁ (by simp [hdw])
          have hrdom : DomAt f.skel f.dom b k r := AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSw hy (.inr hdom)
          have hsw : (pureSpec c).supp sw = true := Gvn.pureSupp_of hdw hcw
          have hsv' : (pureSpec c).supp sv = true := Gvn.pureSupp_of hdv hcv
          obtain ⟨hopd, Y, hY, hvY⟩ := hd b₁ k₁ blk₁ sw hb₁ hs₁ hsw y (by simp [hdw]) hy
          obtain ⟨-, R, hR, hvR⟩ := hd bv kv blkv sv hbv hsv hsv' r (by simp [hdv]) hrdom
          have hvY' : pureVal c e st sw.inst = some Y := hvY
          have hvR' : pureVal c e st sv.inst = some R := hvR
          have hm : pureVal c e st (sw.inst.mapOps (aliasOp L)) = pureVal c e st sw.inst := by
            unfold pureVal
            rw [Cfg.stepInst_mapOps c default st (aliasOp L) sw.inst (hag sw.inst fun y' hy' =>
              AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSw hy (.inr (hopd _ hy' y' rfl)))]
          rw [hiv, hm, hvY'] at hvR'
          obtain rfl := Option.some.inj hvR'
          exact ⟨⟨Y, hY, hR⟩, fun x hx => by cases hx; exact hrdom⟩
      · obtain ⟨b₁, k₁, blk₁, s₁, ty, hb₁, hs₁, hd₁, hok, hdom⟩ := Gvn.ruleWf_of hP h
        have hSw : StmtAt f.skel b₁ k₁ y := stmtAt_of_hblock hb₁ hs₁ (by simp [hd₁])
        have hsupp : (pureSpec c).supp s₁ = true := by
          simp only [Gvn.ruleOk, Bool.and_eq_true] at hok
          simp [Gvn.pureSpec, Gvn.pureSupp, hd₁, hok.1]
        obtain ⟨hopd, Y, hY, hvY⟩ := hd b₁ k₁ blk₁ s₁ hb₁ hs₁ hsupp y (by simp [hd₁]) hy
        have hscope : ∀ y', Operand.var y' ∈ s₁.inst.ops → DomAt f.skel f.dom b k y' := fun y' hy' =>
          AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSw hy (.inr (hopd _ hy' y' rfl))
        have hD : DefVals c f (s₁.inst.mapOps (aliasOp L)) e st := fun y' i hy' hi hpi =>
          def_val_at hP hd (hsc' s₁.inst hscope y' hy') hi hpi
        exact ⟨⟨Y, hY, rule_val_at hok (hag s₁.inst hscope) hD hfit hX hvY⟩, fun x hx =>
          AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSw hy (.inr (hdom x hx))⟩

/-- An entry of `L₂` holds at a point where the entered value is in scope. -/
theorem l2_val (hP : hPre f = true) {L₂ : List (Nat × Operand)} (hL : l2Ok f L₂ = true) {y : Nat} {t : Operand}
    (hl : L₂.lookup y = some t) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State} (hd : DefPoint (pureSpec c) f b k e st)
    (hfit : EnvFits c.structs f e) (hX : IntVars (intSrcs f) e) (hy : DomAt f.skel f.dom b k y) :
    ∃ Y, e[y]? = some Y ∧ H.evalOp e t = some Y :=
  (l2_val_scope hP hb hr hd hfit hX L₂ hL y t hl hy).1

/-- An instruction whose operands are in scope at the point reads them as the entries of `L₂` say. -/
theorem l2_agree (hP : hPre f = true) {L₂ : List (Nat × Operand)} (hL : l2Ok f L₂ = true) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hd : DefPoint (pureSpec c) f b k e st) (hfit : EnvFits c.structs f e) (hX : IntVars (intSrcs f) e) {i : HInst}
    (hsc : ∀ y, Operand.var y ∈ i.ops → DomAt f.skel f.dom b k y) : ∀ o ∈ i.ops, H.evalOp e (aliasOp L₂ o) = H.evalOp e o :=
  agree_of_vals (fun _ _ hl hy => l2_val hP hL hl hb hr hd hfit hX hy) hsc

/-- What `wordRead` reads. -/
theorem wordRead_cases {i : HInst} (h : wordRead i = true) :
    (∃ op a b, i = .base (.cmp op a b)) ∨ ∃ a, i = .base (.isZero a) := by
  unfold wordRead at h
  split at h
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · cases h

theorem wordRead_pure {i : HInst} (h : wordRead i = true) : Gvn.pureOne i = true := by
  rcases wordRead_cases h with ⟨op, a, b, rfl⟩ | ⟨a, rfl⟩ <;> rfl

/-- What `eqImmOf` reads. -/
theorem eqImmOf_spec {i : HInst} {a w n : Nat} (h : eqImmOf i = some (a, w, n)) :
    i = .base (.cmp .eq (.var a) (.imm w n)) ∨ i = .base (.cmp .eq (.imm w n) (.var a)) := by
  unfold eqImmOf at h
  split at h <;> cases h
  · exact .inl rfl
  · exact .inr rfl

/-- A comparison that gives values: its operands are scalars of one width, and it gives their comparison at the state. -/
theorem stepInst_cmp_vals {e : HEnv} {st st' : H.State} {op : CmpOp} {a b : Operand} {vals : List H.Val}
    (h : H.stepInst c I e st (.base (.cmp op a b)) = .ok vals st') :
    ∃ X Y, H.evalOp e a = some X ∧ H.evalOp e b = some Y ∧ X.isScalar = true ∧ Y.isScalar = true ∧ X.bits = Y.bits ∧
      vals = [.int 1 (if op.eval X.bits (st.word X) (st.word Y) then 1 else 0)] := by
  simp only [H.stepInst] at h
  cases ha : H.evalOp e a with
  | none => simp [ha] at h
  | some X =>
    cases hb : H.evalOp e b with
    | none =>
      simp [ha, hb] at h
      split at h <;> cases h
    | some Y =>
      simp only [ha, hb] at h
      by_cases hXs : X.isScalar = true
      · by_cases hYs : Y.isScalar = true
        · simp only [hXs, hYs, ite_true] at h
          by_cases hXY : X.bits = Y.bits
          · rw [ite_eq_left (beq_iff_eq.mpr hXY)] at h
            injection h with h1
            exact ⟨X, Y, rfl, rfl, hXs, hYs, hXY, h1.symm⟩
          · simp [hXY] at h
        · simp [hXs, hYs] at h
      · simp [hXs] at h

/-- An `eq` of `x` and an immediate that gives 1: `x` is a scalar with the immediate's bits and word (H compares only operands of
    one width, `H.stepInst`'s `cmp`, `Fe/Sonatina/H/Inst.lean:456`). -/
theorem eq_imm_one {e : HEnv} {st st' : H.State} {x : Operand} {w n : Nat}
    (h : H.stepInst c I e st (.base (.cmp .eq x (.imm w n))) = .ok [.int 1 1] st' ∨
      H.stepInst c I e st (.base (.cmp .eq (.imm w n) x)) = .ok [.int 1 1] st') :
    ∃ X, H.evalOp e x = some X ∧ X.isScalar = true ∧ X.bits = w ∧ st.word X = n := by
  have hn : st.word (.int w n) = n := by simp [H.State.word, H.Val.word]
  rcases h with h | h
  · obtain ⟨X, Y, hX, hY, hXs, -, hb, hv⟩ := stepInst_cmp_vals h
    obtain rfl : H.Val.int w n = Y := Option.some.inj hY
    have hc : CmpOp.eval .eq X.bits (st.word X) (st.word (.int w n)) = true := by
      cases hc : CmpOp.eval .eq X.bits (st.word X) (st.word (.int w n))
      · simp [hc] at hv
      · rfl
    simp only [CmpOp.eval, beq_iff_eq] at hc
    exact ⟨X, hX, hXs, hb, hc.trans hn⟩
  · obtain ⟨Y, X, hY, hX, -, hXs, hb, hv⟩ := stepInst_cmp_vals h
    obtain rfl : H.Val.int w n = Y := Option.some.inj hY
    have hc : CmpOp.eval .eq (H.Val.int w n).bits (st.word (.int w n)) (st.word X) = true := by
      cases hc : CmpOp.eval .eq (H.Val.int w n).bits (st.word (.int w n)) (st.word X)
      · simp [hc] at hv
      · rfl
    simp only [CmpOp.eval, beq_iff_eq] at hc
    exact ⟨X, hX, hXs, hb.symm, hc.symm.trans hn⟩

/-- An `is_zero` whose operand, read through `g`, has a value of the same word (a scalar) steps as before. -/
theorem stepInst_isZero_congr {e : HEnv} {st st' : H.State} {a : Operand} {g : Operand → Operand} {vals : List H.Val}
    (hg : ∀ X, H.evalOp e a = some X → X.isScalar = true →
      ∃ X', H.evalOp e (g a) = some X' ∧ X'.isScalar = true ∧ X'.bits = X.bits ∧ st.word X' = st.word X)
    (h : H.stepInst c I e st (.base (.isZero a)) = .ok vals st') :
    H.stepInst c I e st (.base (.isZero (g a))) = .ok vals st' := by
  simp only [H.stepInst] at h ⊢
  cases ha : H.evalOp e a with
  | none => simp [ha] at h
  | some X =>
    simp only [ha] at h
    by_cases hXs : X.isScalar = true
    · obtain ⟨X', hX', hX's, -, hXw⟩ := hg X ha hXs
      simp only [hXs, ite_true] at h
      simp only [hX', hX's, ite_true, hXw]
      exact h
    · simp [hXs] at h

/-- An operand other than `var a` is itself through the one entry of `a`. -/
theorem aliasOp_one_ne {a : Nat} {t o : Operand} (h : o ≠ .var a) : aliasOp [(a, t)] o = o := by
  cases o with
  | var y =>
    have hya : (y == a) = false := by simpa using fun h' => h (by rw [h'])
    simp [aliasOp, List.lookup, hya]
  | imm _ _ => rfl

/-- A comparison whose operands, read through `g`, have values with the same bits and words (scalars both) steps as before. -/
theorem stepInst_cmp_congr {e : HEnv} {st st' : H.State} {op : CmpOp} {a b : Operand} {g : Operand → Operand}
    {vals : List H.Val}
    (hg : ∀ o, o = a ∨ o = b → ∀ X, H.evalOp e o = some X → X.isScalar = true →
      ∃ X', H.evalOp e (g o) = some X' ∧ X'.isScalar = true ∧ X'.bits = X.bits ∧ st.word X' = st.word X)
    (h : H.stepInst c I e st (.base (.cmp op a b)) = .ok vals st') :
    H.stepInst c I e st (.base (.cmp op (g a) (g b))) = .ok vals st' := by
  simp only [H.stepInst] at h ⊢
  cases ha : H.evalOp e a with
  | none => simp [ha] at h
  | some X =>
    cases hb : H.evalOp e b with
    | none =>
      simp [ha, hb] at h
      split at h <;> cases h
    | some Y =>
      simp only [ha, hb] at h
      by_cases hXs : X.isScalar = true
      · by_cases hYs : Y.isScalar = true
        · obtain ⟨X', hX', hX's, hXb, hXw⟩ := hg a (.inl rfl) X ha hXs
          obtain ⟨Y', hY', hY's, hYb, hYw⟩ := hg b (.inr rfl) Y hb hYs
          simp only [hXs, hYs, ite_true] at h
          simp only [hX', hY', hX's, hY's, ite_true, hXb, hYb, hXw, hYw]
          exact h
        · simp [hXs, hYs] at h
      · simp [hXs] at h

/-- A pure statement that the pins or a value against itself decide has the value `t`. -/
theorem hid_dec (hP : hPre f = true) {L₂ : List (Nat × Operand)} (hL : l2Ok f L₂ = true) {t : Operand} {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val}
    (hd : DefPoint (pureSpec c) f b k e st) (hfit : EnvFits c.structs f e) (hX : IntVars (intSrcs f) e)
    (hpin : PinInv f e b) (hst : HStep c I e st s (.ok vals st'))
    (hdec : decSelf L₂ s t = true ∨ decPin f L₂ b k s t = true) :
    ∃ x, vals = [x] ∧ H.evalOp e t = some x := by
  have hag := l2_agree hP hL hb hr hd hfit hX (i := s.inst) fun y hy =>
    ops_domAt hP hb hr hs (.var y) (by rw [← HInst.ops_eq_args]; exact hy) y rfl
  rcases hdec with h | h
  · simp only [decSelf, Bool.and_eq_true, beq_iff_eq] at h
    have hm : H.stepInst c I e st (s.inst.mapOps (aliasOp L₂)) = .ok vals st' := by
      rw [Cfg.stepInst_mapOps c I st (aliasOp L₂) s.inst hag]
      exact Gvn.stepInst_of_hstep h.1 hst
    exact Gvn.const_val h.2 hm
  · simp only [decPin, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hp, ⟨T, r, v⟩, hpm, ⟨⟨ht, hanc⟩, huse⟩, B', hB', sr, hsrm, ⟨hrd, hpr⟩, hinst⟩ := h
    simp only at ht hanc huse hrd
    have hpv : e[r]? = some (.int 1 v) := hpin (T, r, v) hpm (Steps.DomTree.anc_sound hanc)
    have hdomr : DomAt f.skel f.dom b k r := Steps.useOk_sound (DefinedH.hPre_ids hP) huse
    obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hsrm
    obtain ⟨ty, hty⟩ := Gvn.dsts_single hrd
    have hsupp : (pureSpec c).supp sr = true := by simp [Gvn.pureSpec, Gvn.pureSupp, hty, hpr]
    obtain ⟨hopd, W, hW, hvW⟩ := hd B'.id k' B' sr (hblock?_of_mem hP hB') hk' hsupp r (by simp [hty]) hdomr
    rw [hpv] at hW
    obtain rfl := Option.some.inj hW
    obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
    have hSr : StmtAt f.skel B'.id k' r := stmtAt_of_hblock (hblock?_of_mem hP hB') hk' (by simp [hty])
    have hagr := l2_agree hP hL hb hr hd hfit hX (i := sr.inst) fun y hy =>
      AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSr hdomr (.inr (hopd _ hy y rfl))
    have hm : H.stepInst c I e st sr.inst = .ok vals st' := by
      rw [← Cfg.stepInst_mapOps c I st (aliasOp L₂) sr.inst hagr, hinst, Cfg.stepInst_mapOps c I st (aliasOp L₂) s.inst hag]
      exact Gvn.stepInst_of_hstep hp hst
    obtain ⟨st'', hm'⟩ := pureVal_ok (c := c) (I := I) hpr hvW
    rw [hm] at hm'
    injection hm' with h1
    subst h1
    subst ht
    exact ⟨_, rfl, rfl⟩

/-- A comparison that `decEq` decides has the value `t`: the pinned `eq a (imm w n)` gave 1 at the state the comparison runs in
    (`PinInv`, and `DefPoint` of `pureSpec` for its statement), so `a`'s value is a scalar of the immediate's bits and word
    (`eq_imm_one`), which is all a comparison or an `is_zero` reads of it (`stepInst_cmp_congr`, `stepInst_isZero_congr`); read with
    `a` as the immediate, it folds to `t`. -/
theorem hid_decEq (hP : hPre f = true) {L₂ : List (Nat × Operand)} (hL : l2Ok f L₂ = true) {t : Operand} {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val}
    (hd : DefPoint (pureSpec c) f b k e st) (hfit : EnvFits c.structs f e) (hX : IntVars (intSrcs f) e)
    (hpin : PinInv f e b) (hst : HStep c I e st s (.ok vals st'))
    (hdec : decEq f L₂ b k s t = true) :
    ∃ x, vals = [x] ∧ H.evalOp e t = some x := by
  have hag := l2_agree hP hL hb hr hd hfit hX (i := s.inst) fun y hy =>
    ops_domAt hP hb hr hs (.var y) (by rw [← HInst.ops_eq_args]; exact hy) y rfl
  simp only [decEq, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hdec
  obtain ⟨hcmp, ⟨T, r, v⟩, hpm, ⟨⟨hv1, hanc⟩, huse⟩, B', hB', sr, hsrm, ⟨hrd, hpr⟩, hmatch⟩ := hdec
  simp only at hv1 hanc huse hrd
  subst hv1
  split at hmatch
  · rename_i a w n heqi
    simp only [beq_iff_eq] at hmatch
    have hpv : e[r]? = some (.int 1 1) := hpin (T, r, 1) hpm (Steps.DomTree.anc_sound hanc)
    have hdomr : DomAt f.skel f.dom b k r := Steps.useOk_sound (DefinedH.hPre_ids hP) huse
    obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hsrm
    obtain ⟨ty, hty⟩ := Gvn.dsts_single hrd
    have hsupp : (pureSpec c).supp sr = true := by simp [Gvn.pureSpec, Gvn.pureSupp, hty, hpr]
    obtain ⟨hopd, W, hW, hvW⟩ := hd B'.id k' B' sr (hblock?_of_mem hP hB') hk' hsupp r (by simp [hty]) hdomr
    rw [hpv] at hW
    obtain rfl := Option.some.inj hW
    obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
    have hSr : StmtAt f.skel B'.id k' r := stmtAt_of_hblock (hblock?_of_mem hP hB') hk' (by simp [hty])
    have hagr := l2_agree hP hL hb hr hd hfit hX (i := sr.inst) fun y hy =>
      AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSr hdomr (.inr (hopd _ hy y rfl))
    obtain ⟨st'', hm'⟩ := pureVal_ok (c := c) (I := I) hpr hvW
    have hmr : H.stepInst c I e st (sr.inst.mapOps (aliasOp L₂)) = .ok [.int 1 1] st'' := by
      rw [Cfg.stepInst_mapOps c I st (aliasOp L₂) sr.inst hagr]
      exact hm'
    obtain ⟨X, hXe, hXs, hXb, hXw⟩ : ∃ X, H.evalOp e (.var a) = some X ∧ X.isScalar = true ∧ X.bits = w ∧ st.word X = n := by
      refine eq_imm_one (c := c) (I := I) (st' := st'') ?_
      rcases eqImmOf_spec heqi with h' | h' <;> rw [h'] at hmr
      · exact .inl hmr
      · exact .inr hmr
    have hm₁ : H.stepInst c I e st (s.inst.mapOps (aliasOp L₂)) = .ok vals st' := by
      rw [Cfg.stepInst_mapOps c I st (aliasOp L₂) s.inst hag]
      exact Gvn.stepInst_of_hstep (wordRead_pure hcmp) hst
    have hga : ∀ o Y, H.evalOp e o = some Y → Y.isScalar = true → ∃ Y', H.evalOp e (aliasOp [(a, .imm w n)] o) = some Y' ∧
        Y'.isScalar = true ∧ Y'.bits = Y.bits ∧ st.word Y' = st.word Y := by
      intro o Y hY hYs
      by_cases hoa : o = .var a
      · subst hoa
        rw [hXe] at hY
        obtain rfl := Option.some.inj hY
        refine ⟨.int w n, by simp [aliasOp, List.lookup, H.evalOp], rfl, hXb.symm, ?_⟩
        rw [hXw]
        simp [H.State.word, H.Val.word]
      · rw [aliasOp_one_ne hoa]
        exact ⟨Y, hY, hYs, rfl, rfl⟩
    have hm₂ : H.stepInst c I e st ((s.inst.mapOps (aliasOp L₂)).mapOps (aliasOp [(a, .imm w n)])) = .ok vals st' := by
      rcases wordRead_cases hcmp with ⟨op, o₁, o₂, hsi⟩ | ⟨o₁, hsi⟩ <;> rw [hsi] at hm₁ ⊢
      · exact stepInst_cmp_congr (fun o _ => hga o) hm₁
      · exact stepInst_isZero_congr (hga _) hm₁
    exact Gvn.const_val hmatch hm₂
  · cases hmatch

end dec

/-! ## The entries and the client -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}

/-- The entries of `L` are each justified by the statement of `f` that defines the value: with aliases `L₂` each entry of which holds
    (`l2Ok`), it compares a value with itself or folds, repeats the instruction of an earlier pinned `i1`, or is a comparison or an
    `is_zero` that a pinned `eq` of a variable and an immediate decides. -/
def DecWf (f : HFunc) (L : List (Nat × Operand)) : Prop :=
  ∀ v t, L.lookup v = some t → ∃ (L₂ : List (Nat × Operand)) (b k : Nat) (blk : HBlock) (s : HStmt),
    f.block? b = some blk ∧ blk.body[k]? = some s ∧ s.dsts.map (·.1) = [v] ∧ l2Ok f L₂ = true ∧
      ((decSelf L₂ s t = true ∨ decPin f L₂ b k s t = true) ∨ decEq f L₂ b k s t = true)

/-- A condition so decided is the value of an immediate. -/
theorem dec_imm {L₂ : List (Nat × Operand)} {b k : Nat} {s : HStmt} {t : Operand}
    (h : (decSelf L₂ s t = true ∨ decPin f L₂ b k s t = true) ∨ decEq f L₂ b k s t = true) : ∃ w n, t = .imm w n := by
  rcases h with (h | h) | h
  · simp only [decSelf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.mp h.2
    exact ⟨_, _, hp.symm⟩
  · simp only [decPin, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨-, p, -, ⟨⟨ht, -⟩, -⟩, -⟩ := h
    exact ⟨_, _, ht⟩
  · simp only [decEq, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨-, p, -, -, B', -, sr, -, -, hmatch⟩ := h
    split at hmatch
    · simp only [beq_iff_eq] at hmatch
      obtain ⟨q, -, hq⟩ := Option.map_eq_some_iff.mp hmatch
      exact ⟨_, _, hq.symm⟩
    · cases hmatch

theorem dec_pure {L₂ : List (Nat × Operand)} {b k : Nat} {s : HStmt} {t : Operand}
    (h : (decSelf L₂ s t = true ∨ decPin f L₂ b k s t = true) ∨ decEq f L₂ b k s t = true) : Gvn.pureOne s.inst = true := by
  rcases h with (h | h) | h
  · simp only [decSelf, Bool.and_eq_true] at h; exact h.1
  · simp only [decPin, Bool.and_eq_true] at h; exact h.1
  · simp only [decEq, Bool.and_eq_true] at h
    exact wordRead_pure h.1

theorem DecWf.locatedDef (hW : DecWf f L) : AliasGen.LocatedDef f L := fun v o hl => by
  obtain ⟨L₂, ba, ka, bk, sv, hbl, hsv, hdv, -, hdec⟩ := hW v o hl
  obtain ⟨w, n, rfl⟩ := dec_imm hdec
  exact ⟨ba, ka, bk, sv, hbl, hsv, by simp [hdv], fun x hx => by cases hx⟩

/-- The pure facts, the fit of the environment, the integers of `intSrcs` and the pins along a run: the client of the aliases at
    `SimInv.eqSubV`.  Each decided condition is completed by the statement that defines it (`hid_dec`, `hid_decEq`). -/
def client (hP : hPre f = true) (hW : DecWf f L) :
    AliasGen.ClientV f L c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := EnvFits c.structs f e ∧ DefPoint (pureSpec c) f b k e st ∧ IntVars (intSrcs f) e ∧ PinInv f e b
  stepOk hb hr hs _ hV hd hst hbv _ hadv :=
    ⟨EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.1 hV.1 hadv) hbv fun hsupp => by
        obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
        exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩,
      intSrcs_step hP hb hs hd.2.2.1 hst hbv, pinInv_step hP hb hr hs hd.2.2.2 hbv⟩
  stepCall hb hr hs _ hV hd hsi hbv _ hadv _ :=
    ⟨EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.1 hV.1 hadv) hbv fun hsupp =>
        (pureSpec_not_call hsi hsupp).elim,
      intSrcs_call hP hb hs hsi hd.2.2.1 hbv, pinInv_step hP hb hr hs hd.2.2.2 hbv⟩
  hidStep hb hr hs _ _ hd hst hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨L₂, ba, ka, bk, sv, hbl, hsv, hdv, hL, hdec⟩ := hW v o hl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hdv]) hb hs (mem_of_idx hj)
      obtain ⟨x, rfl, hx⟩ := hdec.elim (hid_dec hP hL hb hr hs hd.2.1 hd.1 hd.2.2.1 hd.2.2.2 hst)
        (hid_decEq hP hL hb hr hs hd.2.1 hd.1 hd.2.2.1 hd.2.2.2 hst)
      obtain ⟨ty, hty⟩ := Gvn.dsts_single hdv
      obtain rfl : j = 0 := by
        rw [hty] at hj
        cases j with
        | zero => rfl
        | succ j => simp at hj
      exact ⟨x, rfl, hx⟩
  hidCall hb hr hs _ _ _ hsi hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨L₂, ba, ka, bk, sv, hbl, hsv, hdv, hL, hdec⟩ := hW v o hl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hdv]) hb hs (mem_of_idx hj)
      have := dec_pure hdec
      rw [hsi] at this
      simp [Gvn.pureOne] at this
  Pb e st prev b := EnvFits c.structs f e ∧ DefBlk (pureSpec c) f e st prev ∧ IntVars (intSrcs f) e ∧ PinInv f e b
  zero hb hi _ _ hpb he :=
    ⟨EnvFits.enter (declsNodup_of_hPre hP) (List.mem_of_find?_eq_some hb) hpb.1 (by rw [← enter_eq c I]; exact he),
      DefFacts.defPoint_zero hP hb hi hpb.2.1 he, intSrcs_enter hP hb hpb.2.2.1 he, pinInv_enter hP hb hpb.2.2.2 he⟩
  edge hb hr _ _ hd ht := ⟨hd.1, DefFacts.defPoint_edge hb hd.2.1, hd.2.2.1, pinInv_edge hP hb hr hd.2.2.2 hd.1 ht⟩
  init hb hbv _ := ⟨EnvFits.entry (I := I) (declsNodup_of_hPre hP) hbv, (fun _ hp => by cases hp),
    intSrcs_init hP hbv, pinInv_init hP hb hbv⟩

/-- Hop A: the decided conditions replaced by their immediates, at `Rel.eqSubV`. -/
theorem aliasSimV (hP : hPre f = true) (hW : DecWf f L) (c : H.Ctx) (I : ExecutionEnv) : FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (client hP hW)

/-! ### Frame-invariant EVM read extension (`l2OkFI`, `DecWfFI`) -/

/-- `l2Ok` extended to frame-invariant EVM reads (`Gvn.pureOrFrameInv`) and symmetric alias
    substitution (`entryOkByBoth`). -/
def l2OkFI (f : HFunc) (L₂ : List (Nat × Operand)) (G : Gvn.Scope := Gvn.Scope.of f) : Bool :=
  match L₂ with
  | [] => true
  | p :: L => l2OkFI f L G && ((match p.2 with
      | .var r => entryOkByBoth G L p.1 r
      | .imm .. => false) || Gvn.ruleEntryOk G f L p.1 p.2)

theorem l2_val_scope_fi (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hd : DefPoint (pureSpec c) f b k e st) (hfi : DefPoint (Gvn.frameInvSpec c I) f b k e st)
    (hfit : EnvFits c.structs f e) (hX : IntVars (intSrcs f) e) :
    ∀ (L₂ : List (Nat × Operand)), l2OkFI f L₂ = true → ∀ (y : Nat) (t : Operand), L₂.lookup y = some t →
      DomAt f.skel f.dom b k y → (∃ Y, e[y]? = some Y ∧ H.evalOp e t = some Y) ∧
        (∀ x, t = .var x → DomAt f.skel f.dom b k x)
  | [], _, _, _, hl, _ => by simp [List.lookup] at hl
  | (w, o) :: L, hL, y, t, hl, hy => by
    simp only [l2OkFI, Bool.and_eq_true] at hL
    have ih := l2_val_scope_fi hP hb hr hd hfi hfit hX L hL.1
    by_cases hyw : y = w
    · subst hyw
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
      have hag : ∀ i : HInst, (∀ y', Operand.var y' ∈ i.ops → DomAt f.skel f.dom b k y') →
          ∀ u ∈ i.ops, H.evalOp e (aliasOp L u) = H.evalOp e u := fun i hsc =>
        agree_of_vals (fun y' t' hl' hy' => (ih y' t' hl' hy').1) hsc
      have hsc' : ∀ i : HInst, (∀ y', Operand.var y' ∈ i.ops → DomAt f.skel f.dom b k y') →
          ∀ y', Operand.var y' ∈ (i.mapOps (aliasOp L)).ops → DomAt f.skel f.dom b k y' := fun i hsc y' hy' => by
        rw [RenameDef.ops_mapOps] at hy'
        obtain ⟨u, hu, heq⟩ := List.mem_map.mp hy'
        cases u with
        | imm _ _ => simp [aliasOp] at heq
        | var z =>
          cases hlz : L.lookup z with
          | none =>
            simp only [aliasOp, hlz, Option.getD_none, Operand.var.injEq] at heq
            subst heq; exact hsc z hu
          | some t' =>
            simp only [aliasOp, hlz, Option.getD_some] at heq
            exact (ih z t' hlz (hsc z hu)).2 y' heq
      rcases Bool.or_eq_true_iff.mp hL.2 with h | h
      · cases o with
        | imm w n => cases h
        | var r =>
          unfold entryOkByBoth at h
          cases hdm1 : (Gvn.Scope.of f).stmtDefs.find? y with
          | none => simp [hdm1] at h
          | some q1 =>
            cases hdm2 : (Gvn.Scope.of f).stmtDefs.find? r with
            | none => simp [hdm1, hdm2] at h
            | some q2 =>
              obtain ⟨b₁, k₁, sw⟩ := q1
              obtain ⟨bv, kv, sv⟩ := q2
              simp only [hdm1, hdm2] at h
              obtain ⟨blk₁, hbm₁, hbId₁, hs₁, -⟩ := HFunc.defMap_mem hdm1
              obtain ⟨blkv, hbmv, hbIdv, hsv, -⟩ := HFunc.defMap_mem hdm2
              have hb₁ : f.block? b₁ = some blk₁ := hbId₁ ▸ hblock?_of_mem hP hbm₁
              have hbv : f.block? bv = some blkv := hbIdv ▸ hblock?_of_mem hP hbmv
              cases hdw : sw.dsts with
              | nil => simp [hdw] at h
              | cons d₁ ds₁ =>
                cases ds₁ with
                | cons _ _ => simp [hdw] at h
                | nil =>
                  cases hdv : sv.dsts with
                  | nil => simp [hdw, hdv] at h
                  | cons d₂ ds₂ =>
                    cases ds₂ with
                    | cons _ _ => simp [hdw, hdv] at h
                    | nil =>
                      obtain ⟨w', tyw⟩ := d₁
                      obtain ⟨r', tyr⟩ := d₂
                      simp only [hdw, hdv, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                        decide_eq_true_eq] at h
                      obtain ⟨⟨⟨⟨⟨⟨hw', hr'⟩, hty⟩, hcw⟩, hcv⟩, huse⟩, hiv⟩ := h; subst w'; subst r'; subst tyr
                      have hdom : DomAt f.skel f.dom b₁ k₁ r := Steps.useOk_sound (DefinedH.hPre_ids hP) huse
                      have hSw : StmtAt f.skel b₁ k₁ y := stmtAt_of_hblock hb₁ hs₁ (by simp [hdw])
                      have hSv : StmtAt f.skel bv kv r := stmtAt_of_hblock hbv hsv (by simp [hdv])
                      have hrdom : DomAt f.skel f.dom b k r := AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSw hy (.inr hdom)
                      have getVal : ∀ (bx kx : Nat) (blkx : HBlock) (sx : HStmt) (x : Nat),
                          f.block? bx = some blkx → blkx.body[kx]? = some sx → sx.dsts = [(x, tyw)] →
                          Gvn.pureOrFrameInv sx.inst = true → DomAt f.skel f.dom b k x →
                          (∀ o ∈ sx.inst.ops, ∀ z, o = .var z → DomAt f.skel f.dom bx kx z) ∧
                          ∃ V, e[x]? = some V ∧ Gvn.envVal c I e st sx.inst = some V := fun bx kx blkx sx x hbx hsx hdx hcx hdomx => by
                        simp only [Gvn.pureOrFrameInv, Bool.or_eq_true] at hcx
                        rcases hcx with hpc | hfc
                        · obtain ⟨hopd, V, hV, hvV⟩ := hd bx kx blkx sx hbx hsx (Gvn.pureSupp_of hdx hpc) x (by simp [hdx]) hdomx
                          exact ⟨hopd, V, hV, by rw [Gvn.envVal_of_pureVal (I := I) hpc]; exact hvV⟩
                        · exact hfi bx kx blkx sx hbx hsx (Gvn.frameInvSupp_of hdx hfc) x (by simp [hdx]) hdomx
                      obtain ⟨hopd, Y, hY, hvY⟩ := getVal b₁ k₁ blk₁ sw y hb₁ hs₁ hdw hcw hy
                      obtain ⟨hopr, R, hR, hvR⟩ := getVal bv kv blkv sv r hbv hsv hdv hcv hrdom
                      have hm : Gvn.envVal c I e st (sw.inst.mapOps (aliasOp L)) = Gvn.envVal c I e st sw.inst := by
                        unfold Gvn.envVal
                        rw [Cfg.stepInst_mapOps c I st (aliasOp L) sw.inst (hag sw.inst fun y' hy' =>
                          AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSw hy (.inr (hopd _ hy' y' rfl)))]
                      have hmr : Gvn.envVal c I e st (sv.inst.mapOps (aliasOp L)) = Gvn.envVal c I e st sv.inst := by
                        unfold Gvn.envVal
                        rw [Cfg.stepInst_mapOps c I st (aliasOp L) sv.inst (hag sv.inst fun y' hy' =>
                          AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSv hrdom (.inr (hopr _ hy' y' rfl)))]
                      have heqv : Gvn.envVal c I e st sv.inst = Gvn.envVal c I e st sw.inst := by
                        rcases hiv with hiv | hiv
                        · rw [← hiv, hm]
                        · rw [← hmr, ← hiv, hm]
                      rw [heqv, hvY] at hvR
                      obtain rfl := Option.some.inj hvR
                      exact ⟨⟨Y, hY, hR⟩, fun x hx => by cases hx; exact hrdom⟩
      · obtain ⟨b₁, k₁, blk₁, s₁, ty, hb₁, hs₁, hd₁, hok, hdom⟩ := Gvn.ruleWf_of hP h
        have hSw : StmtAt f.skel b₁ k₁ y := stmtAt_of_hblock hb₁ hs₁ (by simp [hd₁])
        have hsupp : (pureSpec c).supp s₁ = true := by
          simp only [Gvn.ruleOk, Bool.and_eq_true] at hok
          simp [Gvn.pureSpec, Gvn.pureSupp, hd₁, hok.1]
        obtain ⟨hopd, Y, hY, hvY⟩ := hd b₁ k₁ blk₁ s₁ hb₁ hs₁ hsupp y (by simp [hd₁]) hy
        have hscope : ∀ y', Operand.var y' ∈ s₁.inst.ops → DomAt f.skel f.dom b k y' := fun y' hy' =>
          AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSw hy (.inr (hopd _ hy' y' rfl))
        have hD : DefVals c f (s₁.inst.mapOps (aliasOp L)) e st := fun y' i hy' hi hpi =>
          def_val_at hP hd (hsc' s₁.inst hscope y' hy') hi hpi
        exact ⟨⟨Y, hY, rule_val_at hok (hag s₁.inst hscope) hD hfit hX hvY⟩, fun x hx =>
          AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSw hy (.inr (hdom x hx))⟩
    · have hne : (y == w) = false := beq_false_of_ne hyw
      simp only [List.lookup, hne] at hl
      exact ih y t hl hy

theorem l2_agree_fi (hP : hPre f = true) {L₂ : List (Nat × Operand)} (hL : l2OkFI f L₂ = true)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    {e : HEnv} {st : H.State} (hd : DefPoint (pureSpec c) f b k e st)
    (hfi : DefPoint (Gvn.frameInvSpec c I) f b k e st) (hfit : EnvFits c.structs f e)
    (hX : IntVars (intSrcs f) e) {i : HInst}
    (hsc : ∀ y, Operand.var y ∈ i.ops → DomAt f.skel f.dom b k y) :
    ∀ o ∈ i.ops, H.evalOp e (aliasOp L₂ o) = H.evalOp e o :=
  agree_of_vals (fun y t hl hy => (l2_val_scope_fi hP hb hr hd hfi hfit hX L₂ hL y t hl hy).1) hsc

theorem hid_dec_fi (hP : hPre f = true) {L₂ : List (Nat × Operand)} (hL : l2OkFI f L₂ = true)
    {t : Operand} {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e : HEnv} {st st' : H.State} {vals : List H.Val} (hd : DefPoint (pureSpec c) f b k e st)
    (hfi : DefPoint (Gvn.frameInvSpec c I) f b k e st) (hfit : EnvFits c.structs f e)
    (hX : IntVars (intSrcs f) e) (hpin : PinInv f e b) (hst : HStep c I e st s (.ok vals st'))
    (hdec : decSelf L₂ s t = true ∨ decPin f L₂ b k s t = true) :
    ∃ x, vals = [x] ∧ H.evalOp e t = some x := by
  have hag := l2_agree_fi hP hL hb hr hd hfi hfit hX (i := s.inst) fun y hy =>
    ops_domAt hP hb hr hs (.var y) (by rw [← HInst.ops_eq_args]; exact hy) y rfl
  rcases hdec with h | h
  · simp only [decSelf, Bool.and_eq_true, beq_iff_eq] at h
    have hm : H.stepInst c I e st (s.inst.mapOps (aliasOp L₂)) = .ok vals st' := by
      rw [Cfg.stepInst_mapOps c I st (aliasOp L₂) s.inst hag]
      exact Gvn.stepInst_of_hstep h.1 hst
    exact Gvn.const_val h.2 hm
  · simp only [decPin, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hp, ⟨T, r, v⟩, hpm, ⟨⟨ht, hanc⟩, huse⟩, B', hB', sr, hsrm, ⟨hrd, hpr⟩, hinst⟩ := h
    simp only at ht hanc huse hrd
    have hpv : e[r]? = some (.int 1 v) := hpin (T, r, v) hpm (Steps.DomTree.anc_sound hanc)
    have hdomr : DomAt f.skel f.dom b k r := Steps.useOk_sound (DefinedH.hPre_ids hP) huse
    obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hsrm
    obtain ⟨ty, hty⟩ := Gvn.dsts_single hrd
    have hsupp : (pureSpec c).supp sr = true := by simp [Gvn.pureSpec, Gvn.pureSupp, hty, hpr]
    obtain ⟨hopd, W, hW, hvW⟩ := hd B'.id k' B' sr (hblock?_of_mem hP hB') hk' hsupp r (by simp [hty]) hdomr
    rw [hpv] at hW
    obtain rfl := Option.some.inj hW
    obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
    have hSr : StmtAt f.skel B'.id k' r := stmtAt_of_hblock (hblock?_of_mem hP hB') hk' (by simp [hty])
    have hagr := l2_agree_fi hP hL hb hr hd hfi hfit hX (i := sr.inst) fun y hy =>
      AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSr hdomr (.inr (hopd _ hy y rfl))
    have hsr : H.stepInst c I e st (sr.inst.mapOps (aliasOp L₂)) = .ok [.int 1 v] st := by
      rw [Cfg.stepInst_mapOps c I st (aliasOp L₂) sr.inst hagr]
      exact Gvn.stepInst_of_pureVal (by simp [Gvn.pureCls, hpr]) hvW
    have hss : H.stepInst c I e st (s.inst.mapOps (aliasOp L₂)) = .ok vals st' := by
      rw [Cfg.stepInst_mapOps c I st (aliasOp L₂) s.inst hag]
      exact Gvn.stepInst_of_hstep hp hst
    rw [hinst, hss] at hsr
    injection hsr with hvals _
    exact ⟨.int 1 v, hvals, by rw [ht]; rfl⟩

theorem hid_decEq_fi (hP : hPre f = true) {L₂ : List (Nat × Operand)} (hL : l2OkFI f L₂ = true)
    {t : Operand} {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e : HEnv} {st st' : H.State} {vals : List H.Val} (hd : DefPoint (pureSpec c) f b k e st)
    (hfi : DefPoint (Gvn.frameInvSpec c I) f b k e st) (hfit : EnvFits c.structs f e)
    (hX : IntVars (intSrcs f) e) (hpin : PinInv f e b) (hst : HStep c I e st s (.ok vals st'))
    (hdec : decEq f L₂ b k s t = true) :
    ∃ x, vals = [x] ∧ H.evalOp e t = some x := by
  have hag := l2_agree_fi hP hL hb hr hd hfi hfit hX (i := s.inst) fun y hy =>
    ops_domAt hP hb hr hs (.var y) (by rw [← HInst.ops_eq_args]; exact hy) y rfl
  simp only [decEq, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hdec
  obtain ⟨hwr, ⟨T, r, v⟩, hpm, ⟨⟨hv, hanc⟩, huse⟩, B', hB', sr, hsrm, ⟨hrd, hpr⟩, hmatch⟩ := hdec
  simp only at hv hanc huse hrd
  subst hv
  cases heq : eqImmOf (sr.inst.mapOps (aliasOp L₂)) with
  | none => rw [heq] at hmatch; cases hmatch
  | some p =>
    obtain ⟨a, w, n⟩ := p
    rw [heq] at hmatch
    have hc : Gvn.constOf s.dsts ((s.inst.mapOps (aliasOp L₂)).mapOps (aliasOp [(a, .imm w n)])) = some t :=
      beq_iff_eq.mp hmatch
    have hpv : e[r]? = some (.int 1 1) := hpin (T, r, 1) hpm (Steps.DomTree.anc_sound hanc)
    have hdomr : DomAt f.skel f.dom b k r := Steps.useOk_sound (DefinedH.hPre_ids hP) huse
    obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hsrm
    obtain ⟨ty, hty⟩ := Gvn.dsts_single hrd
    have hsupp : (pureSpec c).supp sr = true := by simp [Gvn.pureSpec, Gvn.pureSupp, hty, hpr]
    obtain ⟨hopd, W, hW, hvW⟩ := hd B'.id k' B' sr (hblock?_of_mem hP hB') hk' hsupp r (by simp [hty]) hdomr
    rw [hpv] at hW
    obtain rfl := Option.some.inj hW
    obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
    have hSr : StmtAt f.skel B'.id k' r := stmtAt_of_hblock (hblock?_of_mem hP hB') hk' (by simp [hty])
    have hagr := l2_agree_fi hP hL hb hr hd hfi hfit hX (i := sr.inst) fun y hy =>
      AliasGen.domAt_after (uniqueDefs_of hP) hroot hre hSr hdomr (.inr (hopd _ hy y rfl))
    have hsr : H.stepInst c I e st (sr.inst.mapOps (aliasOp L₂)) = .ok [.int 1 1] st := by
      rw [Cfg.stepInst_mapOps c I st (aliasOp L₂) sr.inst hagr]
      exact Gvn.stepInst_of_pureVal (by simp [Gvn.pureCls, hpr]) hvW
    have hsrc : H.stepInst c I e st (.base (.cmp .eq (.var a) (.imm w n))) = .ok [.int 1 1] st ∨
        H.stepInst c I e st (.base (.cmp .eq (.imm w n) (.var a))) = .ok [.int 1 1] st := by
      rcases eqImmOf_spec heq with h1 | h1 <;> [exact .inl (h1 ▸ hsr); exact .inr (h1 ▸ hsr)]
    obtain ⟨A, hA, -, hAb, hAw⟩ := eq_imm_one hsrc
    have hcongr : ∀ o : Operand, ∀ X, H.evalOp e o = some X → X.isScalar = true →
        ∃ X', H.evalOp e (aliasOp [(a, .imm w n)] o) = some X' ∧ X'.isScalar = true ∧
          X'.bits = X.bits ∧ st.word X' = st.word X := fun o X hX' hXs => by
      by_cases hoa : o = .var a
      · subst hoa
        rw [hA] at hX'; obtain rfl := Option.some.inj hX'
        exact ⟨.int w n, by simp [aliasOp, List.lookup, H.evalOp], rfl, hAb.symm, hAw.symm⟩
      · rw [aliasOp_one_ne hoa]
        exact ⟨X, hX', hXs, rfl, rfl⟩
    have hss : H.stepInst c I e st (s.inst.mapOps (aliasOp L₂)) = .ok vals st' := by
      rw [Cfg.stepInst_mapOps c I st (aliasOp L₂) s.inst hag]
      exact Gvn.stepInst_of_hstep (wordRead_pure hwr) hst
    have hsc' : H.stepInst c I e st ((s.inst.mapOps (aliasOp L₂)).mapOps (aliasOp [(a, .imm w n)])) = .ok vals st' := by
      rcases wordRead_cases hwr with ⟨op, x, y, hsi⟩ | ⟨x, hsi⟩
      · rw [hsi] at hss ⊢
        exact stepInst_cmp_congr (fun o _ => hcongr o) hss
      · rw [hsi] at hss ⊢
        exact stepInst_isZero_congr (hcongr _) hss
    exact Gvn.const_val hc hsc'

def DecWfFI (f : HFunc) (L : List (Nat × Operand)) : Prop :=
  ∀ v t, L.lookup v = some t → ∃ L₂ b k blk s,
    f.block? b = some blk ∧ blk.body[k]? = some s ∧ s.dsts.map (·.1) = [v] ∧ l2OkFI f L₂ = true ∧
      ((decSelf L₂ s t = true ∨ decPin f L₂ b k s t = true) ∨ decEq f L₂ b k s t = true)

theorem DecWfFI.locatedDef (hW : DecWfFI f L) : AliasGen.LocatedDef f L := fun v o hl => by
  obtain ⟨L₂, ba, ka, bk, sv, hbl, hsv, hdv, -, hdec⟩ := hW v o hl
  obtain ⟨w, n, rfl⟩ := dec_imm hdec
  exact ⟨ba, ka, bk, sv, hbl, hsv, by simp [hdv], fun x hx => by cases hx⟩

def clientFI (hP : hPre f = true) (hW : DecWfFI f L) :
    AliasGen.ClientV f L c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := EnvFits c.structs f e ∧ DefPoint (pureSpec c) f b k e st ∧
    DefPoint (Gvn.frameInvSpec c I) f b k e st ∧ IntVars (intSrcs f) e ∧ PinInv f e b
  stepOk hb hr hs _ hV hd hst hbv _ hadv :=
    ⟨EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.1 hV.1 hadv) hbv fun hsupp => by
        obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
        exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2.1 hV.1 hadv) hbv fun hsupp => by
        obtain ⟨w, hw, hv⟩ := Gvn.frameInvSpec_run hsupp hst
        exact ⟨w, by rw [(Gvn.frameInvSpec c I).stab hsupp hV.1 hadv]; exact hw, hv⟩,
      intSrcs_step hP hb hs hd.2.2.2.1 hst hbv, pinInv_step hP hb hr hs hd.2.2.2.2 hbv⟩
  stepCall hb hr hs _ hV hd hsi hbv _ hadv _ :=
    ⟨EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.1 hV.1 hadv) hbv fun hsupp =>
        (pureSpec_not_call hsi hsupp).elim,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2.1 hV.1 hadv) hbv fun hsupp =>
        (Gvn.frameInvSpec_not_call hsi hsupp).elim,
      intSrcs_call hP hb hs hsi hd.2.2.2.1 hbv, pinInv_step hP hb hr hs hd.2.2.2.2 hbv⟩
  hidStep hb hr hs _ _ hd hst hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨L₂, ba, ka, bk, sv, hbl, hsv, hdv, hL, hdec⟩ := hW v o hl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hdv]) hb hs (mem_of_idx hj)
      obtain ⟨x, rfl, hx⟩ := hdec.elim (hid_dec_fi hP hL hb hr hs hd.2.1 hd.2.2.1 hd.1 hd.2.2.2.1 hd.2.2.2.2 hst)
        (hid_decEq_fi hP hL hb hr hs hd.2.1 hd.2.2.1 hd.1 hd.2.2.2.1 hd.2.2.2.2 hst)
      obtain ⟨ty, hty⟩ := Gvn.dsts_single hdv
      obtain rfl : j = 0 := by
        rw [hty] at hj
        cases j with
        | zero => rfl
        | succ j => simp at hj
      exact ⟨x, rfl, hx⟩
  hidCall hb hr hs _ _ _ hsi hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨L₂, ba, ka, bk, sv, hbl, hsv, hdv, hL, hdec⟩ := hW v o hl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hdv]) hb hs (mem_of_idx hj)
      have := dec_pure hdec
      rw [hsi] at this
      simp [Gvn.pureOne] at this
  Pb e st prev b := EnvFits c.structs f e ∧ DefBlk (pureSpec c) f e st prev ∧
    DefBlk (Gvn.frameInvSpec c I) f e st prev ∧ IntVars (intSrcs f) e ∧ PinInv f e b
  zero hb hi _ _ hpb he :=
    ⟨EnvFits.enter (declsNodup_of_hPre hP) (List.mem_of_find?_eq_some hb) hpb.1 (by rw [← enter_eq c I]; exact he),
      DefFacts.defPoint_zero hP hb hi hpb.2.1 he,
      DefFacts.defPoint_zero hP hb hi hpb.2.2.1 he,
      intSrcs_enter hP hb hpb.2.2.2.1 he, pinInv_enter hP hb hpb.2.2.2.2 he⟩
  edge hb hr _ _ hd ht := ⟨hd.1, DefFacts.defPoint_edge hb hd.2.1, DefFacts.defPoint_edge hb hd.2.2.1,
    hd.2.2.2.1, pinInv_edge hP hb hr hd.2.2.2.2 hd.1 ht⟩
  init hb hbv _ := ⟨EnvFits.entry (I := I) (declsNodup_of_hPre hP) hbv, (fun _ hp => by cases hp),
    (fun _ hp => by cases hp), intSrcs_init hP hbv, pinInv_init hP hb hbv⟩

theorem aliasSimV_fi (hP : hPre f = true) (hW : DecWfFI f L) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (clientFI hP hW)

end sim

/-! ## The inference (untrusted) -/

/-- The entries from the operands of one instruction and an instruction of the same shape: `a ↦ a'` where they differ. -/
def pairs (os os' : List Operand) : List (Nat × Operand) :=
  (os.zip os').filterMap fun p => match p.1 with
    | .var v => if p.1 != p.2 then some (v, p.2) else none
    | .imm .. => none

/-- The entries a G2c rule gives the operands of the statement `s` (`G`, what the rules read of `f`). -/
def byRule (G : Gvn.Scope) (f : HFunc) (s : HStmt) : List (Nat × Operand) :=
  s.inst.ops.filterMap fun o => match o with
    | .var y => f.blocks.findSome? fun b => b.body.zipIdx.findSome? fun q =>
        if q.1.dsts.map (·.1) == [y] then (Gvn.ruleTarget G [] b.id q.2 q.1).map (y, ·) else none
    | .imm .. => none

/-- The statement that defines `v` alone. -/
def stmtOf (f : HFunc) (v : Nat) : Option HStmt :=
  f.blocks.findSome? fun b => b.body.find? fun s => s.dsts.map (·.1) == [v]

/-- Entries that make `v` the result of another statement of its instruction once read through the entries found for its operands
    (`n` levels deep), each resting on the entries after it (`l2Ok`): `v9 = extract_value v8 1` gives `v9 ↦ v5` on `v8 ↦ v4` when
    `v5 = extract_value v4 1`. -/
def repFor (G : Gvn.Scope) (f : HFunc) : Nat → Nat → List (Nat × Operand)
  | 0, _ => []
  | n + 1, v => match stmtOf f v with
    | some sw =>
      let E := sw.inst.ops.foldr (fun o E => match o with
        | .var y => repFor G f n y ++ E
        | .imm .. => E) []
      let m := sw.inst.mapOps (aliasOp E)
      let rs := f.blocks.flatMap fun b => b.body.filterMap fun sv => match sv.dsts with
        | [(r, _)] => if r != v && decide (sv.inst = m) then some r else none
        | _ => none
      match rs.find? fun r => l2OkFI f ((v, .var r) :: E) G with
      | some r => (v, .var r) :: E
      | none => E
    | none => []

/-- The `repFor` entries of the operands of an instruction. -/
def repsOf (G : Gvn.Scope) (f : HFunc) (i : HInst) : List (Nat × Operand) :=
  i.ops.foldr (fun o E => match o with
    | .var y => repFor G f 3 y ++ E
    | .imm .. => E) []

/-- The aliases for the statement `s` at `(B, k)`, whichever `decSelf`, `decPin` or `decEq` accepts for `t`: the entries a rule gives its
    operands, none, those that make two of its operands one (a value compared with itself), those that make its instruction that of a
    pinned statement of its shape, and the nested entries of `repFor` for its operands and a pinned statement's (of its shape, or a
    pinned `eq` of a variable and an immediate).  `S` is what the decisions read of `f`.  Untrusted: the check reads the result. -/
def l2For (S : Scope) (f : HFunc) (B k : Nat) (s : HStmt) (t : Operand) : List (Nat × Operand) :=
  let G := S.toScope
  let valid (L : List (Nat × Operand)) := Gvn.firstEntries (L.filter fun e => l2OkFI f [e] G)
  let R := valid (byRule G f s)
  let pinned := S.pins.filterMap fun p => (stmtOf f p.2.1).bind fun sr =>
    if decide (Gvn.shape sr.inst = Gvn.shape s.inst) then some sr else none
  let eqs := S.pins.filterMap fun p => (stmtOf f p.2.1).bind fun sr => (eqImmOf sr.inst).map fun _ => sr
  let cands := R :: [] :: valid (byRule G f s ++ pairs s.inst.ops s.inst.ops.reverse) ::
    (pinned.map fun sr => valid (byRule G f s ++ pairs s.inst.ops sr.inst.ops)) ++
    (R ++ repsOf G f s.inst) :: (pinned ++ eqs).map fun sr => R ++ repsOf G f s.inst ++ repsOf G f sr.inst
  (cands.find? fun L₂ => l2OkFI f L₂ G && (decSelf L₂ s t || decPin f L₂ B k s t S || decEq f L₂ B k s t S)).getD R

/-! ## The check -/

/-- The entry `v ↦ t` is justified by the statement that defines `v` (`l2For` gives the aliases; `S`, `Scope.of f`). -/
def decOk (S : Scope) (f : HFunc) (p : Nat × Operand) : Bool :=
  f.blocks.any fun B => B.body.zipIdx.any fun q => q.1.dsts.map (·.1) == [p.1] &&
    (let L₂ := l2For S f B.id q.2 q.1 p.2
     l2OkFI f L₂ S.toScope && (decSelf L₂ q.1 p.2 || decPin f L₂ B.id q.2 q.1 p.2 S || decEq f L₂ B.id q.2 q.1 p.2 S))

/-- Each entry of `L` is justified by the statement that defines it, with what the decisions read of `f` bound once. -/
def decChecks (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let S := Scope.of f
  L.all (decOk S f)

theorem decWf_of_decChecks {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)} (h : decChecks f L = true) :
    DecWfFI f L := by
  intro v t hl
  have h1 : decOk (Scope.of f) f (v, t) = true := List.all_eq_true.mp h (v, t) (Steps.mem_of_lookup hl)
  unfold decOk at h1
  obtain ⟨B, hBm, hB⟩ := List.any_eq_true.mp h1
  obtain ⟨⟨s, k⟩, hsk, hh⟩ := List.any_eq_true.mp hB
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hh
  exact ⟨l2For (Scope.of f) f B.id k s t, B.id, k, B, s, hblock?_of_mem hP hBm, List.mem_zipIdx_iff_getElem?.mp hsk, hh.1, hh.2.1,
    hh.2.2⟩

/-- Fast `byRule` using `G.stmtDefs` (`O(log S)` instead of scanning all blocks). -/
def byRuleM (G : Gvn.Scope) (s : HStmt) : List (Nat × Operand) :=
  s.inst.ops.filterMap fun o => match o with
    | .var y => match G.stmtDefs.find? y with
      | some (bId, k, sy) => if sy.dsts.map (·.1) == [y] then (Gvn.ruleTarget G [] bId k sy).map (y, ·) else none
      | none => none
    | .imm .. => none

/-- Fast `stmtOf` using `G.stmtDefs` (`O(log S)`). -/
def stmtOfM (G : Gvn.Scope) (v : Nat) : Option HStmt :=
  match G.stmtDefs.find? v with
  | some (_, _, s) => if s.dsts.map (·.1) == [v] then some s else none
  | none => none

/-- Fast `repFor` using `G.stmtDefs` and pre-filtered `pureCls` statements. -/
def repForM (G : Gvn.Scope) (f : HFunc) (pureStmts : List (Nat × HInst)) :
    Nat → List (Nat × Operand) → Nat → List (Nat × Operand)
  | 0, base, _ => base
  | n + 1, base, v => match stmtOfM G v with
    | some sw =>
      let E := sw.inst.ops.foldr (fun o E => match o with
        | .var y => repForM G f pureStmts n E y
        | .imm .. => E) base
      let EM := NatMap.ofList E
      let m := sw.inst.mapOps (ImmFold.aliasOpM EM)
      let rs := pureStmts.filterMap fun (r, inst) =>
        if r != v && (decide (inst = m) || decide (inst.mapOps (ImmFold.aliasOpM EM) = m)) then some r else none
      match rs.find? fun r => l2OkFI f ((v, .var r) :: E) G with
      | some r => (v, .var r) :: E
      | none => E
    | none => base

/-- Fast `repsOf` using `repForM`. -/
def repsOfM (G : Gvn.Scope) (f : HFunc) (pureStmts : List (Nat × HInst)) (base : List (Nat × Operand))
    (i : HInst) : List (Nat × Operand) :=
  i.ops.foldr (fun o E => match o with
    | .var y => repForM G f pureStmts 6 E y
    | .imm .. => E) base

/-- Lazy `l2For`: tries cheap alias candidates (`R`, `[]`, `self-pairs`, dominating pins of matching shape)
    before constructing `repForM` chains, using `G.stmtDefs` and `decPinM`/`decEqM`.  Untrusted: verified by `decOkFast`. -/
def l2ForFast (G : Gvn.Scope) (pins : List (Nat × Nat × Nat)) (f : HFunc) (B k : Nat) (s : HStmt) (t : Operand) :
    List (Nat × Operand) :=
  let tryL (L₂ : List (Nat × Operand)) : Bool :=
    l2OkFI f L₂ G && (decSelf L₂ s t || decPinM L₂ B k s t G pins || decEqM L₂ B k s t G pins)
  let valid (L : List (Nat × Operand)) := Gvn.firstEntries (L.filter fun e => l2OkFI f [e] G)
  let rawR := byRuleM G s
  let R := valid rawR
  if tryL R then R
  else if !R.isEmpty && tryL [] then []
  else
    let cSelf := valid (rawR ++ pairs s.inst.ops s.inst.ops.reverse)
    if tryL cSelf then cSelf
    else
      let domPins := pins.filter fun p => G.dom.anc p.1 B
      let sShape := Gvn.shape s.inst
      let pinned := domPins.filterMap fun p =>
        if t == .imm 1 p.2.2 then
          (stmtOfM G p.2.1).bind fun sr => if decide (Gvn.shape sr.inst = sShape) then some sr else none
        else none
      match pinned.findSome? (fun sr =>
          let cand := valid (rawR ++ pairs s.inst.ops sr.inst.ops)
          if tryL cand then some cand else none) with
      | some hit => hit
      | none =>
        let pureStmts := f.blocks.flatMap fun b => b.body.filterMap fun sv => match sv.dsts with
          | [(r, _)] => if Gvn.pureOrFrameInv sv.inst then some (r, sv.inst) else none
          | _ => none
        let rS := repsOfM G f pureStmts [] s.inst
        let candS := R ++ rS
        if tryL candS then candS
        else
          let eqs := domPins.filterMap fun p =>
            if p.2.2 == 1 then (stmtOfM G p.2.1).bind fun sr => (eqImmOf sr.inst).map fun _ => sr else none
          match (pinned ++ eqs).findSome? (fun sr =>
              let eR := repsOfM G f pureStmts [] sr.inst
              let cand := R ++ repsOfM G f pureStmts eR s.inst
              if tryL cand then some cand else none) with
          | some hit => hit
          | none => R

/-- Fast `decOk` using `G.stmtDefs`, `pinsOfFast`, `l2ForFast`, `decPinM`, and `decEqM` (`decWf_of_decChecksFast`). -/
def decOkFast (G : Gvn.Scope) (pins : List (Nat × Nat × Nat)) (f : HFunc) (p : Nat × Operand) : Bool :=
  match G.stmtDefs.find? p.1 with
  | some (bId, k, s) =>
    s.dsts.map (·.1) == [p.1] &&
      (let L₂ := l2ForFast G pins f bId k s p.2
       l2OkFI f L₂ G && (decSelf L₂ s p.2 || decPinM L₂ bId k s p.2 G pins || decEqM L₂ bId k s p.2 G pins))
  | none => false

/-- Fast `decChecks` reusing precomputed `G = Gvn.Scope.of f` and `pins = pinsOfFast f G` (`decWf_of_decChecksFast`). -/
def decChecksFast (G : Gvn.Scope) (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let pins := pinsOfFast f G
  L.all (decOkFast G pins f)

theorem decWf_of_decChecksFast {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)}
    (h : decChecksFast (Gvn.Scope.of f) f L = true) : DecWfFI f L := by
  intro v t hl
  have h1 := List.all_eq_true.mp h (v, t) (Steps.mem_of_lookup hl)
  unfold decOkFast at h1
  cases hdm : (Gvn.Scope.of f).stmtDefs.find? v with
  | none => rw [hdm] at h1; cases h1
  | some d =>
    obtain ⟨bId, k, s⟩ := d
    rw [hdm] at h1
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h1
    obtain ⟨hdst, hL, hdec⟩ := h1
    obtain ⟨blk, hbm, hbId, hs, -⟩ := HFunc.defMap_mem hdm
    refine ⟨l2ForFast (Gvn.Scope.of f) (pinsOfFast f (Gvn.Scope.of f)) f bId k s t,
      bId, k, blk, s, hbId ▸ hblock?_of_mem hP hbm, hs, hdst, hL, ?_⟩
    rcases hdec with (hself | hpin) | heq
    · exact .inl (.inl hself)
    · exact .inl (.inr (decPin_of_decPinM (fun _ hp => pinsOfFast_mem hp) hpin))
    · exact .inr (decEq_of_decEqM (fun _ hp => pinsOfFast_mem hp) heq)

/-- The check of a pair: the conditions the pass decided (`BranchPrune.decideOf`) are each justified in the input, and the output is
    the input with them replaced by their immediates, the branches on immediates made jumps, and the rest as `sccp_prune`'s. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  let G := Gvn.Scope.of f
  hPreWith G.skel G.dom &&
    match BranchPrune.decideOf f f' with
    | none => false
    | some L => decChecksFast G f L && BranchPrune.tailOk structs globals (ImmFold.mapFuncM L f) f'

/-- An accepted pair is a refinement at `Rel.eqSubV`, whatever the calldata. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSimV c I f' f := by
  unfold checkFunc at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hP, h⟩ := h
  have hP' : hPre f = true := by simpa [Gvn.Scope.of, DomScope.hPreWith_of] using hP
  rcases hd : BranchPrune.decideOf f f' with _ | L
  · rw [hd] at h; cases h
  rw [hd] at h
  simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h
  obtain ⟨hdc, ht⟩ := h
  exact FuncSimV.trans (FuncSim.ofEqSub (BranchPrune.tail_sound ht c I hc hg))
    (aliasSimV_fi hP' (decWf_of_decChecksFast hP' hdc) c I)

private theorem constOfPure_imp {ds : List (Nat × Ty)} {m : HInst} {o : Operand}
    (h : Gvn.constOfPure ds m = some o) : Gvn.constOf ds m = some o := by
  unfold Gvn.constOfPure at h
  unfold Gvn.constOf
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  cases hf : BranchPrune.foldOfPure ⟨ds, m⟩ with
  | some q =>
    rw [hf] at hp; cases hp
    rw [BranchPrune.foldOfPure_sound hf]; rfl
  | none =>
    rw [hf] at hp; simp only [Option.none_or] at hp
    have hfn : ImmFold.foldOf ⟨ds, m⟩ = none := by
      rcases ds with _ | ⟨⟨v, ty⟩, _ | ⟨_, _⟩⟩
      · simp [BranchPrune.selfOf] at hp
      · cases m with
        | base bi =>
          cases bi with
          | cmp cop a b =>
            cases a with
            | var _ => simp [ImmFold.foldOf]
            | imm _ _ => simp [BranchPrune.selfOf] at hp
          | _ => simp [BranchPrune.selfOf] at hp
        | _ => simp [BranchPrune.selfOf] at hp
      · simp [BranchPrune.selfOf] at hp
    rw [hfn, Option.none_or, hp]; rfl

private theorem ruleEntryOk_of_pure {S : Gvn.Scope} {f : HFunc} {L : List (Nat × Operand)} {w : Nat} {t : Operand}
    (h : ruleEntryOkPure S L w t = true) : Gvn.ruleEntryOk S f L w t = true := by
  unfold ruleEntryOkPure at h
  unfold Gvn.ruleEntryOk
  cases hdm : S.stmtDefs.find? w with
  | none => rw [hdm] at h; cases h
  | some p =>
    obtain ⟨b, k, s⟩ := p
    rw [hdm] at h
    simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨hdst, hp1⟩, hrt⟩, hu⟩ := h
    refine ⟨⟨hdst, ?_⟩, hu⟩
    simp only [Gvn.ruleOk, hp1, Bool.true_and, decide_eq_true_eq]
    have hm := List.contains_iff_mem.mp hrt
    simp only [Gvn.ruleTargetsPure, ImmFold.aliasOpM_eq, Gvn.identRM_eq, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    simp only [Gvn.ruleTargets, List.mem_cons, List.not_mem_nil, or_false]
    rcases hm with hc | hr
    · exact Or.inl (constOfPure_imp hc.symm).symm
    · exact Or.inr hr

private theorem l2Ok_of_pure {f : HFunc} {G : Gvn.Scope} :
    ∀ {L₂ : List (Nat × Operand)}, l2OkPure L₂ G = true → l2OkFI f L₂ G = true
  | [], _ => rfl
  | p :: L, h => by
    simp only [l2OkPure, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [l2OkFI, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨l2Ok_of_pure h.1, ?_⟩
    rcases h.2 with hl | hr
    · exact Or.inl hl
    · exact Or.inr (ruleEntryOk_of_pure hr)

private theorem decSelf_of_pure {L₂ : List (Nat × Operand)} {s : HStmt} {t : Operand}
    (h : decSelfPure L₂ s t = true) : decSelf L₂ s t = true := by
  simp only [decSelfPure, Bool.and_eq_true, beq_iff_eq] at h
  simp only [decSelf, h.1, Bool.true_and, beq_iff_eq, constOfPure_imp h.2]

private theorem decEqM_of_pure {L₂ : List (Nat × Operand)} {B k : Nat} {s : HStmt} {t : Operand}
    {G : Gvn.Scope} {pins : List (Nat × Nat × Nat)} (h : decEqPure L₂ B k s t G pins = true) :
    decEqM L₂ B k s t G pins = true := by
  unfold decEqPure at h
  unfold decEqM
  have hwr : wordReadPure s.inst = wordRead s.inst := by
    cases s.inst with
    | base bi => cases bi <;> rfl
    | _ => rfl
  rw [hwr] at h
  cases hw : wordRead s.inst with
  | false => rw [hw] at h; simp at h
  | true =>
    rw [hw] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at h ⊢
    obtain ⟨p, hpm, hcond, hdef⟩ := h
    refine ⟨p, hpm, hcond, ?_⟩
    cases hdm : G.stmtDefs.find? p.2.1 with
    | none => rw [hdm] at hdef; cases hdef
    | some d =>
      obtain ⟨bR, kR, sr⟩ := d
      rw [hdm] at hdef
      simp only [Bool.and_eq_true] at hdef ⊢
      refine ⟨hdef.1, ?_⟩
      have heqImm : eqImmOfPure (sr.inst.mapOps (ImmFold.aliasOpM (NatMap.ofList L₂))) =
          eqImmOf (sr.inst.mapOps (ImmFold.aliasOpM (NatMap.ofList L₂))) := by
        cases sr.inst.mapOps (ImmFold.aliasOpM (NatMap.ofList L₂)) with
        | base bi =>
          cases bi with
          | cmp op a b =>
            cases op <;> cases a <;> cases b <;> rfl
          | _ => rfl
        | _ => rfl
      rw [heqImm] at hdef
      cases heq : eqImmOf (sr.inst.mapOps (ImmFold.aliasOpM (NatMap.ofList L₂))) with
      | none => rw [heq] at hdef; cases hdef.2
      | some q =>
        obtain ⟨a, w, n⟩ := q
        rw [heq] at hdef
        simp only [beq_iff_eq] at hdef ⊢
        exact constOfPure_imp hdef.2

private theorem pinsOfPure_eq (f : HFunc) (G : Gvn.Scope) : pinsOfPure f G = pinsOfFast f G := by
  have hbr : ∀ t, brOfPure t = brOf t := fun t => by
    cases t with
    | base bt => cases bt with
      | br c _ _ => cases c <;> rfl
      | _ => rfl
    | _ => rfl
  have hop : onlyPredMapPure f = onlyPredMap f := rfl
  simp only [pinsOfPure, pinsOfFast, hop, hbr]
  rfl

private theorem decWf_of_witnessPure {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)}
    {L2s : List (List (Nat × Operand))}
    (h : decChecksWitnessPure (Gvn.Scope.of f) (pinsOfPure f (Gvn.Scope.of f)) L L2s = true) :
    DecWfFI f L := by
  have hmem : ∀ p ∈ L, ∃ L₂, decOkWitnessPure (Gvn.Scope.of f) (pinsOfPure f (Gvn.Scope.of f)) p L₂ = true := by
    induction L generalizing L2s with
    | nil => intro _ hp; cases hp
    | cons hd tl ih =>
      cases L2s with
      | nil => simp [decChecksWitnessPure] at h
      | cons l2 l2s =>
        simp only [decChecksWitnessPure, Bool.and_eq_true] at h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨l2, h.1⟩
        · exact ih h.2 p htl
  intro v t hl
  obtain ⟨L₂, h1⟩ := hmem (v, t) (Steps.mem_of_lookup hl)
  unfold decOkWitnessPure at h1
  cases hdm : (Gvn.Scope.of f).stmtDefs.find? v with
  | none => rw [hdm] at h1; cases h1
  | some d =>
    obtain ⟨bId, k, s⟩ := d
    rw [hdm] at h1
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h1
    obtain ⟨⟨hdst, hL⟩, hdec⟩ := h1
    obtain ⟨blk, hbm, hbId, hs, -⟩ := HFunc.defMap_mem hdm
    have hpins : ∀ p ∈ pinsOfPure f (Gvn.Scope.of f), p ∈ pinsOf f (Gvn.Scope.of f) := by
      rw [pinsOfPure_eq]; exact fun _ hp => pinsOfFast_mem hp
    refine ⟨L₂, bId, k, blk, s, hbId ▸ hblock?_of_mem hP hbm, hs, hdst, l2Ok_of_pure hL, ?_⟩
    rcases hdec with (hself | hpin) | heq
    · exact .inl (.inl (decSelf_of_pure hself))
    · exact .inl (.inr (decPin_of_decPinM hpins hpin))
    · exact .inr (decEq_of_decEqM hpins (decEqM_of_pure heq))

/-- Witness-verified pure Mathlib-free `GvnPrune.checkWitnessPure` is sound (`FuncSimV`). -/
theorem checkWitnessPure_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' : HFunc} {L : List (Nat × Operand)} {L2s : List (List (Nat × Operand))}
    (h : checkWitnessPure structs globals f f' L L2s = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) : FuncSimV c I f' f := by
  unfold checkWitnessPure at h
  dsimp only at h
  simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h
  obtain ⟨⟨hP, hdc⟩, ht⟩ := h
  have hP' : hPre f = true := by simpa [Gvn.Scope.of, DomScope.hPreWith_of] using hP
  exact FuncSimV.trans (FuncSim.ofEqSub (BranchPrune.tail_sound ht c I hc hg))
    (aliasSimV_fi hP' (decWf_of_witnessPure hP' hdc) c I)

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
  refine H.SecRefines.ofIfTrue (secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g f' hg => ?_)
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I _ => FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I _ => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them.  Unconditional: no fact about the calldata or the code. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused

For the tests and the corpus counts; nothing is proved about it (the tests check that it agrees with the check). -/

/-- Why the decided condition `c ↦ t` is not justified in `f` (`S`, `Scope.of f`), as a short reason. -/
def whyDec (S : Scope) (f : HFunc) (c : Nat) (t : Operand) : Option String :=
  if decOk S f (c, t) then none else
  match f.blocks.findSome? fun B => (B.body.zipIdx.find? fun q => q.1.dsts.map (·.1) == [c]).map fun q => (B, q) with
  | none => some s!"v{c}, a decided condition, is the result of no statement (a phi or a parameter)"
  | some (B, s, k) =>
    if !Gvn.pureOne s.inst then
      some s!"v{c}, a decided condition, is {Gvn.instKind s.inst}, not a pure instruction of one value"
    else
      let L₂ := l2For S f B.id k s t
      let pins := S.pins.filter fun p => t == .imm 1 p.2.2
      let here := pins.filter fun p => S.dom.anc p.1 B.id
      some s!"v{c} is decided to be {repr t}, but it is not a value compared with itself (nor a fold) even through the aliases (it reads \
        as {repr (Gvn.constOf s.dsts (s.inst.mapOps (aliasOp L₂)))}), and no `i1` of its instruction is pinned to that value where it is \
        defined, nor is it a comparison or an `is_zero` that a pinned `eq` of a variable and an immediate decides: {pins.length} pins of the function have \
        that value, {here.length} of them have a target that dominates the block (a pin is the `br` edge that is the only in-edge of its \
        target, a target that is not the entry, an `i1` defined strictly above it)"

/-- Why `checkFunc structs globals f f'` refuses the pair, as a short reason. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else match BranchPrune.decideOf f f' with
    | none => some "a condition is decided both ways"
    | some L =>
      let S := Scope.of f
      match L.findSome? fun p => whyDec S f p.1 p.2 with
      | some r => some r
      | none =>
        let f₁ := mapFunc L f
        let f₁j := BranchPrune.jumpsOf f₁ f'
        let f₂ := BranchPrune.restrictF f₁j f'
        if !BrConst.checkFunc f₁ f₁j then (BrConst.whyFunc f₁ f₁j).map ("a branch on an immediate: " ++ ·)
        else if !checkTunnelH f₁j f₂ then
          some "the output is not the input without the blocks it does not reach (or a phi differs on an edge)"
        else if !BranchPrune.foldPhis structs globals (f₂.blocks.foldl (fun n b => n + b.phis.length) 0) f₂ f' then
          some "the output is not the input with the phis left with one operand folded into it (a statement or phi differs)"
        else none

/-- The first function of `pre` that `S'` lacks or whose pair `whyFunc` refuses, as the function's name and the reason. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the step"
    | some f' =>
      if decide (f' = f) then none
      else (whyFunc S'.module.structs S'.module.globals f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map fun d => ("init", d)) <|> ((whySec h'.runtime runtime).map fun d => ("runtime", d))

end Fe.Sonatina.Stage3.Place.GvnPrune
