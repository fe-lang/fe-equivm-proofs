import Fe.Sonatina.Cfg.RangeEdge

/-!
# The claims of a function (tier 3 of `known_bits_simplify`, `s3/kb3`)

A `Hint` gives, for each block of a function, the intervals claimed at its entry (after its phis).  `hintOk f R` checks that
the claims are inductive: the entry block claims nothing, and the claims at the entry of each block follow from the claims
at the end of each reachable predecessor, along the edge (`edgeFacts`) and through the phis (`enterFacts`).  The claim before a
statement is the fold of `stepFacts` over the statements before it (`factsTake`).

`deriveHint f record` is how the checker finds `R`: it is not trusted, only its result is checked by `hintOk`.  It takes the
facts of each block, in reverse postorder, from its predecessors that come before it in the order; for a block `record` has a
claim for it takes the record's; then it deletes the claims that are not inductive until none is left to delete.
-/

namespace Fe.Sonatina.Cfg.RangeH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- The intervals claimed at the entry of each block, after its phis. -/
abbrev Hint := List (Nat × List (Nat × Iv))

def Hint.get (R : Hint) (b : Nat) : List (Nat × Iv) := (R.lookup b).getD []

/-- The claim before statement `k` of a block. -/
def factsTake (R : Hint) (blk : HBlock) (k : Nat) : Facts :=
  (blk.body.take k).foldl stepFacts ⟨R.get blk.id, []⟩

/-- The claim at the end of a block. -/
def exitFacts (R : Hint) (blk : HBlock) : Facts := factsTake R blk blk.body.length

theorem factsTake_succ {R : Hint} {blk : HBlock} {k : Nat} {s : HStmt} (hs : blk.body[k]? = some s) :
    factsTake R blk (k + 1) = stepFacts (factsTake R blk k) s := by
  unfold factsTake
  rw [List.take_succ, hs]
  simp [List.foldl_append]

/-! ## Masks -/

/-- `v = and x m` or `v = and m x` with `m` a low mask (an immediate of 256 bits): `(v, x, m)`. -/
def maskOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .and (.var x) (.imm 256 m)) => if isLowMask m then some (v, x, m) else none
  | [(v, _)], .base (.bin .and (.imm 256 m) (.var x)) => if isLowMask m then some (v, x, m) else none
  | _, _ => none

/-- The facts say `x` is below the mask: `and x m` is `x`. -/
def maskRedundant (F : Facts) (x : Nat) (m : Nat) : Bool := (F.opIv (.var x)).any (·.hi ≤ m)

theorem maskOf_dsts {s : HStmt} {v x m : Nat} (h : maskOf s = some (v, x, m)) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases s with ⟨ds, i⟩
  unfold maskOf at h
  simp only at h
  split at h
  · rename_i v' ty
    split at h <;> simp_all
  · rename_i v' ty
    split at h <;> simp_all
  · cases h

/-- Only a binary operation is a mask (stated here so that no other module unfolds `maskOf`). -/
theorem maskOf_eq_none {s : HStmt} (h : ∀ op a b, s.inst ≠ .base (.bin op a b)) : maskOf s = none := by
  rcases s with ⟨ds, i⟩
  unfold maskOf
  simp only at h ⊢
  split
  · exact absurd rfl (h _ _ _)
  · exact absurd rfl (h _ _ _)
  · rfl

/-- A mask that the facts say is redundant gives its operand's value. -/
theorem stepInst_mask {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e : HEnv} {st : H.State} {s : HStmt} {v x m : Nat}
    (hm : maskOf s = some (v, x, m)) (hr : maskRedundant F x m = true) (hF : F.Holds e) {vals : List H.Val}
    {st' : H.State} (h : H.stepInst c I e st s.inst = .ok vals st') :
    ∃ xv, e[x]? = some xv ∧ vals = [xv] := by
  obtain ⟨iv, hiv, hhi⟩ : ∃ iv, F.opIv (.var x) = some iv ∧ iv.hi ≤ m := by
    cases h : F.opIv (.var x) with
    | none => simp [maskRedundant, h] at hr
    | some iv =>
      simp only [maskRedundant, h, Option.any_some, decide_eq_true_eq] at hr
      exact ⟨iv, rfl, hr⟩
  obtain ⟨n, hn, hn2, hsat⟩ := Facts.holds_opIv hF hiv
  have hxe : e[x]? = some (.int 256 n) := by simpa [evalOp] using hn
  refine ⟨.int 256 n, hxe, ?_⟩
  rcases s with ⟨ds, i⟩
  unfold maskOf at hm
  simp only at hm h
  split at hm
  · split at hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      have hlm := ‹isLowMask _ = true›
      simp [H.stepInst, H.evalOp, hxe, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits] at h
      rw [eval_and_mask_right hlm hhi hsat] at h
      simp_all
    · cases hm
  · split at hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      have hlm := ‹isLowMask _ = true›
      simp [H.stepInst, H.evalOp, hxe, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits] at h
      rw [eval_and_mask_left hlm hhi hsat] at h
      simp_all
    · cases hm
  · cases hm

/-! ## The check -/

/-- The blocks that end in an edge to `b`. -/
def predsOf (f : HFunc) (b : Nat) : List HBlock := f.blocks.filter fun p => b ∈ p.term.succs

/-- The claims are inductive: the entry block claims nothing, and each reachable predecessor's claim, along its edge and through
    the phis, gives the claim of the block. -/
def hintOk (f : HFunc) (R : Hint) : Bool :=
  f.blocks.all fun blk =>
    ((f.blocks.head?.map (·.id)) != some blk.id || (R.get blk.id).isEmpty) &&
    decide ((blk.phis.map (·.dst)).Nodup) &&
    (predsOf f blk.id).all fun p =>
      (f.dom.reach.find? p.id).isNone ||
        Facts.impliesIv (enterFacts (edgeFacts (exitFacts R p) p.term blk.id) blk p.id) (R.get blk.id)

theorem hintOk_nodup {f : HFunc} {R : Hint} (h : hintOk f R = true) {blk : HBlock} (hb : blk ∈ f.blocks) :
    (blk.phis.map (·.dst)).Nodup := by
  have := (List.all_eq_true.mp h) blk hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.2

theorem hintOk_entry {f : HFunc} {R : Hint} (h : hintOk f R = true) {e : HBlock} (he : f.blocks.head? = some e) :
    R.get e.id = [] := by
  have hm : e ∈ f.blocks := List.mem_of_mem_head? he
  have := (List.all_eq_true.mp h) e hm
  simp only [Bool.and_eq_true, he, Option.map_some, bne_self_eq_false, Bool.false_or, List.isEmpty_iff] at this
  exact this.1.1

theorem hintOk_pred {f : HFunc} {R : Hint} (h : hintOk f R = true) {blk p : HBlock} (hb : blk ∈ f.blocks)
    (hp : p ∈ predsOf f blk.id) (hr : (f.dom.reach.find? p.id).isSome = true) :
    Facts.impliesIv (enterFacts (edgeFacts (exitFacts R p) p.term blk.id) blk p.id) (R.get blk.id) = true := by
  have := (List.all_eq_true.mp h) blk hb
  simp only [Bool.and_eq_true] at this
  have h2 := (List.all_eq_true.mp this.2) p hp
  simp only [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · have hn : f.dom.reach.find? p.id = none := Option.isNone_iff_eq_none.mp h2
    rw [hn] at hr
    simp at hr
  · exact h2

/-! ## Finding the claims -/

/-- The intervals of two claims joined: a value both claim, with the join of the intervals. -/
def joinIv (a b : List (Nat × Iv)) : List (Nat × Iv) :=
  a.filterMap fun p => match b.lookup p.1 with
    | some j => some (p.1, p.2.join j)
    | none => none

/-- Depth first search: the finish order consed, so that it is the reverse postorder. -/
def dfs (succ : Nat → List Nat) : Nat → List (Nat × Bool) → List Nat → List Nat → List Nat
  | 0, _, _, post => post
  | _, [], _, post => post
  | fuel + 1, (b, true) :: st, vis, post => dfs succ fuel st vis (b :: post)
  | fuel + 1, (b, false) :: st, vis, post =>
    if vis.contains b then dfs succ fuel st vis post
    else dfs succ fuel ((succ b).map (·, false) ++ (b, true) :: st) (b :: vis) post

/-- The blocks reachable from the entry, in reverse postorder. -/
def rpo (f : HFunc) : List Nat :=
  match f.blocks.head? with
  | none => []
  | some e =>
    let n := f.blocks.length + 1
    dfs (fun b => ((f.block? b).map (·.term.succs)).getD []) (4 * n * n) [(e.id, false)] [] []

/-- Add the values `vs` to the set `acc`. -/
def addVars (acc : List Nat) (vs : List Nat) : List Nat :=
  vs.foldl (fun a v => if a.contains v then a else v :: a) acc

/-- The values among operands. -/
def opVars (os : List Operand) : List Nat := os.filterMap fun | .var v => some v | _ => none

/-- The values a block reads: its statements' operands and its terminator's. -/
def blockUses (blk : HBlock) : List Nat :=
  addVars [] (opVars (blk.body.flatMap fun s => s.inst.args) ++ opVars blk.term.args)

/-- The values a block defines by statements. -/
def stmtDefs (blk : HBlock) : List Nat := blk.body.flatMap fun s => s.dsts.map (·.1)

/-- The values the phis of `c` take from the block `b`. -/
def phiOpsFrom (c : HBlock) (b : Nat) : List Nat :=
  opVars (c.phis.filterMap fun φ => (φ.incoming.find? (·.2 == b)).map (·.1))

/-- One round of the liveness of the values at the entry of each block, after its phis (a value the block defines by a statement
    is not live there): the values the block reads, and those live at the entry of a successor, less the successor's phis, and
    what its phis read from the block. -/
def liveRound (f : HFunc) (order : List Nat) (E : List (Nat × List Nat)) : List (Nat × List Nat) :=
  order.reverse.foldl (fun E b => match f.block? b with
    | none => E
    | some blk =>
      let out := blk.term.succs.foldl (fun a c => match f.block? c with
        | none => a
        | some cb => addVars a (((E.lookup c).getD []).filter (fun v => !(cb.phis.map (·.dst)).contains v) ++ phiOpsFrom cb b)) []
      let e := (addVars (blockUses blk) out).filter fun v => !(stmtDefs blk).contains v
      (b, e) :: E.filter (·.1 != b)) E

/-- The values live at the entry of each block, `n` rounds at most. -/
def liveSets (f : HFunc) (order : List Nat) : Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, E => E
  | n + 1, E =>
    let E' := liveRound f order E
    if E'.all (fun p => ((E.lookup p.1).getD []).length == p.2.length) then E' else liveSets f order n E'

/-- The claims from the facts of the predecessors that come earlier in the order (a back edge is ignored), and the record's for a
    block it claims for; the entry block claims nothing.  Only the values live at the entry of a block are claimed there. -/
def candidate (f : HFunc) (record : Hint) : Hint :=
  let order := rpo f
  let live := liveSets f order (f.blocks.length + 3) []
  let pos (b : Nat) : Nat := (order.idxOf b)
  order.foldl (fun R b => match f.block? b with
    | none => R
    | some blk =>
      let facts : List (Nat × Iv) :=
        if f.blocks.head?.map (·.id) == some b then [] else
        match record.lookup b with
        | some rf => rf
        | none =>
          match ((predsOf f b).filter fun p => pos p.id < pos b).map
              (fun p => enterFacts (edgeFacts (exitFacts R p) p.term b) blk p.id) with
          | [] => []
          | g :: gs => gs.foldl joinIv g
      (b, facts.filter fun p => ((live.lookup b).getD []).contains p.1) :: R) []

/-- Delete the claims no predecessor supports, until none is left to delete (at most `n` rounds). -/
def prune (f : HFunc) : Nat → Hint → Hint
  | 0, R => R
  | n + 1, R =>
    let R' := R.map fun (b, facts) => match f.block? b with
      | none => (b, [])
      | some blk =>
        let gs := ((predsOf f b).filter fun q => (f.dom.reach.find? q.id).isSome).map fun q =>
          enterFacts (edgeFacts (exitFacts R q) q.term b) blk q.id
        (b, facts.filter fun p => gs.all fun g => Facts.impliesIv g [p])
    if R' == R then R else prune f n R'

/-- The claims of `f`, found from the record's (untrusted: `hintOk` checks them). -/
def deriveHint (f : HFunc) (record : Hint) : Hint := prune f 40 (candidate f record)

end Fe.Sonatina.Cfg.RangeH
