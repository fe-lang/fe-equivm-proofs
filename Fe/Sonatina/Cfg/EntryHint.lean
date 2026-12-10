import Fe.Sonatina.H.Layout

/-!
# Facts claimed at the entry of each block, for any family of facts

A forward analysis whose facts are a list, run through each block's statements by `tr`, and closed under the meet of the
predecessors (a fact at a block's entry is a fact at the end of every reachable predecessor, back edges included), as
`MemAvailHint` does for memory: `Entry` gives each block the facts claimed at its entry, after its phis; `hintOk tr ok f R`
checks the claims are inductive (the entry block claims nothing, each claim passes `ok` at its block, and each is a fact at the
end of each reachable predecessor, `exitOf`); `hint tr ok f` finds claims by passes in reverse postorder until they settle
(untrusted: only `hintOk` of its result counts).
-/

namespace Fe.Sonatina.Cfg.EntryHint

open Fe.Sonatina Fe.Sonatina.H
open Fe.Sonatina.Cfg.RangeH (predsOf rpo)

variable {α : Type} [BEq α]

/-- The facts claimed at the entry of each block, after its phis. -/
abbrev Entry (α : Type) := List (Nat × List α)

def get (R : Entry α) (b : Nat) : List α := (R.lookup b).getD []

/-- The facts at the end of a block that claims `R` at its entry. -/
def exitOf (tr : List α → HStmt → List α) (R : Entry α) (blk : HBlock) : List α := blk.body.foldl tr (get R blk.id)

/-- The claims are inductive: the entry block claims nothing, and each block's claims pass `ok` at it and are facts at the end
    of each reachable predecessor.  The reachable blocks are found once (`f.dom` computes the dominator tree). -/
def hintOk (tr : List α → HStmt → List α) (ok : HBlock → α → Bool) (f : HFunc) (R : Entry α) : Bool :=
  let reach := f.dom.reach
  f.blocks.all fun blk =>
    ((f.blocks.head?.map (·.id)) != some blk.id || (get R blk.id).isEmpty) && (get R blk.id).all (ok blk) &&
    (predsOf f blk.id).all fun p => (reach.find? p.id).isNone || (get R blk.id).all (exitOf tr R p).contains

/-- Forward-pass `hintOk` with precomputed reachability `reach` and `NatMap`-indexed claims:
    computes `exitOf` once per reachable block and checks its successors, avoiding `f.dom`
    recomputation and quadratic `predsOf` scans. -/
def hintOkM (tr : List α → HStmt → List α) (ok : HBlock → α → Bool) (f : HFunc)
    (reach : Steps.NatMap Unit) (R : Entry α) : Bool :=
  let RM := Steps.NatMap.ofList R
  let getM (b : Nat) : List α := (RM.find? b).getD []
  let headId := f.blocks.head?.map (·.id)
  let bset := natSet (f.blocks.map (·.id))
  f.blocks.all (fun blk =>
    (headId != some blk.id || (getM blk.id).isEmpty) && (getM blk.id).all (ok blk)) &&
  f.blocks.all (fun p =>
    (reach.find? p.id).isNone ||
    let ex := p.body.foldl tr (getM p.id)
    p.term.succs.all fun s => !inSet bset s || (getM s).all ex.contains)

theorem hintOkM_eq (tr : List α → HStmt → List α) (ok : HBlock → α → Bool) (f : HFunc) (R : Entry α) :
    hintOkM tr ok f f.dom.reach R = hintOk tr ok f R := by
  apply Bool.eq_iff_iff.mpr
  simp only [hintOkM, hintOk, exitOf, get, Steps.NatMap.find?_ofList, natSet_find?_isSome,
    Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    RangeH.predsOf, List.mem_filter, List.contains_iff_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩ blk hbm
    have hb1 := h1 blk hbm
    refine ⟨hb1, fun p ⟨hpm, hps⟩ => ?_⟩
    rcases h2 p hpm with hnone | hsuccs
    · exact Or.inl hnone
    · right
      rcases hsuccs blk.id hps with hnotin | hfacts
      · exfalso
        have hmem : blk.id ∈ f.blocks.map (·.id) := List.mem_map_of_mem hbm
        have hc : (f.blocks.map (·.id)).contains blk.id = true := List.contains_iff_mem.mpr hmem
        rw [hc] at hnotin; cases hnotin
      · exact hfacts
  · intro hall
    refine ⟨fun blk hbm => (hall blk hbm).1, fun p hpm => ?_⟩
    by_cases hnone : (f.dom.reach.find? p.id).isNone = true
    · exact Or.inl hnone
    · right
      intro s hs
      by_cases hmem : s ∈ f.blocks.map (·.id)
      · right
        obtain ⟨blk, hbm, hbid⟩ := List.mem_map.mp hmem
        rw [← hbid] at hs ⊢
        rcases (hall blk hbm).2 p ⟨hpm, hs⟩ with hn | hf
        · exact absurd hn hnone
        · exact hf
      · left
        cases hc : (f.blocks.map (·.id)).contains s with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) hmem

section

variable {tr : List α → HStmt → List α} {ok : HBlock → α → Bool} {f : HFunc} {R : Entry α}

theorem hintOk_entry (h : hintOk tr ok f R = true) {e : HBlock} (he : f.blocks.head? = some e) : get R e.id = [] := by
  have := (List.all_eq_true.mp h) e (List.mem_of_mem_head? he)
  simp only [Bool.and_eq_true, he, Option.map_some, bne_self_eq_false, Bool.false_or] at this
  exact List.isEmpty_iff.mp this.1.1

theorem hintOk_ok (h : hintOk tr ok f R = true) {blk : HBlock} (hb : blk ∈ f.blocks) : ∀ φ ∈ get R blk.id, ok blk φ = true :=
  fun φ hφ => by
    have := (List.all_eq_true.mp h) blk hb
    simp only [Bool.and_eq_true] at this
    exact List.all_eq_true.mp this.1.2 φ hφ

theorem hintOk_pred [LawfulBEq α] (h : hintOk tr ok f R = true) {blk p : HBlock} (hb : blk ∈ f.blocks)
    (hp : p ∈ predsOf f blk.id) (hr : (f.dom.reach.find? p.id).isSome = true) : ∀ φ ∈ get R blk.id, φ ∈ exitOf tr R p :=
  fun φ hφ => by
    have := (List.all_eq_true.mp h) blk hb
    simp only [Bool.and_eq_true] at this
    have h2 := (List.all_eq_true.mp this.2) p hp
    simp only [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · rw [Option.isNone_iff_eq_none.mp h2] at hr
      simp at hr
    · simpa using List.all_eq_true.mp h2 φ hφ

end

/-! ## Finding the claims (untrusted) -/

/-- Predecessor block ids for each block, restricted to `reach`, in `f.blocks` order. -/
private def predsMap (f : HFunc) (reach : Steps.NatMap Unit) : Steps.NatMap (List Nat) :=
  f.blocks.foldr (fun p m =>
    if (reach.find? p.id).isNone then m
    else p.term.succs.foldl (fun m s =>
      let ps := (m.find? s).getD []
      if ps.head? == some p.id then m else m.insert s (p.id :: ps)) m) .empty

/-- The claims at `blk`: the facts at the end of every predecessor in `reach` found so far (`X`; one not found yet is skipped),
    each passing `ok`; none at the entry block. -/
def meetAt (ok : HBlock → α → Bool) (headId : Option Nat) (preds : Steps.NatMap (List Nat))
    (X : Steps.NatMap (List α)) (blk : HBlock) : List α :=
  if headId == some blk.id then []
  else
    match ((preds.find? blk.id).getD []).filterMap X.find? with
    | [] => []
    | [g] => g.filter (ok blk)
    | g :: gs => g.filter fun φ => gs.all (·.contains φ) && ok blk φ

/-- One dirty-filtered pass over `order`: visits only blocks in `dirty`, recomputes their meet and exit facts,
    and marks successors of changed blocks in the next round's dirty set. -/
private def passDirty (tr : List α → HStmt → List α) (ok : HBlock → α → Bool) (headId : Option Nat)
    (B : Steps.NatMap HBlock) (preds : Steps.NatMap (List Nat)) (order : List Nat)
    (dirty : Steps.NatMap Unit) (R X : Steps.NatMap (List α)) :
    Steps.NatMap (List α) × Steps.NatMap (List α) × Steps.NatMap Unit × Bool :=
  order.foldl (fun (st : Steps.NatMap (List α) × Steps.NatMap (List α) × Steps.NatMap Unit × Bool) b =>
    let (R, X, nextDirty, _) := st
    if (dirty.find? b).isNone && (nextDirty.find? b).isNone then st
    else match B.find? b with
      | none => st
      | some blk =>
        let new := meetAt ok headId preds X blk
        let rChanged := match R.find? b with
          | some old => !(new.length == old.length && new.all old.contains)
          | none => true
        if !rChanged then st
        else
          let ex := blk.body.foldl tr new
          let xChanged := match X.find? b with
            | some oldX => !(ex.length == oldX.length && ex.all oldX.contains)
            | none => true
          let nd := if xChanged then blk.term.succs.foldl (fun m s => m.insert s ()) nextDirty else nextDirty
          (R.insert b new, X.insert b ex, nd, true)) (R, X, .empty, false)

/-- One pass over the blocks in the order: each block claims the meet of its predecessors' ends as found so far, and a block
    whose claims changed has its end found again.  Whether a claim changed. -/
def pass (tr : List α → HStmt → List α) (ok : HBlock → α → Bool) (headId : Option Nat)
    (B : Steps.NatMap HBlock) (preds : Steps.NatMap (List Nat)) (order : List Nat)
    (st : Steps.NatMap (List α) × Steps.NatMap (List α) × Bool) :
    Steps.NatMap (List α) × Steps.NatMap (List α) × Bool :=
  let (R', X', _, ch) := passDirty tr ok headId B preds order (natSet order) st.1 st.2.1
  (R', X', st.2.2 || ch)

/-- Dirty-filtered passes until one changes no claim (at most `n`); `none` if none is stable by then. -/
private def fixDirty (tr : List α → HStmt → List α) (ok : HBlock → α → Bool) (headId : Option Nat)
    (B : Steps.NatMap HBlock) (preds : Steps.NatMap (List Nat)) (order : List Nat) :
    Nat → Steps.NatMap Unit → Steps.NatMap (List α) × Steps.NatMap (List α) → Option (Steps.NatMap (List α))
  | 0, _, _ => none
  | n + 1, dirty, (R, X) =>
    let (R', X', nextDirty, ch) := passDirty tr ok headId B preds order dirty R X
    if ch then fixDirty tr ok headId B preds order n nextDirty (R', X') else some R'

/-- Passes until one changes no claim (at most `n`); `none` if none is stable by then. -/
def fix (tr : List α → HStmt → List α) (ok : HBlock → α → Bool) (headId : Option Nat)
    (B : Steps.NatMap HBlock) (preds : Steps.NatMap (List Nat)) (order : List Nat)
    (n : Nat) (st : Steps.NatMap (List α) × Steps.NatMap (List α)) : Option (Steps.NatMap (List α)) :=
  fixDirty tr ok headId B preds order n (natSet order) st

/-- Claims for the entry of each block of `f` using precomputed `reach`, none if the passes do not settle (untrusted). -/
def hintWith (tr : List α → HStmt → List α) (ok : HBlock → α → Bool) (f : HFunc)
    (reach : Steps.NatMap Unit) : Entry α :=
  let B := RangeH.blockMap f
  let preds := predsMap f reach
  let order := RangeH.rpoOf f B
  let headId := f.blocks.head?.map (·.id)
  match fix tr ok headId B preds order (f.blocks.length + 2) (.empty, .empty) with
  | none => []
  | some RM => order.reverse.filterMap fun b => (RM.find? b).map (b, ·)

/-- Claims for the entry of each block of `f`, none if the passes do not settle (untrusted: `hintOk` checks them).  Each pass
    recomputes every block's claims from its predecessors' ends, so a block whose end gains a fact after its own claims lost one
    (a load that makes a new fact once the old one is gone) passes it on. -/
def hint (tr : List α → HStmt → List α) (ok : HBlock → α → Bool) (f : HFunc) : Entry α :=
  hintWith tr ok f f.dom.reach

end Fe.Sonatina.Cfg.EntryHint
