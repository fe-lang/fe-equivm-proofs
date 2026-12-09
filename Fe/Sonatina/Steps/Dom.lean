import Fe.Sonatina.Steps.NatMap
import Fe.Sonatina.Plan

/-!
# Dominators, computed and validated (design §4.1, review H-1)

`domTree f` computes immediate dominators by the iterative algorithm of Cooper, Harvey and
Kennedy over reverse postorder; nothing about it is proved.  `DomTree.valid` checks the result
on a reachable set `R` that it checks closed (the entry is in it, and the successors of its
blocks): the entry has no `idom`; every other block of `R` has one in `R`; for every edge
`p → b` with `p ∈ R` and `b` not the entry, `idom b` is an ancestor-or-self of `p`; and the
entry is an ancestor-or-self of every block of `R` (`valid_root`), so `idom` has no cycle on the
blocks of `R`, reachable or not (review 6, F-8).

D1 (`DomTree.dominates`): in a valid tree, an ancestor-or-self `d` of `b` lies on every path
from the entry to `b`.  By induction on the path.  Ancestry is the inductive `Anc` (`idom`
steps); the checker's `anc` climbs at most as many steps as the function has blocks, and is
sound for `Anc` (`anc_sound`), so a cycle in `idom` can only make the checker reject.
-/

namespace Fe.Sonatina.Steps

/-- The successors of each block. -/
def succMap (f : Func) : NatMap (List Nat) := .ofList (f.blocks.map fun b => (b.id, b.term.succs))

/-- The successors of each block, each once: what the computation walks, so that the number of
    edges, and the fuel, is bounded by the square of the number of blocks (a `br_table` repeats
    targets).  The validation reads `succMap`. -/
def succMapOnce (f : Func) : NatMap (List Nat) :=
  .ofList (f.blocks.map fun b => (b.id, b.term.succs.eraseDups))

def succsOf (S : NatMap (List Nat)) (b : Nat) : List Nat := (S.find? b).getD []

/-- The blocks reachable from `entry`, by a worklist of at most `fuel` steps. -/
def reachAux (S : NatMap (List Nat)) : Nat → List Nat → NatMap Unit → NatMap Unit
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, b :: work, seen =>
    if (seen.find? b).isSome then reachAux S fuel work seen
    else reachAux S fuel (succsOf S b ++ work) (seen.insert b ())

/-- Postorder of a depth-first search, by an explicit stack of at most `fuel` steps: entries
    `(b, true)` emit `b`, `(b, false)` visit it. -/
def postAux (S : NatMap (List Nat)) : Nat → List (Nat × Bool) → NatMap Unit → List Nat →
    List Nat
  | 0, _, _, acc => acc
  | _ + 1, [], _, acc => acc
  | fuel + 1, (b, true) :: st, seen, acc => postAux S fuel st seen (b :: acc)
  | fuel + 1, (b, false) :: st, seen, acc =>
    if (seen.find? b).isSome then postAux S fuel st seen acc
    else postAux S fuel ((succsOf S b).map (·, false) ++ (b, true) :: st) (seen.insert b ()) acc

/-- A dominator tree: each block's immediate dominator, reachable set, block count bound, and
    postorder numbering (`post[b] < post[idom[b]]`). -/
structure DomTree where
  idom : NatMap Nat
  /-- The reachable set the tree claims. -/
  reach : NatMap Unit
  /-- At least the number of blocks: the bound on climbing. -/
  size : Nat
  /-- Postorder number of each reachable block (strictly increasing along `idom` toward entry). -/
  post : NatMap Nat := .empty

/-- `d` is `b` or an ancestor of `b`, climbing at most `fuel` steps. -/
def DomTree.ancAux (T : DomTree) (d : Nat) : Nat → Nat → Bool
  | 0, b => b == d
  | fuel + 1, b => b == d || match T.idom.find? b with
    | some p => T.ancAux d fuel p
    | none => false

/-- `d` is an ancestor-or-self of `b`. -/
def DomTree.anc (T : DomTree) (d b : Nat) : Bool := T.ancAux d T.size b

/-- Compute the tree: the iterative algorithm, `idom` of the entry removed at the end. -/
def domTree (f : Func) : DomTree :=
  let S := succMapOnce f
  let n := f.blocks.length
  match f.blocks.head? with
  | none => ⟨.empty, .empty, n, .empty⟩
  | some e =>
    let post := (postAux S (4 * n * (n + 1) + 4) [(e.id, false)] .empty []).reverse
    -- postorder numbers, and the predecessors of each block
    let num : NatMap Nat := .ofList (post.zipIdx.map fun (b, i) => (b, i))
    let preds : NatMap (List Nat) := f.blocks.foldl (fun m b =>
      b.term.succs.eraseDups.foldl (fun m s => m.insert s (b.id :: (m.find? s).getD [])) m) .empty
    let rpo := post.reverse
    let numOf := fun b => (num.find? b).getD 0
    let rec inter (idom : NatMap Nat) : Nat → Nat → Nat → Nat
      | 0, a, _ => a
      | fuel + 1, a, b =>
        if a = b then a
        else if numOf a < numOf b then inter idom fuel ((idom.find? a).getD a) b
        else inter idom fuel a ((idom.find? b).getD b)
    -- One round over reverse postorder; whether it changed anything.
    let round (idom : NatMap Nat) : NatMap Nat × Bool := rpo.foldl (fun (idom, ch) b =>
      if b = e.id then (idom, ch) else
      match ((preds.find? b).getD []).filter (fun p => (idom.find? p).isSome) with
      | [] => (idom, ch)
      | p :: ps =>
        let d := ps.foldl (fun a q => inter idom (2 * n + 2) a q) p
        if idom.find? b == some d then (idom, ch) else (idom.insert b d, true)) (idom, false)
    let rec iter : Nat → NatMap Nat → NatMap Nat
      | 0, idom => idom
      | k + 1, idom => match round idom with
        | (idom, true) => iter k idom
        | (idom, false) => idom
    let idom := iter (n + 2) (NatMap.empty.insert e.id e.id)
    -- the entry has no immediate dominator
    let idom := rpo.foldl (fun m b => if b = e.id then m else
      match idom.find? b with | some d => m.insert b d | none => m) .empty
    ⟨idom, reachAux S (4 * n * (n + 1) + 4) [e.id] .empty, n, num⟩

/-- The validation of a tree for `f`: checks reachability closure, edge dominance (short-circuiting
    on entry `e.id`), and acyclicity via strictly increasing postorder numbers `T.post` (no
    per-block root climbs and no map insertions during validation). -/
def DomTree.valid (T : DomTree) (f : Func) : Bool :=
  let S := succMap f
  match f.blocks.head? with
  | none => false
  | some e =>
    let inR := fun b => (T.reach.find? b).isSome
    inR e.id && (T.idom.find? e.id).isNone && T.size ≥ f.blocks.length &&
    match T.post.find? e.id with
    | none => false
    | some pe =>
      f.blocks.all fun blk => !inR blk.id ||
        ((blk.id == e.id || match T.idom.find? blk.id, T.post.find? blk.id with
          | some d, some kb => inR d && (S.find? d).isSome && match T.post.find? d with
            | some kd => decide (kb < kd) && decide (kd ≤ pe)
            | none => false
          | _, _ => false) &&
         (succsOf S blk.id).all fun b => inR b && (b == e.id || match T.idom.find? b with
           | some d => d == e.id || T.anc d blk.id
           | none => false))

/-! ## D1 -/

/-- Ancestry in the tree: by steps from a block to its immediate dominator. -/
inductive DomTree.Anc (T : DomTree) (d : Nat) : Nat → Prop
  | refl : DomTree.Anc T d d
  | step {b p : Nat} : T.idom.find? b = some p → DomTree.Anc T d p → DomTree.Anc T d b

theorem DomTree.Anc.trans {T : DomTree} {d m b : Nat} (h₁ : T.Anc d m) (h₂ : T.Anc m b) :
    T.Anc d b := by
  induction h₂ with
  | refl => exact h₁
  | step hp _ ih => exact .step hp ih

theorem DomTree.ancAux_sound {T : DomTree} {d : Nat} :
    ∀ fuel b, T.ancAux d fuel b = true → T.Anc d b
  | 0, b, h => by simp only [ancAux, beq_iff_eq] at h; subst h; exact .refl
  | fuel + 1, b, h => by
    simp only [ancAux, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact .refl
    · rcases hp : T.idom.find? b with _ | p
      · rw [hp] at h; cases h
      · rw [hp] at h; exact .step hp (ancAux_sound fuel p h)

theorem DomTree.anc_sound {T : DomTree} {d b : Nat} (h : T.anc d b = true) : T.Anc d b :=
  ancAux_sound _ _ h

/-- An edge of `f`. -/
def Edge (f : Func) (p b : Nat) : Prop := ∃ blk, f.block? p = some blk ∧ b ∈ blk.term.succs

/-- A path from the entry `e` of `f` to `b`, the blocks it passes listed. -/
inductive Path (f : Func) (e : Nat) : Nat → List Nat → Prop
  | start : Path f e e [e]
  | edge {p b : Nat} {bs : List Nat} : Path f e p bs → Edge f p b → Path f e b (b :: bs)

theorem lookup_succs {p : Nat} {blk : Block} :
    ∀ {l : List Block}, l.find? (·.id == p) = some blk →
      (l.map fun b => (b.id, b.term.succs)).lookup p = some blk.term.succs
  | [], h => by cases h
  | a :: l, h => by
    simp only [List.find?_cons] at h
    simp only [List.map_cons, List.lookup_cons]
    by_cases ha : a.id = p
    · simp only [ha, beq_self_eq_true] at h ⊢
      cases h; rfl
    · simp only [show (a.id == p) = false by simpa using ha] at h
      simp only [show (p == a.id) = false by simpa using Ne.symm ha]
      exact lookup_succs h

theorem succMap_find (f : Func) (p : Nat) {blk : Block} (h : f.block? p = some blk) :
    succsOf (succMap f) p = blk.term.succs := by
  unfold succsOf succMap
  rw [NatMap.find?_ofList, lookup_succs h]
  rfl

private theorem succMap_isSome_mem {f : Func} {b : Nat} (h : ((succMap f).find? b).isSome = true) :
    ∃ blk ∈ f.blocks, blk.id = b := by
  unfold succMap at h
  rw [NatMap.find?_ofList] at h
  have go : ∀ (bs : List Block), ((bs.map fun blk => (blk.id, blk.term.succs)).lookup b).isSome = true →
      ∃ blk ∈ bs, blk.id = b := by
    intro bs
    induction bs with
    | nil => intro h0; cases h0
    | cons a rest ih =>
      intro h0
      simp only [List.map_cons, List.lookup_cons] at h0
      cases hb : (b == a.id) with
      | true => exact ⟨a, List.mem_cons_self .., (Nat.eq_of_beq_eq_true hb).symm⟩
      | false =>
        rw [hb] at h0
        obtain ⟨blk, hm, hid⟩ := ih h0
        exact ⟨blk, List.mem_cons_of_mem _ hm, hid⟩
  exact go f.blocks h

theorem DomTree.valid_entry_core {T : DomTree} {f : Func} (hv : T.valid f = true) {e : Block}
    (he : f.blocks.head? = some e) :
    (T.reach.find? e.id).isSome = true ∧ T.idom.find? e.id = none := by
  unfold DomTree.valid at hv
  rw [he] at hv
  dsimp only at hv
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
  exact ⟨hv.1.1.1, hv.1.1.2⟩

/-- In a valid tree the entry is an ancestor-or-self of every block of the reachable set. -/
theorem DomTree.valid_root {T : DomTree} {f : Func} {e : Block} (hv : T.valid f = true)
    (he : f.blocks.head? = some e) {blk : Block} (hb : blk ∈ f.blocks)
    (hr : (T.reach.find? blk.id).isSome = true) : T.Anc e.id blk.id := by
  unfold DomTree.valid at hv
  rw [he] at hv
  dsimp only at hv
  simp only [Bool.and_eq_true] at hv
  have hblocks := hv.2
  cases hpe : T.post.find? e.id with
  | none => rw [hpe] at hblocks; cases hblocks
  | some pe =>
    rw [hpe] at hblocks
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hblocks
    have step : ∀ blk ∈ f.blocks, (T.reach.find? blk.id).isSome = true →
        blk.id = e.id ∨ ∃ d kb kd, T.idom.find? blk.id = some d ∧ T.post.find? blk.id = some kb ∧
          (T.reach.find? d).isSome = true ∧ ((succMap f).find? d).isSome = true ∧
          T.post.find? d = some kd ∧ kb < kd ∧ kd ≤ pe := by
      intro b hm hrb
      rcases hblocks b hm with h | ⟨hpar, _⟩
      · rw [hrb] at h; cases h
      rcases hpar with hbe | hpar
      · exact Or.inl hbe
      · right
        cases hi : T.idom.find? b.id with
        | none => rw [hi] at hpar; cases hpar
        | some d =>
          cases hkb : T.post.find? b.id with
          | none => rw [hi, hkb] at hpar; cases hpar
          | some kb =>
            rw [hi, hkb] at hpar
            simp only [Bool.and_eq_true] at hpar
            cases hkd : T.post.find? d with
            | none => rw [hkd] at hpar; cases hpar.2
            | some kd =>
              rw [hkd] at hpar
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpar
              exact ⟨d, kb, kd, rfl, rfl, hpar.1.1, hpar.1.2, hkd, hpar.2.1, hpar.2.2⟩
    have go : ∀ gap (b : Block), b ∈ f.blocks → (T.reach.find? b.id).isSome = true →
        (∀ kb, T.post.find? b.id = some kb → pe - kb ≤ gap) → T.Anc e.id b.id := by
      intro gap
      induction gap using Nat.strong_induction_on with
      | h gap ih =>
        intro b hm hrb hgap
        rcases step b hm hrb with hbe | ⟨d, kb, kd, hi, hkb, hdr, hds, hkd, hlt, hle⟩
        · rw [hbe]; exact .refl
        · obtain ⟨blkd, hdm, hdid⟩ := succMap_isSome_mem hds
          have hgap_b := hgap kb hkb
          have hlt_gap : pe - kd < gap := by omega
          have hanc_d := ih (pe - kd) hlt_gap blkd hdm (hdid.symm ▸ hdr) (fun kd' hkd' => by
            rw [hdid, hkd] at hkd'; cases hkd'; exact Nat.le_refl _)
          exact .step hi (hdid ▸ hanc_d)
    rcases step blk hb hr with hbe | ⟨d, kb, kd, hi, hkb, hdr, hds, hkd, hlt, hle⟩
    · rw [hbe]; exact .refl
    · obtain ⟨blkd, hdm, hdid⟩ := succMap_isSome_mem hds
      have hanc_d := go (pe - kd) blkd hdm (hdid.symm ▸ hdr) (fun kd' hkd' => by
        rw [hdid, hkd] at hkd'; cases hkd'; exact Nat.le_refl _)
      exact .step hi (hdid ▸ hanc_d)

/-- A reachable block in a valid tree with no immediate dominator is the entry. -/
theorem DomTree.valid_no_idom {T : DomTree} {f : Func} {e : Block} (hv : T.valid f = true)
    (he : f.blocks.head? = some e) {blk : Block} (hb : blk ∈ f.blocks)
    (hr : (T.reach.find? blk.id).isSome = true) (hnone : T.idom.find? blk.id = none) :
    blk.id = e.id := by
  unfold DomTree.valid at hv
  rw [he] at hv
  dsimp only at hv
  simp only [Bool.and_eq_true] at hv
  have hblocks := hv.2
  cases hpe : T.post.find? e.id with
  | none => rw [hpe] at hblocks; cases hblocks
  | some pe =>
    rw [hpe] at hblocks
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hblocks
    rcases hblocks blk hb with h | ⟨hpar, _⟩
    · rw [hr] at h; cases h
    rcases hpar with hbe | hpar
    · exact hbe
    · rw [hnone] at hpar; cases hpar

theorem DomTree.valid_edge_core {T : DomTree} {f : Func} (hv : T.valid f = true) {p b : Nat}
    (hp : (T.reach.find? p).isSome = true) (hedge : Edge f p b) :
    (T.reach.find? b).isSome = true ∧
      (T.idom.find? b = none ∨ ∃ d, T.idom.find? b = some d ∧ T.Anc d p) := by
  rcases hh : f.blocks.head? with _ | e
  · simp [DomTree.valid, hh] at hv
  have hroot := (valid_entry_core hv hh).2
  have hv' := hv
  unfold DomTree.valid at hv'
  rw [hh] at hv'
  dsimp only at hv'
  simp only [Bool.and_eq_true] at hv'
  have hblocks := hv'.2
  cases hpe : T.post.find? e.id with
  | none => rw [hpe] at hblocks; cases hblocks
  | some pe =>
    rw [hpe] at hblocks
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hblocks
    obtain ⟨blk, hblk, hb⟩ := hedge
    have hmem := List.mem_of_find?_eq_some hblk
    have hid : blk.id = p := by simpa using List.find?_some hblk
    rcases hblocks blk hmem with h | ⟨_, hs⟩
    · rw [hid, hp] at h; cases h
    have hss := hs b (by rw [hid, succMap_find f p hblk]; exact hb)
    refine ⟨hss.1, ?_⟩
    rcases hss.2 with hbe | hd
    · subst hbe; exact Or.inl hroot
    · right
      cases hi : T.idom.find? b with
      | none => rw [hi] at hd; cases hd
      | some d =>
        rw [hi] at hd
        simp only [Bool.or_eq_true, beq_iff_eq] at hd
        rcases hd with rfl | hanc
        · exact ⟨e.id, rfl, hid ▸ valid_root hv hh hmem (hid.symm ▸ hp)⟩
        · exact ⟨d, rfl, hid ▸ anc_sound hanc⟩

theorem DomTree.valid_edge_ne {T : DomTree} {f : Func} {e : Block} (hv : T.valid f = true)
    (he : f.blocks.head? = some e) {p b : Nat} (hp : (T.reach.find? p).isSome = true)
    (hedge : Edge f p b) (hne : b ≠ e.id) :
    ∃ d, T.idom.find? b = some d ∧ T.Anc d p := by
  have hv' := hv
  unfold DomTree.valid at hv'
  rw [he] at hv'
  dsimp only at hv'
  simp only [Bool.and_eq_true] at hv'
  have hblocks := hv'.2
  cases hpe : T.post.find? e.id with
  | none => rw [hpe] at hblocks; cases hblocks
  | some pe =>
    rw [hpe] at hblocks
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hblocks
    obtain ⟨blk, hblk, hb⟩ := hedge
    have hmem := List.mem_of_find?_eq_some hblk
    have hid : blk.id = p := by simpa using List.find?_some hblk
    rcases hblocks blk hmem with h | ⟨_, hs⟩
    · rw [hid, hp] at h; cases h
    have hss := hs b (by rw [hid, succMap_find f p hblk]; exact hb)
    rcases hss.2 with hbe | hd
    · exact absurd hbe hne
    · cases hi : T.idom.find? b with
      | none => rw [hi] at hd; cases hd
      | some d =>
        rw [hi] at hd
        simp only [Bool.or_eq_true, beq_iff_eq] at hd
        rcases hd with rfl | hanc
        · exact ⟨e.id, rfl, hid ▸ valid_root hv he hmem (hid.symm ▸ hp)⟩
        · exact ⟨d, rfl, hid ▸ anc_sound hanc⟩

/-- D1: in a tree the validation accepts, an ancestor-or-self of a block lies on every path
    from the entry to it. -/
theorem DomTree.dominates {T : DomTree} {f : Func} {e : Block} (hv : T.valid f = true)
    (he : f.blocks.head? = some e) {d b : Nat} {bs : List Nat} (hp : Path f e.id b bs)
    (ha : T.Anc d b) : d ∈ bs := by
  obtain ⟨hre, hroot⟩ := valid_entry_core hv he
  have hreach : ∀ {b bs}, Path f e.id b bs → (T.reach.find? b).isSome = true := by
    intro b bs hp
    induction hp with
    | start => exact hre
    | @edge p b bs _ hedge ih => exact (valid_edge_core hv ih hedge).1
  induction hp generalizing d with
  | start =>
    cases ha with
    | refl => exact List.mem_singleton_self _
    | step hp' _ => rw [hroot] at hp'; cases hp'
  | @edge p b bs hpath hedge ih =>
    cases ha with
    | refl => exact List.mem_cons_self ..
    | @step _ i hi hai =>
      rcases (valid_edge_core hv (hreach hpath) hedge).2 with hnone | ⟨d', hd', hanc⟩
      · rw [hnone] at hi; cases hi
      · rw [hi] at hd'; cases hd'
        exact List.mem_cons_of_mem _ (ih (hai.trans hanc))

end Fe.Sonatina.Steps
