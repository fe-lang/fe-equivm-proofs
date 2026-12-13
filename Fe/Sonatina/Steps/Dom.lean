import Fe.Sonatina.Steps.NatMap
import Fe.Sonatina.Syntax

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

/-- A dominator tree: each block's immediate dominator, reachable set, block count bound,
    postorder numbering (`post[b] < post[idom[b]]`), and Euler-tour intervals for O(1)
    dominance queries (`ancE`). -/
structure DomTree where
  idom : NatMap Nat
  /-- The reachable set the tree claims. -/
  reach : NatMap Unit
  /-- At least the number of blocks: the bound on climbing. -/
  size : Nat
  /-- Postorder number of each reachable block (strictly increasing along `idom` toward entry). -/
  post : NatMap Nat := .empty
  /-- Euler-tour entry time of each reachable block (untrusted hint checked via `atTime`). -/
  tin : NatMap Nat := .empty
  /-- Euler-tour exit time of each reachable block (checked on exit in `eulerOk`). -/
  tout : NatMap Nat := .empty
  /-- Event at each Euler-tour timestamp `t < eulerLen`: `(block, isEnter)`. -/
  atTime : NatMap (Nat × Bool) := .empty
  /-- Chronological Euler-tour trace `(block, isEnter)` of `idom` rooted at the entry. -/
  euler : List (Nat × Bool) := []
  /-- Length of `euler`. -/
  eulerLen : Nat := 0

/-- `d` is `b` or an ancestor of `b`, climbing at most `fuel` steps. -/
def DomTree.ancAux (T : DomTree) (d : Nat) : Nat → Nat → Bool
  | 0, b => b == d
  | fuel + 1, b => b == d || match T.idom.find? b with
    | some p => T.ancAux d fuel p
    | none => false

/-- `d` is an ancestor-or-self of `b`. -/
def DomTree.anc (T : DomTree) (d b : Nat) : Bool := T.ancAux d T.size b

/-- O(1) Euler-tour ancestor-or-self check when `euler` is populated (falling back to `anc`
    on small functions where `euler` is empty), sound whenever `T.eulerCheck` holds. -/
def DomTree.ancE (T : DomTree) (d b : Nat) : Bool :=
  if T.euler.isEmpty then T.anc d b
  else b == d || match T.tin.find? d, T.tin.find? b, T.tout.find? d with
    | some td, some tb, some od =>
      Nat.ble td tb && Nat.blt tb od && Nat.blt od T.eulerLen &&
      (T.atTime.find? td == some (d, true)) &&
      (T.atTime.find? tb == some (b, true)) &&
      (T.atTime.find? od == some (d, false))
    | _, _, _ => false

/-- Validate an Euler-tour trace `euler` of `T.idom` in one linear pass with zero map insertions. -/
def DomTree.eulerOkAux (T : DomTree) : List (Nat × Bool) → Nat → List Nat → Bool
  | [], t, stk => stk.isEmpty && t == T.eulerLen
  | (b, true) :: rest, t, stk =>
    let parOk := match stk with
      | [] => (T.idom.find? b).isNone
      | p :: _ => T.idom.find? b == some p
    parOk && (T.atTime.find? t == some (b, true)) && T.eulerOkAux rest (t + 1) (b :: stk)
  | (b, false) :: rest, t, stk =>
    match stk with
    | top :: restStk =>
      (top == b) && (T.atTime.find? t == some (b, false)) &&
      (T.tout.find? b == some t) && T.eulerOkAux rest (t + 1) restStk
    | [] => false

def DomTree.eulerOk (T : DomTree) : Bool :=
  T.eulerOkAux T.euler 0 []

/-- Either `euler` is omitted (small trees, where `ancE` falls back to `anc`) or it validates. -/
def DomTree.eulerCheck (T : DomTree) : Bool :=
  T.euler.isEmpty || T.eulerOk

/-- Compute the dominator tree from a CFG represented as `(blockId, succs)` pairs: the iterative
    Cooper-Harvey-Kennedy algorithm, `idom` of the entry removed at the end. -/
def domTreeCfg (bs : List (Nat × List Nat)) : DomTree :=
  let S : NatMap (List Nat) := .ofList (bs.map fun (id, ss) => (id, ss.eraseDups))
  let n := bs.length
  match bs.head? with
  | none => ⟨.empty, .empty, n, .empty, .empty, .empty, .empty, [], 0⟩
  | some (eid, _) =>
    let post := (postAux S (4 * n * (n + 1) + 4) [(eid, false)] .empty []).reverse
    -- postorder numbers, and the predecessors of each block
    let num : NatMap Nat := .ofList (post.zipIdx.map fun (b, i) => (b, i))
    let preds : NatMap (List Nat) := bs.foldl (fun m (id, ss) =>
      ss.eraseDups.foldl (fun m s => m.insert s (id :: (m.find? s).getD [])) m) .empty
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
      if b = eid then (idom, ch) else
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
    let idom := iter (n + 2) (NatMap.empty.insert eid eid)
    -- the entry has no immediate dominator
    let idom := rpo.foldl (fun m b => if b = eid then m else
      match idom.find? b with | some d => m.insert b d | none => m) .empty
    let reach := reachAux S (4 * n * (n + 1) + 4) [eid] .empty
    if n < 128 then
      ⟨idom, reach, n, num, .empty, .empty, .empty, [], 0⟩
    else
      let children : NatMap (List Nat) := rpo.foldl (fun m b =>
        match idom.find? b with
        | some p => m.insert p (b :: (m.find? p).getD [])
        | none => m) .empty
      let rec eulerAux : Nat → List (Nat × Bool) → Nat → NatMap Nat → NatMap Nat →
          NatMap (Nat × Bool) → List (Nat × Bool) →
          Nat × NatMap Nat × NatMap Nat × NatMap (Nat × Bool) × List (Nat × Bool)
        | 0, _, t, tin, tout, atT, rev => (t, tin, tout, atT, rev.reverse)
        | _ + 1, [], t, tin, tout, atT, rev => (t, tin, tout, atT, rev.reverse)
        | fuel + 1, (b, true) :: st, t, tin, tout, atT, rev =>
          eulerAux fuel st (t + 1) tin (tout.insert b t) (atT.insert t (b, false)) ((b, false) :: rev)
        | fuel + 1, (b, false) :: st, t, tin, tout, atT, rev =>
          let cs := ((children.find? b).getD []).map (·, false)
          eulerAux fuel (cs ++ (b, true) :: st) (t + 1) (tin.insert b t) tout (atT.insert t (b, true))
            ((b, true) :: rev)
      let (elen, tin, tout, atT, euler) := eulerAux (2 * n + 4) [(eid, false)] 0 .empty .empty .empty []
      ⟨idom, reach, n, num, tin, tout, atT, euler, elen⟩

/-- Compute the tree: the iterative algorithm, `idom` of the entry removed at the end. -/
def domTree (f : Func) : DomTree :=
  domTreeCfg (f.blocks.map fun b => (b.id, b.term.succs))

/-- Functions with identical block-id and successor lists produce the exact same dominator tree. -/
theorem domTree_eq_of_cfg {f g : Func}
    (h : f.blocks.map (fun b => (b.id, b.term.succs)) = g.blocks.map (fun b => (b.id, b.term.succs))) :
    domTree f = domTree g := by
  simp only [domTree, h]

/-- The validation of a tree for `f`: checks reachability closure, Euler-tour trace (when present),
    edge dominance (using `ancE`), and acyclicity via strictly increasing postorder numbers
    `T.post` (no per-block root climbs and no map insertions during validation). -/
def DomTree.valid (T : DomTree) (f : Func) : Bool :=
  let S := succMap f
  match f.blocks.head? with
  | none => false
  | some e =>
    let inR := fun b => (T.reach.find? b).isSome
    inR e.id && (T.idom.find? e.id).isNone && Nat.ble f.blocks.length T.size && T.eulerCheck &&
    match T.post.find? e.id with
    | none => false
    | some pe =>
      f.blocks.all fun blk => !inR blk.id ||
        ((blk.id == e.id || match T.idom.find? blk.id, T.post.find? blk.id with
          | some d, some kb => inR d && (S.find? d).isSome && match T.post.find? d with
            | some kd => Nat.blt kb kd && Nat.ble kd pe
            | none => false
          | _, _ => false) &&
         (succsOf S blk.id).all fun b => inR b && (b == e.id || match T.idom.find? b with
           | some d => d == e.id || T.ancE d blk.id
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

private def StackChain (T : DomTree) : List Nat → Prop
  | [] => True
  | [_] => True
  | c :: p :: rest => T.idom.find? c = some p ∧ StackChain T (p :: rest)

private theorem stackChain_anc {T : DomTree} {d : Nat} :
    ∀ {stk : List Nat} {x : Nat}, StackChain T (x :: stk) → d ∈ x :: stk → T.Anc d x
  | [], x, _, hd => by
    simp only [List.mem_singleton] at hd
    rw [hd]; exact .refl
  | y :: rest, x, ⟨hxy, hrest⟩, hd => by
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact .refl
    · exact .step hxy (stackChain_anc hrest hd')

private theorem eulerOkAux_len {T : DomTree} :
    ∀ {l : List (Nat × Bool)} {t : Nat} {stk : List Nat},
      T.eulerOkAux l t stk = true → t + l.length = T.eulerLen
  | [], t, stk, h => by
    simp only [DomTree.eulerOkAux, Bool.and_eq_true, beq_iff_eq] at h
    simpa using h.2
  | (b, true) :: rest, t, stk, h => by
    simp only [DomTree.eulerOkAux, Bool.and_eq_true] at h
    have ih := eulerOkAux_len h.2
    simp only [List.length_cons]; omega
  | (b, false) :: rest, t, stk, h => by
    cases stk with
    | nil => cases h
    | cons top restStk =>
      simp only [DomTree.eulerOkAux, Bool.and_eq_true] at h
      have ih := eulerOkAux_len h.2
      simp only [List.length_cons]; omega

private theorem eulerOkAux_tout {T : DomTree} {d od : Nat} :
    ∀ {l : List (Nat × Bool)} {t : Nat} {stk : List Nat},
      T.eulerOkAux l t stk = true → t ≤ od → od < t + l.length →
      T.atTime.find? od = some (d, false) → T.tout.find? d = some od
  | [], _, _, _, hle, hlt, _ => by simp at hlt; omega
  | (x, true) :: rest, t, stk, h, hle, hlt, hat => by
    simp only [DomTree.eulerOkAux, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : od = t
    · rw [heq, h.1.2] at hat; cases hat
    · exact eulerOkAux_tout h.2 (by omega) (by simp only [List.length_cons] at hlt; omega) hat
  | (x, false) :: rest, t, stk, h, hle, hlt, hat => by
    cases stk with
    | nil => cases h
    | cons top restStk =>
      simp only [DomTree.eulerOkAux, Bool.and_eq_true, beq_iff_eq] at h
      by_cases heq : od = t
      · rw [heq, h.1.1.2] at hat
        cases hat
        exact heq ▸ h.1.2
      · exact eulerOkAux_tout h.2 (by omega) (by simp only [List.length_cons] at hlt; omega) hat

private theorem eulerOkAux_inStack {T : DomTree} {d b tb od : Nat} :
    ∀ {l : List (Nat × Bool)} {t : Nat} {stk : List Nat},
      T.eulerOkAux l t stk = true → StackChain T stk → d ∈ stk →
      t ≤ tb → tb < od → od < t + l.length →
      T.atTime.find? tb = some (b, true) → T.atTime.find? od = some (d, false) →
      T.Anc d b
  | [], _, _, _, _, _, hle, hlt1, hlt2, _, _ => by simp at hlt2; omega
  | (x, true) :: rest, t, stk, h, hch, hdin, hle, hlt1, hlt2, htb, hod => by
    cases stk with
    | nil => cases hdin
    | cons p restStk =>
      simp only [DomTree.eulerOkAux, Bool.and_eq_true, beq_iff_eq] at h
      have hch' : StackChain T (x :: p :: restStk) := ⟨h.1.1, hch⟩
      by_cases heq : tb = t
      · rw [heq, h.1.2] at htb
        cases htb
        exact .step h.1.1 (stackChain_anc hch hdin)
      · exact eulerOkAux_inStack h.2 hch' (List.mem_cons_of_mem x hdin)
          (by omega) hlt1 (by simp only [List.length_cons] at hlt2; omega) htb hod
  | (x, false) :: rest, t, stk, h, hch, hdin, hle, hlt1, hlt2, htb, hod => by
    cases stk with
    | nil => cases h
    | cons top restStk =>
      simp only [DomTree.eulerOkAux, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨htop, hat⟩, htout⟩, hrest⟩ := h
      subst htop
      by_cases heq : tb = t
      · rw [heq, hat] at htb; cases htb
      · have hch' : StackChain T restStk := by
          cases restStk with
          | nil => trivial
          | cons _ _ => exact hch.2
        have hne : d ≠ top := by
          intro hdt; subst hdt
          have htout' := eulerOkAux_tout hrest (by omega)
            (by simp only [List.length_cons] at hlt2; omega) hod
          rw [htout] at htout'
          cases htout'; omega
        have hdin' : d ∈ restStk := (List.mem_cons.mp hdin).resolve_left hne
        exact eulerOkAux_inStack hrest hch' hdin'
          (by omega) hlt1 (by simp only [List.length_cons] at hlt2; omega) htb hod

private theorem eulerOkAux_spec {T : DomTree} {d b td tb od : Nat} :
    ∀ {l : List (Nat × Bool)} {t : Nat} {stk : List Nat},
      T.eulerOkAux l t stk = true → StackChain T stk →
      t ≤ td → td < tb → tb < od → od < t + l.length →
      T.atTime.find? td = some (d, true) → T.atTime.find? tb = some (b, true) →
      T.atTime.find? od = some (d, false) → T.Anc d b
  | [], _, _, _, _, _, _, _, hlt, _, _, _ => by simp at hlt; omega
  | (x, true) :: rest, t, stk, h, hch, hle, hlt1, hlt2, hlt3, htd, htb, hod => by
    have hch' : StackChain T (x :: stk) := by
      cases stk with
      | nil => trivial
      | cons p restStk =>
        simp only [DomTree.eulerOkAux, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨h.1.1, hch⟩
    simp only [DomTree.eulerOkAux, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : td = t
    · rw [heq, h.1.2] at htd
      cases htd
      exact eulerOkAux_inStack h.2 hch' (List.mem_cons_self ..)
        (by omega) hlt2 (by simp only [List.length_cons] at hlt3; omega) htb hod
    · exact eulerOkAux_spec h.2 hch' (by omega) hlt1 hlt2
        (by simp only [List.length_cons] at hlt3; omega) htd htb hod
  | (x, false) :: rest, t, stk, h, hch, hle, hlt1, hlt2, hlt3, htd, htb, hod => by
    cases stk with
    | nil => cases h
    | cons top restStk =>
      simp only [DomTree.eulerOkAux, Bool.and_eq_true, beq_iff_eq] at h
      by_cases heq : td = t
      · rw [heq, h.1.1.2] at htd; cases htd
      · have hch' : StackChain T restStk := by
          cases restStk with
          | nil => trivial
          | cons _ _ => exact hch.2
        exact eulerOkAux_spec h.2 hch' (by omega) hlt1 hlt2
          (by simp only [List.length_cons] at hlt3; omega) htd htb hod

theorem DomTree.ancE_sound_of_check {T : DomTree} (he : T.eulerCheck = true) {d b : Nat}
    (h : T.ancE d b = true) : T.Anc d b := by
  unfold DomTree.ancE at h
  cases hem : T.euler.isEmpty with
  | true =>
    rw [hem] at h
    exact anc_sound h
  | false =>
    rw [hem] at h
    have heok : T.eulerOk = true := by
      unfold DomTree.eulerCheck at he
      rw [hem, Bool.false_or] at he
      exact he
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact .refl
    · cases htd : T.tin.find? d with
      | none => rw [htd] at h; cases h
      | some td =>
        cases htb : T.tin.find? b with
        | none => rw [htd, htb] at h; cases h
        | some tb =>
          cases hod : T.tout.find? d with
          | none => rw [htd, htb, hod] at h; cases h
          | some od =>
            rw [htd, htb, hod] at h
            simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h
            obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hatd⟩, hatb⟩, haod⟩ := h
            by_cases heq : td = tb
            · rw [heq, hatb] at hatd; cases hatd; exact .refl
            · have hlen := eulerOkAux_len heok
              exact eulerOkAux_spec heok trivial (Nat.zero_le td) (by omega) h2 (by omega) hatd hatb haod

theorem DomTree.valid_eulerCheck {T : DomTree} {f : Func} (hv : T.valid f = true) :
    T.eulerCheck = true := by
  rcases hh : f.blocks.head? with _ | e
  · simp [DomTree.valid, hh] at hv
  · unfold DomTree.valid at hv
    rw [hh] at hv
    dsimp only at hv
    simp only [Bool.and_eq_true] at hv
    exact hv.1.2

theorem DomTree.ancE_sound {T : DomTree} {f : Func} (hv : T.valid f = true) {d b : Nat}
    (h : T.ancE d b = true) : T.Anc d b :=
  ancE_sound_of_check (valid_eulerCheck hv) h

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
  exact ⟨hv.1.1.1.1, hv.1.1.1.2⟩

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
              simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hpar
              exact ⟨d, kb, kd, rfl, rfl, hpar.1.1, hpar.1.2, hkd, hpar.2.1, hpar.2.2⟩
    have go : ∀ gap (b : Block), b ∈ f.blocks → (T.reach.find? b.id).isSome = true →
        (∀ kb, T.post.find? b.id = some kb → pe - kb ≤ gap) → T.Anc e.id b.id := by
      intro gap
      induction gap using Nat.strongRecOn with
      | ind gap ih =>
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
        · exact ⟨d, rfl, hid ▸ ancE_sound hv hanc⟩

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
        · exact ⟨d, rfl, hid ▸ ancE_sound hv hanc⟩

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

/-! ## Fused validation with a precomputed unique block-id set -/

/-- Insert all block ids of `bs` into `m`, returning `none` if any id is duplicated. -/
def blockIdSet : NatMap Unit → List Block → Option (NatMap Unit)
  | m, [] => some m
  | m, b :: rest =>
    match m.insertNew b.id () with
    | some m' => blockIdSet m' rest
    | none => none

private theorem nat_beq_self (a : Nat) : (a == a) = true := Nat.beq_refl a

theorem blockIdSet_spec : ∀ (m : NatMap Unit) (bs : List Block) (B : NatMap Unit),
    blockIdSet m bs = some B →
      (bs.map (·.id)).Nodup ∧
      (∀ b ∈ bs, m.find? b.id = none) ∧
      (∀ k, (B.find? k).isSome = ((m.find? k).isSome || bs.any (·.id == k)))
  | m, [], B, h => by
    cases h
    exact ⟨List.nodup_nil, (fun _ hb => by cases hb), (fun k => by simp)⟩
  | m, b :: rest, B, h => by
    simp only [blockIdSet, NatMap.insertNew_spec] at h
    cases hnone : (m.find? b.id).isNone with
    | false => simp only [hnone, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | true =>
      simp only [hnone, ↓reduceIte] at h
      have hm0 : m.find? b.id = none := Option.isNone_iff_eq_none.mp hnone
      obtain ⟨hnd, hfresh, hfind⟩ := blockIdSet_spec (m.insert b.id ()) rest B h
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, fun b' hb' => ?_, fun k => ?_⟩
      · obtain ⟨b', hb', hid⟩ := List.mem_map.mp hmem
        have hf := hfresh b' hb'
        rw [hid, NatMap.find?_insert] at hf
        simp at hf
      · rcases List.mem_cons.mp hb' with rfl | hrest
        · exact hm0
        · have hf := hfresh b' hrest
          rw [NatMap.find?_insert] at hf
          exact if heq : b'.id = b.id then by
            simp only [heq, ↓reduceIte] at hf; cases hf
          else by
            simp only [heq, ↓reduceIte] at hf; exact hf
      · rw [hfind k, NatMap.find?_insert]
        simp only [List.any_cons]
        exact if heq : k = b.id then by
          subst heq; simp only [↓reduceIte, Option.isSome_some, Bool.true_or, nat_beq_self, Bool.or_true]
        else by
          have hbe : (b.id == k) = false := by
            cases h' : (b.id == k) with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true h').symm heq
          simp only [heq, ↓reduceIte, hbe, Bool.false_or]

/-- Dominator-tree validation reusing a precomputed unique block-id set `B` and reading
    `blk.term.succs` directly without constructing `succMap f` (`DomTree.validWithB_eq`). -/
def DomTree.validWithB (T : DomTree) (B : NatMap Unit) (f : Func) : Bool :=
  match f.blocks.head? with
  | none => false
  | some e =>
    let inR := fun b => (T.reach.find? b).isSome
    inR e.id && (T.idom.find? e.id).isNone && Nat.ble f.blocks.length T.size && T.eulerCheck &&
    match T.post.find? e.id with
    | none => false
    | some pe =>
      f.blocks.all fun blk => !inR blk.id ||
        ((blk.id == e.id || match T.idom.find? blk.id, T.post.find? blk.id with
          | some d, some kb => inR d && (B.find? d).isSome && match T.post.find? d with
            | some kd => Nat.blt kb kd && Nat.ble kd pe
            | none => false
          | _, _ => false) &&
         blk.term.succs.all fun b => inR b && (b == e.id || match T.idom.find? b with
           | some d => d == e.id || d == blk.id || T.ancE d blk.id
           | none => false))

private theorem ancE_self (T : DomTree) (b : Nat) : T.ancE b b = true := by
  unfold DomTree.ancE
  cases T.euler.isEmpty with
  | true =>
    simp only [↓reduceIte, DomTree.anc]
    cases T.size with
    | zero => exact nat_beq_self b
    | succ n => simp only [DomTree.ancAux, nat_beq_self, Bool.true_or]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, nat_beq_self, Bool.true_or]

private theorem lookup_map_succs_of_nodup :
    ∀ {bs : List Block} {blk : Block},
      (bs.map (·.id)).Nodup → blk ∈ bs →
      (bs.map fun b => (b.id, b.term.succs)).lookup blk.id = some blk.term.succs
  | [], _, _, h => nomatch h
  | b :: rest, blk, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.lookup]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [nat_beq_self]
    · have hne : (blk.id == b.id) = false := by
        cases h' : (blk.id == b.id) with
        | false => rfl
        | true =>
          have heq := Nat.eq_of_beq_eq_true h'
          exact absurd (heq ▸ List.mem_map_of_mem hrest) hnd.1
      rw [hne]
      exact lookup_map_succs_of_nodup hnd.2 hrest

private theorem lookup_map_succs_isSome (bs : List Block) (k : Nat) :
    ((bs.map fun b => (b.id, b.term.succs)).lookup k).isSome = bs.any (·.id == k) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.lookup, List.any_cons]
    cases h : (k == b.id) with
    | true =>
      have heq := Nat.eq_of_beq_eq_true h
      subst heq; simp only [Option.isSome_some, nat_beq_self, Bool.true_or]
    | false =>
      have h' : (b.id == k) = false := by
        cases h2 : (b.id == k) with
        | false => rfl
        | true =>
          have heq := Nat.eq_of_beq_eq_true h2
          subst heq; exact absurd (h.symm.trans (nat_beq_self _)) Bool.false_ne_true
      rw [h', Bool.false_or, ih]

private theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem DomTree.validWithB_eq {T : DomTree} {B : NatMap Unit} {f : Func}
    (hB : blockIdSet .empty f.blocks = some B) :
    T.validWithB B f = T.valid f := by
  obtain ⟨hnd, _, hfind⟩ := blockIdSet_spec .empty f.blocks B hB
  have hBsucc : ∀ k, (B.find? k).isSome = ((succMap f).find? k).isSome := by
    intro k
    rw [hfind k, NatMap.find?_empty, Option.isSome_none, Bool.false_or,
      succMap, NatMap.find?_ofList, lookup_map_succs_isSome]
  unfold DomTree.validWithB DomTree.valid
  cases hfb : f.blocks with
  | nil => rfl
  | cons e rest =>
    simp only [List.head?_cons]
    cases T.post.find? e.id with
    | none => rfl
    | some pe =>
      congr 1
      apply list_all_congr
      intro blk hblk
      have hblk' : blk ∈ f.blocks := hfb.symm ▸ hblk
      have hsucc : succsOf (succMap f) blk.id = blk.term.succs := by
        unfold succsOf succMap
        rw [NatMap.find?_ofList, lookup_map_succs_of_nodup hnd hblk']
        rfl
      rw [hsucc]
      congr 1
      congr 1
      · cases (blk.id == e.id) with
        | true => rfl
        | false =>
          cases T.idom.find? blk.id with
          | none => rfl
          | some d =>
            cases T.post.find? blk.id with
            | none => rfl
            | some kb => simp only [hBsucc d]
      · apply list_all_congr
        intro b _
        congr 1
        cases (b == e.id) with
        | true => rfl
        | false =>
          cases T.idom.find? b with
          | none => rfl
          | some d =>
            dsimp only
            cases hdb : (d == blk.id) with
            | false => simp only [Bool.false_or, Bool.or_false]
            | true =>
              have heq := Nat.eq_of_beq_eq_true hdb
              subst heq
              simp only [ancE_self, Bool.or_true]

end Fe.Sonatina.Steps
