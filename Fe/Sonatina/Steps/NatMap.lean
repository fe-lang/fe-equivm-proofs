/-!
# A map on naturals the kernel reduces

A binary trie on the bits of the key, least significant bit first.  Lookup recurses on the
trie, insertion on a fuel that is the key itself, so both are structurally recursive: the kernel
evaluates them with no well-founded recursion, as `PcTree` in `Decode.lean`.  The keys are value,
instruction and block ids, below `2 ^ 32`; a lookup takes at most 32 steps.
-/

namespace Fe.Sonatina.Steps

/-- A map from naturals to `α`: the entry of key 0, and the tries of the even and the odd keys,
    halved. -/
inductive NatMap (α : Type) where
  | empty
  | node (here : Option α) (c0 c1 c2 c3 : NatMap α)
  deriving Inhabited

namespace NatMap

variable {α : Type}

def find? : NatMap α → Nat → Option α
  | .empty, _ => none
  | .node h c0 c1 c2 c3, k =>
    match k with
    | 0 => h
    | _ =>
      match Nat.mod k 4 with
      | 0 => c0.find? (Nat.div k 4)
      | 1 => c1.find? (Nat.div k 4)
      | 2 => c2.find? (Nat.div k 4)
      | _ => c3.find? (Nat.div k 4)

/-- Insert at key `k`, with fuel at least `k`. -/
def insertAux (v : α) : Nat → NatMap α → Nat → NatMap α
  | _, .empty, 0 => .node (some v) .empty .empty .empty .empty
  | _, .node _ c0 c1 c2 c3, 0 => .node (some v) c0 c1 c2 c3
  | 0, t, _ + 1 => t
  | fuel + 1, .empty, k@(_ + 1) =>
    match Nat.mod k 4 with
    | 0 => .node none (insertAux v fuel .empty (Nat.div k 4)) .empty .empty .empty
    | 1 => .node none .empty (insertAux v fuel .empty (Nat.div k 4)) .empty .empty
    | 2 => .node none .empty .empty (insertAux v fuel .empty (Nat.div k 4)) .empty
    | _ => .node none .empty .empty .empty (insertAux v fuel .empty (Nat.div k 4))
  | fuel + 1, .node h c0 c1 c2 c3, k@(_ + 1) =>
    match Nat.mod k 4 with
    | 0 => .node h (insertAux v fuel c0 (Nat.div k 4)) c1 c2 c3
    | 1 => .node h c0 (insertAux v fuel c1 (Nat.div k 4)) c2 c3
    | 2 => .node h c0 c1 (insertAux v fuel c2 (Nat.div k 4)) c3
    | _ => .node h c0 c1 c2 (insertAux v fuel c3 (Nat.div k 4))

def insert (t : NatMap α) (k : Nat) (v : α) : NatMap α := insertAux v k t k

/-- Insert `v` at key `k` with fuel, returning `none` if `k` is already mapped. -/
def insertNewAux (v : α) : Nat → NatMap α → Nat → Option (NatMap α)
  | _, .empty, 0 => some (.node (some v) .empty .empty .empty .empty)
  | _, .node none c0 c1 c2 c3, 0 => some (.node (some v) c0 c1 c2 c3)
  | _, .node (some _) _ _ _ _, 0 => none
  | 0, _, _ + 1 => none
  | fuel + 1, .empty, k@(_ + 1) =>
    match Nat.mod k 4 with
    | 0 => match insertNewAux v fuel .empty (Nat.div k 4) with
      | some c' => some (.node none c' .empty .empty .empty)
      | none => none
    | 1 => match insertNewAux v fuel .empty (Nat.div k 4) with
      | some c' => some (.node none .empty c' .empty .empty)
      | none => none
    | 2 => match insertNewAux v fuel .empty (Nat.div k 4) with
      | some c' => some (.node none .empty .empty c' .empty)
      | none => none
    | _ => match insertNewAux v fuel .empty (Nat.div k 4) with
      | some c' => some (.node none .empty .empty .empty c')
      | none => none
  | fuel + 1, .node h c0 c1 c2 c3, k@(_ + 1) =>
    match Nat.mod k 4 with
    | 0 => match insertNewAux v fuel c0 (Nat.div k 4) with
      | some c' => some (.node h c' c1 c2 c3)
      | none => none
    | 1 => match insertNewAux v fuel c1 (Nat.div k 4) with
      | some c' => some (.node h c0 c' c2 c3)
      | none => none
    | 2 => match insertNewAux v fuel c2 (Nat.div k 4) with
      | some c' => some (.node h c0 c1 c' c3)
      | none => none
    | _ => match insertNewAux v fuel c3 (Nat.div k 4) with
      | some c' => some (.node h c0 c1 c2 c')
      | none => none

/-- Insert `v` at key `k` if absent, returning `none` if `k` is already mapped (`insertNew_spec`). -/
def insertNew (t : NatMap α) (k : Nat) (v : α) : Option (NatMap α) := insertNewAux v k t k

@[simp] theorem find?_empty (k : Nat) : (empty : NatMap α).find? k = none := rfl

private theorem div4_lt_of_succ_le {k fuel : Nat} (hk : k + 1 ≤ fuel + 1) : (k + 1) / 4 ≤ fuel := by
  have h1 : (k + 1) / 4 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
  exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h1 hk)

private theorem eq_of_div4_mod4 {a b : Nat} (hd : a / 4 = b / 4) (hm : a % 4 = b % 4) : a = b := by
  have ha := Nat.div_add_mod a 4
  have hb := Nat.div_add_mod b 4
  rw [hd, hm] at ha
  exact ha.symm.trans hb

private theorem ne_of_mod4_ne {a b : Nat} (h : a % 4 ≠ b % 4) : a ≠ b := fun he => h (he ▸ rfl)
private theorem ne_of_div4_ne {a b : Nat} (h : a / 4 ≠ b / 4) : a ≠ b := fun he => h (he ▸ rfl)

private def childOf (c0 c1 c2 c3 : NatMap α) : Nat → NatMap α
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | _ => c3

private def setChild (c0 c1 c2 c3 : NatMap α) (r : Nat) (x : NatMap α) :
    NatMap α × NatMap α × NatMap α × NatMap α :=
  match r with
  | 0 => (x, c1, c2, c3)
  | 1 => (c0, x, c2, c3)
  | 2 => (c0, c1, x, c3)
  | _ => (c0, c1, c2, x)

private theorem childOf_empty (r : Nat) : childOf (.empty : NatMap α) .empty .empty .empty r = .empty := by
  cases r with
  | zero => rfl
  | succ r1 => cases r1 with | zero => rfl | succ r2 => cases r2 <;> rfl

private theorem childOf_setChild (c0 c1 c2 c3 x : NatMap α) {r r' : Nat} (hr : r < 4) (hr' : r' < 4) :
    let q := setChild c0 c1 c2 c3 r x
    childOf q.1 q.2.1 q.2.2.1 q.2.2.2 r' = if r' = r then x else childOf c0 c1 c2 c3 r' := by
  match r, r' with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp [setChild, childOf]
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
    simp [setChild, childOf]
  | _ + 4, _ => exact absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 4 _))
  | _, _ + 4 => exact absurd hr' (Nat.not_lt_of_ge (Nat.le_add_left 4 _))

private theorem find?_node_eq (h : Option α) (c0 c1 c2 c3 : NatMap α) (k : Nat) :
    (NatMap.node h c0 c1 c2 c3).find? k =
      if k = 0 then h else (childOf c0 c1 c2 c3 (k % 4)).find? (k / 4) := by
  cases k with
  | zero => rfl
  | succ n =>
    simp only [find?, Nat.succ_ne_zero, ↓reduceIte]
    change (match (n + 1) % 4 with
      | 0 => c0.find? ((n + 1) / 4)
      | 1 => c1.find? ((n + 1) / 4)
      | 2 => c2.find? ((n + 1) / 4)
      | _ => c3.find? ((n + 1) / 4)) = _
    cases (n + 1) % 4 with
    | zero => rfl
    | succ r1 => cases r1 with | zero => rfl | succ r2 => cases r2 <;> rfl

private theorem insertAux_empty_succ (v : α) (fuel k : Nat) :
    let q := setChild (.empty : NatMap α) .empty .empty .empty ((k + 1) % 4)
      (insertAux v fuel .empty ((k + 1) / 4))
    insertAux v (fuel + 1) .empty (k + 1) = NatMap.node none q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  change (match (k + 1) % 4 with
    | 0 => NatMap.node none (insertAux v fuel .empty ((k + 1) / 4)) .empty .empty .empty
    | 1 => NatMap.node none .empty (insertAux v fuel .empty ((k + 1) / 4)) .empty .empty
    | 2 => NatMap.node none .empty .empty (insertAux v fuel .empty ((k + 1) / 4)) .empty
    | _ => NatMap.node none .empty .empty .empty (insertAux v fuel .empty ((k + 1) / 4))) = _
  cases (k + 1) % 4 with
  | zero => rfl
  | succ r1 => cases r1 with | zero => rfl | succ r2 => cases r2 <;> rfl

private theorem insertAux_node_succ (v : α) (fuel : Nat) (h : Option α) (c0 c1 c2 c3 : NatMap α) (k : Nat) :
    let r := (k + 1) % 4
    let q := setChild c0 c1 c2 c3 r (insertAux v fuel (childOf c0 c1 c2 c3 r) ((k + 1) / 4))
    insertAux v (fuel + 1) (.node h c0 c1 c2 c3) (k + 1) = NatMap.node h q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  change (match (k + 1) % 4 with
    | 0 => NatMap.node h (insertAux v fuel c0 ((k + 1) / 4)) c1 c2 c3
    | 1 => NatMap.node h c0 (insertAux v fuel c1 ((k + 1) / 4)) c2 c3
    | 2 => NatMap.node h c0 c1 (insertAux v fuel c2 ((k + 1) / 4)) c3
    | _ => NatMap.node h c0 c1 c2 (insertAux v fuel c3 ((k + 1) / 4))) = _
  cases (k + 1) % 4 with
  | zero => rfl
  | succ r1 => cases r1 with | zero => rfl | succ r2 => cases r2 <;> rfl

theorem find?_insertAux (v : α) :
    ∀ (fuel : Nat) (t : NatMap α) (k k' : Nat), k ≤ fuel →
      (insertAux v fuel t k).find? k' = if k' = k then some v else t.find? k'
  | fuel, .empty, 0, k', _ => by
    cases fuel <;> simp only [insertAux, find?_node_eq, childOf_empty, find?_empty] <;>
      exact if h0 : k' = 0 then by simp only [h0, ↓reduceIte] else by simp only [h0, ↓reduceIte]
  | fuel, .node h c0 c1 c2 c3, 0, k', _ => by
    cases fuel <;> simp only [insertAux, find?_node_eq] <;>
      exact if h0 : k' = 0 then by simp only [h0, ↓reduceIte] else by simp only [h0, ↓reduceIte]
  | 0, t, k + 1, k', hk => absurd hk (Nat.not_succ_le_zero k)
  | fuel + 1, .empty, k + 1, k', hk => by
    have hf := div4_lt_of_succ_le hk
    rw [insertAux_empty_succ, find?_node_eq]
    exact if hk0 : k' = 0 then by
      subst hk0; simp only [↓reduceIte, Nat.zero_ne_add_one, find?_empty]
    else by
      simp only [hk0, ↓reduceIte]
      rw [childOf_setChild _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
      exact if hm : k' % 4 = (k + 1) % 4 then by
        simp only [hm, ↓reduceIte, find?_insertAux v fuel .empty ((k + 1) / 4) (k' / 4) hf, find?_empty]
        exact if hd : k' / 4 = (k + 1) / 4 then by
          have heq := eq_of_div4_mod4 hd hm
          simp only [heq, ↓reduceIte]
        else by
          have hne := ne_of_div4_ne hd
          simp only [hd, hne, ↓reduceIte]
      else by
        have hne := ne_of_mod4_ne hm
        simp only [hm, hne, ↓reduceIte, childOf_empty, find?_empty]
  | fuel + 1, .node h c0 c1 c2 c3, k + 1, k', hk => by
    have hf := div4_lt_of_succ_le hk
    rw [insertAux_node_succ, find?_node_eq]
    exact if hk0 : k' = 0 then by
      subst hk0; simp only [↓reduceIte, Nat.zero_ne_add_one, find?_node_eq]
    else by
      simp only [hk0, ↓reduceIte]
      rw [childOf_setChild _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
      exact if hm : k' % 4 = (k + 1) % 4 then by
        simp only [hm, ↓reduceIte, find?_insertAux v fuel _ ((k + 1) / 4) (k' / 4) hf, find?_node_eq, hk0]
        exact if hd : k' / 4 = (k + 1) / 4 then by
          have heq := eq_of_div4_mod4 hd hm
          simp only [heq, ↓reduceIte]
        else by
          have hne := ne_of_div4_ne hd
          simp only [hd, hne, ↓reduceIte]
      else by
        have hne := ne_of_mod4_ne hm
        simp only [hm, hne, ↓reduceIte, find?_node_eq, hk0]

@[simp] theorem find?_insert (t : NatMap α) (k k' : Nat) (v : α) :
    (t.insert k v).find? k' = if k' = k then some v else t.find? k' :=
  find?_insertAux v k t k k' (Nat.le_refl k)

private theorem insertNewAux_empty_succ (v : α) (fuel k : Nat) :
    insertNewAux v (fuel + 1) .empty (k + 1) =
      match insertNewAux v fuel .empty ((k + 1) / 4) with
      | some c' =>
        let q := setChild (.empty : NatMap α) .empty .empty .empty ((k + 1) % 4) c'
        some (NatMap.node none q.1 q.2.1 q.2.2.1 q.2.2.2)
      | none => none := by
  change (match (k + 1) % 4 with
    | 0 => match insertNewAux v fuel .empty ((k + 1) / 4) with
      | some c' => some (NatMap.node none c' .empty .empty .empty) | none => none
    | 1 => match insertNewAux v fuel .empty ((k + 1) / 4) with
      | some c' => some (NatMap.node none .empty c' .empty .empty) | none => none
    | 2 => match insertNewAux v fuel .empty ((k + 1) / 4) with
      | some c' => some (NatMap.node none .empty .empty c' .empty) | none => none
    | _ => match insertNewAux v fuel .empty ((k + 1) / 4) with
      | some c' => some (NatMap.node none .empty .empty .empty c') | none => none) = _
  cases (k + 1) % 4 with
  | zero => rfl
  | succ r1 => cases r1 with | zero => rfl | succ r2 => cases r2 <;> rfl

private theorem insertNewAux_node_succ (v : α) (fuel : Nat) (h : Option α) (c0 c1 c2 c3 : NatMap α) (k : Nat) :
    insertNewAux v (fuel + 1) (.node h c0 c1 c2 c3) (k + 1) =
      match insertNewAux v fuel (childOf c0 c1 c2 c3 ((k + 1) % 4)) ((k + 1) / 4) with
      | some c' =>
        let q := setChild c0 c1 c2 c3 ((k + 1) % 4) c'
        some (NatMap.node h q.1 q.2.1 q.2.2.1 q.2.2.2)
      | none => none := by
  have hstep : insertNewAux v (fuel + 1) (.node h c0 c1 c2 c3) (k + 1) =
      match (k + 1) % 4 with
      | 0 => match insertNewAux v fuel c0 ((k + 1) / 4) with
        | some c' => some (NatMap.node h c' c1 c2 c3) | none => none
      | 1 => match insertNewAux v fuel c1 ((k + 1) / 4) with
        | some c' => some (NatMap.node h c0 c' c2 c3) | none => none
      | 2 => match insertNewAux v fuel c2 ((k + 1) / 4) with
        | some c' => some (NatMap.node h c0 c1 c' c3) | none => none
      | _ => match insertNewAux v fuel c3 ((k + 1) / 4) with
        | some c' => some (NatMap.node h c0 c1 c2 c') | none => none := by
    cases h <;> rfl
  rw [hstep]
  cases (k + 1) % 4 with
  | zero => rfl
  | succ r1 => cases r1 with | zero => rfl | succ r2 => cases r2 <;> rfl

theorem insertNewAux_spec (v : α) :
    ∀ (fuel : Nat) (t : NatMap α) (k : Nat), k ≤ fuel →
      insertNewAux v fuel t k = if (t.find? k).isNone then some (insertAux v fuel t k) else none
  | fuel, .empty, 0, _ => by cases fuel <;> rfl
  | fuel, .node none c0 c1 c2 c3, 0, _ => by cases fuel <;> rfl
  | fuel, .node (some _) c0 c1 c2 c3, 0, _ => by cases fuel <;> rfl
  | 0, _, k + 1, hk => absurd hk (Nat.not_succ_le_zero k)
  | fuel + 1, .empty, k + 1, hk => by
    have hf := div4_lt_of_succ_le hk
    have ih := insertNewAux_spec v fuel .empty ((k + 1) / 4) hf
    simp only [find?_empty, Option.isNone_none, ↓reduceIte] at ih ⊢
    rw [insertNewAux_empty_succ, ih, insertAux_empty_succ]
  | fuel + 1, .node h c0 c1 c2 c3, k + 1, hk => by
    have hf := div4_lt_of_succ_le hk
    rw [insertNewAux_node_succ, find?_node_eq, insertAux_node_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have ih := insertNewAux_spec v fuel (childOf c0 c1 c2 c3 ((k + 1) % 4)) ((k + 1) / 4) hf
    rw [ih]
    cases (childOf c0 c1 c2 c3 ((k + 1) % 4)).find? ((k + 1) / 4) <;> simp

/-- `insertNew` succeeds with `some (t.insert k v)` iff `k` is absent from `t`. -/
theorem insertNew_spec (t : NatMap α) (k : Nat) (v : α) :
    t.insertNew k v = if (t.find? k).isNone then some (t.insert k v) else none :=
  insertNewAux_spec v k t k (Nat.le_refl k)

/-- Left-biased merge of two maps: entries of `a` take precedence over entries of `b`. -/
def merge : NatMap α → NatMap α → NatMap α
  | .empty, b => b
  | a, .empty => a
  | .node ha a0 a1 a2 a3, .node hb b0 b1 b2 b3 =>
    .node (match ha with | some _ => ha | none => hb)
      (merge a0 b0) (merge a1 b1) (merge a2 b2) (merge a3 b3)

/-- Pairwise left-biased merge of adjacent maps in a list. -/
def mergePairs : List (NatMap α) → List (NatMap α)
  | [] => []
  | [m] => [m]
  | a :: b :: rest => a.merge b :: mergePairs rest

/-- Balanced-tree merge of a list of maps with bounded pass fuel; falls back to a linear fold
    if fuel is exhausted. -/
def mergeAllAux : Nat → List (NatMap α) → NatMap α
  | _, [] => .empty
  | _, [m] => m
  | 0, a :: b :: rest => (a :: b :: rest).foldr merge .empty
  | fuel + 1, a :: b :: rest => mergeAllAux fuel (mergePairs (a :: b :: rest))

/-- Left-biased merge of a list of maps in a balanced binary tree (`O(log N)` WHNF reduction
    depth in the kernel). -/
def mergeAll (ms : List (NatMap α)) : NatMap α := mergeAllAux 20 ms

/-- Merge two maps, combining colliding entries with `f`. -/
def mergeWith (f : α → α → α) : NatMap α → NatMap α → NatMap α
  | .empty, b => b
  | a, .empty => a
  | .node ha a0 a1 a2 a3, .node hb b0 b1 b2 b3 =>
    let h := match ha, hb with
      | some va, some vb => some (f va vb)
      | some va, none => some va
      | none, hb => hb
    .node h (mergeWith f a0 b0) (mergeWith f a1 b1) (mergeWith f a2 b2) (mergeWith f a3 b3)

/-- Pairwise merge of adjacent maps in a list, combining colliding entries with `f`. -/
def mergePairsWith (f : α → α → α) : List (NatMap α) → List (NatMap α)
  | [] => []
  | [m] => [m]
  | a :: b :: rest => mergeWith f a b :: mergePairsWith f rest

/-- Balanced-tree merge of a list of maps with collision combiner `f` and bounded pass fuel. -/
def mergeAllWithAux (f : α → α → α) : Nat → List (NatMap α) → NatMap α
  | _, [] => .empty
  | _, [m] => m
  | 0, a :: b :: rest => (a :: b :: rest).foldr (mergeWith f) .empty
  | fuel + 1, a :: b :: rest => mergeAllWithAux f fuel (mergePairsWith f (a :: b :: rest))

/-- Balanced-tree merge of a list of maps, combining colliding entries with `f` (`O(log N)`
    WHNF reduction depth in the kernel). -/
def mergeAllWith (f : α → α → α) (ms : List (NatMap α)) : NatMap α := mergeAllWithAux f 20 ms

theorem find?_merge : ∀ (a b : NatMap α) (k : Nat),
    (a.merge b).find? k = (a.find? k).or (b.find? k)
  | .empty, _, _ => rfl
  | .node h c0 c1 c2 c3, .empty, k => by
    change (NatMap.node h c0 c1 c2 c3).find? k = ((NatMap.node h c0 c1 c2 c3).find? k).or none
    cases (NatMap.node h c0 c1 c2 c3).find? k <;> rfl
  | .node ha a0 a1 a2 a3, .node hb b0 b1 b2 b3, k => by
    simp only [merge, find?_node_eq]
    exact if hk0 : k = 0 then by
      simp only [hk0, ↓reduceIte]
      cases ha <;> rfl
    else by
      simp only [hk0, ↓reduceIte]
      cases k % 4 with
      | zero => exact find?_merge a0 b0 (k / 4)
      | succ r1 =>
        cases r1 with
        | zero => exact find?_merge a1 b1 (k / 4)
        | succ r2 =>
          cases r2 with
          | zero => exact find?_merge a2 b2 (k / 4)
          | succ _ => exact find?_merge a3 b3 (k / 4)

private theorem findSome?_mergePairs (ms : List (NatMap α)) (k : Nat) :
    (mergePairs ms).findSome? (·.find? k) = ms.findSome? (·.find? k) := by
  match ms with
  | [] => rfl
  | [m] => rfl
  | a :: b :: rest =>
    simp only [mergePairs, List.findSome?_cons, find?_merge]
    cases ha : a.find? k with
    | some v => rfl
    | none =>
      cases hb : b.find? k with
      | some v => rfl
      | none => exact findSome?_mergePairs rest k

private theorem find?_foldr_merge (ms : List (NatMap α)) (k : Nat) :
    (ms.foldr merge .empty).find? k = ms.findSome? (·.find? k) := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.foldr_cons, List.findSome?_cons, find?_merge, ih]
    cases m.find? k <;> rfl

private theorem find?_mergeAllAux : ∀ (fuel : Nat) (ms : List (NatMap α)) (k : Nat),
    (mergeAllAux fuel ms).find? k = ms.findSome? (·.find? k)
  | fuel, [], _ => by cases fuel <;> rfl
  | fuel, [m], k => by
    cases fuel <;> (simp only [mergeAllAux, List.findSome?_cons, List.findSome?_nil]; cases m.find? k <;> rfl)
  | 0, a :: b :: rest, k => find?_foldr_merge (a :: b :: rest) k
  | fuel + 1, a :: b :: rest, k => by
    simp only [mergeAllAux]
    rw [find?_mergeAllAux fuel (mergePairs (a :: b :: rest)) k]
    exact findSome?_mergePairs (a :: b :: rest) k

theorem find?_mergeAll (ms : List (NatMap α)) (k : Nat) :
    (mergeAll ms).find? k = ms.findSome? (·.find? k) :=
  find?_mergeAllAux 20 ms k

theorem find?_mergeWith (f : α → α → α) : ∀ (a b : NatMap α) (k : Nat),
    (mergeWith f a b).find? k =
      match a.find? k, b.find? k with
      | some va, some vb => some (f va vb)
      | some va, none => some va
      | none, ob => ob
  | .empty, b, k => rfl
  | .node h c0 c1 c2 c3, .empty, k => by
    change (NatMap.node h c0 c1 c2 c3).find? k =
      match (NatMap.node h c0 c1 c2 c3).find? k, none with
      | some va, some vb => some (f va vb)
      | some va, none => some va
      | none, ob => ob
    cases (NatMap.node h c0 c1 c2 c3).find? k <;> rfl
  | .node ha a0 a1 a2 a3, .node hb b0 b1 b2 b3, k => by
    simp only [mergeWith, find?_node_eq]
    exact if hk0 : k = 0 then by
      simp only [hk0, ↓reduceIte]
    else by
      simp only [hk0, ↓reduceIte]
      cases k % 4 with
      | zero => exact find?_mergeWith f a0 b0 (k / 4)
      | succ r1 =>
        cases r1 with
        | zero => exact find?_mergeWith f a1 b1 (k / 4)
        | succ r2 =>
          cases r2 with
          | zero => exact find?_mergeWith f a2 b2 (k / 4)
          | succ _ => exact find?_mergeWith f a3 b3 (k / 4)

private theorem pred_mergeWith (f : α → α → α) (P : Option α → Bool)
    (hnone : P none = false)
    (hcomb : ∀ a b, P (some (f a b)) = (P (some a) || P (some b)))
    (a b : NatMap α) (k : Nat) :
    P ((mergeWith f a b).find? k) = (P (a.find? k) || P (b.find? k)) := by
  rw [find?_mergeWith]
  cases ha : a.find? k with
  | none => rw [hnone, Bool.false_or]
  | some va =>
    cases hb : b.find? k with
    | none => rw [hnone, Bool.or_false]
    | some vb => exact hcomb va vb

private theorem any_mergePairsWith (f : α → α → α) (P : Option α → Bool)
    (hnone : P none = false)
    (hcomb : ∀ a b, P (some (f a b)) = (P (some a) || P (some b)))
    (ms : List (NatMap α)) (k : Nat) :
    (mergePairsWith f ms).any (fun m => P (m.find? k)) = ms.any (fun m => P (m.find? k)) := by
  match ms with
  | [] => rfl
  | [m] => rfl
  | a :: b :: rest =>
    simp only [mergePairsWith, List.any_cons, pred_mergeWith f P hnone hcomb,
      any_mergePairsWith f P hnone hcomb rest k, Bool.or_assoc]

private theorem pred_foldr_mergeWith (f : α → α → α) (P : Option α → Bool)
    (hnone : P none = false)
    (hcomb : ∀ a b, P (some (f a b)) = (P (some a) || P (some b)))
    (ms : List (NatMap α)) (k : Nat) :
    P ((ms.foldr (mergeWith f) .empty).find? k) = ms.any (fun m => P (m.find? k)) := by
  induction ms with
  | nil => exact hnone
  | cons m rest ih =>
    simp only [List.foldr_cons, List.any_cons, pred_mergeWith f P hnone hcomb, ih]

private theorem any_find?_mergeAllWithAux (f : α → α → α) (P : Option α → Bool)
    (hnone : P none = false)
    (hcomb : ∀ a b, P (some (f a b)) = (P (some a) || P (some b))) :
    ∀ (fuel : Nat) (ms : List (NatMap α)) (k : Nat),
      P ((mergeAllWithAux f fuel ms).find? k) = ms.any (fun m => P (m.find? k))
  | fuel, [], _ => by cases fuel <;> exact hnone
  | fuel, [m], k => by cases fuel <;> simp only [mergeAllWithAux, List.any_cons, List.any_nil, Bool.or_false]
  | 0, a :: b :: rest, k => pred_foldr_mergeWith f P hnone hcomb (a :: b :: rest) k
  | fuel + 1, a :: b :: rest, k => by
    simp only [mergeAllWithAux]
    rw [any_find?_mergeAllWithAux f P hnone hcomb fuel (mergePairsWith f (a :: b :: rest)) k]
    exact any_mergePairsWith f P hnone hcomb (a :: b :: rest) k

theorem any_find?_mergeAllWith (f : α → α → α) (P : Option α → Bool)
    (hnone : P none = false)
    (hcomb : ∀ a b, P (some (f a b)) = (P (some a) || P (some b)))
    (ms : List (NatMap α)) (k : Nat) :
    P ((mergeAllWith f ms).find? k) = ms.any (fun m => P (m.find? k)) :=
  any_find?_mergeAllWithAux f P hnone hcomb 20 ms k

/-- Insert up to `rem` leading entries of `l` into a map (first occurrence wins), returning
    the map and the remaining suffix. -/
def ofListChunk : Nat → List (Nat × α) → NatMap α × List (Nat × α)
  | _, [] => (.empty, [])
  | 0, l => (.empty, l)
  | rem + 1, e :: rest =>
    let (m, tl) := ofListChunk rem rest
    (m.insert e.1 e.2, tl)

/-- Split `l` into maps of at most 512 entries each; after `fuel` chunks, folds the tail into
    one final map. -/
def ofListChunks : Nat → List (Nat × α) → List (NatMap α)
  | _, [] => []
  | 0, l => [l.foldr (fun e m => m.insert e.1 e.2) .empty]
  | fuel + 1, l =>
    let (m, tl) := ofListChunk 512 l
    m :: ofListChunks fuel tl

/-- The map of a list of entries: a key's entry is its first in the list. -/
def ofList (l : List (Nat × α)) : NatMap α := mergeAll (ofListChunks 1024 l)

@[simp] theorem ofList_nil : ofList ([] : List (Nat × α)) = .empty := rfl

private theorem find?_foldr_ofList (l : List (Nat × α)) (k : Nat) :
    (l.foldr (fun e (m : NatMap α) => m.insert e.1 e.2) .empty).find? k = l.lookup k := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.foldr_cons]
    rw [find?_insert, ih]
    cases h : (k == e.1) with
    | true =>
      have heq : k = e.1 := Nat.eq_of_beq_eq_true h
      simp only [List.lookup, h, ite_eq_left heq]
    | false =>
      have hne : k ≠ e.1 := fun he => by subst he; exact Bool.false_ne_true (h.symm.trans (Nat.beq_refl _))
      simp only [List.lookup, h, hne, ↓reduceIte]

private theorem find?_ofListChunk : ∀ (rem : Nat) (l : List (Nat × α)) (k : Nat),
    ((ofListChunk rem l).1.find? k).or ((ofListChunk rem l).2.lookup k) = l.lookup k
  | rem, [], _ => by cases rem <;> rfl
  | 0, e :: rest, _ => rfl
  | rem + 1, e :: rest, k => by
    simp only [ofListChunk]
    rw [find?_insert]
    cases h : (k == e.1) with
    | true =>
      have heq : k = e.1 := Nat.eq_of_beq_eq_true h
      simp only [List.lookup, h, ite_eq_left heq]
      rfl
    | false =>
      have hne : k ≠ e.1 := fun he => by subst he; exact Bool.false_ne_true (h.symm.trans (Nat.beq_refl _))
      simp only [List.lookup, h, hne, ↓reduceIte]
      exact find?_ofListChunk rem rest k

private theorem findSome?_ofListChunks : ∀ (fuel : Nat) (l : List (Nat × α)) (k : Nat),
    (ofListChunks fuel l).findSome? (·.find? k) = l.lookup k
  | fuel, [], _ => by cases fuel <;> rfl
  | 0, e :: rest, k => by
    simp only [ofListChunks, List.findSome?_cons, List.findSome?_nil]
    rw [find?_foldr_ofList]
    cases (e :: rest).lookup k <;> rfl
  | fuel + 1, e :: rest, k => by
    simp only [ofListChunks, List.findSome?_cons]
    rw [findSome?_ofListChunks fuel (ofListChunk 512 (e :: rest)).2 k]
    have h := find?_ofListChunk 512 (e :: rest) k
    cases hm : (ofListChunk 512 (e :: rest)).1.find? k with
    | some v => rw [hm] at h; exact h
    | none => rw [hm] at h; exact h

theorem find?_ofList (l : List (Nat × α)) (k : Nat) : (ofList l).find? k = l.lookup k := by
  rw [ofList, find?_mergeAll]
  exact findSome?_ofListChunks 1024 l k

/-- Insert up to `rem` leading elements of `l` into a map keyed by `key` (first occurrence
    wins), returning the map and the remaining suffix. -/
def ofListByChunk (key : α → Nat) : Nat → List α → NatMap α × List α
  | _, [] => (.empty, [])
  | 0, l => (.empty, l)
  | rem + 1, a :: rest =>
    let (m, tl) := ofListByChunk key rem rest
    (m.insert (key a) a, tl)

/-- Split `l` into maps of at most 512 elements each keyed by `key`; after `fuel` chunks, folds
    the tail into one final map. -/
def ofListByChunks (key : α → Nat) : Nat → List α → List (NatMap α)
  | _, [] => []
  | 0, l => [l.foldr (fun a m => m.insert (key a) a) .empty]
  | fuel + 1, l =>
    let (m, tl) := ofListByChunk key 512 l
    m :: ofListByChunks key fuel tl

/-- The map of a list keyed by a function of its elements: an element is the first of its
    key. -/
def ofListBy (key : α → Nat) (l : List α) : NatMap α := mergeAll (ofListByChunks key 1024 l)

@[simp] theorem ofListBy_nil (key : α → Nat) : ofListBy key ([] : List α) = .empty := rfl

private theorem find?_foldr_ofListBy (key : α → Nat) (l : List α) (k : Nat) :
    (l.foldr (fun a (m : NatMap α) => m.insert (key a) a) .empty).find? k = l.find? (key · == k) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [find?_insert, ih]
    cases h : (key a == k) with
    | true =>
      have heq : k = key a := (Nat.eq_of_beq_eq_true h).symm
      simp only [List.find?, h, ite_eq_left heq]
    | false =>
      have hne : k ≠ key a := fun he => by subst he; exact Bool.false_ne_true (h.symm.trans (Nat.beq_refl _))
      simp only [List.find?, h, hne, ↓reduceIte]

private theorem find?_ofListByChunk (key : α → Nat) : ∀ (rem : Nat) (l : List α) (k : Nat),
    ((ofListByChunk key rem l).1.find? k).or ((ofListByChunk key rem l).2.find? (key · == k)) =
      l.find? (key · == k)
  | rem, [], _ => by cases rem <;> rfl
  | 0, a :: rest, _ => rfl
  | rem + 1, a :: rest, k => by
    simp only [ofListByChunk]
    rw [find?_insert]
    cases h : (key a == k) with
    | true =>
      have heq : k = key a := (Nat.eq_of_beq_eq_true h).symm
      simp only [List.find?, h, ite_eq_left heq]
      rfl
    | false =>
      have hne : k ≠ key a := fun he => by subst he; exact Bool.false_ne_true (h.symm.trans (Nat.beq_refl _))
      simp only [List.find?, h, hne, ↓reduceIte]
      exact find?_ofListByChunk key rem rest k

private theorem findSome?_ofListByChunks (key : α → Nat) : ∀ (fuel : Nat) (l : List α) (k : Nat),
    (ofListByChunks key fuel l).findSome? (·.find? k) = l.find? (key · == k)
  | fuel, [], _ => by cases fuel <;> rfl
  | 0, a :: rest, k => by
    simp only [ofListByChunks, List.findSome?_cons, List.findSome?_nil]
    rw [find?_foldr_ofListBy]
    cases (a :: rest).find? (key · == k) <;> rfl
  | fuel + 1, a :: rest, k => by
    simp only [ofListByChunks, List.findSome?_cons]
    rw [findSome?_ofListByChunks key fuel (ofListByChunk key 512 (a :: rest)).2 k]
    have h := find?_ofListByChunk key 512 (a :: rest) k
    cases hm : (ofListByChunk key 512 (a :: rest)).1.find? k with
    | some v => rw [hm] at h; exact h
    | none => rw [hm] at h; exact h

theorem find?_ofListBy (key : α → Nat) (l : List α) (k : Nat) :
    (ofListBy key l).find? k = l.find? (key · == k) := by
  rw [ofListBy, find?_mergeAll]
  exact findSome?_ofListByChunks key 1024 l k

end NatMap

end Fe.Sonatina.Steps
