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
  | node (here : Option α) (zero one : NatMap α)
  deriving Inhabited

namespace NatMap

variable {α : Type}

def find? : NatMap α → Nat → Option α
  | .empty, _ => none
  | .node h z o, k =>
    match k with
    | 0 => h
    | _ =>
      match Nat.mod k 2 with
      | 0 => z.find? (Nat.div k 2)
      | _ => o.find? (Nat.div k 2)

/-- Insert at key `k`, with fuel at least `k`. -/
def insertAux (v : α) : Nat → NatMap α → Nat → NatMap α
  | _, .empty, 0 => .node (some v) .empty .empty
  | _, .node _ z o, 0 => .node (some v) z o
  | 0, t, _ + 1 => t
  | fuel + 1, .empty, k@(_ + 1) =>
    match Nat.mod k 2 with
    | 0 => .node none (insertAux v fuel .empty (Nat.div k 2)) .empty
    | _ => .node none .empty (insertAux v fuel .empty (Nat.div k 2))
  | fuel + 1, .node h z o, k@(_ + 1) =>
    match Nat.mod k 2 with
    | 0 => .node h (insertAux v fuel z (Nat.div k 2)) o
    | _ => .node h z (insertAux v fuel o (Nat.div k 2))

def insert (t : NatMap α) (k : Nat) (v : α) : NatMap α := insertAux v k t k

/-- Insert `v` at key `k` with fuel, returning `none` if `k` is already mapped. -/
def insertNewAux (v : α) : Nat → NatMap α → Nat → Option (NatMap α)
  | _, .empty, 0 => some (.node (some v) .empty .empty)
  | _, .node none z o, 0 => some (.node (some v) z o)
  | _, .node (some _) _ _, 0 => none
  | 0, _, _ + 1 => none
  | fuel + 1, .empty, k@(_ + 1) =>
    match Nat.mod k 2 with
    | 0 => match insertNewAux v fuel .empty (Nat.div k 2) with
      | some z' => some (.node none z' .empty)
      | none => none
    | _ => match insertNewAux v fuel .empty (Nat.div k 2) with
      | some o' => some (.node none .empty o')
      | none => none
  | fuel + 1, .node h z o, k@(_ + 1) =>
    match Nat.mod k 2 with
    | 0 => match insertNewAux v fuel z (Nat.div k 2) with
      | some z' => some (.node h z' o)
      | none => none
    | _ => match insertNewAux v fuel o (Nat.div k 2) with
      | some o' => some (.node h z o')
      | none => none

/-- Insert `v` at key `k` if absent, returning `none` if `k` is already mapped (`insertNew_spec`). -/
def insertNew (t : NatMap α) (k : Nat) (v : α) : Option (NatMap α) := insertNewAux v k t k

@[simp] theorem find?_empty (k : Nat) : (empty : NatMap α).find? k = none := rfl

private theorem div_lt_of_succ_le {k fuel : Nat} (hk : k + 1 ≤ fuel + 1) : (k + 1) / 2 ≤ fuel := by
  have h1 : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
  exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h1 hk)

private theorem eq_of_div_mod {a b : Nat} (hd : a / 2 = b / 2) (hm : a % 2 = b % 2) : a = b := by
  have ha := Nat.div_add_mod a 2
  have hb := Nat.div_add_mod b 2
  rw [hd, hm] at ha
  exact ha.symm.trans hb

private theorem ne_of_mod_ne {a b : Nat} (h : a % 2 ≠ b % 2) : a ≠ b := fun he => h (he ▸ rfl)
private theorem ne_of_div_ne {a b : Nat} (h : a / 2 ≠ b / 2) : a ≠ b := fun he => h (he ▸ rfl)

private theorem mod_two_eq_one {a : Nat} (h : a % 2 ≠ 0) : a % 2 = 1 := by
  cases hm : a % 2 with
  | zero => exact absurd hm h
  | succ n =>
    cases n with
    | zero => rfl
    | succ m =>
      have hlt : a % 2 < 2 := Nat.mod_lt a (by decide)
      rw [hm] at hlt
      exact absurd hlt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))))

private theorem find?_node_eq (h : Option α) (z o : NatMap α) (k : Nat) :
    (NatMap.node h z o).find? k =
      if k = 0 then h else if k % 2 = 0 then z.find? (k / 2) else o.find? (k / 2) := by
  cases k with
  | zero => rfl
  | succ n =>
    simp only [find?, Nat.succ_ne_zero, ↓reduceIte]
    change (match (n + 1) % 2 with | 0 => z.find? ((n + 1) / 2) | _ => o.find? ((n + 1) / 2)) = _
    exact if hm : (n + 1) % 2 = 0 then by
      rw [hm]; simp only [↓reduceIte]
    else by
      rw [mod_two_eq_one hm]; simp only [Nat.one_ne_zero, ↓reduceIte]

private theorem insertAux_empty_succ (v : α) (fuel k : Nat) :
    insertAux v (fuel + 1) .empty (k + 1) =
      if (k + 1) % 2 = 0 then NatMap.node none (insertAux v fuel .empty ((k + 1) / 2)) .empty
      else NatMap.node none .empty (insertAux v fuel .empty ((k + 1) / 2)) := by
  change (match (k + 1) % 2 with
    | 0 => NatMap.node none (insertAux v fuel .empty ((k + 1) / 2)) .empty
    | _ => NatMap.node none .empty (insertAux v fuel .empty ((k + 1) / 2))) = _
  exact if hm : (k + 1) % 2 = 0 then by
    rw [hm]; simp only [↓reduceIte]
  else by
    rw [mod_two_eq_one hm]; simp only [Nat.one_ne_zero, ↓reduceIte]

private theorem insertAux_node_succ (v : α) (fuel : Nat) (h : Option α) (z o : NatMap α) (k : Nat) :
    insertAux v (fuel + 1) (.node h z o) (k + 1) =
      if (k + 1) % 2 = 0 then NatMap.node h (insertAux v fuel z ((k + 1) / 2)) o
      else NatMap.node h z (insertAux v fuel o ((k + 1) / 2)) := by
  change (match (k + 1) % 2 with
    | 0 => NatMap.node h (insertAux v fuel z ((k + 1) / 2)) o
    | _ => NatMap.node h z (insertAux v fuel o ((k + 1) / 2))) = _
  exact if hm : (k + 1) % 2 = 0 then by
    rw [hm]; simp only [↓reduceIte]
  else by
    rw [mod_two_eq_one hm]; simp only [Nat.one_ne_zero, ↓reduceIte]

theorem find?_insertAux (v : α) :
    ∀ (fuel : Nat) (t : NatMap α) (k k' : Nat), k ≤ fuel →
      (insertAux v fuel t k).find? k' = if k' = k then some v else t.find? k'
  | fuel, .empty, 0, k', _ => by
    cases fuel <;> simp only [insertAux, find?_node_eq, find?_empty] <;>
      exact if h0 : k' = 0 then by simp only [h0, ↓reduceIte] else by simp only [h0, ↓reduceIte, ite_self]
  | fuel, .node h z o, 0, k', _ => by
    cases fuel <;> simp only [insertAux, find?_node_eq] <;>
      exact if h0 : k' = 0 then by simp only [h0, ↓reduceIte] else by simp only [h0, ↓reduceIte]
  | 0, t, k + 1, k', hk => absurd hk (Nat.not_succ_le_zero k)
  | fuel + 1, .empty, k + 1, k', hk => by
    have hf := div_lt_of_succ_le hk
    have IH := fun t k' => find?_insertAux v fuel t ((k + 1) / 2) k' hf
    rw [insertAux_empty_succ]
    exact if hmod : (k + 1) % 2 = 0 then by
      simp only [hmod, ↓reduceIte, find?_node_eq, find?_empty, IH]
      exact if hk0 : k' = 0 then by
        subst hk0; simp only [↓reduceIte, Nat.zero_ne_add_one]
      else by
        simp only [hk0, ↓reduceIte]
        exact if hm' : k' % 2 = 0 then by
          simp only [hm', ↓reduceIte]
          exact if hdiv : k' / 2 = (k + 1) / 2 then by
            have heq := eq_of_div_mod hdiv (hm'.trans hmod.symm)
            simp only [heq, ↓reduceIte]
          else by
            have hne := ne_of_div_ne hdiv
            simp only [hdiv, hne, ↓reduceIte]
        else by
          have hne := ne_of_mod_ne (fun he => hm' (he.trans hmod))
          simp only [hm', hne, ↓reduceIte]
    else by
      simp only [hmod, ↓reduceIte, find?_node_eq, find?_empty, IH]
      exact if hk0 : k' = 0 then by
        subst hk0; simp only [↓reduceIte, Nat.zero_ne_add_one]
      else by
        simp only [hk0, ↓reduceIte]
        exact if hm' : k' % 2 = 0 then by
          have hne := ne_of_mod_ne (fun he => hmod (he.symm.trans hm'))
          simp only [hm', hne, ↓reduceIte]
        else by
          simp only [hm', ↓reduceIte]
          exact if hdiv : k' / 2 = (k + 1) / 2 then by
            have heq := eq_of_div_mod hdiv ((mod_two_eq_one hm').trans (mod_two_eq_one hmod).symm)
            simp only [heq, ↓reduceIte]
          else by
            have hne := ne_of_div_ne hdiv
            simp only [hdiv, hne, ↓reduceIte]
  | fuel + 1, .node h z o, k + 1, k', hk => by
    have hf := div_lt_of_succ_le hk
    have IH := fun t k' => find?_insertAux v fuel t ((k + 1) / 2) k' hf
    rw [insertAux_node_succ]
    exact if hmod : (k + 1) % 2 = 0 then by
      simp only [hmod, ↓reduceIte, find?_node_eq, IH]
      exact if hk0 : k' = 0 then by
        subst hk0; simp only [↓reduceIte, Nat.zero_ne_add_one]
      else by
        simp only [hk0, ↓reduceIte]
        exact if hm' : k' % 2 = 0 then by
          simp only [hm', ↓reduceIte]
          exact if hdiv : k' / 2 = (k + 1) / 2 then by
            have heq := eq_of_div_mod hdiv (hm'.trans hmod.symm)
            simp only [heq, ↓reduceIte]
          else by
            have hne := ne_of_div_ne hdiv
            simp only [hdiv, hne, ↓reduceIte]
        else by
          have hne := ne_of_mod_ne (fun he => hm' (he.trans hmod))
          simp only [hm', hne, ↓reduceIte]
    else by
      simp only [hmod, ↓reduceIte, find?_node_eq, IH]
      exact if hk0 : k' = 0 then by
        subst hk0; simp only [↓reduceIte, Nat.zero_ne_add_one]
      else by
        simp only [hk0, ↓reduceIte]
        exact if hm' : k' % 2 = 0 then by
          have hne := ne_of_mod_ne (fun he => hmod (he.symm.trans hm'))
          simp only [hm', hne, ↓reduceIte]
        else by
          simp only [hm', ↓reduceIte]
          exact if hdiv : k' / 2 = (k + 1) / 2 then by
            have heq := eq_of_div_mod hdiv ((mod_two_eq_one hm').trans (mod_two_eq_one hmod).symm)
            simp only [heq, ↓reduceIte]
          else by
            have hne := ne_of_div_ne hdiv
            simp only [hdiv, hne, ↓reduceIte]

@[simp] theorem find?_insert (t : NatMap α) (k k' : Nat) (v : α) :
    (t.insert k v).find? k' = if k' = k then some v else t.find? k' :=
  find?_insertAux v k t k k' (Nat.le_refl k)

theorem insertNewAux_spec (v : α) :
    ∀ (fuel : Nat) (t : NatMap α) (k : Nat), k ≤ fuel →
      insertNewAux v fuel t k = if (t.find? k).isNone then some (insertAux v fuel t k) else none
  | fuel, .empty, 0, _ => by cases fuel <;> rfl
  | fuel, .node none z o, 0, _ => by cases fuel <;> rfl
  | fuel, .node (some _) z o, 0, _ => by cases fuel <;> rfl
  | 0, _, k + 1, hk => absurd hk (Nat.not_succ_le_zero k)
  | fuel + 1, .empty, k + 1, hk => by
    have hf := div_lt_of_succ_le hk
    have ih := insertNewAux_spec v fuel .empty ((k + 1) / 2) hf
    simp only [find?_empty, Option.isNone_none, ↓reduceIte] at ih ⊢
    change (match (k + 1) % 2 with
      | 0 => match insertNewAux v fuel .empty ((k + 1) / 2) with
        | some z' => some (NatMap.node none z' .empty)
        | none => none
      | _ => match insertNewAux v fuel .empty ((k + 1) / 2) with
        | some o' => some (NatMap.node none .empty o')
        | none => none) = _
    rw [insertAux_empty_succ]
    exact if hm : (k + 1) % 2 = 0 then by
      rw [hm, ih]; simp only [↓reduceIte]
    else by
      rw [mod_two_eq_one hm, ih]; simp only [Nat.one_ne_zero, ↓reduceIte]
  | fuel + 1, .node h z o, k + 1, hk => by
    have hf := div_lt_of_succ_le hk
    have hstep : insertNewAux v (fuel + 1) (.node h z o) (k + 1) =
        match (k + 1) % 2 with
        | 0 => match insertNewAux v fuel z ((k + 1) / 2) with
          | some z' => some (NatMap.node h z' o)
          | none => none
        | _ => match insertNewAux v fuel o ((k + 1) / 2) with
          | some o' => some (NatMap.node h z o')
          | none => none := by
      cases h <;> rfl
    rw [hstep, find?_node_eq, insertAux_node_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact if hm : (k + 1) % 2 = 0 then by
      rw [hm]
      have ih := insertNewAux_spec v fuel z ((k + 1) / 2) hf
      rw [ih]
      cases z.find? ((k + 1) / 2) <;> simp
    else by
      rw [mod_two_eq_one hm]
      have ih := insertNewAux_spec v fuel o ((k + 1) / 2) hf
      rw [ih]
      cases o.find? ((k + 1) / 2) <;> simp

/-- `insertNew` succeeds with `some (t.insert k v)` iff `k` is absent from `t`. -/
theorem insertNew_spec (t : NatMap α) (k : Nat) (v : α) :
    t.insertNew k v = if (t.find? k).isNone then some (t.insert k v) else none :=
  insertNewAux_spec v k t k (Nat.le_refl k)

/-- The map of a list of entries: a key's entry is its first in the list. -/
def ofList (l : List (Nat × α)) : NatMap α := l.foldr (fun e m => m.insert e.1 e.2) .empty

theorem find?_ofList (l : List (Nat × α)) (k : Nat) : (ofList l).find? k = l.lookup k := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [ofList, List.foldr_cons] at ih ⊢
    rw [find?_insert, ih]
    cases h : (k == e.1) with
    | true =>
      have heq : k = e.1 := Nat.eq_of_beq_eq_true h
      simp only [List.lookup, h, ite_eq_left heq]
    | false =>
      have hne : k ≠ e.1 := fun he => by subst he; exact Bool.false_ne_true (h.symm.trans (Nat.beq_refl _))
      simp only [List.lookup, h, hne, ↓reduceIte]

/-- The map of a list keyed by a function of its elements: an element is the first of its
    key. -/
def ofListBy (key : α → Nat) (l : List α) : NatMap α := l.foldr (fun a m => m.insert (key a) a) .empty

theorem find?_ofListBy (key : α → Nat) (l : List α) (k : Nat) :
    (ofListBy key l).find? k = l.find? (key · == k) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [ofListBy, List.foldr_cons] at ih ⊢
    rw [find?_insert, ih]
    cases h : (key a == k) with
    | true =>
      have heq : k = key a := (Nat.eq_of_beq_eq_true h).symm
      simp only [List.find?, h, ite_eq_left heq]
    | false =>
      have hne : k ≠ key a := fun he => by subst he; exact Bool.false_ne_true (h.symm.trans (Nat.beq_refl _))
      simp only [List.find?, h, hne, ↓reduceIte]

end NatMap

end Fe.Sonatina.Steps
