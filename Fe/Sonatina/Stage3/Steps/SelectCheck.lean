import Fe.Sonatina.Stage3.Steps.PipeData

/-!
# Section selection checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/Select.lean` so generated
`SelectCheck` leaf modules run without importing `Slice3f` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Select

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Early.Head

/-- The names a function calls: the callee of each `call` statement. -/
def callees (f : HFunc) : List String :=
  f.blocks.flatMap fun b => b.body.filterMap fun s =>
    match s.inst with
    | .base (.call c _) => some c
    | _ => none

/-- A section is a selection of the module `M` for the entry `ent`: its entry, its declarations and each of its functions
    (by name, `HModule.funcN`: `func?` with the names compared by size first, for the kernel). -/
def secCheck (M : HModule) (ent : String) (S : HSection) : Bool :=
  decide (S.entry = ent) && decide (Decls.ofModule S.module = Decls.ofModule M) &&
    S.module.funcs.all (fun f => decide (M.funcN f.name = some f))

/-- Both sections of `h` are selections of `M`, from the entries `ei` and `er`. -/
def check (M : HModule) (ei er : String) (h : H.Object) : Bool :=
  secCheck M ei h.init && secCheck M er h.runtime

/-- Pure module-level function inclusion check: every function of `M₂` appears identically by name
    in `M₁` (used for `dead_func_elim`, `inline` drops, and `U → M_0` selection in `slice3g`). -/
def funcsSubB (M₁ M₂ : HModule) : Bool :=
  M₂.funcs.all fun f => M₁.funcN f.name == some f

/-- Balanced binary tree for O(log n) pointer-identity lookup and O(log n) `rfl` recursion depth. -/
inductive FTree (α : Type) where
  | leaf
  | single (a : α)
  | node (l r : FTree α)

/-- Follow a root-to-leaf path of bits in an `FTree`. -/
def FTree.get? : FTree α → List Bool → Option α
  | .single a, [] => some a
  | .node l _, false :: bs => l.get? bs
  | .node _ r, true :: bs => r.get? bs
  | _, _ => none

/-- Pair adjacent trees one level up for bottom-up balanced `FTree` construction. -/
def FTree.pairUp : List (FTree α) → List (FTree α)
  | a :: b :: rest => .node a b :: pairUp rest
  | xs => xs

/-- Repeatedly pair trees up to `fuel` rounds (falling back to right-fold if `fuel = 0`). -/
def FTree.ofListAux : Nat → List (FTree α) → FTree α
  | _, [] => .leaf
  | _, [t] => t
  | 0, ts => ts.foldr .node .leaf
  | fuel + 1, ts => ofListAux fuel (pairUp ts)

/-- Build a balanced `FTree` preserving list order (`FTree.toList_ofList`). -/
def FTree.ofList (xs : List α) : FTree α := ofListAux 16 (xs.map .single)

/-- Map a function over every leaf of an `FTree`. -/
def FTree.mapTree (f : α → β) : FTree α → FTree β
  | .leaf => .leaf
  | .single a => .single (f a)
  | .node l r => .node (l.mapTree f) (r.mapTree f)

/-- Flatten an `FTree` into a list in left-to-right order. -/
def FTree.toList : FTree α → List α
  | .leaf => []
  | .single a => [a]
  | .node l r => l.toList ++ r.toList

private theorem FTree.mem_of_get? : ∀ {t : FTree α} {p : List Bool} {a : α},
    t.get? p = some a → a ∈ t.toList
  | .leaf, _, _, h => by cases h
  | .single b, [], a, h => by simp [get?, toList] at h ⊢; exact h.symm
  | .single _, _ :: _, _, h => by cases h
  | .node _ _, [], _, h => by cases h
  | .node l _, false :: bs, a, h => List.mem_append_left _ (mem_of_get? h)
  | .node _ r, true :: bs, a, h => List.mem_append_right _ (mem_of_get? h)

private theorem FTree.toList_mapTree (f : α → β) : ∀ (t : FTree α),
    (t.mapTree f).toList = t.toList.map f
  | .leaf => rfl
  | .single _ => rfl
  | .node l r => by simp [mapTree, toList, toList_mapTree f l, toList_mapTree f r]

private theorem FTree.flatMap_pairUp : ∀ (ts : List (FTree α)),
    (pairUp ts).flatMap FTree.toList = ts.flatMap FTree.toList
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [pairUp, List.flatMap_cons, toList, List.append_assoc, flatMap_pairUp rest]

private theorem FTree.toList_foldr : ∀ (ts : List (FTree α)),
    (ts.foldr FTree.node FTree.leaf).toList = ts.flatMap FTree.toList
  | [] => rfl
  | t :: ts => by simp only [List.foldr_cons, toList, List.flatMap_cons, toList_foldr ts]

private theorem FTree.toList_ofListAux : ∀ (fuel : Nat) (ts : List (FTree α)),
    (ofListAux fuel ts).toList = ts.flatMap FTree.toList
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, [t] => by simp [ofListAux]
  | _ + 1, [t] => by simp [ofListAux]
  | 0, t :: t' :: rest => toList_foldr (t :: t' :: rest)
  | fuel + 1, t :: t' :: rest => by
    simp only [ofListAux, toList_ofListAux fuel, flatMap_pairUp]

private theorem FTree.toList_ofList (xs : List α) : (FTree.ofList xs).toList = xs := by
  simp only [ofList, toList_ofListAux]
  induction xs with
  | nil => rfl
  | cons a as ih => simp [toList, ih]

/-- Three-way lexicographic byte comparison using pure `Nat.beq`/`Nat.blt` for kernel speed. -/
def bytesCmp : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    let na := a.toBitVec.toFin.val
    let nb := b.toBitVec.toFin.val
    if Nat.beq na nb then bytesCmp as bs
    else if Nat.blt na nb then .lt else .gt

private theorem bytesCmp_eq_iff : ∀ (xs ys : List UInt8), bytesCmp xs ys = .eq ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ :: _, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | a :: as, b :: bs => by
    simp only [bytesCmp, Nat.beq_eq, Nat.blt_eq]
    by_cases hab : a.toBitVec.toFin.val = b.toBitVec.toFin.val
    · have hu : a = b := by
        cases a with | ofBitVec av => cases b with | ofBitVec bv =>
        cases av with | ofFin af => cases bv with | ofFin bf =>
        cases af; cases bf; simp at hab; subst hab; rfl
      simp only [↓reduceIte, bytesCmp_eq_iff as bs, hu, List.cons.injEq, true_and]
    · have hne : a ≠ b := fun he => hab (congrArg (fun u => u.toBitVec.toFin.val) he)
      simp only [hab, ↓reduceIte, List.cons.injEq, hne, false_and, iff_false]
      split <;> decide

private theorem bytesCmp_lt_gt : ∀ (xs ys : List UInt8), bytesCmp xs ys = .lt ↔ bytesCmp ys xs = .gt
  | [], [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | [], _ :: _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ :: _, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | a :: as, b :: bs => by
    simp only [bytesCmp, Nat.beq_eq, Nat.blt_eq]
    by_cases hab : a.toBitVec.toFin.val = b.toBitVec.toFin.val
    · simp only [hab, ↓reduceIte, bytesCmp_lt_gt as bs]
    · have hba : b.toBitVec.toFin.val ≠ a.toBitVec.toFin.val := Ne.symm hab
      simp only [hab, hba, ↓reduceIte]
      by_cases hlt : a.toBitVec.toFin.val < b.toBitVec.toFin.val
      · have hnot : ¬(b.toBitVec.toFin.val < a.toBitVec.toFin.val) := by omega
        simp only [hlt, hnot, ↓reduceIte]
      · have hgt : b.toBitVec.toFin.val < a.toBitVec.toFin.val := by omega
        simp only [hlt, hgt, ↓reduceIte]; decide

private theorem bytesCmp_lt_trans : ∀ {xs ys zs : List UInt8},
    bytesCmp xs ys = .lt → bytesCmp ys zs = .lt → bytesCmp xs zs = .lt
  | [], [], _, h1, _ => nomatch h1
  | [], _ :: _, [], _, h2 => nomatch h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => nomatch h1
  | _ :: _, _ :: _, [], _, h2 => nomatch h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [bytesCmp, Nat.beq_eq, Nat.blt_eq] at h1 h2 ⊢
    by_cases hab : a.toBitVec.toFin.val = b.toBitVec.toFin.val
    · simp only [hab, ↓reduceIte] at h1 ⊢
      by_cases hbc : b.toBitVec.toFin.val = c.toBitVec.toFin.val
      · simp only [hbc, ↓reduceIte] at h2 ⊢
        exact bytesCmp_lt_trans h1 h2
      · simp only [hbc, ↓reduceIte] at h2 ⊢
        exact h2
    · simp only [hab, ↓reduceIte] at h1
      have hlt1 : a.toBitVec.toFin.val < b.toBitVec.toFin.val := by
        by_cases h : a.toBitVec.toFin.val < b.toBitVec.toFin.val
        · exact h
        · simp only [h, ↓reduceIte] at h1; cases h1
      have hle2 : b.toBitVec.toFin.val ≤ c.toBitVec.toFin.val := by
        by_cases hbc : b.toBitVec.toFin.val = c.toBitVec.toFin.val
        · omega
        · simp only [hbc, ↓reduceIte] at h2
          by_cases h : b.toBitVec.toFin.val < c.toBitVec.toFin.val
          · omega
          · simp only [h, ↓reduceIte] at h2; cases h2
      have hne : ¬(a.toBitVec.toFin.val = c.toBitVec.toFin.val) := by omega
      have hlt : a.toBitVec.toFin.val < c.toBitVec.toFin.val := by omega
      simp only [hne, hlt, ↓reduceIte]

/-- Binary search tree over reversed UTF-8 byte lists for O(n log n) distinct-name checking. -/
inductive BytesBST where
  | leaf
  | node (k : List UInt8) (l r : BytesBST)

/-- Insert a byte list into `BytesBST`, returning `none` if already present. -/
def BytesBST.insertNew : BytesBST → List UInt8 → Option BytesBST
  | .leaf, x => some (.node x .leaf .leaf)
  | .node k l r, x =>
    match bytesCmp x k with
    | .eq => none
    | .lt => match l.insertNew x with | some l' => some (.node k l' r) | none => none
    | .gt => match r.insertNew x with | some r' => some (.node k l r') | none => none

private def BytesBST.Mem (x : List UInt8) : BytesBST → Prop
  | .leaf => False
  | .node k l r => x = k ∨ l.Mem x ∨ r.Mem x

private inductive BytesBST.Wf : BytesBST → Prop
  | leaf : Wf .leaf
  | node {k l r} : l.Wf → r.Wf →
      (∀ y, l.Mem y → bytesCmp y k = .lt) →
      (∀ y, r.Mem y → bytesCmp k y = .lt) →
      Wf (.node k l r)

private theorem BytesBST.insertNew_spec : ∀ {t t' : BytesBST} {x : List UInt8},
    t.Wf → t.insertNew x = some t' →
    ¬t.Mem x ∧ t'.Wf ∧ ∀ y, t'.Mem y ↔ y = x ∨ t.Mem y
  | .leaf, _, x, _, h => by
    simp only [insertNew, Option.some.injEq] at h
    subst h
    exact ⟨fun hm => hm, .node .leaf .leaf (fun _ hm => nomatch hm) (fun _ hm => nomatch hm),
      fun y => by simp [Mem]⟩
  | .node k l r, t', x, .node hwl hwr hl hr, h => by
    simp only [insertNew] at h
    cases hc : bytesCmp x k with
    | eq => rw [hc] at h; cases h
    | lt =>
      rw [hc] at h
      cases hl' : l.insertNew x with
      | none => rw [hl'] at h; cases h
      | some l' =>
        rw [hl'] at h; cases h
        obtain ⟨hnotl, hwl', hmeml⟩ := insertNew_spec hwl hl'
        refine ⟨fun hm => ?_, .node hwl' hwr (fun y hy => ?_) hr, fun y => ?_⟩
        · rcases hm with rfl | hml | hmr
          · have := (bytesCmp_eq_iff x x).mpr rfl; rw [this] at hc; cases hc
          · exact hnotl hml
          · have hlt := bytesCmp_lt_trans hc (hr x hmr)
            have := (bytesCmp_eq_iff x x).mpr rfl; rw [this] at hlt; cases hlt
        · rcases (hmeml y).mp hy with rfl | hml
          · exact hc
          · exact hl y hml
        · simp only [Mem, hmeml]
          exact ⟨fun h => by rcases h with rfl | (rfl | h) | h <;> simp [*],
                 fun h => by rcases h with rfl | (rfl | h | h) <;> simp [*]⟩
    | gt =>
      rw [hc] at h
      have hkx : bytesCmp k x = .lt := (bytesCmp_lt_gt k x).mpr hc
      cases hr' : r.insertNew x with
      | none => rw [hr'] at h; cases h
      | some r' =>
        rw [hr'] at h; cases h
        obtain ⟨hnotr, hwr', hmemr⟩ := insertNew_spec hwr hr'
        refine ⟨fun hm => ?_, .node hwl hwr' hl (fun y hy => ?_), fun y => ?_⟩
        · rcases hm with rfl | hml | hmr
          · have := (bytesCmp_eq_iff x x).mpr rfl; rw [this] at hc; cases hc
          · have hlt := bytesCmp_lt_trans hkx (hl x hml)
            have := (bytesCmp_eq_iff k k).mpr rfl; rw [this] at hlt; cases hlt
          · exact hnotr hmr
        · rcases (hmemr y).mp hy with rfl | hmr
          · exact hkx
          · exact hr y hmr
        · simp only [Mem, hmemr]
          exact ⟨fun h => by rcases h with rfl | h | (rfl | h) <;> simp [*],
                 fun h => by rcases h with rfl | (rfl | h | h) <;> simp [*]⟩

/-- Check that all function names in `fs` are distinct using a reversed-byte BST (O(n log n) in kernel). -/
def namesNodupAux : BytesBST → List HFunc → Bool
  | _, [] => true
  | t, f :: fs =>
    match t.insertNew f.name.toByteArray.data.toList.reverse with
    | some t' => namesNodupAux t' fs
    | none => false

/-- Check that all function names in `fs` are distinct (inspecting only `.name`, never function bodies). -/
def namesNodupB (fs : List HFunc) : Bool :=
  namesNodupAux .leaf fs

private theorem namesNodupAux_sound : ∀ {t : BytesBST} {fs : List HFunc},
    t.Wf → namesNodupAux t fs = true →
    (fs.map (·.name)).Nodup ∧ ∀ f ∈ fs, ¬t.Mem f.name.toByteArray.data.toList.reverse
  | _, [], _, _ => ⟨List.nodup_nil, fun _ hm => nomatch hm⟩
  | t, f :: fs, hwt, h => by
    simp only [namesNodupAux] at h
    cases hi : t.insertNew f.name.toByteArray.data.toList.reverse with
    | none => rw [hi] at h; cases h
    | some t' =>
      rw [hi] at h
      obtain ⟨hnot, hwt', hmem⟩ := BytesBST.insertNew_spec hwt hi
      obtain ⟨hnd, hrest⟩ := namesNodupAux_sound hwt' h
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun g hg => ?_⟩
      · obtain ⟨g, hgm, hgn⟩ := List.mem_map.mp hm
        exact hrest g hgm ((hmem _).mpr (.inl (by rw [hgn])))
      · rcases List.mem_cons.mp hg with rfl | hgm
        · exact hnot
        · exact fun hm => hrest g hgm ((hmem _).mpr (.inr hm))

private theorem find?_of_mem_nodup : ∀ {fs : List HFunc} {f : HFunc},
    (fs.map (·.name)).Nodup → f ∈ fs → fs.find? (·.name == f.name) = some f
  | [], _, _, hm => nomatch hm
  | x :: xs, f, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hmem
    · simp
    · have hne : x.name ≠ f.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmem)
      simp only [List.find?_cons, beq_false_of_ne hne]
      exact find?_of_mem_nodup hnd.2 hmem

private theorem find?_append_left {α : Type} {p : α → Bool} {l r : List α} {a : α}
    (h : l.find? p = some a) : (l ++ r).find? p = some a := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hx : p x with
    | true => rw [hx] at h; exact h
    | false => rw [hx] at h; exact ih h

/-- Pointer-identity function inclusion proof using a balanced `FTree`: given distinct names in
    the first `k` functions of `M₁` and a balanced tree of bit-paths matching every function of
    `M₂` definitionally (`rfl`, O(log n) recursion depth, never unfolding `HFunc` bodies), every
    function of `M₂` is found identically by name in `M₁`. -/
theorem funcsSub_of_ftree {M₁ M₂ : HModule} (k : Nat)
    (hnd : namesNodupB (M₁.funcs.take k) = true)
    (pathTree : FTree (List Bool))
    (h : (let t := FTree.ofList (M₁.funcs.take k); pathTree.mapTree t.get?) = (FTree.ofList M₂.funcs).mapTree some) :
    ∀ f ∈ M₂.funcs, M₁.func? f.name = some f := by
  have hnd' : ((M₁.funcs.take k).map (·.name)).Nodup := (namesNodupAux_sound .leaf hnd).1
  intro f hfm
  have hsm : some f ∈ ((FTree.ofList M₂.funcs).mapTree some).toList := by
    rw [FTree.toList_mapTree, FTree.toList_ofList]
    exact List.mem_map_of_mem hfm
  rw [← h, FTree.toList_mapTree] at hsm
  obtain ⟨p, _, hp⟩ := List.mem_map.mp hsm
  have hmem_take : f ∈ M₁.funcs.take k := by
    have := FTree.mem_of_get? hp
    rwa [FTree.toList_ofList] at this
  have hfind_take := find?_of_mem_nodup hnd' hmem_take
  unfold HModule.func?
  rw [← List.take_append_drop k M₁.funcs]
  exact find?_append_left hfind_take

/-- What the compiler does of a selection, which soundness does not need: the entry is a function of the section, and
    every function the section calls is one of its functions. -/
def secLint (ent : String) (S : HSection) : Bool :=
  (S.module.func? ent).isSome && S.module.funcs.all fun f => (callees f).all fun c => (S.module.func? c).isSome

/-- Both sections of `h` pass `secLint`, from the entries `ei` and `er`. -/
def lint (ei er : String) (h : H.Object) : Bool := secLint ei h.init && secLint er h.runtime

/-- The first reason `secCheck` refuses a section, if it does. -/
def secWhy (M : HModule) (ent : String) (S : HSection) : Option String :=
  if S.entry ≠ ent then some s!"the section's entry {S.entry} is not the object declaration's {ent}"
  else if Decls.ofModule S.module ≠ Decls.ofModule M then some "the declarations are not the module's"
  else if let some f := S.module.funcs.find? (fun f => !decide (M.func? f.name = some f)) then
    some s!"{f.name}: not the function the module has of that name"
  else none

/-- The first section `check` refuses, with its reason: `(section, reason)`. -/
def why (M : HModule) (ei er : String) (h : H.Object) : Option (String × String) :=
  (secWhy M ei h.init).map ("init", ·) <|> (secWhy M er h.runtime).map ("runtime", ·)

/-- The first reason `secLint` refuses a section, if it does. -/
def secLintWhy (ent : String) (S : HSection) : Option String :=
  if (S.module.func? ent).isNone then some s!"the entry {ent} is not a function of the section"
  else if let some f := S.module.funcs.find? (fun f => !(callees f).all fun c => (S.module.func? c).isSome) then
    some s!"{f.name}: calls a function the section lacks"
  else none

/-- The first section `lint` refuses, with its reason: `(section, reason)`. -/
def lintWhy (ei er : String) (h : H.Object) : Option (String × String) :=
  (secLintWhy ei h.init).map ("init", ·) <|> (secLintWhy er h.runtime).map ("runtime", ·)

end Fe.Sonatina.Stage3.Place.Select
