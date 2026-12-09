import Fe.Sonatina.Cfg.DefinedH
import Fe.Sonatina.Cfg.EnvFacts
import Fe.Sonatina.Cfg.Rename

/-!
# Shared per-function scope and lookup maps

Computes a function's skeleton, definition map, dominator tree, type map, and id set once
(`DomScope.of`, `HFunc.tyMap`, `HFunc.idSet`), so checkers bind them once per function and
pass them down instead of rebuilding them inside per-element lambdas.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-- Set membership via a `NatMap Unit` built from a list. -/
def natSet (l : List Nat) : NatMap Unit := NatMap.ofList (l.map (·, ()))

/-- Whether `x` is in the `NatMap` set `S`. -/
def inSet (S : NatMap Unit) (x : Nat) : Bool := (S.find? x).isSome

theorem natSet_find?_isSome (l : List Nat) (x : Nat) :
    inSet (natSet l) x = l.contains x := by
  simp only [inSet, natSet, NatMap.find?_ofList]
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.lookup, List.contains_cons]
    cases h : (x == a) with
    | true => rfl
    | false =>
      have h2 : (a == x) = false := by
        cases h' : (a == x) with
        | false => rfl
        | true =>
          have he := Nat.eq_of_beq_eq_true h'
          subst he; exact absurd (h.symm.trans (Nat.beq_refl _)) Bool.false_ne_true
      simp only [h2, Bool.false_or, ih]

theorem natSet_find?_isNone (l : List Nat) (x : Nat) :
    ((natSet l).find? x).isNone = !l.contains x := by
  rw [← natSet_find?_isSome l x, inSet]
  cases (natSet l).find? x <;> rfl

/-- The value ids of `f` as a `NatMap` set. -/
def _root_.Fe.Sonatina.H.HFunc.idSet (f : HFunc) : NatMap Unit := natSet f.ids

theorem HFunc.in_idSet (f : HFunc) (x : Nat) : inSet f.idSet x = f.ids.contains x :=
  natSet_find?_isSome f.ids x

theorem HFunc.not_in_idSet (f : HFunc) (x : Nat) : (f.idSet.find? x).isNone = !f.ids.contains x :=
  natSet_find?_isNone f.ids x

/-- The declared types of `f` as a `NatMap Ty`. -/
def _root_.Fe.Sonatina.H.HFunc.tyMap (f : HFunc) : NatMap Ty := NatMap.ofList f.decls

theorem HFunc.tyMap_find? (f : HFunc) (x : Nat) : f.tyMap.find? x = f.decls.lookup x :=
  NatMap.find?_ofList f.decls x

theorem HFunc.tyMap_find?_declsOf (f : HFunc) (x : Nat) : f.tyMap.find? x = (declsOf f).lookup x :=
  NatMap.find?_ofList f.decls x

private theorem lookup_append {α β : Type} [BEq α] (l₁ l₂ : List (α × β)) (k : α) :
    (l₁ ++ l₂).lookup k = match l₁.lookup k with | some v => some v | none => l₂.lookup k := by
  induction l₁ with
  | nil => rfl
  | cons p t ih =>
    simp only [List.cons_append, List.lookup]
    cases (k == p.1) <;> simp [ih]

private theorem lookup_flatMap {α β γ : Type} [BEq β] (l : List α) (g : α → List (β × γ)) (k : β) :
    (l.flatMap g).lookup k = l.findSome? (fun a => (g a).lookup k) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.findSome?_cons, lookup_append, ih]
    cases (g a).lookup k <;> rfl

private theorem lookup_map_const {α β : Type} (l : List (Nat × α)) (v : β) (k : Nat) :
    (l.map fun d => (d.1, v)).lookup k = if l.any (·.1 == k) then some v else none := by
  induction l with
  | nil => rfl
  | cons d t ih =>
    simp only [List.map_cons, List.lookup, List.any_cons]
    by_cases h : k = d.1
    · subst h; simp
    · have h1 : (k == d.1) = false := beq_false_of_ne h
      have h2 : (d.1 == k) = false := beq_false_of_ne (Ne.symm h)
      simp only [h1, h2, ih, Bool.false_or]

private theorem findSome?_if_eq_find? {α β : Type} (l : List α) (p : α → Bool) (g : α → β) :
    l.findSome? (fun a => if p a then some (g a) else none) = (l.find? p).map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.findSome?_cons, List.find?_cons]
    cases p a <;> simp [ih]

/-- The blocks of `f` indexed by block id in a `NatMap`. -/
def _root_.Fe.Sonatina.H.HFunc.blockMap (f : HFunc) : NatMap HBlock :=
  NatMap.ofList (f.blocks.map fun b => (b.id, b))

theorem HFunc.blockMap_find? (f : HFunc) (b : Nat) : f.blockMap.find? b = f.block? b := by
  rw [HFunc.blockMap, NatMap.find?_ofList, HFunc.block?]
  induction f.blocks with
  | nil => rfl
  | cons blk rest ih =>
    simp only [List.map_cons, List.lookup, List.find?_cons]
    by_cases h : b = blk.id
    · subst h; simp
    · have h1 : (b == blk.id) = false := beq_false_of_ne h
      have h2 : (blk.id == b) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2, ih]

/-- Every statement of `f` indexed by each of its destination ids: `(blockId, idx, stmt)`. -/
def _root_.Fe.Sonatina.H.HFunc.defMap (f : HFunc) : NatMap (Nat × Nat × HStmt) :=
  NatMap.ofList (f.blocks.flatMap fun b => b.body.zipIdx.flatMap fun q =>
    q.1.dsts.map fun d => (d.1, (b.id, q.2, q.1)))

theorem HFunc.defMap_find? (f : HFunc) (x : Nat) :
    f.defMap.find? x =
      f.blocks.findSome? fun b =>
        (b.body.zipIdx.find? fun q => q.1.dsts.any (·.1 == x)).map fun q => (b.id, q.2, q.1) := by
  rw [HFunc.defMap, NatMap.find?_ofList, lookup_flatMap]
  congr 1; funext b
  rw [lookup_flatMap]
  have h1 : (fun q : HStmt × Nat => (q.1.dsts.map fun d => (d.1, (b.id, q.2, q.1))).lookup x) =
      (fun q : HStmt × Nat => if q.1.dsts.any (·.1 == x) then some (b.id, q.2, q.1) else none) :=
    funext fun q => lookup_map_const q.1.dsts (b.id, q.2, q.1) x
  rw [h1, findSome?_if_eq_find?]

theorem HFunc.defMap_mem {f : HFunc} {x ba ka : Nat} {s : HStmt} (h : f.defMap.find? x = some (ba, ka, s)) :
    ∃ blk ∈ f.blocks, blk.id = ba ∧ blk.body[ka]? = some s ∧ x ∈ s.dsts.map (·.1) := by
  rw [HFunc.defMap_find?] at h
  obtain ⟨b, hbm, hb⟩ := List.exists_of_findSome?_eq_some h
  cases hq : b.body.zipIdx.find? (fun q => q.1.dsts.any (·.1 == x)) with
  | none => rw [hq] at hb; cases hb
  | some q =>
    rw [hq] at hb
    obtain ⟨s', k'⟩ := q
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    have hmem := List.mem_of_find?_eq_some hq
    have hany := List.find?_some hq
    simp only [List.any_eq_true, beq_iff_eq] at hany
    obtain ⟨d, hd, rfl⟩ := hany
    exact ⟨b, hbm, rfl, List.mem_zipIdx_iff_getElem?.mp hmem, List.mem_map_of_mem hd⟩

/-- `hPre` from a precomputed skeleton and dominator tree. -/
def hPreWith (F : Func) (T : DomTree) : Bool :=
  F.cfgOk && T.valid F && ssa F T

/-- Dominance scope of a function: skeleton, definitions, and dominator tree, computed once. -/
structure DomScope where
  skel : Func
  defs : NatMap Steps.Def
  dom : DomTree

def DomScope.of (f : HFunc) : DomScope :=
  let F := f.skel
  ⟨F, defsOf F, domTree F⟩

theorem DomScope.skel_of (f : HFunc) : (DomScope.of f).skel = f.skel := rfl
theorem DomScope.defs_of (f : HFunc) : (DomScope.of f).defs = defsOf f.skel := rfl
theorem DomScope.dom_of (f : HFunc) : (DomScope.of f).dom = f.dom := rfl
theorem DomScope.hPreWith_of (f : HFunc) : hPreWith (DomScope.of f).skel (DomScope.of f).dom = hPre f := rfl

end Fe.Sonatina.Cfg
