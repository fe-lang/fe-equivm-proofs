import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.H.MemoryFacts

/-!
# A block injection between H states (`s3/inj/BRIEF.md`, review 46 §2, §3)

H allocates a block with the id `blocks.size`, so a pass that adds or removes an `alloca` shifts the
ids of every later block.  The relation here relates two H runs that differ by a partial
bijection `Inj` between their block ids: output blocks outside its domain (an `alloca` the pass
adds) and input blocks outside its range (one it removes) are unrelated; every other block of
the output is related to one of the input with the same size, address word and cells.

Because H's address words are a choice with no disjointness constraint (`H/Memory.lean`), the two
runs choose the same word for a block they allocate in step, so a related pair of values has the
same word (`ValRel.word_eq`), and every instruction that reads a word, a pointer comparison, a
`ptr_to_int` or a `gep` on an integer gives the same result in both runs.  No instruction
resolves an access by address word: `State.range` goes through the block of a pointer's origin,
and an access through an integer is `ub`, so blocks outside the bijection are never reached by
an access of the related program, and the two runs' accesses agree (`StRel.range_rel`).  Nothing
reads `MemBlock.kind`.

`Rel.injWith` is the `Rel` (`Cfg/Sem.lean`) of this relation, with the environment relation a
parameter; `Rel.injSub` is the one for a pass that drops bindings, as `Rel.eqSub` is.
`fundInjSub` is its fundamental law.

The file:

- `Inj`, `ValRel`, `MByteRel`, `BlockRel`, `StRel`, `RangeRel`, `Rel.injWith`, `Rel.injSub`;
- the memory lemmas: `ValRel.word_eq`, `MByteRel.val_eq`, `StRel.cellsAt_rel`, `StRel.bytes_eq`,
  `StRel.range_rel`, `fragsOf_rel`, `StRel.load_rel`, `StRel.write`, `StRel.writeBytes`;
- allocation: `StRel.alloc_both` (the world grows by `Inj.extend`), `StRel.alloc_left`,
  `StRel.alloc_right`, and writes to blocks outside the bijection (`StRel.write_unmapped_left`,
  `StRel.write_unmapped_right`);
- each instruction and terminator of H: `stepInst_rel`, `stepTerm_rel` (the same result, or
  related values and states, at the same world), then `hstep_rel`, `hterm_rel` (the allocation
  rules grow the world), and `fundInjSub`;
- `secRefinesH_refl_inj`: every section refines itself through the relation, by
  `secRefinesH_of_funcSim`.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-! ## The world: a partial bijection of block ids -/

/-- A partial bijection from output block ids (`b'`) to input block ids (`b`).  An output block
    outside its domain (an `alloca` the pass adds) and an input block outside its range (one it
    removes) are unrelated. -/
structure Inj where
  map : Nat → Option Nat
  inj : ∀ {b₁' b₂' b : Nat}, map b₁' = some b → map b₂' = some b → b₁' = b₂'

def Inj.empty : Inj where
  map _ := none
  inj h := by cases h

/-- World extension: the block correspondences are kept. -/
def Inj.le (ρ ρ' : Inj) : Prop :=
  ∀ b' b, ρ.map b' = some b → ρ'.map b' = some b

theorem Inj.le_refl (ρ : Inj) : Inj.le ρ ρ := fun _ _ h => h

theorem Inj.le_trans {a b c : Inj} (h₁ : Inj.le a b) (h₂ : Inj.le b c) : Inj.le a c :=
  fun x y h => h₂ x y (h₁ x y h)

/-- `ρ` with the fresh pair `(b', b)`: `b'` is not in its domain and `b` not in its range. -/
def Inj.extend (ρ : Inj) (b' b : Nat) (_hdom : ρ.map b' = none)
    (hrng : ∀ x', ρ.map x' ≠ some b) : Inj where
  map x' := if x' = b' then some b else ρ.map x'
  inj {x₁ x₂ y} h₁ h₂ := by
    by_cases a₁ : x₁ = b' <;> by_cases a₂ : x₂ = b'
    · exact a₁.trans a₂.symm
    · rw [ite_eq_left a₁] at h₁
      rw [ite_eq_right a₂] at h₂
      cases h₁
      exact absurd h₂ (hrng _)
    · rw [ite_eq_right a₁] at h₁
      rw [ite_eq_left a₂] at h₂
      cases h₂
      exact absurd h₁ (hrng _)
    · rw [ite_eq_right a₁] at h₁
      rw [ite_eq_right a₂] at h₂
      exact ρ.inj h₁ h₂

theorem Inj.extend_map (ρ : Inj) (b' b : Nat) (hdom : ρ.map b' = none)
    (hrng : ∀ x', ρ.map x' ≠ some b) (x : Nat) :
    (ρ.extend b' b hdom hrng).map x = if x = b' then some b else ρ.map x := rfl

theorem Inj.le_extend (ρ : Inj) (b' b : Nat) (hdom : ρ.map b' = none)
    (hrng : ∀ x', ρ.map x' ≠ some b) : Inj.le ρ (ρ.extend b' b hdom hrng) := by
  intro x y h
  rw [Inj.extend_map, ite_eq_right]
  · exact h
  · rintro rfl
    rw [hdom] at h
    cases h

/-! ## Related options -/

/-- Two options that are both `none`, or both `some` and related. -/
inductive ORel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none : ORel R none none
  | some {a : α} {b : β} : R a b → ORel R (some a) (some b)

/-- Related lists of the same shape built by two functions that agree up to `R`. -/
theorem forall₂_map_rel {α γ : Type} (R : γ → γ → Prop) (f g : α → γ) (h : ∀ a, R (f a) (g a)) :
    ∀ l : List α, List.Forall₂ R (l.map f) (l.map g)
  | [] => .nil
  | a :: l => .cons (h a) (forall₂_map_rel R f g h l)

/-! ## Values, cells, blocks, states, ranges -/

mutual
/-- Related H values: identical integers, pointers with the same offset into `ρ`-related blocks,
    aggregates with related fields, or the same constant reference (it names no block). -/
inductive ValRel (ρ : Inj) : H.Val → H.Val → Prop
  | int {bits v : Nat} : ValRel ρ (.int bits v) (.int bits v)
  | ptr {b' b o : Nat} (h : ρ.map b' = some b) : ValRel ρ (.ptr b' o) (.ptr b o)
  | agg {fs' fs : List H.Val} (h : ValsRel ρ fs' fs) : ValRel ρ (.agg fs') (.agg fs)
  | cref {t : Ty} {g : String} {p : List Nat} : ValRel ρ (.cref t g p) (.cref t g p)

/-- Related lists of values: pointwise `ValRel` (`ValsRel.toForall₂`; the list is a separate
    inductive because `ValRel`, nested through `List.Forall₂`, would have no induction principle). -/
inductive ValsRel (ρ : Inj) : List H.Val → List H.Val → Prop
  | nil : ValsRel ρ [] []
  | cons {v' v : H.Val} {vs' vs : List H.Val} :
      ValRel ρ v' v → ValsRel ρ vs' vs → ValsRel ρ (v' :: vs') (v :: vs)
end

theorem ValsRel.toForall₂ {ρ : Inj} : ∀ {vs' vs : List H.Val},
    ValsRel ρ vs' vs → List.Forall₂ (ValRel ρ) vs' vs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h hs.toForall₂

theorem ValsRel.ofForall₂ {ρ : Inj} : ∀ {vs' vs : List H.Val},
    List.Forall₂ (ValRel ρ) vs' vs → ValsRel ρ vs' vs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (ValsRel.ofForall₂ hs)

/-- Aggregates with `Forall₂`-related fields are related. -/
theorem ValRel.agg' {ρ : Inj} {fs' fs : List H.Val} (h : List.Forall₂ (ValRel ρ) fs' fs) :
    ValRel ρ (.agg fs') (.agg fs) := .agg (ValsRel.ofForall₂ h)

/-- Related memory cells: identical bytes, the same fragment of `ρ`-related pointers, or the same
    unwritten byte of an object. -/
inductive MByteRel (ρ : Inj) : H.MByte → H.MByte → Prop
  | byte {x : UInt8} : MByteRel ρ (.byte x) (.byte x)
  | frag {b' b o : Nat} {i : Fin 32} (h : ρ.map b' = some b) :
      MByteRel ρ (.frag b' o i) (.frag b o i)
  | unw {x : UInt8} : MByteRel ρ (.unw x) (.unw x)

/-- Related memory blocks: the same size and address word, and pointwise related cells.  The
    block's `kind` is not compared: H never reads it. -/
structure BlockRel (ρ : Inj) (blk' blk : H.MemBlock) : Prop where
  size : blk'.size = blk.size
  addr : blk'.addr = blk.addr
  bytesSize : blk'.bytes.size = blk.bytes.size
  bytes : ∀ (i : Nat) (h' : i < blk'.bytes.size) (h : i < blk.bytes.size),
    MByteRel ρ blk'.bytes[i] blk.bytes[i]

/-- Related H states: the same world and heap counter, and every pair of `ρ` points to existing,
    related blocks.  Blocks outside the domain and the range of `ρ` are unconstrained. -/
structure StRel (ρ : Inj) (st' st : H.State) : Prop where
  world : st'.world = st.world
  heapReq : st'.heapReq = st.heapReq
  blocks : ∀ {b' b : Nat}, ρ.map b' = some b →
    ∃ blk' blk, st'.blocks[b']? = some blk' ∧ st.blocks[b]? = some blk ∧ BlockRel ρ blk' blk

/-- Related resolved memory ranges. -/
inductive RangeRel (ρ : Inj) : H.Range → H.Range → Prop
  | empty : RangeRel ρ .empty .empty
  | at {b' b o : Nat} (h : ρ.map b' = some b) : RangeRel ρ (.at b' o) (.at b o)

/-- Pointers related as the result of `fragsOf`: related blocks, the same offset. -/
def PtrRel (ρ : Inj) (p' p : Nat × Nat) : Prop := ρ.map p'.1 = some p.1 ∧ p'.2 = p.2

section mono

variable {ρ ρ' : Inj}

mutual
theorem ValRel.mono (h : Inj.le ρ ρ') : ∀ {v' v : H.Val}, ValRel ρ v' v → ValRel ρ' v' v
  | _, _, .int => .int
  | _, _, .ptr hm => .ptr (h _ _ hm)
  | _, _, .agg hs => .agg (ValsRel.mono h hs)
  | _, _, .cref => .cref

theorem ValsRel.mono (h : Inj.le ρ ρ') :
    ∀ {vs' vs : List H.Val}, ValsRel ρ vs' vs → ValsRel ρ' vs' vs
  | _, _, .nil => .nil
  | _, _, .cons hv hs => .cons (ValRel.mono h hv) (ValsRel.mono h hs)
end

theorem MByteRel.mono (h : Inj.le ρ ρ') : MByteRel ρ c' c → MByteRel ρ' c' c
  | .byte => .byte
  | .frag hm => .frag (h _ _ hm)
  | .unw => .unw

theorem MByteRel.init {c' c : H.MByte} : MByteRel ρ c' c → MByteRel ρ c'.init c.init
  | .byte => .byte
  | .frag hm => .frag hm
  | .unw => .byte

theorem forall₂_init {cs' cs : List H.MByte} (h : List.Forall₂ (MByteRel ρ) cs' cs) :
    List.Forall₂ (MByteRel ρ) (cs'.map H.MByte.init) (cs.map H.MByte.init) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.init ih

theorem BlockRel.mono (h : Inj.le ρ ρ') {blk' blk : H.MemBlock} (hb : BlockRel ρ blk' blk) :
    BlockRel ρ' blk' blk :=
  ⟨hb.size, hb.addr, hb.bytesSize, fun i h' h'' => (hb.bytes i h' h'').mono h⟩

end mono

/-- Memory-injection `Rel` on H, with the environment relation a parameter (as `Rel.eqWith`). -/
def Rel.injWith (c : H.Ctx) (I : ExecutionEnv) (env : Inj → H.HEnv → H.HEnv → Prop) :
    Rel (HLang c I) where
  W := Inj
  le := Inj.le
  le_refl := Inj.le_refl
  le_trans := Inj.le_trans
  val := ValRel
  st := StRel
  halt := Eq
  env := env
  val_mono := fun h hv => ValRel.mono h hv

/-- The injection where the output binds a subset of the input's variables, related values: the
    relation of a pass that drops bindings and adds or removes blocks. -/
abbrev Rel.injSub (c : H.Ctx) (I : ExecutionEnv) : Rel (HLang c I) :=
  Rel.injWith c I (Rel.envSub (L := HLang c I) ValRel)

/-! ## States -/

namespace StRel

variable {ρ : Inj} {st' st : H.State}

theorem addrOf_eq (hs : StRel ρ st' st) {b' b : Nat} (hm : ρ.map b' = some b) :
    st'.addrOf b' = st.addrOf b := by
  obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hm
  simp only [H.State.addrOf, h', h, Option.map_some, Option.getD_some, hb.addr]

theorem lt_left (hs : StRel ρ st' st) {b' b : Nat} (hm : ρ.map b' = some b) :
    b' < st'.blocks.size := by
  obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hm
  exact (Array.getElem?_eq_some_iff.mp h').1

theorem lt_right (hs : StRel ρ st' st) {b' b : Nat} (hm : ρ.map b' = some b) :
    b < st.blocks.size := by
  obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hm
  exact (Array.getElem?_eq_some_iff.mp h).1

/-- The id the output's next block gets is outside the domain. -/
theorem dom_fresh (hs : StRel ρ st' st) : ρ.map st'.blocks.size = none := by
  cases h : ρ.map st'.blocks.size with
  | none => rfl
  | some y => exact absurd (hs.lt_left h) (Nat.lt_irrefl _)

/-- The id the input's next block gets is outside the range. -/
theorem rng_fresh (hs : StRel ρ st' st) : ∀ x', ρ.map x' ≠ some st.blocks.size :=
  fun _ h => Nat.lt_irrefl _ (hs.lt_right h)

end StRel

/-! ## Values -/

section vals

variable {ρ : Inj} {st' st : H.State}

theorem ValRel.bits_eq {v' v : H.Val} (h : ValRel ρ v' v) : v'.bits = v.bits := by
  cases h <;> rfl

theorem ValRel.isScalar_eq {v' v : H.Val} (h : ValRel ρ v' v) : v'.isScalar = v.isScalar := by
  cases h <;> rfl

theorem ValRel.isPtr_eq {v' v : H.Val} (h : ValRel ρ v' v) : v'.isPtr = v.isPtr := by
  cases h <;> rfl

theorem ValRel.fits_eq {v' v : H.Val} (h : ValRel ρ v' v) (ty : Ty) : v'.fits ty = v.fits ty := by
  cases h with
  | int => rfl
  | ptr hm => cases ty <;> rfl
  | agg hs => rfl
  | cref => rfl

/-- Related aggregates have the same enum shape: the tag is an integer, equal on both sides. -/
theorem ValsRel.enumShape_eq (structs : List (String × List Ty)) (ty : Ty) :
    ∀ {vs' vs : List H.Val}, ValsRel ρ vs' vs → H.enumShape structs ty vs' = H.enumShape structs ty vs
  | _, _, .nil => rfl
  | _, _, .cons (.int) _ => by cases ty <;> rfl
  | _, _, .cons (.ptr _) _ => by cases ty <;> rfl
  | _, _, .cons (.agg _) _ => by cases ty <;> rfl
  | _, _, .cons (.cref) _ => by cases ty <;> rfl

mutual
/-- Related values are of the same types: the fits of an aggregate are those of its fields. -/
theorem ValRel.fitsIn_eq (structs : List (String × List Ty)) :
    ∀ {v' v : H.Val}, ValRel ρ v' v → ∀ ty, v'.fitsIn structs ty = v.fitsIn structs ty
  | _, _, .int, _ => rfl
  | _, _, .ptr _, ty => by cases ty <;> rfl
  | _, _, .cref, _ => rfl
  | _, _, .agg hs, ty => by
    by_cases hen : ∃ name, ty = .enum name
    · obtain ⟨name, rfl⟩ := hen
      simp only [H.Val.fitsIn]
      rw [ValsRel.enumShape_eq structs (.enum name) hs]
      cases H.enumShape structs (.enum name) _ with
      | none => rfl
      | some tys => exact ValsRel.fitsEach_eq structs hs tys
    · have hne : ∀ n, ty ≠ .enum n := fun n h => hen ⟨n, h⟩
      rw [H.Val.fitsIn_agg_of_ne_enum hne, H.Val.fitsIn_agg_of_ne_enum hne]
      cases ty.fieldTys structs with
      | none => rfl
      | some tys => exact ValsRel.fitsEach_eq structs hs tys

theorem ValsRel.fitsEach_eq (structs : List (String × List Ty)) :
    ∀ {vs' vs : List H.Val}, ValsRel ρ vs' vs → ∀ tys, H.Val.fitsEach structs vs' tys = H.Val.fitsEach structs vs tys
  | _, _, .nil, tys => rfl
  | _, _, .cons hv hs, tys => by
    cases tys with
    | nil => rfl
    | cons t ts => simp only [H.Val.fitsEach, ValRel.fitsIn_eq structs hv, ValsRel.fitsEach_eq structs hs ts]
end

/-- Related values have the same word: block address words are equal. -/
theorem ValRel.word_eq (hs : StRel ρ st' st) {v' v : H.Val} (h : ValRel ρ v' v) :
    st'.word v' = st.word v := by
  cases h with
  | int => rfl
  | ptr hm => simp only [H.State.word, H.Val.word, hs.addrOf_eq hm]
  | agg _ => rfl
  | cref => rfl

theorem ValRel.uword_eq (hs : StRel ρ st' st) {v' v : H.Val} (h : ValRel ρ v' v) :
    st'.uword v' = st.uword v := by
  simp only [H.State.uword, h.word_eq hs]

theorem forall₂_word_eq (hs : StRel ρ st' st) {vs' vs : List H.Val}
    (h : List.Forall₂ (ValRel ρ) vs' vs) : vs'.map st'.word = vs.map st.word := by
  induction h with
  | nil => rfl
  | cons hv _ ih => simp only [List.map_cons, hv.word_eq hs, ih]

theorem forall₂_uword_eq (hs : StRel ρ st' st) {vs' vs : List H.Val}
    (h : List.Forall₂ (ValRel ρ) vs' vs) : vs'.map st'.uword = vs.map st.uword := by
  induction h with
  | nil => rfl
  | cons hv _ ih => simp only [List.map_cons, hv.uword_eq hs, ih]

theorem MByteRel.val_eq (hs : StRel ρ st' st) {c' c : H.MByte} (h : MByteRel ρ c' c) :
    c'.val st'.addrOf = c.val st.addrOf := by
  cases h with
  | byte => rfl
  | frag hm => simp only [H.MByte.val, hs.addrOf_eq hm]
  | unw => rfl

/-- Related cells are written together (O1). -/
theorem MByteRel.written_eq {c' c : H.MByte} (h : MByteRel ρ c' c) : c'.written = c.written := by
  cases h <;> rfl

theorem forall₂_all_written {cs' cs : List H.MByte} (h : List.Forall₂ (MByteRel ρ) cs' cs) :
    cs'.all H.MByte.written = cs.all H.MByte.written := by
  induction h with
  | nil => rfl
  | cons hc _ ih => simp only [List.all_cons, hc.written_eq, ih]

theorem forall₂_val_eq (hs : StRel ρ st' st) {cs' cs : List H.MByte}
    (h : List.Forall₂ (MByteRel ρ) cs' cs) :
    cs'.map (·.val st'.addrOf) = cs.map (·.val st.addrOf) := by
  induction h with
  | nil => rfl
  | cons hc _ ih => simp only [List.map_cons, hc.val_eq hs, ih]

theorem forall₂_append' {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List α} {l₄ : List β},
      List.Forall₂ R l₁ l₂ → List.Forall₂ R l₃ l₄ → List.Forall₂ R (l₁ ++ l₃) (l₂ ++ l₄)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hr hs, h => .cons hr (forall₂_append' hs h)

mutual
/-- The cells a typed store of related values writes are related. -/
theorem ValRel.cells : ∀ {v' v : H.Val}, ValRel ρ v' v →
    List.Forall₂ (MByteRel ρ) v'.cells v.cells
  | _, _, .int => by simp only [H.Val.cells]; exact forall₂_map_rel _ _ _ (fun _ => .byte) _
  | _, _, .ptr hm => by simp only [H.Val.cells]; exact forall₂_map_rel _ _ _ (fun _ => .frag hm) _
  | _, _, .agg hs => by simp only [H.Val.cells]; exact ValsRel.cellsAll hs
  | _, _, .cref => by simp only [H.Val.cells]; exact .nil

theorem ValsRel.cellsAll : ∀ {vs' vs : List H.Val}, ValsRel ρ vs' vs →
    List.Forall₂ (MByteRel ρ) (H.Val.cellsAll vs') (H.Val.cellsAll vs)
  | _, _, .nil => .nil
  | _, _, .cons hv hs => by
    simp only [H.Val.cellsAll]; exact forall₂_append' (ValRel.cells hv) (ValsRel.cellsAll hs)
end

end vals

/-! ## Cells and ranges -/

section mem

variable {ρ : Inj} {st' st : H.State}

/-- Cells read from related blocks are related. -/
theorem StRel.cellsAt_rel (hs : StRel ρ st' st) {b' b : Nat} (hm : ρ.map b' = some b)
    (o len : Nat) :
    List.Forall₂ (MByteRel ρ) (st'.cellsAt b' o len) (st.cellsAt b o len) := by
  obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hm
  simp only [H.State.cellsAt, h', h]
  refine forall₂_map_rel (MByteRel ρ) _ _ (fun i => ?_) _
  by_cases hi : o + i < blk'.bytes.size
  · have hi' : o + i < blk.bytes.size := hb.bytesSize ▸ hi
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
      Array.getElem?_eq_getElem hi', Option.getD_some]
    exact hb.bytes _ hi hi'
  · have hi' : ¬ o + i < blk.bytes.size := hb.bytesSize ▸ hi
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi),
      Array.getElem?_eq_none (Nat.le_of_not_lt hi'), Option.getD_none]
    exact .byte

/-- The cells of related ranges are related. -/
theorem StRel.cells_rel (hs : StRel ρ st' st) {r' r : H.Range} (hr : RangeRel ρ r' r)
    (len : Nat) : List.Forall₂ (MByteRel ρ) (st'.cells r' len) (st.cells r len) := by
  cases hr with
  | empty => exact .nil
  | «at» hm => exact hs.cellsAt_rel hm _ _

/-- A range of related ranges reads the same bytes. -/
theorem StRel.bytes_eq (hs : StRel ρ st' st) {r' r : H.Range} (hr : RangeRel ρ r' r)
    (len : Nat) : st'.bytes r' len = st.bytes r len := by
  simp only [H.State.bytes, forall₂_val_eq hs (hs.cells_rel hr len)]

/-- An access resolves in the output exactly when it does in the input, to related ranges.  An
    integer address is `ub` in both: no access searches the blocks by address word. -/
theorem StRel.range_rel (hs : StRel ρ st' st) {a' a : H.Val} (ha : ValRel ρ a' a) (len : Nat) :
    ORel (RangeRel ρ) (st'.range a' len) (st.range a len) := by
  unfold H.State.range
  by_cases hl : len = 0
  · simp only [hl, eq_self, ↓reduceIte]
    exact .some .empty
  · simp only [hl, ↓reduceIte]
    cases ha with
    | int => exact .none
    | agg _ => exact .none
    | cref => exact .none
    | ptr hm =>
      rename_i b' b o
      obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hm
      simp only [h', h, hb.size]
      by_cases hc : o + len ≤ blk.size ∧ o + len < 2 ^ 256
      · simp only [hc, and_self, ↓reduceIte]
        exact .some (.at hm)
      · simp only [hc, ↓reduceIte]
        exact .none

/-! ## Pointers in cells -/

theorem frag_fwd {b' b o : Nat} (hm : ρ.map b' = some b) :
    ∀ (l : List (Fin 32)) {cs : List H.MByte},
      List.Forall₂ (MByteRel ρ) (l.map (H.MByte.frag b' o)) cs → cs = l.map (H.MByte.frag b o)
  | [], _, h => by cases h; rfl
  | i :: l, _, h => by
    rw [List.map_cons] at h
    obtain ⟨c, t, h1, h2, rfl⟩ := List.forall₂_cons_left_iff.mp h
    cases h1 with
    | frag hm' =>
      obtain rfl := Option.some.inj (hm'.symm.trans hm)
      rw [frag_fwd hm l h2]
      rfl

theorem frag_bwd {b' b o : Nat} (hm : ρ.map b' = some b) :
    ∀ (l : List (Fin 32)) {cs' : List H.MByte},
      List.Forall₂ (MByteRel ρ) cs' (l.map (H.MByte.frag b o)) → cs' = l.map (H.MByte.frag b' o)
  | [], _, h => by cases h; rfl
  | i :: l, _, h => by
    rw [List.map_cons] at h
    obtain ⟨c, t, h1, h2, rfl⟩ := List.forall₂_cons_right_iff.mp h
    cases h1 with
    | frag hm' =>
      obtain rfl := ρ.inj hm' hm
      rw [frag_bwd hm l h2]
      rfl

theorem fragsOf_of_eq {cs : List H.MByte} {b o : Nat}
    (h : cs = (List.finRange 32).map (H.MByte.frag b o)) : H.fragsOf cs = some (b, o) := by
  subst h
  obtain ⟨i, t, ht⟩ := List.exists_cons_of_ne_nil (show List.finRange 32 ≠ [] by decide)
  simp [ht, H.fragsOf]

/-- Related cells hold pointers (all 32 fragments of one block) in the output exactly when they
    do in the input, related ones: for the converse the injectivity of `ρ` is needed. -/
theorem fragsOf_rel {cs' cs : List H.MByte} (h : List.Forall₂ (MByteRel ρ) cs' cs) :
    ORel (PtrRel ρ) (H.fragsOf cs') (H.fragsOf cs) := by
  have hfr : List.finRange 32 ≠ [] := by decide
  rcases h1 : H.fragsOf cs' with _ | ⟨b', o⟩
  · rcases h2 : H.fragsOf cs with _ | ⟨b, o'⟩
    · exact .none
    · exfalso
      have hc := H.fragsOf_some h2
      subst hc
      obtain ⟨i, t, ht⟩ := List.exists_cons_of_ne_nil hfr
      rw [ht, List.map_cons] at h
      obtain ⟨c, t', h3, h4, rfl⟩ := List.forall₂_cons_right_iff.mp h
      cases h3 with
      | frag hm =>
        have h5 := frag_bwd hm (List.finRange 32) (by rw [ht, List.map_cons]; exact h)
        rw [fragsOf_of_eq (by rw [ht] at h5 ⊢; exact h5)] at h1
        cases h1
  · have hc := H.fragsOf_some h1
    subst hc
    obtain ⟨i, t, ht⟩ := List.exists_cons_of_ne_nil hfr
    rw [ht, List.map_cons] at h
    obtain ⟨c, t', h3, h4, rfl⟩ := List.forall₂_cons_left_iff.mp h
    cases h3 with
    | frag hm =>
      have h5 := frag_fwd hm (List.finRange 32) (by rw [ht, List.map_cons]; exact h)
      rw [fragsOf_of_eq h5]
      exact .some ⟨hm, rfl⟩

/-! ## Loads -/

/-- The result of `State.load` from the pointer found in the cells, if any, and the word of their
    bytes. -/
def loadAux (f : Option (Nat × Nat)) (w : Nat) (ty : Ty) : Option H.Val :=
  match f, ty with
  | some (b', o'), .ptr _ | some (b', o'), .objRef _ | some (b', o'), .int 256 =>
    if o' < 2 ^ 256 then some (.ptr b' o') else none
  | some _, .int _ => none
  | _, .int n => if w < 2 ^ n then some (.int n w) else none
  | _, _ => some (.int 256 w)

theorem loadAux_rel {f' f : Option (Nat × Nat)} (h : ORel (PtrRel ρ) f' f) (w : Nat) (ty : Ty) :
    ORel (ValRel ρ) (loadAux f' w ty) (loadAux f w ty) := by
  cases h with
  | none =>
    cases ty with
    | int n =>
      simp only [loadAux]
      by_cases hlt : w < 2 ^ n
      · simp only [hlt, ↓reduceIte]
        exact .some .int
      · simp only [hlt, ↓reduceIte]
        exact .none
    | _ =>
      simp only [loadAux]
      exact .some .int
  | some hp =>
    rename_i p' p
    rcases p' with ⟨b₁', o₁'⟩
    rcases p with ⟨b₁, o₁⟩
    obtain ⟨hpm, hpo⟩ := hp
    have hpm : ρ.map b₁' = some b₁ := hpm
    have hpo : o₁' = o₁ := hpo
    subst hpo
    cases ty with
    | int n =>
      by_cases hn : n = 256
      · subst hn
        simp only [loadAux]
        by_cases ho : o₁' < 2 ^ 256
        · simp only [ho, ↓reduceIte]
          exact .some (.ptr hpm)
        · simp only [ho, ↓reduceIte]
          exact .none
      · simp [loadAux, hn]
        exact .none
    | ptr _ | objRef _ =>
      simp only [loadAux]
      by_cases ho : o₁' < 2 ^ 256
      · simp only [ho, ↓reduceIte]
        exact .some (.ptr hpm)
      · simp only [ho, ↓reduceIte]
        exact .none
    | _ =>
      simp only [loadAux]
      exact .some .int

/-- A typed load of related blocks and offsets is `ub` in the output exactly when it is in the
    input, and gives related values otherwise. -/
theorem StRel.load_rel (hs : StRel ρ st' st) {b' b : Nat} (hm : ρ.map b' = some b) (o : Nat)
    (ty : Ty) : ORel (ValRel ρ) (st'.load b' o ty) (st.load b o ty) := by
  have hcs := hs.cellsAt_rel hm o 32
  have hw := forall₂_val_eq hs hcs
  have hf := fragsOf_rel hcs
  show ORel (ValRel ρ)
    (loadAux (H.fragsOf (st'.cellsAt b' o 32))
      (uInt256OfByteArray ⟨((st'.cellsAt b' o 32).map (·.val st'.addrOf)).toArray⟩).toNat ty)
    (loadAux (H.fragsOf (st.cellsAt b o 32))
      (uInt256OfByteArray ⟨((st.cellsAt b o 32).map (·.val st.addrOf)).toArray⟩).toNat ty)
  rw [hw]
  exact loadAux_rel hf _ ty

/-! ## Writes -/

/-- Related arrays of cells: the same size, pointwise related. -/
def ArrRel (ρ : Inj) (a' a : Array H.MByte) : Prop :=
  a'.size = a.size ∧ ∀ (i : Nat) (h' : i < a'.size) (h : i < a.size), MByteRel ρ a'[i] a[i]

theorem ArrRel.set {a' a : Array H.MByte} (hr : ArrRel ρ a' a) (j : Nat) {c' c : H.MByte}
    (hc : MByteRel ρ c' c) : ArrRel ρ (a'.set! j c') (a.set! j c) := by
  refine ⟨by simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hr.1],
    fun i h' h => ?_⟩
  have hi' : i < a'.size := by simpa using h'
  have hi : i < a.size := by simpa using h
  simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hi',
    Array.getElem_setIfInBounds hi]
  split
  · exact hc
  · exact hr.2 i hi' hi

theorem arr_fold_rel (o : Nat) : ∀ {cs' cs : List H.MByte} (k : Nat) {a' a : Array H.MByte},
    List.Forall₂ (MByteRel ρ) cs' cs → ArrRel ρ a' a →
    ArrRel ρ ((cs'.zipIdx k).foldl (fun a (c, i) => a.set! (o + i) c) a')
      ((cs.zipIdx k).foldl (fun a (c, i) => a.set! (o + i) c) a)
  | _, _, _, _, _, .nil, h => h
  | _, _, k, _, _, .cons hc hcs, h => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    exact arr_fold_rel o (k + 1) hcs (h.set _ hc)

/-- `blk` after a write of `cs` from offset `o`. -/
def writeBlk (o : Nat) (cs : List H.MByte) (blk : H.MemBlock) : H.MemBlock :=
  { blk with bytes := cs.zipIdx.foldl (fun a (c, i) => a.set! (o + i) c) blk.bytes }

theorem write_get? (st : H.State) (b o x : Nat) (cs : List H.MByte) :
    (st.write (.at b o) cs).blocks[x]? =
      st.blocks[x]?.map fun blk => if x = b then writeBlk o cs blk else blk :=
  H.write_blocks_get? st b o cs x

theorem BlockRel.write {blk' blk : H.MemBlock} (hb : BlockRel ρ blk' blk) {cs' cs : List H.MByte}
    (hcs : List.Forall₂ (MByteRel ρ) cs' cs) (o : Nat) :
    BlockRel ρ (writeBlk o cs' blk') (writeBlk o cs blk) :=
  let h := arr_fold_rel o 0 hcs ⟨hb.bytesSize, hb.bytes⟩
  ⟨hb.size, hb.addr, h.1, h.2⟩

/-- A write to related ranges of related cells keeps the states related. -/
theorem StRel.write (hs : StRel ρ st' st) {r' r : H.Range} (hr : RangeRel ρ r' r)
    {cs' cs : List H.MByte} (hcs : List.Forall₂ (MByteRel ρ) cs' cs) :
    StRel ρ (st'.write r' cs') (st.write r cs) := by
  cases hr with
  | empty => exact hs
  | «at» hm =>
    rename_i b' b o
    refine ⟨hs.world, hs.heapReq, fun {x' y} hxy => ?_⟩
    obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hxy
    by_cases hx : x' = b'
    · subst hx
      obtain rfl : y = b := Option.some.inj (hxy.symm.trans hm)
      exact ⟨_, _, by rw [write_get?, h']; simp, by rw [write_get?, h]; simp, hb.write hcs o⟩
    · have hy : y ≠ b := fun hyb => hx (ρ.inj hxy (hyb ▸ hm))
      exact ⟨blk', blk, by rw [write_get?, h']; simp [hx], by rw [write_get?, h]; simp [hy], hb⟩

/-- A write of plain bytes to related ranges keeps the states related. -/
theorem StRel.writeBytes (hs : StRel ρ st' st) {r' r : H.Range} (hr : RangeRel ρ r' r)
    (bs : ByteArray) : StRel ρ (st'.writeBytes r' bs) (st.writeBytes r bs) :=
  hs.write hr (forall₂_map_rel _ _ _ (fun _ => .byte) _)

/-- A write into an output block outside the domain of `ρ` keeps the states related. -/
theorem StRel.write_unmapped_left (hs : StRel ρ st' st) {b' : Nat} (hb : ρ.map b' = none)
    (o : Nat) (cs : List H.MByte) : StRel ρ (st'.write (.at b' o) cs) st := by
  refine ⟨hs.world, hs.heapReq, fun {x' y} hxy => ?_⟩
  obtain ⟨blk', blk, h', h, hbr⟩ := hs.blocks hxy
  have hx : x' ≠ b' := by
    rintro rfl
    rw [hb] at hxy
    cases hxy
  exact ⟨blk', blk, by rw [write_get?, h']; simp [hx], h, hbr⟩

/-- A write into an input block outside the range of `ρ` keeps the states related. -/
theorem StRel.write_unmapped_right (hs : StRel ρ st' st) {b : Nat} (hb : ∀ x', ρ.map x' ≠ some b)
    (o : Nat) (cs : List H.MByte) : StRel ρ st' (st.write (.at b o) cs) := by
  refine ⟨hs.world, hs.heapReq, fun {x' y} hxy => ?_⟩
  obtain ⟨blk', blk, h', h, hbr⟩ := hs.blocks hxy
  have hy : y ≠ b := by
    rintro rfl
    exact hb _ hxy
  exact ⟨blk', blk, h', by rw [write_get?, h]; simp [hy], hbr⟩

/-! ## Allocation -/

theorem BlockRel.fresh (k' k : H.BlockKind) (n addr : Nat) (fresh : List UInt8) :
    BlockRel ρ ⟨n, (fresh.map H.MByte.byte).toArray, addr, k'⟩
      ⟨n, (fresh.map H.MByte.byte).toArray, addr, k⟩ :=
  ⟨rfl, rfl, rfl, fun i h' h => by
    simp only [List.getElem_toArray, List.getElem_map]
    exact .byte⟩

/-- Both runs allocate a block of the same size, address word and bytes: the world grows by the
    pair of the new ids, which are related pointers.  (`kind` is not compared: H never reads
    it.) -/
theorem StRel.alloc_both (hs : StRel ρ st' st) (k' k : H.BlockKind) (n addr : Nat)
    (fresh : List UInt8) :
    Inj.le ρ (ρ.extend st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh) ∧
    StRel (ρ.extend st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh)
      (st'.alloc k' n addr fresh) (st.alloc k n addr fresh) ∧
    ValRel (ρ.extend st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh)
      (.ptr st'.blocks.size 0) (.ptr st.blocks.size 0) := by
  have hle := Inj.le_extend ρ st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh
  refine ⟨hle, ⟨hs.world, hs.heapReq, fun {x' y} hxy => ?_⟩, .ptr ?_⟩
  · rw [Inj.extend_map] at hxy
    by_cases hx : x' = st'.blocks.size
    · rw [ite_eq_left hx] at hxy
      obtain rfl := Option.some.inj hxy
      subst hx
      exact ⟨_, _, by rw [H.alloc_get?, ite_eq_left rfl],
        by rw [H.alloc_get?, ite_eq_left rfl], BlockRel.fresh k' k n addr fresh⟩
    · rw [ite_eq_right hx] at hxy
      obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hxy
      have h1 := hs.lt_left hxy
      have h2 := hs.lt_right hxy
      exact ⟨blk', blk, by rw [H.alloc_get?, ite_eq_right (by omega)]; exact h',
        by rw [H.alloc_get?, ite_eq_right (by omega)]; exact h, hb.mono hle⟩
  · rw [Inj.extend_map, ite_eq_left rfl]

theorem BlockRel.freshObj (n addr : Nat) (fresh : List UInt8) :
    BlockRel ρ ⟨n, (fresh.map H.MByte.unw).toArray, addr, .obj⟩
      ⟨n, (fresh.map H.MByte.unw).toArray, addr, .obj⟩ :=
  ⟨rfl, rfl, rfl, fun i h' h => by
    simp only [List.getElem_toArray, List.getElem_map]
    exact .unw⟩

/-- Both runs allocate an object of the same size, address word and bytes, none written: the world
    grows by the pair of the new ids, which are related pointers. -/
theorem StRel.allocObj_both (hs : StRel ρ st' st) (n addr : Nat) (fresh : List UInt8) :
    Inj.le ρ (ρ.extend st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh) ∧
    StRel (ρ.extend st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh)
      (st'.allocObj n addr fresh) (st.allocObj n addr fresh) ∧
    ValRel (ρ.extend st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh)
      (.ptr st'.blocks.size 0) (.ptr st.blocks.size 0) := by
  have hle := Inj.le_extend ρ st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh
  refine ⟨hle, ⟨hs.world, hs.heapReq, fun {x' y} hxy => ?_⟩, .ptr ?_⟩
  · rw [Inj.extend_map] at hxy
    by_cases hx : x' = st'.blocks.size
    · rw [ite_eq_left hx] at hxy
      obtain rfl := Option.some.inj hxy
      subst hx
      exact ⟨_, _, by rw [H.allocObj_get?, ite_eq_left rfl],
        by rw [H.allocObj_get?, ite_eq_left rfl], BlockRel.freshObj n addr fresh⟩
    · rw [ite_eq_right hx] at hxy
      obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hxy
      have h1 := hs.lt_left hxy
      have h2 := hs.lt_right hxy
      exact ⟨blk', blk, by rw [H.allocObj_get?, ite_eq_right (by omega)]; exact h',
        by rw [H.allocObj_get?, ite_eq_right (by omega)]; exact h, hb.mono hle⟩
  · rw [Inj.extend_map, ite_eq_left rfl]

/-- Only the output allocates: the states stay related at the same world. -/
theorem StRel.alloc_left (hs : StRel ρ st' st) (k : H.BlockKind) (n addr : Nat)
    (fresh : List UInt8) : StRel ρ (st'.alloc k n addr fresh) st := by
  refine ⟨hs.world, hs.heapReq, fun {x' y} hxy => ?_⟩
  obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hxy
  have h1 := hs.lt_left hxy
  exact ⟨blk', blk, by rw [H.alloc_get?, ite_eq_right (by omega)]; exact h', h, hb⟩

/-- Only the input allocates: the states stay related at the same world. -/
theorem StRel.alloc_right (hs : StRel ρ st' st) (k : H.BlockKind) (n addr : Nat)
    (fresh : List UInt8) : StRel ρ st' (st.alloc k n addr fresh) := by
  refine ⟨hs.world, hs.heapReq, fun {x' y} hxy => ?_⟩
  obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hxy
  have h2 := hs.lt_right hxy
  exact ⟨blk', blk, h', by rw [H.alloc_get?, ite_eq_right (by omega)]; exact h, hb⟩

/-- The output allocates a scratch block and writes it, as `keccak_words` does: the new block's
    id is outside the domain of `ρ`, so the states stay related at the same world. -/
theorem StRel.alloc_write_left (hs : StRel ρ st' st) (k : H.BlockKind) (n addr o : Nat)
    (fresh : List UInt8) (cs : List H.MByte) :
    StRel ρ ((st'.alloc k n addr fresh).write (.at st'.blocks.size o) cs) st :=
  (hs.alloc_left k n addr fresh).write_unmapped_left hs.dom_fresh o cs

/-- The input allocates a block no output block maps to and writes it (a dead `alloca`): the
    states stay related at the same world. -/
theorem StRel.alloc_write_right (hs : StRel ρ st' st) (k : H.BlockKind) (n addr o : Nat)
    (fresh : List UInt8) (cs : List H.MByte) :
    StRel ρ st' ((st.alloc k n addr fresh).write (.at st.blocks.size o) cs) :=
  (hs.alloc_right k n addr fresh).write_unmapped_right hs.rng_fresh o cs

end mem

variable {ρ : Inj} {st' st : H.State}

/-- A binary operation with a pointer keeps its origin, related. -/
theorem ptrBin_rel {b' b : Nat} (hm : ρ.map b' = some b) (op : BinOp) (o k : Nat) (pf : Bool) :
    ORel (ValRel ρ) (H.ptrBin op b' o k pf) (H.ptrBin op b o k pf) := by
  cases op <;> simp only [H.ptrBin] <;>
    first
    | exact .none
    | exact .some (.ptr hm)
    | (split <;> first | exact .none | exact .some (.ptr hm))

theorem ptrBin_getD_rel {b' b : Nat} (hm : ρ.map b' = some b) (op : BinOp) (o k : Nat) (pf : Bool)
    (n : Nat) :
    ValRel ρ ((H.ptrBin op b' o k pf).getD (.int 256 n)) ((H.ptrBin op b o k pf).getD (.int 256 n)) := by
  have h := ptrBin_rel hm op o k pf
  generalize H.ptrBin op b' o k pf = r' at h ⊢
  generalize H.ptrBin op b o k pf = r at h ⊢
  cases h with
  | none => exact .int
  | some hv => exact hv

/-- A binary operation of related operands, in related states, gives related values: the words
    and widths are those of the input's, and a pointer result keeps a related origin. -/
theorem binVal_rel (hs : StRel ρ st' st) (op : BinOp) {x' x y' y : H.Val} (hx : ValRel ρ x' x)
    (hy : ValRel ρ y' y) {v' : H.Val} (h : H.binVal st' op x' y' = some v') :
    ∃ v, H.binVal st op x y = some v ∧ ValRel ρ v' v := by
  have wx := hx.word_eq hs
  have wy := hy.word_eq hs
  have bx := hx.bits_eq
  have by' := hy.bits_eq
  unfold H.binVal at h ⊢
  rw [bx, by'] at h
  split at h
  · cases h
  · rename_i hg
    rw [ite_eq_right hg]
    cases hx with
    | int =>
      cases hy with
      | int =>
        simp only [] at h ⊢
        cases h
        exact ⟨_, rfl, .int⟩
      | ptr hm =>
        simp only [] at h ⊢
        rw [wy] at h
        cases h
        exact ⟨_, rfl, ptrBin_getD_rel hm op _ _ false _⟩
      | agg _ => cases h
      | cref => cases h
    | ptr hm =>
      cases hy with
      | int =>
        simp only [] at h ⊢
        rw [wx] at h
        cases h
        exact ⟨_, rfl, ptrBin_getD_rel hm op _ _ true _⟩
      | ptr hm' =>
        simp only [] at h ⊢
        rw [wx, wy] at h
        cases h
        exact ⟨_, rfl, .int⟩
      | agg _ => cases h
      | cref => cases h
    | agg _ => cases h
    | cref => cases h

/-- A cast of a related operand gives a related value. -/
theorem castVal_rel (hs : StRel ρ st' st) (op : CastOp) {x' x : H.Val} (hx : ValRel ρ x' x)
    (ty : Ty) {v' : H.Val} (h : H.castVal st' op x' ty = some v') :
    ∃ v, H.castVal st op x ty = some v ∧ ValRel ρ v' v := by
  have wx := hx.word_eq hs
  unfold H.castVal at h ⊢
  by_cases hv : H.Ty.value ty = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hx with
    | int =>
      simp only [H.State.word, H.Val.word] at h ⊢
      cases ty with
      | int n =>
        by_cases hn : n = 256
        · subst hn
          cases op <;> simp only [] at h ⊢ <;> (cases h; exact ⟨_, rfl, .int⟩)
        · cases op <;> simp at h ⊢ <;> (subst h; exact .int)
      | ptr p => cases op <;> simp only [] at h ⊢ <;> (cases h; exact ⟨_, rfl, .int⟩)
      | _ => simp [H.Ty.value] at hv
    | ptr hm =>
      cases ty with
      | int n =>
        by_cases hn : n = 256
        · subst hn
          cases op <;> simp [H.Val.bits, wx] at h ⊢ <;>
            first | (subst h; exact .int) | (subst h; exact .ptr hm)
        · cases op <;> simp [hn, H.Val.bits, wx] at h ⊢ <;> (subst h; exact .int)
      | ptr p =>
        cases op <;> simp [H.Val.bits, wx] at h ⊢ <;>
          first | (subst h; exact .int) | (subst h; exact .ptr hm)
      | _ => simp [H.Ty.value] at hv
    | agg _ => cases op <;> cases ty <;> simp at h
    | cref => cases op <;> cases ty <;> simp at h
  · simp [hv] at h


/-! ## Results of instructions -/

/-- The output's result of an instruction against the input's: the same exit, `ub`, or values and
    states related.  An output that is stuck or diverges has no run in H, so it relates to
    anything. -/
def IResRel (ρ : Inj) : H.IRes → H.IRes → Prop
  | .ok vs' st', .ok vs st => List.Forall₂ (ValRel ρ) vs' vs ∧ StRel ρ st' st
  | .exit e', .exit e => e' = e
  | .ub, .ub => True
  | .stuck _, _ => True
  | .diverge, _ => True
  | _, _ => False

/-- Replacing the world of related states keeps them related. -/
theorem StRel.setWorld (hs : StRel ρ st' st) (w : World) :
    StRel ρ { st' with world := w } { st with world := w } :=
  ⟨rfl, hs.heapReq, hs.blocks⟩

/-- An access that is `ub` in the output is `ub` in the input. -/
theorem StRel.range_none (hs : StRel ρ st' st) {a' a : H.Val} (ha : ValRel ρ a' a) {len : Nat}
    (h : st'.range a' len = none) : st.range a len = none := by
  have := hs.range_rel ha len
  rw [h] at this
  generalize st.range a len = r at this ⊢
  cases this
  rfl

/-- An access that resolves in the output resolves in the input, to a related range. -/
theorem StRel.range_some (hs : StRel ρ st' st) {a' a : H.Val} (ha : ValRel ρ a' a) {len : Nat}
    {r' : H.Range} (h : st'.range a' len = some r') :
    ∃ r, st.range a len = some r ∧ RangeRel ρ r' r := by
  have := hs.range_rel ha len
  rw [h] at this
  generalize st.range a len = r at this ⊢
  cases this with
  | some hr => exact ⟨_, rfl, hr⟩

/-- A computation of the model library on the world, from related states, runs the same, and its
    continuations are related. -/
theorem liftFe_rel {I : ExecutionEnv} (hs : StRel ρ st' st) {α : Type} (m : FeM α)
    (k' k : α → H.State → H.IRes)
    (hk : ∀ a w, IResRel ρ (k' a { st' with world := w }) (k a { st with world := w })) :
    IResRel ρ (H.liftFe I st' m k') (H.liftFe I st m k) := by
  unfold H.liftFe
  rw [hs.world]
  cases hm : m.exec I st.world with
  | none => trivial
  | some r =>
    cases r with
    | error e => rfl
    | ok p => exact hk p.1 p.2

/-- A message call of related states and ranges reads the same input bytes. -/
theorem callH_rel {I : ExecutionEnv} (hs : StRel ρ st' st) {ar' ar rr' rr : H.Range}
    (har : RangeRel ρ ar' ar) (hrr : RangeRel ρ rr' rr) (al : Nat) (rl : UInt256)
    (fe : ByteArray → FeM (UInt256 × ByteArray)) :
    IResRel ρ (H.callH I st' ar' al rr' rl fe) (H.callH I st ar al rr rl fe) := by
  unfold H.callH
  rw [hs.bytes_eq har al]
  exact liftFe_rel hs _ _ _ fun a w =>
    ⟨.cons .int .nil, ((hs.setWorld w).writeBytes hrr _)⟩

/-- The values of the machine IR's interpreter that H admits are integers, related to
    themselves. -/
theorem forall₂_ofSonatina : ∀ (l : List Sonatina.Val) {vs : List H.Val},
    l.mapM H.ofSonatina = some vs → List.Forall₂ (ValRel ρ) vs vs
  | [], vs, h => by
    simp at h
    subst h
    exact .nil
  | x :: t, vs, h => by
    rw [List.mapM_cons] at h
    cases x with
    | agg a => simp [H.ofSonatina] at h
    | int bits v =>
      simp only [H.ofSonatina] at h
      rcases hr : t.mapM H.ofSonatina with _ | ws
      · simp [hr] at h
      · simp [hr] at h
        subst h
        exact .cons .int (forall₂_ofSonatina t hr)

/-- A load that is `ub` in the output is `ub` in the input. -/
theorem StRel.load_none (hs : StRel ρ st' st) {b' b : Nat} (hm : ρ.map b' = some b) {o : Nat}
    {ty : Ty} (h : st'.load b' o ty = none) : st.load b o ty = none := by
  have := hs.load_rel hm o ty
  rw [h] at this
  generalize st.load b o ty = r at this ⊢
  cases this
  rfl

/-- A load that succeeds in the output succeeds in the input, with a related value. -/
theorem StRel.load_some (hs : StRel ρ st' st) {b' b : Nat} (hm : ρ.map b' = some b) {o : Nat}
    {ty : Ty} {v' : H.Val} (h : st'.load b' o ty = some v') :
    ∃ v, st.load b o ty = some v ∧ ValRel ρ v' v := by
  have := hs.load_rel hm o ty
  rw [h] at this
  generalize st.load b o ty = r at this ⊢
  cases this with
  | some hv => exact ⟨_, rfl, hv⟩

set_option hygiene false in
/-- Split the first `match` of the goal on `State.range`, relating the input's by `hs` and `h`
    (`ValRel` of the addresses): `n` is the relation of the resolved ranges. -/
local macro "rsplit " h:term " with " n:ident : tactic =>
  `(tactic| (split
             rotate_left
             next hr =>
               rw [StRel.range_none hs $h hr]
               dsimp only
               exact True.intro
             rename_i r' hr
             obtain ⟨r, hr', $n⟩ := StRel.range_some hs $h hr
             rw [hr']
             dsimp only))

set_option hygiene false in
/-- The same for `State.load` at related blocks `hm`: `n` is the relation of the values. -/
local macro "lsplit " hm:term " with " n:ident : tactic =>
  `(tactic| (split
             rotate_left
             next hr =>
               rw [StRel.load_none hs $hm hr]
               dsimp only
               exact True.intro
             rename_i v' hr
             obtain ⟨v, hr', $n⟩ := StRel.load_some hs $hm hr
             rw [hr']
             dsimp only))

/-- The result of an instruction that gives related values in related states. -/
theorem IResRel.ok {vs' vs : List H.Val} {s' s : H.State}
    (h1 : List.Forall₂ (ValRel ρ) vs' vs) (h2 : StRel ρ s' s) :
    IResRel ρ (.ok vs' s') (.ok vs s) := ⟨h1, h2⟩

/-- An EVM operation of related operands, in related states, ends related: every memory access
    resolves in both, reads the same bytes, and writes related cells. -/
theorem evmH_rel {I : ExecutionEnv} (hs : StRel ρ st' st) (op : EvmOp) {args' args : List H.Val}
    (ha : List.Forall₂ (ValRel ρ) args' args) :
    IResRel ρ (H.evmH I st' op args') (H.evmH I st op args) := by
  have hlen := ha.length_eq
  have huw := forall₂_uword_eq hs ha
  have hws : ∀ {x' x : H.Val}, ValRel ρ x' x → st'.word x' = st.word x := fun h => h.word_eq hs
  have huws : ∀ {x' x : H.Val}, ValRel ρ x' x → st'.uword x' = st.uword x :=
    fun h => h.uword_eq hs
  unfold H.evmH
  simp only [hlen]
  by_cases hari : (Option.map (fun x => x.1) op.arity != some args.length) = true
  · simp only [hari, ↓reduceIte]
    trivial
  simp only [hari, Bool.false_eq_true, ↓reduceIte]
  by_cases hmf : op.memFree = true
  · simp only [hmf, ↓reduceIte]
    rw [huw]
    refine liftFe_rel hs _ _ _ fun vals w => ?_
    rcases hv : vals.mapM H.ofSonatina with _ | vs
    · simp only
      trivial
    · simp only
      exact IResRel.ok (forall₂_ofSonatina vals hv) (hs.setWorld w)
  simp only [hmf, Bool.false_eq_true, ↓reduceIte]
  cases op with
  | mload =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, ha⟩⟩ <;> dsimp only <;> try exact True.intro
    rsplit h1 with hrr
    cases hrr with
    | empty => exact True.intro
    | «at» hm =>
      dsimp only
      lsplit hm with hv
      exact IResRel.ok (.cons hv .nil) hs
  | mstore =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ha⟩⟩⟩ <;> dsimp only <;> try exact True.intro
    rsplit h1 with hrr
    exact IResRel.ok .nil (hs.write hrr h2.cells)
  | mstore8 =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ha⟩⟩⟩ <;> dsimp only <;> try exact True.intro
    rsplit h1 with hr
    rw [hws h2]
    exact IResRel.ok .nil (hs.writeBytes hr _)
  | keccak256 =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ha⟩⟩⟩ <;> dsimp only <;> try exact True.intro
    rw [hws h2]
    rsplit h1 with hr
    rw [hs.bytes_eq hr]
    exact IResRel.ok (.cons .int .nil) hs
  | mcopy =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, ha⟩⟩⟩⟩ <;> dsimp only <;> try exact True.intro
    rw [hws h3]
    rsplit h1 with hrd
    rsplit h2 with hrs
    exact IResRel.ok .nil (hs.write hrd (forall₂_init (hs.cells_rel hrs _)))
  | log k =>
    rcases ha with _ | ⟨hp, _ | ⟨hl, htop⟩⟩ <;> dsimp only <;> try exact True.intro
    split
    · rfl
    · rw [hws hl]
      rsplit hp with hr
      rw [hs.bytes_eq hr, forall₂_uword_eq hs htop]
      exact liftFe_rel hs _ _ _ fun _ w => IResRel.ok .nil (hs.setWorld w)
  | calldataCopy =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, ha⟩⟩⟩⟩ <;> dsimp only <;> try exact True.intro
    rw [hws h2, hws h3]
    rsplit h1 with hr
    exact IResRel.ok .nil (hs.writeBytes hr _)
  | codeCopy =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, ha⟩⟩⟩⟩ <;> dsimp only <;> try exact True.intro
    rw [hws h2, hws h3]
    rsplit h1 with hr
    exact IResRel.ok .nil (hs.writeBytes hr _)
  | extCodeCopy =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, ha⟩⟩⟩⟩⟩ <;> dsimp only <;>
      try exact True.intro
    rw [hws h3, hws h4, huws h1, hs.world]
    rsplit h2 with hr
    exact IResRel.ok .nil (hs.writeBytes hr _)
  | returnDataCopy =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, ha⟩⟩⟩⟩ <;> dsimp only <;> try exact True.intro
    rw [hws h2, hws h3, hs.world]
    split
    · rfl
    · rsplit h1 with hr
      exact IResRel.ok .nil (hs.writeBytes hr _)
  | create =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, ha⟩⟩⟩⟩ <;> dsimp only <;> try exact True.intro
    split
    · rfl
    · rw [hws h3]
      split
      · exact True.intro
      · rsplit h2 with hr
        rw [hs.bytes_eq hr, huws h1]
        exact liftFe_rel hs _ _ _ fun a w => IResRel.ok (.cons .int .nil) (hs.setWorld w)
  | create2 =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, ha⟩⟩⟩⟩⟩ <;> dsimp only <;>
      try exact True.intro
    split
    · rfl
    · rw [hws h3]
      split
      · exact True.intro
      · rsplit h2 with hr
        rw [hs.bytes_eq hr, huws h1, huws h4]
        exact liftFe_rel hs _ _ _ fun a w => IResRel.ok (.cons .int .nil) (hs.setWorld w)
  | call =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | ⟨h8, ha⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      dsimp only <;> try exact True.intro
    rw [huws h3]
    split
    · rfl
    · rw [hws h5, hws h7, huws h1, huws h2, huws h7]
      rsplit h4 with har
      rsplit h6 with hrr
      exact callH_rel hs har hrr _ _ _
  | staticCall =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, ha⟩⟩⟩⟩⟩⟩⟩ <;>
      dsimp only <;> try exact True.intro
    rw [hws h4, hws h6, huws h1, huws h2, huws h6]
    rsplit h3 with har
    rsplit h5 with hrr
    exact callH_rel hs har hrr _ _ _
  | delegateCall =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, ha⟩⟩⟩⟩⟩⟩⟩ <;>
      dsimp only <;> try exact True.intro
    rw [hws h4, hws h6, huws h1, huws h2, huws h6]
    rsplit h3 with har
    rsplit h5 with hrr
    exact callH_rel hs har hrr _ _ _
  | callCode =>
    rcases ha with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | ⟨h8, ha⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      dsimp only <;> try exact True.intro
    rw [hws h5, hws h7, huws h1, huws h2, huws h3, huws h7]
    rsplit h4 with har
    rsplit h6 with hrr
    exact callH_rel hs har hrr _ _ _
  | msize =>
    dsimp only
    trivial
  | _ => exact absurd rfl hmf


/-! ## Instructions -/

/-- Environments where the output binds less, each of its values related to the input's. -/
def EnvRel (ρ : Inj) (e' e : H.HEnv) : Prop :=
  ∀ (k : Nat) (v' : H.Val), e'[k]? = some v' → ∃ v, e[k]? = some v ∧ ValRel ρ v' v

/-- An operand evaluates, in an environment where the output binds less, to a related value. -/
theorem evalOp_rel {e' e : H.HEnv} (he : EnvRel ρ e' e) {o : Operand} {v' : H.Val}
    (h : H.evalOp e' o = some v') : ∃ v, H.evalOp e o = some v ∧ ValRel ρ v' v := by
  cases o with
  | var k => exact he k v' h
  | imm bits value =>
    simp only [H.evalOp, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, .int⟩

/-- The operands of a list evaluate to related values. -/
theorem mapM_evalOp_rel {e' e : H.HEnv} (he : EnvRel ρ e' e) :
    ∀ (os : List Operand) {vs' : List H.Val}, os.mapM (H.evalOp e') = some vs' →
      ∃ vs, os.mapM (H.evalOp e) = some vs ∧ List.Forall₂ (ValRel ρ) vs' vs
  | [], vs', h => by
    simp at h
    subst h
    exact ⟨[], rfl, .nil⟩
  | o :: os, vs', h => by
    rw [List.mapM_cons] at h
    rcases ha : H.evalOp e' o with _ | v'
    · rw [ha] at h
      simp at h
    rcases hl : os.mapM (H.evalOp e') with _ | ws'
    · rw [ha, hl] at h
      simp at h
    rw [ha, hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨v, hv, hr⟩ := evalOp_rel he ha
    obtain ⟨ws, hws, hrs⟩ := mapM_evalOp_rel he os hl
    exact ⟨v :: ws, by rw [List.mapM_cons, hv, hws]; rfl, .cons hr hrs⟩

/-- The offset of a `gep` reads its indices by word, so it is the same for related indices. -/
theorem gepOffset_rel (hs : StRel ρ st' st) (structs : List (String × List Ty))
    {is' is : List H.Val} (h : List.Forall₂ (ValRel ρ) is' is) :
    ∀ ty, H.gepOffset structs st'.word ty is' = H.gepOffset structs st.word ty is := by
  induction h with
  | nil => intro ty; cases ty <;> rfl
  | cons hv _ ih =>
    intro ty
    cases ty <;> simp only [H.gepOffset, hv.word_eq hs, ih]


/-- Related lists of values are scalar together. -/
theorem forall₂_all_isScalar {vs' vs : List H.Val} (h : List.Forall₂ (ValRel ρ) vs' vs) :
    vs'.all H.Val.isScalar = vs.all H.Val.isScalar := by
  induction h with
  | nil => rfl
  | cons hv _ ih => simp only [List.all_cons, hv.isScalar_eq, ih]

/-- Related values are indices together, and the same one. -/
theorem ValRel.nonnegIdx_eq {v' v : H.Val} (h : ValRel ρ v' v) : v'.nonnegIdx = v.nonnegIdx := by
  cases h <;> rfl

theorem forall₂_nonnegIdx {vs' vs : List H.Val} (h : List.Forall₂ (ValRel ρ) vs' vs) :
    vs'.mapM H.Val.nonnegIdx = vs.mapM H.Val.nonnegIdx := by
  induction h with
  | nil => rfl
  | cons hv _ ih => simp only [List.mapM_cons, hv.nonnegIdx_eq, ih]

/-! ## Constant data -/

/-- A list of values each of which is related to itself, from a function that gives such values. -/
theorem mapM_valsRel {α : Type} {f : α → Option H.Val} (hf : ∀ a v, f a = some v → ValRel ρ v v) :
    ∀ (l : List α) (vs : List H.Val), l.mapM f = some vs → ValsRel ρ vs vs := by
  intro l
  induction l with
  | nil =>
    intro vs h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .nil
  | cons a l ih =>
    intro vs h
    rw [List.mapM_cons] at h
    cases h1 : f a with
    | none => simp [h1] at h
    | some v =>
      cases h2 : l.mapM f with
      | none => simp [h1, h2] at h
      | some vs' =>
        simp [h1, h2] at h
        subst h
        exact .cons (hf a v h1) (ih vs' h2)

/-- An integer leaf's value is related to itself. -/
theorem ginitToVal_int_valRel {structs : List (String × List Ty)} {fuel bits : Nat} {n : Int}
    {v : H.Val} (h : H.ginitToVal structs fuel (.int bits) (.int n) = some v) : ValRel ρ v v := by
  have h2 : (if H.widths.contains bits && intFits bits n then some (H.Val.int bits (wrap bits n))
      else none) = some v := by
    cases fuel <;> exact h
  split at h2
  · cases h2; exact ValRel.int
  · cases h2

/-- The value of a constant initializer holds no pointer: it is related to itself, under any
    injection. -/
theorem ginitToVal_valRel (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) (init : GInit) (v : H.Val), H.ginitToVal structs fuel ty init = some v →
      ValRel ρ v v := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty init v h
    cases ty <;> cases init <;> first | exact ginitToVal_int_valRel h | (simp [H.ginitToVal] at h)
  | succ fuel ih =>
    intro ty init v h
    cases ty with
    | int bits =>
      cases init with
      | int n => exact ginitToVal_int_valRel h
      | _ => simp [H.ginitToVal] at h
    | array elem len =>
      cases init with
      | array items =>
        have h' : (if items.length == len then
            H.Val.agg <$> items.mapM (H.ginitToVal structs fuel elem) else none) = some v := h
        split at h'
        · cases hm : items.mapM (H.ginitToVal structs fuel elem) with
          | none => simp [hm] at h'
          | some vs =>
            simp [hm] at h'
            subst h'
            exact ValRel.agg (mapM_valsRel (fun a w hw => ih elem a w hw) items vs hm)
        · cases h'
      | _ => simp [H.ginitToVal] at h
    | struct name =>
      cases init with
      | struct fields =>
        have h' : (do
            let ftys ← structs.lookup name
            if ftys.length == fields.length then
              H.Val.agg <$> (ftys.zip fields).mapM fun (t, g) => H.ginitToVal structs fuel t g
            else none) = some v := h
        cases hl : structs.lookup name with
        | none => simp [hl] at h'
        | some ftys =>
          simp only [hl] at h'
          have h'' : (if (ftys.length == fields.length) = true then
              H.Val.agg <$> List.mapM (fun x => H.ginitToVal structs fuel x.1 x.2) (ftys.zip fields)
            else none) = some v := h'
          split at h''
          · cases hm : List.mapM (fun x => H.ginitToVal structs fuel x.1 x.2) (ftys.zip fields) with
            | none => simp [hm] at h''
            | some vs =>
              simp [hm] at h''
              subst h''
              exact ValRel.agg (mapM_valsRel (fun a w hw => ih a.1 a.2 w hw) _ vs hm)
          · cases h''
      | _ => simp [H.ginitToVal] at h
    | _ => cases init <;> simp [H.ginitToVal] at h

/-! ## Aggregates -/

theorem ORel.bind' {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {a' : Option α}
    {a : Option β} (h : ORel R a' a) {f' : α → Option γ} {f : β → Option δ}
    (hf : ∀ x' x, R x' x → ORel S (f' x') (f x)) : ORel S (a'.bind f') (a.bind f) := by
  cases h with
  | none => exact .none
  | some hr => exact hf _ _ hr

theorem ORel.map' {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {a' : Option α}
    {a : Option β} (h : ORel R a' a) {f' : α → γ} {f : β → δ}
    (hf : ∀ x' x, R x' x → S (f' x') (f x)) : ORel S (a'.map f') (a.map f) := by
  cases h with
  | none => exact .none
  | some hr => exact .some (hf _ _ hr)

theorem ValsRel.append {ρ : Inj} :
    ∀ {as' as bs' bs : List H.Val}, ValsRel ρ as' as → ValsRel ρ bs' bs →
      ValsRel ρ (as' ++ bs') (as ++ bs)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hv hs, h => .cons hv (ValsRel.append hs h)

/-- The field of an aggregate at an index, in related aggregates. -/
theorem ValsRel.getElem?_rel {ρ : Inj} :
    ∀ {fs' fs : List H.Val}, ValsRel ρ fs' fs → ∀ k : Nat, ORel (ValRel ρ) fs'[k]? fs[k]?
  | _, _, .nil, _ => .none
  | _, _, .cons hv _, 0 => .some hv
  | _, _, .cons _ hs, k + 1 => by
    simp only [List.getElem?_cons_succ]
    exact ValsRel.getElem?_rel hs k

theorem zeroOf_rel (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) {z : H.Val}, H.Val.zeroOf structs fuel ty = some z → ValRel ρ z z := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty z h
    cases ty <;> simp [H.Val.zeroOf] at h
    all_goals first
      | (obtain ⟨_, rfl⟩ := h; exact .int)
      | (subst h; exact .int)
  | succ fuel ih =>
    have hm : ∀ (tys : List Ty) (zs : List H.Val),
        tys.mapM (fun t => H.Val.zeroOf structs fuel t) = some zs → ValsRel ρ zs zs := by
      intro tys
      induction tys with
      | nil => intro zs h; simp at h; subst h; exact .nil
      | cons t ts ihts =>
        intro zs h
        simp only [List.mapM_cons] at h
        rcases hz : H.Val.zeroOf structs fuel t with _ | z1
        · simp [hz] at h
        · rcases hr : ts.mapM (fun t => H.Val.zeroOf structs fuel t) with _ | zs1
          · simp [hz, hr] at h
          · simp [hz, hr] at h
            subst h
            exact .cons (ih t hz) (ihts zs1 hr)
    intro ty z h
    cases ty with
    | int n =>
      simp only [H.Val.zeroOf] at h
      split at h
      · cases h; exact .int
      · cases h
    | ptr t | objRef t => simp only [H.Val.zeroOf, Option.some.injEq] at h; subst h; exact .int
    | enum name => simp [H.Val.zeroOf] at h
    | struct name =>
      rcases hl : structs.lookup name with _ | tys
      · simp [H.Val.zeroOf, hl] at h
      · rcases hz : tys.mapM (fun t => H.Val.zeroOf structs fuel t) with _ | zs
        · simp [H.Val.zeroOf, hl, hz] at h
        · simp [H.Val.zeroOf, hl, hz] at h
          subst h
          exact .agg (hm tys zs hz)
    | array elem len =>
      rcases hz : H.Val.zeroOf structs fuel elem with _ | z1
      · simp [H.Val.zeroOf, hz] at h
      · simp [H.Val.zeroOf, hz] at h
        subst h
        have hrep : ∀ k, ValsRel ρ (List.replicate k z1) (List.replicate k z1) := fun k => by
          induction k with
          | zero => exact .nil
          | succ k ihk => exact .cons (ih elem hz) ihk
        exact .agg (hrep len)
    | unit => simp [H.Val.zeroOf] at h
    | constRef t => simp [H.Val.zeroOf] at h

theorem evalAggArg_rel (c : H.Ctx) {e' e : H.HEnv} (he : EnvRel ρ e' e) {a : H.AggArg} {v' : H.Val}
    (h : H.evalAggArg c e' a = some v') : ∃ v, H.evalAggArg c e a = some v ∧ ValRel ρ v' v := by
  cases a with
  | op o => exact evalOp_rel he h
  | zero ty =>
    obtain ⟨hv, ho, hz⟩ := H.evalAggArg_zero_some h
    exact ⟨v', H.evalAggArg_zero_of hv ho hz, zeroOf_rel c.structs _ _ hz⟩

theorem mapM_evalAggArg_rel (c : H.Ctx) {e' e : H.HEnv} (he : EnvRel ρ e' e) :
    ∀ (as : List H.AggArg) {vs' : List H.Val}, as.mapM (H.evalAggArg c e') = some vs' →
      ∃ vs, as.mapM (H.evalAggArg c e) = some vs ∧ List.Forall₂ (ValRel ρ) vs' vs
  | [], vs', h => by
    simp at h
    subst h
    exact ⟨[], rfl, .nil⟩
  | a :: as, vs', h => by
    rw [List.mapM_cons] at h
    rcases ha : H.evalAggArg c e' a with _ | v'
    · rw [ha] at h
      simp at h
    rcases hl : as.mapM (H.evalAggArg c e') with _ | ws'
    · rw [ha, hl] at h
      simp at h
    rw [ha, hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨v, hv, hr⟩ := evalAggArg_rel c he ha
    obtain ⟨ws, hws, hrs⟩ := mapM_evalAggArg_rel c he as hl
    exact ⟨v :: ws, by rw [List.mapM_cons, hv, hws]; rfl, .cons hr hrs⟩

/-- Pairs of a loaded value and the bytes it spans, related. -/
def LoadRel (ρ : Inj) (p' p : H.Val × Nat) : Prop := ValRel ρ p'.1 p.1 ∧ p'.2 = p.2

/-- The accumulator of `State.loadTy`'s fold, related. -/
def AccRel (ρ : Inj) (a' a : List H.Val × Nat) : Prop := ValsRel ρ a'.1 a.1 ∧ a'.2 = a.2

theorem foldlM_accRel {α : Type} (f' f : List H.Val × Nat → α → Option (List H.Val × Nat))
    (hf : ∀ acc' acc x, AccRel ρ acc' acc → ORel (AccRel ρ) (f' acc' x) (f acc x)) :
    ∀ (l : List α) (acc' acc : List H.Val × Nat), AccRel ρ acc' acc →
      ORel (AccRel ρ) (l.foldlM f' acc') (l.foldlM f acc)
  | [], acc', acc, h => by
    simp only [List.foldlM_nil]
    exact .some h
  | x :: l, acc', acc, h => by
    simp only [List.foldlM_cons]
    exact (hf acc' acc x h).bind' fun a1' a1 h1 => foldlM_accRel f' f hf l a1' a1 h1

theorem ORel.bind_same {α γ δ : Type} {S : γ → δ → Prop} (a : Option α) {f' : α → Option γ}
    {f : α → Option δ} (hf : ∀ x, ORel S (f' x) (f x)) : ORel S (a.bind f') (a.bind f) := by
  cases a with
  | none => exact .none
  | some x => exact hf x

/-- A typed load from related blocks and offsets is `ub` in the output exactly when it is in the
    input, and gives related values (and the same size) otherwise. -/
theorem StRel.loadTy_rel (hs : StRel ρ st' st) (structs : List (String × List Ty)) {b' b : Nat}
    (hm : ρ.map b' = some b) :
    ∀ (fuel o : Nat) (ty : Ty),
      ORel (LoadRel ρ) (st'.loadTy structs b' fuel o ty) (st.loadTy structs b fuel o ty) := by
  intro fuel
  induction fuel with
  | zero =>
    intro o ty
    cases ty with
    | int n => exact (hs.load_rel hm o _).map' fun v' v hv => ⟨hv, rfl⟩
    | ptr t | objRef t => exact (hs.load_rel hm o _).map' fun v' v hv => ⟨hv, rfl⟩
    | _ => exact .none
  | succ fuel ih =>
    intro o ty
    cases ty with
    | int n => exact (hs.load_rel hm o _).map' fun v' v hv => ⟨hv, rfl⟩
    | ptr t | objRef t => exact (hs.load_rel hm o _).map' fun v' v hv => ⟨hv, rfl⟩
    | _ =>
      all_goals
        unfold H.State.loadTy
        refine ORel.bind_same _ fun tys => ?_
        refine (foldlM_accRel (ρ := ρ) _ _ (fun acc' acc t hacc => ?_) tys ([], 0) ([], 0)
          ⟨.nil, rfl⟩).bind' fun r' r hr => ?_
        · dsimp only
          have h1 := ih (o + acc.2) t
          rw [hacc.2]
          refine h1.bind' ?_
          rintro ⟨v', m'⟩ ⟨v, m⟩ ⟨hv, hmm⟩
          dsimp only at hv hmm ⊢
          exact .some ⟨ValsRel.append hacc.1 (.cons hv .nil), by simp [hmm]⟩
        · rcases r' with ⟨vs', n'⟩
          rcases r with ⟨vs, n⟩
          obtain ⟨hv, hn⟩ := hr
          exact .some ⟨.agg hv, hn⟩

set_option hygiene false in
/-- Split the first `match` of the goal on an operand's value, relating the input's by `he`, and
    the scalar guard after it, the same on both sides (an aggregate is stuck, in both). -/
local macro "osplit " n:ident : tactic =>
  `(tactic| (split
             rotate_left
             next hr => exact True.intro
             rename_i x' hx'
             obtain ⟨x, hx, $n⟩ := evalOp_rel he hx'
             rw [hx]
             dsimp only
             rw [ValRel.isScalar_eq $n]
             split
             rotate_left
             next hsc => exact True.intro))

set_option hygiene false in
/-- Split the first `match` of the goal on an option `pf` relates to the input's. -/
local macro "psplit " pf:term " with " n:ident : tactic =>
  `(tactic| (split
             rotate_left
             next _ => exact True.intro
             rename_i v' hv'
             obtain ⟨v, hv, $n⟩ := $pf hv'
             rw [hv]
             dsimp only))

/-- The tag of an enum object is read the same from related states and references. -/
theorem StRel.enumTagAt_rel (hs : StRel ρ st' st) (tb n : Nat) {x' x : H.Val} (hx : ValRel ρ x' x) :
    st'.enumTagAt tb n x' = st.enumTagAt tb n x := by
  unfold H.State.enumTagAt
  have hr := hs.range_rel hx 32
  revert hr
  generalize st'.range x' 32 = r1
  generalize st.range x 32 = r2
  intro hr
  cases hr with
  | none => rfl
  | some hrr =>
    cases hrr with
    | empty => rfl
    | «at» hm =>
      rename_i b' b o
      dsimp only
      rw [forall₂_all_written (hs.cellsAt_rel hm o 32)]
      split
      · have hl := hs.load_rel hm o (.int tb)
        revert hl
        generalize st'.load b' o (.int tb) = l1
        generalize st.load b o (.int tb) = l2
        intro hl
        cases hl with
        | none => rfl
        | some hv => cases hv <;> rfl
      · rfl

/-- Related enum values have the same tag and related fields of the active variant. -/
theorem ValRel.enumParts_rel {ρ : Inj} {v' v : H.Val} (h : ValRel ρ v' v) {bits t : Nat}
    {fs' : List H.Val} (hp : v'.enumParts = some (bits, t, fs')) :
    ∃ fs, v.enumParts = some (bits, t, fs) ∧ ValsRel ρ fs' fs := by
  cases h with
  | int => simp [H.Val.enumParts] at hp
  | ptr _ => simp [H.Val.enumParts] at hp
  | cref => simp [H.Val.enumParts] at hp
  | agg hs =>
    rcases hs with _ | ⟨h1, hs⟩
    · simp [H.Val.enumParts] at hp
    rcases hs with _ | ⟨h2, hs⟩
    · simp [H.Val.enumParts] at hp
    rcases hs with _ | ⟨h3, hs⟩
    · cases h1 with
      | int =>
        cases h2 with
        | agg hf =>
          simp [H.Val.enumParts] at hp
          obtain ⟨rfl, rfl, rfl⟩ := hp
          exact ⟨_, rfl, hf⟩
        | _ => simp [H.Val.enumParts] at hp
      | _ => simp [H.Val.enumParts] at hp
    · simp [H.Val.enumParts] at hp

/-! ## Cells and loads of types that hold an enum (E3b) -/

/-- A fold over related lists, for any accumulator. -/
theorem foldlM_forall₂ {α' α β δ : Type} {R : α' → α → Prop} {S : β → δ → Prop}
    (f' : β → α' → Option β) (f : δ → α → Option δ)
    (hf : ∀ a' a x' x, S a' a → R x' x → ORel S (f' a' x') (f a x)) :
    ∀ {l' : List α'} {l : List α}, List.Forall₂ R l' l → ∀ (a' : β) (a : δ), S a' a →
      ORel S (l'.foldlM f' a') (l.foldlM f a)
  | _, _, .nil, a', a, h => by simp only [List.foldlM_nil]; exact .some h
  | _, _, .cons hx hl, a', a, h => by
    simp only [List.foldlM_cons]
    exact (hf a' a _ _ h hx).bind' fun a1' a1 h1 => foldlM_forall₂ f' f hf hl a1' a1 h1

/-- The types and values of fields, paired, are related when the values are. -/
theorem forall₂_zip_vals {ρ : Inj} (tys : List Ty) :
    ∀ {fs' fs : List H.Val}, ValsRel ρ fs' fs →
      List.Forall₂ (fun (p' p : Ty × H.Val) => p'.1 = p.1 ∧ ValRel ρ p'.2 p.2) (tys.zip fs') (tys.zip fs)
  | _, _, .nil => by cases tys <;> exact .nil
  | _, _, .cons hv hs => by
    cases tys with
    | nil => exact .nil
    | cons t ts => exact .cons ⟨rfl, hv⟩ (forall₂_zip_vals ts hs)

/-- The result of a fold of cells: related cells, the same bytes left. -/
def CRel (ρ : Inj) (a' a : List H.MByte × List UInt8) : Prop :=
  List.Forall₂ (MByteRel ρ) a'.1 a.1 ∧ a'.2 = a.2

theorem cellsFold_rel {ρ : Inj} {f' f : Ty → H.Val → List UInt8 → Option (List H.MByte × List UInt8)}
    (hf : ∀ t v' v pad, ValRel ρ v' v → ORel (CRel ρ) (f' t v' pad) (f t v pad))
    (tys : List Ty) {fs' fs : List H.Val} (hfs : ValsRel ρ fs' fs) (pad : List UInt8) :
    ORel (CRel ρ) (H.cellsFold f' tys fs' pad) (H.cellsFold f tys fs pad) := by
  have hlen := hfs.toForall₂.length_eq
  unfold H.cellsFold
  by_cases h : tys.length = fs.length
  · have h' : tys.length = fs'.length := by rw [hlen]; exact h
    rw [if_pos h, if_pos h']
    refine foldlM_forall₂ _ _ ?_ (forall₂_zip_vals tys hfs) ([], pad) ([], pad) ⟨.nil, rfl⟩
    intro a' a x' x ha hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [hx1, ha.2]
    have key := hf x.1 x'.2 x.2 a.2 hx2
    refine key.bind' ?_
    intro r' r hr
    obtain ⟨c', rest'⟩ := r'
    obtain ⟨c, rest⟩ := r
    exact .some ⟨forall₂_append' ha.1 hr.1, hr.2⟩
  · have h' : ¬ tys.length = fs'.length := by rw [hlen]; exact h
    rw [if_neg h, if_neg h']
    exact .none

theorem ValRel.enumParts_orel {ρ : Inj} {v' v : H.Val} (h : ValRel ρ v' v) :
    ORel (fun (a' a : Nat × Nat × List H.Val) => a'.1 = a.1 ∧ a'.2.1 = a.2.1 ∧ ValsRel ρ a'.2.2 a.2.2)
      v'.enumParts v.enumParts := by
  cases h with
  | int => simp only [H.Val.enumParts]; exact .none
  | ptr _ => simp only [H.Val.enumParts]; exact .none
  | cref => simp only [H.Val.enumParts]; exact .none
  | agg hs =>
    rcases hs with _ | ⟨h1, hs⟩
    · simp only [H.Val.enumParts]; exact .none
    rcases hs with _ | ⟨h2, hs⟩
    · simp only [H.Val.enumParts]; exact .none
    rcases hs with _ | ⟨h3, hs⟩
    · cases h1 with
      | int =>
        cases h2 with
        | agg hf => simp only [H.Val.enumParts]; exact .some ⟨rfl, rfl, hf⟩
        | int => simp only [H.Val.enumParts]; exact .none
        | ptr _ => simp only [H.Val.enumParts]; exact .none
        | cref => simp only [H.Val.enumParts]; exact .none
      | ptr _ => simp only [H.Val.enumParts]; exact .none
      | agg _ => simp only [H.Val.enumParts]; exact .none
      | cref => simp only [H.Val.enumParts]; exact .none
    · simp only [H.Val.enumParts]; exact .none

/-- The cells of related values at a type, with the same padding bytes, are related. -/
theorem ValRel.cellsOf_rel (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) {v' v : H.Val}, ValRel ρ v' v → ∀ pad,
      ORel (CRel ρ) (H.Val.cellsOf structs fuel ty v' pad) (H.Val.cellsOf structs fuel ty v pad) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty v' v hv pad
    cases ty <;> first
      | (simp only [H.Val.cellsOf]; exact .some ⟨hv.cells, rfl⟩)
      | (simp only [H.Val.cellsOf]; exact .none)
  | succ fuel ih =>
    intro ty v' v hv pad
    cases ty with
    | int _ | ptr _ | objRef _ => simp only [H.Val.cellsOf]; exact .some ⟨hv.cells, rfl⟩
    | enum name =>
      unfold H.Val.cellsOf
      have ho := hv.enumParts_orel
      revert ho
      generalize v'.enumParts = e1
      generalize v.enumParts = e2
      intro ho
      cases ho with
      | none => exact .none
      | @some a' a hh =>
        obtain ⟨b', t', fs'⟩ := a'
        obtain ⟨b, t, fs⟩ := a
        obtain ⟨hb, ht', hfs⟩ := hh
        dsimp only at hb ht' hfs
        subst hb
        subst ht'
        refine ORel.bind_same _ fun p => ?_
        obtain ⟨tb, vs⟩ := p
        by_cases ht : t' < vs.length
        · simp only [ht, if_true]
          refine ORel.bind_same _ fun tys => ?_
          refine (cellsFold_rel (fun t v' v pad hv => ih t hv pad) tys hfs pad).bind' ?_
          rintro ⟨cs', rest'⟩ ⟨cs, rest⟩ ⟨hcs, hrest⟩
          dsimp only at hcs hrest
          subst hrest
          have hl : cs'.length = cs.length := hcs.length_eq
          refine ORel.bind_same _ fun total => ?_
          try dsimp only
          try simp only [hl]
          split
          · exact .some ⟨forall₂_append' (forall₂_append' (ValRel.cells (ValRel.int)) hcs)
              (forall₂_map_rel (MByteRel ρ) (fun x => H.MByte.unw x) (fun x => H.MByte.unw x)
                (fun _ => .unw) _), rfl⟩
          · exact .none
        · simp only [ht, if_false]
          exact .none
    | struct _ | array _ _ | unit | constRef _ =>
      all_goals
        unfold H.Val.cellsOf
        cases hv with
        | int => exact .none
        | ptr _ => exact .none
        | cref => exact .none
        | agg hs =>
          try dsimp only
          cases hF : Ty.fieldTys structs _ with
          | none => exact .none
          | some tys =>
            try dsimp only
            exact cellsFold_rel (fun t v' v pad hv => ih t hv pad) tys hs pad

/-- A load that demands the cells it reads to be written, from related blocks, is `ub` in the output
    exactly when it is in the input, and gives related values (and the same size) otherwise. -/
theorem StRel.loadV_rel (hs : StRel ρ st' st) (structs : List (String × List Ty)) {b' b : Nat}
    (hm : ρ.map b' = some b) :
    ∀ (fuel o : Nat) (ty : Ty),
      ORel (LoadRel ρ) (st'.loadV structs b' fuel o ty) (st.loadV structs b fuel o ty) := by
  intro fuel
  induction fuel with
  | zero =>
    intro o ty
    cases ty with
    | int n | ptr t | objRef t =>
      simp only [H.State.loadV]
      rw [forall₂_all_written (hs.cellsAt_rel hm o 32)]
      split
      · exact (hs.load_rel hm o _).map' fun v' v hv => ⟨hv, rfl⟩
      · exact .none
    | _ => simp only [H.State.loadV]; exact .none
  | succ fuel ih =>
    intro o ty
    cases ty with
    | int n | ptr t | objRef t =>
      simp only [H.State.loadV]
      rw [forall₂_all_written (hs.cellsAt_rel hm o 32)]
      split
      · exact (hs.load_rel hm o _).map' fun v' v hv => ⟨hv, rfl⟩
      · exact .none
    | enum name =>
      unfold H.State.loadV
      refine ORel.bind_same _ fun p => ?_
      obtain ⟨tb, vs⟩ := p
      refine (ih o (.int tb)).bind' ?_
      rintro ⟨tag', m'⟩ ⟨tag, m⟩ ⟨hv, hmm⟩
      try dsimp only at hv hmm
      cases hv with
      | @int bits t =>
        by_cases ht : t < vs.length
        · simp only [ht, if_true]
          refine ORel.bind_same _ fun tys => ?_
          refine (foldlM_accRel (ρ := ρ) _ _ (fun acc' acc t hacc => ?_) tys ([], 0) ([], 0)
            ⟨.nil, rfl⟩).bind' fun r' r hr => ?_
          · have h1 := ih (o + 32 + acc.2) t
            rw [hacc.2]
            refine h1.bind' ?_
            rintro ⟨v', m'⟩ ⟨v, m⟩ ⟨hv, hmm⟩
            dsimp only at hv hmm
            exact .some ⟨ValsRel.append hacc.1 (.cons hv .nil), by simp [hmm]⟩
          · rcases r' with ⟨vs', n'⟩
            rcases r with ⟨vs, n⟩
            obtain ⟨hv, hn⟩ := hr
            refine ORel.bind_same _ fun total => ?_
            exact .some ⟨.agg (.cons .int (.cons (.agg hv) .nil)), rfl⟩
        · simp only [ht, if_false]
          exact .none
      | ptr _ => exact .none
      | agg _ => exact .none
      | cref => exact .none
    | _ =>
      all_goals
        simp only [H.State.loadV]
        refine ORel.bind_same _ fun tys => ?_
        refine (foldlM_accRel (ρ := ρ) _ _ (fun acc' acc t hacc => ?_) tys ([], 0) ([], 0)
          ⟨.nil, rfl⟩).bind' fun r' r hr => ?_
        · try dsimp only
          have h1 := ih (o + acc.2) t
          rw [hacc.2]
          refine h1.bind' ?_
          rintro ⟨v', m'⟩ ⟨v, m⟩ ⟨hv, hmm⟩
          dsimp only at hv hmm ⊢
          exact .some ⟨ValsRel.append hacc.1 (.cons hv .nil), by simp [hmm]⟩
        · rcases r' with ⟨vs', n'⟩
          rcases r with ⟨vs, n⟩
          obtain ⟨hv, hn⟩ := hr
          exact .some ⟨.agg hv, hn⟩

/-- Every instruction other than `alloca`, `evm_malloc` and `call` (which the relation runs) of
    related environments and states ends related, at the same world: the output's result is
    stuck (it has no run), or the input's is the same exit or `ub`, or gives related values in
    related states. -/
theorem stepInst_rel (c : H.Ctx) (I : ExecutionEnv) (hs : StRel ρ st' st) {e' e : H.HEnv}
    (he : EnvRel ρ e' e) (i : H.HInst) :
    IResRel ρ (H.stepInst c I e' st' i) (H.stepInst c I e st i) := by
  cases i with
  | base i =>
    cases i with
    | bin bop a b =>
      simp only [H.stepInst]
      osplit hxr
      osplit hyr
      psplit binVal_rel hs bop hxr hyr with hvr
      exact IResRel.ok (.cons hvr .nil) hs
    | cmp cop a b =>
      simp only [H.stepInst]
      osplit hxr
      osplit hyr
      rw [hxr.bits_eq, hyr.bits_eq, hxr.word_eq hs, hyr.word_eq hs]
      split
      · exact IResRel.ok (.cons .int .nil) hs
      · exact True.intro
    | isZero a =>
      simp only [H.stepInst]
      osplit hxr
      rw [hxr.word_eq hs]
      exact IResRel.ok (.cons .int .nil) hs
    | not a =>
      simp only [H.stepInst]
      osplit hxr
      rw [hxr.bits_eq, hxr.word_eq hs]
      exact IResRel.ok (.cons .int .nil) hs
    | neg a =>
      simp only [H.stepInst]
      osplit hxr
      rw [hxr.bits_eq, hxr.word_eq hs]
      exact IResRel.ok (.cons .int .nil) hs
    | clz a =>
      simp only [H.stepInst]
      osplit hxr
      rw [hxr.bits_eq, hxr.word_eq hs]
      split
      · exact IResRel.ok (.cons .int .nil) hs
      · rfl
    | ctz a =>
      simp only [H.stepInst]
      osplit hxr
      rw [hxr.bits_eq, hxr.word_eq hs]
      split
      · exact IResRel.ok (.cons .int .nil) hs
      · rfl
    | ovf oop a b =>
      simp only [H.stepInst]
      osplit hxr
      osplit hyr
      rw [hxr.bits_eq, hyr.bits_eq, hxr.word_eq hs, hyr.word_eq hs]
      split
      · cases oop with
        | uaddo =>
          dsimp only
          psplit binVal_rel hs .add hxr hyr with hvr
          split <;> exact IResRel.ok (.cons hvr (.cons .int .nil)) hs
        | saddo =>
          dsimp only
          psplit binVal_rel hs .add hxr hyr with hvr
          split <;> exact IResRel.ok (.cons hvr (.cons .int .nil)) hs
        | usubo =>
          dsimp only
          psplit binVal_rel hs .sub hxr hyr with hvr
          split <;> exact IResRel.ok (.cons hvr (.cons .int .nil)) hs
        | ssubo =>
          dsimp only
          psplit binVal_rel hs .sub hxr hyr with hvr
          split <;> exact IResRel.ok (.cons hvr (.cons .int .nil)) hs
        | _ =>
          dsimp only
          exact IResRel.ok (.cons .int (.cons .int .nil)) hs
      · exact True.intro
    | sat sop a b ty =>
      simp only [H.stepInst]
      osplit hxr
      osplit hyr
      rw [hxr.word_eq hs, hyr.word_eq hs]
      split
      · split
        · exact IResRel.ok (.cons .int .nil) hs
        · exact True.intro
      · exact True.intro
    | cast cop a ty =>
      simp only [H.stepInst]
      osplit hxr
      psplit castVal_rel hs cop hxr ty with hvr
      exact IResRel.ok (.cons hvr .nil) hs
    | select cnd a b =>
      simp only [H.stepInst]
      osplit hcr
      osplit har
      osplit hbr
      rw [hcr.word_eq hs]
      split
      · exact IResRel.ok (.cons har .nil) hs
      · exact IResRel.ok (.cons hbr .nil) hs
    | evm eop args =>
      simp only [H.stepInst]
      psplit mapM_evalOp_rel he args with hvr
      rw [forall₂_all_isScalar hvr]
      split
      · exact evmH_rel hs eop hvr
      · exact True.intro
    | mload a ty =>
      simp only [H.stepInst]
      osplit hxr
      split
      · have hr := hs.range_rel hxr 32
        revert hr
        generalize st'.range x' 32 = r1
        generalize st.range x 32 = r2
        intro hr
        cases hr with
        | none => exact True.intro
        | some hrr =>
          cases hrr with
          | empty => exact True.intro
          | «at» hm =>
            dsimp only
            lsplit hm with hvr
            exact IResRel.ok (.cons hvr .nil) hs
      · split
        · split
          · rename_i n hn
            have hr := hs.range_rel hxr n
            revert hr
            generalize st'.range x' n = r1
            generalize st.range x n = r2
            intro hr
            cases hr with
            | none => exact True.intro
            | some hrr =>
              cases hrr with
              | empty =>
                dsimp only
                split
                · rename_i z hz
                  exact IResRel.ok (.cons (zeroOf_rel c.structs _ _ hz) .nil) hs
                · exact True.intro
              | «at» hm =>
                rename_i b' b o
                dsimp only
                have hl := hs.loadTy_rel c.structs hm H.sizeFuel o ty
                revert hl
                generalize st'.loadTy c.structs _ H.sizeFuel _ ty = l1
                generalize st.loadTy c.structs _ H.sizeFuel _ ty = l2
                intro hl
                cases hl with
                | none => exact True.intro
                | some hp => exact IResRel.ok (.cons hp.1 .nil) hs
          · exact True.intro
        · exact True.intro
    | mstore a v ty =>
      simp only [H.stepInst]
      osplit hxr
      split
      · rename_i y' hy'
        obtain ⟨y, hy, hyr⟩ := evalOp_rel he hy'
        rw [hy]
        dsimp only
        rw [hyr.fits_eq ty, hyr.fitsIn_eq c.structs ty]
        split
        · rsplit hxr with hrr
          exact IResRel.ok .nil (hs.write hrr hyr.cells)
        · split
          · split
            · rename_i n hn
              rsplit hxr with hrr
              exact IResRel.ok .nil (hs.write hrr hyr.cells)
            · exact True.intro
          · exact True.intro
      · exact True.intro
    | memzero d l =>
      simp only [H.stepInst]
      osplit hxr
      osplit hnr
      rw [hnr.word_eq hs]
      rsplit hxr with hrr
      exact IResRel.ok .nil (hs.writeBytes hrr _)
    | malloc a => exact True.intro
    | alloca ty => exact True.intro
    | symAddr sy =>
      simp only [H.stepInst]
      split
      · exact IResRel.ok (.cons .int .nil) hs
      · exact True.intro
    | symSize sy =>
      simp only [H.stepInst]
      split
      · exact IResRel.ok (.cons .int .nil) hs
      · exact True.intro
    | funcPtr f => exact True.intro
    | blackBox a =>
      simp only [H.stepInst]
      osplit hxr
      exact IResRel.ok (.cons hxr .nil) hs
    | insertValue a b d => exact True.intro
    | extractValue a b => exact True.intro
    | keccakWords ws =>
      simp only [H.stepInst]
      psplit mapM_evalOp_rel he ws with hvr
      rw [forall₂_all_isScalar hvr]
      split
      · rw [forall₂_uword_eq hs hvr]
        exact IResRel.ok (.cons .int .nil) hs
      · exact True.intro
    | call g args => exact True.intro
  | gep baseTy base idxs =>
    rcases hb : H.evalOp e' base with _ | b'
    · simp only [H.stepInst, hb]
      exact True.intro
    obtain ⟨b, hb2, hbr⟩ := evalOp_rel he hb
    rcases hi : idxs.mapM (H.evalOp e') with _ | is'
    · simp only [H.stepInst, hb, hi]
      exact True.intro
    obtain ⟨is, hi2, hir⟩ := mapM_evalOp_rel he idxs hi
    simp only [H.stepInst, hb, hb2, hi, hi2]
    rw [hbr.isScalar_eq, forall₂_all_isScalar hir]
    split
    · rename_i hsc
      rw [gepOffset_rel hs c.structs hir baseTy]
      cases hbr with
      | int =>
        split
        · exact IResRel.ok (.cons .int .nil) hs
        · exact True.intro
      | ptr hm =>
        split
        · exact IResRel.ok (.cons (.ptr hm) .nil) hs
        · exact True.intro
      | agg _ => simp [H.Val.isScalar] at hsc
      | cref => simp [H.Val.isScalar] at hsc
    · exact True.intro
  | mloadBytes a l =>
    rcases ha' : H.evalOp e' a with _ | x'
    · simp only [H.stepInst, ha']
      exact True.intro
    obtain ⟨x, hx, hxr⟩ := evalOp_rel he ha'
    rcases hl' : H.evalOp e' l with _ | n'
    · simp only [H.stepInst, ha', hl']
      exact True.intro
    obtain ⟨n, hn, hnr⟩ := evalOp_rel he hl'
    simp only [H.stepInst, ha', hl', hx, hn]
    rw [hxr.isScalar_eq, hnr.isScalar_eq]
    split
    · rw [hnr.word_eq hs]
      split
      · exact True.intro
      · split
        · exact IResRel.ok (.cons .int .nil) hs
        · rsplit hxr with hrr
          rw [hs.bytes_eq hrr]
          exact IResRel.ok (.cons .int .nil) hs
    · exact True.intro
  | truncNuw a ty =>
    simp only [H.stepInst]
    osplit hxr
    rw [hxr.word_eq hs]
    cases ty with
    | int n =>
      by_cases hv : (!(true && H.Ty.value (Ty.int n))) = true
      · rw [ite_eq_left hv, ite_eq_left hv]
        exact True.intro
      · rw [ite_eq_right hv, ite_eq_right hv, hxr.isPtr_eq]
        by_cases hp : x.isPtr = true ∧ (Ty.int n).bits < 256
        · rw [ite_eq_left hp, ite_eq_left hp]
          exact True.intro
        · rw [ite_eq_right hp, ite_eq_right hp]
          by_cases hlt : st.word x < 2 ^ (Ty.int n).bits
          · rw [ite_eq_left hlt, ite_eq_left hlt]
            exact IResRel.ok (.cons .int .nil) hs
          · rw [ite_eq_right hlt, ite_eq_right hlt]
            exact True.intro
    | _ => exact True.intro
  | aggMake ty args =>
    simp only [H.stepInst]
    psplit mapM_evalAggArg_rel c he args with hvr
    rw [(ValRel.agg' hvr).fitsIn_eq c.structs ty]
    split
    · exact IResRel.ok (.cons (ValRel.agg' hvr) .nil) hs
    · split
      · exact IResRel.ok (.cons (ValRel.agg' hvr) .nil) hs
      · exact True.intro
  | enumMake name variant args =>
    simp only [H.stepInst]
    psplit mapM_evalAggArg_rel c he args with hvr
    split
    · rename_i tb _
      have hr : ValRel ρ (.agg [.int tb variant, .agg v']) (.agg [.int tb variant, .agg v]) :=
        .agg (.cons .int (.cons (ValRel.agg' hvr) .nil))
      rw [hr.fitsIn_eq c.structs (.enum name)]
      split
      · exact IResRel.ok (.cons hr .nil) hs
      · exact True.intro
    · exact True.intro
  | enumTag a =>
    simp only [H.stepInst]
    split
    · rename_i x' hx'
      obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
      rw [hx]
      dsimp only
      split
      · rename_i bits t fs' hp'
        obtain ⟨fs, hp, -⟩ := hxr.enumParts_rel hp'
        rw [hp]
        exact IResRel.ok (.cons .int .nil) hs
      · exact True.intro
    · exact True.intro
  | enumIsVariant a variant =>
    simp only [H.stepInst]
    split
    · rename_i x' hx'
      obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
      rw [hx]
      dsimp only
      split
      · rename_i bits t fs' hp'
        obtain ⟨fs, hp, -⟩ := hxr.enumParts_rel hp'
        rw [hp]
        exact IResRel.ok (.cons .int .nil) hs
      · exact True.intro
    · exact True.intro
  | enumAssertVariant a variant =>
    simp only [H.stepInst]
    split
    · rename_i x' hx'
      obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
      rw [hx]
      dsimp only
      split
      · rename_i bits t fs' hp'
        obtain ⟨fs, hp, -⟩ := hxr.enumParts_rel hp'
        rw [hp]
        dsimp only
        split
        · exact IResRel.ok .nil hs
        · exact True.intro
      · exact True.intro
    · exact True.intro
  | enumExtract a variant idx =>
    simp only [H.stepInst]
    split
    · rename_i x' hx'
      obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
      rw [hx]
      dsimp only
      split
      · rename_i bits t fs' hp'
        obtain ⟨fs, hp, hfs⟩ := hxr.enumParts_rel hp'
        rw [hp]
        dsimp only
        split
        · have hk := ValsRel.getElem?_rel hfs idx
          revert hk
          generalize fs'[idx]? = a1
          generalize fs[idx]? = a2
          intro hk
          cases hk with
          | none => exact True.intro
          | some hv => exact IResRel.ok (.cons hv .nil) hs
        · exact True.intro
      · exact True.intro
    · exact True.intro
  | enumGetTag name obj =>
    rcases hE : H.enumEntry c.structs name with _ | ⟨tb, vs⟩
    · simp only [H.stepInst, hE]
      exact True.intro
    · simp only [H.stepInst, hE]
      osplit hxr
      rw [hs.enumTagAt_rel tb vs.length hxr]
      split
      · exact IResRel.ok (.cons .int .nil) hs
      · exact True.intro
  | enumAssertVariantRef name obj variant =>
    rcases hE : H.enumEntry c.structs name with _ | ⟨tb, vs⟩
    · simp only [H.stepInst, hE]
      exact True.intro
    · simp only [H.stepInst, hE]
      osplit hxr
      rw [hs.enumTagAt_rel tb vs.length hxr]
      split
      · split
        · exact IResRel.ok (.cons hxr .nil) hs
        · exact True.intro
      · exact True.intro
  | enumProj name obj variant idx =>
    rcases hoff : H.enumFieldOffset c.structs (H.sizeOf c.structs H.sizeFuel) name variant idx with _ | off
    · simp only [H.stepInst, hoff]
      exact True.intro
    rcases hx : H.evalOp e' obj with _ | x'
    · simp only [H.stepInst, hoff, hx]
      exact True.intro
    obtain ⟨x, hx2, hxr⟩ := evalOp_rel he hx
    simp only [H.stepInst, hoff, hx, hx2]
    cases hxr with
    | int => exact IResRel.ok (.cons .int .nil) hs
    | ptr hm => exact IResRel.ok (.cons (.ptr hm) .nil) hs
    | agg _ => exact True.intro
    | cref => exact True.intro
  | divOvf dop a b =>
    simp only [H.stepInst]
    osplit hxr
    osplit hyr
    rw [hxr.bits_eq, hyr.bits_eq, hxr.word_eq hs, hyr.word_eq hs]
    split
    · split <;> exact IResRel.ok (.cons .int (.cons .int .nil)) hs
    · exact True.intro
  | bswap a =>
    simp only [H.stepInst]
    osplit hxr
    rw [hxr.bits_eq, hxr.word_eq hs]
    exact IResRel.ok (.cons .int .nil) hs
  | objAlloc ty => exact True.intro
  | objProj baseTy base idxs =>
    rcases hb : H.evalOp e' base with _ | b'
    · simp only [H.stepInst, hb]
      exact True.intro
    obtain ⟨b, hb2, hbr⟩ := evalOp_rel he hb
    rcases hi : idxs.mapM (H.evalOp e') with _ | is'
    · simp only [H.stepInst, hb, hi]
      exact True.intro
    obtain ⟨is, hi2, hir⟩ := mapM_evalOp_rel he idxs hi
    simp only [H.stepInst, hb, hb2, hi, hi2]
    rw [hbr.isScalar_eq, forall₂_all_isScalar hir]
    split
    · rename_i hsc
      rw [gepOffset_rel hs c.structs (.cons (ValRel.int (bits := 256) (v := 0)) hir) (.ptr baseTy)]
      cases hbr with
      | int =>
        split
        · exact IResRel.ok (.cons .int .nil) hs
        · exact True.intro
      | ptr hm =>
        split
        · exact IResRel.ok (.cons (.ptr hm) .nil) hs
        · exact True.intro
      | agg _ => simp [H.Val.isScalar] at hsc
      | cref => simp [H.Val.isScalar] at hsc
    · exact True.intro
  | objIndex baseTy base idx =>
    rcases hb : H.evalOp e' base with _ | b'
    · simp only [H.stepInst, hb]
      exact True.intro
    obtain ⟨b, hb2, hbr⟩ := evalOp_rel he hb
    rcases hi : H.evalOp e' idx with _ | i'
    · simp only [H.stepInst, hb, hi]
      exact True.intro
    obtain ⟨i, hi2, hir⟩ := evalOp_rel he hi
    simp only [H.stepInst, hb, hb2, hi, hi2]
    rw [hbr.isScalar_eq, hir.isScalar_eq]
    split
    · rename_i hsc
      rw [gepOffset_rel hs c.structs
        (.cons (ValRel.int (bits := 256) (v := 0)) (.cons hir .nil)) (.ptr baseTy)]
      have wi := hir.word_eq hs
      have wb := hbr.word_eq hs
      split
      · cases hbr with
        | int => exact IResRel.ok (.cons .int .nil) hs
        | ptr hm =>
          simp only [wi, wb]
          split
          · exact IResRel.ok (.cons (.ptr hm) .nil) hs
          · exact IResRel.ok (.cons .int .nil) hs
        | agg _ => simp [H.Val.isScalar] at hsc
        | cref => simp [H.Val.isScalar] at hsc
      · exact True.intro
    · exact True.intro
  | objLoad ty obj =>
    simp only [H.stepInst]
    osplit hxr
    split
    · split
      · rename_i n hn
        have hr := hs.range_rel hxr n
        revert hr
        generalize st'.range x' n = r1
        generalize st.range x n = r2
        intro hr
        cases hr with
        | none => exact True.intro
        | some hrr =>
          cases hrr with
          | empty =>
            dsimp only
            split
            · rename_i z hz
              exact IResRel.ok (.cons (zeroOf_rel c.structs _ _ hz) .nil) hs
            · exact True.intro
          | «at» hm =>
            rename_i b' b o
            dsimp only
            rw [forall₂_all_written (hs.cellsAt_rel hm o n)]
            split
            · have hl := hs.loadTy_rel c.structs hm H.sizeFuel o ty
              revert hl
              generalize st'.loadTy c.structs _ H.sizeFuel _ ty = l1
              generalize st.loadTy c.structs _ H.sizeFuel _ ty = l2
              intro hl
              cases hl with
              | none => exact True.intro
              | some hp => exact IResRel.ok (.cons hp.1 .nil) hs
            · exact True.intro
      · exact True.intro
    · split
      · split
        · rename_i n hn
          have hr := hs.range_rel hxr n
          revert hr
          generalize st'.range x' n = r1
          generalize st.range x n = r2
          intro hr
          cases hr with
          | none => exact True.intro
          | some hrr =>
            cases hrr with
            | empty => exact True.intro
            | «at» hm =>
              rename_i b' b o
              dsimp only
              have hl := hs.loadV_rel c.structs hm H.sizeFuel o ty
              revert hl
              generalize st'.loadV c.structs _ H.sizeFuel _ ty = l1
              generalize st.loadV c.structs _ H.sizeFuel _ ty = l2
              intro hl
              cases hl with
              | none => exact True.intro
              | some hp => exact IResRel.ok (.cons hp.1 .nil) hs
        · exact True.intro
      · exact True.intro
  | objStore ty obj val =>
    simp only [H.stepInst]
    osplit hxr
    split
    · rename_i y' hy'
      obtain ⟨y, hy, hyr⟩ := evalOp_rel he hy'
      rw [hy]
      dsimp only
      rw [hyr.fitsIn_eq c.structs ty]
      split
      · split
        · rename_i n hn
          rsplit hxr with hrr
          exact IResRel.ok .nil (hs.write hrr hyr.cells)
        · exact True.intro
      · exact True.intro
    · exact True.intro
  | objStoreV ty obj val =>
    simp only [H.stepInst]
    osplit hxr
    split
    · rename_i y' hy'
      obtain ⟨y, hy, hyr⟩ := evalOp_rel he hy'
      rw [hy]
      dsimp only
      rw [hyr.fitsIn_eq c.structs ty]
      split
      · split
        · rename_i n hn
          rsplit hxr with hrr
          exact True.intro
        · exact True.intro
      · exact True.intro
    · exact True.intro
  | objMaterializeStack ty obj =>
    rcases hx : H.evalOp e' obj with _ | x'
    · simp only [H.stepInst, hx]
      exact True.intro
    obtain ⟨x, hx2, hxr⟩ := evalOp_rel he hx
    simp only [H.stepInst, hx, hx2]
    cases hxr with
    | int => exact True.intro
    | ptr hm => exact IResRel.ok (.cons (.ptr hm) .nil) hs
    | agg _ => exact True.intro
    | cref => exact True.intro
  | extractConst agg k =>
    simp only [H.stepInst]
    split
    · rename_i fs' hfs'
      obtain ⟨x, hx, hxr⟩ := evalOp_rel he hfs'
      cases hxr with
      | @agg _ fs hs' =>
        rw [hx]
        dsimp only
        have hk := ValsRel.getElem?_rel hs' k
        revert hk
        generalize fs'[k]? = a1
        generalize fs[k]? = a2
        intro hk
        cases hk with
        | none => exact True.intro
        | some hv => exact IResRel.ok (.cons hv .nil) hs
    · exact True.intro
    · exact True.intro
  | constRef ty g =>
    simp only [H.stepInst]
    cases hg : c.global? g with
    | none => exact True.intro
    | some gl =>
      dsimp only
      split
      · exact True.intro
      · split
        · exact IResRel.ok (.cons .cref .nil) hs
        · exact True.intro
  | constProj baseTy base idxs =>
    rcases hb : H.evalOp e' base with _ | b'
    · simp only [H.stepInst, hb]
      exact True.intro
    obtain ⟨b, hb2, hbr⟩ := evalOp_rel he hb
    rcases hi : idxs.mapM (H.evalOp e') with _ | is'
    · simp only [H.stepInst, hb, hi]
      exact True.intro
    obtain ⟨is, hi2, hir⟩ := mapM_evalOp_rel he idxs hi
    simp only [H.stepInst, hb, hb2, hi, hi2]
    cases hbr with
    | cref =>
      dsimp only
      rw [forall₂_nonnegIdx hir]
      cases hk : is.mapM H.Val.nonnegIdx with
      | none => exact True.intro
      | some ks =>
        dsimp only
        split
        · exact True.intro
        · split
          · exact True.intro
          · cases hf : H.constProjTy c.structs baseTy ks with
            | none => exact True.intro
            | some fty => exact IResRel.ok (.cons .cref .nil) hs
    | int => exact True.intro
    | ptr _ => exact True.intro
    | agg _ => exact True.intro
  | constIndex baseTy base idx =>
    rcases hb : H.evalOp e' base with _ | b'
    · simp only [H.stepInst, hb]
      exact True.intro
    obtain ⟨b, hb2, hbr⟩ := evalOp_rel he hb
    rcases hi : H.evalOp e' idx with _ | i'
    · simp only [H.stepInst, hb, hi]
      exact True.intro
    obtain ⟨i, hi2, hir⟩ := evalOp_rel he hi
    simp only [H.stepInst, hb, hb2, hi, hi2]
    cases hbr with
    | cref =>
      dsimp only
      rw [hir.isScalar_eq]
      split
      · exact True.intro
      · split
        · exact True.intro
        · cases baseTy with
          | array elem len =>
            dsimp only
            rw [hir.word_eq hs]
            exact IResRel.ok (.cons .cref .nil) hs
          | _ => exact True.intro
    | int => exact True.intro
    | ptr _ => exact True.intro
    | agg _ => exact True.intro
  | constLoad ty ref =>
    rcases hr : H.evalOp e' ref with _ | r'
    · simp only [H.stepInst, hr]
      exact True.intro
    obtain ⟨r, hr2, hrr⟩ := evalOp_rel he hr
    simp only [H.stepInst, hr, hr2]
    cases hrr with
    | @cref _ g p =>
      dsimp only
      split
      · exact True.intro
      · split
        · exact True.intro
        · cases hg : c.global? g with
          | none => exact True.intro
          | some gl =>
            dsimp only
            cases hp : H.evalConstPath c.structs gl.ty gl.init p with
            | oob => exact True.intro
            | invalid => exact True.intro
            | ok leafTy leafInit =>
              dsimp only
              split
              · cases hv : H.ginitToVal c.structs H.sizeFuel leafTy leafInit with
                | none => exact True.intro
                | some v => exact IResRel.ok (.cons (ginitToVal_valRel _ _ _ _ _ hv) .nil) hs
              · exact True.intro
    | int => exact True.intro
    | ptr _ => exact True.intro
    | agg _ => exact True.intro

/-! ## Terminators -/

/-- The output's result of a terminator against the input's: the same target, related values, or
    the same outcome.  An output that is stuck or diverges has no run in H. -/
def TResRel (ρ : Inj) : H.TRes → H.TRes → Prop
  | .goto d', .goto d => d' = d
  | .ret vs', .ret vs => List.Forall₂ (ValRel ρ) vs' vs
  | .halt o', .halt o => o' = o
  | .stuck _, _ => True
  | .diverge, _ => True
  | _, _ => False

/-- The cases of a `br_table` evaluate to the same words. -/
theorem brCases_rel (hs : StRel ρ st' st) {e' e : H.HEnv} (he : EnvRel ρ e' e) :
    ∀ (cs : List (Operand × Nat)) {vals : List (Nat × Nat)},
      cs.mapM (H.caseEval st'.word e') = some vals → cs.mapM (H.caseEval st.word e) = some vals :=
  fun cs vals h => mapM_some_mono (fun c p hc => by
    rcases c with ⟨o, b⟩
    dsimp only [H.caseEval] at hc ⊢
    rcases ho : H.evalOp e' o with _ | v'
    · rw [ho] at hc; simp at hc
    · obtain ⟨v, hv, hvr⟩ := evalOp_rel he ho
      rw [ho] at hc
      rw [hv]
      simpa only [Option.bind_some, H.scalarWord, ← hvr.isScalar_eq, ← hvr.word_eq hs] using hc) cs h

set_option hygiene false in
/-- The terminator's form of `rsplit`: the range is `ub` in both, ending the same. -/
local macro "trsplit " h:term " with " n:ident : tactic =>
  `(tactic| (split
             rotate_left
             next hr =>
               rw [StRel.range_none hs $h hr]
               dsimp only
               rfl
             rename_i r' hr
             obtain ⟨r, hr', $n⟩ := StRel.range_some hs $h hr
             rw [hr']
             dsimp only))

/-- Every terminator of related environments and states ends the same way: the same target, related
    values, or the same outcome. -/
theorem stepTerm_rel (I : ExecutionEnv) (hs : StRel ρ st' st) {e' e : H.HEnv}
    (he : EnvRel ρ e' e) (t : H.HTerm) :
    TResRel ρ (H.stepTerm I e' st' t) (H.stepTerm I e st t) := by
  cases t with
  | base t =>
    cases t with
    | jump d => exact rfl
    | br c nz z =>
      simp only [H.stepTerm]
      osplit hxr
      rw [hxr.word_eq hs]
      exact rfl
    | brTable sc d cs =>
      simp only [H.stepTerm]
      split
      · rename_i x' vals hx' hm
        obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
        rw [hx, brCases_rel hs he cs hm]
        dsimp only
        rw [hxr.isScalar_eq, hxr.word_eq hs]
        split
        · split <;> first | exact rfl | exact True.intro
        · exact True.intro
      · exact True.intro
    | ret vs =>
      simp only [H.stepTerm]
      psplit mapM_evalOp_rel he vs with hvr
      exact hvr
    | evmReturn a l =>
      simp only [H.stepTerm]
      split
      · rename_i x' n' hx' hn'
        obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
        obtain ⟨n, hn, hnr⟩ := evalOp_rel he hn'
        rw [hx, hn]
        dsimp only
        rw [hxr.isScalar_eq, hnr.isScalar_eq]
        split
        · rw [hnr.word_eq hs]
          trsplit hxr with hrr
          rw [hs.bytes_eq hrr, hs.world]
          exact rfl
        · exact True.intro
      · exact True.intro
    | evmRevert a l =>
      simp only [H.stepTerm]
      split
      · rename_i x' n' hx' hn'
        obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
        obtain ⟨n, hn, hnr⟩ := evalOp_rel he hn'
        rw [hx, hn]
        dsimp only
        rw [hxr.isScalar_eq, hnr.isScalar_eq]
        split
        · rw [hnr.word_eq hs]
          trsplit hxr with hrr
          rw [hs.bytes_eq hrr]
          exact rfl
        · exact True.intro
      · exact True.intro
    | evmStop =>
      simp only [H.stepTerm]
      rw [hs.world]
      exact rfl
    | evmInvalid => exact rfl
    | unreachable => exact rfl
    | evmSelfDestruct a =>
      simp only [H.stepTerm]
      osplit hxr
      rw [hxr.uword_eq hs, hs.world]
      generalize (Fe.EVM.selfdestruct (st.uword x)).exec I st.world = r
      rcases r with _ | (e | ⟨e, _⟩)
      · exact True.intro
      · exact rfl
      · cases e
  | returnCode o l =>
    simp only [H.stepTerm]
    split
    · rename_i x' n' hx' hn'
      obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
      obtain ⟨n, hn, hnr⟩ := evalOp_rel he hn'
      rw [hx, hn]
      dsimp only
      rw [hxr.isScalar_eq, hnr.isScalar_eq]
      split
      · rw [hxr.word_eq hs, hnr.word_eq hs, hs.world]
        exact rfl
      · exact True.intro
    · exact True.intro
  | revertWord sl w =>
    simp only [H.stepTerm]
    split
    · rename_i x' n' hx' hn'
      obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
      obtain ⟨n, hn, hnr⟩ := evalOp_rel he hn'
      rw [hx, hn]
      dsimp only
      rw [hxr.isScalar_eq, hnr.isScalar_eq]
      split
      · rw [hxr.word_eq hs, hnr.word_eq hs]
        exact rfl
      · exact True.intro
    · exact True.intro
  | returnWord w =>
    simp only [H.stepTerm]
    split
    · rename_i x' hx'
      obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
      rw [hx]
      dsimp only
      rw [hxr.isScalar_eq]
      split
      · rw [hxr.word_eq hs, hs.world]
        exact rfl
      · exact True.intro
    · exact True.intro
  | revertBareWord w =>
    simp only [H.stepTerm]
    split
    · rename_i x' hx'
      obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
      rw [hx]
      dsimp only
      rw [hxr.isScalar_eq]
      split
      · rw [hxr.word_eq hs]
        exact rfl
      · exact True.intro
    · exact True.intro


/-! ## Statements and the fundamental law -/

/-- A larger world relates the same environments. -/
theorem EnvRel.mono {ρ ρ' : Inj} (hle : Inj.le ρ ρ') {e' e : H.HEnv} (he : EnvRel ρ e' e) :
    EnvRel ρ' e' e := fun k v' hk => by
  obtain ⟨v, hv, hr⟩ := he k v' hk
  exact ⟨v, hv, hr.mono hle⟩

/-- Binding related values keeps environments related. -/
theorem EnvRel.insert {e' e : H.HEnv} (he : EnvRel ρ e' e) (k : Nat) {v' v : H.Val}
    (hv : ValRel ρ v' v) : EnvRel ρ (e'.insert k v') (e.insert k v) := by
  intro j w' hj
  rw [insert_get] at hj
  by_cases hk : k = j
  · rw [ite_eq_left hk] at hj
    cases hj
    exact ⟨v, by rw [insert_get, ite_eq_left hk], hv⟩
  · rw [ite_eq_right hk] at hj
    obtain ⟨w, hw, hr⟩ := he j w' hj
    exact ⟨w, by rw [insert_get, ite_eq_right hk]; exact hw, hr⟩

theorem zip_fits_eq (structs : List (String × List Ty)) {vs' vs : List H.Val}
    (hv : List.Forall₂ (ValRel ρ) vs' vs) :
    ∀ ds : List (Nat × Ty),
      ((ds.zip vs').all fun (d, v) => v.fitsIn structs d.2) =
        ((ds.zip vs).all fun (d, v) => v.fitsIn structs d.2) := by
  induction hv with
  | nil => intro ds; cases ds <;> rfl
  | cons h _ ih =>
    intro ds
    cases ds with
    | nil => rfl
    | cons d ds => simp only [List.zip_cons_cons, List.all_cons, h.fitsIn_eq structs, ih]

theorem foldl_insert_rel {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel ρ) vs' vs) :
    ∀ (ds : List (Nat × Ty)) {e' e : H.HEnv}, EnvRel ρ e' e →
      EnvRel ρ ((ds.zip vs').foldl (fun env (d, v) => env.insert d.1 v) e')
        ((ds.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e) := by
  induction hv with
  | nil => intro ds e' e he; cases ds <;> exact he
  | cons h _ ih =>
    intro ds e' e he
    cases ds with
    | nil => exact he
    | cons d ds =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      exact ih ds (he.insert d.1 h)

/-- Binding related values to the same declarations succeeds in the input when it does in the
    output, and keeps the environments related. -/
theorem bindVals_rel (structs : List (String × List Ty)) {e' e : H.HEnv} (he : EnvRel ρ e' e)
    {ds : List (Nat × Ty)} {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel ρ) vs' vs)
    {e₁' : H.HEnv} (h : H.bindVals structs e' ds vs' = some e₁') :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧ EnvRel ρ e₁' e₁ := by
  unfold H.bindVals at h ⊢
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [ite_eq_left]
    · exact ⟨_, rfl, foldl_insert_rel hv ds he⟩
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hc.1.trans hv.length_eq, by rw [← zip_fits_eq structs hv]; exact hc.2⟩
  · cases h

section rel

variable {c : H.Ctx} {I : ExecutionEnv}

theorem sres_ok {ρ ρ' : Inj} (hle : Inj.le ρ ρ') {vs' vs : List H.Val} {st' st : H.State}
    (hv : List.Forall₂ (ValRel ρ') vs' vs) (hst : StRel ρ' st' st) :
    (Rel.injSub c I).sres ρ (.ok vs' st') (.ok vs st) := by
  simp only [Rel.sres]
  exact ⟨ρ', hle, hv, hst⟩

theorem sres_halt {ρ : Inj} {o' o : H.Outcome} (h : o' = o) :
    (Rel.injSub c I).sres ρ (.halt o') (.halt o) := h

/-- The store of a value at a type that holds an enum, with its padding bytes, is matched by the same store
    in the related input (the bytes are the same): its range, and its cells, related. -/
theorem objStoreEnum_data (hs : StRel ρ st' st) {e' e : H.HEnv} (he : EnvRel ρ e' e) {s : H.HStmt}
    {ty : Ty} {obj val : Operand} {x' y' : H.Val} {n : Nat} {r' : H.Range} {pad : List UInt8}
    {cs' : List H.MByte}
    (hsi : s.inst = .objStoreV ty obj val) (hx : H.evalOp e' obj = some x') (hxs : x'.isScalar = true)
    (hy : H.evalOp e' val = some y')
    (hty : (!H.Ty.hType c.structs H.sizeFuel ty && H.Ty.vType c.structs H.sizeFuel ty &&
      y'.fitsIn c.structs ty) = true)
    (hn : H.sizeOf c.structs H.sizeFuel ty = some n) (hr : st'.range x' n = some r')
    (hc : H.Val.cellsOf c.structs H.sizeFuel ty y' pad = some (cs', [])) :
    ∃ r cs, HStep c I e st s (.ok [] (st.write r cs)) ∧ RangeRel ρ r' r ∧
      List.Forall₂ (MByteRel ρ) cs' cs := by
  obtain ⟨x, hx2, hxr⟩ := evalOp_rel he hx
  obtain ⟨y, hy2, hyr⟩ := evalOp_rel he hy
  obtain ⟨r, hr2, hrr⟩ := StRel.range_some hs hxr hr
  rw [hyr.fitsIn_eq c.structs] at hty
  have hcr := ValRel.cellsOf_rel (ρ := ρ) c.structs H.sizeFuel ty hyr pad
  rw [hc] at hcr
  generalize hb : H.Val.cellsOf c.structs H.sizeFuel ty y pad = o2 at hcr
  cases hcr with
  | @some a' a hh =>
    obtain ⟨cs, rest⟩ := a
    obtain ⟨hcs, hrest⟩ := hh
    dsimp only at hcs hrest
    subst hrest
    exact ⟨r, cs, .objStoreEnum hsi hx2 (by rw [← hxr.isScalar_eq]; exact hxs) hy2 hty hn hr2 hb, hrr, hcs⟩

theorem hstep_objStoreEnum_rel (hs : StRel ρ st' st) {e' e : H.HEnv} (he : EnvRel ρ e' e) {s : H.HStmt}
    {ty : Ty} {obj val : Operand} {x' y' : H.Val} {n : Nat} {r' : H.Range} {pad : List UInt8}
    {cs' : List H.MByte}
    (hsi : s.inst = .objStoreV ty obj val) (hx : H.evalOp e' obj = some x') (hxs : x'.isScalar = true)
    (hy : H.evalOp e' val = some y')
    (hty : (!H.Ty.hType c.structs H.sizeFuel ty && H.Ty.vType c.structs H.sizeFuel ty &&
      y'.fitsIn c.structs ty) = true)
    (hn : H.sizeOf c.structs H.sizeFuel ty = some n) (hr : st'.range x' n = some r')
    (hc : H.Val.cellsOf c.structs H.sizeFuel ty y' pad = some (cs', [])) :
    ∃ r, HStep c I e st s r ∧ (Rel.injSub c I).sres ρ (.ok [] (st'.write r' cs')) r := by
  obtain ⟨r, cs, hstep, hrr, hcs⟩ := objStoreEnum_data (I := I) hs he hsi hx hxs hy hty hn hr hc
  exact ⟨_, hstep, sres_ok (Inj.le_refl ρ) .nil (hs.write hrr hcs)⟩

/-- A statement of the output (not a call) is matched by the same statement of the input, at an
    extension of the world: a non-allocating one at the same world, an allocation at the world
    grown by the new pair of ids. -/
theorem hstep_rel (hs : StRel ρ st' st) {e' e : H.HEnv} (he : EnvRel ρ e' e) {s : H.HStmt}
    {r' : SRes H.Val H.State H.Outcome} (h : HStep c I e' st' s r') :
    ∃ r, HStep c I e st s r ∧ (Rel.injSub c I).sres ρ r' r := by
  cases h with
  | ok hi =>
    have key := stepInst_rel c I hs he s.inst
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key <;>
      simp only [IResRel] at key
    · exact ⟨_, .ok hy, sres_ok (Inj.le_refl ρ) key.1 key.2⟩
  | exit hi =>
    have key := stepInst_rel c I hs he s.inst
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key <;>
      simp only [IResRel] at key
    · subst key
      exact ⟨_, .exit hy, sres_halt rfl⟩
  | ub hi =>
    have key := stepInst_rel c I hs he s.inst
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key <;>
      simp only [IResRel] at key
    · exact ⟨_, .ub hy, sres_halt rfl⟩
  | alloca hsi hn ha hf =>
    obtain ⟨hle, hst, hptr⟩ := hs.alloc_both .alloca .alloca _ _ _
    exact ⟨_, .alloca hsi hn ha hf, sres_ok hle (.cons hptr .nil) hst⟩
  | objAlloc hsi hn ha hf =>
    obtain ⟨hle, hst, hptr⟩ := hs.allocObj_both _ _ _
    exact ⟨_, .objAlloc hsi hn ha hf, sres_ok hle (.cons hptr .nil) hst⟩
  | objStoreEnum hsi hx hxs hy hty hn hr hc => exact hstep_objStoreEnum_rel hs he hsi hx hxs hy hty hn hr hc
  | malloc hsi hv hsc hbud ha hf =>
    rename_i a₀ v₀ addr fresh
    obtain ⟨v, hv2, hvr⟩ := evalOp_rel he hv
    have hw := hvr.word_eq hs
    have hbud2 : st.heapReq + H.align32 (st.word v) < H.heapBudget := by
      rw [← hw, ← hs.heapReq]
      exact hbud
    refine ⟨_, .malloc hsi hv2 (by rw [← hvr.isScalar_eq]; exact hsc) hbud2 (hw ▸ ha) (hw ▸ hf), ?_⟩
    rw [hw]
    obtain ⟨hle, hst, hptr⟩ := hs.alloc_both .malloc .malloc (st.word v) addr fresh
    refine sres_ok hle (.cons hptr .nil) ⟨hst.world, ?_, hst.blocks⟩
    show st'.heapReq + _ = st.heapReq + _
    rw [hs.heapReq]
  | exhausted hsi hv hsc hbud =>
    obtain ⟨v, hv2, hvr⟩ := evalOp_rel he hv
    have hw := hvr.word_eq hs
    refine ⟨_, .exhausted hsi hv2 (by rw [← hvr.isScalar_eq]; exact hsc) ?_, sres_halt rfl⟩
    rw [← hw, ← hs.heapReq]
    exact hbud

theorem tres_goto {ρ : Inj} {d' d : Nat} {st' st : H.State} (hd : d' = d) (hst : StRel ρ st' st) :
    (Rel.injSub c I).tres ρ (.goto d' st') (.goto d st) := by
  simp only [Rel.tres]
  exact ⟨hd, ρ, Inj.le_refl ρ, hst⟩

theorem tres_ret {ρ : Inj} {vs' vs : List H.Val} {st' st : H.State}
    (hv : List.Forall₂ (ValRel ρ) vs' vs) (hst : StRel ρ st' st) :
    (Rel.injSub c I).tres ρ (.ret vs' st') (.ret vs st) := by
  simp only [Rel.tres]
  exact ⟨ρ, Inj.le_refl ρ, hv, hst⟩

theorem tres_halt {ρ : Inj} {o' o : H.Outcome} (h : o' = o) :
    (Rel.injSub c I).tres ρ (.halt o') (.halt o) := h

/-- A terminator of the output is matched by the same terminator of the input. -/
theorem hterm_rel (hs : StRel ρ st' st) {e' e : H.HEnv} (he : EnvRel ρ e' e) {t : H.HTerm}
    {r' : TRes H.Val H.State H.Outcome} (h : hTRes st' (H.stepTerm I e' st' t) = some r') :
    ∃ r, hTRes st (H.stepTerm I e st t) = some r ∧ (Rel.injSub c I).tres ρ r' r := by
  have key := stepTerm_rel I hs he t
  rcases hx : H.stepTerm I e' st' t with d' | vs' | o' | why | _ <;> rw [hx] at key h
  · simp only [hTRes, Option.some.injEq] at h
    subst h
    rcases hy : H.stepTerm I e st t with d | vs | o | why | _ <;> rw [hy] at key <;>
      simp only [TResRel] at key
    exact ⟨_, by simp only [hTRes], tres_goto key hs⟩
  · simp only [hTRes, Option.some.injEq] at h
    subst h
    rcases hy : H.stepTerm I e st t with d | vs | o | why | _ <;> rw [hy] at key <;>
      simp only [TResRel] at key
    exact ⟨_, by simp only [hTRes], tres_ret key hs⟩
  · simp only [hTRes, Option.some.injEq] at h
    subst h
    rcases hy : H.stepTerm I e st t with d | vs | o | why | _ <;> rw [hy] at key <;>
      simp only [TResRel] at key
    exact ⟨_, by simp only [hTRes], tres_halt key⟩
  · simp only [hTRes, reduceCtorEq] at h
  · simp only [hTRes, reduceCtorEq] at h

end rel

/-- The fundamental law of H for the memory injection where the output binds less: H's primitives
    respect `ValRel` and `StRel`, which every instruction keeps through the one extension an
    allocation makes. -/
theorem fundInjSub (c : H.Ctx) (I : ExecutionEnv) : (Rel.injSub c I).Fund where
  env_mono hle he := EnvRel.mono hle he
  env_empty _ := fun k v hk => by simp at hk
  evalOp he h := evalOp_rel he h
  bindV he hv h := bindVals_rel c.structs he hv h
  stmt he hs h := hstep_rel hs he h
  term he hs h := hterm_rel hs he h

/-! ## The start of a run, the halting outcomes, and the identity -/

/-- Two initial states of one world are related by the empty bijection: they have no blocks. -/
theorem StRel.init (w : World) : StRel Inj.empty (H.State.init w) (H.State.init w) :=
  ⟨rfl, rfl, fun {_ _} h => by cases h⟩

/-- Related halting outcomes of `Rel.injSub` are equal, so the input's refines the output's. -/
theorem Rel.injSub_halt (c : H.Ctx) (I : ExecutionEnv) {out out₀ : H.Outcome}
    (h : (Rel.injSub c I).halt out out₀) : H.OutRefines out₀ out := by
  obtain rfl : out = out₀ := h
  exact H.OutRefines.refl _

/-- The pieces fit: every section refines itself at its entry through the injection relation
    (`secRefinesH_of_funcSim` with `Rel.injSub`, `FuncSim.refl` from `fundInjSub` for each
    function, the initial states related by the empty bijection).  A pass that adds or removes
    blocks replaces the `FuncSim.refl` of the functions it changes by its own `FuncSimAt`. -/
theorem secRefinesH_refl_inj (S : H.HSection) : H.SecRefines S S :=
  secRefinesH_of_funcSim (R := fun I => Rel.injSub S.ctx I) (fun _ _ => Inj.empty)
    (fun _ w => StRel.init w) (fun I _ _ h => Rel.injSub_halt S.ctx I h) rfl rfl rfl rfl
    fun _ f' hg => ⟨f', hg, fun I => FuncSim.refl (fundInjSub S.ctx I) f' _⟩

end Fe.Sonatina.Cfg
