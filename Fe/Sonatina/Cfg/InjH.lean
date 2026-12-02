import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.Stage3.Place.Mem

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

/-- Related H values: identical integers, or pointers with the same offset into `ρ`-related
    blocks. -/
inductive ValRel (ρ : Inj) : H.Val → H.Val → Prop
  | int {bits v : Nat} : ValRel ρ (.int bits v) (.int bits v)
  | ptr {b' b o : Nat} (h : ρ.map b' = some b) : ValRel ρ (.ptr b' o) (.ptr b o)

/-- Related memory cells: identical bytes, or the same fragment of `ρ`-related pointers. -/
inductive MByteRel (ρ : Inj) : H.MByte → H.MByte → Prop
  | byte {x : UInt8} : MByteRel ρ (.byte x) (.byte x)
  | frag {b' b o : Nat} {i : Fin 32} (h : ρ.map b' = some b) :
      MByteRel ρ (.frag b' o i) (.frag b o i)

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

theorem ValRel.mono (h : Inj.le ρ ρ') : ValRel ρ v' v → ValRel ρ' v' v
  | .int => .int
  | .ptr hm => .ptr (h _ _ hm)

theorem MByteRel.mono (h : Inj.le ρ ρ') : MByteRel ρ c' c → MByteRel ρ' c' c
  | .byte => .byte
  | .frag hm => .frag (h _ _ hm)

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
  val_mono := ValRel.mono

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

theorem ValRel.fits_eq {v' v : H.Val} (h : ValRel ρ v' v) (ty : Ty) : v'.fits ty = v.fits ty := by
  cases h with
  | int => rfl
  | ptr hm => cases ty <;> rfl

/-- Related values have the same word: block address words are equal. -/
theorem ValRel.word_eq (hs : StRel ρ st' st) {v' v : H.Val} (h : ValRel ρ v' v) :
    st'.word v' = st.word v := by
  cases h with
  | int => rfl
  | ptr hm => simp only [H.State.word, H.Val.word, hs.addrOf_eq hm]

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

theorem forall₂_val_eq (hs : StRel ρ st' st) {cs' cs : List H.MByte}
    (h : List.Forall₂ (MByteRel ρ) cs' cs) :
    cs'.map (·.val st'.addrOf) = cs.map (·.val st.addrOf) := by
  induction h with
  | nil => rfl
  | cons hc _ ih => simp only [List.map_cons, hc.val_eq hs, ih]

/-- The cells a typed store of related values writes are related. -/
theorem ValRel.cells {v' v : H.Val} (h : ValRel ρ v' v) :
    List.Forall₂ (MByteRel ρ) v'.cells v.cells := by
  cases h with
  | int => simp only [H.Val.cells]; exact forall₂_map_rel _ _ _ (fun _ => .byte) _
  | ptr hm => simp only [H.Val.cells]; exact forall₂_map_rel _ _ _ (fun _ => .frag hm) _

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
    | ptr hm =>
      rename_i b' b o
      obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hm
      simp only [h', h, hb.size]
      by_cases hc : o + len ≤ blk.size
      · simp only [hc, ↓reduceIte]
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
      have hc := Stage3.Place.fragsOf_some h2
      subst hc
      obtain ⟨i, t, ht⟩ := List.exists_cons_of_ne_nil hfr
      rw [ht, List.map_cons] at h
      obtain ⟨c, t', h3, h4, rfl⟩ := List.forall₂_cons_right_iff.mp h
      cases h3 with
      | frag hm =>
        have h5 := frag_bwd hm (List.finRange 32) (by rw [ht, List.map_cons]; exact h)
        rw [fragsOf_of_eq (by rw [ht] at h5 ⊢; exact h5)] at h1
        cases h1
  · have hc := Stage3.Place.fragsOf_some h1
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
  | some (b', o'), .ptr _ | some (b', o'), .int 256 => some (.ptr b' o')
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
        exact .some (.ptr hpm)
      · by_cases hlt : w < 2 ^ n
        · simp [loadAux, hn, hlt]
          exact .some .int
        · simp [loadAux, hn, hlt]
          exact .none
    | ptr _ =>
      simp only [loadAux]
      exact .some (.ptr hpm)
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
  Stage3.Place.write_blocks_get? st b o cs x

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
      exact ⟨_, _, by rw [Stage3.Place.alloc_get?, ite_eq_left rfl],
        by rw [Stage3.Place.alloc_get?, ite_eq_left rfl], BlockRel.fresh k' k n addr fresh⟩
    · rw [ite_eq_right hx] at hxy
      obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hxy
      have h1 := hs.lt_left hxy
      have h2 := hs.lt_right hxy
      exact ⟨blk', blk, by rw [Stage3.Place.alloc_get?, ite_eq_right (by omega)]; exact h',
        by rw [Stage3.Place.alloc_get?, ite_eq_right (by omega)]; exact h, hb.mono hle⟩
  · rw [Inj.extend_map, ite_eq_left rfl]

/-- Only the output allocates: the states stay related at the same world. -/
theorem StRel.alloc_left (hs : StRel ρ st' st) (k : H.BlockKind) (n addr : Nat)
    (fresh : List UInt8) : StRel ρ (st'.alloc k n addr fresh) st := by
  refine ⟨hs.world, hs.heapReq, fun {x' y} hxy => ?_⟩
  obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hxy
  have h1 := hs.lt_left hxy
  exact ⟨blk', blk, by rw [Stage3.Place.alloc_get?, ite_eq_right (by omega)]; exact h', h, hb⟩

/-- Only the input allocates: the states stay related at the same world. -/
theorem StRel.alloc_right (hs : StRel ρ st' st) (k : H.BlockKind) (n addr : Nat)
    (fresh : List UInt8) : StRel ρ st' (st.alloc k n addr fresh) := by
  refine ⟨hs.world, hs.heapReq, fun {x' y} hxy => ?_⟩
  obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hxy
  have h2 := hs.lt_right hxy
  exact ⟨blk', blk, h', by rw [Stage3.Place.alloc_get?, ite_eq_right (by omega)]; exact h, hb⟩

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
    exact IResRel.ok .nil (hs.write hrd (hs.cells_rel hrs _))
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

set_option hygiene false in
/-- Split the first `match` of the goal on an operand's value, relating the input's by `he`. -/
local macro "osplit " n:ident : tactic =>
  `(tactic| (split
             rotate_left
             next hr => exact True.intro
             rename_i x' hx'
             obtain ⟨x, hx, $n⟩ := evalOp_rel he hx'
             rw [hx]
             dsimp only))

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
      exact IResRel.ok (.cons .int .nil) hs
    | ovf oop a b =>
      simp only [H.stepInst]
      osplit hxr
      osplit hyr
      rw [hxr.bits_eq, hyr.bits_eq, hxr.word_eq hs, hyr.word_eq hs]
      split
      · split <;> exact IResRel.ok (.cons .int (.cons .int .nil)) hs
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
      exact evmH_rel hs eop hvr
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
      · exact True.intro
    | mstore a v ty =>
      simp only [H.stepInst]
      osplit hxr
      osplit hyr
      rw [hyr.fits_eq]
      split
      · rsplit hxr with hrr
        exact IResRel.ok .nil (hs.write hrr hyr.cells)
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
      rw [forall₂_uword_eq hs hvr]
      exact IResRel.ok (.cons .int .nil) hs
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
    rw [hnr.word_eq hs]
    split
    · exact True.intro
    · split
      · exact IResRel.ok (.cons .int .nil) hs
      · rsplit hxr with hrr
        rw [hs.bytes_eq hrr]
        exact IResRel.ok (.cons .int .nil) hs
  | truncNuw a ty =>
    simp only [H.stepInst]
    osplit hxr
    rw [hxr.word_eq hs]
    cases ty with
    | int n =>
      by_cases hv : (!(true && H.Ty.value (Ty.int n))) = true
      · rw [ite_eq_left hv, ite_eq_left hv]
        exact True.intro
      · rw [ite_eq_right hv, ite_eq_right hv]
        by_cases hlt : st.word x < 2 ^ (Ty.int n).bits
        · rw [ite_eq_left hlt, ite_eq_left hlt]
          exact IResRel.ok (.cons .int .nil) hs
        · rw [ite_eq_right hlt, ite_eq_right hlt]
          exact True.intro
    | _ => exact True.intro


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
      (cs.mapM fun (o, b) => (H.evalOp e' o).map (st'.word ·, b)) = some vals →
      (cs.mapM fun (o, b) => (H.evalOp e o).map (st.word ·, b)) = some vals
  | [], _, h => h
  | (o, b) :: cs, vals, h => by
    simp only [List.mapM_cons] at h ⊢
    rcases ho : H.evalOp e' o with _ | v'
    · simp [ho] at h
    rcases hl : (cs.mapM fun (o, b) => (H.evalOp e' o).map (st'.word ·, b)) with _ | ws
    · simp [ho, hl] at h
    obtain ⟨v, hv, hvr⟩ := evalOp_rel he ho
    simp only [hv, brCases_rel hs he cs hl, Option.map_some, ← hvr.word_eq hs]
    simpa [ho, hl] using h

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
        rw [hxr.word_eq hs]
        split <;> first | exact rfl | exact True.intro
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
        rw [hnr.word_eq hs]
        trsplit hxr with hrr
        rw [hs.bytes_eq hrr, hs.world]
        exact rfl
      · exact True.intro
    | evmRevert a l =>
      simp only [H.stepTerm]
      split
      · rename_i x' n' hx' hn'
        obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
        obtain ⟨n, hn, hnr⟩ := evalOp_rel he hn'
        rw [hx, hn]
        dsimp only
        rw [hnr.word_eq hs]
        trsplit hxr with hrr
        rw [hs.bytes_eq hrr]
        exact rfl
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
      rw [hxr.word_eq hs, hnr.word_eq hs, hs.world]
      exact rfl
    · exact True.intro
  | revertWord sl w =>
    simp only [H.stepTerm]
    split
    · rename_i x' n' hx' hn'
      obtain ⟨x, hx, hxr⟩ := evalOp_rel he hx'
      obtain ⟨n, hn, hnr⟩ := evalOp_rel he hn'
      rw [hx, hn]
      dsimp only
      rw [hxr.word_eq hs, hnr.word_eq hs]
      exact rfl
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

theorem zip_fits_eq {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel ρ) vs' vs) :
    ∀ ds : List (Nat × Ty),
      ((ds.zip vs').all fun (d, v) => v.fits d.2) = ((ds.zip vs).all fun (d, v) => v.fits d.2) := by
  induction hv with
  | nil => intro ds; cases ds <;> rfl
  | cons h _ ih =>
    intro ds
    cases ds with
    | nil => rfl
    | cons d ds => simp only [List.zip_cons_cons, List.all_cons, h.fits_eq, ih]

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
theorem bindVals_rel {e' e : H.HEnv} (he : EnvRel ρ e' e) {ds : List (Nat × Ty)}
    {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel ρ) vs' vs) {e₁' : H.HEnv}
    (h : H.bindVals e' ds vs' = some e₁') : ∃ e₁, H.bindVals e ds vs = some e₁ ∧ EnvRel ρ e₁' e₁ := by
  unfold H.bindVals at h ⊢
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [ite_eq_left]
    · exact ⟨_, rfl, foldl_insert_rel hv ds he⟩
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hc.1.trans hv.length_eq, by rw [← zip_fits_eq hv]; exact hc.2⟩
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
  | malloc hsi hv hbud ha hf =>
    rename_i a₀ v₀ addr fresh
    obtain ⟨v, hv2, hvr⟩ := evalOp_rel he hv
    have hw := hvr.word_eq hs
    have hbud2 : st.heapReq + H.align32 (st.word v) < H.heapBudget := by
      rw [← hw, ← hs.heapReq]
      exact hbud
    refine ⟨_, .malloc hsi hv2 hbud2 (hw ▸ ha) (hw ▸ hf), ?_⟩
    rw [hw]
    obtain ⟨hle, hst, hptr⟩ := hs.alloc_both .malloc .malloc (st.word v) addr fresh
    refine sres_ok hle (.cons hptr .nil) ⟨hst.world, ?_, hst.blocks⟩
    show st'.heapReq + _ = st.heapReq + _
    rw [hs.heapReq]
  | exhausted hsi hv hbud =>
    obtain ⟨v, hv2, hvr⟩ := evalOp_rel he hv
    have hw := hvr.word_eq hs
    refine ⟨_, .exhausted hsi hv2 ?_, sres_halt rfl⟩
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
  bindV he hv h := bindVals_rel he hv h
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
    (fun _ w => StRel.init w) (fun I _ _ h => Rel.injSub_halt S.ctx I h) rfl rfl rfl
    fun _ f' hg => ⟨f', hg, fun I => FuncSim.refl (fundInjSub S.ctx I) f' _⟩

end Fe.Sonatina.Cfg
