import Fe.Sonatina.Link2.HeapWrite
import Fe.Sonatina.Link2.HeapFacts

/-!
# Objects of words: what a store leaves in them

An object the heap tier writes field by field holds a *flat* class: an aggregate each of whose fields is a 256-bit word
or a memory address, so field `i` is the word at `32 * i` whatever its U type is.  `FlatAt` says what those words load
as; `flat_loadAt` is that this is what a typed load of the whole object gives; `StRel.objWrite` is `StRel` after words
of the object are written, the cell it carries holding the value with those fields.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (MByte)

/-! ## Flat classes -/

/-- A class one word of an object holds: a 256-bit word, or a memory address. -/
def Class.flatField : Class → Bool
  | .word 256 _ | .memWord => true
  | _ => false

def Fields.flat : Fields → Bool
  | .nil => true
  | .cons c cs => c.flatField && cs.flat

def Fields.len : Fields → Nat
  | .nil => 0
  | .cons _ cs => cs.len + 1

/-- An aggregate of at least one field, each a word or a memory address. -/
def Class.flat : Class → Bool
  | .agg (.cons c cs) => c.flatField && cs.flat
  | _ => false

theorem Class.flat_inv {c : Class} (h : c.flat = true) : ∃ cs, c = .agg cs ∧ cs.flat = true ∧ 0 < cs.len := by
  unfold Class.flat at h
  split at h
  · exact ⟨_, rfl, h, Nat.succ_pos _⟩
  · cases h

theorem Class.flatField_inv {c : Class} (h : c.flatField = true) : (∃ sg, c = .word 256 sg) ∨ c = .memWord := by
  unfold Class.flatField at h
  split at h
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl
  · cases h

theorem Fields.flat_get? : ∀ {cs : Fields} {i : Nat} {c : Class}, cs.flat = true → cs.get? i = some c →
    c.flatField = true ∧ i < cs.len
  | .cons c cs, 0, _, h, hg => by
    simp only [Fields.get?, Option.some.injEq] at hg
    simp only [Fields.flat, Bool.and_eq_true] at h
    exact ⟨hg ▸ h.1, Nat.succ_pos _⟩
  | .cons c cs, i + 1, _, h, hg => by
    simp only [Fields.get?] at hg
    simp only [Fields.flat, Bool.and_eq_true] at h
    have := Fields.flat_get? h.2 hg
    exact ⟨this.1, Nat.succ_lt_succ this.2⟩
  | .nil, _, _, _, hg => by simp [Fields.get?] at hg

/-- A U type one word of a flat object has. -/
def wordTy (t : Fe.Sonatina.Ty) : Prop := t = .int 256 ∨ ∃ t', t = .ptr t'

theorem wordTy_of_match {structs : List (String × List Fe.Sonatina.Ty)} {fuel : Nat} {t : Fe.Sonatina.Ty} {c : Class}
    (hc : c.flatField = true) (h : tyMatchesClass structs fuel t c = true) : wordTy t := by
  rcases Class.flatField_inv hc with ⟨sg, rfl⟩ | rfl <;> cases t <;> cases fuel <;>
    simp [tyMatchesClass] at h <;> first | exact .inl (by rw [h.1]) | exact .inl (by rw [h]) | exact .inr ⟨_, rfl⟩

theorem wordTy.hType {structs : List (String × List Fe.Sonatina.Ty)} {fuel : Nat} {t : Fe.Sonatina.Ty} (h : wordTy t) :
    Fe.Sonatina.H.Ty.hType structs fuel t = true := by
  rcases h with rfl | ⟨t', rfl⟩ <;> cases fuel <;> simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.widths]

theorem wordTy.sizeOf {structs : List (String × List Fe.Sonatina.Ty)} {fuel : Nat} {t : Fe.Sonatina.Ty}
    (h : wordTy t) : Fe.Sonatina.H.sizeOf structs fuel t = some 32 := by
  rcases h with rfl | ⟨t', rfl⟩ <;> cases fuel <;> simp [Fe.Sonatina.H.sizeOf]

theorem wordTy.load {t : Fe.Sonatina.Ty} (h : wordTy t) (st : Fe.Sonatina.H.State) (b o : Nat) :
    st.load b o t = st.load b o (.int 256) := by
  rcases h with rfl | ⟨t', rfl⟩
  · rfl
  · unfold Fe.Sonatina.H.State.load
    dsimp only
    split
    · rfl
    · next bs _ =>
      have hw : (uInt256OfByteArray ⟨bs.toArray⟩).toNat < 2 ^ 256 := (uInt256OfByteArray ⟨bs.toArray⟩).val.isLt
      cases Fe.Sonatina.H.fragsOf (st.cellsAt b o 32) with
      | none => simp only [hw, ite_true]
      | some p => rfl

/-- The field types of the U type of a flat object: each a word's. -/
theorem match_words {structs : List (String × List Fe.Sonatina.Ty)} {fuel : Nat} :
    ∀ {tys : List Fe.Sonatina.Ty} {cs : Fields}, cs.flat = true →
      matchFields (tyMatchesClass structs fuel) tys cs = true → tys.length = cs.len ∧ ∀ t ∈ tys, wordTy t
  | [], .nil, _, _ => ⟨rfl, by simp⟩
  | t :: ts, .cons c cs, hf, h => by
    simp only [Fields.flat, Bool.and_eq_true] at hf
    simp only [matchFields, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := match_words hf.2 h.2
    refine ⟨by simp [Fields.len, h1], fun t' ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact wordTy_of_match hf.1 h.1
    · exact h2 t' ht
  | [], .cons _ _, _, h | _ :: _, .nil, _, h => by simp [matchFields] at h

private theorem foldl_sizes {structs : List (String × List Fe.Sonatina.Ty)} {fuel : Nat} :
    ∀ {tys : List Fe.Sonatina.Ty} (n : Nat), (∀ t ∈ tys, wordTy t) →
      tys.foldlM (fun acc t => (acc + ·) <$> Fe.Sonatina.H.sizeOf structs fuel t) n = some (n + 32 * tys.length)
  | [], n, _ => by simp
  | t :: ts, n, h => by
    simp only [List.foldlM_cons, (h t List.mem_cons_self).sizeOf, Option.map_eq_map, Option.map_some,
      Option.bind_eq_bind, Option.bind_some, List.length_cons]
    refine (foldl_sizes (n + 32) fun t' ht => h t' (List.mem_cons_of_mem _ ht)).trans ?_
    congr 1
    omega

/-- The U type of a flat object. -/
theorem flat_ty {structs : List (String × List Fe.Sonatina.Ty)} {fuel : Nat} {ty : Fe.Sonatina.Ty} {cs : Fields}
    (hf : cs.flat = true) (h0 : 0 < cs.len) (h : tyMatchesClass structs (fuel + 1) ty (.agg cs) = true) :
    ∃ tys, ty.fieldTys structs = some tys ∧ tys.length = cs.len ∧ (∀ t ∈ tys, wordTy t) ∧
      Fe.Sonatina.H.Ty.hType structs (fuel + 1) ty = true ∧
      Fe.Sonatina.H.sizeOf structs (fuel + 1) ty = some (32 * cs.len) := by
  cases ty with
  | struct name =>
    simp only [tyMatchesClass] at h
    split at h
    · next tys htys =>
      obtain ⟨h1, h2⟩ := match_words hf h
      refine ⟨tys, htys, h1, h2, ?_, ?_⟩
      · simp only [Fe.Sonatina.H.Ty.hType, htys, List.all_eq_true]
        exact fun t ht => (h2 t ht).hType
      · simp only [Fe.Sonatina.H.sizeOf, htys, Option.bind_eq_bind, Option.bind_some]
        rw [foldl_sizes 0 h2, h1, Nat.zero_add]
    · cases h
  | array elem len =>
    simp only [tyMatchesClass, Bool.and_eq_true] at h
    obtain ⟨⟨hh, -⟩, h⟩ := h
    obtain ⟨h1, h2⟩ := match_words hf h
    refine ⟨_, rfl, h1, h2, by simpa [Fe.Sonatina.H.Ty.hType] using hh, ?_⟩
    simp only [List.length_replicate] at h1
    have he : wordTy elem := h2 elem (by rw [List.mem_replicate]; exact ⟨by omega, rfl⟩)
    simp only [Fe.Sonatina.H.sizeOf, he.sizeOf, Option.map_some, h1, Nat.mul_comm]
  | _ => simp [tyMatchesClass] at h

/-! ## The words of an object -/

/-- Word `i` of block `b` loads as value `i` of `hs`. -/
def FlatAt (st : Fe.Sonatina.H.State) (b : Nat) (hs : List Fe.Sonatina.H.Val) : Prop :=
  ∀ i h, hs[i]? = some h → st.load b (32 * i) (.int 256) = some h

private theorem foldl_loads {structs : List (String × List Fe.Sonatina.Ty)} {st : Fe.Sonatina.H.State} {b fuel : Nat} :
    ∀ {tys : List Fe.Sonatina.Ty} (acc : List Fe.Sonatina.H.Val) (n : Nat) (res : List Fe.Sonatina.H.Val × Nat),
      (∀ t ∈ tys, wordTy t) →
      (tys.foldlM (fun (acc : List Fe.Sonatina.H.Val × Nat) t => do
        let (v, m) ← st.loadTy structs b fuel (0 + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) (acc, n) = some res ↔
      ∃ hs, res = (acc ++ hs, n + 32 * tys.length) ∧ hs.length = tys.length ∧
        ∀ i h, hs[i]? = some h → st.load b (n + 32 * i) (.int 256) = some h)
  | [], acc, n, res, _ => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, List.length_nil, Nat.mul_zero, Nat.add_zero]
    constructor
    · rintro rfl
      exact ⟨[], by simp, rfl, by simp⟩
    · rintro ⟨hs, rfl, h0, -⟩
      rw [List.eq_nil_of_length_eq_zero h0, List.append_nil]
  | t :: ts, acc, n, res, h => by
    have ht := h t List.mem_cons_self
    have hl : st.loadTy structs b fuel (0 + n) t = (st.load b n (.int 256)).map (·, 32) := by
      rw [Nat.zero_add, ← ht.load st b n]
      rcases ht with rfl | ⟨t', rfl⟩ <;> cases fuel <;> simp [Fe.Sonatina.H.State.loadTy]
    simp only [List.foldlM_cons, hl]
    cases hx : st.load b n (.int 256) with
    | none =>
      simp only [Option.map_none, Option.bind_eq_bind, Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨hs, -, h1, h2⟩
      cases hs with
      | nil => simp at h1
      | cons y ys =>
        have := h2 0 y rfl
        rw [Nat.mul_zero, Nat.add_zero, hx] at this
        cases this
    | some x =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      have ih := foldl_loads (st := st) (b := b) (structs := structs) (fuel := fuel) (acc ++ [x]) (n + 32) res
        fun t' ht => h t' (List.mem_cons_of_mem _ ht)
      simp only [Option.bind_eq_bind, Option.pure_def] at ih
      rw [ih]
      constructor
      · rintro ⟨hs, rfl, h1, h2⟩
        refine ⟨x :: hs, by simp only [List.append_assoc, List.singleton_append, List.length_cons]; congr 1; omega,
          by simp [h1], fun i y hy => ?_⟩
        cases i with
        | zero => simp at hy; rw [← hy]; simpa using hx
        | succ i => rw [show n + 32 * (i + 1) = n + 32 + 32 * i by omega]; exact h2 i y (by simpa using hy)
      · rintro ⟨hs, rfl, h1, h2⟩
        cases hs with
        | nil => simp at h1
        | cons y ys =>
          have hy := h2 0 y rfl
          rw [Nat.mul_zero, Nat.add_zero, hx] at hy
          cases hy
          refine ⟨ys, by simp only [List.append_assoc, List.singleton_append, List.length_cons]; congr 1; omega,
            by simpa using h1, fun i z hz => ?_⟩
          rw [show n + 32 + 32 * i = n + 32 * (i + 1) by omega]
          exact h2 (i + 1) z (by simpa using hz)

/-- A typed load of the whole of a flat object: its words. -/
theorem flat_loadTy {structs : List (String × List Fe.Sonatina.Ty)} {fuel b m : Nat} {ty : Fe.Sonatina.Ty}
    {cs : Fields} {st : Fe.Sonatina.H.State} {hv : Fe.Sonatina.H.Val} (hf : cs.flat = true) (h0 : 0 < cs.len)
    (h : tyMatchesClass structs (fuel + 1) ty (.agg cs) = true) :
    st.loadTy structs b (fuel + 1) 0 ty = some (hv, m) ↔
      m = 32 * cs.len ∧ ∃ hs, hv = .agg hs ∧ hs.length = cs.len ∧ FlatAt st b hs := by
  obtain ⟨tys, h1, h2, h3, -, -⟩ := flat_ty hf h0 h
  have hu : st.loadTy structs b (fuel + 1) 0 ty = (tys.foldlM (fun (acc : List Fe.Sonatina.H.Val × Nat) t => do
      let (v, m) ← st.loadTy structs b fuel (0 + acc.2) t
      return (acc.1 ++ [v], acc.2 + m)) ([], 0)).bind fun p => some (.agg p.1, p.2) := by
    cases ty <;> first
      | (simp [Fe.Sonatina.Ty.fieldTys] at h1; done)
      | (rw [Fe.Sonatina.H.State.loadTy] <;>
          first | (intro _ he; cases he; done) | simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def])
  rw [hu, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨p, hp, hq⟩
    obtain ⟨hs, rfl, h4, h5⟩ := (foldl_loads [] 0 p h3).mp hp
    simp only [List.nil_append, Nat.zero_add, Option.some.injEq, Prod.mk.injEq] at hq
    exact ⟨by rw [← hq.2, h2], hs, hq.1.symm, by rw [h4, h2], fun i y hy => by simpa using h5 i y hy⟩
  · rintro ⟨rfl, hs, rfl, h4, h5⟩
    refine ⟨(hs, 32 * cs.len), (foldl_loads [] 0 _ h3).mpr ⟨hs, by simp [h2], by rw [h4, h2], fun i y hy => ?_⟩, rfl⟩
    simpa using h5 i y hy

/-- What `LoadAt` says of a flat object. -/
theorem flat_loadAt {structs : List (String × List Fe.Sonatina.Ty)} {b : Nat} {ty : Fe.Sonatina.Ty}
    {cs : Fields} {st : Fe.Sonatina.H.State} {hv : Fe.Sonatina.H.Val} (hf : cs.flat = true) (h0 : 0 < cs.len)
    (h : tyMatchesClass structs Fe.Sonatina.H.sizeFuel ty (.agg cs) = true) :
    LoadAt structs st b ty hv ↔ ∃ hs, hv = .agg hs ∧ hs.length = cs.len ∧ FlatAt st b hs := by
  obtain ⟨-, -, -, -, h4, h5⟩ := flat_ty (fuel := 63) hf h0 h
  unfold LoadAt
  rw [show Fe.Sonatina.H.sizeFuel = 63 + 1 from rfl, ite_eq_left h4, h5]
  split
  · next he => simp only [Option.some.injEq] at he; omega
  · have := flat_loadTy (fuel := 63) (b := b) (st := st) (hv := hv) (m := 32 * cs.len) hf h0 h
    constructor
    · rintro ⟨m, hm⟩
      exact ((flat_loadTy (fuel := 63) hf h0 h).mp hm).2
    · intro hh
      exact ⟨_, (flat_loadTy (fuel := 63) hf h0 h).mpr ⟨rfl, hh⟩⟩
  · next he => cases he

/-! ## Scalars in words -/

/-- A scalar one word of a flat object holds: an `i256`, or a pointer to a block of the state. -/
def WordVal (st : Fe.Sonatina.H.State) : Fe.Sonatina.H.Val → Prop
  | .int b x => b = 256 ∧ x < 2 ^ 256
  | .ptr b o => b < st.blocks.size ∧ o < 2 ^ 256
  | _ => False

theorem WordVal.length {st : Fe.Sonatina.H.State} {h : Fe.Sonatina.H.Val} (hw : WordVal st h) :
    h.cells.length = 32 := by
  cases h <;> first | exact Fe.Sonatina.H.cells_length _ rfl | exact absurd hw (by simp [WordVal])

theorem WordVal.written {st : Fe.Sonatina.H.State} {h : Fe.Sonatina.H.Val} (hw : WordVal st h) :
    ∀ c ∈ h.cells, c.written = true := by
  cases h <;> simp only [WordVal] at hw <;> simp only [Fe.Sonatina.H.Val.cells, List.mem_map] <;>
    rintro _ ⟨_, _, rfl⟩ <;> rfl

theorem WordVal.frags {st : Fe.Sonatina.H.State} {h : Fe.Sonatina.H.Val} (hw : WordVal st h) :
    ∀ c ∈ h.cells, ∀ b' o' i, c = .frag b' o' i → b' < st.blocks.size := by
  cases h <;> simp only [WordVal] at hw <;> simp only [Fe.Sonatina.H.Val.cells, List.mem_map]
  · rintro _ ⟨_, _, rfl⟩ _ _ _ h; cases h
  · rintro _ ⟨_, _, rfl⟩ _ _ _ h; cases h; exact hw.1

/-- Cells that hold a scalar load as it. -/
theorem WordVal.load {st st' : Fe.Sonatina.H.State} {h : Fe.Sonatina.H.Val} {b o : Nat} (hw : WordVal st h)
    (hc : st'.cellsAt b o 32 = h.cells) : st'.load b o (.int 256) = some h := by
  cases h with
  | agg _ | cref _ _ _ => simp [WordVal] at hw
  | int bx n =>
    obtain ⟨rfl, hn⟩ := hw
    have hm : (Fe.Sonatina.H.Val.int 256 n).cells.mapM (fun c : MByte => c.val? st'.addrOf) =
        some (Fe.Sonatina.H.wordBytes n).toList := by
      simpa [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] using Fe.Sonatina.H.cells_val st' (.int 256 n) rfl
    have hl := Fe.Sonatina.H.cells_length (.int 256 n) rfl
    have hfr : Fe.Sonatina.H.fragsOf (Fe.Sonatina.H.Val.int 256 n).cells = none := by
      cases hcs : (Fe.Sonatina.H.Val.int 256 n).cells with
      | nil => rw [hcs] at hl; simp at hl
      | cons c rest =>
        have hc0 : c ∈ (Fe.Sonatina.H.Val.int 256 n).cells := hcs ▸ List.mem_cons_self
        simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hc0
        obtain ⟨_, _, rfl⟩ := hc0
        simp [Fe.Sonatina.H.fragsOf]
    have hwb : (uInt256OfByteArray ⟨(Fe.Sonatina.H.wordBytes n).toList.toArray⟩).toNat = n := by
      have hba : (⟨(Fe.Sonatina.H.wordBytes n).toList.toArray⟩ : ByteArray) = Fe.Sonatina.H.wordBytes n := by
        rw [Reasoning.Theory.byteArray_toList_eq]
      rw [hba, Fe.Sonatina.H.wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray]
      exact UInt256.toNat_ofNat_of_lt hn
    unfold Fe.Sonatina.H.State.load
    dsimp only
    rw [hc, hm, hfr]
    simp only [hwb, hn, ite_true]
  | ptr b' o' =>
    obtain ⟨-, ho⟩ := hw
    have hfr : Fe.Sonatina.H.fragsOf (Fe.Sonatina.H.Val.ptr b' o').cells = some (b', o') := by
      simp [Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.fragsOf, List.finRange_succ]
    unfold Fe.Sonatina.H.State.load
    dsimp only
    rw [hc, Fe.Sonatina.H.cells_val st' (.ptr b' o') rfl, hfr]
    simp only [ho, ite_true]

/-- A related field of a flat class is a scalar one word holds. -/
theorem ValRel.wordVal {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {c : Class} {x : Value}
    {h : Fe.Sonatina.H.Val} (hrel : StRel G s w st) (hc : c.flatField = true) (hr : ValRel G s c x (some h)) :
    WordVal st h := by
  rcases Class.flatField_inv hc with ⟨sg, rfl⟩ | rfl
  · cases x <;> cases h <;> simp only [ValRel, reduceCtorEq, OfNat.ofNat_ne_one, false_and] at hr
    obtain ⟨rfl, rfl, -, -⟩ := hr
    exact ⟨rfl, Sem.IntTy.pattern_lt ⟨256, sg⟩ _⟩
  · have key : ∀ {blk o}, (∃ e ∈ G.heap, e.block = blk ∧ o ≤ e.len) → WordVal st (.ptr blk o) := by
      rintro blk o ⟨e, he, rfl, ho⟩
      obtain ⟨mb, hmb, -⟩ := hrel.heap.block e he
      have h1 := (hrel.heap.inMem e he).2
      have h2 := hrel.heap.memLt
      unfold UInt256.size at h2
      exact ⟨(Array.getElem?_eq_some_iff.mp hmb).1, by omega⟩
    cases x <;> cases h <;> simp only [ValRel] at hr
    · obtain ⟨e, he, h1, h2, -⟩ := hr; exact key ⟨e, he, h1, h2⟩
    · obtain ⟨e, he, h1, h2, -⟩ := hr; exact key ⟨e, he, h1, h2⟩

end Fe.Link2
