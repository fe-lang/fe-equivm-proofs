import Fe.Sonatina.H.MemoryFacts
import Fe.Sonatina.Stage3.Place.Word
import Fe.Sonatina.Steps.Mem

/-!
# Memory: the machine's bytes and H's cells

The machine IR's memory is one byte array (`World.memory`), read with zero padding past its end;
`mem m a` is its byte at address `a`.  H's memory is its blocks' cells (`H/Memory.lean`).  The
simulation (`Place/Inv.lean`) relates the two byte by byte: the byte at `j b + i` is the value
of cell `i` of block `b`.  This file gives each side's operations byte by byte:

- the machine's: `mem_write` (every write is a `ByteArray.write`, `Steps.write_getD`), and
  `readWithPadding_of_mem` (a padded read is the list of its bytes);
- H's: `State.cell`, `State.bsize`, the cells after `State.write` (`cell_write`) and after an
  allocation (`cell_alloc`), the cells a range reads (`cellsAt_eq`), and that neither changes a
  block's address word or size or the number of blocks, are `H/MemoryFacts.lean`'s (they mention
  nothing of the machine, and `Cfg/` uses them);
- between them: a read of a block whose bytes agree with the machine's reads the same bytes
  (`bytes_of_agree`), and the typed load of 32 cells is the machine's word of them
  (`load_word`).
-/

namespace Fe.Sonatina.Stage3.Place

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-! ## Machine memory -/

/-- The byte at address `a` of the machine's memory: zero past its end. -/
def mem (m : ByteArray) (a : Nat) : UInt8 := m.data.getD a 0

theorem mem_write (src : ByteArray) (sa : Nat) (m : ByteArray) (da len i : Nat) :
    mem (src.write sa m da len) i =
      if da ≤ i ∧ i < da + len then src.data.getD (sa + (i - da)) 0 else mem m i :=
  write_getD src sa m da len i

/-- A padded read is the list of the bytes it covers. -/
theorem readWithPadding_of_mem {m : ByteArray} {a n : Nat} {l : List UInt8} (hl : l.length = n)
    (h : ∀ i (hi : i < n), mem m (a + i) = l[i]'(hl ▸ hi)) :
    m.readWithPadding a n = ⟨l.toArray⟩ := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.size_data, Check.readWithPadding_size', List.size_toArray, hl]
  · intro i h1 h2
    have hi : i < n := by simpa [Check.readWithPadding_size'] using h1
    have e := Check.readWithPadding_getD m a n i hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at e
    rw [e]
    simp only [List.getElem_toArray]
    exact h i hi

/-! ## Reads that agree -/

/-- A range of no cells reads no bytes. -/
theorem readBytes_empty {st : H.State} {len : Nat} {bs : ByteArray}
    (h : st.readBytes .empty len = some bs) : bs = ⟨#[]⟩ := by
  simp only [State.readBytes, State.cells, List.mapM_nil, Option.pure_def, Option.map_some,
    Option.some.injEq] at h
  exact h.symm

theorem readWithPadding_zero (m : ByteArray) (a : Nat) : m.readWithPadding a 0 = ⟨#[]⟩ :=
  readWithPadding_of_mem (l := []) (n := 0) rfl (fun i hi => absurd hi (Nat.not_lt_zero _))

/-- A block whose bytes agree with the machine's from `A`: a range of it that H reads (it holds no
    poison cell) reads the machine's bytes there. -/
theorem bytes_of_agree {st : H.State} {m : ByteArray} {b o len A : Nat} (hb : b < st.blocks.size)
    (hag : ∀ i, i < len → (st.cell b (o + i)).Holds st.addrOf (mem m (A + i))) {bs : ByteArray}
    (h : st.readBytes (.at b o) len = some bs) : m.readWithPadding A len = bs := by
  simp only [State.readBytes, State.cells, cellsAt_eq hb, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨hlen, hget⟩ := mapM_val?_getElem hl
  rw [List.length_map, List.length_range] at hlen
  refine readWithPadding_of_mem hlen fun i hi => ?_
  have := hget i (by rw [List.length_map, List.length_range]; exact hi)
  rw [List.getElem_map, List.getElem_range] at this
  exact (hag i hi _ this).symm

/-! ## Words in cells -/

/-- A typed load gives the pointer whose fragments the cells are, or an integer whose value is
    the machine word of the cells' bytes. -/
theorem load_cases {st : H.State} {b o : Nat} {ty : Ty} {v : H.Val}
    (h : st.load b o ty = some v) :
    (∃ b' o', fragsOf (st.cellsAt b o 32) = some (b', o') ∧ v = .ptr b' o') ∨
      ∃ n bs, st.readBytes (.at b o) 32 = some bs ∧
        v = .int n (Ethereum.uInt256OfByteArray bs).toNat := by
  unfold State.load at h
  simp only at h
  split at h
  · cases h
  · next bs hbs =>
    have hrb : st.readBytes (.at b o) 32 = some ⟨bs.toArray⟩ := by
      simp [State.readBytes, State.cells, hbs]
    split at h <;> (try split at h) <;>
      first
      | (cases h; exact Or.inl ⟨_, _, by assumption, rfl⟩)
      | (cases h; exact Or.inr ⟨_, _, hrb, rfl⟩)
      | cases h

/-- A typed load succeeds only on 32 cells that hold bytes. -/
theorem load_readBytes {st : H.State} {b o : Nat} {ty : Ty} {v : H.Val}
    (h : st.load b o ty = some v) : ∃ bs, st.readBytes (.at b o) 32 = some bs := by
  unfold State.load at h
  simp only at h
  split at h
  · cases h
  · next bs hbs => exact ⟨⟨bs.toArray⟩, by simp [State.readBytes, State.cells, hbs]⟩

/-- The word of a typed load of 32 cells is the machine word of their byte values. -/
theorem load_word {st : H.State} {b o : Nat} {ty : Ty} {v : H.Val}
    (h : st.load b o ty = some v) {bs : ByteArray} (hbs : st.readBytes (.at b o) 32 = some bs) :
    (Ethereum.uInt256OfByteArray bs).toNat = st.word v := by
  rcases load_cases h with ⟨b', o', hf, rfl⟩ | ⟨n, bs', hbs', rfl⟩
  · have hc := fragsOf_some hf
    have hb : st.readBytes (.at b o) 32 = some (wordBytes ((st.addrOf b' + o') % 2 ^ 256)) := by
      simp only [State.readBytes, State.cells]
      rw [hc]
      have e := finRange_get! (wordBytes ((st.addrOf b' + o') % 2 ^ 256)) (wordBytes_size _)
      rw [Reasoning.Theory.byteArray_toList_eq] at e
      rw [mapM_val?_map st.addrOf (MByte.frag b' o') (fun i : Fin 32 =>
        (wordBytes ((st.addrOf b' + o') % 2 ^ 256)).get! i) (fun _ => rfl)]
      simp only [Option.map_some, Option.some.injEq]
      apply ByteArray.ext
      rw [← @Array.toArray_toList _ (wordBytes _).data, ← e]
    rw [hb] at hbs
    cases hbs
    rw [wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
  · rw [hbs'] at hbs
    cases hbs
    rfl

end Fe.Sonatina.Stage3.Place
