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

/-- A block whose bytes agree with the machine's from `A`: a range of it reads the machine's
    bytes there. -/
theorem bytes_of_agree {st : H.State} {m : ByteArray} {b o len A : Nat} (hb : b < st.blocks.size)
    (hag : ∀ i, i < len → mem m (A + i) = (st.cell b (o + i)).val st.addrOf) :
    m.readWithPadding A len = st.bytes (.at b o) len := by
  simp only [State.bytes, State.cells, cellsAt_eq hb]
  exact readWithPadding_of_mem (by simp) fun i hi => by simp [hag i hi]

/-! ## Words in cells -/

/-- A typed load gives the pointer whose fragments the cells are, or an integer whose value is
    the machine word of the cells' bytes. -/
theorem load_cases {st : H.State} {b o : Nat} {ty : Ty} {v : H.Val}
    (h : st.load b o ty = some v) :
    (∃ b' o', fragsOf (st.cellsAt b o 32) = some (b', o') ∧ v = .ptr b' o') ∨
      ∃ n, v = .int n (Ethereum.uInt256OfByteArray (st.bytes (.at b o) 32)).toNat := by
  unfold State.load at h
  simp only at h
  split at h <;> (try split at h) <;>
    first
    | (cases h; exact Or.inl ⟨_, _, by assumption, rfl⟩)
    | (cases h; exact Or.inr ⟨_, rfl⟩)
    | cases h

/-- The word of a typed load of 32 cells is the machine word of their byte values. -/
theorem load_word {st : H.State} {b o : Nat} {ty : Ty} {v : H.Val}
    (h : st.load b o ty = some v) :
    (Ethereum.uInt256OfByteArray (st.bytes (.at b o) 32)).toNat = st.word v := by
  rcases load_cases h with ⟨b', o', hf, rfl⟩ | ⟨n, rfl⟩
  · have hc := fragsOf_some hf
    have hb : st.bytes (.at b o) 32 = wordBytes ((st.addrOf b' + o') % 2 ^ 256) := by
      simp only [State.bytes, State.cells]
      rw [hc]
      have e := finRange_get! (wordBytes ((st.addrOf b' + o') % 2 ^ 256)) (wordBytes_size _)
      rw [Reasoning.Theory.byteArray_toList_eq] at e
      apply ByteArray.ext
      rw [← @Array.toArray_toList _ (wordBytes _).data, ← e, List.map_map]
      rfl
    rw [hb, wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
  · rfl

end Fe.Sonatina.Stage3.Place
