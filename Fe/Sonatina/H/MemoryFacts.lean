import Fe.Sonatina.H.Memory
import Reasoning.Memory

/-!
# H's memory: facts about its cells, writes, allocations and words

Pure facts about `H.State` (`H/Memory.lean`) and `H.Val.cells` (`H/Value.lean`), which the block
injection `Cfg/InjH.lean` and the `keccak_words` window use, and which the placement proofs
(`Stage3/Place/Mem.lean` and after it) use too:

- `State.cell`, `State.bsize`, the cells a range reads (`cellsAt_eq`);
- the blocks after a write (`write_blocks_get?`, `write_blocks_size`, `write_bytes_size`) and the
  cells, address words and sizes (`cell_write`, `addrOf_write`, `bsize_write`), with the set-loop
  `State.write` runs (`foldl_set_getD`, `foldl_set_size`);
- the blocks, cells, address words and sizes after an allocation (`alloc_get?`, `cell_alloc`,
  `addrOf_alloc`, `bsize_alloc`), and after an object allocation (`allocObj_get?`, `allocObj_size`,
  `addrOf_allocObj`);
- the cells of a value (`cells_val`, `cells_length`) and the fragments of a pointer
  (`fragsOf_some`).

They were `Stage3/Place/Mem.lean`'s, in the namespace `Fe.Sonatina.Stage3.Place`; nothing here
mentions the machine's memory or anything of `Stage3/`.
-/

namespace Fe.Sonatina.H

/-! ## H's cells -/

/-- Cell `i` of block `b` (a zero byte past its bytes, or for a block that does not exist). -/
def State.cell (st : H.State) (b i : Nat) : MByte :=
  (st.blocks[b]?.map fun blk => blk.bytes.getD i (.byte 0)).getD (.byte 0)

/-- The size of block `b` (0 for a block that does not exist). -/
def State.bsize (st : H.State) (b : Nat) : Nat :=
  (st.blocks[b]?.map (·.size)).getD 0

theorem cellsAt_eq {st : H.State} {b : Nat} (hb : b < st.blocks.size) (o len : Nat) :
    st.cellsAt b o len = (List.range len).map fun i => st.cell b (o + i) := by
  simp [State.cellsAt, State.cell, Array.getElem?_eq_getElem hb]

/-- The bytes the set-loop of `State.write` leaves: the cells written in the window within the
    array, the old ones elsewhere. -/
theorem foldl_set_getD (o : Nat) (d : MByte) :
    ∀ (cs : List MByte) (k : Nat) (arr : Array MByte) (i : Nat),
    ((cs.zipIdx k).foldl (fun a (c, j) => a.set! (o + j) c) arr).getD i d =
      if o + k ≤ i ∧ i < arr.size then (cs[i - (o + k)]?).getD (arr.getD i d) else arr.getD i d
  | [], k, arr, i => by simp
  | c :: cs, k, arr, i => by
    rw [List.zipIdx_cons, List.foldl_cons, foldl_set_getD o d cs (k + 1) (arr.set! (o + k) c) i]
    have hset : ∀ j, (arr.set! (o + k) c).getD j d =
        if o + k = j ∧ j < arr.size then c else arr.getD j d := by
      intro j
      simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds]
      by_cases h1 : o + k = j
      · subst h1
        by_cases h2 : o + k < arr.size
        · simp [h2]
        · simp [h2, Array.getElem?_eq_none (by omega : arr.size ≤ o + k)]
      · simp [h1]
    simp only [Array.size_setIfInBounds, Array.set!_eq_setIfInBounds] at hset ⊢
    rcases Nat.lt_trichotomy i (o + k) with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), hset, if_neg (by omega)]
    · subst h
      rw [if_neg (by omega), hset]
      by_cases h2 : o + k < arr.size
      · rw [if_pos ⟨rfl, h2⟩, if_pos ⟨le_refl _, h2⟩]; simp
      · rw [if_neg (by omega), if_neg (by omega)]
    · rw [hset, if_neg (show ¬ (o + k = i ∧ i < arr.size) by omega)]
      by_cases h2 : i < arr.size
      · rw [if_pos ⟨by omega, h2⟩, if_pos ⟨by omega, h2⟩]
        have : i - (o + k) = (i - (o + (k + 1))) + 1 := by omega
        rw [this, List.getElem?_cons_succ]
      · rw [if_neg (by omega), if_neg (by omega)]

theorem foldl_set_size (o : Nat) :
    ∀ (cs : List MByte) (k : Nat) (arr : Array MByte),
    ((cs.zipIdx k).foldl (fun a (c, j) => a.set! (o + j) c) arr).size = arr.size
  | [], _, _ => rfl
  | c :: cs, k, arr => by
    rw [List.zipIdx_cons, List.foldl_cons, foldl_set_size o cs (k + 1)]
    simp

theorem write_blocks_size (st : H.State) (b o : Nat) (cs : List MByte) :
    (st.write (.at b o) cs).blocks.size = st.blocks.size := by
  simp [State.write]

theorem write_blocks_get? (st : H.State) (b o : Nat) (cs : List MByte) (b' : Nat) :
    (st.write (.at b o) cs).blocks[b']? = st.blocks[b']?.map fun blk =>
      if b' = b then { blk with bytes := cs.zipIdx.foldl (fun a (c, i) => a.set! (o + i) c) blk.bytes }
      else blk := by
  simp only [State.write, Array.getElem?_modify]
  by_cases h : b = b' <;> simp [h, eq_comm]

/-- A write changes no block's address word. -/
theorem addrOf_write (st : H.State) (r : H.Range) (cs : List MByte) :
    (st.write r cs).addrOf = st.addrOf := by
  funext b'
  cases r with
  | empty => rfl
  | «at» b o =>
    simp only [State.addrOf, write_blocks_get?, Option.map_map]
    congr 1
    cases st.blocks[b']? with
    | none => rfl
    | some blk => simp only [Option.map_some, Function.comp_apply]; split <;> rfl

theorem bsize_write (st : H.State) (r : H.Range) (cs : List MByte) (b' : Nat) :
    (st.write r cs).bsize b' = st.bsize b' := by
  cases r with
  | empty => rfl
  | «at» b o =>
    simp only [State.bsize, write_blocks_get?, Option.map_map]
    cases st.blocks[b']? with
    | none => rfl
    | some blk => simp only [Option.map_some, Function.comp_apply]; split <;> rfl

theorem write_bytes_size (st : H.State) (b o : Nat) (cs : List MByte) (b' : Nat) :
    ((st.write (.at b o) cs).blocks[b']?.map (·.bytes.size)) = st.blocks[b']?.map (·.bytes.size) := by
  rw [write_blocks_get?]
  cases st.blocks[b']? with
  | none => rfl
  | some blk =>
    simp only [Option.map_some]
    split
    · exact congrArg some (foldl_set_size o cs 0 blk.bytes)
    · rfl

/-- The cells after a write to an existing block: those written, in the window, the old ones
    elsewhere (a write within the block's bytes). -/
theorem cell_write (st : H.State) (b o : Nat) (cs : List MByte) (b' i : Nat)
    (hb : b < st.blocks.size) (hsz : o + cs.length ≤ st.blocks[b].bytes.size) :
    (st.write (.at b o) cs).cell b' i =
      if b' = b ∧ o ≤ i then (cs[i - o]?).getD (st.cell b' i) else st.cell b' i := by
  simp only [State.cell, write_blocks_get?, Option.map_map]
  by_cases hbb : b' = b
  · subst hbb
    rw [Array.getElem?_eq_getElem hb]
    simp only [Option.map_some, Function.comp_apply, if_true, Option.getD_some, true_and]
    rw [foldl_set_getD o (.byte 0) cs 0 _ i]
    simp only [Nat.add_zero]
    by_cases h1 : o ≤ i
    · rw [if_pos h1]
      by_cases h2 : i < st.blocks[b'].bytes.size
      · rw [if_pos ⟨h1, h2⟩]
      · rw [if_neg (by omega), List.getElem?_eq_none (by omega)]; rfl
    · rw [if_neg (by omega), if_neg h1]
  · rw [if_neg (by omega)]
    cases st.blocks[b']? with
    | none => rfl
    | some blk => simp [hbb]

/-! ## Allocation -/

theorem alloc_get? (st : H.State) (k : BlockKind) (n a : Nat) (fresh : List UInt8) (b : Nat) :
    (st.alloc k n a fresh).blocks[b]? =
      if b = st.blocks.size then some ⟨n, (fresh.map MByte.byte).toArray, a, k⟩
      else st.blocks[b]? := by
  simp only [State.alloc, Array.getElem?_push]

theorem addrOf_alloc (st : H.State) (k : BlockKind) (n a : Nat) (fresh : List UInt8) (b : Nat) :
    (st.alloc k n a fresh).addrOf b = if b = st.blocks.size then a else st.addrOf b := by
  simp only [State.addrOf, alloc_get?]
  split <;> simp

theorem cell_alloc (st : H.State) (k : BlockKind) (n a : Nat) (fresh : List UInt8) (b i : Nat) :
    (st.alloc k n a fresh).cell b i =
      if b = st.blocks.size then (if h : i < fresh.length then .byte (fresh[i]'h) else .byte 0)
      else st.cell b i := by
  simp only [State.cell, alloc_get?]
  split
  · simp only [Option.map_some, Option.getD_some, Array.getD_eq_getD_getElem?,
      List.getElem?_toArray, List.getElem?_map]
    split
    · next h => simp [List.getElem?_eq_getElem h]
    · next h => simp [List.getElem?_eq_none (by omega : fresh.length ≤ i)]
  · rfl

theorem bsize_alloc (st : H.State) (k : BlockKind) (n a : Nat) (fresh : List UInt8) (b : Nat) :
    (st.alloc k n a fresh).bsize b = if b = st.blocks.size then n else st.bsize b := by
  simp only [State.bsize, alloc_get?]
  split <;> simp

/-- The blocks after an object allocation: the new one, its cells all unwritten. -/
theorem allocObj_get? (st : H.State) (n a : Nat) (fresh : List UInt8) (b : Nat) :
    (st.allocObj n a fresh).blocks[b]? =
      if b = st.blocks.size then some ⟨n, (fresh.map MByte.unw).toArray, a, .obj⟩
      else st.blocks[b]? := by
  simp only [State.allocObj, Array.getElem?_push]

theorem allocObj_size (st : H.State) (n a : Nat) (fresh : List UInt8) :
    (st.allocObj n a fresh).blocks.size = st.blocks.size + 1 := by
  simp [State.allocObj]

theorem addrOf_allocObj (st : H.State) (n a : Nat) (fresh : List UInt8) (b : Nat) :
    (st.allocObj n a fresh).addrOf b = if b = st.blocks.size then a else st.addrOf b := by
  simp only [State.addrOf, allocObj_get?]
  split <;> simp

/-! ## Words in cells -/

theorem wordBytes_size (x : Nat) : (wordBytes x).size = 32 :=
  Reasoning.Theory.toByteArray_size _

theorem toList_length (bs : ByteArray) : bs.toList.length = bs.size := by
  rw [Reasoning.Theory.byteArray_toList_eq, Array.length_toList]; rfl

/-- The 32 bytes of a word, by index, are its byte list. -/
theorem finRange_get! (bs : ByteArray) (h : bs.size = 32) :
    (List.finRange 32).map (fun (i : Fin 32) => bs.get! (i : Nat)) = bs.toList := by
  rw [Reasoning.Theory.byteArray_toList_eq]
  apply List.ext_getElem
  · rw [List.length_map, List.length_finRange, Array.length_toList]
    exact h.symm
  · intro k h1 h2
    rw [List.getElem_map, List.getElem_finRange, Array.getElem_toList]
    rcases bs with ⟨arr⟩
    have hk : k < arr.size := by simpa using h2
    show arr[k]! = arr[k]
    exact getElem!_pos arr k hk

/-- The byte values of the cells a typed store of a scalar writes are the 32 big-endian bytes of
    the stored value's word. -/
theorem cells_val (st : H.State) (v : H.Val) (hv : v.isScalar = true) :
    v.cells.map (·.val st.addrOf) = (wordBytes (st.word v)).toList := by
  cases v with
  | int bits x =>
    simp only [H.Val.cells, List.map_map, Function.comp_def, MByte.val, List.map_id']
    rfl
  | ptr b o =>
    simp only [H.Val.cells, List.map_map]
    exact finRange_get! _ (wordBytes_size _)
  | agg fs => simp [H.Val.isScalar] at hv
  | cref _ g p => simp [H.Val.isScalar] at hv

theorem cells_length (v : H.Val) (hv : v.isScalar = true) : v.cells.length = 32 := by
  cases v with
  | int bits x => simp only [H.Val.cells, List.length_map, toList_length, wordBytes_size]
  | ptr b o => simp [H.Val.cells]
  | agg fs => simp [H.Val.isScalar] at hv
  | cref _ g p => simp [H.Val.isScalar] at hv

theorem fragsOf_some {cs : List MByte} {b o : Nat} (h : fragsOf cs = some (b, o)) :
    cs = (List.finRange 32).map (.frag b o) := by
  unfold fragsOf at h
  split at h
  · split at h
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact he
    · cases h
  · cases h

end Fe.Sonatina.H
