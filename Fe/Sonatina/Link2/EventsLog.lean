import Fe.Sonatina.Link2.Rel
import Fe.Sonatina.Link2.Blocks
import Fe.Sonatina.H.MemoryFacts

/-!
# Link 2 M4: Event log semantics (`evm_log0..4`), ABI buffer helpers, and `assert!` message revert blocks

Purely additive M4 semantic foundation (zero edits to M3 files):
- `StRel.logRange`, `StRel.logRange_static`, `StRel.logEmpty`, and per-arity `StRel.log0`..`StRel.log4`:
  executing `evm_logK` (`K ≤ 4`) on a tracked heap buffer `(e ∈ G.heap, off + n ≤ e.len)` with `Written`
  bytes in `[off, off + n)` matches `specHost.log` / `Fe.EVM.emit`, handling both non-static
  (`I.perm = true`, preserving `StRel` via `StRel.setWorld`) and static (`I.perm = false`, both failing
  `.static`), plus the zero-length (`n = 0`) case.
- Reusable H-side ABI payload / buffer lemmas (`ptrOffset_binVal`, `zeroMem_stepInst`,
  `mstore_word_stepInst`, `wordsBytes`, `wordsBytes_size`, `wordsBytes_get!`, `readBytes_of_cells`),
  non-overlapping with M3 `Heap.lean`.
- `assertMsgBlockOk`, `stepExits_assertMsg`, and `assertMsgBlock_sound`: verifies `fail (.assert (some msg))`
  blocks lowered to `evm_malloc + ptr_to_int + mstore*k + evm_revert` against `Fe.Sem.assertData msg`
  (needed by `FeERC20` `transfer` and `transferFrom`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection MemBlock stepInst stepTerm evmH
  bindVals evalOp binVal ExecBody ExecBlocks BOut FOut Outcome MByte wordBytes heapBudget align32)

/-! ## Section 1: `StRel.logRange` and `evm_log0..4` -/

private theorem ba_get!_eq_data (bs : ByteArray) (i : Nat) (hi : i < bs.size) :
    bs.get! i = bs.data[i] := by
  change bs.data[i]! = bs.data[i]
  exact getElem!_pos bs.data i hi

private theorem ba_append_get!_left (a b : ByteArray) {i : Nat} (hi : i < a.size) :
    (a ++ b).get! i = a.get! i := by
  have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [ba_get!_eq_data _ _ h1, ba_get!_eq_data _ _ hi]
  simp only [ByteArray.data_append, Array.getElem_append_left hi]

private theorem ba_append_get!_right (a b : ByteArray) {i : Nat} (hge : a.size ≤ i) (hi : i < a.size + b.size) :
    (a ++ b).get! i = b.get! (i - a.size) := by
  have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; exact hi
  have h2 : i - a.size < b.size := by omega
  rw [ba_get!_eq_data _ _ h1, ba_get!_eq_data _ _ h2]
  simp only [ByteArray.data_append, Array.getElem_append_right hge]
  rfl

private theorem ba_extract_size (m : ByteArray) (lo hi : Nat) :
    (m.extract lo hi).size = min hi m.size - lo := by
  simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.size]
  simp [Array.size_extract]
  omega

private theorem ba_extract_data (m : ByteArray) (lo hi : Nat) :
    (m.extract lo hi).data = m.data.extract lo (lo + (hi - lo)) := by
  change (ByteArray.copySlice m lo ByteArray.empty 0 (hi - lo)).data = _
  rw [ByteArray.copySlice]
  have hempty : ByteArray.empty.data = #[] := rfl
  simp only [hempty, Array.extract_empty, Array.empty_append, Array.append_empty]

private theorem array_getElem_of_eq {α : Type} {a b : Array α} (h : a = b) (i : Nat) (ha : i < a.size) :
    a[i] = b[i]'(h ▸ ha) := by
  subst h; rfl

private theorem ba_extract_get! (m : ByteArray) (lo hi i : Nat) (hhi : hi ≤ m.size) (hlt : i < hi - lo) :
    (m.extract lo hi).get! i = m.get! (lo + i) := by
  have hsz : (m.extract lo hi).size = hi - lo := by rw [ba_extract_size]; omega
  have h1 : i < (m.extract lo hi).size := by omega
  have h2 : lo + i < m.size := by omega
  rw [ba_get!_eq_data _ _ h1, ba_get!_eq_data _ _ h2]
  rw [array_getElem_of_eq (ba_extract_data m lo hi) i h1, Array.getElem_extract]

private theorem ba_zeroes_size (n : Nat) : (ByteArray.zeroes n).size = n := by
  simp [ByteArray.zeroes, ByteArray.size]

private theorem readWithPadding_size_of_fit (m : ByteArray) (addr len : Nat)
    (hfit : addr + len ≤ m.size) :
    (m.readWithPadding addr len).size = len := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  dsimp only
  by_cases hge : addr ≥ m.size
  · have hlen0 : len = 0 := by omega
    subst hlen0
    simp [ba_zeroes_size]
  · simp only [hge, ↓reduceIte]
    have h1 : (m.extract addr (addr + min len m.size)).size = len := by
      rw [ba_extract_size]; omega
    rw [ByteArray.size_append, h1, Nat.sub_self, ba_zeroes_size, Nat.add_zero]

private theorem readWithPadding_get!_of_fit (m : ByteArray) (addr len i : Nat)
    (hfit : addr + len ≤ m.size) (hi : i < len) :
    (m.readWithPadding addr len).get! i = m.get! (addr + i) := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  dsimp only
  have hge : ¬ (addr ≥ m.size) := by omega
  simp only [hge, ↓reduceIte]
  have hmin : min len m.size = len := Nat.min_eq_left (by omega)
  rw [hmin]
  have hex : (m.extract addr (addr + len)).size = len := by rw [ba_extract_size]; omega
  rw [ba_append_get!_left _ _ (by omega)]
  exact ba_extract_get! m addr (addr + len) i hfit (by omega)

theorem ba_toList_eq_data_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  have hrec : ∀ n k (acc : List UInt8), bs.size - k = n →
      ByteArray.toList.loop bs k acc = acc.reverse ++ bs.data.toList.drop k := by
    intro n
    induction n with
    | zero =>
      intro k acc hk
      unfold ByteArray.toList.loop
      have hge : ¬ (k < bs.size) := by omega
      simp only [hge, ↓reduceIte]
      have hdrop : bs.data.toList.drop k = [] := List.drop_eq_nil_of_le (by change bs.size ≤ k; omega)
      rw [hdrop, List.append_nil]
    | succ n ih =>
      intro k acc hk
      unfold ByteArray.toList.loop
      have hlt : k < bs.size := by omega
      simp only [hlt, ↓reduceIte]
      rw [ih (k + 1) (bs.get! k :: acc) (by omega)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      have hlt' : k < bs.data.toList.length := by simpa using hlt
      rw [ba_get!_eq_data bs k hlt]
      rw [← List.getElem_cons_drop hlt']
      rfl
  unfold ByteArray.toList
  rw [hrec bs.size 0 [] (by omega)]
  simp

private theorem byteArray_mk_toList (bs : ByteArray) : ByteArray.mk bs.toList.toArray = bs := by
  rw [ba_toList_eq_data_toList]

private theorem mapM_val?_cellsAt_eq {st : Fe.Sonatina.H.State} {b off len : Nat} {bs : ByteArray}
    (hb : b < st.blocks.size) (hlen : bs.size = len)
    (hplain : ∀ i < len, PlainByte st b (off + i) (bs.get! i)) :
    ((st.cellsAt b off len).mapM fun c : MByte => c.val? st.addrOf) = some bs.toList := by
  rw [Fe.Sonatina.H.cellsAt_eq hb off len]
  have hlenL : bs.toList.length = len := by rw [Fe.Sonatina.H.toList_length, hlen]
  have haux : ∀ (k : Nat), k ≤ len →
      ((List.range k).map fun i => st.cell b (off + i)).mapM (fun c : MByte => c.val? st.addrOf) =
        some ((List.range k).map fun i => bs.get! i) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkle
      rw [List.range_succ, List.map_append, List.mapM_append, ih (by omega)]
      obtain ⟨blk, hblk, hbyte⟩ := hplain k (by omega)
      have hcell : st.cell b (off + k) = .byte (bs.get! k) := by
        simp [Fe.Sonatina.H.State.cell, hblk, hbyte]
      simp [hcell, MByte.val?, List.map_append]
  rw [haux len (Nat.le_refl len)]
  congr 1
  apply List.ext_getElem
  · simp [hlenL]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < bs.size := by omega
    rw [ba_get!_eq_data _ _ hi]
    have htl := ba_toList_eq_data_toList bs
    exact (List.getElem_of_eq htl _).symm

/-- Reading `n` written bytes from a tracked heap block `e ∈ G.heap` in H yields the exact same
    `ByteArray` as `w.memory.readWithPadding (e.addr + off) n`. -/
theorem StRel.readHeapRange {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {e : HeapEntry} {off n : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + n ≤ e.len) (hwrap : off + n < 2 ^ 256)
    (hwrit : ∀ i < n, Written G e.block (off + i)) :
    ∃ r, st.range (.ptr e.block off) n = some r ∧
      st.readBytes r n = some (w.memory.readWithPadding (e.addr + off) n) := by
  obtain ⟨hmemGe, hmemLe⟩ := hrel.heap.inMem e he
  have hmemFit : (e.addr + off) + n ≤ w.memory.size := by omega
  cases n with
  | zero =>
    refine ⟨.empty, ?_, ?_⟩
    · simp [Fe.Sonatina.H.State.range]
    · have hzero : w.memory.readWithPadding (e.addr + off) 0 = ByteArray.empty := by
        apply ByteArray.ext
        apply Array.ext
        · change (w.memory.readWithPadding (e.addr + off) 0).size = ByteArray.empty.size
          rw [readWithPadding_size_of_fit w.memory (e.addr + off) 0 (by omega), ByteArray.size_empty]
        · intro i h1
          have hsz := readWithPadding_size_of_fit w.memory (e.addr + off) 0 (by omega)
          change i < (w.memory.readWithPadding (e.addr + off) 0).size at h1
          omega
      rw [hzero]
      simp [Fe.Sonatina.H.State.readBytes, Fe.Sonatina.H.State.cells]
      rfl
  | succ m =>
    obtain ⟨blk, hblk, _, hsz⟩ := hrel.heap.block e he
    have hlt : e.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    refine ⟨.at e.block off, ?_, ?_⟩
    · simp only [Fe.Sonatina.H.State.range, Nat.succ_ne_zero, ↓reduceIte, hblk]
      split
      · rfl
      · next hnot => exfalso; exact hnot ⟨by omega, by omega⟩
    · simp only [Fe.Sonatina.H.State.readBytes, Fe.Sonatina.H.State.cells]
      have hmemFit' : e.addr + off + (m + 1) ≤ w.memory.size := by omega
      have hm := mapM_val?_cellsAt_eq (st := st) (b := e.block) (off := off) (len := m + 1)
        (bs := w.memory.readWithPadding (e.addr + off) (m + 1)) hlt
        (readWithPadding_size_of_fit w.memory (e.addr + off) (m + 1) hmemFit')
        (fun i hi => by
          rw [readWithPadding_get!_of_fit w.memory (e.addr + off) (m + 1) i hmemFit' hi, Nat.add_assoc]
          exact hrel.heap.bytes e he (off + i) (by omega) (hwrit i (by omega)))
      rw [hm]
      simp [byteArray_mk_toList]

private theorem uword_map_int256 (st : Fe.Sonatina.H.State) (topics : List Nat) :
    (topics.map (Fe.Sonatina.H.Val.int 256)).map st.uword = topics.map UInt256.ofNat := by
  induction topics with
  | nil => rfl
  | cons t ts ih =>
    simp [Fe.Sonatina.H.State.uword, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, ih]

private theorem log_arity_eq {k : Nat} (hk : k ≤ 4) :
    (Fe.Sonatina.EvmOp.log k).arity = some (k + 2, 0) := by
  simp [Fe.Sonatina.EvmOp.arity, hk]

private theorem log_memFree_false (k : Nat) :
    (Fe.Sonatina.EvmOp.log k).memFree = false := rfl

/-- **Main M4 log theorem (non-static call)**: executing `evm_log k` (`k ≤ 4`, `topics.length = k`)
    on a tracked heap buffer `e ∈ G.heap` (`off + n ≤ e.len`, written in `[off, off + n)`) matches
    `specHost.log` (`Fe.EVM.emit`) and preserves `StRel` via `StRel.setWorld` (carrying `HeapRel`
    unchanged across M3's extra `HeapRel` fields). -/
theorem StRel.logRange {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {e : HeapEntry} {off n k : Nat} {topics : List Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + n ≤ e.len) (hwrap : off + n < 2 ^ 256)
    (hwrit : ∀ i < n, Written G e.block (off + i))
    (hk : k ≤ 4) (htlen : topics.length = k)
    (hperm : I.perm = true) :
    let bs := w.memory.readWithPadding (e.addr + off) n
    let logEntry : LogEntry := ⟨I.codeOwner, (topics.map UInt256.ofNat).toArray, bs⟩
    let w' : World := { w with logs := w.logs.push logEntry }
    let st' : Fe.Sonatina.H.State := { st with world := { st.world with logs := st.world.logs.push logEntry } }
    evmH I st (.log k) (.ptr e.block off :: .int 256 n :: topics.map (.int 256)) = .ok [] st' ∧
    ((specHost regionLen creations).log topics.toArray bs).exec I w = some (.ok ((), w')) ∧
    StRel G s w' st' := by
  obtain ⟨r, hr, hrb⟩ := hrel.readHeapRange he hfit hwrap hwrit
  have hword : st.word (.int 256 n) = n := rfl
  have htopics : (topics.map (Fe.Sonatina.H.Val.int 256)).map st.uword = topics.map UInt256.ofNat :=
    uword_map_int256 st topics
  have htopArr : (topics.toArray.map UInt256.ofNat) = (topics.map UInt256.ofNat).toArray := by
    simp [List.map_toArray]
  have hari : ((Fe.Sonatina.EvmOp.log k).arity.map (·.1) != some (topics.length + 2)) = false := by
    rw [log_arity_eq hk, htlen]; simp
  have hlenArg : (.ptr e.block off :: .int 256 n :: topics.map (Fe.Sonatina.H.Val.int 256)).length =
      topics.length + 2 := by simp
  set bs := w.memory.readWithPadding (e.addr + off) n
  set logEntry : LogEntry := ⟨I.codeOwner, (topics.map UInt256.ofNat).toArray, bs⟩
  have hstep : evmH I st (.log k) (.ptr e.block off :: .int 256 n :: topics.map (.int 256)) =
      .ok [] { st with world := { st.world with logs := st.world.logs.push logEntry } } := by
    unfold evmH
    rw [hlenArg, hari, log_memFree_false]
    simp only [Bool.false_eq_true, ↓reduceIte, hperm, hword, hr, hrb, Fe.Sonatina.H.liftFe, htopics, Fe.EVM.exec_emit]
    rfl
  have hspec : ((specHost regionLen creations).log topics.toArray bs).exec I w =
      some (.ok ((), { w with logs := w.logs.push logEntry })) := by
    change (Fe.EVM.emit (topics.toArray.map UInt256.ofNat) bs).exec I w = _
    rw [Fe.EVM.exec_emit, hperm, htopArr]
    rfl
  obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := hrel.world
  have hworld : WorldRel
      { w with logs := w.logs.push logEntry }
      { st with world := { st.world with logs := st.world.logs.push logEntry } } :=
    ⟨hw1, by simp [hw2], hw3, hw4, hw5⟩
  exact ⟨hstep, hspec, hrel.setWorld hworld rfl rfl rfl⟩

/-- **Main M4 log theorem (static call)**: under `I.perm = false`, both `evm_log k` and `specHost.log`
    fail immediately with `.static`. -/
theorem StRel.logRange_static {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {p : Fe.Sonatina.H.Val} {n k : Nat} {topics : List Nat} {bs : ByteArray}
    (hk : k ≤ 4) (htlen : topics.length = k) (hperm : I.perm = false) :
    evmH I st (.log k) (p :: .int 256 n :: topics.map (.int 256)) = .exit .static ∧
    ((specHost regionLen creations).log topics.toArray bs).exec I w = some (.error .static) := by
  have hari : ((Fe.Sonatina.EvmOp.log k).arity.map (·.1) != some (topics.length + 2)) = false := by
    rw [log_arity_eq hk, htlen]; simp
  have hlenArg : (p :: .int 256 n :: topics.map (Fe.Sonatina.H.Val.int 256)).length =
      topics.length + 2 := by simp
  constructor
  · unfold evmH
    rw [hlenArg, hari, log_memFree_false]
    simp [hperm]
  · change (Fe.EVM.emit (topics.toArray.map UInt256.ofNat) bs).exec I w = _
    rw [Fe.EVM.exec_emit, hperm]; rfl

/-- Zero-length `evm_log k` (does not require `p` to point into a heap entry). -/
theorem StRel.logEmpty {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {p : Fe.Sonatina.H.Val} {addr k : Nat} {topics : List Nat}
    (hrel : StRel G s w st) (hk : k ≤ 4) (htlen : topics.length = k) (hperm : I.perm = true) :
    let logEntry : LogEntry := ⟨I.codeOwner, (topics.map UInt256.ofNat).toArray, ByteArray.empty⟩
    let w' : World := { w with logs := w.logs.push logEntry }
    let st' : Fe.Sonatina.H.State := { st with world := { st.world with logs := st.world.logs.push logEntry } }
    evmH I st (.log k) (p :: .int 256 0 :: topics.map (.int 256)) = .ok [] st' ∧
    ((specHost regionLen creations).log topics.toArray (w.memory.readWithPadding addr 0)).exec I w =
      some (.ok ((), w')) ∧
    StRel G s w' st' := by
  have hzeroSize : (w.memory.readWithPadding addr 0).size = 0 := by
    unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
    dsimp only
    by_cases hge : addr ≥ w.memory.size
    · simp [hge, ba_zeroes_size]
    · simp only [hge, ↓reduceIte]
      have h1 : (w.memory.extract addr (addr + min 0 w.memory.size)).size = 0 := by
        rw [ba_extract_size]; omega
      rw [ByteArray.size_append, h1, Nat.sub_self, ba_zeroes_size]
  have hzero : w.memory.readWithPadding addr 0 = ByteArray.empty := by
    apply ByteArray.ext
    apply Array.ext
    · change (w.memory.readWithPadding addr 0).size = ByteArray.empty.size
      rw [hzeroSize, ByteArray.size_empty]
    · intro i h1
      change i < (w.memory.readWithPadding addr 0).size at h1
      omega
  have htopics : (topics.map (Fe.Sonatina.H.Val.int 256)).map st.uword = topics.map UInt256.ofNat :=
    uword_map_int256 st topics
  have htopArr : (topics.toArray.map UInt256.ofNat) = (topics.map UInt256.ofNat).toArray := by
    simp [List.map_toArray]
  have hari : ((Fe.Sonatina.EvmOp.log k).arity.map (·.1) != some (topics.length + 2)) = false := by
    rw [log_arity_eq hk, htlen]; simp
  have hlenArg : (p :: .int 256 0 :: topics.map (Fe.Sonatina.H.Val.int 256)).length =
      topics.length + 2 := by simp
  set logEntry : LogEntry := ⟨I.codeOwner, (topics.map UInt256.ofNat).toArray, ByteArray.empty⟩
  have hstep : evmH I st (.log k) (p :: .int 256 0 :: topics.map (.int 256)) =
      .ok [] { st with world := { st.world with logs := st.world.logs.push logEntry } } := by
    unfold evmH
    rw [hlenArg, hari, log_memFree_false]
    simp only [Bool.false_eq_true, ↓reduceIte, hperm,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.State.range, ↓reduceIte,
      Fe.Sonatina.H.State.readBytes, Fe.Sonatina.H.State.cells, List.mapM_nil, Option.pure_def,
      Option.map_some, Fe.Sonatina.H.liftFe, htopics, Fe.EVM.exec_emit]
    rfl
  have hspec : ((specHost regionLen creations).log topics.toArray
      (w.memory.readWithPadding addr 0)).exec I w =
      some (.ok ((), { w with logs := w.logs.push logEntry })) := by
    rw [hzero]
    change (Fe.EVM.emit (topics.toArray.map UInt256.ofNat) _).exec I w = _
    rw [Fe.EVM.exec_emit, hperm, htopArr]
    rfl
  obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := hrel.world
  have hworld : WorldRel
      { w with logs := w.logs.push logEntry }
      { st with world := { st.world with logs := st.world.logs.push logEntry } } :=
    ⟨hw1, by simp [hw2], hw3, hw4, hw5⟩
  exact ⟨hstep, hspec, hrel.setWorld hworld rfl rfl rfl⟩

/-- Per-arity convenience wrappers for `evm_log0` .. `evm_log4`. -/
theorem StRel.log0 {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {e : HeapEntry} {off n : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + n ≤ e.len) (hwrap : off + n < 2 ^ 256)
    (hwrit : ∀ i < n, Written G e.block (off + i)) (hperm : I.perm = true) :
    let bs := w.memory.readWithPadding (e.addr + off) n
    let logEntry : LogEntry := ⟨I.codeOwner, #[], bs⟩
    let w' : World := { w with logs := w.logs.push logEntry }
    let st' : Fe.Sonatina.H.State := { st with world := { st.world with logs := st.world.logs.push logEntry } }
    evmH I st (.log 0) [.ptr e.block off, .int 256 n] = .ok [] st' ∧
    ((specHost regionLen creations).log #[] bs).exec I w = some (.ok ((), w')) ∧
    StRel G s w' st' :=
  hrel.logRange (I := I) (regionLen := regionLen) (creations := creations) (k := 0) (topics := [])
    he hfit hwrap hwrit (by omega) rfl hperm

theorem StRel.log1 {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {e : HeapEntry} {off n t0 : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + n ≤ e.len) (hwrap : off + n < 2 ^ 256)
    (hwrit : ∀ i < n, Written G e.block (off + i)) (hperm : I.perm = true) :
    let bs := w.memory.readWithPadding (e.addr + off) n
    let logEntry : LogEntry := ⟨I.codeOwner, #[UInt256.ofNat t0], bs⟩
    let w' : World := { w with logs := w.logs.push logEntry }
    let st' : Fe.Sonatina.H.State := { st with world := { st.world with logs := st.world.logs.push logEntry } }
    evmH I st (.log 1) [.ptr e.block off, .int 256 n, .int 256 t0] = .ok [] st' ∧
    ((specHost regionLen creations).log #[t0] bs).exec I w = some (.ok ((), w')) ∧
    StRel G s w' st' :=
  hrel.logRange (I := I) (regionLen := regionLen) (creations := creations) (k := 1) (topics := [t0])
    he hfit hwrap hwrit (by omega) rfl hperm

theorem StRel.log2 {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {e : HeapEntry} {off n t0 t1 : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + n ≤ e.len) (hwrap : off + n < 2 ^ 256)
    (hwrit : ∀ i < n, Written G e.block (off + i)) (hperm : I.perm = true) :
    let bs := w.memory.readWithPadding (e.addr + off) n
    let logEntry : LogEntry := ⟨I.codeOwner, #[UInt256.ofNat t0, UInt256.ofNat t1], bs⟩
    let w' : World := { w with logs := w.logs.push logEntry }
    let st' : Fe.Sonatina.H.State := { st with world := { st.world with logs := st.world.logs.push logEntry } }
    evmH I st (.log 2) [.ptr e.block off, .int 256 n, .int 256 t0, .int 256 t1] = .ok [] st' ∧
    ((specHost regionLen creations).log #[t0, t1] bs).exec I w = some (.ok ((), w')) ∧
    StRel G s w' st' :=
  hrel.logRange (I := I) (regionLen := regionLen) (creations := creations) (k := 2) (topics := [t0, t1])
    he hfit hwrap hwrit (by omega) rfl hperm

theorem StRel.log3 {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {e : HeapEntry} {off n t0 t1 t2 : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + n ≤ e.len) (hwrap : off + n < 2 ^ 256)
    (hwrit : ∀ i < n, Written G e.block (off + i)) (hperm : I.perm = true) :
    let bs := w.memory.readWithPadding (e.addr + off) n
    let logEntry : LogEntry := ⟨I.codeOwner, #[UInt256.ofNat t0, UInt256.ofNat t1, UInt256.ofNat t2], bs⟩
    let w' : World := { w with logs := w.logs.push logEntry }
    let st' : Fe.Sonatina.H.State := { st with world := { st.world with logs := st.world.logs.push logEntry } }
    evmH I st (.log 3) [.ptr e.block off, .int 256 n, .int 256 t0, .int 256 t1, .int 256 t2] = .ok [] st' ∧
    ((specHost regionLen creations).log #[t0, t1, t2] bs).exec I w = some (.ok ((), w')) ∧
    StRel G s w' st' :=
  hrel.logRange (I := I) (regionLen := regionLen) (creations := creations) (k := 3) (topics := [t0, t1, t2])
    he hfit hwrap hwrit (by omega) rfl hperm

theorem StRel.log4 {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {e : HeapEntry} {off n t0 t1 t2 t3 : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + n ≤ e.len) (hwrap : off + n < 2 ^ 256)
    (hwrit : ∀ i < n, Written G e.block (off + i)) (hperm : I.perm = true) :
    let bs := w.memory.readWithPadding (e.addr + off) n
    let logEntry : LogEntry := ⟨I.codeOwner, #[UInt256.ofNat t0, UInt256.ofNat t1, UInt256.ofNat t2, UInt256.ofNat t3], bs⟩
    let w' : World := { w with logs := w.logs.push logEntry }
    let st' : Fe.Sonatina.H.State := { st with world := { st.world with logs := st.world.logs.push logEntry } }
    evmH I st (.log 4) [.ptr e.block off, .int 256 n, .int 256 t0, .int 256 t1, .int 256 t2, .int 256 t3] = .ok [] st' ∧
    ((specHost regionLen creations).log #[t0, t1, t2, t3] bs).exec I w = some (.ok ((), w')) ∧
    StRel G s w' st' :=
  hrel.logRange (I := I) (regionLen := regionLen) (creations := creations) (k := 4) (topics := [t0, t1, t2, t3])
    he hfit hwrap hwrit (by omega) rfl hperm

/-! ## Section 2: Reusable ABI payload & H-side buffer lemmas -/

/-- Pointer offset arithmetic in H (`add (.ptr b o) (.int 256 d)`): preserves provenance `b` and adds `d`
    modulo `2^256` (exact `o + d` when `o + d < 2^256`). -/
theorem ptrOffset_binVal (st : Fe.Sonatina.H.State) (b o d : Nat) (hno : o + d < 2 ^ 256) :
    binVal st .add (.ptr b o) (.int 256 d) = some (.ptr b (o + d)) := by
  simp only [binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, bne_self_eq_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, Fe.Sonatina.H.ptrBin, Option.getD_some]
  rw [Nat.mod_eq_of_lt hno]

/-- H `memzero` on a pointer into an allocated block `b` sets every cell in `[o, o + n)` to `.byte 0`
    and preserves all other blocks and offsets. -/
theorem zeroMem_stepInst {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv}
    {st : Fe.Sonatina.H.State} {dp lp : Fe.Sonatina.Operand} {b o n : Nat} {blk : MemBlock}
    (hd : evalOp env dp = some (.ptr b o)) (hl : evalOp env lp = some (.int 256 n))
    (hblk : st.blocks[b]? = some blk) (hbytes : blk.bytes.size = blk.size)
    (hfit : o + n ≤ blk.size) (hwrap : o + n < 2 ^ 256) :
    let st' := st.writeBytes (if n = 0 then .empty else .at b o) ⟨Array.replicate n 0⟩
    stepInst c I env st (.base (.memzero dp lp)) = .ok [] st' ∧
    st'.blocks.size = st.blocks.size ∧
    st'.world = st.world ∧
    st'.heapReq = st.heapReq ∧
    (∀ b' i,
      st'.cell b' i =
        if b' = b ∧ o ≤ i ∧ i < o + n then .byte 0 else st.cell b' i) := by
  have hrange : st.range (.ptr b o) n = some (if n = 0 then .empty else .at b o) := by
    unfold Fe.Sonatina.H.State.range
    split
    · rfl
    · simp only [hblk, hfit, hwrap, and_self, ↓reduceIte]
  have hstep : stepInst c I env st (.base (.memzero dp lp)) =
      .ok [] (st.writeBytes (if n = 0 then .empty else .at b o) ⟨Array.replicate n 0⟩) := by
    simp only [stepInst, hd, hl, Fe.Sonatina.H.Val.isScalar, ↓reduceIte, Fe.Sonatina.H.State.word,
      Fe.Sonatina.H.Val.word, hrange]
  refine ⟨hstep, ?_, ?_, ?_, ?_⟩
  · split
    · rfl
    · exact Fe.Sonatina.H.write_blocks_size st b o _
  · split <;> rfl
  · split <;> rfl
  · intro b' i
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte, Nat.add_zero]
      have : ¬ (b' = b ∧ o ≤ i ∧ i < o) := by omega
      simp [this, Fe.Sonatina.H.State.writeBytes, Fe.Sonatina.H.State.write]
    · simp only [hn0, ↓reduceIte, Fe.Sonatina.H.State.writeBytes]
      have hlist : (ByteArray.mk (Array.replicate n 0)).toList = List.replicate n 0 := by
        rw [ba_toList_eq_data_toList]; simp
      rw [hlist]
      have hblt : b < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
      have hblkeq : st.blocks[b] = blk := (Array.getElem?_eq_some_iff.mp hblk).2
      have hcsz : o + ((List.replicate n (0 : UInt8)).map MByte.byte).length ≤ st.blocks[b].bytes.size := by
        rw [hblkeq, hbytes]; simp; omega
      have hcw := Fe.Sonatina.H.cell_write st b o ((List.replicate n (0 : UInt8)).map MByte.byte) b' i hblt hcsz
      rw [hcw]
      by_cases hcond : b' = b ∧ o ≤ i ∧ i < o + n
      · obtain ⟨hbEq, hlo, hhi⟩ := hcond
        subst hbEq
        simp only [hlo, hhi, and_self, ↓reduceIte]
        have hidx : i - o < ((List.replicate n (0 : UInt8)).map MByte.byte).length := by simp; omega
        rw [List.getElem?_eq_getElem hidx]
        simp
      · simp [hcond]
        intro hbb hlo
        have hge : (List.replicate n (MByte.byte 0)).length ≤ i - o := by simp; omega
        rw [List.getElem?_eq_none hge]; rfl

/-- H `mstore addr val i256` on a pointer `.ptr b o` into block `b` (`o + 32 ≤ blk.size`, `o + 32 < 2^256`)
    for a 256-bit integer `val < 2^256` writes the 32 big-endian bytes `wordBytes val` as `.byte` cells
    and preserves all other blocks and offsets. -/
theorem mstore_word_stepInst {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv}
    {st : Fe.Sonatina.H.State} {ap vp : Fe.Sonatina.Operand} {b o val : Nat} {blk : MemBlock}
    (ha : evalOp env ap = some (.ptr b o)) (hv : evalOp env vp = some (.int 256 val))
    (hval : val < 2 ^ 256)
    (hblk : st.blocks[b]? = some blk) (hbytes : blk.bytes.size = blk.size)
    (hfit : o + 32 ≤ blk.size) (hwrap : o + 32 < 2 ^ 256) :
    let st' := st.write (.at b o) (Fe.Sonatina.H.Val.int 256 val).cells
    stepInst c I env st (.base (.mstore ap vp (.int 256))) = .ok [] st' ∧
    st'.blocks.size = st.blocks.size ∧
    st'.world = st.world ∧
    st'.heapReq = st.heapReq ∧
    (∀ b' i,
      st'.cell b' i =
        if b' = b ∧ o ≤ i ∧ i < o + 32 then .byte ((wordBytes val).get! (i - o)) else st.cell b' i) := by
  have hrange : st.range (.ptr b o) 32 = some (.at b o) := by
    unfold Fe.Sonatina.H.State.range
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hblk, hfit, hwrap, and_self]
  have hfits : (Fe.Sonatina.H.Val.int 256 val).fits (.int 256) = true := by
    simp only [Fe.Sonatina.H.Val.fits, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    exact hval
  have htyv : Fe.Sonatina.H.Ty.value (.int 256) = true := by decide
  have hstep : stepInst c I env st (.base (.mstore ap vp (.int 256))) =
      .ok [] (st.write (.at b o) (Fe.Sonatina.H.Val.int 256 val).cells) := by
    simp only [stepInst, ha, hv, Fe.Sonatina.H.Val.isScalar, htyv, hfits,
      Bool.and_self, ↓reduceIte, hrange]
  refine ⟨hstep, Fe.Sonatina.H.write_blocks_size st b o _, rfl, rfl, ?_⟩
  intro b' i
  have hclen : (Fe.Sonatina.H.Val.int 256 val).cells.length = 32 :=
    Fe.Sonatina.H.cells_length (.int 256 val) rfl
  have hblt : b < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
  have hblkeq : st.blocks[b] = blk := (Array.getElem?_eq_some_iff.mp hblk).2
  have hcsz : o + (Fe.Sonatina.H.Val.int 256 val).cells.length ≤ st.blocks[b].bytes.size := by
    rw [hclen, hblkeq, hbytes]; omega
  have hcw := Fe.Sonatina.H.cell_write st b o (Fe.Sonatina.H.Val.int 256 val).cells b' i hblt hcsz
  rw [hcw]
  by_cases hcond : b' = b ∧ o ≤ i ∧ i < o + 32
  · obtain ⟨hbEq, hlo, hhi⟩ := hcond
    subst hbEq
    simp only [hlo, hhi, and_self, ↓reduceIte]
    have hcells : (Fe.Sonatina.H.Val.int 256 val).cells = (wordBytes val).toList.map MByte.byte := by
      simp [Fe.Sonatina.H.Val.cells]
    rw [hcells]
    have hidx : i - o < ((wordBytes val).toList.map MByte.byte).length := by
      rw [List.length_map, Fe.Sonatina.H.toList_length, Fe.Sonatina.H.wordBytes_size]; omega
    rw [List.getElem?_eq_getElem hidx]
    simp only [Option.getD_some, List.getElem_map]
    congr 1
    have hlt32 : i - o < (wordBytes val).size := by rw [Fe.Sonatina.H.wordBytes_size]; omega
    rw [ba_get!_eq_data _ _ hlt32]
    exact List.getElem_of_eq (ba_toList_eq_data_toList (wordBytes val)) _
  · simp [hcond]
    intro hbb hlo
    have hge : (Fe.Sonatina.H.Val.int 256 val).cells.length ≤ i - o := by rw [hclen]; omega
    rw [List.getElem?_eq_none hge]; rfl

/-- Concatenation of 32-byte big-endian encodings of a list of 256-bit words. -/
def wordsBytes (ws : List Nat) : ByteArray :=
  ws.foldl (fun acc w => acc ++ wordBytes w) ByteArray.empty

theorem wordsBytes_size_aux (acc : ByteArray) (ws : List Nat) :
    (ws.foldl (fun a w => a ++ wordBytes w) acc).size = acc.size + 32 * ws.length := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ByteArray.size_append, Fe.Sonatina.H.wordBytes_size]
    omega

theorem wordsBytes_size (ws : List Nat) : (wordsBytes ws).size = 32 * ws.length := by
  simpa [wordsBytes, ByteArray.size_empty] using wordsBytes_size_aux ByteArray.empty ws

theorem wordsBytes_get!_aux (acc : ByteArray) (ws : List Nat) (i : Nat)
    (hi : i < acc.size + 32 * ws.length) :
    (ws.foldl (fun a w => a ++ wordBytes w) acc).get! i =
      if i < acc.size then acc.get! i
      else (wordBytes (ws.getD ((i - acc.size) / 32) 0)).get! ((i - acc.size) % 32) := by
  induction ws generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero] at hi ⊢
    simp [hi]
  | cons w ws ih =>
    simp only [List.foldl_cons, List.length_cons] at hi ⊢
    have hsz : (acc ++ wordBytes w).size = acc.size + 32 := by
      rw [ByteArray.size_append, Fe.Sonatina.H.wordBytes_size]
    rw [ih (acc ++ wordBytes w) (by rw [hsz]; omega)]
    by_cases h1 : i < acc.size
    · have h2 : i < (acc ++ wordBytes w).size := by omega
      simp only [h1, h2, ↓reduceIte]
      exact ba_append_get!_left acc (wordBytes w) h1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i < (acc ++ wordBytes w).size
      · simp only [h2, ↓reduceIte]
        have hdiv : (i - acc.size) / 32 = 0 := Nat.div_eq_of_lt (by omega)
        have hmod : (i - acc.size) % 32 = i - acc.size := Nat.mod_eq_of_lt (by omega)
        rw [hdiv, hmod]
        exact ba_append_get!_right acc (wordBytes w) (by omega) (by rw [Fe.Sonatina.H.wordBytes_size]; omega)
      · rw [ite_eq_right (fun h => absurd h h2), hsz]
        have hdiv : (i - acc.size) / 32 = (i - (acc.size + 32)) / 32 + 1 := by omega
        have hmod : (i - acc.size) % 32 = (i - (acc.size + 32)) % 32 := by omega
        rw [hdiv, hmod]
        simp [List.getD]

theorem wordsBytes_get! (ws : List Nat) (i : Nat) (hi : i < 32 * ws.length) :
    (wordsBytes ws).get! i = (wordBytes (ws.getD (i / 32) 0)).get! (i % 32) := by
  have h := wordsBytes_get!_aux ByteArray.empty ws i (by rw [ByteArray.size_empty, Nat.zero_add]; exact hi)
  rw [ByteArray.size_empty] at h
  simpa [wordsBytes] using h

/-- Reading `len` bytes from offset `off` of a block `b` whose cells in `[off, off + len)` are
    `.byte (bs.get! i)` returns `some bs`. -/
theorem readBytes_of_cells {st : Fe.Sonatina.H.State} {b off len : Nat} {blk : MemBlock}
    {bs : ByteArray}
    (hblk : st.blocks[b]? = some blk) (hbytes : blk.bytes.size = blk.size)
    (hfit : off + len ≤ blk.size) (hwrap : off + len < 2 ^ 256)
    (hlen : bs.size = len)
    (hcells : ∀ i < len, st.cell b (off + i) = .byte (bs.get! i)) :
    ∃ r, st.range (.ptr b off) len = some r ∧ st.readBytes r len = some bs := by
  cases len with
  | zero =>
    have hbs : bs = ByteArray.empty := by
      apply ByteArray.ext
      apply Array.ext
      · change bs.size = ByteArray.empty.size; rw [hlen, ByteArray.size_empty]
      · intro i h1; change i < bs.size at h1; omega
    subst hbs
    refine ⟨.empty, by simp [Fe.Sonatina.H.State.range], ?_⟩
    simp [Fe.Sonatina.H.State.readBytes, Fe.Sonatina.H.State.cells]
    rfl
  | succ m =>
    have hlt : b < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    refine ⟨.at b off, ?_, ?_⟩
    · simp only [Fe.Sonatina.H.State.range, Nat.succ_ne_zero, ↓reduceIte, hblk]
      split
      · rfl
      · next hnot => exfalso; exact hnot ⟨by omega, by omega⟩
    · simp only [Fe.Sonatina.H.State.readBytes, Fe.Sonatina.H.State.cells]
      have hm := mapM_val?_cellsAt_eq (st := st) (b := b) (off := off) (len := m + 1) (bs := bs)
        hlt (by omega) (fun i hi => by
          refine ⟨blk, hblk, ?_⟩
          have hc := hcells i (by omega)
          have hblt : off + i < blk.bytes.size := by omega
          have hget : blk.bytes[off + i]? = some blk.bytes[off + i] := Array.getElem?_eq_getElem hblt
          simp only [Fe.Sonatina.H.State.cell, hblk, Option.map_some, Option.getD_some] at hc
          rw [Array.getD_eq_getD_getElem?, hget] at hc
          simp only [Option.getD_some] at hc
          rw [hget, hc])
      rw [hm]
      simp [byteArray_mk_toList]

/-! ## Section 3: `assert!` with message revert blocks (`FeERC20` `transfer` & `transferFrom`) -/

/-- `fail` of an `assert!` with a message `msg`: reverts with Solidity `Error(string)` data `assertData msg`. -/
theorem stepExits_assertMsg (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv)
    {fr : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World} {msg : String}
    (hat : AtTerm fr blk) (hterm : blk.terminator = .fail (.assert (some msg))) :
    StepExits P host I ⟨fr :: rest⟩ s w (.revert (Fe.Sem.assertData msg)) := by
  unfold StepExits
  rw [step_atTerm P host hat, hterm]
  simp [execTerminator, go_liftHost, Fe.M.exec_revert]

/-- Match the trailing word-store sequence of an `assert!(..., msg)` revert block starting at offset
    `nextOff` (initially `0`):
    - offset 0: `mstore ptrVar w0 i256`
    - offset `k > 0`: `v_k = add ptrVar k.i256; mstore v_k wk i256` (with `v_k ≠ ptrVar`).
    Returns the list of stored 256-bit word constants. -/
def assertMsgWords (ptrVar : Nat) (nextOff : Nat) : List HStmt → Option (List Nat)
  | [] => some []
  | ⟨[], .base (.mstore (.var p) (.imm 256 w) (.int 256))⟩ :: rest =>
    if nextOff == 0 && p == ptrVar && w < 2 ^ 256 then
      (assertMsgWords ptrVar 32 rest).map (w :: ·)
    else none
  | ⟨[(pOff, .int 256)], .base (.bin .add (.var p) (.imm 256 off))⟩ ::
    ⟨[], .base (.mstore (.var pOff') (.imm 256 w) (.int 256))⟩ :: rest =>
    if nextOff > 0 && p == ptrVar && off == nextOff && pOff != ptrVar && pOff' == pOff && w < 2 ^ 256 then
      (assertMsgWords ptrVar (nextOff + 32) rest).map (w :: ·)
    else none
  | _ => none

/-- Decidable structural checker for a halting `fail (.assert (some msg))` block in H:
    ```
      v_p.*i8 = evm_malloc allocLen.i256;
      v_i.i256 = ptr_to_int v_p i256;
      mstore v_i w0.i256 i256;
      v_1.i256 = add v_i 32.i256; mstore v_1 w1.i256 i256; ...
      evm_revert v_i dataLen.i256;
    ```
    where `(wordsBytes ws).extract 0 dataLen == Fe.Sem.assertData msg` and `dataLen ≤ 32 * ws.length ≤ allocLen < 2^256`.
    Returns `some allocLen` (the heap allocation size needed by this block). -/
def assertMsgBlockOk (msg : String) (bU : HBlock) : Option Nat :=
  if !bU.phis.isEmpty then none
  else
    match bU.body, bU.term with
    | ⟨[(vPtr, .ptr (.int 8))], .base (.malloc (.imm 256 allocLen))⟩ ::
      ⟨[(vInt, .int 256)], .base (.cast .ptrToInt (.var vPtr') (.int 256))⟩ :: rest,
      .base (.evmRevert (.var vInt') (.imm 256 dataLen)) =>
      if vPtr' == vPtr && vInt' == vInt && allocLen < 2 ^ 256 then
        match assertMsgWords vInt 0 rest with
        | some ws =>
          if dataLen ≤ 32 * ws.length ∧ 32 * ws.length ≤ allocLen ∧
             (wordsBytes ws).extract 0 dataLen = Fe.Sem.assertData msg then
            some allocLen
          else none
        | none => none
      else none
    | _, _ => none

private theorem block_after_write_size {st : Fe.Sonatina.H.State} {b o allocLen : Nat}
    {blk : MemBlock} {cs : List MByte}
    (hblk : st.blocks[b]? = some blk) (hbytes : blk.bytes.size = blk.size) (hsz : blk.size = allocLen) :
    ∃ blk', (st.write (.at b o) cs).blocks[b]? = some blk' ∧
      blk'.bytes.size = blk'.size ∧ blk'.size = allocLen := by
  have hlt : b < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
  have hlt1 : b < (st.write (.at b o) cs).blocks.size := by
    rw [Fe.Sonatina.H.write_blocks_size]; exact hlt
  have hget : (st.write (.at b o) cs).blocks[b]? = some (st.write (.at b o) cs).blocks[b] :=
    Array.getElem?_eq_getElem hlt1
  refine ⟨(st.write (.at b o) cs).blocks[b], hget, ?_, ?_⟩
  · have hwb := Fe.Sonatina.H.write_bytes_size st b o cs b
    have hbsz := Fe.Sonatina.H.bsize_write st (.at b o) cs b
    simp [Fe.Sonatina.H.State.bsize, hblk, hget] at hwb hbsz
    omega
  · have hbsz := Fe.Sonatina.H.bsize_write st (.at b o) cs b
    simp [Fe.Sonatina.H.State.bsize, hblk, hget] at hbsz
    omega

/-- Executing `assertMsgWords` starting from a fresh block `b` of size `allocLen` writes every
    word in `ws` to `[nextOff, nextOff + 32 * ws.length)` and preserves `env[ptrVar] = .ptr b 0`. -/
private theorem assertMsgWords_exec {S : HSection} {I : ExecutionEnv} {ptrVar b allocLen : Nat} :
    ∀ (ws : List Nat) (nextOff : Nat) (stmts : List HStmt) (env : HEnv) (st : Fe.Sonatina.H.State)
      (blk : MemBlock) (o : BOut),
    assertMsgWords ptrVar nextOff stmts = some ws →
    evalOp env (.var ptrVar) = some (.ptr b 0) →
    st.blocks[b]? = some blk →
    blk.bytes.size = blk.size →
    blk.size = allocLen →
    nextOff + 32 * ws.length ≤ allocLen →
    allocLen < 2 ^ 256 →
    ExecBody S I env stmts st o →
    ∃ env' st' blk',
      o = .cont env' st' ∧
      evalOp env' (.var ptrVar) = some (.ptr b 0) ∧
      st'.blocks[b]? = some blk' ∧
      blk'.bytes.size = blk'.size ∧
      blk'.size = allocLen ∧
      (∀ i,
        st'.cell b i =
          if nextOff ≤ i ∧ i < nextOff + 32 * ws.length then
            .byte ((wordBytes (ws.getD ((i - nextOff) / 32) 0)).get! ((i - nextOff) % 32))
          else st.cell b i) := by
  intro ws
  induction ws with
  | nil =>
    intro nextOff stmts env st blk o hok hptr hblk hbytes hsz hfit hwrap hexec
    cases stmts with
    | nil =>
      cases hexec with
      | nil =>
        refine ⟨env, st, blk, rfl, hptr, hblk, hbytes, hsz, ?_⟩
        intro i
        simp
    | cons s rest =>
      exfalso
      unfold assertMsgWords at hok
      split at hok
      · next heq => cases heq
      · split at hok
        · simp [Option.map_eq_some_iff] at hok
        · cases hok
      · split at hok
        · simp [Option.map_eq_some_iff] at hok
        · cases hok
      · cases hok
  | cons w ws' ih =>
    intro nextOff stmts env st blk o hok hptr hblk hbytes hsz hfit hwrap hexec
    unfold assertMsgWords at hok
    split at hok
    · cases hok
    · -- offset 0: mstore ptrVar w i256
      next p w0 rest =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      split at hok
      · next hcond =>
        obtain ⟨⟨hno0, hpEq⟩, hwlt⟩ := hcond
        subst hno0; subst hpEq
        simp only [Option.map_eq_some_iff, List.cons.injEq] at hok
        obtain ⟨ws0, hrest, hwEq, hwsEq⟩ := hok
        subst hwEq; subst hwsEq
        have hstep := mstore_word_stepInst (c := S.ctx) (I := I) (env := env) (st := st)
          (ap := .var p) (vp := .imm 256 w0) (b := b) (o := 0) (val := w0) (blk := blk)
          hptr (by simp [evalOp]) hwlt hblk hbytes (by simp at hfit; omega) (by omega)
        rcases hstep with ⟨hsi, _, _, _, hcells⟩
        cases hexec with
        | step hi hb hr =>
          rw [hsi] at hi; cases hi
          simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
            Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at hb
          subst hb
          obtain ⟨blk1, hblk1, hbytes1, hsz1⟩ := block_after_write_size hblk hbytes hsz
          obtain ⟨env', st', blk', ho, hptr', hblk', hbytes', hsz', hcells'⟩ :=
            ih 32 rest env _ blk1 o hrest hptr hblk1 hbytes1 hsz1 (by simp at hfit; omega) hwrap hr
          refine ⟨env', st', blk', ho, hptr', hblk', hbytes', hsz', ?_⟩
          intro i
          rw [hcells' i, hcells b i]
          simp only [List.length_cons, Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero]
          by_cases h32 : i < 32
          · have hnot : ¬ (32 ≤ i ∧ i < 32 + 32 * ws0.length) := by omega
            have hltw : i < 32 * (ws0.length + 1) := by omega
            have hdiv : i / 32 = 0 := Nat.div_eq_of_lt h32
            have hmod : i % 32 = i := Nat.mod_eq_of_lt h32
            simp [hnot, h32, hltw, hdiv, hmod]
          · by_cases hltw : i < 32 * (ws0.length + 1)
            · have hin : 32 ≤ i ∧ i < 32 + 32 * ws0.length := by omega
              have hdiv : i / 32 = (i - 32) / 32 + 1 := by omega
              have hmod : i % 32 = (i - 32) % 32 := by omega
              simp [hin, hltw, hdiv, hmod, List.getD]
            · have hnot : ¬ (32 ≤ i ∧ i < 32 + 32 * ws0.length) := by omega
              simp [hnot, h32, hltw]
        | exit hi => rw [hsi] at hi; cases hi
        | ub hi => rw [hsi] at hi; cases hi
        | alloca hs => cases hs
        | objAlloc hs => cases hs
        | malloc hs => cases hs
        | exhausted hs => cases hs
        | call hs => cases hs
        | callHalt hs => cases hs
      · cases hok
    · -- offset nextOff > 0: add ptrVar nextOff; mstore pOff w i256
      next pOff p off pOff' w0 rest =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hok
      split at hok
      · next hcond =>
        obtain ⟨⟨⟨⟨⟨hpos, hpEq⟩, hoffEq⟩, hne⟩, hpOffEq⟩, hwlt⟩ := hcond
        subst hpEq; subst hoffEq; subst hpOffEq
        simp only [Option.map_eq_some_iff, List.cons.injEq] at hok
        obtain ⟨ws0, hrest, hwEq, hwsEq⟩ := hok
        subst hwEq; subst hwsEq
        have hno : 0 + off < 2 ^ 256 := by simp at hfit; omega
        have hbv := ptrOffset_binVal st b 0 off hno
        simp only [Nat.zero_add] at hbv
        have haddOk : stepInst S.ctx I env st (.base (.bin .add (.var p) (.imm 256 off))) =
            .ok [.ptr b off] st := by
          unfold stepInst
          dsimp only
          rw [hptr]
          simp [evalOp, Fe.Sonatina.H.Val.isScalar, hbv]
        cases hexec with
        | step hi1 hb1 hr1 =>
          rw [haddOk] at hi1; cases hi1
          have hfitsPtr : (Fe.Sonatina.H.Val.ptr b off).fitsIn S.module.structs (.int 256) = true := by
            simp [Fe.Sonatina.H.Val.fitsIn]
            exact show off < 2 ^ 256 by simp at hfit; omega
          simp only [bindVals, List.length_singleton, beq_self_eq_true, List.zip_cons_cons, List.zip_nil_right,
            List.all_cons, List.all_nil, hfitsPtr, Bool.and_self, ↓reduceIte,
            List.foldl_cons, List.foldl_nil, Option.some.injEq] at hb1
          subst hb1
          have hpOffVal : evalOp (env.insert pOff' (.ptr b off)) (.var pOff') = some (.ptr b off) := by
            simp [evalOp]
          have hptrVal : evalOp (env.insert pOff' (.ptr b off)) (.var p) = some (.ptr b 0) := by
            simp only [evalOp] at hptr ⊢
            rw [Std.TreeMap.getElem?_insert]
            simp [hne, hptr]
          have hstep2 := mstore_word_stepInst (c := S.ctx) (I := I) (env := env.insert pOff' (.ptr b off))
            (st := st) (ap := .var pOff') (vp := .imm 256 w0) (b := b) (o := off) (val := w0) (blk := blk)
            hpOffVal (by simp [evalOp]) hwlt hblk hbytes (by simp at hfit; omega) (by simp at hfit; omega)
          rcases hstep2 with ⟨hsi2, _, _, _, hcells2⟩
          cases hr1 with
          | step hi2 hb2 hr2 =>
            rw [hsi2] at hi2; cases hi2
            simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
              Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at hb2
            subst hb2
            obtain ⟨blk1, hblk1, hbytes1, hsz1⟩ := block_after_write_size hblk hbytes hsz
            obtain ⟨env', st', blk', ho, hptr', hblk', hbytes', hsz', hcells'⟩ :=
              ih (off + 32) rest (env.insert pOff' (.ptr b off)) _ blk1 o hrest hptrVal hblk1 hbytes1 hsz1
                (by simp at hfit; omega) hwrap hr2
            refine ⟨env', st', blk', ho, hptr', hblk', hbytes', hsz', ?_⟩
            intro i
            rw [hcells' i, hcells2 b i]
            simp only [List.length_cons]
            by_cases h1 : off + 32 ≤ i ∧ i < off + 32 + 32 * ws0.length
            · have hall : off ≤ i ∧ i < off + 32 * (ws0.length + 1) := by omega
              have hdiv : (i - off) / 32 = (i - (off + 32)) / 32 + 1 := by omega
              have hmod : (i - off) % 32 = (i - (off + 32)) % 32 := by omega
              simp [h1, hall, hdiv, hmod, List.getD]
            · by_cases h0 : off ≤ i ∧ i < off + 32
              · have hall : off ≤ i ∧ i < off + 32 * (ws0.length + 1) := by omega
                have hdiv : (i - off) / 32 = 0 := Nat.div_eq_of_lt (by omega)
                have hmod : (i - off) % 32 = i - off := Nat.mod_eq_of_lt (by omega)
                simp [h1, h0, hall, hdiv, hmod]
              · have hall : ¬ (off ≤ i ∧ i < off + 32 * (ws0.length + 1)) := by omega
                simp [h1, h0, hall]
          | exit hi2 => rw [hsi2] at hi2; cases hi2
          | ub hi2 => rw [hsi2] at hi2; cases hi2
          | alloca hs => cases hs
          | objAlloc hs => cases hs
          | malloc hs => cases hs
          | exhausted hs => cases hs
          | call hs => cases hs
          | callHalt hs => cases hs
        | exit hi1 => rw [haddOk] at hi1; cases hi1
        | ub hi1 => rw [haddOk] at hi1; cases hi1
        | alloca hs => cases hs
        | objAlloc hs => cases hs
        | malloc hs => cases hs
        | exhausted hs => cases hs
        | call hs => cases hs
        | callHalt hs => cases hs
      · cases hok
    · cases hok

/-- **Soundness of `assertMsgBlockOk`**: if `assertMsgBlockOk msg bU = some allocLen` and the
    current state has heap budget `st.heapReq + align32 allocLen < heapBudget`, then executing
    `bU` in H (`ExecBody` + `stepTerm`) cannot exhaust, cannot UB, and must halt with
    `.ends (.error (.revert (Fe.Sem.assertData msg)))` — matching `Fe.Sem`'s `fail (.assert (some msg))`. -/
theorem assertMsgBlockOk_pos {msg : String} {bU : HBlock} {allocLen : Nat}
    (hok : assertMsgBlockOk msg bU = some allocLen) : 0 < Fe.Sonatina.H.align32 allocLen := by
  unfold assertMsgBlockOk at hok
  split at hok
  · cases hok
  · split at hok
    · next vPtr allocLen' vInt vPtr' rest vInt' dataLen _ _ =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      split at hok
      · next hc1 =>
        obtain ⟨⟨hvPtrEq, hvIntEq⟩, _⟩ := hc1
        subst hvPtrEq; subst hvIntEq
        cases hws : assertMsgWords vInt' 0 rest with
        | none => simp [hws] at hok
        | some ws =>
          simp only [hws] at hok
          split at hok
          · next hc2 =>
            obtain ⟨hle, hwsLe, hdataEq⟩ := hc2
            simp only [Option.some.injEq] at hok
            subst hok
            have hdata : 0 < (Fe.Sem.assertData msg).size := by
              simp only [Fe.Sem.assertData, ByteArray.size_append]
              have h4 : (ByteArray.mk #[0x08, 0xc3, 0x79, 0xa0]).size = 4 := rfl
              omega
            have hlen : dataLen = (Fe.Sem.assertData msg).size := by
              have hEq := congrArg ByteArray.size hdataEq
              simp only [ByteArray.size_extract, Nat.sub_zero] at hEq
              rw [wordsBytes_size] at hEq
              have hmin : min dataLen (32 * ws.length) = dataLen := Nat.min_eq_left hle
              omega
            have hal : allocLen' ≤ Fe.Sonatina.H.align32 allocLen' := by
              unfold Fe.Sonatina.H.align32; omega
            omega
          · cases hok
      · cases hok
    · cases hok

theorem assertMsgBlock_sound {S : HSection} {I : ExecutionEnv} {msg : String} {bU : HBlock}
    {allocLen : Nat} {env : HEnv} {st : Fe.Sonatina.H.State}
    (hok : assertMsgBlockOk msg bU = some allocLen)
    (hbud : st.heapReq + align32 allocLen < heapBudget) :
    (∀ o, ExecBody S I env bU.body st (.halt o) → False) ∧
    (∀ env' st' t, ExecBody S I env bU.body st (.cont env' st') →
      stepTerm I env' st' bU.term = t →
      t = .halt (.ends (.error (.revert (Fe.Sem.assertData msg))))) := by
  unfold assertMsgBlockOk at hok
  split at hok
  · cases hok
  · split at hok
    · next vPtr allocLen' vInt vPtr' rest vInt' dataLen hbU htU =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      split at hok
      · next hc1 =>
        obtain ⟨⟨hvPtrEq, hvIntEq⟩, hallocLt⟩ := hc1
        subst hvPtrEq; subst hvIntEq
        cases hws : assertMsgWords vInt' 0 rest with
        | none => simp [hws] at hok
        | some ws =>
          simp only [hws] at hok
          split at hok
          · next hc2 =>
            obtain ⟨hdataLe, hwsLe, hdataEq⟩ := hc2
            simp only [Option.some.injEq] at hok
            subst hok
            have hrun : ∀ bo, ExecBody S I env bU.body st bo →
                ∃ env' st' blk',
                  bo = .cont env' st' ∧
                  evalOp env' (.var vInt') = some (.ptr st.blocks.size 0) ∧
                  st'.blocks[st.blocks.size]? = some blk' ∧
                  blk'.bytes.size = blk'.size ∧
                  blk'.size = allocLen' ∧
                  (∀ i < dataLen, st'.cell st.blocks.size i = .byte ((Fe.Sem.assertData msg).get! i)) := by
              intro bo hexec
              rw [hbU] at hexec
              cases hexec with
              | step hi => simp [stepInst] at hi
              | exit hi => simp [stepInst] at hi
              | ub hi => simp [stepInst] at hi
              | alloca hs => cases hs
              | objAlloc hs => cases hs
              | call hs => cases hs
              | callHalt hs => cases hs
              | exhausted hs hv _ hge =>
                cases hs
                simp only [evalOp, Option.some.injEq] at hv
                subst hv
                simp only [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at hge
                omega
              | @malloc _ _ _ _ _ _ _ addr fresh _ hs hv _ _ ha hf hb1 hr1 =>
                cases hs
                simp only [evalOp, Option.some.injEq] at hv
                subst hv
                simp only [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ha hf hr1
                have hfits1 : (Fe.Sonatina.H.Val.ptr st.blocks.size 0).fitsIn S.module.structs (.ptr (.int 8)) = true := by
                  simp [Fe.Sonatina.H.Val.fitsIn]
                simp only [bindVals, List.length_singleton, beq_self_eq_true, List.zip_cons_cons,
                  List.zip_nil_right, List.all_cons, List.all_nil, hfits1, Bool.and_self,
                  ↓reduceIte, List.foldl_cons, List.foldl_nil, Option.some.injEq] at hb1
                subst hb1
                set st1 := { st.alloc .malloc allocLen' _ _ with heapReq := st.heapReq + align32 allocLen' }
                have hp1 : evalOp (env.insert vPtr' (.ptr st.blocks.size 0)) (.var vPtr') =
                    some (.ptr st.blocks.size 0) := by simp [evalOp]
                have hcast : stepInst S.ctx I (env.insert vPtr' (.ptr st.blocks.size 0)) st1
                    (.base (.cast .ptrToInt (.var vPtr') (.int 256))) =
                    .ok [.ptr st.blocks.size 0] st1 := by
                  have htyv : Fe.Sonatina.H.Ty.value (.int 256) = true := by decide
                  simp only [stepInst, hp1, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
                    Fe.Sonatina.H.castVal, htyv, Bool.not_true, Bool.false_eq_true]
                cases hr1 with
                | exit hi2 => rw [hcast] at hi2; cases hi2
                | ub hi2 => rw [hcast] at hi2; cases hi2
                | alloca hs => cases hs
                | objAlloc hs => cases hs
                | malloc hs => cases hs
                | exhausted hs => cases hs
                | call hs => cases hs
                | callHalt hs => cases hs
                | step hi2 hb2 hr2 =>
                  rw [hcast] at hi2; cases hi2
                  have hfits2 : (Fe.Sonatina.H.Val.ptr st.blocks.size 0).fitsIn S.module.structs (.int 256) = true := by
                    simp [Fe.Sonatina.H.Val.fitsIn]
                  simp only [bindVals, List.length_singleton, beq_self_eq_true, List.zip_cons_cons,
                    List.zip_nil_right, List.all_cons, List.all_nil, hfits2, Bool.and_self,
                    ↓reduceIte, List.foldl_cons, List.foldl_nil, Option.some.injEq] at hb2
                  subst hb2
                  have hp2 : evalOp ((env.insert vPtr' (.ptr st.blocks.size 0)).insert vInt' (.ptr st.blocks.size 0))
                      (.var vInt') = some (.ptr st.blocks.size 0) := by simp [evalOp]
                  have hblk1 : st1.blocks[st.blocks.size]? = some { kind := .malloc, size := allocLen', addr := addr, bytes := (fresh.map MByte.byte).toArray } := by
                    have h := Fe.Sonatina.H.alloc_get? st .malloc allocLen' addr fresh st.blocks.size
                    simpa using h
                  have hbytes1 : ((fresh.map MByte.byte).toArray).size = allocLen' := by simp [hf]
                  obtain ⟨env', st', blk', hbo, hptr', hblk', hbytes', hsz', hcells'⟩ :=
                    assertMsgWords_exec (allocLen := allocLen') ws 0 rest _ st1 _ bo hws hp2 hblk1 hbytes1 rfl (by omega) hallocLt hr2
                  refine ⟨env', st', blk', hbo, hptr', hblk', hbytes', hsz', ?_⟩
                  intro i hi
                  rw [hcells' i]
                  have hin : 0 ≤ i ∧ i < 0 + 32 * ws.length := by omega
                  simp only [hin, and_self, ↓reduceIte, Nat.sub_zero]
                  rw [← hdataEq, ba_extract_get! (wordsBytes ws) 0 dataLen i (by rw [wordsBytes_size]; omega) (by omega),
                    Nat.zero_add, wordsBytes_get! ws i (by omega)]
            constructor
            · intro o hex
              obtain ⟨_, _, _, hbo, _⟩ := hrun (.halt o) hex
              cases hbo
            · intro env' st' t hex ht
              obtain ⟨env1, st1, blk1, hbo, hptr', hblk', hbytes', hsz', hcells'⟩ := hrun (.cont env' st') hex
              cases hbo
              have hdataSize : (Fe.Sem.assertData msg).size = dataLen := by
                rw [← hdataEq, ba_extract_size, wordsBytes_size]
                omega
              obtain ⟨r, hr, hrb⟩ := readBytes_of_cells (st := st') (b := st.blocks.size) (off := 0)
                (len := dataLen) (blk := blk1) (bs := Fe.Sem.assertData msg)
                hblk' hbytes' (by omega) (by omega) hdataSize (fun i hi => by simpa using hcells' i hi)
              rw [htU] at ht
              have hlenOp : evalOp env' (.imm 256 dataLen) = some (.int 256 dataLen) := by simp [evalOp]
              simp only [stepTerm, hptr', hlenOp, Fe.Sonatina.H.Val.isScalar, Bool.and_self, ↓reduceIte,
                Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hr, hrb] at ht
              exact ht.symm
          · cases hok
      · cases hok
    · cases hok

end Fe.Link2
