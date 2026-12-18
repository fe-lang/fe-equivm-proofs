import Fe.Sonatina.Link2.Heap
import Fe.Sonatina.Link2.EventsLog

/-!
# Link 2 M5b Phase 1: `DynString` memory primitives, `evm_return`, `keccak_words`, and storage layout

Purely additive `StRel` primitives and representation lemmas for `core::abi::DynString` and
`weth9::sol_string::SolString`, reusing `Heap.lean` and `EventsLog.lean`:

- **`StRel.mloadWord` / `StRel.mloadWord_stepInst`**: reading a 32-byte word from a tracked heap
  buffer matches `Fe.Sem.bytesNat (w.memory.readWithPadding (e.addr + off) 32)` (and `World.mload`).
- **`StRel.mloadBytes_stepInst` / `readPaddedWord_eq`**: `evm_mload_bytes` + left-shift matches
  `Fe.Sem` `Builtin.ReadPaddedWord`.
- **`StRel.writeHeapBytes` / `StRel.mcopyRange`**: writing/copying a `ByteArray` range into a
  tracked heap buffer preserves `StRel` (directly backing `evm_mcopy` and `DynString::encode`).
- **`StRel.returnRange` / `StRel.revertRange` / `StRel.setReturnData`**: `evm_return` / `evm_revert`
  on a tracked heap buffer matches `Fe.Sem` `Builtin.ReturnData` / `Builtin.Revert` and `WorldRel`,
  using `StRel.setWorld` so it stays decoupled from any `Rel.lean` extensions.
- **`StRel.keccakWord_stepInst` / `StRel.keccakMemWord`**: single-word `evm_keccak256_words` and
  32-byte `evm_keccak256` match `Fe.Sem` `Builtin.IntrinsicKeccakWords` / `specHost.keccak256`.
- **`DynStringRel`** + Solidity/Fe short (`< 32B`) vs long (`>= 32B`) storage layout round-trip
  lemmas (`roundUpWords`, `wordCount`, `dynStringTailBytes`, `solStringLeadingBytes`,
  `solStringStoredLen`, `solStringShortSlot0`, `solStringLongSlot0`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HFunc HBlock HModule HEnv evmH
  stepTerm stepInst bindVals evalOp MByte align32 heapBudget MemBlock)

/-! ## Section 1: Pure `ByteArray` / `bytesNat` / `readWithPadding` helpers -/

/-- Round byte length `n` up to a multiple of 32 bytes (`core::abi::round_up_words`). -/
def roundUpWords (n : Nat) : Nat :=
  if n = 0 then 0 else ((n - 1) / 32 + 1) * 32

/-- Number of 32-byte words needed to hold `n` bytes (`weth9::sol_string::word_count`). -/
def wordCount (n : Nat) : Nat :=
  (n + 31) / 32

theorem roundUpWords_zero : roundUpWords 0 = 0 := rfl

theorem roundUpWords_eq_wordCount_mul_32 (n : Nat) : roundUpWords n = wordCount n * 32 := by
  unfold roundUpWords wordCount
  by_cases hn : n = 0
  · subst hn; rfl
  · simp [hn]; omega

theorem roundUpWords_ge (n : Nat) : n ≤ roundUpWords n := by
  rw [roundUpWords_eq_wordCount_mul_32]; unfold wordCount; omega

theorem roundUpWords_eq_align32 (n : Nat) : roundUpWords n = align32 n := by
  rw [roundUpWords_eq_wordCount_mul_32]; unfold wordCount align32; omega

theorem roundUpWords_short {n : Nat} (hpos : 0 < n) (hlt : n ≤ 32) : roundUpWords n = 32 := by
  rw [roundUpWords_eq_wordCount_mul_32]; unfold wordCount; omega

private theorem foldl_mul256_shift (init : Nat) (l : List UInt8) :
    l.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) init =
      init * 256 ^ l.length + l.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (init * 256 + b.toNat), ih b.toNat, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm (256 ^ bs.length) 256, ← Nat.mul_assoc]
    omega

private theorem foldl_mul256_lt (l : List UInt8) :
    l.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0 < 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [foldl_mul256_shift, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    have h1 : b.toNat * 256 ^ bs.length + 256 ^ bs.length ≤ 256 * 256 ^ bs.length := by
      have : b.toNat + 1 ≤ 256 := hb
      calc b.toNat * 256 ^ bs.length + 256 ^ bs.length
          = (b.toNat + 1) * 256 ^ bs.length := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 256 * 256 ^ bs.length := Nat.mul_le_mul_right _ this
    rw [Nat.mul_comm (256 ^ bs.length) 256]
    omega

private theorem ba_getElem_eq_get! (bs : ByteArray) (i : Nat) (hi : i < bs.size) :
    bs.data[i]'hi = bs.get! i :=
  (getElem!_pos bs.data i hi).symm

theorem bytesNat_lt_pow (bs : ByteArray) : Fe.Sem.bytesNat bs < 2 ^ (8 * bs.size) := by
  unfold Fe.Sem.bytesNat
  rw [← Array.foldl_toList]
  have h := foldl_mul256_lt bs.data.toList
  rw [Array.length_toList] at h
  have hpow : (256 : Nat) ^ bs.data.size = 2 ^ (8 * bs.size) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]; rfl
  rwa [hpow] at h

theorem bytesNat_lt_256 {bs : ByteArray} (hsz : bs.size ≤ 32) : Fe.Sem.bytesNat bs < 2 ^ 256 := by
  have h1 := bytesNat_lt_pow bs
  have h2 : 2 ^ (8 * bs.size) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem foldl_mul256_zeroes (k : Nat) :
    (List.replicate k (0 : UInt8)).foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.foldl_cons, UInt8.toNat_zero, Nat.zero_mul, Nat.zero_add]
    exact ih

/-- Appending `k` zero bytes to `bs` multiplies `Fe.Sem.bytesNat bs` by `2 ^ (8 * k)`. -/
theorem bytesNat_append_zeroes (bs : ByteArray) (k : Nat) :
    Fe.Sem.bytesNat (bs ++ ⟨Array.replicate k 0⟩) = Fe.Sem.bytesNat bs * 2 ^ (8 * k) := by
  unfold Fe.Sem.bytesNat
  rw [← Array.foldl_toList, ← Array.foldl_toList, ByteArray.data_append, Array.toList_append,
    Array.toList_replicate, List.foldl_append, foldl_mul256_shift, foldl_mul256_zeroes,
    Nat.add_zero, List.length_replicate, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

/-- Shifting `bytesNat bs` left by `256 - 8 * bs.size` (as `evm_mload_bytes` + `shl` does in
    `impl_trait_MemSlice__word_at`) matches `Fe.Sem`'s `Builtin.ReadPaddedWord`. -/
theorem readPaddedWord_eq {bs : ByteArray} (hsz : bs.size ≤ 32) :
    (Fe.Sem.bytesNat bs * 2 ^ (256 - 8 * bs.size)) % 2 ^ 256 =
      Fe.Sem.bytesNat (bs ++ ⟨Array.replicate (32 - bs.size) 0⟩) := by
  have hexp : 256 - 8 * bs.size = 8 * (32 - bs.size) := by omega
  rw [hexp, ← bytesNat_append_zeroes]
  have hlt : Fe.Sem.bytesNat (bs ++ ⟨Array.replicate (32 - bs.size) 0⟩) < 2 ^ 256 := by
    apply bytesNat_lt_256
    rw [byteArray_append_size]
    have hrep : (ByteArray.mk (Array.replicate (32 - bs.size) 0)).size = 32 - bs.size :=
      Array.size_replicate
    omega
  exact Nat.mod_eq_of_lt hlt

/-! ## Section 2: `StRel.mloadWord` and `StRel.mloadBytes` -/

private theorem fragsOf_all_bytes {cs : List MByte} (h : ∀ c ∈ cs, ∃ b, c = .byte b) :
    Fe.Sonatina.H.fragsOf cs = none := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    obtain ⟨b, rfl⟩ := h c List.mem_cons_self
    rfl

private theorem cellsAt_eq_plain_bytes {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {e : HeapEntry} {b o len : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hfit : o + len ≤ e.len) (hwr : ∀ j < len, Written G b (o + j)) :
    st.cellsAt b o len =
      (List.range len).map (fun j => MByte.byte (w.memory.get! (e.addr + o + j))) := by
  obtain ⟨blk, hblk, _, hblksz, _⟩ := hrel.heap.block e he
  rw [hb] at hblk
  unfold Fe.Sonatina.H.State.cellsAt
  simp only [hblk]
  apply List.map_congr_left
  intro j hj
  have hjlt : j < len := List.mem_range.mp hj
  have hpb := hrel.heap.bytes e he (o + j) (by omega) (hb ▸ hwr j hjlt)
  rw [hb] at hpb
  obtain ⟨blk', hblk', hget⟩ := hpb
  rw [hblk] at hblk'; cases hblk'
  rw [Array.getD_eq_getD_getElem?, hget, Option.getD_some, Nat.add_assoc]

private theorem mapM_val?_plain_bytes (addrOf : Nat → Nat) (bs : List UInt8) :
    (bs.map MByte.byte).mapM (fun c : MByte => c.val? addrOf) = some bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, ih]
    rfl

private theorem readWithPadding_toList_eq_range (m : ByteArray) (addr len : Nat)
    (hfit : addr + len ≤ m.size) :
    (m.readWithPadding addr len).data.toList = (List.range len).map (fun j => m.get! (addr + j)) := by
  apply List.ext_getElem
  · rw [Array.length_toList, List.length_map, List.length_range]
    exact readWithPadding_size_of_le m addr len hfit
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    have hi : i < len := by rw [List.length_map, List.length_range] at h2; exact h2
    have hsz : (m.readWithPadding addr len).size = len := readWithPadding_size_of_le m addr len hfit
    have hget := readWithPadding_get!_of_le m addr len i hfit hi
    have h1' : (m.readWithPadding addr len).data[i]'(by omega) = (m.readWithPadding addr len).get! i :=
      ba_getElem_eq_get! (m.readWithPadding addr len) i (by omega)
    rw [Array.getElem_toList, h1', hget]

/-- **Main `mload` theorem**: reading a 32-byte word from a tracked heap buffer `e ∈ G.heap`
    (`e.block = b`, `o + 32 ≤ e.len`, written in `[o, o + 32)`) succeeds without UB and yields
    `.int 256 (Fe.Sem.bytesNat (w.memory.readWithPadding (e.addr + o) 32))`. -/
theorem StRel.mloadWord {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {e : HeapEntry} {b o : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hfit : o + 32 ≤ e.len) (hwr : ∀ j < 32, Written G b (o + j)) :
    let word := Fe.Sem.bytesNat (w.memory.readWithPadding (e.addr + o) 32)
    word < 2 ^ 256 ∧
    st.range (.ptr b o) 32 = some (.at b o) ∧
    st.load b o (.int 256) = some (.int 256 word) := by
  obtain ⟨blk, hblk, _, hblksz, _⟩ := hrel.heap.block e he
  rw [hb] at hblk
  obtain ⟨_, hmem_hi⟩ := hrel.heap.inMem e he
  have hmem_lt : w.memory.size < UInt256.size := hrel.heap.memLt
  have hmem_fit : e.addr + o + 32 ≤ w.memory.size := by omega
  have ho_lt : o + 32 < 2 ^ 256 := by unfold UInt256.size at hmem_lt; omega
  have hsz32 : (w.memory.readWithPadding (e.addr + o) 32).size = 32 :=
    readWithPadding_size_of_le w.memory (e.addr + o) 32 hmem_fit
  have hword_lt : Fe.Sem.bytesNat (w.memory.readWithPadding (e.addr + o) 32) < 2 ^ 256 :=
    bytesNat_lt_256 (by omega)
  have hrange : st.range (.ptr b o) 32 = some (.at b o) := by
    unfold Fe.Sonatina.H.State.range
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hblk, hblksz, hfit, ho_lt, and_self, ↓reduceIte]
  have hcells := cellsAt_eq_plain_bytes hrel he hb hfit hwr
  have hlist := readWithPadding_toList_eq_range w.memory (e.addr + o) 32 hmem_fit
  have hcells_eq : st.cellsAt b o 32 = (w.memory.readWithPadding (e.addr + o) 32).data.toList.map MByte.byte := by
    rw [hcells, hlist, List.map_map]; rfl
  have hfrags : Fe.Sonatina.H.fragsOf (st.cellsAt b o 32) = none := by
    apply fragsOf_all_bytes
    intro c hc
    rw [hcells_eq] at hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨x, rfl⟩
  have hmapM : (st.cellsAt b o 32).mapM (fun c : MByte => c.val? st.addrOf) =
      some (w.memory.readWithPadding (e.addr + o) 32).data.toList := by
    rw [hcells_eq]
    exact mapM_val?_plain_bytes st.addrOf _
  have hload : st.load b o (.int 256) = some (.int 256 (Fe.Sem.bytesNat (w.memory.readWithPadding (e.addr + o) 32))) := by
    unfold Fe.Sonatina.H.State.load
    dsimp only
    rw [hmapM, hfrags]
    have hba : ByteArray.mk (w.memory.readWithPadding (e.addr + o) 32).data.toList.toArray =
        w.memory.readWithPadding (e.addr + o) 32 := by
      simp
    dsimp only
    rw [hba, Reasoning.Theory.uInt256OfByteArray_eq]
    have hlt2 : fromByteArrayBigEndian (w.memory.readWithPadding (e.addr + o) 32) < UInt256.size := by
      rw [← Fe.EVM.bytesNat_eq]; exact hword_lt
    rw [UInt256.toNat_ofNat_of_lt hlt2, ← Fe.EVM.bytesNat_eq]
    simp only [hword_lt, ↓reduceIte]
  exact ⟨hword_lt, hrange, hload⟩

/-- `stepInst` wrapper for typed `mload a i256` on a tracked heap buffer. -/
theorem StRel.mloadWord_stepInst {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {ap : Fe.Sonatina.Operand} {e : HeapEntry} {b o : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hfit : o + 32 ≤ e.len) (hwr : ∀ j < 32, Written G b (o + j))
    (ha : evalOp env ap = some (.ptr b o)) :
    let word := Fe.Sem.bytesNat (w.memory.readWithPadding (e.addr + o) 32)
    stepInst c I env st (.base (.mload ap (.int 256))) = .ok [.int 256 word] st := by
  obtain ⟨_, hrange, hload⟩ := hrel.mloadWord he hb hfit hwr
  have hvalTy : Fe.Sonatina.H.Ty.value (.int 256) = true := by decide
  simp only [stepInst, ha, Fe.Sonatina.H.Val.isScalar, ↓reduceIte, hvalTy, hrange, hload]

/-- `stepInst` wrapper for `evm_mload_bytes a l` (`len ≤ 32`) on a tracked heap buffer. -/
theorem StRel.mloadBytes_stepInst {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {ap lp : Fe.Sonatina.Operand} {e : HeapEntry} {b o len : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hle32 : len ≤ 32) (hfit : o + len ≤ e.len) (hwr : ∀ j < len, Written G b (o + j))
    (ha : evalOp env ap = some (.ptr b o)) (hl : evalOp env lp = some (.int 256 len)) :
    let word := Fe.Sem.bytesNat (w.memory.readWithPadding (e.addr + o) len)
    stepInst c I env st (.mloadBytes ap lp) = .ok [.int 256 word] st := by
  have hgt : ¬ (len > 32) := by omega
  by_cases hlen0 : len = 0
  · subst hlen0
    obtain ⟨_, hmem_hi⟩ := hrel.heap.inMem e he
    have hzero : w.memory.readWithPadding (e.addr + o) 0 = ByteArray.empty := by
      apply Fe.EVM.bytes_ext
      have hsz := readWithPadding_size_of_le w.memory (e.addr + o) 0 (by omega)
      have hlen : (w.memory.readWithPadding (e.addr + o) 0).data.toList.length = 0 := by
        rw [Array.length_toList]; exact hsz
      exact List.eq_nil_of_length_eq_zero hlen
    simp [stepInst, ha, hl, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
      Fe.Sonatina.H.Val.word, hzero, Fe.Sem.bytesNat]
  · obtain ⟨r, hr, hrb⟩ := hrel.readHeapBytes he hb hfit hwr
    simp only [stepInst, ha, hl, Fe.Sonatina.H.Val.isScalar, Bool.and_self, ↓reduceIte,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hgt, hlen0, hr, hrb, Fe.EVM.bytesNat_eq]

/-! ## Section 3: `StRel.writeHeapBytes` and `StRel.mcopyRange` -/

private theorem list_foldlM_congr_ds {α β : Type} {f g : β → α → Option β} :
    ∀ {l : List α} {acc : β}, (∀ acc x, x ∈ l → f acc x = g acc x) → l.foldlM f acc = l.foldlM g acc
  | [], _, _ => rfl
  | x :: xs, acc, h => by
    simp only [List.foldlM_cons, h acc x List.mem_cons_self]
    cases g acc x with
    | none => rfl
    | some acc' => exact list_foldlM_congr_ds fun a y hy => h a y (List.mem_cons_of_mem _ hy)

private theorem pairwise_symm_ds {α : Type} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a)
    {l : List α} (hp : l.Pairwise R) :
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  induction hp with
  | nil => intro _ h; cases h
  | cons h1 _ ih =>
    intro a ha b hb hne
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact False.elim (hne rfl)
      · exact h1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hsym _ _ (h1 a ha')
      · exact ih a ha' b hb' hne

/-- Writing an arbitrary `ByteArray` `bs` into a tracked heap block `e ∈ G.heap` at offset `o`
    (`o + bs.size ≤ e.len`) against `bs.write 0 w.memory (e.addr + o) bs.size` preserves `StRel`
    and marks `[o, o + bs.size)` written. -/
theorem StRel.writeHeapBytes {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {e : HeapEntry} {b o : Nat} {bs : ByteArray}
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hfit : o + bs.size ≤ e.len) :
    let r : Fe.Sonatina.H.Range := if bs.size = 0 then .empty else .at b o
    let w' : World := { w with memory := bs.write 0 w.memory (e.addr + o) bs.size }
    let st' : Fe.Sonatina.H.State := st.write r (bs.data.toList.map MByte.byte)
    let G' : W := { G with written := (b, o, o + bs.size) :: G.written }
    st.range (.ptr b o) bs.size = some r ∧
    e.addr + o + bs.size ≤ w.memory.size ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    ∀ j < bs.size, Written G' b (o + j) := by
  obtain ⟨blk, hblk, hkind, hblksz, hbytes⟩ := hrel.heap.block e he
  rw [hb] at hblk
  have hblt : b < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
  obtain ⟨hres, hmem_hi⟩ := hrel.heap.inMem e he
  have hmem_lt : w.memory.size < UInt256.size := hrel.heap.memLt
  have hmem_fit : e.addr + o + bs.size ≤ w.memory.size := by omega
  have ho_lt : o + bs.size < 2 ^ 256 := by unfold UInt256.size at hmem_lt; omega
  have hle : G ≤ { G with written := (b, o, o + bs.size) :: G.written } :=
    ⟨fun _ h => h, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, rfl, rfl, Nat.le_refl _, rfl⟩
  have hwr_new : ∀ j < bs.size, Written { G with written := (b, o, o + bs.size) :: G.written } b (o + j) :=
    fun j hj => ⟨o, o + bs.size, List.mem_cons_self, by omega, by omega⟩
  by_cases hsz0 : bs.size = 0
  · have hrange : st.range (.ptr b o) bs.size = some .empty := by
      simp [Fe.Sonatina.H.State.range, hsz0]
    have hle0 : G ≤ { G with written := (b, o, o + 0) :: G.written } := by
      simpa [hsz0] using hle
    refine ⟨by rw [hrange]; simp [hsz0], hmem_fit, hle, ?_, hwr_new⟩
    simp only [hsz0, ↓reduceIte, Fe.Sonatina.H.State.write]
    rw [show bs.write 0 w.memory (e.addr + o) 0 = w.memory from by unfold ByteArray.write; rfl]
    exact
      { world := hrel.world
        objs :=
          { inj := hrel.objs.inj
            cellFree := hrel.objs.cellFree
            tyMatch := hrel.objs.tyMatch
            frags := hrel.objs.frags
            block := hrel.objs.block
            cell := fun e' he' => by
              obtain ⟨x, hx, hrest⟩ := hrel.objs.cell e' he'
              refine ⟨x, hx, ?_⟩
              cases x with
              | none => exact hrest
              | some v =>
                obtain ⟨n, hv, hnsz, hall, hld, hvr⟩ := hrest
                exact ⟨n, hv, hnsz, hall, hld, ValRel.mono hle0 (CellsKeep.refl s.cells.size s G) _ hvr⟩ }
        heap :=
          { block := hrel.heap.block
            inj := hrel.heap.inj
            disj := hrel.heap.disj
            inMem := hrel.heap.inMem
            bytes := fun e' he' o' ho' hwr' => by
              rcases hwr' with ⟨lo, hi, hmem, hlo, hhi⟩
              rcases List.mem_cons.mp hmem with heq | hold
              · cases heq; omega
              · exact hrel.heap.bytes e' he' o' ho' ⟨lo, hi, hold, hlo, hhi⟩
            size := hrel.heap.size
            memGe := hrel.heap.memGe
            memLt := hrel.heap.memLt }
        writtenLt := fun b' lo hi hmem => by
          rcases List.mem_cons.mp hmem with heq | hold
          · cases heq; exact hblt
          · exact hrel.writtenLt b' lo hi hold
        objWritten := fun b' lo hi hmem hobj => by
          rcases List.mem_cons.mp hmem with heq | hold
          · cases heq
            obtain ⟨blk', hblk', hkind'⟩ := hobj
            rw [hblk] at hblk'; cases hblk'; rw [hkind] at hkind'; cases hkind'
          · exact hrel.objWritten b' lo hi hold hobj
        req := hrel.req
        sum := hrel.sum }
  · have hw'_sz : (bs.write 0 w.memory (e.addr + o) bs.size).size = w.memory.size :=
      byteArray_write_size bs w.memory (e.addr + o) hsz0 hmem_fit
    have hrange : st.range (.ptr b o) bs.size = some (.at b o) := by
      unfold Fe.Sonatina.H.State.range
      simp only [hsz0, ↓reduceIte, hblk, hblksz, hfit, ho_lt, and_self, ↓reduceIte]
    let cs := bs.data.toList.map MByte.byte
    have hcs_len : cs.length = bs.size := by
      show (bs.data.toList.map MByte.byte).length = bs.data.size
      rw [List.length_map, Array.length_toList]
    have hobj_ne : ∀ e' ∈ G.objs, e'.block ≠ b := fun e' he' heq => by
      obtain ⟨_, _, blk', hblk', hkind', -⟩ := hrel.objs.block e' he'
      rw [heq, hblk] at hblk'; cases hblk'; rw [hkind] at hkind'; cases hkind'
    have hb_ne : ∀ b', b' ≠ b → (st.write (.at b o) cs).blocks[b']? = st.blocks[b']? := fun b' hne => by
      rw [Fe.Sonatina.H.write_blocks_get?]; cases st.blocks[b']? <;> simp [hne]
    have haddr : (st.write (.at b o) cs).addrOf = st.addrOf := Fe.Sonatina.H.addrOf_write st (.at b o) cs
    have hsz : (st.write (.at b o) cs).blocks.size = st.blocks.size := Fe.Sonatina.H.write_blocks_size st b o cs
    have hcells_ne : ∀ b', b' ≠ b → ∀ o' n, (st.write (.at b o) cs).cellsAt b' o' n = st.cellsAt b' o' n := by
      intro b' hne o' n; simp [Fe.Sonatina.H.State.cellsAt, hb_ne b' hne]
    have hload_ne : ∀ b', b' ≠ b → ∀ o' ty, (st.write (.at b o) cs).load b' o' ty = st.load b' o' ty := by
      intro b' hne o' ty; simp [Fe.Sonatina.H.State.load, hcells_ne b' hne, haddr]
    have hloadTy_ne : ∀ structs b', b' ≠ b → ∀ fuel o' ty,
        (st.write (.at b o) cs).loadTy structs b' fuel o' ty = st.loadTy structs b' fuel o' ty := by
      intro structs b' hne fuel
      induction fuel with
      | zero => intro o' ty; cases ty <;> simp [Fe.Sonatina.H.State.loadTy, hload_ne b' hne]
      | succ fuel ih =>
        intro o' ty
        cases ty with
        | int _ | ptr _ | objRef _ => simp [Fe.Sonatina.H.State.loadTy, hload_ne b' hne]
        | struct _ | array _ _ | unit | constRef _ | enum _ =>
          unfold Fe.Sonatina.H.State.loadTy
          congr 1; funext tys; congr 1
          exact list_foldlM_congr_ds fun acc t _ => by rw [ih]
    have hloadV_ne : ∀ structs b', b' ≠ b → ∀ fuel o' ty,
        (st.write (.at b o) cs).loadV structs b' fuel o' ty = st.loadV structs b' fuel o' ty := by
      intro structs b' hne fuel
      induction fuel with
      | zero => intro o' ty; cases ty <;> simp [Fe.Sonatina.H.State.loadV, hcells_ne b' hne, hload_ne b' hne]
      | succ fuel ih =>
        intro o' ty
        cases ty with
        | int _ | ptr _ | objRef _ => simp [Fe.Sonatina.H.State.loadV, hcells_ne b' hne, hload_ne b' hne]
        | enum name =>
          unfold Fe.Sonatina.H.State.loadV
          congr 1; funext ⟨tb, vs⟩; dsimp only; rw [ih]; congr 1; funext ⟨tag, _⟩
          cases tag with
          | int _ t =>
            dsimp only; split
            · congr 1; funext tys; congr 1; exact list_foldlM_congr_ds fun acc t' _ => by rw [ih]
            · rfl
          | _ => rfl
        | struct _ | array _ _ | unit | constRef _ =>
          unfold Fe.Sonatina.H.State.loadV
          congr 1; funext tys; congr 1
          exact list_foldlM_congr_ds fun acc t _ => by rw [ih]
    have hblk_wr : ∃ blk', (st.write (.at b o) cs).blocks[b]? = some blk' ∧
        blk'.kind = .malloc ∧ blk'.size = e.len ∧ blk'.bytes.size = e.len := by
      rw [Fe.Sonatina.H.write_blocks_get?, hblk]
      simp only [↓reduceIte, Option.map_some]
      exact ⟨_, rfl, hkind, hblksz, by rw [Fe.Sonatina.H.foldl_set_size, hbytes]⟩
    have hwrld : (st.write (.at b o) cs).world = st.world := by
      unfold Fe.Sonatina.H.State.write; cases st.blocks[b]? <;> rfl
    have hreq_eq : (st.write (.at b o) cs).heapReq = st.heapReq := by
      unfold Fe.Sonatina.H.State.write; cases st.blocks[b]? <;> rfl
    refine ⟨by rw [hrange]; simp [hsz0], hmem_fit, hle, ?_, hwr_new⟩
    simp only [hsz0, ↓reduceIte]
    exact
      { world := by unfold WorldRel; rw [hwrld]; exact hrel.world
        objs :=
          { inj := hrel.objs.inj
            cellFree := hrel.objs.cellFree
            tyMatch := hrel.objs.tyMatch
            frags := fun e' he' blk' hblk' => by
              rw [hb_ne e'.block (hobj_ne e' he')] at hblk'
              rw [hsz]; exact hrel.objs.frags e' he' blk' hblk'
            block := fun e' he' => by
              obtain ⟨n, hnsz, blk', hblk', rest⟩ := hrel.objs.block e' he'
              exact ⟨n, hnsz, blk', (hb_ne e'.block (hobj_ne e' he')).trans hblk', rest⟩
            cell := fun e' he' => by
              have hne := hobj_ne e' he'
              obtain ⟨x, hx, hrest⟩ := hrel.objs.cell e' he'
              refine ⟨x, hx, ?_⟩
              cases x with
              | none => intro n hnsz; rw [hcells_ne e'.block hne]; exact hrest n hnsz
              | some v =>
                obtain ⟨n, hv, hnsz, hall, hld, hvr⟩ := hrest
                refine ⟨n, hv, hnsz, by rw [hcells_ne e'.block hne]; exact hall, ?_,
                  ValRel.mono hle (CellsKeep.refl s.cells.size s G) _ hvr⟩
                unfold LoadAt at hld ⊢
                by_cases hht : Fe.Sonatina.H.Ty.hType G.structs Fe.Sonatina.H.sizeFuel e'.ty = true
                · simp only [hht, ite_true] at hld ⊢
                  cases hsz' : Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel e'.ty with
                  | none => simp [hsz'] at hld
                  | some m =>
                    cases m with
                    | zero => simpa [hsz'] using hld
                    | succ m' => simp only [hsz'] at hld ⊢; rwa [hloadTy_ne G.structs e'.block hne]
                · simp only [hht] at hld ⊢
                  by_cases hvt : Fe.Sonatina.H.Ty.vType G.structs Fe.Sonatina.H.sizeFuel e'.ty = true
                  · simp only [hvt, ite_true] at hld ⊢; rwa [hloadV_ne G.structs e'.block hne]
                  · simp only [hvt] at hld ⊢; exact hld }
        heap :=
          { block := fun e' he' => by
              by_cases hbb : e'.block = b
              · have heq := hrel.heap.eq_of_block he' he (hbb.trans hb.symm)
                rcases heq.symm with rfl
                rw [hb]; exact hblk_wr
              · obtain ⟨blk', hblk', rest⟩ := hrel.heap.block e' he'
                exact ⟨blk', (hb_ne e'.block hbb).trans hblk', rest⟩
            inj := hrel.heap.inj
            disj := hrel.heap.disj
            inMem := fun e' he' => by
              have := hrel.heap.inMem e' he'
              simpa [hw'_sz] using this
            bytes := fun e' he' o' ho' hwr' => by
              have hltM : e'.addr + o' < w.memory.size := by
                have := (hrel.heap.inMem e' he').2; omega
              have hgetW : (bs.write 0 w.memory (e.addr + o) bs.size).get! (e'.addr + o') =
                  if e.addr + o ≤ e'.addr + o' ∧ e'.addr + o' < e.addr + o + bs.size
                  then bs.get! (e'.addr + o' - (e.addr + o))
                  else w.memory.get! (e'.addr + o') :=
                byteArray_write_get! bs w.memory (e.addr + o) (e'.addr + o') hsz0 hmem_fit hltM
              by_cases hbb : e'.block = b
              · have heq := hrel.heap.eq_of_block he' he (hbb.trans hb.symm)
                rcases heq.symm with rfl
                rw [hb] at hwr' ⊢
                obtain ⟨blk', hblk', -, -, hbytes'⟩ := hblk_wr
                have hszle : o + cs.length ≤ st.blocks[b].bytes.size := by
                  have heqb : st.blocks[b] = blk := by simpa [Array.getElem?_eq_getElem hblt] using hblk
                  rw [heqb, hbytes, hcs_len]; exact hfit
                have hcell := Fe.Sonatina.H.cell_write st b o cs b o' hblt hszle
                have hltO' : o' < blk'.bytes.size := by omega
                by_cases hin : o ≤ o' ∧ o' < o + bs.size
                · have hinA : e.addr + o ≤ e.addr + o' ∧ e.addr + o' < e.addr + o + bs.size := by omega
                  simp only [hgetW, hinA, and_self, ↓reduceIte]
                  refine ⟨blk', hblk', ?_⟩
                  have hgetD : blk'.bytes.getD o' (.byte 0) = cs.getD (o' - o) (.byte 0) := by
                    simp only [Fe.Sonatina.H.State.cell, hblk', Option.map_some, Option.getD_some, true_and,
                      hin.1, ↓reduceIte] at hcell
                    rw [hcell, List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
                  have hcs_el : cs.getD (o' - o) (.byte 0) = .byte (bs.get! (o' - o)) := by
                    have hltC : o' - o < cs.length := by omega
                    rw [List.getD_eq_getElem _ _ hltC]
                    simp only [cs, List.getElem_map, Array.getElem_toList]
                    have hltB : o' - o < bs.size := by omega
                    rw [ba_getElem_eq_get! bs (o' - o) hltB]
                  rw [Array.getElem?_eq_getElem hltO']
                  have : blk'.bytes[o'] = blk'.bytes.getD o' (.byte 0) := by simp [Array.getD, hltO']
                  rw [this, hgetD, hcs_el, show e.addr + o' - (e.addr + o) = o' - o by omega]
                · have houtA : ¬ (e.addr + o ≤ e.addr + o' ∧ e.addr + o' < e.addr + o + bs.size) := by omega
                  simp only [hgetW, houtA, ↓reduceIte]
                  have hold : Written G b o' := by
                    rcases hwr' with ⟨lo, hi, hmem, hlo, hhi⟩
                    rcases List.mem_cons.mp hmem with heq | hold
                    · cases heq; exfalso; exact hin ⟨hlo, hhi⟩
                    · exact ⟨lo, hi, hold, hlo, hhi⟩
                  obtain ⟨blk0, hblk0, hget0⟩ := hrel.heap.bytes e he o' ho' (hb.symm ▸ hold)
                  rw [hb, hblk] at hblk0; cases hblk0
                  refine ⟨blk', hblk', ?_⟩
                  have hgetD : blk'.bytes.getD o' (.byte 0) = blk.bytes.getD o' (.byte 0) := by
                    simp only [Fe.Sonatina.H.State.cell, hblk', hblk, Option.map_some, Option.getD_some,
                      true_and] at hcell
                    rw [hcell]
                    by_cases hle' : o ≤ o'
                    · have hgeC : cs.length ≤ o' - o := by omega
                      simp only [hle', ↓reduceIte, List.getElem?_eq_none hgeC]; rfl
                    · simp only [hle', ↓reduceIte]
                  have hltO : o' < blk.bytes.size := by omega
                  rw [Array.getElem?_eq_getElem hltO']
                  have h1 : blk'.bytes[o'] = blk'.bytes.getD o' (.byte 0) := by simp [Array.getD, hltO']
                  have h2 : blk.bytes.getD o' (.byte 0) = blk.bytes[o'] := by simp [Array.getD, hltO]
                  rw [h1, hgetD, h2]
                  simpa [Array.getElem?_eq_getElem hltO] using hget0
              · have hdisj : e.addr + e.len ≤ e'.addr ∨ e'.addr + e'.len ≤ e.addr := by
                  have hne : e' ≠ e := fun h => hbb (by rw [h, hb])
                  have := pairwise_symm_ds (fun _ _ h => Or.symm h) hrel.heap.disj e' he' e he hne
                  rcases this with h | h
                  · exact .inr h
                  · exact .inl h
                have houtA : ¬ (e.addr + o ≤ e'.addr + o' ∧ e'.addr + o' < e.addr + o + bs.size) := by omega
                simp only [hgetW, houtA, ↓reduceIte]
                have hold : Written G e'.block o' := by
                  rcases hwr' with ⟨lo, hi, hmem, hlo, hhi⟩
                  rcases List.mem_cons.mp hmem with heq | hold
                  · cases heq; exfalso; exact hbb rfl
                  · exact ⟨lo, hi, hold, hlo, hhi⟩
                obtain ⟨blk', hblk', hget'⟩ := hrel.heap.bytes e' he' o' ho' hold
                exact ⟨blk', (hb_ne e'.block hbb).trans hblk', hget'⟩
            size := by rw [hw'_sz]; exact hrel.heap.size
            memGe := by rw [hw'_sz]; exact hrel.heap.memGe
            memLt := by rw [hw'_sz]; exact hrel.heap.memLt }
        writtenLt := fun b' lo hi hmem => by
          rw [hsz]
          rcases List.mem_cons.mp hmem with heq | hold
          · cases heq; exact hblt
          · exact hrel.writtenLt b' lo hi hold
        objWritten := fun b' lo hi hmem hobj => by
          obtain ⟨blk', hblk', hkind'⟩ := hobj
          obtain ⟨blkW, hblkW, hkindW, -, -⟩ := hblk_wr
          have hne : b' ≠ b := fun h => by
            subst h; rw [hblkW] at hblk'; cases hblk'; rw [hkindW] at hkind'; cases hkind'
          rw [hcells_ne b' hne]
          rcases List.mem_cons.mp hmem with heq | hold
          · cases heq; exact False.elim (hne rfl)
          · exact hrel.objWritten b' lo hi hold ⟨blk', (hb_ne b' hne).symm.trans hblk', hkind'⟩
        req := by rw [hreq_eq]; exact hrel.req
        sum := by rw [hreq_eq]; exact hrel.sum }

/-- **Main `evm_mcopy` theorem**: copying `len` written bytes from `src ∈ G.heap` at `srcOff` into
    `dst ∈ G.heap` at `dstOff` via `evmH I st .mcopy` matches `World` `mcopy` (`memRead` then
    `memWrite`) and preserves `StRel`. -/
theorem StRel.mcopyRange {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {dst src : HeapEntry} {dstOff srcOff len : Nat}
    (hrel : StRel G s w st)
    (hdst : dst ∈ G.heap) (hsrc : src ∈ G.heap)
    (hdFit : dstOff + len ≤ dst.len) (hsFit : srcOff + len ≤ src.len)
    (hsrcWr : ∀ j < len, Written G src.block (srcOff + j)) :
    let bs := w.memory.readWithPadding (src.addr + srcOff) len
    let rd : Fe.Sonatina.H.Range := if len = 0 then .empty else .at dst.block dstOff
    let w' : World := { w with memory := bs.write 0 w.memory (dst.addr + dstOff) len }
    let st' : Fe.Sonatina.H.State := st.write rd (bs.data.toList.map MByte.byte)
    let G' : W := { G with written := (dst.block, dstOff, dstOff + len) :: G.written }
    evmH I st .mcopy [.ptr dst.block dstOff, .ptr src.block srcOff, .int 256 len] = .ok [] st' ∧
    dst.addr + dstOff + len ≤ w.memory.size ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    ∀ j < len, Written G' dst.block (dstOff + j) := by
  obtain ⟨_, hsrc_hi⟩ := hrel.heap.inMem src hsrc
  have hsrc_mem : src.addr + srcOff + len ≤ w.memory.size := by omega
  set bs := w.memory.readWithPadding (src.addr + srcOff) len
  have hbs_sz : bs.size = len := readWithPadding_size_of_le w.memory (src.addr + srcOff) len hsrc_mem
  have hwr := hrel.writeHeapBytes hdst rfl (bs := bs) (by rw [hbs_sz]; exact hdFit)
  obtain ⟨hrd, hdst_mem, hle, hst', hwr_new⟩ := hwr
  rw [hbs_sz] at hrd hdst_mem hle hst' hwr_new
  obtain ⟨rs, hrs, _⟩ := hrel.readHeapBytes hsrc rfl hsFit hsrcWr
  have hcells_copy : (st.cells rs len).map MByte.init = bs.data.toList.map MByte.byte := by
    by_cases hlen0 : len = 0
    · subst hlen0
      have hbs0 : bs.data.toList = [] := by
        have : bs.data.toList.length = 0 := by rw [Array.length_toList]; exact hbs_sz
        exact List.eq_nil_of_length_eq_zero this
      have hrs0 : rs = .empty := by simp [Fe.Sonatina.H.State.range] at hrs; exact hrs.symm
      subst hrs0
      simp [Fe.Sonatina.H.State.cells, hbs0]
    · have hrs_at : rs = .at src.block srcOff := by
        obtain ⟨blk, hblk, _, hblksz, _⟩ := hrel.heap.block src hsrc
        have hlt : srcOff + len < 2 ^ 256 := by
          have := hrel.heap.memLt; unfold UInt256.size at this; omega
        unfold Fe.Sonatina.H.State.range at hrs
        simp only [hlen0, ↓reduceIte, hblk, hblksz, hsFit, hlt, and_self, Option.some.injEq] at hrs
        exact hrs.symm
      subst hrs_at
      have hc := cellsAt_eq_plain_bytes hrel hsrc rfl hsFit hsrcWr
      have hlist := readWithPadding_toList_eq_range w.memory (src.addr + srcOff) len hsrc_mem
      change (st.cellsAt src.block srcOff len).map MByte.init = bs.data.toList.map MByte.byte
      rw [hc, hlist, List.map_map, List.map_map]
      rfl
  have hstep : evmH I st .mcopy [.ptr dst.block dstOff, .ptr src.block srcOff, .int 256 len] =
      .ok [] (st.write (if len = 0 then .empty else .at dst.block dstOff) (bs.data.toList.map MByte.byte)) := by
    unfold evmH
    simp only [Fe.Sonatina.EvmOp.arity, Option.map_some, List.length_cons, List.length_nil,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Fe.Sonatina.EvmOp.memFree,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hrd, hrs, hcells_copy]
  exact ⟨hstep, hdst_mem, hle, hst', hwr_new⟩

/-! ## Section 4: `StRel.returnRange` and `StRel.revertRange` -/

/-- **Main dynamic `evm_return` theorem**: executing `evm_return (.ptr e.block off) (.int 256 n)`
    on a tracked heap buffer `e ∈ G.heap` (`off + n ≤ e.len`, written in `[off, off + n)`) halts
    with `.stop (w.memory.readWithPadding (e.addr + off) n) st.world`, matching `specHost.memRead`
    and `WorldRel w st` (independent of any extra `Rel.lean` fields). -/
theorem StRel.returnRange {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {env : HEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {ap lp : Fe.Sonatina.Operand} {e : HeapEntry} {off n : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + n ≤ e.len) (hwr : ∀ i < n, Written G e.block (off + i))
    (ha : evalOp env ap = some (.ptr e.block off))
    (hl : evalOp env lp = some (.int 256 n)) :
    let bs := w.memory.readWithPadding (e.addr + off) n
    stepTerm I env st (.base (.evmReturn ap lp)) = .halt (.ends (.error (.stop bs st.world))) ∧
    ((specHost regionLen creations).memRead (e.addr + off) n).exec I w = some (.ok (bs, w)) ∧
    WorldEq w st.world := by
  obtain ⟨r, hr, hrb⟩ := hrel.readHeapBytes he rfl hfit hwr
  have hterm : stepTerm I env st (.base (.evmReturn ap lp)) =
      .halt (.ends (.error (.stop (w.memory.readWithPadding (e.addr + off) n) st.world))) := by
    simp only [stepTerm, ha, hl, Fe.Sonatina.H.Val.isScalar, Bool.and_self, ↓reduceIte,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hr, hrb]
  exact ⟨hterm, rfl, hrel.world⟩

/-- Updating only `returnData` on both `w` and `st.world` preserves `StRel` via `StRel.setWorld`. -/
theorem StRel.setReturnData {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    (hrel : StRel G s w st) (rd : ByteArray) :
    StRel G s { w with returnData := rd } { st with world := { st.world with returnData := rd } } :=
  hrel.setWorld ⟨hrel.world.1, hrel.world.2.1, rfl, hrel.world.2.2.2.1, hrel.world.2.2.2.2⟩ rfl rfl rfl

/-- Dynamic `evm_revert` on a tracked heap buffer `e ∈ G.heap` halts with
    `.revert (w.memory.readWithPadding (e.addr + off) n)`, matching `Fe.M.revert`. -/
theorem StRel.revertRangeOp {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {env : HEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {ap lp : Fe.Sonatina.Operand} {e : HeapEntry} {off n : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + n ≤ e.len) (hwr : ∀ i < n, Written G e.block (off + i))
    (ha : evalOp env ap = some (.ptr e.block off))
    (hl : evalOp env lp = some (.int 256 n)) :
    let bs := w.memory.readWithPadding (e.addr + off) n
    stepTerm I env st (.base (.evmRevert ap lp)) = .halt (.ends (.error (.revert bs))) ∧
    ((specHost regionLen creations).memRead (e.addr + off) n).exec I w = some (.ok (bs, w)) := by
  obtain ⟨r, hr, hrb⟩ := hrel.readHeapBytes he rfl hfit hwr
  have hterm : stepTerm I env st (.base (.evmRevert ap lp)) =
      .halt (.ends (.error (.revert (w.memory.readWithPadding (e.addr + off) n)))) := by
    simp only [stepTerm, ha, hl, Fe.Sonatina.H.Val.isScalar, Bool.and_self, ↓reduceIte,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hr, hrb]
  exact ⟨hterm, rfl⟩

/-! ## Section 5: `StRel.keccakWord` (`array_data_slot` / `keccak_words<1>`) -/

private theorem byteArray_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  exact Array.empty_append

/-- Single-word `keccakOfWords` equals `fromByteArrayBigEndian (KEC (Fe.Sem.natBytes slot 32)) % 2^256`. -/
theorem keccakWord_eq {slot : Nat} (hslot : slot < 2 ^ 256) :
    (Fe.Sonatina.keccakOfWords [UInt256.ofNat slot]).toNat =
      fromByteArrayBigEndian (KEC (Fe.Sem.natBytes slot 32)) % 2 ^ 256 := by
  unfold Fe.Sonatina.keccakOfWords
  simp only [List.foldl_cons, List.foldl_nil, byteArray_empty_append]
  rw [← Fe.EVM.natBytes_eq slot (by simpa [UInt256.size] using hslot)]
  rfl

/-- `stepInst` for `evm_keccak256_words` on a single 256-bit word `slot < 2^256` matches
    `specHost.keccak256 (Fe.Sem.natBytes slot 32)` (`std::evm::layout::array_data_slot`). -/
theorem StRel.keccakWord_stepInst {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv}
    {st : Fe.Sonatina.H.State} {op : Fe.Sonatina.Operand} {slot : Nat}
    {regionLen : Nat} {creations : List (String × ByteArray)} {w : World}
    (hslot : slot < 2 ^ 256) (hop : evalOp env op = some (.int 256 slot)) :
    let h := fromByteArrayBigEndian (KEC (Fe.Sem.natBytes slot 32)) % 2 ^ 256
    stepInst c I env st (.base (.keccakWords [op])) = .ok [.int 256 h] st ∧
    ((specHost regionLen creations).keccak256 (Fe.Sem.natBytes slot 32)).exec I w =
      some (.ok (fromByteArrayBigEndian (KEC (Fe.Sem.natBytes slot 32)), w)) := by
  refine ⟨?_, rfl⟩
  have hmap : [op].mapM (evalOp env) = some [.int 256 slot] := by
    simp [hop]
  simp only [stepInst, hmap, List.all_cons, List.all_nil, Fe.Sonatina.H.Val.isScalar,
    Bool.and_true, ↓reduceIte, List.map_cons, List.map_nil, Fe.Sonatina.H.State.uword,
    Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, keccakWord_eq hslot]

/-- 32-byte `evm_keccak256` on a tracked heap buffer `e ∈ G.heap` matches `specHost.keccak256`. -/
theorem StRel.keccakMemWord {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {e : HeapEntry} {off : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + 32 ≤ e.len) (hwr : ∀ i < 32, Written G e.block (off + i)) :
    let bs := w.memory.readWithPadding (e.addr + off) 32
    let h := fromByteArrayBigEndian (KEC bs) % 2 ^ 256
    evmH I st .keccak256 [.ptr e.block off, .int 256 32] = .ok [.int 256 h] st ∧
    ((specHost regionLen creations).keccak256 bs).exec I w =
      some (.ok (fromByteArrayBigEndian (KEC bs), w)) := by
  obtain ⟨r, hr, hrb⟩ := hrel.readHeapBytes he rfl hfit hwr
  refine ⟨?_, rfl⟩
  unfold evmH
  simp only [Fe.Sonatina.EvmOp.arity, Option.map_some, List.length_cons, List.length_nil,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Fe.Sonatina.EvmOp.memFree,
    Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hr, hrb]

/-! ## Section 6: `DynStringRel` representation invariant & ABI tail layout -/

/-- Link 2 class of `core::abi::DynString = { ptr: *u8, len: usize, encoded_size: u256 }`. -/
def dynStringClass : Class :=
  .agg (.cons .memWord (.cons (.word 256 false) (.cons (.word 256 false) .nil)))

/-- Canonical ABI tail bytes of a `DynString` with payload `payload`:
    `[len_word (32B)] ++ payload ++ [zero padding to 32B boundary]`. -/
def dynStringTailBytes (payload : ByteArray) : ByteArray :=
  Fe.Sem.natBytes payload.size 32 ++ payload ++ ByteArray.zeroes (roundUpWords payload.size - payload.size)

theorem dynStringTailBytes_size (payload : ByteArray) :
    (dynStringTailBytes payload).size = 32 + roundUpWords payload.size := by
  unfold dynStringTailBytes
  rw [byteArray_append_size, byteArray_append_size, natBytes_size]
  have hge := roundUpWords_ge payload.size
  have hz : (ByteArray.zeroes (roundUpWords payload.size - payload.size)).size =
      roundUpWords payload.size - payload.size := by
    unfold ByteArray.zeroes; exact Array.size_replicate
  omega

/-- Single-root Solidity ABI return bytes of a `DynString`:
    `[offset = 32 (32B)] ++ dynStringTailBytes payload`. -/
def dynStringReturnBytes (payload : ByteArray) : ByteArray :=
  Fe.Sem.natBytes 32 32 ++ dynStringTailBytes payload

theorem dynStringReturnBytes_size (payload : ByteArray) :
    (dynStringReturnBytes payload).size = 64 + roundUpWords payload.size := by
  unfold dynStringReturnBytes
  rw [byteArray_append_size, natBytes_size, dynStringTailBytes_size]
  omega

/-- Representation invariant for a `core::abi::DynString` carrying `payload : ByteArray`:
    - `ValRel G s dynStringClass x (some hv)` relates `{ptr, len, encoded_size}`,
    - the heap entry `e ∈ G.heap` has `off + encSize ≤ e.len` with `encSize = 32 + roundUpWords payload.size < 2^256`,
    - every byte in `[off, off + encSize)` is `Written G e.block`,
    - and spec memory at `[e.addr + off, e.addr + off + encSize)` holds `dynStringTailBytes payload`. -/
def DynStringRel (G : W) (s : InterpState) (w : World) (x : Value) (hv : Fe.Sonatina.H.Val)
    (payload : ByteArray) : Prop :=
  ValRel G s dynStringClass x (some hv) ∧
  ∃ e ∈ G.heap, ∃ off : Nat,
    let encSize := 32 + roundUpWords payload.size
    hv = .agg [.ptr e.block off, .int 256 payload.size, .int 256 encSize] ∧
    off + encSize ≤ e.len ∧
    encSize < 2 ^ 256 ∧
    (∀ i < encSize, Written G e.block (off + i)) ∧
    w.memory.readWithPadding (e.addr + off) encSize = dynStringTailBytes payload

/-- `DynStringRel` is preserved under ghost-world/cell extension and memory writes outside its buffer. -/
theorem DynStringRel.mono {G G' : W} {s s' : InterpState} {w w' : World}
    {x : Value} {hv : Fe.Sonatina.H.Val} {payload : ByteArray}
    (h : DynStringRel G s w x hv payload)
    (hW : G ≤ G') (hk : CellsKeep s.cells.size s s' G G')
    (hmem : ∀ e ∈ G.heap, ∀ off,
      w'.memory.readWithPadding (e.addr + off) (32 + roundUpWords payload.size) =
      w.memory.readWithPadding (e.addr + off) (32 + roundUpWords payload.size)) :
    DynStringRel G' s' w' x hv payload := by
  obtain ⟨hvr, e, he, off, hhv, hfit, hlt, hwr, hbytes⟩ := h
  refine ⟨ValRel.mono hW hk dynStringClass hvr, e, hW.2.1 e he, off, hhv, hfit, hlt, ?_, ?_⟩
  · intro i hi
    obtain ⟨lo, hi', hmemW, hlo, hhi⟩ := hwr i hi
    exact ⟨lo, hi', hW.2.2.1 _ hmemW, hlo, hhi⟩
  · rw [hmem e he off, hbytes]

/-- Word 0 of a `DynStringRel` buffer under `StRel` is `payload.size`. -/
theorem DynStringRel.lengthWord {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {x : Value} {hv : Fe.Sonatina.H.Val} {payload : ByteArray}
    (hrel : StRel G s w st)
    (h : DynStringRel G s w x hv payload) :
    ∃ e ∈ G.heap, ∃ off : Nat,
      hv = .agg [.ptr e.block off, .int 256 payload.size, .int 256 (32 + roundUpWords payload.size)] ∧
      Fe.Sem.bytesNat (w.memory.readWithPadding (e.addr + off) 32) = payload.size := by
  obtain ⟨_, e, he, off, hhv, hfit, hlt, _, hbytes⟩ := h
  obtain ⟨_, hmem_hi⟩ := hrel.heap.inMem e he
  have hge := roundUpWords_ge payload.size
  have hlen_lt : payload.size < 2 ^ 256 := by omega
  have hmem_fit_full : e.addr + off + (32 + roundUpWords payload.size) ≤ w.memory.size := by omega
  have hmem_fit_32 : e.addr + off + 32 ≤ w.memory.size := by omega
  refine ⟨e, he, off, hhv, ?_⟩
  have h32 : w.memory.readWithPadding (e.addr + off) 32 = Fe.Sem.natBytes payload.size 32 := by
    apply ByteArray.ext; apply Array.ext
    · change (w.memory.readWithPadding (e.addr + off) 32).size = (Fe.Sem.natBytes payload.size 32).size
      rw [readWithPadding_size_of_le w.memory (e.addr + off) 32 hmem_fit_32, natBytes_size]
    · intro i h1 h2
      have hi32 : i < 32 := by
        have : (Fe.Sem.natBytes payload.size 32).size = 32 := natBytes_size payload.size 32
        change i < (Fe.Sem.natBytes payload.size 32).size at h2; omega
      rw [ba_getElem_eq_get! (w.memory.readWithPadding (e.addr + off) 32) i h1,
        ba_getElem_eq_get! (Fe.Sem.natBytes payload.size 32) i h2,
        readWithPadding_get!_of_le w.memory (e.addr + off) 32 i hmem_fit_32 hi32]
      have hg_full := readWithPadding_get!_of_le w.memory (e.addr + off) (32 + roundUpWords payload.size) i
        hmem_fit_full (by omega)
      rw [← hg_full, hbytes]
      unfold dynStringTailBytes
      have hltA : i < (Fe.Sem.natBytes payload.size 32 ++ payload).size := by
        rw [byteArray_append_size, natBytes_size]; omega
      rw [byteArray_append_get!_lt _ _ hltA,
        byteArray_append_get!_lt _ _ (by rw [natBytes_size]; exact hi32)]
  rw [h32, Fe.Sem.bytesNat_natBytes, Nat.mod_eq_of_lt (by simpa [Fe.Sem.wordMod] using hlen_lt)]

/-! ## Section 7: Solidity/Fe short (`< 32B`) vs long (`>= 32B`) storage layout lemmas -/

/-- Bit-mask of the leading `n` bytes of a 256-bit word (`weth9::sol_string::leading_bytes`). -/
def solStringLeadingBytes (word n : Nat) : Nat :=
  if n < 32 then
    word &&& (2 ^ 256 - 1 - ((2 ^ 256 - 1) >>> (n * 8)))
  else
    word

/-- Decode stored byte length from slot 0 (`weth9::sol_string::stored_len`), returning `none` on
    invalid Solidity storage encoding (`PANIC_STORAGE_ENCODING = 0x22`). -/
def solStringStoredLen (slot0 : Nat) : Option Nat :=
  let isLong := (slot0 &&& 1) == 1
  let len := if isLong then slot0 / 2 else (slot0 &&& 255) / 2
  if isLong == (len < 32) then none else some len

/-- Short (`< 32B`) slot 0 encoding: payload word OR `(len * 2)`. -/
def solStringShortSlot0 (payloadWord len : Nat) : Nat :=
  payloadWord ||| (len * 2)

/-- Long (`>= 32B`) slot 0 encoding: `len * 2 + 1`. -/
def solStringLongSlot0 (len : Nat) : Nat :=
  len * 2 + 1

private theorem or_eq_add_of_and_zero {a b : Nat} (h : a &&& b = 0) : a ||| b = a + b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit ba a ih =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit bb b _ =>
      have h0 : (Nat.bit ba a &&& Nat.bit bb b) = Nat.bit (ba && bb) (a &&& b) := Nat.bitwise_bit ..
      rw [h0] at h
      have hlo : (ba && bb) = false := by
        have := congrArg (· % 2) h
        cases ba <;> cases bb <;> simp [Nat.bit] at this ⊢
      have hhi : a &&& b = 0 := by
        have := congrArg (· / 2) h
        cases ba <;> cases bb <;> simp [Nat.bit] at this ⊢ <;> omega
      have hor : (Nat.bit ba a ||| Nat.bit bb b) = Nat.bit (ba || bb) (a ||| b) := Nat.bitwise_bit ..
      rw [hor, ih hhi]
      cases ba <;> cases bb <;> simp [Nat.bit] at hlo ⊢ <;> omega

private theorem leadingMask_eq {n : Nat} (hn : n < 32) :
    2 ^ 256 - 1 - ((2 ^ 256 - 1) >>> (n * 8)) = (2 ^ (n * 8) - 1) * 2 ^ (256 - n * 8) := by
  have hpow : (2 ^ 256 - 1) >>> (n * 8) = 2 ^ (256 - n * 8) - 1 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hsplit : 2 ^ 256 = 2 ^ (n * 8) * 2 ^ (256 - n * 8) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (n * 8) := Nat.pow_pos (by omega)
    have hpos2 : 0 < 2 ^ (256 - n * 8) := Nat.pow_pos (by omega)
    have h1 : 2 ^ 256 - 1 = 2 ^ (n * 8) * (2 ^ (256 - n * 8) - 1) + (2 ^ (n * 8) - 1) := by
      rw [Nat.mul_sub, Nat.mul_one, ← hsplit]
      have : 2 ^ (n * 8) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [h1, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [hpow]
  have hsplit : 2 ^ 256 = 2 ^ (n * 8) * 2 ^ (256 - n * 8) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.sub_mul, Nat.one_mul, ← hsplit]
  have hle : 2 ^ (256 - n * 8) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos2 : 0 < 2 ^ (256 - n * 8) := Nat.pow_pos (by omega)
  omega

/-- For `n < 32`, `solStringLeadingBytes w n` zeroes out the low `32 - n` bytes, i.e., equals
    `(w / 2 ^ (256 - n * 8)) * 2 ^ (256 - n * 8)` when `w < 2 ^ 256`. -/
theorem solStringLeadingBytes_short_eq {w n : Nat} (hw : w < 2 ^ 256) (hn : n < 32) :
    solStringLeadingBytes w n = (w / 2 ^ (256 - n * 8)) * 2 ^ (256 - n * 8) := by
  unfold solStringLeadingBytes
  simp only [hn, ↓reduceIte, leadingMask_eq hn]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hmul : ((w / 2 ^ (256 - n * 8)) * 2 ^ (256 - n * 8)).testBit i =
      if i < 256 - n * 8 then false else w.testBit i := by
    rw [Nat.testBit_mul_two_pow]
    by_cases hi : 256 - n * 8 ≤ i
    · have hge : ¬ (i < 256 - n * 8) := by omega
      simp only [hi, hge, ↓reduceIte, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
      congr 1; omega
    · simp only [hi, show i < 256 - n * 8 by omega, ↓reduceIte, decide_false, Bool.false_and]
  have hmask : ((2 ^ (n * 8) - 1) * 2 ^ (256 - n * 8)).testBit i =
      if 256 - n * 8 ≤ i ∧ i < 256 then true else false := by
    rw [Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hi1 : 256 - n * 8 ≤ i
    · by_cases hi2 : i < 256
      · simp [hi1, hi2, show i - (256 - n * 8) < n * 8 by omega]
      · simp [hi1, hi2, show ¬ (i - (256 - n * 8) < n * 8) by omega]
    · simp [hi1]
  rw [hmul, hmask]
  by_cases hi1 : i < 256 - n * 8
  · simp [hi1, show ¬ (256 - n * 8 ≤ i) by omega]
  · by_cases hi2 : i < 256
    · simp [hi1, hi2, show 256 - n * 8 ≤ i by omega]
    · have hwf : w.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi1, hi2, hwf]

/-- For `n < 32`, `solStringLeadingBytes w n` is a multiple of 256 (its lowest byte is 0). -/
theorem solStringLeadingBytes_low_byte_zero {w n : Nat} (hw : w < 2 ^ 256) (hn : n < 32) :
    solStringLeadingBytes w n % 256 = 0 := by
  rw [solStringLeadingBytes_short_eq hw hn]
  have hpow : 2 ^ (256 - n * 8) = 2 ^ (256 - n * 8 - 8) * 256 := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; omega
  rw [hpow, ← Nat.mul_assoc]
  exact Nat.mul_mod_left _ 256

/-- `solStringLeadingBytes` is idempotent on 256-bit words. -/
theorem solStringLeadingBytes_idempotent {w n : Nat} (hw : w < 2 ^ 256) :
    solStringLeadingBytes (solStringLeadingBytes w n) n = solStringLeadingBytes w n := by
  by_cases hn : n < 32
  · have h1 := solStringLeadingBytes_short_eq hw hn
    have hlt : solStringLeadingBytes w n < 2 ^ 256 := by
      rw [h1]
      have := Nat.div_mul_le_self w (2 ^ (256 - n * 8))
      omega
    rw [solStringLeadingBytes_short_eq hlt hn, h1]
    have hpos : 0 < 2 ^ (256 - n * 8) := Nat.pow_pos (by omega)
    rw [Nat.mul_div_cancel _ hpos]
  · simp [solStringLeadingBytes, hn]

private theorem short_disj_and {payloadWord len : Nat}
    (hlen : len < 32) (hlow : payloadWord % 256 = 0) :
    payloadWord &&& (len * 2) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 8
  · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hlow
    rw [hk, show (256 : Nat) = 2 ^ 8 by decide, Nat.mul_comm, Nat.testBit_mul_two_pow]
    simp [show ¬ (8 ≤ i) by omega]
  · have hlt : len * 2 < 2 ^ i :=
      Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (show 8 ≤ i by omega))
    rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]

/-- Short (`len < 32`) slot 0 decoding recovers `some len` whenever `payloadWord % 256 = 0`. -/
theorem solStringStoredLen_short {payloadWord len : Nat}
    (hlen : len < 32) (hlow : payloadWord % 256 = 0) :
    solStringStoredLen (solStringShortSlot0 payloadWord len) = some len := by
  have hor_add : solStringShortSlot0 payloadWord len = payloadWord + len * 2 :=
    or_eq_add_of_and_zero (short_disj_and hlen hlow)
  have hand1 : (payloadWord + len * 2) &&& 1 = 0 := by
    rw [Nat.and_one_is_mod]; omega
  have hand255 : (payloadWord + len * 2) &&& 255 = len * 2 := by
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have : 2 ^ 8 = 256 := by decide
    rw [this]; omega
  unfold solStringStoredLen
  rw [hor_add, hand1, hand255]
  simp [hlen]

/-- Short (`len < 32`) slot 0 leading-bytes extraction recovers `payloadWord` exactly. -/
theorem solStringLeadingBytes_short_roundtrip {payloadWord len : Nat}
    (hw : payloadWord < 2 ^ 256) (hlen : len < 32)
    (hcanon : solStringLeadingBytes payloadWord len = payloadWord) :
    solStringLeadingBytes (solStringShortSlot0 payloadWord len) len = payloadWord := by
  have hlow : payloadWord % 256 = 0 := by
    rw [← hcanon]; exact solStringLeadingBytes_low_byte_zero hw hlen
  have hor_add : solStringShortSlot0 payloadWord len = payloadWord + len * 2 :=
    or_eq_add_of_and_zero (short_disj_and hlen hlow)
  have hsum_lt : payloadWord + len * 2 < 2 ^ 256 := by omega
  rw [hor_add, solStringLeadingBytes_short_eq hsum_lt hlen]
  have hpow_ge : 256 ≤ 2 ^ (256 - len * 8) := by
    have : 256 = 2 ^ 8 := by decide
    rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hlt_len : len * 2 < 2 ^ (256 - len * 8) := by omega
  have hdiv : payloadWord = 2 ^ (256 - len * 8) * (payloadWord / 2 ^ (256 - len * 8)) := by
    rw [Nat.mul_comm, ← solStringLeadingBytes_short_eq hw hlen, hcanon]
  have hpos : 0 < 2 ^ (256 - len * 8) := Nat.pow_pos (by omega)
  have hdiv_add : (payloadWord + len * 2) / 2 ^ (256 - len * 8) = payloadWord / 2 ^ (256 - len * 8) := by
    conv_lhs => rw [hdiv]
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt_len, Nat.add_zero]
  rw [hdiv_add, Nat.mul_comm, ← hdiv]

/-- Long (`len >= 32`) slot 0 decoding recovers `some len`. -/
theorem solStringStoredLen_long {len : Nat} (hlen : 32 ≤ len) :
    solStringStoredLen (solStringLongSlot0 len) = some len := by
  unfold solStringStoredLen solStringLongSlot0
  have hand1 : (len * 2 + 1) &&& 1 = 1 := by
    rw [Nat.and_one_is_mod]; omega
  rw [hand1]
  have hdiv : (len * 2 + 1) / 2 = len := by omega
  simp [hdiv, show ¬ (len < 32) by omega]

end Fe.Link2
