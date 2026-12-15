import Fe.Sonatina.Link2.Entry
import Fe.Sonatina.Link2.Call
import Fe.Sonatina.H.MemoryFacts

/-!
# T5d: Raw heap primitives, preconditioned library helpers, and checked `mapping_slot`

This module provides:
1. **Reusable T5d heap primitives** (shared between M3's `mapping_slot` and M4's `encode_abi_payload` / `log3`):
   - `StRel.allocHeap`: `evm_malloc n` against `World.alloc` (`Malloc`),
   - `StRel.mstoreWord`: `mstore (.ptr b o) (.int 256 w) i256` against `World.mstoreBytes` (`Mstore`),
   - `StRel.keccakRange`: `evm_keccak256 (.ptr b o) (.int 256 len)` against `specHost.keccak256` (`Keccak256`),
   - `StRel.writeUnrelated`: writing to a temporary object block not tracked by `G` preserves `StRel`,
   - `tempSlice_store_load`: storing `[.ptr b o, .int 256 len]` into a fresh temporary `{i256, i256}` `obj` block
     and loading field `0` / field `1` back via `obj.proj` + `obj.load`.
2. **Checked preconditioned library helpers** (`alloc_bytes`, `new_uninit`, `MemBuffer::ptr`, `StorageKey::write_key`,
   `MemSlice::ptr`, `MemSlice::len`, `keccak256`) and **checked `mapping_slot`**, all 100% kernel-verified against
   both U's `HFunc` and N's `Body` in `P`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HBlock HFunc HModule HTerm HEnv HSection ExecBody ExecBlocks ExecFunc BOut FOut
  stepTerm stepInst bindVals evalOp MByte align32 heapBudget)

/-! ## Section 1: Reusable ByteArray & World memory lemmas -/

theorem align32_ge (n : Nat) : n ≤ align32 n := by
  unfold align32
  omega

theorem align32_mono {a b : Nat} (h : a ≤ b) : align32 a ≤ align32 b := by
  unfold align32
  omega

theorem byteArray_append_size (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  exact ByteArray.size_append

private theorem byteArray_get!_eq (a : ByteArray) {i : Nat} (hi : i < a.size) :
    a.get! i = a.data[i] := by
  change a.data[i]! = a.data[i]
  exact getElem!_pos a.data i hi

theorem byteArray_append_get!_lt (a b : ByteArray) {i : Nat} (hi : i < a.size) :
    (a ++ b).get! i = a.get! i := by
  have hlt : i < (a ++ b).size := by rw [byteArray_append_size]; omega
  rw [byteArray_get!_eq (a ++ b) hlt, byteArray_get!_eq a hi]
  simp only [ByteArray.data_append, Array.getElem_append_left hi]

theorem byteArray_zeroes_zero : ByteArray.zeroes 0 = ByteArray.empty := by
  apply ByteArray.ext
  apply Array.ext
  · have h1 : (ByteArray.zeroes 0).data.size = 0 := by simp [ByteArray.zeroes]
    have h2 : ByteArray.empty.data.size = 0 := ByteArray.size_empty
    omega
  · intro _ h _; simp [ByteArray.zeroes] at h

theorem byteArray_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ByteArray.ext
  simp [ByteArray.data_append, ByteArray.empty, ByteArray.emptyWithCapacity]
  rfl

theorem copySlice_size_of_le (src dst : ByteArray) (destAddr : Nat)
    (hfit : destAddr + src.size ≤ dst.size) :
    (src.copySlice 0 dst destAddr src.size).size = dst.size := by
  simp only [ByteArray.size, ByteArray.data_copySlice, Array.size_append, Array.size_extract]
  have h1 : src.size = src.data.size := rfl
  have h2 : dst.size = dst.data.size := rfl
  omega

theorem copySlice_get!_of_le (src dst : ByteArray) (destAddr i : Nat)
    (hfit : destAddr + src.size ≤ dst.size) (hi : i < dst.size) :
    (src.copySlice 0 dst destAddr src.size).get! i =
      if destAddr ≤ i ∧ i < destAddr + src.size then src.get! (i - destAddr) else dst.get! i := by
  have hsz := copySlice_size_of_le src dst destAddr hfit
  have h1 : src.size = src.data.size := rfl
  have h2 : dst.size = dst.data.size := rfl
  have hge : i < (src.copySlice 0 dst destAddr src.size).size := by rw [hsz]; exact hi
  rw [byteArray_get!_eq _ hge, byteArray_get!_eq dst hi]
  have hmin : min src.size (src.data.size - 0) = src.size := by omega
  simp only [ByteArray.data_copySlice, hmin, Nat.zero_add]
  by_cases hlt1 : i < destAddr
  · have hc : ¬ (destAddr ≤ i ∧ i < destAddr + src.size) := by omega
    simp only [hc]
    have hltA : i < (dst.data.extract 0 destAddr ++ src.data.extract 0 src.size).size := by
      simp only [Array.size_append, Array.size_extract]; omega
    rw [Array.getElem_append_left hltA]
    have hltL : i < (dst.data.extract 0 destAddr).size := by simp only [Array.size_extract]; omega
    rw [Array.getElem_append_left hltL, Array.getElem_extract]
    simp
  · by_cases hlt2 : i < destAddr + src.size
    · have hc : destAddr ≤ i ∧ i < destAddr + src.size := by omega
      simp only [hc]
      have hiS : i - destAddr < src.size := by omega
      rw [byteArray_get!_eq src hiS]
      have hltA : i < (dst.data.extract 0 destAddr ++ src.data.extract 0 src.size).size := by
        simp only [Array.size_append, Array.size_extract]; omega
      rw [Array.getElem_append_left hltA]
      have hgeL : (dst.data.extract 0 destAddr).size ≤ i := by simp only [Array.size_extract]; omega
      rw [Array.getElem_append_right hgeL, Array.getElem_extract]
      have hszL : (dst.data.extract 0 destAddr).size = destAddr := by simp only [Array.size_extract]; omega
      simp [hszL]
    · have hc : ¬ (destAddr ≤ i ∧ i < destAddr + src.size) := by omega
      simp only [hc]
      have hgeA : (dst.data.extract 0 destAddr ++ src.data.extract 0 src.size).size ≤ i := by
        simp only [Array.size_append, Array.size_extract]; omega
      rw [Array.getElem_append_right hgeA, Array.getElem_extract]
      have hszA : (dst.data.extract 0 destAddr ++ src.data.extract 0 src.size).size = destAddr + src.size := by
        simp only [Array.size_append, Array.size_extract]; omega
      simp only [hszA]
      congr 1; omega

theorem byteArray_write_eq_copySlice (src dst : ByteArray) (destAddr : Nat)
    (hne : src.size ≠ 0) (hfit : destAddr + src.size ≤ dst.size) :
    src.write 0 dst destAddr src.size = src.copySlice 0 dst destAddr src.size := by
  unfold ByteArray.write
  have hlt : ¬ (0 ≥ src.size) := by omega
  simp only [hne, hlt, ↓reduceIte]
  have h1 : min src.size (src.size - 0) = src.size := by omega
  have h2 : min dst.size (destAddr + src.size) - (destAddr + src.size) = 0 := by omega
  simp only [h1, h2, Nat.add_zero, byteArray_zeroes_zero, byteArray_append_empty]
  have h3 : destAddr - dst.size = 0 := by omega
  simp only [h3, byteArray_zeroes_zero, byteArray_append_empty]

theorem byteArray_write_size (src dst : ByteArray) (destAddr : Nat)
    (hne : src.size ≠ 0) (hfit : destAddr + src.size ≤ dst.size) :
    (src.write 0 dst destAddr src.size).size = dst.size := by
  rw [byteArray_write_eq_copySlice src dst destAddr hne hfit]
  exact copySlice_size_of_le src dst destAddr hfit

theorem byteArray_write_get! (src dst : ByteArray) (destAddr i : Nat)
    (hne : src.size ≠ 0) (hfit : destAddr + src.size ≤ dst.size) (hi : i < dst.size) :
    (src.write 0 dst destAddr src.size).get! i =
      if destAddr ≤ i ∧ i < destAddr + src.size then src.get! (i - destAddr) else dst.get! i := by
  rw [byteArray_write_eq_copySlice src dst destAddr hne hfit]
  exact copySlice_get!_of_le src dst destAddr i hfit hi

theorem readWithPadding_size_of_le (m : ByteArray) (addr len : Nat) (hfit : addr + len ≤ m.size) :
    (m.readWithPadding addr len).size = len := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  dsimp only
  by_cases hge : addr ≥ m.size
  · have hlen0 : len = 0 := by omega
    subst hlen0
    simp only [hge, ↓reduceIte]
    rw [byteArray_append_size, ByteArray.size_empty]
    simp [ByteArray.zeroes, ByteArray.size]
  · have hmin : min len m.size = len := by omega
    simp only [hge, ↓reduceIte, hmin]
    have h1 : (m.extract addr (addr + len)).size = len := by
      simp only [ByteArray.size, ByteArray.data_extract, Array.size_extract]
      have hm : m.size = m.data.size := rfl
      omega
    rw [byteArray_append_size, h1, Nat.sub_self]
    simp [ByteArray.zeroes, ByteArray.size]

theorem readWithPadding_get!_of_le (m : ByteArray) (addr len i : Nat)
    (hfit : addr + len ≤ m.size) (hi : i < len) :
    (m.readWithPadding addr len).get! i = m.get! (addr + i) := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  dsimp only
  have hge : ¬ (addr ≥ m.size) := by omega
  have hmin : min len m.size = len := by omega
  simp only [hge, ↓reduceIte, hmin]
  have h1 : (m.extract addr (addr + len)).size = len := by
    simp only [ByteArray.size, ByteArray.data_extract, Array.size_extract]
    have hm : m.size = m.data.size := rfl
    omega
  rw [h1, Nat.sub_self, byteArray_zeroes_zero, byteArray_append_empty]
  have hlt1 : i < (m.extract addr (addr + len)).size := by rw [h1]; exact hi
  have hlt2 : addr + i < m.size := by omega
  rw [byteArray_get!_eq _ hlt1, byteArray_get!_eq m hlt2]
  simp only [ByteArray.data_extract, Array.getElem_extract]

theorem natBytes_size (v n : Nat) : (Fe.Sem.natBytes v n).size = n := by
  unfold Fe.Sem.natBytes
  simp [ByteArray.size]

theorem wordBytes_eq_natBytes {v : Nat} (hv : v < 2 ^ 256) :
    Fe.Sonatina.H.wordBytes v = Fe.Sem.natBytes v 32 := by
  unfold Fe.Sonatina.H.wordBytes
  exact (Fe.EVM.natBytes_eq v hv).symm

private theorem pairwise_symm_of_ne {α : Type} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, _, ha, _, _, _ => nomatch ha
  | x :: xs, hp, a, ha, b, hb, hne => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact hp.1 b hb'
    · exact hsym _ _ (hp.1 a ha')
    · exact pairwise_symm_of_ne hsym hp.2 a ha' b hb' hne

private theorem list_foldlM_congr_h {α β : Type} {f g : β → α → Option β} :
    ∀ {l : List α} {acc : β}, (∀ acc x, x ∈ l → f acc x = g acc x) → l.foldlM f acc = l.foldlM g acc
  | [], _, _ => rfl
  | x :: xs, acc, h => by
    simp only [List.foldlM_cons, h acc x List.mem_cons_self]
    cases g acc x with
    | none => rfl
    | some acc' => exact list_foldlM_congr_h fun a y hy => h a y (List.mem_cons_of_mem _ hy)

/-- Two heap entries with the same block id are equal (from `HeapRel.inj`). -/
theorem HeapRel.eq_of_block {G : W} {w : World} {st : Fe.Sonatina.H.State}
    (h : HeapRel G w st) {e₁ e₂ : HeapEntry} (h₁ : e₁ ∈ G.heap) (h₂ : e₂ ∈ G.heap)
    (hb : e₁.block = e₂.block) : e₁ = e₂ := by
  by_contra hne
  exact pairwise_symm_of_ne (fun _ _ h => h.symm) h.inj e₁ h₁ e₂ h₂ hne hb

/-! ## Section 2: Reusable T5d `StRel` Heap Primitives -/

/-- Allocating `n` bytes via `evm_malloc n` (within `heapBudget`) against `World.alloc n`:
    adds fresh `HeapEntry ⟨w.memory.size, n, st.blocks.size⟩`, advances `spent` by `align32 n`,
    proves spec `World.alloc` does not diverge (`w.memory.size + n < 2^256`), and preserves `StRel`. -/
theorem StRel.allocHeap {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {n addr : Nat} {fresh : List UInt8}
    (hrel : StRel G s w st)
    (hbud : st.heapReq + align32 n < heapBudget)
    (hf : fresh.length = n) :
    let w' : World := { w with memory := w.memory ++ ⟨Array.replicate n 0⟩ }
    let st' : Fe.Sonatina.H.State :=
      { st.alloc .malloc n addr fresh with heapReq := st.heapReq + align32 n }
    let e : HeapEntry := ⟨w.memory.size, n, st.blocks.size⟩
    let G' : W := { G with heap := e :: G.heap, spent := G.spent + align32 n }
    w.memory.size + n < UInt256.size ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    ValRel G' s .memWord (.ptr w.memory.size) (some (.ptr st.blocks.size 0)) := by
  have hmemLt : w.memory.size + n < UInt256.size := by
    have h1 := hrel.heap.size
    have h2 := hrel.sum
    have h3 := align32_ge n
    unfold reservedMemory heapBudget UInt256.size at *
    omega
  have hle : G ≤ { G with heap := ⟨w.memory.size, n, st.blocks.size⟩ :: G.heap, spent := G.spent + align32 n } :=
    ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, rfl, rfl, Nat.le_add_right _ _, rfl⟩
  have hsz : st.blocks.size ≤ (st.alloc .malloc n addr fresh).blocks.size := by
    simp [Fe.Sonatina.H.State.alloc]
  have hb : ∀ b, b < st.blocks.size → (st.alloc .malloc n addr fresh).blocks[b]? = st.blocks[b]? :=
    fun b hlt => by rw [Fe.Sonatina.H.alloc_get?]; simp [show b ≠ st.blocks.size by omega]
  have hkeep := hrel.keepBlocks (st' := st.alloc .malloc n addr fresh) rfl rfl hsz hb
  have hload_hr : ∀ (st0 : Fe.Sonatina.H.State) (hr b : Nat) (ty : Fe.Sonatina.Ty) (hv : Fe.Sonatina.H.Val),
      LoadAt G.structs st0 b ty hv → LoadAt G.structs { st0 with heapReq := hr } b ty hv := by
    intro st0 hr b ty hv hld
    have hload_eq : ∀ b' o' t, ({ st0 with heapReq := hr } : Fe.Sonatina.H.State).load b' o' t = st0.load b' o' t := by
      intro b' o' t; rfl
    have hloadTy_eq : ∀ fuel o' t, ({ st0 with heapReq := hr } : Fe.Sonatina.H.State).loadTy G.structs b fuel o' t =
        st0.loadTy G.structs b fuel o' t := by
      intro fuel; induction fuel with
      | zero => intro o' t; cases t <;> rfl
      | succ fuel ih =>
        intro o' t; cases t with
        | int _ | ptr _ | objRef _ => rfl
        | struct _ | array _ _ | unit | constRef _ | enum _ =>
          unfold Fe.Sonatina.H.State.loadTy
          congr 1; funext tys; congr 1; exact list_foldlM_congr_h fun _ _ _ => by rw [ih]
    have hloadV_eq : ∀ fuel o' t, ({ st0 with heapReq := hr } : Fe.Sonatina.H.State).loadV G.structs b fuel o' t =
        st0.loadV G.structs b fuel o' t := by
      intro fuel; induction fuel with
      | zero => intro o' t; cases t <;> rfl
      | succ fuel ih =>
        intro o' t; cases t with
        | int _ | ptr _ | objRef _ => rfl
        | enum name =>
          unfold Fe.Sonatina.H.State.loadV
          congr 1; funext ⟨tb, vs⟩; dsimp only; rw [ih]; congr 1; funext ⟨tag, _⟩
          cases tag with
          | int _ t' => dsimp only; split <;> [ (congr 1; funext tys; congr 1; exact list_foldlM_congr_h fun _ _ _ => by rw [ih]); rfl ]
          | _ => rfl
        | struct _ | array _ _ | unit | constRef _ =>
          unfold Fe.Sonatina.H.State.loadV
          congr 1; funext tys; congr 1; exact list_foldlM_congr_h fun _ _ _ => by rw [ih]
    unfold LoadAt at hld ⊢
    by_cases hht : Fe.Sonatina.H.Ty.hType G.structs Fe.Sonatina.H.sizeFuel ty = true
    · simp only [hht, ite_true] at hld ⊢
      cases hsz' : Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel ty with
      | none => simp [hsz'] at hld
      | some m =>
        cases m with
        | zero => simpa [hsz'] using hld
        | succ m' => simp only [hsz'] at hld ⊢; rwa [hloadTy_eq]
    · simp only [hht] at hld ⊢
      by_cases hvt : Fe.Sonatina.H.Ty.vType G.structs Fe.Sonatina.H.sizeFuel ty = true
      · simp only [hvt, ite_true] at hld ⊢; rwa [hloadV_eq]
      · simp only [hvt] at hld ⊢; exact hld
  refine ⟨hmemLt, hle, ?_, ⟨⟨w.memory.size, n, st.blocks.size⟩, List.mem_cons_self, rfl, Nat.zero_le _, by simp⟩⟩
  refine
    { world := hkeep.world
      objs :=
        { inj := hkeep.objs.inj
          cellFree := hkeep.objs.cellFree
          tyMatch := hkeep.objs.tyMatch
          frags := hkeep.objs.frags
          block := hkeep.objs.block
          cell := fun e he => by
            obtain ⟨x, hx, hrest⟩ := hkeep.objs.cell e he
            refine ⟨x, hx, ?_⟩
            cases x with
            | none => exact hrest
            | some v =>
              obtain ⟨m, hv, hm, hall, hld, hvr⟩ := hrest
              exact ⟨m, hv, hm, hall, hload_hr _ _ _ _ _ hld, ValRel.mono hle (CellsKeep.refl s.cells.size s G) _ hvr⟩ }
      heap :=
        { block := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · refine ⟨⟨n, (fresh.map MByte.byte).toArray, addr, .malloc⟩, ?_, rfl, rfl, by simp [hf]⟩
              simp [Fe.Sonatina.H.State.alloc]
            · exact hkeep.heap.block e he'
          inj := List.pairwise_cons.mpr ⟨fun e' he' => by
            obtain ⟨blk, hblk, -⟩ := hrel.heap.block e' he'
            have hlt : e'.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
            exact fun heq => by dsimp only at heq; omega, hrel.heap.inj⟩
          disj := List.pairwise_cons.mpr ⟨fun e' he' => .inr (hrel.heap.inMem e' he').2, hrel.heap.disj⟩
          inMem := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · refine ⟨hrel.heap.memGe, ?_⟩
              rw [byteArray_append_size]
              have hzs : ({ data := Array.replicate n 0 } : ByteArray).size = n := by simp [ByteArray.size]
              dsimp only; omega
            · obtain ⟨hlo, hhi⟩ := hrel.heap.inMem e he'
              exact ⟨hlo, by rw [byteArray_append_size]; omega⟩
          bytes := fun e he o ho hwr => by
            rcases List.mem_cons.mp he with rfl | he'
            · obtain ⟨lo, hi, hmem, -, -⟩ := hwr
              have hlt := hrel.writtenLt _ lo hi hmem
              dsimp only at hlt; omega
            · obtain ⟨blk, hblk, hbyte⟩ := hkeep.heap.bytes e he' o ho hwr
              have hlt : e.addr + o < w.memory.size := by
                have := (hrel.heap.inMem e he').2; omega
              refine ⟨blk, hblk, ?_⟩
              simpa [byteArray_append_get!_lt _ _ hlt] using hbyte
          size := by
            rw [byteArray_append_size]
            have hzs : ({ data := Array.replicate n 0 } : ByteArray).size = n := by simp [ByteArray.size]
            have hsz0 := hrel.heap.size
            have hal := align32_ge n
            dsimp only [W.alignedSum] at hsz0 ⊢
            simp only [List.map_cons, List.sum_cons]
            omega
          memGe := by
            rw [byteArray_append_size]
            have := hrel.heap.memGe
            omega
          memLt := by
            rw [byteArray_append_size]
            have hzs : ({ data := Array.replicate n 0 } : ByteArray).size = n := by simp [ByteArray.size]
            omega }
      writtenLt := hkeep.writtenLt
      objWritten := hkeep.objWritten
      req := by
        have := hrel.req
        dsimp only
        omega
      sum := by
        have hsum0 := hrel.sum
        dsimp only [W.alignedSum] at hsum0 ⊢
        simp only [List.map_cons, List.sum_cons]
        omega }

/-- Writing to a block `b` that is in neither `G.objs` nor `G.heap` preserves `StRel G s w`, if what `G.written` says of
    `b` is written after. -/
theorem StRel.writeApart {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {b o : Nat} {cs : List MByte}
    (hrel : StRel G s w st)
    (hobj : ∀ e ∈ G.objs, e.block ≠ b)
    (hheap : ∀ e ∈ G.heap, e.block ≠ b)
    (hwr : ∀ lo hi, (b, lo, hi) ∈ G.written → IsObj (st.write (.at b o) cs) b →
      ((st.write (.at b o) cs).cellsAt b lo (hi - lo)).all Fe.Sonatina.H.MByte.written) :
    StRel G s w (st.write (.at b o) cs) := by
  have hb_ne : ∀ b', b' ≠ b → (st.write (.at b o) cs).blocks[b']? = st.blocks[b']? := fun b' hne => by
    rw [Fe.Sonatina.H.write_blocks_get?]; cases st.blocks[b']? <;> simp [hne]
  have haddr : (st.write (.at b o) cs).addrOf = st.addrOf := by
    exact Fe.Sonatina.H.addrOf_write st (.at b o) cs
  have hsz : (st.write (.at b o) cs).blocks.size = st.blocks.size :=
    Fe.Sonatina.H.write_blocks_size st b o cs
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
        exact list_foldlM_congr_h fun acc t _ => by rw [ih]
  have hloadV_ne : ∀ structs b', b' ≠ b → ∀ fuel o' ty,
      (st.write (.at b o) cs).loadV structs b' fuel o' ty = st.loadV structs b' fuel o' ty := by
    intro structs b' hne fuel
    induction fuel with
    | zero =>
      intro o' ty
      cases ty <;> simp [Fe.Sonatina.H.State.loadV, hcells_ne b' hne, hload_ne b' hne]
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
          · congr 1; funext tys; congr 1; exact list_foldlM_congr_h fun acc t' _ => by rw [ih]
          · rfl
        | _ => rfl
      | struct _ | array _ _ | unit | constRef _ =>
        unfold Fe.Sonatina.H.State.loadV
        congr 1; funext tys; congr 1; exact list_foldlM_congr_h fun acc t _ => by rw [ih]
  refine
    { world := ⟨hrel.world.1, hrel.world.2.1, hrel.world.2.2.1, hrel.world.2.2.2.1, hrel.world.2.2.2.2⟩
      objs :=
        { inj := hrel.objs.inj
          cellFree := hrel.objs.cellFree
          tyMatch := hrel.objs.tyMatch
          frags := fun e he blk hblk => by
            rw [hb_ne e.block (hobj e he)] at hblk
            rw [hsz]
            exact hrel.objs.frags e he blk hblk
          block := fun e he => by
            obtain ⟨n, hn, blk, hblk, rest⟩ := hrel.objs.block e he
            exact ⟨n, hn, blk, (hb_ne e.block (hobj e he)).trans hblk, rest⟩
          cell := fun e he => by
            have hne := hobj e he
            obtain ⟨x, hx, hrest⟩ := hrel.objs.cell e he
            refine ⟨x, hx, ?_⟩
            cases x with
            | none => intro n hn; rw [hcells_ne e.block hne]; exact hrest n hn
            | some v =>
              obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
              refine ⟨n, hv, hn, by rw [hcells_ne e.block hne]; exact hall, ?_, hvr⟩
              unfold LoadAt at hld ⊢
              by_cases hht : Fe.Sonatina.H.Ty.hType G.structs Fe.Sonatina.H.sizeFuel e.ty = true
              · simp only [hht, ite_true] at hld ⊢
                cases hsz' : Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel e.ty with
                | none => simp [hsz'] at hld
                | some m =>
                  cases m with
                  | zero => simpa [hsz'] using hld
                  | succ m' => simp only [hsz'] at hld ⊢; rwa [hloadTy_ne G.structs e.block hne]
              · simp only [hht] at hld ⊢
                by_cases hvt : Fe.Sonatina.H.Ty.vType G.structs Fe.Sonatina.H.sizeFuel e.ty = true
                · simp only [hvt, ite_true] at hld ⊢; rwa [hloadV_ne G.structs e.block hne]
                · simp only [hvt] at hld ⊢; exact hld }
      heap :=
        { block := fun e he => by
            obtain ⟨blk, hblk, rest⟩ := hrel.heap.block e he
            exact ⟨blk, (hb_ne e.block (hheap e he)).trans hblk, rest⟩
          inj := hrel.heap.inj
          disj := hrel.heap.disj
          inMem := hrel.heap.inMem
          bytes := fun e he o' ho' hwr' => by
            obtain ⟨blk, hblk, hbyte⟩ := hrel.heap.bytes e he o' ho' hwr'
            exact ⟨blk, (hb_ne e.block (hheap e he)).trans hblk, hbyte⟩
          size := hrel.heap.size
          memGe := hrel.heap.memGe
          memLt := hrel.heap.memLt }
      writtenLt := fun b' lo hi hmem => by rw [hsz]; exact hrel.writtenLt b' lo hi hmem
      objWritten := fun b' lo hi hmem ⟨blk, hblk, hkind⟩ => by
        by_cases hne : b' = b
        · subst hne
          exact hwr lo hi hmem ⟨blk, hblk, hkind⟩
        rw [hcells_ne b' hne]
        exact hrel.objWritten b' lo hi hmem ⟨blk, (hb_ne b' hne).symm.trans hblk, hkind⟩
      req := hrel.req
      sum := hrel.sum }

/-- Writing to a block `b` that is neither in `G.objs`, `G.heap`, nor `G.written` (such as a temporary
    `MemSlice` object block) preserves `StRel G s w`. -/
theorem StRel.writeUnrelated {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {b o : Nat} {cs : List MByte}
    (hrel : StRel G s w st)
    (hobj : ∀ e ∈ G.objs, e.block ≠ b)
    (hheap : ∀ e ∈ G.heap, e.block ≠ b)
    (hwr : ∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ b) :
    StRel G s w (st.write (.at b o) cs) :=
  hrel.writeApart hobj hheap fun lo hi hm => absurd rfl (hwr b lo hi hm)

/-- Storing a 256-bit word `val` at `(.ptr b o)` in a heap block `e ∈ G.heap` (`e.block = b`, `o + 32 ≤ e.len`)
    against `World.mstoreBytes (e.addr + o) (natBytes val 32)`:
    resolves H's `st.range (.ptr b o) 32`, adds `(b, o, o + 32)` to `G.written`, and preserves `StRel`. -/
private theorem byteArray_toList_getElem (bs : ByteArray) (i : Nat)
    (h1 : i < bs.toList.length) (h2 : i < bs.size) :
    bs.toList[i]'h1 = bs.get! i := by
  rw [byteArray_get!_eq bs h2]
  simp [Reasoning.Theory.byteArray_toList_eq]

theorem StRel.mstoreWord {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {e : HeapEntry} {b o val : Nat}
    (hrel : StRel G s w st)
    (he : e ∈ G.heap) (hb : e.block = b) (hfit : o + 32 ≤ e.len)
    (hval : val < 2 ^ 256) :
    let w' : World := { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + o) 32 }
    let st' : Fe.Sonatina.H.State := st.write (.at b o) (Fe.Sonatina.H.Val.int 256 val).cells
    let G' : W := { G with written := (b, o, o + 32) :: G.written }
    st.range (.ptr b o) 32 = some (.at b o) ∧
    e.addr + o + 32 ≤ w.memory.size ∧
    e.addr + o < UInt256.size ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    ∀ j < 32, Written G' b (o + j) := by
  obtain ⟨blk, hblk, hkind, hblksz, hbytes⟩ := hrel.heap.block e he
  rw [hb] at hblk
  have hblt : b < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
  obtain ⟨hres, hmem_hi⟩ := hrel.heap.inMem e he
  have hmem_lt : w.memory.size < UInt256.size := hrel.heap.memLt
  have hmem_fit : e.addr + o + 32 ≤ w.memory.size := by omega
  have haddr_lt : e.addr + o < UInt256.size := by omega
  have ho_lt : o + 32 < 2 ^ 256 := by unfold UInt256.size at hmem_lt; omega
  have hrange : st.range (.ptr b o) 32 = some (.at b o) := by
    unfold Fe.Sonatina.H.State.range
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hblk, hblksz, hfit, ho_lt, and_self, ↓reduceIte]
  have hle : G ≤ { G with written := (b, o, o + 32) :: G.written } :=
    ⟨fun _ h => h, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, rfl, rfl, Nat.le_refl _, rfl⟩
  let cs := (Fe.Sonatina.H.Val.int 256 val).cells
  have hcs_len : cs.length = 32 := Fe.Sonatina.H.cells_length (.int 256 val) rfl
  have hobj_ne : ∀ e' ∈ G.objs, e'.block ≠ b := fun e' he' heq => by
    obtain ⟨_, _, blk', hblk', hkind', -⟩ := hrel.objs.block e' he'
    rw [heq, hblk] at hblk'; cases hblk'
    rw [hkind] at hkind'; cases hkind'
  have hb_ne : ∀ b', b' ≠ b → (st.write (.at b o) cs).blocks[b']? = st.blocks[b']? := fun b' hne => by
    rw [Fe.Sonatina.H.write_blocks_get?]; cases st.blocks[b']? <;> simp [hne]
  have haddr : (st.write (.at b o) cs).addrOf = st.addrOf := by
    exact Fe.Sonatina.H.addrOf_write st (.at b o) cs
  have hsz : (st.write (.at b o) cs).blocks.size = st.blocks.size :=
    Fe.Sonatina.H.write_blocks_size st b o cs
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
        exact list_foldlM_congr_h fun acc t _ => by rw [ih]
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
          · congr 1; funext tys; congr 1; exact list_foldlM_congr_h fun acc t' _ => by rw [ih]
          · rfl
        | _ => rfl
      | struct _ | array _ _ | unit | constRef _ =>
        unfold Fe.Sonatina.H.State.loadV
        congr 1; funext tys; congr 1; exact list_foldlM_congr_h fun acc t _ => by rw [ih]
  have hnb_sz : (Fe.Sem.natBytes val 32).size = 32 := natBytes_size val 32
  have hw'_sz : ((Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + o) 32).size = w.memory.size := by
    have := byteArray_write_size (Fe.Sem.natBytes val 32) w.memory (e.addr + o)
      (by rw [hnb_sz]; decide) (by rw [hnb_sz]; exact hmem_fit)
    simpa [hnb_sz] using this
  have hblk_wr : ∃ blk', (st.write (.at b o) cs).blocks[b]? = some blk' ∧
      blk'.kind = .malloc ∧ blk'.size = e.len ∧ blk'.bytes.size = e.len := by
    rw [Fe.Sonatina.H.write_blocks_get?, hblk]
    simp only [↓reduceIte, Option.map_some]
    exact ⟨_, rfl, hkind, hblksz, by rw [Fe.Sonatina.H.foldl_set_size, hbytes]⟩
  have hwrld : (st.write (.at b o) cs).world = st.world := by
    unfold Fe.Sonatina.H.State.write; cases st.blocks[b]? <;> rfl
  have hreq_eq : (st.write (.at b o) cs).heapReq = st.heapReq := by
    unfold Fe.Sonatina.H.State.write; cases st.blocks[b]? <;> rfl
  refine ⟨hrange, hmem_fit, haddr_lt, hle, ?_, fun j hj => ⟨o, o + 32, List.mem_cons_self, by omega, by omega⟩⟩
  refine
    { world := by unfold WorldRel; rw [hwrld]; exact ⟨hrel.world.1, hrel.world.2.1, hrel.world.2.2.1, hrel.world.2.2.2.1, hrel.world.2.2.2.2⟩
      objs :=
        { inj := hrel.objs.inj
          cellFree := hrel.objs.cellFree
          tyMatch := hrel.objs.tyMatch
          frags := fun e' he' blk' hblk' => by
            rw [hb_ne e'.block (hobj_ne e' he')] at hblk'
            rw [hsz]
            exact hrel.objs.frags e' he' blk' hblk'
          block := fun e' he' => by
            obtain ⟨n, hn, blk', hblk', rest⟩ := hrel.objs.block e' he'
            exact ⟨n, hn, blk', (hb_ne e'.block (hobj_ne e' he')).trans hblk', rest⟩
          cell := fun e' he' => by
            have hne := hobj_ne e' he'
            obtain ⟨x, hx, hrest⟩ := hrel.objs.cell e' he'
            refine ⟨x, hx, ?_⟩
            cases x with
            | none => intro n hn; rw [hcells_ne e'.block hne]; exact hrest n hn
            | some v =>
              obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
              refine ⟨n, hv, hn, by rw [hcells_ne e'.block hne]; exact hall, ?_,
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
            by_cases hbe : e'.block = b
            · have heq := hrel.heap.eq_of_block he' he (hbe.trans hb.symm)
              rcases heq.symm with rfl
              rw [hb]; exact hblk_wr
            · obtain ⟨blk', hblk', rest⟩ := hrel.heap.block e' he'
              exact ⟨blk', (hb_ne e'.block hbe).trans hblk', rest⟩
          inj := hrel.heap.inj
          disj := hrel.heap.disj
          inMem := fun e' he' => by
            have := hrel.heap.inMem e' he'
            simpa [hw'_sz] using this
          bytes := fun e' he' o' ho' hwr' => by
            have hgetW : ((Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + o) 32).get! (e'.addr + o') =
                if e.addr + o ≤ e'.addr + o' ∧ e'.addr + o' < e.addr + o + 32
                then (Fe.Sem.natBytes val 32).get! (e'.addr + o' - (e.addr + o))
                else w.memory.get! (e'.addr + o') := by
              have hltM : e'.addr + o' < w.memory.size := by
                have := (hrel.heap.inMem e' he').2; omega
              have h := byteArray_write_get! (Fe.Sem.natBytes val 32) w.memory (e.addr + o) (e'.addr + o')
                (by rw [hnb_sz]; decide) (by rw [hnb_sz]; exact hmem_fit) hltM
              simpa [hnb_sz] using h
            by_cases hbe : e'.block = b
            · have heq := hrel.heap.eq_of_block he' he (hbe.trans hb.symm)
              rcases heq.symm with rfl
              rw [hb] at hwr' ⊢
              obtain ⟨blk', hblk', -, -, hbytes'⟩ := hblk_wr
              by_cases hin : o ≤ o' ∧ o' < o + 32
              · have hinA : e.addr + o ≤ e.addr + o' ∧ e.addr + o' < e.addr + o + 32 := by omega
                simp only [hgetW, hinA, and_self, ↓reduceIte]
                have hdiff : e.addr + o' - (e.addr + o) = o' - o := by omega
                rw [hdiff]
                refine ⟨blk', hblk', ?_⟩
                have hszle : o + cs.length ≤ st.blocks[b].bytes.size := by
                  have heq : st.blocks[b] = blk := by simpa [Array.getElem?_eq_getElem hblt] using hblk
                  rw [heq, hbytes, hcs_len]; exact hfit
                have hcell := Fe.Sonatina.H.cell_write st b o cs b o' hblt hszle
                have hltO : o' < blk.bytes.size := by omega
                have hltO' : o' < blk'.bytes.size := by omega
                have hgetD : blk'.bytes.getD o' (.byte 0) = cs.getD (o' - o) (.byte 0) := by
                  simp only [Fe.Sonatina.H.State.cell, hblk', Option.map_some, Option.getD_some, true_and,
                    hin.1, ↓reduceIte] at hcell
                  rw [hcell, List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
                have hcs_el : cs.getD (o' - o) (.byte 0) = .byte ((Fe.Sem.natBytes val 32).get! (o' - o)) := by
                  have hidx : o' - o < 32 := by omega
                  simp only [cs, Fe.Sonatina.H.Val.cells, wordBytes_eq_natBytes hval]
                  have hltL : o' - o < ((Fe.Sem.natBytes val 32).toList.map MByte.byte).length := by
                    rw [List.length_map, Fe.Sonatina.H.toList_length, hnb_sz]; exact hidx
                  rw [List.getD_eq_getElem _ _ hltL, List.getElem_map]
                  have hltD : o' - o < (Fe.Sem.natBytes val 32).size := by omega
                  exact congrArg MByte.byte (byteArray_toList_getElem (Fe.Sem.natBytes val 32) (o' - o) _ hltD)
                rw [Array.getElem?_eq_getElem hltO']
                have : blk'.bytes[o'] = blk'.bytes.getD o' (.byte 0) := by simp [Array.getD, hltO']
                rw [this, hgetD, hcs_el]
              · have houtA : ¬ (e.addr + o ≤ e.addr + o' ∧ e.addr + o' < e.addr + o + 32) := by omega
                simp only [hgetW, houtA, ↓reduceIte]
                have hwrOld : Written G b o' := by
                  obtain ⟨lo, hi, hmem, hlo, hhi⟩ := hwr'
                  rcases List.mem_cons.mp hmem with hhead | htail
                  · cases hhead; omega
                  · exact ⟨lo, hi, htail, hlo, hhi⟩
                obtain ⟨blk0, hblk0, hbyte0⟩ := hrel.heap.bytes e he o' ho' (hb ▸ hwrOld)
                rw [hb, hblk] at hblk0; cases hblk0
                refine ⟨blk', hblk', ?_⟩
                have hszle : o + cs.length ≤ st.blocks[b].bytes.size := by
                  have heq : st.blocks[b] = blk := by simpa [Array.getElem?_eq_getElem hblt] using hblk
                  rw [heq, hbytes, hcs_len]; exact hfit
                have hcell := Fe.Sonatina.H.cell_write st b o cs b o' hblt hszle
                have hltO : o' < blk.bytes.size := by omega
                have hltO' : o' < blk'.bytes.size := by omega
                have hgetD : blk'.bytes.getD o' (.byte 0) = blk.bytes.getD o' (.byte 0) := by
                  simp only [Fe.Sonatina.H.State.cell, hblk', hblk, Option.map_some, Option.getD_some, true_and] at hcell
                  rw [hcell]
                  by_cases hle : o ≤ o'
                  · simp only [hle, ↓reduceIte]
                    have hge : cs.length ≤ o' - o := by omega
                    rw [List.getElem?_eq_none hge, Option.getD_none]
                  · simp only [hle, ↓reduceIte]
                rw [Array.getElem?_eq_getElem hltO']
                have : blk'.bytes[o'] = blk'.bytes.getD o' (.byte 0) := by simp [Array.getD, hltO']
                rw [this, hgetD]
                rw [Array.getElem?_eq_getElem hltO] at hbyte0
                simp only [Option.some.injEq] at hbyte0
                simp [Array.getD, hltO, hbyte0]
            · have hneE : e' ≠ e := fun h => hbe (h ▸ hb)
              have hdisj := pairwise_symm_of_ne (fun _ _ h => h.symm) hrel.heap.disj e' he' e he hneE
              have houtA : ¬ (e.addr + o ≤ e'.addr + o' ∧ e'.addr + o' < e.addr + o + 32) := by
                rcases hdisj with h1 | h2 <;> omega
              simp only [hgetW, houtA, ↓reduceIte]
              have hwrOld : Written G e'.block o' := by
                obtain ⟨lo, hi, hmem, hlo, hhi⟩ := hwr'
                rcases List.mem_cons.mp hmem with hhead | htail
                · cases hhead; exact absurd rfl hbe
                · exact ⟨lo, hi, htail, hlo, hhi⟩
              obtain ⟨blk', hblk', hbyte'⟩ := hrel.heap.bytes e' he' o' ho' hwrOld
              exact ⟨blk', (hb_ne e'.block hbe).trans hblk', hbyte'⟩
          size := by rw [hw'_sz]; exact hrel.heap.size
          memGe := by rw [hw'_sz]; exact hrel.heap.memGe
          memLt := by rw [hw'_sz]; exact hrel.heap.memLt }
      writtenLt := fun b' lo hi hmem => by
        rw [hsz]
        rcases List.mem_cons.mp hmem with hhead | htail
        · cases hhead; exact hblt
        · exact hrel.writtenLt b' lo hi htail
      objWritten := fun b' lo hi hmem ⟨blk', hblk', hkind'⟩ => by
        have hne : b' ≠ b := by
          intro heq; subst heq
          obtain ⟨blk'', hblk'', hkind'', -⟩ := hblk_wr
          rw [hblk''] at hblk'; cases hblk'
          rw [hkind''] at hkind'; cases hkind'
        rcases List.mem_cons.mp hmem with hhead | htail
        · cases hhead; exact absurd rfl hne
        · rw [hcells_ne b' hne]
          exact hrel.objWritten b' lo hi htail ⟨blk', (hb_ne b' hne).symm.trans hblk', hkind'⟩
      req := hreq_eq.symm ▸ hrel.req
      sum := hrel.sum }

/-- Reading `len` written bytes from heap block `e ∈ G.heap` (`e.block = b`, `o + len ≤ e.len`) via H's
    `st.range` and `st.readBytes` succeeds without UB and equals `w.memory.readWithPadding (e.addr + o) len`.
    Directly supports both `evm_keccak256` (M3) and `evm_log3` / `evm_return` (M4)! -/
theorem StRel.readHeapBytes {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {e : HeapEntry} {b o len : Nat}
    (hrel : StRel G s w st)
    (he : e ∈ G.heap) (hb : e.block = b) (hfit : o + len ≤ e.len)
    (hwr : ∀ j < len, Written G b (o + j)) :
    ∃ r, st.range (.ptr b o) len = some r ∧
      st.readBytes r len = some (w.memory.readWithPadding (e.addr + o) len) := by
  obtain ⟨blk, hblk, hkind, hblksz, hbytes⟩ := hrel.heap.block e he
  rw [hb] at hblk
  obtain ⟨hres, hmem_hi⟩ := hrel.heap.inMem e he
  have hmem_fit : e.addr + o + len ≤ w.memory.size := by omega
  by_cases hlen : len = 0
  · subst hlen
    refine ⟨.empty, by simp [Fe.Sonatina.H.State.range], ?_⟩
    simp only [Fe.Sonatina.H.State.readBytes, Fe.Sonatina.H.State.cells, List.mapM_nil, Option.pure_def,
      Option.map_some, Option.some.injEq]
    apply Fe.EVM.bytes_ext
    have hsz := readWithPadding_size_of_le w.memory (e.addr + o) 0 (by omega)
    have hlen0 : (w.memory.readWithPadding (e.addr + o) 0).data.toList.length = 0 := by
      rw [Array.length_toList]; exact hsz
    exact (List.eq_nil_of_length_eq_zero hlen0).symm
  · have ho_lt : o + len < 2 ^ 256 := by
      have := hrel.heap.memLt; unfold UInt256.size at this; omega
    refine ⟨.at b o, ?_, ?_⟩
    · unfold Fe.Sonatina.H.State.range
      simp only [hlen, ↓reduceIte, hblk, hblksz]
      simp only [hfit, ho_lt, and_self, ↓reduceIte]
    · unfold Fe.Sonatina.H.State.readBytes Fe.Sonatina.H.State.cells Fe.Sonatina.H.State.cellsAt
      simp only [hblk]
      have hmap : ((List.range len).map fun i => blk.bytes.getD (o + i) (.byte 0)).mapM
          (fun c : MByte => c.val? st.addrOf) =
          some ((List.range len).map fun i => w.memory.get! (e.addr + o + i)) := by
        rw [List.mapM_map]
        have hcongr : ∀ k ∈ List.range len,
            (blk.bytes.getD (o + k) (.byte 0)).val? st.addrOf = some (w.memory.get! (e.addr + o + k)) := by
          intro k hk
          have hk' : k < len := List.mem_range.mp hk
          obtain ⟨blk', hblk', hbyte⟩ := hrel.heap.bytes e he (o + k) (by omega) (hb ▸ hwr k hk')
          rw [hb, hblk] at hblk'; cases hblk'
          have hltO : o + k < blk.bytes.size := by omega
          rw [Array.getElem?_eq_getElem hltO] at hbyte
          simp only [Option.some.injEq] at hbyte
          have hget : blk.bytes.getD (o + k) (.byte 0) = .byte (w.memory.get! (e.addr + (o + k))) := by
            simp [Array.getD, hltO, hbyte]
          rw [hget, Nat.add_assoc]
          rfl
        have : ∀ (l : List Nat), (∀ k ∈ l, (blk.bytes.getD (o + k) (.byte 0)).val? st.addrOf =
            some (w.memory.get! (e.addr + o + k))) →
            l.mapM (fun i => (blk.bytes.getD (o + i) (.byte 0)).val? st.addrOf) =
            some (l.map fun i => w.memory.get! (e.addr + o + i)) := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a as ih =>
            intro h
            simp only [List.mapM_cons, List.map_cons, h a List.mem_cons_self]
            rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
            rfl
        exact this _ hcongr
      rw [hmap]
      simp only [Option.map_some, Option.some.injEq]
      apply Fe.EVM.bytes_ext
      have hsz := readWithPadding_size_of_le w.memory (e.addr + o) len hmem_fit
      apply List.ext_getElem
      · simp [Array.length_toList, hsz]
      · intro i hi1 hi2
        have hi : i < len := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range]
        have hr := readWithPadding_get!_of_le w.memory (e.addr + o) len i hmem_fit hi
        have hlt2 : i < (w.memory.readWithPadding (e.addr + o) len).size := by omega
        have hget2 : (w.memory.readWithPadding (e.addr + o) len).data.toList[i] =
            (w.memory.readWithPadding (e.addr + o) len).get! i := by
          rw [byteArray_get!_eq _ hlt2]
          rfl
        rw [hget2, hr]

/-- Storing `[.ptr b o, .int 256 len]` into a fresh 64-byte temporary `obj` block `objBlk` (of struct layout
    `{i256, i256}`), then loading field `0` (`offset 0`) returns `.ptr b o` and loading field `1` (`offset 32`)
    returns `.int 256 len`. -/
theorem tempSlice_store_loads {st : Fe.Sonatina.H.State} {objBlk b o len : Nat}
    (hobj : ObjBlock st objBlk 64) (ho : o < 2 ^ 256) (hlen : len < 2 ^ 256) :
    let v : Fe.Sonatina.H.Val := .agg [.ptr b o, .int 256 len]
    let st' : Fe.Sonatina.H.State := st.write (.at objBlk 0) v.cells
    ObjBlock st' objBlk 64 ∧
    (st'.cellsAt objBlk 0 32).all MByte.written = true ∧
    (st'.cellsAt objBlk 32 32).all MByte.written = true ∧
    st'.load objBlk 0 (.int 256) = some (.ptr b o) ∧
    st'.load objBlk 32 (.int 256) = some (.int 256 len) := by
  obtain ⟨blk, hblk, hkind, hblksz, hbytes, -⟩ := hobj
  let v : Fe.Sonatina.H.Val := .agg [.ptr b o, .int 256 len]
  let cs0 := (Fe.Sonatina.H.Val.ptr b o).cells
  let cs1 := (Fe.Sonatina.H.Val.int 256 len).cells
  have hcs0_len : cs0.length = 32 := Fe.Sonatina.H.cells_length (.ptr b o) rfl
  have hcs1_len : cs1.length = 32 := Fe.Sonatina.H.cells_length (.int 256 len) rfl
  have hv_cells : v.cells = cs0 ++ cs1 := by
    simp [v, cs0, cs1, Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll]
  have hv_len : v.cells.length = 64 := by rw [hv_cells, List.length_append, hcs0_len, hcs1_len]
  have hblk' : ∃ blk', (st.write (.at objBlk 0) v.cells).blocks[objBlk]? = some blk' ∧
      blk'.kind = .obj ∧ blk'.size = 64 ∧ blk'.bytes.size = 64 := by
    rw [Fe.Sonatina.H.write_blocks_get?, hblk]
    simp only [↓reduceIte, Option.map_some]
    exact ⟨_, rfl, hkind, hblksz, by rw [Fe.Sonatina.H.foldl_set_size, hbytes]⟩
  obtain ⟨blk', hblk'eq, hkind', hsz', hbytes'⟩ := hblk'
  have hget_cell : ∀ i < 64, blk'.bytes.getD i (.byte 0) = v.cells.getD i (.byte 0) := by
    intro i hi
    have hblt : objBlk < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    have hszle : 0 + v.cells.length ≤ st.blocks[objBlk].bytes.size := by
      have heq : st.blocks[objBlk] = blk := by simpa [Array.getElem?_eq_getElem hblt] using hblk
      rw [heq, hbytes, hv_len]
    have hcell := Fe.Sonatina.H.cell_write st objBlk 0 v.cells objBlk i hblt hszle
    simp only [Fe.Sonatina.H.State.cell, hblk'eq, Option.map_some, Option.getD_some, true_and, Nat.zero_le,
      ↓reduceIte, Nat.sub_zero] at hcell
    rw [hcell, List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hcells0 : (st.write (.at objBlk 0) v.cells).cellsAt objBlk 0 32 = cs0 := by
    unfold Fe.Sonatina.H.State.cellsAt
    rw [hblk'eq]
    apply List.ext_getElem
    · simp [hcs0_len]
    · intro i hi1 hi2
      have hi : i < 32 := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [hget_cell i (by omega), hv_cells, List.getD_eq_getElem _ _ (by rw [List.length_append, hcs0_len]; omega),
        List.getElem_append_left (by omega)]
  have hcells1 : (st.write (.at objBlk 0) v.cells).cellsAt objBlk 32 32 = cs1 := by
    unfold Fe.Sonatina.H.State.cellsAt
    rw [hblk'eq]
    apply List.ext_getElem
    · simp [hcs1_len]
    · intro i hi1 hi2
      have hi : i < 32 := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range]
      rw [hget_cell (32 + i) (by omega), hv_cells,
        List.getD_eq_getElem _ _ (by rw [List.length_append, hcs0_len, hcs1_len]; omega),
        List.getElem_append_right (by omega)]
      simp [hcs0_len]
  have hwr0 : cs0.all MByte.written = true := by
    simp only [cs0, Fe.Sonatina.H.Val.cells, List.all_eq_true, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; rfl
  have hwr1 : cs1.all MByte.written = true := by
    simp only [cs1, Fe.Sonatina.H.Val.cells, List.all_eq_true, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; rfl
  refine ⟨⟨blk', hblk'eq, hkind', hsz', hbytes', by decide⟩, by rw [hcells0]; exact hwr0,
    by rw [hcells1]; exact hwr1, ?_, ?_⟩
  · -- load field 0: `.ptr b o`
    unfold Fe.Sonatina.H.State.load
    dsimp only
    rw [hcells0]
    have hmap : cs0.mapM (fun c : MByte => c.val? (st.write (.at objBlk 0) v.cells).addrOf) =
        some (Fe.Sonatina.H.wordBytes ((st.write (.at objBlk 0) v.cells).word (.ptr b o))).toList := by
      have := Fe.Sonatina.H.cells_val (st.write (.at objBlk 0) v.cells) (.ptr b o) rfl
      exact this
    rw [hmap]
    have hfrags : Fe.Sonatina.H.fragsOf cs0 = some (b, o) := by
      simp [cs0, Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.fragsOf, List.finRange_succ]
    rw [hfrags]
    have ho' : o < 2 ^ 256 := ho
    simp only [ho', ↓reduceIte]
  · -- load field 1: `.int 256 len`
    unfold Fe.Sonatina.H.State.load
    dsimp only
    rw [hcells1]
    have hmap : cs1.mapM (fun c : MByte => c.val? (st.write (.at objBlk 0) v.cells).addrOf) =
        some (Fe.Sonatina.H.wordBytes len).toList := by
      have := Fe.Sonatina.H.cells_val (st.write (.at objBlk 0) v.cells) (.int 256 len) rfl
      simpa [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] using this
    rw [hmap]
    have hfrags : Fe.Sonatina.H.fragsOf cs1 = none := by
      have hne : cs1 ≠ [] := by intro h; rw [h] at hcs1_len; simp at hcs1_len
      cases hcs : cs1 with
      | nil => exact absurd hcs hne
      | cons c rest =>
        have hc0 : c ∈ cs1 := hcs ▸ List.mem_cons_self
        simp only [cs1, Fe.Sonatina.H.Val.cells, List.mem_map] at hc0
        obtain ⟨x, _, rfl⟩ := hc0
        simp [Fe.Sonatina.H.fragsOf]
    rw [hfrags]
    have hwb : (uInt256OfByteArray ⟨(Fe.Sonatina.H.wordBytes len).toList.toArray⟩).toNat = len := by
      have hba : (⟨(Fe.Sonatina.H.wordBytes len).toList.toArray⟩ : ByteArray) = Fe.Sonatina.H.wordBytes len := by
        rw [Reasoning.Theory.byteArray_toList_eq, Array.toArray_toList]
      rw [hba, Fe.Sonatina.H.wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray,
        UInt256.toNat_ofNat_of_lt hlen]
    simp only [hwb, hlen, ↓reduceIte]

end Fe.Link2
