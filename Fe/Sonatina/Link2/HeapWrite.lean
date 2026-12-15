import Fe.Sonatina.Link2.Heap
import Fe.Sonatina.Link2.HeapFacts

/-!
# Raw memory against H's heap blocks: a write of any length

`StRel.writeHeap` is `StRel.mstoreWord` (`Link2/Heap.lean`) for any bytes.  `HFacts.access` reads off the facts what the-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HEnv HSection stepInst bindVals evalOp MByte align32 heapBudget)

private theorem bytes_get!_eq (a : ByteArray) {i : Nat} (hi : i < a.size) : a.get! i = a.data[i] := by
  change a.data[i]! = a.data[i]
  exact getElem!_pos a.data i hi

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

private theorem byteArray_toList_getElem (bs : ByteArray) (i : Nat)
    (h1 : i < bs.toList.length) (h2 : i < bs.size) :
    bs.toList[i]'h1 = bs.get! i := by
  rw [bytes_get!_eq bs h2]
  simp [Reasoning.Theory.byteArray_toList_eq]

/-- Writing `bs` at offset `o` of a heap block and at its spec address: the bytes become written ones. -/
theorem StRel.writeHeap {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {e : HeapEntry} {b o : Nat} {bs : ByteArray}
    (hrel : StRel G s w st)
    (he : e ∈ G.heap) (hb : e.block = b) (hfit : o + bs.size ≤ e.len)
    (hpos : bs.size ≠ 0) :
    let w' : World := { w with memory := bs.write 0 w.memory (e.addr + o) bs.size }
    let st' : Fe.Sonatina.H.State := st.write (.at b o) (bs.toList.map MByte.byte)
    let G' : W := { G with written := (b, o, o + bs.size) :: G.written }
    st.range (.ptr b o) bs.size = some (.at b o) ∧
    e.addr + o + bs.size ≤ w.memory.size ∧
    e.addr + o < UInt256.size ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    ∀ j < bs.size, Written G' b (o + j) := by
  obtain ⟨blk, hblk, hkind, hblksz, hbytes⟩ := hrel.heap.block e he
  rw [hb] at hblk
  have hblt : b < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
  obtain ⟨hres, hmem_hi⟩ := hrel.heap.inMem e he
  have hmem_lt : w.memory.size < UInt256.size := hrel.heap.memLt
  have hmem_fit : e.addr + o + bs.size ≤ w.memory.size := by omega
  have haddr_lt : e.addr + o < UInt256.size := by omega
  have ho_lt : o + bs.size < 2 ^ 256 := by unfold UInt256.size at hmem_lt; omega
  have hrange : st.range (.ptr b o) bs.size = some (.at b o) := by
    unfold Fe.Sonatina.H.State.range
    simp only [hpos, ↓reduceIte, hblk, hblksz, hfit, ho_lt, and_self, ↓reduceIte]
  have hle : G ≤ { G with written := (b, o, o + bs.size) :: G.written } :=
    ⟨fun _ h => h, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, rfl, rfl, Nat.le_refl _, rfl⟩
  let cs := (bs.toList.map MByte.byte)
  have hcs_len : cs.length = bs.size := by rw [List.length_map, Fe.Sonatina.H.toList_length]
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
  have hw'_sz : (bs.write 0 w.memory (e.addr + o) bs.size).size = w.memory.size := by
    have := byteArray_write_size bs w.memory (e.addr + o)
      hpos hmem_fit
    simpa using this
  have hblk_wr : ∃ blk', (st.write (.at b o) cs).blocks[b]? = some blk' ∧
      blk'.kind = .malloc ∧ blk'.size = e.len ∧ blk'.bytes.size = e.len := by
    rw [Fe.Sonatina.H.write_blocks_get?, hblk]
    simp only [↓reduceIte, Option.map_some]
    exact ⟨_, rfl, hkind, hblksz, by rw [Fe.Sonatina.H.foldl_set_size, hbytes]⟩
  have hwrld : (st.write (.at b o) cs).world = st.world := by
    unfold Fe.Sonatina.H.State.write; cases st.blocks[b]? <;> rfl
  have hreq_eq : (st.write (.at b o) cs).heapReq = st.heapReq := by
    unfold Fe.Sonatina.H.State.write; cases st.blocks[b]? <;> rfl
  refine ⟨hrange, hmem_fit, haddr_lt, hle, ?_, fun j hj => ⟨o, o + bs.size, List.mem_cons_self, by omega, by omega⟩⟩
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
            have hgetW : (bs.write 0 w.memory (e.addr + o) bs.size).get! (e'.addr + o') =
                if e.addr + o ≤ e'.addr + o' ∧ e'.addr + o' < e.addr + o + bs.size
                then bs.get! (e'.addr + o' - (e.addr + o))
                else w.memory.get! (e'.addr + o') := by
              have hltM : e'.addr + o' < w.memory.size := by
                have := (hrel.heap.inMem e' he').2; omega
              have h := byteArray_write_get! bs w.memory (e.addr + o) (e'.addr + o')
                hpos hmem_fit hltM
              simpa using h
            by_cases hbe : e'.block = b
            · have heq := hrel.heap.eq_of_block he' he (hbe.trans hb.symm)
              rcases heq.symm with rfl
              rw [hb] at hwr' ⊢
              obtain ⟨blk', hblk', -, -, hbytes'⟩ := hblk_wr
              by_cases hin : o ≤ o' ∧ o' < o + bs.size
              · have hinA : e.addr + o ≤ e.addr + o' ∧ e.addr + o' < e.addr + o + bs.size := by omega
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
                have hcs_el : cs.getD (o' - o) (.byte 0) = .byte (bs.get! (o' - o)) := by
                  have hidx : o' - o < bs.size := by omega
                  simp only [cs]
                  have hltL : o' - o < (bs.toList.map MByte.byte).length := by
                    rw [List.length_map, Fe.Sonatina.H.toList_length]; exact hidx
                  rw [List.getD_eq_getElem _ _ hltL, List.getElem_map]
                  have hltD : o' - o < bs.size := by omega
                  exact congrArg MByte.byte (byteArray_toList_getElem bs (o' - o) _ hltD)
                rw [Array.getElem?_eq_getElem hltO']
                have : blk'.bytes[o'] = blk'.bytes.getD o' (.byte 0) := by simp [Array.getD, hltO']
                rw [this, hgetD, hcs_el]
              · have houtA : ¬ (e.addr + o ≤ e.addr + o' ∧ e.addr + o' < e.addr + o + bs.size) := by omega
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
              have houtA : ¬ (e.addr + o ≤ e'.addr + o' ∧ e'.addr + o' < e.addr + o + bs.size) := by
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
theorem write_empty (bs m : ByteArray) (addr : Nat) (h : bs.size = 0) : bs.write 0 m addr bs.size = m := by
  simp [ByteArray.write, h]

/-- `w` with `bs` written at `addr`, as the host writes memory. -/
def memPut (w : World) (addr : Nat) (bs : ByteArray) : World :=
  { w with memory := bs.write 0 w.memory (UInt256.ofNat addr).toNat bs.size }

/-- The `n` bytes at `p` lie in a heap block, the first of them at the spec address `addr`; `n = 0` needs nothing. -/
def Access (G : W) (p : Fe.Sonatina.H.Val) (addr n : Nat) : Prop :=
  n = 0 ∨ ∃ e ∈ G.heap, ∃ o, p = .ptr e.block o ∧ addr = e.addr + o ∧ o + n ≤ e.len

theorem Access.lt {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {p : Fe.Sonatina.H.Val}
    {addr n : Nat} (h : Access G p addr n) (hrel : StRel G s w st) (hn : n ≠ 0) : addr < UInt256.size := by
  rcases h with h | ⟨e, he, o, -, rfl, hfit⟩
  · exact absurd h hn
  · have := (hrel.heap.inMem e he).2
    have := hrel.heap.memLt
    omega

/-- A write of `bs` at `p` and at the spec address, which may be empty. -/
theorem StRel.writeRange {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {p : Fe.Sonatina.H.Val}
    {addr : Nat} {bs : ByteArray} (hrel : StRel G s w st) (hacc : Access G p addr bs.size) :
    ∃ r G', st.range p bs.size = some r ∧ G ≤ G' ∧ G'.objs = G.objs ∧ G'.spent = G.spent ∧
      StRel G' s (memPut w addr bs) (st.writeBytes r bs) ∧
      (bs.size = 0 → st.writeBytes r bs = st) ∧
      ∀ b o, p = .ptr b o → bs.size ≠ 0 → r = .at b o ∧ ∀ i, o ≤ i → i < o + bs.size → Written G' b i := by
  by_cases h0 : bs.size = 0
  · refine ⟨.empty, G, by simp [Fe.Sonatina.H.State.range, h0], W.le_refl G, rfl, rfl, ?_, fun _ => rfl,
      fun _ _ _ h => absurd h0 h⟩
    rw [memPut, write_empty _ _ _ h0]
    exact hrel
  · have hlt := hacc.lt hrel h0
    rcases hacc with h | ⟨e, he, o, rfl, rfl, hfit⟩
    · exact absurd h h0
    · obtain ⟨hr, -, -, hG, hrel', hw⟩ := hrel.writeHeap he rfl hfit h0
      refine ⟨_, _, hr, hG, rfl, rfl, ?_, fun h => absurd h h0, fun b o' hp _ => ?_⟩
      · rw [memPut, UInt256.toNat_ofNat_of_lt hlt]
        exact hrel'
      · cases hp
        refine ⟨rfl, fun i h1 h2 => ?_⟩
        have := hw (i - o) (by omega)
        rwa [Nat.add_sub_cancel' h1] at this

/-- A read of `n` written bytes at `p` and at the spec address, which may be empty. -/
theorem StRel.readRange {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {p : Fe.Sonatina.H.Val}
    {addr n : Nat} (hrel : StRel G s w st) (hacc : Access G p addr n)
    (hw : ∀ b o, p = .ptr b o → ∀ j < n, Written G b (o + j)) :
    ∃ r, st.range p n = some r ∧ st.readBytes r n = some (w.memory.readWithPadding addr n) := by
  rcases hacc with rfl | ⟨e, he, o, rfl, rfl, hfit⟩
  · refine ⟨.empty, by simp [Fe.Sonatina.H.State.range], ?_⟩
    have hz : (w.memory.readWithPadding addr 0).size = 0 := by
      unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
      dsimp only
      have hzs : ∀ k : Nat, (ByteArray.zeroes k).size = k := fun k => by simp [ByteArray.zeroes, ByteArray.size]
      split
      · rw [ByteArray.size_append, hzs]; rfl
      · have h1 : (w.memory.extract addr (addr + min 0 w.memory.size)).size = 0 := by
          rw [ByteArray.size_extract]; omega
        rw [ByteArray.size_append, hzs, h1]
    have h0 : w.memory.readWithPadding addr 0 = ⟨#[]⟩ := by
      apply ByteArray.ext
      exact Array.eq_empty_of_size_eq_zero hz
    rw [h0]
    simp [Fe.Sonatina.H.State.readBytes, Fe.Sonatina.H.State.cells]
  · exact hrel.readHeapBytes he rfl hfit fun j hj => hw _ _ rfl j hj

/-- The cells of `n` written bytes at `p` are the spec's bytes there, plain ones. -/
theorem StRel.readCells {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {p : Fe.Sonatina.H.Val}
    {addr n : Nat} (hrel : StRel G s w st) (hacc : Access G p addr n)
    (hw : ∀ b o, p = .ptr b o → ∀ j < n, Written G b (o + j)) {r : Fe.Sonatina.H.Range}
    (hr : st.range p n = some r) : st.cells r n = (w.memory.readWithPadding addr n).toList.map .byte := by
  have hsz := Fe.Sonatina.H.readWithPadding_size w.memory addr n
  by_cases h0 : n = 0
  · subst h0
    simp only [Fe.Sonatina.H.State.range, ite_true, Option.some.injEq] at hr
    subst hr
    have : (w.memory.readWithPadding addr 0).toList = [] :=
      List.eq_nil_of_length_eq_zero (by rw [Fe.Sonatina.H.toList_length, hsz])
    simp [Fe.Sonatina.H.State.cells, this]
  rcases hacc with h | ⟨e, he, o, rfl, rfl, hfit⟩
  · exact absurd h h0
  · obtain ⟨blk, hblk, -, -, hbytes⟩ := hrel.heap.block e he
    have hm := (hrel.heap.inMem e he).2
    simp only [Fe.Sonatina.H.State.range, h0, ite_false, hblk, Option.ite_none_right_eq_some, Option.some.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    simp only [Fe.Sonatina.H.State.cells, Fe.Sonatina.H.State.cellsAt, hblk]
    apply List.ext_getElem
    · simp [Fe.Sonatina.H.toList_length, hsz]
    · intro j h1 h2
      have hj : j < n := by simpa using h1
      obtain ⟨blk', hblk', hb⟩ := hrel.heap.bytes e he (o + j) (by omega) (hw _ _ rfl j hj)
      rw [hblk] at hblk'
      cases hblk'
      have hlt := (Array.getElem?_eq_some_iff.mp hb).1
      simp only [List.getElem_map, List.getElem_range]
      rw [byteArray_toList_getElem _ _ _ (by omega), readWithPadding_get!_of_le _ _ _ _ (by omega) hj, Nat.add_assoc]
      rw [Array.getD_eq_getD_getElem?, hb]
      rfl

end Fe.Link2
