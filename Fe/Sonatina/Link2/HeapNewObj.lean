import Fe.Sonatina.Link2.HeapObjWrite

/-!
# A cell put in an object

`addObj` adds an object to the ghost world: a cell and the block that holds it.  `StRel.addObj` is for an empty cell and
a block just made, `StRel.addFlat` for a full one and a block just written.  The object is put there as an array of
words, a layout every module gives the same size.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (MByte)

section AddObj

variable {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {cid blk : Nat} {cs : Fields}

/-- The entry of a flat object in the ghost world. -/
def flatEntry (cid blk : Nat) (cs : Fields) : ObjEntry := ⟨cid, blk, .agg cs, .array (.int 256) cs.len⟩

/-- `G` with an object more. -/
def addObj (G : W) (cid blk : Nat) (cs : Fields) : W := { G with objs := flatEntry cid blk cs :: G.objs }

theorem le_addObj : G ≤ addObj G cid blk cs :=
  ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h, rfl, rfl, Nat.le_refl _, rfl⟩

/-- A related value stays related in a ghost world that holds the objects and the heap of the first, and keeps and
    freezes the full cells the first does. -/
theorem ValRel.grow {G G' : W} {s : InterpState} (ho : G.objs ⊆ G'.objs) (hh : G.heap ⊆ G'.heap)
    (hwr : G.written ⊆ G'.written) (hst : G'.structs = G.structs)
    (hkeep : ∀ id x, s.cells[id]? = some (some x) → (id ∈ G.frozen ∨ ¬ ∃ e ∈ G.objs, e.cell = id) →
      id ∈ G'.frozen ∨ ¬ ∃ e ∈ G'.objs, e.cell = id)
    (hfr : ∀ id x, s.cells[id]? = some (some x) → id ∉ G.frozen → id ∉ G'.frozen) (c : Class) :
    ∀ {x : Value} {h : Option Fe.Sonatina.H.Val}, ValRel G s c x h → ValRel G' s c x h := by
  intro x h
  refine Class.rec
    (motive_1 := fun c => ∀ (x : Value) (h : Option Fe.Sonatina.H.Val), ValRel G s c x h →
      ValRel G' s c x h)
    (motive_2 := fun cs' => ∀ (xs : List Value) (hs : List Fe.Sonatina.H.Val), FieldsRel G s cs' xs hs →
      FieldsRel G' s cs' xs hs)
    (motive_3 := fun vs => ∀ (tag : Nat) (xs : List Value) (hs : List Fe.Sonatina.H.Val), VariantsRel G s vs tag xs hs →
      VariantsRel G' s vs tag xs hs)
    ?word ?erased ?erasedCap ?stateRef ?agg ?snap ?str ?zeroRef ?laneRef ?statePtr ?obj ?memWord ?dynString ?enum ?nil ?cons ?vnil ?vcons c x h
  case enum =>
    intro vs ih x h hr
    cases h with
    | none => cases x with | ref r => cases r <;> exact hr | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | variant tag xs => cases v with
        | agg hs =>
          obtain ⟨tb, hfs, hhs, hvr⟩ := hr
          exact ⟨tb, hfs, hhs, ih tag xs.toList hfs hvr⟩
        | _ => exact hr
      | _ => cases v <;> exact hr
  case vnil => intro _ _ _ hr; exact hr
  case vcons =>
    intro fs vs ih₁ ih₂ tag xs hs hr
    cases tag with
    | zero => exact ih₁ xs hs hr
    | succ k => exact ih₂ k xs hs hr
  case agg =>
    intro cs ih x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | agg xs => cases v with
        | agg hs => exact ih _ _ hr
        | _ => exact hr
      | _ => cases v <;> exact hr
  case snap =>
    intro c ih x h hr
    cases x with
    | ref r => cases r with
      | cell id path =>
        obtain ⟨hcell, y, v, hy, hv, hr'⟩ := hr
        exact ⟨hkeep id y hy hcell, y, v, hy, hv, ih _ _ hr'⟩
      | _ => cases h with
        | none => exact hr
        | some v => cases v <;> exact hr
    | _ => cases h with
      | none => exact hr
      | some v => cases v <;> exact hr
  case obj =>
    intro c _ x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r with
        | cell id path => cases v with
          | ptr blk o =>
            obtain ⟨hnf, ⟨y, hy⟩, e, he, hc, hb, hp⟩ := hr
            exact ⟨hfr id y hy hnf, ⟨y, hy⟩, e, ho he, hc, hb, by rw [hst]; exact hp⟩
          | _ => exact hr
        | _ => cases v <;> exact hr
      | _ => cases v <;> exact hr
  case memWord =>
    intro x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ptr n => cases v with
        | ptr blk o =>
          obtain ⟨e, he, rest⟩ := hr
          exact ⟨e, hh he, rest⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case dynString =>
    intro x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | agg xs => cases v with
        | agg hs =>
          obtain ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs, hhs, he, hblk, hp, hlen, henc, hsz, hfit, hlt, hwrit⟩ := hr
          exact ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs, hhs, hh he, hblk, hp, hlen, henc, hsz, hfit, hlt,
            fun i hi => by
              obtain ⟨lo, hi', hm, hlo, hhi⟩ := hwrit i hi
              exact ⟨lo, hi', hwr hm, hlo, hhi⟩⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case nil =>
    intro xs hs hr
    cases xs <;> cases hs <;> exact hr
  case cons =>
    intro c cs ih₁ ih₂ xs hs hr
    cases xs <;> cases hs
    case cons.cons => exact ⟨ih₁ _ _ hr.1, ih₂ _ _ hr.2⟩
    all_goals exact hr
  all_goals
    intros
    rename_i x h hr
    cases h with
    | none => cases x with
      | ref r => cases r with
        | host _ _ l => cases l <;> exact hr
        | _ => exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r with
        | host _ _ l => cases l <;> cases v <;> exact hr
        | _ => cases v <;> exact hr
      | _ => cases v <;> exact hr

/-- A related value stays related when an empty cell is put in an object. -/
theorem ValRel.addObj (hc : s.cells[cid]? = some none) (c : Class) {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s c x h) : ValRel (addObj G cid blk cs) s c x h := by
  refine ValRel.grow (G := G) (G' := Fe.Link2.addObj G cid blk cs) (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
    (fun _ h => h) rfl (fun id y hy hcell => ?_) (fun _ _ _ h => h) c hr
  refine hcell.imp (fun h => h) fun hno ⟨e, he, hce⟩ => ?_
  rcases List.mem_cons.mp he with rfl | he
  · subst hce
    rw [show (flatEntry cid blk cs).cell = cid from rfl, hc] at hy
    cases hy
  · exact hno ⟨e, he, hce⟩

theorem flat_cellFree : ∀ {cs : Fields}, cs.flat = true → cs.cellFree = true
  | .nil, _ => rfl
  | .cons c cs, h => by
    simp only [Fields.flat, Bool.and_eq_true] at h
    simp only [Fields.cellFree, Bool.and_eq_true]
    refine ⟨?_, flat_cellFree h.2⟩
    rcases Class.flatField_inv h.1 with ⟨_, rfl⟩ | rfl <;> rfl

/-- The array of words a flat object is put in the ghost world as, in any module. -/
theorem flat_array (structs : List (String × List Fe.Sonatina.Ty)) (hf : cs.flat = true) :
    tyMatchesClass structs Fe.Sonatina.H.sizeFuel (.array (.int 256) cs.len) (.agg cs) = true := by
  have key : ∀ {fuel : Nat} {cs : Fields}, cs.flat = true →
      matchFields (tyMatchesClass structs fuel) (List.replicate cs.len (.int 256)) cs = true := by
    intro fuel cs
    induction cs using Fields.rec (motive_1 := fun _ => True) (motive_3 := fun _ => True) with
    | nil => intro _; rfl
    | cons c cs _ ih =>
      intro h
      simp only [Fields.flat, Bool.and_eq_true] at h
      simp only [Fields.len, List.replicate_succ, matchFields, ih h.2, Bool.and_true]
      rcases Class.flatField_inv h.1 with ⟨_, rfl⟩ | rfl
      · cases fuel <;> rfl
      · cases fuel <;> rfl
    | _ => trivial
  simp only [Fe.Sonatina.H.sizeFuel, tyMatchesClass, key hf, Bool.and_true]
  rfl

/-- The block an `obj.alloc` made holds an empty cell. -/
theorem StRel.addObj (hrel : StRel G s w st) (hc : s.cells[cid]? = some none) (hno : ∀ e ∈ G.objs, e.cell ≠ cid)
    (hf : cs.flat = true) (h0 : 0 < cs.len) {n addr : Nat} {fresh : List UInt8} (hn : n = 32 * cs.len)
    (ha : Fe.Sonatina.H.AddrOk addr n) (hfr : fresh.length = n) :
    StRel (addObj G cid st.blocks.size cs) s w (st.allocObj n addr fresh) := by
  have hsz : st.blocks.size ≤ (st.allocObj n addr fresh).blocks.size := by simp [Fe.Sonatina.H.State.allocObj]
  have hb : ∀ b, b < st.blocks.size → (st.allocObj n addr fresh).blocks[b]? = st.blocks[b]? := fun b hlt => by
    simp [Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hlt, hlt]
  have h := hrel.keepBlocks (st' := st.allocObj n addr fresh) rfl rfl hsz hb
  have hnew : (st.allocObj n addr fresh).blocks[st.blocks.size]? =
      some ⟨n, (fresh.map MByte.unw).toArray, addr, .obj⟩ := by
    simp [Fe.Sonatina.H.State.allocObj]
  have hty := flat_array G.structs hf
  obtain ⟨_, -, -, -, -, hsize⟩ := flat_ty (fuel := 63) hf h0 hty
  have hne : ∀ e ∈ G.objs, e.block ≠ st.blocks.size := fun e he => by
    obtain ⟨_, _, blk, hblk, _⟩ := hrel.objs.block e he
    exact Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp hblk).1
  refine ⟨h.world, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨h.heap.block, h.heap.inj, h.heap.disj, h.heap.inMem, h.heap.bytes,
    h.heap.size, h.heap.memGe, h.heap.memLt⟩, h.writtenLt, h.objWritten, h.req, h.sum⟩
  · exact List.pairwise_cons.mpr ⟨fun e he => ⟨(hno e he).symm, (hne e he).symm⟩, h.objs.inj⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact flat_cellFree hf
    · exact h.objs.cellFree e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hty
    · exact h.objs.tyMatch e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · intro blk hblk c hcm b' o' i hfrag
      rw [show (flatEntry cid st.blocks.size cs).block = st.blocks.size from rfl, hnew] at hblk
      cases hblk
      simp only [List.mem_toArray, List.mem_map] at hcm
      obtain ⟨_, _, rfl⟩ := hcm
      cases hfrag
    · exact h.objs.frags e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨n, by rw [hn]; exact hsize, ⟨n, _, addr, .obj⟩, hnew, rfl, rfl, by simp [hfr], ?_⟩
      exact Nat.lt_of_le_of_lt (Nat.le_add_left n addr) ha.2
    · exact h.objs.block e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨none, hc, fun n' hn' => ?_⟩
      obtain rfl : n' = n := by
        rw [hn]
        exact (Option.some.inj (hsize.symm.trans hn')).symm
      rw [List.all_eq_true]
      intro c hcm
      simp only [Fe.Sonatina.H.State.cellsAt, show (flatEntry cid st.blocks.size cs).block = st.blocks.size from rfl,
        hnew, List.mem_map, List.mem_range] at hcm
      obtain ⟨i, hi, rfl⟩ := hcm
      have hlt : 0 + i < (fresh.map MByte.unw).toArray.size := by simp [hfr, hi]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
      simp
    · obtain ⟨x, hx, hrest⟩ := h.objs.cell e he
      refine ⟨x, hx, ?_⟩
      cases x with
      | none => exact hrest
      | some v =>
        obtain ⟨n', hv, h1, h2, h3, h4⟩ := hrest
        exact ⟨n', hv, h1, h2, h3, ValRel.addObj hc _ h4⟩

/-- A block that has just been written with a flat value holds the cell of that value. -/
theorem StRel.addFlat {s' : InterpState} {b : Nat} {x : Value} {hs : List Fe.Sonatina.H.Val} (hrel : StRel G s w st)
    (hf : cs.flat = true) (h0 : 0 < cs.len) (hblk : ObjBlock st b (32 * cs.len)) (hobj : ∀ e ∈ G.objs, e.block ≠ b)
    (hc : s'.cells[cid]? = some (some x)) (hno : ∀ e ∈ G.objs, e.cell ≠ cid)
    (hkeep : ∀ id, id < s.cells.size → s'.cells[id]? = s.cells[id]?) (hv : ValRel G s (.agg cs) x (some (.agg hs))) :
    StRel (Fe.Link2.addObj G cid b cs) s' w (st.write (.at b 0) (Fe.Sonatina.H.Val.agg hs).cells) := by
  obtain ⟨mb, hmb, hkind, hsz, hbsz, hlt⟩ := hblk
  have hheap : ∀ e ∈ G.heap, e.block ≠ b := fun e he hb => by
    obtain ⟨mb', h1, h2, -⟩ := hrel.heap.block e he
    rw [hb, hmb] at h1
    cases h1
    rw [hkind] at h2
    cases h2
  have hb : b < st.blocks.size := (Array.getElem?_eq_some_iff.mp hmb).1
  have hbe : st.blocks[b] = mb := (Array.getElem?_eq_some_iff.mp hmb).2
  obtain ⟨xs, hs', rfl, he, hfr⟩ := hv.flat_inv
  simp only [Option.some.injEq, Fe.Sonatina.H.Val.agg.injEq] at he
  subst he
  obtain ⟨hl, -, hw⟩ := FieldsRel.wordVals hrel hf hfr
  have hcl := cellsAll_length hw
  have hcells : (Fe.Sonatina.H.Val.agg hs).cells = Fe.Sonatina.H.Val.cellsAll hs := by simp [Fe.Sonatina.H.Val.cells]
  rw [hcells]
  have hwin : 0 + (Fe.Sonatina.H.Val.cellsAll hs).length ≤ st.blocks[b].bytes.size := by
    rw [hbe, hbsz, hcl, hl]; omega
  have hty := flat_array G.structs hf
  obtain ⟨_, -, -, -, -, hsize⟩ := flat_ty (fuel := 63) hf h0 hty
  have hin : ∀ {o n : Nat}, o + n ≤ 32 * cs.len →
      (st.write (.at b 0) (Fe.Sonatina.H.Val.cellsAll hs)).cellsAt b o n =
        ((Fe.Sonatina.H.Val.cellsAll hs).drop o).take n := fun {o n} hon => by
    rw [cellsAt_write_in st hb _ hwin (Nat.zero_le _) (by rw [hcl, hl]; omega), Nat.sub_zero]
  have hblk' : ObjBlock (st.write (.at b 0) (Fe.Sonatina.H.Val.cellsAll hs)) b (32 * cs.len) := by
    refine ⟨_, by rw [Fe.Sonatina.H.write_blocks_get?, hmb]; rfl, ?_⟩
    simp only [if_true]
    exact ⟨hkind, hsz, by rw [Fe.Sonatina.H.foldl_set_size]; exact hbsz, hlt⟩
  have h := StRel.writeApart (o := 0) (cs := Fe.Sonatina.H.Val.cellsAll hs) hrel hobj hheap fun lo hi hm _ => by
    obtain ⟨mb', hmb', -, -, hbsz', -⟩ := hblk'
    simp only [Fe.Sonatina.H.State.cellsAt, hmb', List.all_map, List.all_eq_true, List.mem_range, Function.comp]
    intro i _
    by_cases hlt' : lo + i < 32 * cs.len
    · have hcs : mb'.bytes.getD (lo + i) (.byte 0) ∈
          (st.write (.at b 0) (Fe.Sonatina.H.Val.cellsAll hs)).cellsAt b 0 (32 * cs.len) := by
        simp only [Fe.Sonatina.H.State.cellsAt, hmb', List.mem_map, List.mem_range, Nat.zero_add]
        exact ⟨_, hlt', rfl⟩
      rw [hin (by omega)] at hcs
      obtain ⟨y, hy, hcy⟩ := mem_cellsAll (List.mem_of_mem_drop (List.mem_of_mem_take hcs))
      exact (hw y hy).written _ hcy
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      rfl
  refine ⟨h.world, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨h.heap.block, h.heap.inj, h.heap.disj, h.heap.inMem, h.heap.bytes,
    h.heap.size, h.heap.memGe, h.heap.memLt⟩, h.writtenLt, h.objWritten, h.req, h.sum⟩
  · exact List.pairwise_cons.mpr ⟨fun e he => ⟨(hno e he).symm, (hobj e he).symm⟩, h.objs.inj⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact flat_cellFree hf
    · exact h.objs.cellFree e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hty
    · exact h.objs.tyMatch e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · intro blk hblk c hcm b' o' i hfrag
      obtain ⟨mb', hmb', -, hsz', hbsz', -⟩ := hblk'
      rw [show (flatEntry cid b cs).block = b from rfl, hmb'] at hblk
      cases hblk
      rw [Fe.Sonatina.H.write_blocks_size]
      have hcs : c ∈ (st.write (.at b 0) (Fe.Sonatina.H.Val.cellsAll hs)).cellsAt b 0 (32 * cs.len) := by
        simp only [Fe.Sonatina.H.State.cellsAt, hmb', List.mem_map, List.mem_range, Nat.zero_add]
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hcm
        exact ⟨j, by omega, by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]; rfl⟩
      rw [hin (by omega)] at hcs
      obtain ⟨y, hy, hcy⟩ := mem_cellsAll (List.mem_of_mem_drop (List.mem_of_mem_take hcs))
      exact (hw y hy).frags c hcy b' o' i hfrag
    · exact h.objs.frags e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, hsize, hblk'⟩
    · exact h.objs.block e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨_, hc, 32 * cs.len, .agg hs, hsize, ?_, ?_, ?_⟩
      · rw [List.all_eq_true]
        intro c hcm
        rw [show (flatEntry cid b cs).block = b from rfl, hin (by omega)] at hcm
        obtain ⟨y, hy, hcy⟩ := mem_cellsAll (List.mem_of_mem_drop (List.mem_of_mem_take hcm))
        exact (hw y hy).written c hcy
      · refine (flat_loadAt hf h0 hty).mpr ⟨hs, rfl, hl, fun i y hy => ?_⟩
        have hi : i < hs.length := (List.getElem?_eq_some_iff.mp hy).1
        refine (hw y (List.mem_of_getElem? hy)).load ?_
        rw [show (flatEntry cid b cs).block = b from rfl, hin (by omega)]
        exact cellsAll_slice hw hy
      · exact ValRel.free (G := G) (G' := Fe.Link2.addObj G cid b cs) (fun _ h => h) (fun _ _ _ _ h => h) (.agg cs)
          (by simpa [Class.cellFree] using flat_cellFree hf) hv
    · obtain ⟨y, hy, hrest⟩ := h.objs.cell e he
      have hlt := (Array.getElem?_eq_some_iff.mp hy).1
      refine ⟨y, (hkeep _ hlt).trans hy, ?_⟩
      cases y with
      | none => exact hrest
      | some v =>
        obtain ⟨n', hv, h1, h2, h3, h4⟩ := hrest
        exact ⟨n', hv, h1, h2, h3, ValRel.free (G := G) (G' := Fe.Link2.addObj G cid b cs) (fun _ h => h) (fun _ _ _ _ h => h) _
          (h.objs.cellFree e he) h4⟩

end AddObj

end Fe.Link2
