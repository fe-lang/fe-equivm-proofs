import Fe.Sonatina.Link2.HeapFlat
import Fe.Sonatina.Link2.SlotSteps

/-!
# Writing an object a cell of the spec carries

`StRel.objWrite` is `StRel` after a write to an object and a change of its cell that agree.  `StRel.flatStore` and
`StRel.flatField` are its two uses on an object of a flat class: the whole of it, and one field.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (MByte)

/-- A value of a class that reads no cell stays related in other cells and in a ghost world that holds the heap
    and its written ranges. -/
theorem ValRel.free {G G' : W} {s s' : InterpState} (hh : ∀ e ∈ G.heap, e ∈ G'.heap)
    (hwr : ∀ b lo hi, (∃ e ∈ G.heap, e.block = b) → (b, lo, hi) ∈ G.written → (b, lo, hi) ∈ G'.written) (c : Class) :
    c.cellFree = true → ∀ {x : Value} {h : Option Fe.Sonatina.H.Val}, ValRel G s c x h → ValRel G' s' c x h := by
  refine Class.rec
    (motive_1 := fun c => c.cellFree = true → ∀ {x : Value} {h : Option Fe.Sonatina.H.Val},
      ValRel G s c x h → ValRel G' s' c x h)
    (motive_2 := fun cs => Fields.cellFree cs = true → ∀ (xs : List Value) (hs : List Fe.Sonatina.H.Val),
      FieldsRel G s cs xs hs → FieldsRel G' s' cs xs hs)
    (motive_3 := fun vs => Variants.cellFree vs = true → ∀ (tag : Nat) (xs : List Value) (hs : List Fe.Sonatina.H.Val),
      VariantsRel G s vs tag xs hs → VariantsRel G' s' vs tag xs hs)
    ?word ?erased ?erasedCap ?stateRef ?agg ?snap ?str ?zeroRef ?laneRef ?statePtr ?obj ?memWord ?dynString ?enum ?nil ?cons ?vnil ?vcons c
  case enum =>
    intro vs ih hc x h hr
    simp only [Class.cellFree] at hc
    cases h with
    | none => cases x with | ref r => cases r <;> exact hr | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | variant tag xs => cases v with
        | agg hs =>
          obtain ⟨tb, hfs, hhs, hvr⟩ := hr
          exact ⟨tb, hfs, hhs, ih hc tag xs.toList hfs hvr⟩
        | _ => exact hr
      | _ => cases v <;> exact hr
  case vnil => intro _ _ _ _ hr; exact hr
  case vcons =>
    intro fs vs ih₁ ih₂ hc tag xs hs hr
    simp only [Variants.cellFree, Bool.and_eq_true] at hc
    cases tag with
    | zero => exact ih₁ hc.1 xs hs hr
    | succ k => exact ih₂ hc.2 k xs hs hr
  case agg =>
    intro cs ih hc x h hr
    simp only [Class.cellFree] at hc
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | agg xs => cases v with
        | agg hs => exact ih hc _ _ hr
        | _ => exact hr
      | _ => cases v <;> exact hr
  case snap =>
    intro c _ hc
    simp [Class.cellFree] at hc
  case obj =>
    intro c _ hc
    simp [Class.cellFree] at hc
  case memWord =>
    intro _ x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ptr n => cases v with
        | ptr blk o =>
          obtain ⟨e, he, rest⟩ := hr
          exact ⟨e, hh e he, rest⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case dynString =>
    intro _ x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | agg xs => cases v with
        | agg hs =>
          obtain ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs, hhs, he, hblk, hp, hlen, henc, hsz, hfit, hlt, hwrit⟩ := hr
          exact ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs, hhs, hh e he, hblk, hp, hlen, henc, hsz, hfit, hlt,
            fun i hi => by
              obtain ⟨lo, hi', hm, hlo, hhi⟩ := hwrit i hi
              exact ⟨lo, hi', hwr blk lo hi' ⟨e, he, hblk⟩ hm, hlo, hhi⟩⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case nil =>
    intro _ xs hs hr
    cases xs <;> cases hs <;> exact hr
  case cons =>
    intro c cs ih₁ ih₂ hc xs hs hr
    simp only [Fields.cellFree, Bool.and_eq_true] at hc
    cases xs <;> cases hs
    case cons.cons => exact ⟨ih₁ hc.1 hr.1, ih₂ hc.2 _ _ hr.2⟩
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

/-- Two object entries of one block are one; of one cell too. -/
theorem ObjRel.eq_of {G : W} {s : InterpState} {st : Fe.Sonatina.H.State} (h : ObjRel G s st) {e e' : ObjEntry}
    (he : e ∈ G.objs) (he' : e' ∈ G.objs) (hb : e.block = e'.block ∨ e.cell = e'.cell) : e = e' := by
  by_contra hne
  have hp : ∀ x ∈ G.objs, ∀ y ∈ G.objs, x ≠ y → x.cell ≠ y.cell ∧ x.block ≠ y.block :=
    pairwise_of_ne (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) h.inj
  rcases hb with hb | hb
  · exact (hp e he e' he' hne).2 hb
  · exact (hp e he e' he' hne).1 hb

/-- **A write to an object and to its cell that agree**: `StRel` after both. -/
theorem StRel.objWrite {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {e : ObjEntry} {o n : Nat}
    {cs : List MByte} {x : Value} {hv : Fe.Sonatina.H.Val} (hrel : StRel G s w st) (he : e ∈ G.objs)
    (hn : Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel e.ty = some n) (hlen : o + cs.length ≤ n)
    (hw : ∀ c ∈ cs, c.written = true) (hfr : ∀ c ∈ cs, ∀ b' o' i, c = .frag b' o' i → b' < st.blocks.size)
    (hall : ((st.write (.at e.block o) cs).cellsAt e.block 0 n).all MByte.written = true)
    (hload : LoadAt G.structs (st.write (.at e.block o) cs) e.block e.ty hv) (hval : ValRel G s e.cls x (some hv)) :
    StRel G (s.setCell e.cell x) w (st.write (.at e.block o) cs) := by
  obtain ⟨n', hn', hblk⟩ := hrel.objs.block e he
  rw [hn] at hn'
  cases hn'
  have hcell : e.cell < s.cells.size := by
    obtain ⟨y, hy, -⟩ := hrel.objs.cell e he
    exact (Array.getElem?_eq_some_iff.mp hy).1
  obtain ⟨mb, hmb, hkind, hsz, hbsz, hlt⟩ := hblk
  have hb : e.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hmb).1
  have hbe : st.blocks[e.block] = mb := (Array.getElem?_eq_some_iff.mp hmb).2
  have hheap : ∀ h ∈ G.heap, h.block ≠ e.block := by
    intro h hh heq
    obtain ⟨mb', hmb', hk', -⟩ := hrel.heap.block h hh
    rw [heq, hmb] at hmb'
    cases hmb'
    rw [hkind] at hk'
    cases hk'
  let G₀ : W := { G with objs := G.objs.filter (·.block != e.block), written := G.written.filter (·.1 != e.block) }
  have hmem₀ : ∀ e' : ObjEntry, e' ∈ G₀.objs ↔ e' ∈ G.objs ∧ e'.block ≠ e.block := fun e' => by
    simp [G₀, List.mem_filter]
  have hwr₀ : ∀ b lo hi, (b, lo, hi) ∈ G₀.written ↔ (b, lo, hi) ∈ G.written ∧ b ≠ e.block := fun b lo hi => by
    simp [G₀, List.mem_filter]
  have hrel₀ : StRel G₀ s w st :=
    { world := hrel.world
      objs :=
        { inj := hrel.objs.inj.sublist List.filter_sublist
          cellFree := fun e' h => hrel.objs.cellFree e' ((hmem₀ e').mp h).1
          tyMatch := fun e' h => hrel.objs.tyMatch e' ((hmem₀ e').mp h).1
          frags := fun e' h => hrel.objs.frags e' ((hmem₀ e').mp h).1
          block := fun e' h => hrel.objs.block e' ((hmem₀ e').mp h).1
          cell := fun e' h => by
            obtain ⟨y, hy, hrest⟩ := hrel.objs.cell e' ((hmem₀ e').mp h).1
            refine ⟨y, hy, ?_⟩
            cases y with
            | none => exact hrest
            | some v =>
              obtain ⟨n', hv, hsz, hwr', hld, hvr⟩ := hrest
              exact ⟨n', hv, hsz, hwr', hld,
                ValRel.free (G := G) (G' := G₀) (fun _ h => h)
                  (fun b lo hi ⟨h', hh', hbk⟩ hw => (hwr₀ b lo hi).mpr ⟨hw, hbk ▸ hheap h' hh'⟩) _
                  (hrel.objs.cellFree e' ((hmem₀ e').mp h).1) hvr⟩ }
      heap :=
        { block := hrel.heap.block, inj := hrel.heap.inj, disj := hrel.heap.disj,
          inMem := hrel.heap.inMem,
          bytes := fun h hh i hi ⟨lo, hi', hm, hlo, hhi⟩ =>
            hrel.heap.bytes h hh i hi ⟨lo, hi', ((hwr₀ h.block lo hi').mp hm).1, hlo, hhi⟩,
          size := hrel.heap.size, memGe := hrel.heap.memGe, memLt := hrel.heap.memLt }
      writtenLt := fun b lo hi hw => hrel.writtenLt b lo hi ((hwr₀ b lo hi).mp hw).1,
      objWritten := fun b lo hi hw ho => hrel.objWritten b lo hi ((hwr₀ b lo hi).mp hw).1 ho,
      req := hrel.req, sum := hrel.sum }
  have hrelW := StRel.writeUnrelated (b := e.block) (o := o) (cs := cs) hrel₀
    (fun e' h => ((hmem₀ e').mp h).2) hheap (fun b lo hi hw => ((hwr₀ b lo hi).mp hw).2)
  have hb_ne : ∀ b', b' ≠ e.block → (st.write (.at e.block o) cs).blocks[b']? = st.blocks[b']? := by
    intro b' hne
    rw [Fe.Sonatina.H.write_blocks_get?]
    cases h : st.blocks[b']? with
    | none => rfl
    | some blk => simp [hne]
  have hblkW : (st.write (.at e.block o) cs).blocks[e.block]? = some { mb with
      bytes := cs.zipIdx.foldl (fun a (c, i) => a.set! (o + i) c) mb.bytes } := by
    rw [Fe.Sonatina.H.write_blocks_get?, hmb]
    simp
  have hwin : o + cs.length ≤ st.blocks[e.block].bytes.size := by rw [hbe, hbsz]; exact hlen
  -- a cell of the block after the write is a written one or an old one
  have hcellW : ∀ i, (st.write (.at e.block o) cs).cell e.block i ∈ cs ∨
      (st.write (.at e.block o) cs).cell e.block i = st.cell e.block i := by
    intro i
    rw [Fe.Sonatina.H.cell_write st e.block o cs e.block i hb hwin]
    split
    · next hc =>
      by_cases hi : i - o < cs.length
      · rw [List.getElem?_eq_getElem hi]; exact .inl (List.getElem_mem _)
      · rw [List.getElem?_eq_none (by omega)]; exact .inr rfl
    · exact .inr rfl
  exact
    { world := hrelW.world
      objs :=
        { inj := hrel.objs.inj
          cellFree := hrel.objs.cellFree
          tyMatch := hrel.objs.tyMatch
          frags := fun e' he' => by
            by_cases hne : e'.block = e.block
            · obtain rfl := hrel.objs.eq_of he' he (.inl hne)
              intro blk hblk c hc b' o' i hci
              rw [Fe.Sonatina.H.write_blocks_size]
              rw [hblkW] at hblk
              cases hblk
              obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hc
              have hcj : (st.write (.at e'.block o) cs).cell e'.block j =
                  (cs.zipIdx.foldl (fun a (c, i) => a.set! (o + i) c) mb.bytes)[j] := by
                simp only [Fe.Sonatina.H.State.cell, hblkW, Option.map_some, Option.getD_some]
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
                rfl
              rcases hcellW j with h | h
              · exact hfr _ h b' o' i (hcj.trans hci)
              · have hj' : j < mb.bytes.size := by
                  rw [Fe.Sonatina.H.foldl_set_size] at hj
                  exact hj
                refine hrel.objs.frags e' he mb hmb mb.bytes[j] (Array.getElem_mem _) b' o' i ?_
                rw [← hci, ← hcj, h]
                simp only [Fe.Sonatina.H.State.cell, hmb, Option.map_some, Option.getD_some]
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj']
                rfl
            · exact hrelW.objs.frags e' ((hmem₀ e').mpr ⟨he', hne⟩)
          block := fun e' he' => by
            by_cases hne : e'.block = e.block
            · obtain rfl := hrel.objs.eq_of he' he (.inl hne)
              exact ⟨n, hn, _, hblkW, hkind, hsz, (Fe.Sonatina.H.foldl_set_size o cs 0 mb.bytes).trans hbsz, hlt⟩
            · exact hrelW.objs.block e' ((hmem₀ e').mpr ⟨he', hne⟩)
          cell := fun e' he' => by
            by_cases hne : e'.block = e.block
            · obtain rfl := hrel.objs.eq_of he' he (.inl hne)
              exact ⟨some x, setCell_self hcell, n, hv, hn, hall, hload, ValRel.cells _ (hrel.objs.cellFree _ he) hval⟩
            · have hc : e'.cell ≠ e.cell := fun hc => hne (by rw [hrel.objs.eq_of he' he (.inr hc)])
              obtain ⟨y, hy, hrest⟩ := hrelW.objs.cell e' ((hmem₀ e').mpr ⟨he', hne⟩)
              refine ⟨y, (setCell_ne hc).trans hy, ?_⟩
              cases y with
              | none => exact hrest
              | some v =>
                obtain ⟨n', hv, hsz, hwr', hld, hvr⟩ := hrest
                exact ⟨n', hv, hsz, hwr', hld,
                  ValRel.free (G := G₀) (G' := G) (fun _ h => h) (fun b lo hi _ hw => ((hwr₀ b lo hi).mp hw).1) _ (hrel.objs.cellFree e' he') hvr⟩ }
      heap :=
        { block := fun h hh => by
            obtain ⟨blk, hblk, rest⟩ := hrel.heap.block h hh
            exact ⟨blk, (hb_ne h.block (hheap h hh)).trans hblk, rest⟩
          inj := hrel.heap.inj
          disj := hrel.heap.disj
          inMem := hrel.heap.inMem
          bytes := fun h hh i hi hwi => by
            simp only [PlainByte, hb_ne h.block (hheap h hh)]
            exact hrel.heap.bytes h hh i hi hwi
          size := hrel.heap.size
          memGe := hrel.heap.memGe
          memLt := hrel.heap.memLt }
      req := hrelW.req
      sum := hrelW.sum
      writtenLt := fun b' lo hi hm => by
        rw [Fe.Sonatina.H.write_blocks_size]; exact hrel.writtenLt b' lo hi hm
      objWritten := fun b' lo hi hm hiso => by
        by_cases hbb : b' = e.block
        · subst hbb
          have hold := hrel.objWritten _ lo hi hm ⟨mb, hmb, hkind⟩
          rw [Fe.Sonatina.H.cellsAt_eq hb, List.all_map, List.all_eq_true] at hold
          rw [Fe.Sonatina.H.cellsAt_eq (by rw [Fe.Sonatina.H.write_blocks_size]; exact hb), List.all_map,
            List.all_eq_true]
          intro j hj
          simp only [Function.comp_apply]
          rcases hcellW (lo + j) with h | h
          · exact hw _ h
          · rw [h]; exact hold j hj
        · have hiso₀ : IsObj st b' := by
            obtain ⟨blk, hblk, hk⟩ := hiso
            exact ⟨blk, by rw [← hb_ne b' hbb]; exact hblk, hk⟩
          rw [cellsAt_congr_block (hb_ne b' hbb)]
          exact hrel.objWritten b' lo hi hm hiso₀ }

/-! ## Flat objects -/

theorem cellsAll_length {st : Fe.Sonatina.H.State} : ∀ {ys : List Fe.Sonatina.H.Val},
    (∀ y ∈ ys, WordVal st y) → (Fe.Sonatina.H.Val.cellsAll ys).length = 32 * ys.length
  | [], _ => rfl
  | y :: ys, h => by
    simp only [Fe.Sonatina.H.Val.cellsAll, List.length_append, (h y List.mem_cons_self).length, List.length_cons]
    rw [cellsAll_length fun z hz => h z (List.mem_cons_of_mem _ hz)]
    omega

theorem cellsAll_slice {st : Fe.Sonatina.H.State} : ∀ {ys : List Fe.Sonatina.H.Val} {k : Nat}
    {y : Fe.Sonatina.H.Val}, (∀ y ∈ ys, WordVal st y) → ys[k]? = some y →
      ((Fe.Sonatina.H.Val.cellsAll ys).drop (32 * k)).take 32 = y.cells
  | [], _, _, _, h => by simp at h
  | z :: ys, 0, y, hw, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have hl := (hw z List.mem_cons_self).length
    simp only [Fe.Sonatina.H.Val.cellsAll, Nat.mul_zero, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  | z :: ys, k + 1, y, hw, h => by
    have hl := (hw z List.mem_cons_self).length
    simp only [Fe.Sonatina.H.Val.cellsAll]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show 32 * (k + 1) - z.cells.length = 32 * k by omega]
    exact cellsAll_slice (fun z hz => hw z (List.mem_cons_of_mem _ hz)) (by simpa using h)

theorem mem_cellsAll {ys : List Fe.Sonatina.H.Val} {c : MByte} (h : c ∈ Fe.Sonatina.H.Val.cellsAll ys) :
    ∃ y ∈ ys, c ∈ y.cells := by
  induction ys with
  | nil => simp [Fe.Sonatina.H.Val.cellsAll] at h
  | cons y ys ih =>
    simp only [Fe.Sonatina.H.Val.cellsAll, List.mem_append] at h
    rcases h with h | h
    · exact ⟨y, List.mem_cons_self, h⟩
    · obtain ⟨z, hz, hc⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, hc⟩

/-- The values of the fields of a flat class: words, as many as the class has fields. -/
theorem FieldsRel.wordVals {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} (hrel : StRel G s w st) :
    ∀ {cs : Fields} {xs : List Value} {hs : List Fe.Sonatina.H.Val}, cs.flat = true → FieldsRel G s cs xs hs →
      hs.length = cs.len ∧ xs.length = cs.len ∧ ∀ y ∈ hs, WordVal st y
  | .nil, [], [], _, _ => ⟨rfl, rfl, by simp⟩
  | .cons c cs, x :: xs, h :: hs, hf, hr => by
    simp only [Fields.flat, Bool.and_eq_true] at hf
    obtain ⟨h1, h2, h3⟩ := FieldsRel.wordVals hrel hf.2 hr.2
    refine ⟨by simp [Fields.len, h1], by simp [Fields.len, h2], fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hr.1.wordVal hrel hf.1
    · exact h3 y hy
  | .nil, _ :: _, _, _, h | .nil, [], _ :: _, _, h | .cons _ _, [], _, _, h | .cons _ _, _ :: _, [], _, h => by
    simp [FieldsRel] at h

/-- A field set on both sides. -/
theorem FieldsRel.set {G : W} {s : InterpState} {c : Class} {v : Value} {y : Fe.Sonatina.H.Val}
    (hv : ValRel G s c v (some y)) : ∀ {cs : Fields} {i : Nat} {xs : List Value} {hs : List Fe.Sonatina.H.Val},
      cs.get? i = some c → FieldsRel G s cs xs hs → FieldsRel G s cs (xs.set i v) (hs.set i y)
  | .cons c' cs, 0, x :: xs, h :: hs, hg, hr => by
    simp only [Fields.get?, Option.some.injEq] at hg
    subst hg
    exact ⟨hv, hr.2⟩
  | .cons c' cs, i + 1, x :: xs, h :: hs, hg, hr => by
    simp only [Fields.get?] at hg
    exact ⟨hr.1, FieldsRel.set hv hg hr.2⟩
  | .nil, _, _, _, hg, _ => by simp [Fields.get?] at hg
  | .cons _ _, _, [], _, _, h | .cons _ _, _, _ :: _, [], _, h => by simp [FieldsRel] at h

theorem ValRel.flat_inv {G : W} {s : InterpState} {cs : Fields} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s (.agg cs) x h) : ∃ xs hs, x = .agg xs ∧ h = some (.agg hs) ∧ FieldsRel G s cs xs.toList hs := by
  cases h with
  | none => cases x with
    | ref r => cases r <;> simp [ValRel] at hr
    | _ => simp [ValRel] at hr
  | some v => cases x with
    | ref r => cases r <;> cases v <;> simp [ValRel] at hr
    | agg xs => cases v with
      | agg hs => exact ⟨xs, hs, rfl, rfl, hr⟩
      | _ => simp [ValRel] at hr
    | _ => cases v <;> simp [ValRel] at hr

section Flat

variable {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {e : ObjEntry} {cs : Fields}

theorem StRel.flat_size (hrel : StRel G s w st) (he : e ∈ G.objs) (hc : e.cls = .agg cs) (hf : cs.flat = true)
    (h0 : 0 < cs.len) : Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel e.ty = some (32 * cs.len) ∧
      ObjBlock st e.block (32 * cs.len) := by
  obtain ⟨-, -, -, -, -, hs⟩ := flat_ty (fuel := 63) hf h0 (hc ▸ hrel.objs.tyMatch e he)
  obtain ⟨n, hn, hb⟩ := hrel.objs.block e he
  have : some (32 * cs.len) = some n := hs.symm.trans hn
  cases this
  exact ⟨hs, hb⟩

/-- The whole of a flat object stored. -/
theorem StRel.flatStore {x : Value} {hs : List Fe.Sonatina.H.Val} (hrel : StRel G s w st) (he : e ∈ G.objs)
    (hc : e.cls = .agg cs) (hf : cs.flat = true) (h0 : 0 < cs.len) (hv : ValRel G s (.agg cs) x (some (.agg hs))) :
    StRel G (s.setCell e.cell x) w (st.write (.at e.block 0) (Fe.Sonatina.H.Val.agg hs).cells) := by
  obtain ⟨hn, mb, hmb, -, -, hbsz, -⟩ := hrel.flat_size he hc hf h0
  have hb : e.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hmb).1
  have hbe : st.blocks[e.block] = mb := (Array.getElem?_eq_some_iff.mp hmb).2
  obtain ⟨xs, hs', rfl, h, hfr⟩ := hv.flat_inv
  simp only [Option.some.injEq, Fe.Sonatina.H.Val.agg.injEq] at h
  subst h
  obtain ⟨hl, -, hw⟩ := FieldsRel.wordVals hrel hf hfr
  have hcl := cellsAll_length hw
  have hcells : (Fe.Sonatina.H.Val.agg hs).cells = Fe.Sonatina.H.Val.cellsAll hs := by
    simp [Fe.Sonatina.H.Val.cells]
  rw [hcells]
  have hwin : 0 + (Fe.Sonatina.H.Val.cellsAll hs).length ≤ st.blocks[e.block].bytes.size := by
    rw [hbe, hbsz, hcl, hl]; omega
  refine hrel.objWrite he hn (by rw [hcl, hl]; omega) (fun c h => ?_) (fun c h => ?_) ?_ ?_ (hc ▸ hv)
  · obtain ⟨y, hy, hcy⟩ := mem_cellsAll h
    exact (hw y hy).written c hcy
  · obtain ⟨y, hy, hcy⟩ := mem_cellsAll h
    exact (hw y hy).frags c hcy
  · rw [cellsAt_write_in st hb _ hwin (Nat.le_refl _) (by rw [hcl, hl])]
    rw [List.all_eq_true]
    intro c h
    obtain ⟨y, hy, hcy⟩ := mem_cellsAll (List.mem_of_mem_drop (List.mem_of_mem_take h))
    exact (hw y hy).written c hcy
  · refine (flat_loadAt hf h0 (hc ▸ hrel.objs.tyMatch e he)).mpr ⟨hs, rfl, hl, fun i y hy => ?_⟩
    have hi : i < hs.length := (List.getElem?_eq_some_iff.mp hy).1
    refine (hw y (List.mem_of_getElem? hy)).load ?_
    rw [cellsAt_write_in st hb _ hwin (Nat.zero_le _) (by rw [hcl]; omega), Nat.sub_zero]
    exact cellsAll_slice hw hy

/-- What an initialized flat object holds. -/
theorem StRel.flat_cell {x : Value} (hrel : StRel G s w st) (he : e ∈ G.objs) (hc : e.cls = .agg cs)
    (hf : cs.flat = true) (h0 : 0 < cs.len) (hx : s.cells[e.cell]? = some (some x)) :
    ∃ xs hs, x = .agg xs ∧ FieldsRel G s cs xs.toList hs ∧ hs.length = cs.len ∧ FlatAt st e.block hs ∧
      (st.cellsAt e.block 0 (32 * cs.len)).all MByte.written = true := by
  obtain ⟨y, hy, hrest⟩ := hrel.objs.cell e he
  rw [hx] at hy
  cases hy
  obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
  rw [(hrel.flat_size he hc hf h0).1] at hn
  cases hn
  obtain ⟨hs, rfl, hl, hat⟩ := (flat_loadAt hf h0 (hc ▸ hrel.objs.tyMatch e he)).mp hld
  rw [hc] at hvr
  obtain ⟨xs, hs', rfl, h, hfr⟩ := hvr.flat_inv
  simp only [Option.some.injEq, Fe.Sonatina.H.Val.agg.injEq] at h
  subst h
  exact ⟨xs, hs, rfl, hfr, hl, hat, hall⟩

/-- One field of an initialized flat object stored. -/
theorem StRel.flatField {x v : Value} {y : Fe.Sonatina.H.Val} {i : Nat} {c : Class} (hrel : StRel G s w st)
    (he : e ∈ G.objs) (hc : e.cls = .agg cs) (hf : cs.flat = true) (h0 : 0 < cs.len)
    (hx : s.cells[e.cell]? = some (some x)) (hi : cs.get? i = some c) (hv : ValRel G s c v (some y)) :
    ∃ z, x.set [.field i] v = .ok z ∧ StRel G (s.setCell e.cell z) w (st.write (.at e.block (32 * i)) y.cells) := by
  obtain ⟨hn, mb, hmb, -, -, hbsz, -⟩ := hrel.flat_size he hc hf h0
  have hb : e.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hmb).1
  have hbe : st.blocks[e.block] = mb := (Array.getElem?_eq_some_iff.mp hmb).2
  obtain ⟨xs, hs, rfl, hfr, hl, hat, hall⟩ := hrel.flat_cell he hc hf h0 hx
  obtain ⟨hcf, hilt⟩ := Fields.flat_get? hf hi
  obtain ⟨-, hxl, -⟩ := FieldsRel.wordVals hrel hf hfr
  have hw := hv.wordVal hrel hcf
  have hyl := hw.length
  have hixs : i < xs.size := by
    have : xs.size = cs.len := by simpa using hxl
    omega
  have hwin : 32 * i + y.cells.length ≤ st.blocks[e.block].bytes.size := by rw [hbe, hbsz, hyl]; omega
  have hset : (Value.agg xs).set [.field i] v = .ok (.agg (xs.set! i v)) := by
    simp only [Value.set, Array.getElem?_eq_getElem hixs]
    rfl
  have hfr' : FieldsRel G s cs (xs.set! i v).toList (hs.set i y) := by
    have := FieldsRel.set hv hi hfr
    simpa [Array.set!, Array.toList_setIfInBounds] using this
  refine ⟨_, hset, hrel.objWrite (hv := .agg (hs.set i y)) he hn (by rw [hyl]; omega) hw.written hw.frags ?_ ?_
    (by rw [hc]; exact hfr')⟩
  · rw [Fe.Sonatina.H.cellsAt_eq hb, List.all_map, List.all_eq_true] at hall
    rw [Fe.Sonatina.H.cellsAt_eq (by rw [Fe.Sonatina.H.write_blocks_size]; exact hb), List.all_map, List.all_eq_true]
    intro j hj
    simp only [Function.comp_apply]
    rw [Fe.Sonatina.H.cell_write st _ _ _ _ _ hb hwin]
    split
    · cases hc' : y.cells[0 + j - 32 * i]? with
      | none => exact hall j hj
      | some c => exact hw.written c (List.mem_of_getElem? hc')
    · exact hall j hj
  · refine (flat_loadAt hf h0 (hc ▸ hrel.objs.tyMatch e he)).mpr ⟨_, rfl, by rw [List.length_set, hl],
      fun k z hz => ?_⟩
    rw [List.getElem?_set] at hz
    split at hz
    · next hik =>
      subst hik
      split at hz
      · cases hz
        refine hw.load ?_
        rw [cellsAt_write_in st hb _ hwin (Nat.le_refl _) (by rw [hyl]), Nat.sub_self, List.drop_zero,
          List.take_of_length_le (by rw [hyl])]
      · cases hz
    · next hik =>
      have hk := hat k z hz
      unfold Fe.Sonatina.H.State.load at hk ⊢
      rw [cellsAt_write_disjoint st hb _ hwin (by rw [hyl]; omega), Fe.Sonatina.H.addrOf_write]
      exact hk

end Flat

end Fe.Link2
