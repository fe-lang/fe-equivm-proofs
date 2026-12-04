import Fe.Sonatina.Cfg.ObjErase
import Fe.Sonatina.H.PoisonFree

/-!
# The state of the lowered code against the state of the objects (`s3/enumtier`, step 2, R2)

`obj_lower` writes the cells of an enum an object holds as a run of `mstore`s of the active variant's fields and the tag,
and leaves the words past them as they were; H's `obj.store` of the enum (`objStoreV`) writes them as poison
(`Val.cellsOf`).  So the output's state `st'` is related to the input's `st` not by `st' = st.erase`
(`Cfg/ObjErase.lean`) but by `StP st' st`: the same blocks (world, heap request, sizes, addresses), the same cells
(`MByte.init` of the input's) wherever the input's is not poison, any cell of the output where it is, and no poison in the
output.  A read of the input that succeeds reads no poison cell, so the output reads the same (`StP.readBytes`, `StP.load`); a
read of a poison cell is `ub` in the input and excuses the output.
-/

namespace Fe.Sonatina.H

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- The output's cell against the input's: any plain cell where the input's is poison, else its `init`. -/
def MByteP (c' c : MByte) : Prop := c = .poison ∨ c' = c.init

/-- The output's block against the input's: size, address, the kind it has once it is no object, and the cells. -/
def BlockP (blk' blk : MemBlock) : Prop :=
  blk'.size = blk.size ∧ blk'.addr = blk.addr ∧ blk'.kind = blk.kind.erase ∧
    blk'.bytes.size = blk.bytes.size ∧ ∀ i, MByteP (blk'.bytes.getD i (.byte 0)) (blk.bytes.getD i (.byte 0))

/-- The state of the lowered code against the state of the objects it lowers. -/
structure StP (st' st : State) : Prop where
  world : st'.world = st.world
  heapReq : st'.heapReq = st.heapReq
  size : st'.blocks.size = st.blocks.size
  blocks : ∀ (b : Nat) (blk : MemBlock), st.blocks[b]? = some blk → ∃ blk', st'.blocks[b]? = some blk' ∧ BlockP blk' blk
  pf : st'.PoisonFree

namespace StP

variable {st' st : State}

theorem get? (h : StP st' st) {b : Nat} {blk : MemBlock} (hb : st.blocks[b]? = some blk) :
    ∃ blk', st'.blocks[b]? = some blk' ∧ BlockP blk' blk := h.blocks b blk hb

theorem get?_none (h : StP st' st) {b : Nat} (hb : st.blocks[b]? = none) : st'.blocks[b]? = none := by
  rw [Array.getElem?_eq_none_iff] at hb ⊢
  have := h.size
  omega

theorem addrOf (h : StP st' st) : st'.addrOf = st.addrOf := by
  funext b
  simp only [State.addrOf]
  cases hb : st.blocks[b]? with
  | none => rw [h.get?_none hb]
  | some blk =>
    obtain ⟨blk', hb', hB⟩ := h.get? hb
    rw [hb']
    simp [hB.2.1]

theorem word (h : StP st' st) : st'.word = st.word := by
  funext v; simp [State.word, h.addrOf]

theorem uword (h : StP st' st) : st'.uword = st.uword := by
  funext v; simp [State.uword, h.word]

theorem word_apply (h : StP st' st) (v : Val) : st'.word v = st.word v := by rw [h.word]

theorem uword_apply (h : StP st' st) (v : Val) : st'.uword v = st.uword v := by rw [h.uword]

theorem binVal (h : StP st' st) (op : BinOp) (x y : Val) : H.binVal st' op x y = H.binVal st op x y := by
  simp [H.binVal, h.word_apply]

theorem castVal (h : StP st' st) (op : CastOp) (x : Val) (ty : Ty) :
    H.castVal st' op x ty = H.castVal st op x ty := by
  simp [H.castVal, h.word_apply]

theorem range (h : StP st' st) (a : Val) (len : Nat) : st'.range a len = st.range a len := by
  unfold State.range
  split
  · rfl
  · cases a with
    | ptr b o =>
      simp only []
      cases hb : st.blocks[b]? with
      | none => rw [h.get?_none hb]
      | some blk =>
        obtain ⟨blk', hb', hB⟩ := h.get? hb
        rw [hb']
        simp only [hB.1]
    | int _ _ => rfl
    | agg _ => rfl
    | cref _ _ _ => rfl

end StP

theorem forall₂_map_P {α : Type} (l : List α) (f g : α → MByte) (h : ∀ x ∈ l, MByteP (f x) (g x)) :
    List.Forall₂ MByteP (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    exact .cons (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

namespace StP

variable {st' st : State}

theorem cellsAt (h : StP st' st) (b o len : Nat) :
    List.Forall₂ MByteP (st'.cellsAt b o len) (st.cellsAt b o len) := by
  unfold State.cellsAt
  cases hb : st.blocks[b]? with
  | none => rw [h.get?_none hb]; exact .nil
  | some blk =>
    obtain ⟨blk', hb', hB⟩ := h.get? hb
    rw [hb']
    exact forall₂_map_P _ _ _ fun i _ => hB.2.2.2.2 (o + i)

theorem cells (h : StP st' st) (r : Range) (len : Nat) :
    List.Forall₂ MByteP (st'.cells r len) (st.cells r len) := by
  cases r with
  | empty => exact .nil
  | «at» b o => exact h.cellsAt b o len

end StP

/-- Cells of the output against cells of the input none of which is poison: the output's are the input's `init`. -/
theorem forall₂_P_init : ∀ {cs' cs : List MByte}, List.Forall₂ MByteP cs' cs →
    (∀ c ∈ cs, c ≠ .poison) → cs' = cs.map MByte.init
  | [], [], .nil, _ => rfl
  | c' :: cs', c :: cs, .cons hc hrest, hne => by
    have : c' = c.init := hc.resolve_left (hne c (List.mem_cons_self ..))
    simp only [List.map_cons, this, forall₂_P_init hrest fun d hd => hne d (List.mem_cons_of_mem _ hd)]

/-- A read of cells that succeeds reads no poison. -/
theorem ne_poison_of_mapM_val? {addr : Nat → Nat} {cs : List MByte} {bs : List UInt8}
    (hr : cs.mapM (fun c : MByte => c.val? addr) = some bs) : ∀ c ∈ cs, c ≠ .poison := by
  intro c hc hp
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  obtain ⟨_, hget⟩ := mapM_val?_getElem hr
  have := hget i hi
  rw [hci, hp] at this
  simp [MByte.val?] at this

/-- A read of cells of the input that succeeds reads the same bytes in the output's. -/
theorem mapM_val?_P (addr : Nat → Nat) {cs' cs : List MByte} (h : List.Forall₂ MByteP cs' cs) {bs : List UInt8}
    (hr : cs.mapM (fun c : MByte => c.val? addr) = some bs) : cs'.mapM (fun c : MByte => c.val? addr) = some bs := by
  rw [forall₂_P_init h (ne_poison_of_mapM_val? hr), mapM_val?_init]
  exact hr

namespace StP

variable {st' st : State}

theorem readBytes (h : StP st' st) {r : Range} {len : Nat} {bs : ByteArray}
    (hr : st.readBytes r len = some bs) : st'.readBytes r len = some bs := by
  simp only [State.readBytes, Option.map_eq_some_iff] at hr ⊢
  obtain ⟨l, hl, rfl⟩ := hr
  exact ⟨l, by rw [h.addrOf]; exact mapM_val?_P _ (h.cells r len) hl, rfl⟩

theorem load (h : StP st' st) {b o : Nat} {ty : Ty} {v : Val} (hl : st.load b o ty = some v) :
    st'.load b o ty = some v := by
  unfold State.load at hl ⊢
  simp only [h.addrOf] at hl ⊢
  cases hm : (st.cellsAt b o 32).mapM (fun c : MByte => c.val? st.addrOf) with
  | none => rw [hm] at hl; cases hl
  | some bs =>
    have hc := h.cellsAt b o 32
    rw [mapM_val?_P st.addrOf hc hm]
    rw [hm] at hl
    rw [forall₂_P_init hc (ne_poison_of_mapM_val? hm), fragsOf_map_init]
    exact hl

theorem foldlM_loadTy {structs : List (String × List Ty)} {b fuel o : Nat}
    (ih : ∀ o ty r, st.loadTy structs b fuel o ty = some r → st'.loadTy structs b fuel o ty = some r) :
    ∀ (tys : List Ty) (acc res : List Val × Nat),
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadTy structs b fuel (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) acc = some res →
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st'.loadTy structs b fuel (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) acc = some res
  | [], acc, res, hf => hf
  | t :: tys, acc, res, hf => by
    simp only [List.foldlM_cons] at hf ⊢
    cases hl : st.loadTy structs b fuel (o + acc.2) t with
    | none => simp [hl] at hf
    | some r =>
      obtain ⟨v, m⟩ := r
      simp only [hl, Option.bind_some, Option.pure_def] at hf
      simp only [ih _ _ _ hl, Option.bind_some, Option.pure_def]
      exact foldlM_loadTy ih tys _ res hf

/-- A typed load of the input that succeeds is the output's. -/
theorem loadTy (h : StP st' st) {structs : List (String × List Ty)} {b : Nat} (fuel : Nat) :
    ∀ (o : Nat) (ty : Ty) (r : Val × Nat), st.loadTy structs b fuel o ty = some r →
      st'.loadTy structs b fuel o ty = some r := by
  induction fuel with
  | zero =>
    intro o ty r hl
    cases ty <;> first
      | (simp only [State.loadTy, Option.map_eq_some_iff] at hl ⊢
         obtain ⟨v, hv, rfl⟩ := hl
         exact ⟨v, h.load hv, rfl⟩)
      | (simp [State.loadTy] at hl)
  | succ fuel ih =>
    intro o ty r hl
    cases ty <;> first
      | (simp only [State.loadTy, Option.map_eq_some_iff] at hl ⊢
         obtain ⟨v, hv, rfl⟩ := hl
         exact ⟨v, h.load hv, rfl⟩)
      | (simp only [State.loadTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
           Option.some.injEq] at hl ⊢
         obtain ⟨tys, hF, res, hf, rfl⟩ := hl
         exact ⟨tys, hF, res, foldlM_loadTy (fun o ty r hl => ih o ty r hl) tys _ res hf, rfl⟩)

end StP

theorem forall₂_getElem?_P {R : MByte → MByte → Prop} :
    ∀ {l' l : List MByte}, List.Forall₂ R l' l → ∀ i : Nat,
      (l'[i]? = none ∧ l[i]? = none) ∨ ∃ c' c, l'[i]? = some c' ∧ l[i]? = some c ∧ R c' c
  | _, _, .nil, i => Or.inl ⟨by simp, by simp⟩
  | _, _, .cons hc hrest, 0 => Or.inr ⟨_, _, by simp, by simp, hc⟩
  | _, _, .cons hc hrest, i + 1 => by
    rcases forall₂_getElem?_P hrest i with ⟨h1, h2⟩ | ⟨c', c, h1, h2, h3⟩
    · exact Or.inl ⟨by simpa using h1, by simpa using h2⟩
    · exact Or.inr ⟨c', c, by simpa using h1, by simpa using h2, h3⟩

namespace StP

variable {st' st : State}

/-- A write of related cells, none of which is poison in the output, keeps the relation. -/
theorem write (h : StP st' st) (r : Range) {cs' cs : List MByte} (hcs : List.Forall₂ MByteP cs' cs)
    (hnp : ∀ c ∈ cs', c ≠ .poison) : StP (st'.write r cs') (st.write r cs) := by
  cases r with
  | empty => exact h
  | «at» b₀ o =>
    refine ⟨h.world, h.heapReq, by rw [write_blocks_size, write_blocks_size]; exact h.size, ?_, h.pf.write _ hnp⟩
    intro b blk hb
    rw [write_blocks_get?] at hb
    cases hb0 : st.blocks[b]? with
    | none => rw [hb0] at hb; cases hb
    | some blk0 =>
      rw [hb0] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      obtain ⟨blk0', hb0', hB⟩ := h.get? hb0
      rw [write_blocks_get?, hb0']
      by_cases hbb : b = b₀
      · simp only [hbb, if_true] at hb ⊢
        subst hb
        refine ⟨_, rfl, hB.1, hB.2.1, hB.2.2.1, ?_, fun i => ?_⟩
        · simp only [foldl_set_size, hB.2.2.2.1]
        · simp only [foldl_set_getD o (.byte 0), Nat.add_zero]
          have hsz : blk0'.bytes.size = blk0.bytes.size := hB.2.2.2.1
          by_cases hi : o ≤ i ∧ i < blk0.bytes.size
          · rw [if_pos (by rw [hsz]; exact hi), if_pos hi]
            rcases forall₂_getElem?_P hcs (i - o) with ⟨h1, h2⟩ | ⟨c', c, h1, h2, h3⟩
            · rw [h1, h2]; exact hB.2.2.2.2 i
            · rw [h1, h2]; exact h3
          · rw [if_neg (by rw [hsz]; exact hi), if_neg hi]
            exact hB.2.2.2.2 i
      · simp only [hbb, if_false] at hb ⊢
        subst hb
        exact ⟨_, rfl, hB⟩

end StP

/-- A copy of related cells is related. -/
theorem forall₂_init_P : ∀ {l' l : List MByte}, List.Forall₂ MByteP l' l →
    List.Forall₂ MByteP (l'.map MByte.init) (l.map MByte.init)
  | _, _, .nil => .nil
  | _, _, .cons hc hrest => .cons (by
      rcases hc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl) (forall₂_init_P hrest)

theorem forall₂_self_P : ∀ {l : List MByte}, (∀ c ∈ l, c.init = c) → List.Forall₂ MByteP l l
  | [], _ => .nil
  | c :: l, h => .cons (Or.inr (h c (List.mem_cons_self ..)).symm)
    (forall₂_self_P fun d hd => h d (List.mem_cons_of_mem _ hd))

namespace StP

variable {st' st : State}

theorem setWorld (h : StP st' st) (w : World) : StP { st' with world := w } { st with world := w } :=
  ⟨rfl, h.heapReq, h.size, h.blocks, h.pf⟩

/-- A write of plain bytes. -/
theorem writeBytes (h : StP st' st) (r : Range) (bs : ByteArray) : StP (st'.writeBytes r bs) (st.writeBytes r bs) :=
  h.write r (forall₂_map_P _ _ _ fun _ _ => Or.inr rfl) (map_byte_ne_poison _)

/-- A write of the cells of a value. -/
theorem write_cells (h : StP st' st) (r : Range) (v : Val) : StP (st'.write r v.cells) (st.write r v.cells) :=
  h.write r (forall₂_self_P (Val.cells_init v)) (cells_ne_poison v)

/-- A copy of cells: poison is copied as poison. -/
theorem write_copy (h : StP st' st) (rd rs : Range) (len : Nat) :
    StP (st'.write rd ((st'.cells rs len).map MByte.init)) (st.write rd ((st.cells rs len).map MByte.init)) := by
  refine h.write rd (forall₂_init_P (h.cells rs len)) ?_
  · intro c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact fun he => h.pf.cells rs len c0 hc0 ((MByte.init_poison_iff c0).mp he)

end StP

end Fe.Sonatina.H
