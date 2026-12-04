import Fe.Sonatina.Cfg.InjHeap
import Fe.Sonatina.H.RunFacts
import Fe.Sonatina.H.MemoryFacts

/-!
# Truncating the blocks of a state (`s3/relvalid/PLAN-promote.md`)

`State.trunc st sz` cuts block `b` of `st` to `sz b` bytes: its size and its cells.  A block is read
through its size in one place, `State.range`, so an access that fits the truncated block is the access
of the original, and one that does not is `ub` in the truncated state.  The padded relation `StRelP`
(`Cfg/PadStep.lean`) relates an output state to an input through its own truncation to the input's sizes.
-/

namespace Fe.Sonatina.H

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- Each block cut to `sz b` bytes: the size and the cells below it. -/
def State.trunc (st : State) (sz : Nat → Nat) : State :=
  { st with blocks := st.blocks.mapIdx fun b blk => { blk with size := sz b, bytes := blk.bytes.extract 0 (sz b) } }

/-- The sizes cut a block to no more than it has, in size and in cells. -/
def State.Fits (st : State) (sz : Nat → Nat) : Prop :=
  ∀ b blk, st.blocks[b]? = some blk → sz b ≤ blk.size ∧ sz b ≤ blk.bytes.size

theorem getD_extract_zero (arr : Array MByte) (n i : Nat) (d : MByte) :
    (arr.extract 0 n).getD i d = if i < n then arr.getD i d else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  by_cases h : i < n
  · by_cases h2 : i < arr.size
    · simp [h, h2]
    · simp [h, h2, Array.getElem?_eq_none (by omega : arr.size ≤ i)]
  · simp [h]

theorem getElem?_extract_zero_getD (arr : Array MByte) (n i : Nat) (d : MByte) :
    (arr.extract 0 n)[i]?.getD d = if i < n then arr[i]?.getD d else d := by
  simpa [Array.getD_eq_getD_getElem?] using getD_extract_zero arr n i d

section trunc

variable {st : State} {sz : Nat → Nat}

@[simp] theorem trunc_world : (st.trunc sz).world = st.world := rfl

@[simp] theorem trunc_heapReq : (st.trunc sz).heapReq = st.heapReq := rfl

theorem trunc_blocks_size : (st.trunc sz).blocks.size = st.blocks.size := by
  simp [State.trunc]

theorem trunc_blocks_get? (b : Nat) :
    (st.trunc sz).blocks[b]? =
      st.blocks[b]?.map fun blk => { blk with size := sz b, bytes := blk.bytes.extract 0 (sz b) } := by
  simp [State.trunc, Array.getElem?_mapIdx]

theorem trunc_addrOf : (st.trunc sz).addrOf = st.addrOf := by
  funext b
  simp only [State.addrOf, trunc_blocks_get?]
  cases st.blocks[b]? <;> rfl

theorem trunc_word : (st.trunc sz).word = st.word := by
  funext v
  simp [State.word, trunc_addrOf]

theorem trunc_uword : (st.trunc sz).uword = st.uword := by
  funext v
  simp [State.uword, trunc_word]

/-- Changing the world commutes with truncation. -/
theorem trunc_withWorld (w : World) : { st.trunc sz with world := w } = ({ st with world := w } : State).trunc sz := rfl

/-- The cells of a truncated block: those below the new size, then the default. -/
theorem trunc_cell (b i : Nat) : (st.trunc sz).cell b i = if i < sz b then st.cell b i else .byte 0 := by
  simp only [State.cell, trunc_blocks_get?]
  cases st.blocks[b]? with
  | none => simp
  | some blk =>
    by_cases h : i < sz b <;> simp [h, getElem?_extract_zero_getD]

end trunc

/-! ## Reads: what a range inside the cut sees is the original's -/

section reads

variable {st : State} {sz : Nat → Nat}

/-- The cells of a range inside the cut. -/
theorem trunc_cellsAt {b o len : Nat} (h : o + len ≤ sz b) :
    (st.trunc sz).cellsAt b o len = st.cellsAt b o len := by
  unfold State.cellsAt
  rw [trunc_blocks_get?]
  cases st.blocks[b]? with
  | none => rfl
  | some blk =>
    simp only [Option.map_some]
    apply List.map_congr_left
    intro i hi
    have hi' : i < len := List.mem_range.mp hi
    simp only [getD_extract_zero]
    rw [if_pos (by omega)]

/-- Where a range lies inside the cut. -/
def Range.Within (sz : Nat → Nat) (len : Nat) : Range → Prop
  | .empty => True
  | .at b o => o + len ≤ sz b

/-- The cells of a range inside the cut. -/
theorem trunc_cells {r : Range} {len : Nat} (h : r.Within sz len) :
    (st.trunc sz).cells r len = st.cells r len := by
  cases r with
  | empty => rfl
  | «at» b o => exact trunc_cellsAt h

theorem trunc_readBytes {r : Range} {len : Nat} (h : r.Within sz len) :
    (st.trunc sz).readBytes r len = st.readBytes r len := by
  unfold State.readBytes
  rw [trunc_cells h, trunc_addrOf]

theorem trunc_load {b o : Nat} (ty : Ty) (h : o + 32 ≤ sz b) :
    (st.trunc sz).load b o ty = st.load b o ty := by
  unfold State.load
  rw [trunc_cellsAt h, trunc_addrOf]

/-- An access of the cut state that resolves lies inside the cut. -/
theorem trunc_range_within {a : Val} {len : Nat} {r : Range} (h : (st.trunc sz).range a len = some r) :
    r.Within sz len := by
  unfold State.range at h
  by_cases hl : len = 0
  · rw [if_pos hl] at h
    cases h
    trivial
  · rw [if_neg hl] at h
    cases a with
    | ptr b o =>
      simp only [trunc_blocks_get?] at h
      cases hb : st.blocks[b]? with
      | none => simp [hb] at h
      | some blk =>
        simp only [hb, Option.map_some] at h
        split at h
        · next hc => cases h; exact hc.1
        · cases h
    | int _ _ => cases h
    | agg _ => cases h
    | cref _ _ _ => cases h

/-- An access of the cut state is `ub`, or the original's. -/
theorem trunc_range (hfit : st.Fits sz) (a : Val) (len : Nat) :
    (st.trunc sz).range a len = none ∨ (st.trunc sz).range a len = st.range a len := by
  unfold State.range
  by_cases hl : len = 0
  · simp [hl]
  · simp only [hl, ite_false]
    cases a with
    | ptr b o =>
      simp only [trunc_blocks_get?]
      cases hb : st.blocks[b]? with
      | none => simp
      | some blk =>
        simp only [Option.map_some]
        have := (hfit b blk hb).1
        by_cases hc : o + len ≤ sz b ∧ o + len < 2 ^ 256
        · right
          rw [if_pos hc, if_pos ⟨by omega, hc.2⟩]
        · left
          rw [if_neg hc]
    | int _ _ => simp
    | agg _ => simp
    | cref _ _ _ => simp

end reads

/-! ## Writes inside the cut -/

theorem array_ext_getD {a b : Array MByte} (d : MByte) (hs : a.size = b.size)
    (h : ∀ i, a.getD i d = b.getD i d) : a = b := by
  refine Array.ext hs fun i h1 h2 => ?_
  have := h i
  simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] using this

/-- The set-loop of a write commutes with cutting the array it writes into, when it writes inside the cut. -/
theorem foldl_set_extract (o : Nat) (cs : List MByte) (arr : Array MByte) (n : Nat) (hn : n ≤ arr.size)
    (h : o + cs.length ≤ n) :
    (cs.zipIdx.foldl (fun a (c, i) => a.set! (o + i) c) (arr.extract 0 n)) =
      (cs.zipIdx.foldl (fun a (c, i) => a.set! (o + i) c) arr).extract 0 n := by
  have hsz : (arr.extract 0 n).size = n := by simp; omega
  refine array_ext_getD (.byte 0) ?_ fun i => ?_
  · simp only [foldl_set_size, Array.size_extract]
  · simp only [foldl_set_getD, getD_extract_zero, hsz, Nat.add_zero]
    by_cases hi : i < n
    · by_cases hc : o ≤ i
      · simp only [hi, hc, true_and, if_true]
        rw [if_pos (by omega)]
      · simp [hc, hi]
    · simp [hi]

theorem State.ext_of {a b : State} (hw : a.world = b.world) (hb : a.blocks = b.blocks)
    (hh : a.heapReq = b.heapReq) : a = b := by
  cases a; cases b; simp_all

section writes

variable {st : State} {sz : Nat → Nat}

/-- A write inside the cut commutes with truncation. -/
theorem trunc_write (hfit : st.Fits sz) {b o : Nat} {cs : List MByte} (h : o + cs.length ≤ sz b) :
    (st.trunc sz).write (.at b o) cs = (st.write (.at b o) cs).trunc sz := by
  refine State.ext_of rfl (Array.ext_getElem? fun b' => ?_) rfl
  rw [write_blocks_get?, trunc_blocks_get?]
  show _ = ((st.write (.at b o) cs).trunc sz).blocks[b']?
  rw [trunc_blocks_get?, write_blocks_get?]
  cases hb' : st.blocks[b']? with
  | none => rfl
  | some blk =>
    simp only [Option.map_some, Option.some.injEq]
    by_cases hbb : b' = b
    · subst hbb
      simp only [if_true]
      have := (hfit b' blk hb').2
      rw [foldl_set_extract o cs blk.bytes (sz b') this h]
    · simp [hbb]

/-- A write keeps the truncation sizes within the blocks. -/
theorem Fits.write (hfit : st.Fits sz) (r : Range) (cs : List MByte) : (st.write r cs).Fits sz := by
  cases r with
  | empty => exact hfit
  | «at» b o =>
    intro b' blk hb'
    rw [write_blocks_get?] at hb'
    cases hb : st.blocks[b']? with
    | none => simp [hb] at hb'
    | some blk0 =>
      simp only [hb, Option.map_some, Option.some.injEq] at hb'
      have := hfit b' blk0 hb
      by_cases hbb : b' = b
      · subst hbb
        simp only [if_true] at hb'
        subst hb'
        simp only [foldl_set_size]
        exact this
      · simp only [hbb, if_false] at hb'
        subst hb'
        exact this

end writes

end Fe.Sonatina.H
