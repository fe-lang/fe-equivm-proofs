import Fe.Sonatina.Cfg.InjHeap
import Fe.Sonatina.H.RunFacts
import Fe.Sonatina.H.MemoryFacts
import Fe.Sonatina.Cfg.AggFactsV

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
theorem State.Fits.write (hfit : st.Fits sz) (r : Range) (cs : List MByte) : (st.write r cs).Fits sz := by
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

/-! ## Allocation, and a step that keeps the blocks -/

section alloc

variable {st : State} {sz : Nat → Nat}

/-- The sizes extended with the size of the next block. -/
def szPush (st : State) (sz : Nat → Nat) (n : Nat) : Nat → Nat := fun b => if b = st.blocks.size then n else sz b

/-- A new block of `n` bytes, cut at once to `m ≤ n`: the block of `m` bytes the first `m` fresh bytes make. -/
theorem trunc_alloc_cut (k : BlockKind) (n m a : Nat) (fresh : List UInt8) (hf : fresh.length = n) (hm : m ≤ n) :
    (st.alloc k n a fresh).trunc (szPush st sz m) = (st.trunc sz).alloc k m a (fresh.take m) := by
  refine State.ext_of rfl (Array.ext_getElem? fun b' => ?_) rfl
  rw [trunc_blocks_get?, alloc_get?]
  show _ = ((st.trunc sz).alloc k m a (fresh.take m)).blocks[b']?
  rw [alloc_get?, trunc_blocks_size]
  by_cases hb : b' = st.blocks.size
  · subst hb
    simp only [if_true, Option.map_some, szPush]
    have h1 : ((fresh.map MByte.byte).toArray.extract 0 m) = ((fresh.take m).map MByte.byte).toArray := by
      apply Array.ext_getElem?
      intro i
      simp only [Array.getElem?_extract, List.getElem?_toArray, List.getElem?_map, List.getElem?_take]
      by_cases hi : i < m
      · simp [hi, hm, hf]
      · simp [hi]
    simp [h1]
  · simp only [hb, if_false, szPush, trunc_blocks_get?]

theorem trunc_alloc (k : BlockKind) (n a : Nat) (fresh : List UInt8) (hf : fresh.length = n) :
    (st.alloc k n a fresh).trunc (szPush st sz n) = (st.trunc sz).alloc k n a fresh := by
  rw [trunc_alloc_cut k n n a fresh hf (Nat.le_refl n), List.take_of_length_le (by omega)]

theorem trunc_allocObj (n a : Nat) (fresh : List UInt8) (hf : fresh.length = n) :
    (st.allocObj n a fresh).trunc (szPush st sz n) = (st.trunc sz).allocObj n a fresh := by
  refine State.ext_of rfl (Array.ext_getElem? fun b' => ?_) rfl
  rw [trunc_blocks_get?, allocObj_get?]
  show _ = ((st.trunc sz).allocObj n a fresh).blocks[b']?
  rw [allocObj_get?, trunc_blocks_size]
  by_cases hb : b' = st.blocks.size
  · subst hb
    simp only [if_true, Option.map_some, szPush]
    have : (fresh.map MByte.unw).toArray.extract 0 n = (fresh.map MByte.unw).toArray := by
      apply Array.extract_eq_self_of_le
      simp [hf]
    simp [this]
  · simp only [hb, if_false, szPush, trunc_blocks_get?]

theorem State.Fits.alloc (hfit : st.Fits sz) (k : BlockKind) (n a : Nat) (fresh : List UInt8) (hf : fresh.length = n) :
    (st.alloc k n a fresh).Fits (szPush st sz n) := by
  intro b blk hb
  rw [alloc_get?] at hb
  by_cases hbb : b = st.blocks.size
  · simp only [hbb, if_true, Option.some.injEq] at hb
    subst hb
    simp [szPush, hbb, hf]
  · simp only [hbb, if_false] at hb
    simp only [szPush, hbb, if_false]
    exact hfit b blk hb

theorem State.Fits.alloc_cut (hfit : st.Fits sz) (k : BlockKind) (n m a : Nat) (fresh : List UInt8)
    (hf : fresh.length = n) (hm : m ≤ n) : (st.alloc k n a fresh).Fits (szPush st sz m) := by
  intro b blk hb
  rw [alloc_get?] at hb
  by_cases hbb : b = st.blocks.size
  · simp only [hbb, if_true, Option.some.injEq] at hb
    subst hb
    simp [szPush, hbb, hf, hm]
  · simp only [hbb, if_false] at hb
    simp only [szPush, hbb, if_false]
    exact hfit b blk hb

theorem State.Fits.allocObj (hfit : st.Fits sz) (n a : Nat) (fresh : List UInt8) (hf : fresh.length = n) :
    (st.allocObj n a fresh).Fits (szPush st sz n) := by
  intro b blk hb
  rw [allocObj_get?] at hb
  by_cases hbb : b = st.blocks.size
  · simp only [hbb, if_true, Option.some.injEq] at hb
    subst hb
    simp [szPush, hbb, hf]
  · simp only [hbb, if_false] at hb
    simp only [szPush, hbb, if_false]
    exact hfit b blk hb

/-- A state with the same number of blocks and the same sizes in each keeps the cut. -/
theorem State.Fits.of_ext (hfit : st.Fits sz) {st₁ : State} (hext : st.Ext st₁)
    (hsz : st₁.blocks.size = st.blocks.size) : st₁.Fits sz := by
  intro b blk hb
  have hb' : b < st.blocks.size := by
    have := (Array.getElem?_eq_some_iff.mp hb).1
    omega
  have hd := hext.dims b hb'
  obtain ⟨blk0, hb0⟩ : ∃ blk0, st.blocks[b]? = some blk0 := ⟨_, Array.getElem?_eq_getElem hb'⟩
  have := hfit b blk0 hb0
  simp only [State.dims, hb, hb0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
  rw [hd.1, hd.2]
  exact this

end alloc

/-! ## Typed loads read only the cells of their type -/

/-- Two states that agree on the address words and on the cells of block `b` below `N`. -/
structure Agree (b N : Nat) (X Y : State) : Prop where
  addr : X.addrOf = Y.addrOf
  cells : ∀ o len, o + len ≤ N → X.cellsAt b o len = Y.cellsAt b o len

theorem Agree.load {b N : Nat} {X Y : State} (h : Agree b N X Y) {o : Nat} (ty : Ty) (ho : o + 32 ≤ N) :
    X.load b o ty = Y.load b o ty := by
  unfold State.load
  rw [h.cells o 32 ho, h.addr]

theorem Agree.trunc {sz : Nat → Nat} (b : Nat) (X : State) : Agree b (sz b) (X.trunc sz) X where
  addr := trunc_addrOf
  cells := fun _ _ h => trunc_cellsAt h

/-- The fields loaded one after the other, from two states that agree on the cells they span. -/
theorem foldl_loadTy_agree (structs : List (String × List Ty)) (fuel : Nat) {X Y : State} {b N o : Nat}
    (ih : ∀ (t : Ty) (o' n' : Nat), sizeOf structs fuel t = some n' → o' + n' ≤ N →
      X.loadTy structs b fuel o' t = Y.loadTy structs b fuel o' t ∧
        ∀ v m, X.loadTy structs b fuel o' t = some (v, m) → m = n') :
    ∀ (tys : List Ty) (done : List Val) (a n₀ : Nat),
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some n₀ → o + n₀ ≤ N →
      tys.foldlM (fun (acc : List Val × Nat) t => do
          let (v, m) ← X.loadTy structs b fuel (o + acc.2) t
          return (acc.1 ++ [v], acc.2 + m)) (done, a) =
        tys.foldlM (fun (acc : List Val × Nat) t => do
          let (v, m) ← Y.loadTy structs b fuel (o + acc.2) t
          return (acc.1 ++ [v], acc.2 + m)) (done, a) ∧
      ∀ res, tys.foldlM (fun (acc : List Val × Nat) t => do
          let (v, m) ← X.loadTy structs b fuel (o + acc.2) t
          return (acc.1 ++ [v], acc.2 + m)) (done, a) = some res → res.2 = n₀
  | [], done, a, n₀, hs, hb => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hs
    refine ⟨rfl, fun res h => ?_⟩
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact hs
  | t :: tys, done, a, n₀, hs, hb => by
    simp only [List.foldlM_cons] at hs ⊢
    cases hso : sizeOf structs fuel t with
    | none => simp [hso] at hs
    | some s =>
      have e : ((fun x => a + x) <$> some s : Option Nat) = some (a + s) := rfl
      simp only [hso, e, some_bind'] at hs
      have hle := foldlM_sizeOf_le structs fuel tys (a + s) n₀ hs
      obtain ⟨h1, h2⟩ := ih t (o + a) s hso (by omega)
      rw [← h1]
      cases hl : X.loadTy structs b fuel (o + a) t with
      | none => simp
      | some r =>
        obtain ⟨v, m⟩ := r
        have hm : m = s := h2 v m hl
        subst hm
        simp only [some_bind', Option.pure_def]
        exact foldl_loadTy_agree structs fuel ih tys (done ++ [v]) (a + m) n₀ hs hb

/-- A typed load of a type that fits below `N` is the same in two states that agree below `N`, and spans
    the size of the type. -/
theorem State.loadTy_agree (structs : List (String × List Ty)) {X Y : State} {b N : Nat}
    (hA : Agree b N X Y) :
    ∀ (fuel : Nat) (ty : Ty) (o n : Nat), sizeOf structs fuel ty = some n → o + n ≤ N →
      X.loadTy structs b fuel o ty = Y.loadTy structs b fuel o ty ∧
        ∀ v m, X.loadTy structs b fuel o ty = some (v, m) → m = n
  | fuel, .int k, o, n, hs, hb => by
    simp only [sizeOf, Option.some.injEq] at hs
    subst hs
    refine ⟨?_, fun v m h => ?_⟩
    · simp only [State.loadTy, hA.load (.int k) hb]
    · simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | fuel, .ptr p, o, n, hs, hb => by
    simp only [sizeOf, Option.some.injEq] at hs
    subst hs
    refine ⟨?_, fun v m h => ?_⟩
    · simp only [State.loadTy, hA.load (.ptr p) hb]
    · simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | fuel, .objRef p, o, n, hs, hb => by
    simp only [sizeOf, Option.some.injEq] at hs
    subst hs
    refine ⟨?_, fun v m h => ?_⟩
    · simp only [State.loadTy, hA.load (.objRef p) hb]
    · simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | 0, .struct _, _, _, hs, _ | 0, .array _ _, _, _, hs, _ | 0, .unit, _, _, hs, _
  | 0, .constRef _, _, _, hs, _ | 0, .enum _, _, _, hs, _ => by
    first | (simp [sizeOf] at hs) | skip
    all_goals (exact ⟨by simp [State.loadTy], fun v m h => by simp [State.loadTy] at h⟩)
  | _ + 1, .unit, _, _, _, _ | _ + 1, .constRef _, _, _, _, _ | _ + 1, .enum _, _, _, _, _ => by
    exact ⟨by simp [State.loadTy, Ty.fieldTys], fun v m h => by simp [State.loadTy, Ty.fieldTys] at h⟩
  | fuel + 1, .struct name, o, n, hs, hb => by
    have ih := fun t o' n' h1 h2 => State.loadTy_agree structs hA fuel t o' n' h1 h2
    simp only [sizeOf] at hs
    cases hl : structs.lookup name with
    | none => simp [hl] at hs
    | some tys =>
      simp only [hl, some_bind'] at hs
      obtain ⟨h1, h2⟩ := foldl_loadTy_agree structs fuel ih tys [] 0 n hs (by omega)
      refine ⟨?_, fun v m h => ?_⟩
      · simp only [State.loadTy, Ty.fieldTys, hl, some_bind', h1]
      · simp only [State.loadTy, Ty.fieldTys, hl, some_bind'] at h
        obtain ⟨res, hres, hv⟩ := Option.bind_eq_some_iff.mp h
        have hv' : Val.agg res.1 = v ∧ res.2 = m := by simpa using hv
        obtain ⟨-, rfl⟩ := hv'
        exact h2 res hres
  | fuel + 1, .array elem len, o, n, hs, hb => by
    have ih := fun t o' n' h1 h2 => State.loadTy_agree structs hA fuel t o' n' h1 h2
    simp only [sizeOf] at hs
    cases hso : sizeOf structs fuel elem with
    | none => simp [hso] at hs
    | some s =>
      simp only [hso, Option.map_some, Option.some.injEq] at hs
      subst hs
      have hsz := foldlM_sizeOf_replicate structs fuel hso len 0
      rw [Nat.zero_add] at hsz
      obtain ⟨h1, h2⟩ := foldl_loadTy_agree structs fuel ih (List.replicate len elem) [] 0 (len * s) hsz
        (by omega)
      refine ⟨?_, fun v m h => ?_⟩
      · simp only [State.loadTy, Ty.fieldTys, some_bind', h1]
      · simp only [State.loadTy, Ty.fieldTys, some_bind'] at h
        obtain ⟨res, hres, hv⟩ := Option.bind_eq_some_iff.mp h
        have hv' : Val.agg res.1 = v ∧ res.2 = m := by simpa using hv
        obtain ⟨-, rfl⟩ := hv'
        have := h2 res hres
        omega

/-- The fields loaded (`loadV`) one after the other, from two states that agree on the cells they span. -/
theorem foldl_loadV_agree (structs : List (String × List Ty)) (fuel : Nat) {X Y : State} {b N o : Nat}
    (hspan : ∀ (t : Ty) (o' : Nat) (v : Val) (m n' : Nat), X.loadV structs b fuel o' t = some (v, m) →
      sizeOf structs fuel t = some n' → m = n')
    (ih : ∀ (t : Ty) (o' n' : Nat), Ty.vType structs fuel t = true → sizeOf structs fuel t = some n' →
      o' + n' ≤ N → X.loadV structs b fuel o' t = Y.loadV structs b fuel o' t) :
    ∀ (tys : List Ty) (done : List Val) (a n₀ : Nat), tys.all (Ty.vType structs fuel) = true →
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some n₀ → o + n₀ ≤ N →
      tys.foldlM (fun (acc : List Val × Nat) t => do
          let (v, m) ← X.loadV structs b fuel (o + acc.2) t
          return (acc.1 ++ [v], acc.2 + m)) (done, a) =
        tys.foldlM (fun (acc : List Val × Nat) t => do
          let (v, m) ← Y.loadV structs b fuel (o + acc.2) t
          return (acc.1 ++ [v], acc.2 + m)) (done, a)
  | [], done, a, n₀, _, _, _ => rfl
  | t :: tys, done, a, n₀, hv, hs, hb => by
    simp only [List.foldlM_cons] at hs ⊢
    simp only [List.all_cons, Bool.and_eq_true] at hv
    cases hso : sizeOf structs fuel t with
    | none => simp [hso] at hs
    | some s =>
      have e : ((fun x => a + x) <$> some s : Option Nat) = some (a + s) := rfl
      simp only [hso, e, some_bind'] at hs
      have hle := foldlM_sizeOf_le structs fuel tys (a + s) n₀ hs
      have h1 := ih t (o + a) s hv.1 hso (by omega)
      rw [← h1]
      cases hl : X.loadV structs b fuel (o + a) t with
      | none => simp
      | some r =>
        obtain ⟨v, m⟩ := r
        have hm : m = s := hspan t (o + a) v m s hl hso
        subst hm
        simp only [some_bind', Option.pure_def]
        exact foldl_loadV_agree structs fuel hspan ih tys (done ++ [v]) (a + m) n₀ hv.2 hs hb

/-- A typed load of a type of H's values that fits below `N` is the same in two states that agree below `N`. -/
theorem State.loadV_agree (structs : List (String × List Ty)) {X Y : State} {b N : Nat}
    (hA : Agree b N X Y) :
    ∀ (fuel : Nat) (ty : Ty) (o n : Nat), Ty.vType structs fuel ty = true → sizeOf structs fuel ty = some n →
      o + n ≤ N → X.loadV structs b fuel o ty = Y.loadV structs b fuel o ty
  | fuel, .int k, o, n, hv, hs, hb => by
    simp only [sizeOf, Option.some.injEq] at hs
    subst hs
    simp only [State.loadV, hA.cells o 32 hb, hA.load (.int k) hb]
  | fuel, .ptr p, o, n, hv, hs, hb => by
    simp only [sizeOf, Option.some.injEq] at hs
    subst hs
    simp only [State.loadV, hA.cells o 32 hb, hA.load (.ptr p) hb]
  | fuel, .objRef p, o, n, hv, hs, hb => by
    simp only [sizeOf, Option.some.injEq] at hs
    subst hs
    simp only [State.loadV, hA.cells o 32 hb, hA.load (.objRef p) hb]
  | 0, .struct _, _, _, hv, _, _ | 0, .array _ _, _, _, hv, _, _ | 0, .unit, _, _, hv, _, _
  | 0, .constRef _, _, _, hv, _, _ | 0, .enum _, _, _, hv, _, _ => by simp [Ty.vType] at hv
  | _ + 1, .unit, _, _, _, _, _ | _ + 1, .constRef _, _, _, _, _, _ => by
    simp [State.loadV, Ty.fieldTys]
  | fuel + 1, .struct name, o, n, hv, hs, hb => by
    have ih := fun t o' n' h1 h2 h3 => State.loadV_agree structs hA fuel t o' n' h1 h2 h3
    simp only [sizeOf] at hs
    simp only [Ty.vType] at hv
    cases hl : structs.lookup name with
    | none => simp [hl] at hs
    | some tys =>
      simp only [hl, some_bind'] at hs hv
      have := foldl_loadV_agree structs fuel (X := X) (Y := Y)
        (fun t o' v m n' h1 h2 => State.loadV_size structs X b fuel t o' v m n' h1 h2) ih tys [] 0 n
        hv hs (by omega)
      simp only [State.loadV, Ty.fieldTys, hl, some_bind', this]
  | fuel + 1, .array elem len, o, n, hv, hs, hb => by
    have ih := fun t o' n' h1 h2 h3 => State.loadV_agree structs hA fuel t o' n' h1 h2 h3
    simp only [sizeOf] at hs
    simp only [Ty.vType] at hv
    cases hso : sizeOf structs fuel elem with
    | none => simp [hso] at hs
    | some s =>
      simp only [hso, Option.map_some, Option.some.injEq] at hs
      subst hs
      have hsz := foldlM_sizeOf_replicate structs fuel hso len 0
      rw [Nat.zero_add] at hsz
      have := foldl_loadV_agree structs fuel (X := X) (Y := Y)
        (fun t o' v m n' h1 h2 => State.loadV_size structs X b fuel t o' v m n' h1 h2) ih
        (List.replicate len elem) [] 0 (len * s) (by simp [List.all_replicate, hv]) hsz (by omega)
      simp only [State.loadV, Ty.fieldTys, some_bind', this]
  | fuel + 1, .enum name, o, n, hv, hs, hb => by
    have ih := fun t o' n' h1 h2 h3 => State.loadV_agree structs hA fuel t o' n' h1 h2 h3
    obtain ⟨tb, vs, sizes, he, hm, hn⟩ := sizeOf_enum_spec hs
    have hvs : ∀ x ∈ vs, Ty.vType structs fuel x = true := by
      simp only [Ty.vType, he, List.all_eq_true] at hv
      exact hv
    have htb : Ty.vType structs fuel (.int tb) = true := by
      simpa [Ty.vType, (enumEntry_spec he).2.2.1] using tagBits_mem vs.length
    have htag := ih (.int tb) o 32 htb (by simp [sizeOf]) (by omega)
    simp only [State.loadV_enum, he, some_bind', htag]
    cases hY : Y.loadV structs b fuel o (.int tb) with
    | none => simp
    | some r =>
      obtain ⟨tag, m0⟩ := r
      simp only [some_bind']
      cases tag with
      | ptr _ _ | agg _ | cref _ _ _ => rfl
      | int bits t =>
        by_cases ht : t < vs.length
        · simp only [ht, ↓reduceIte]
          cases hl : structs.lookup (variantName name t) with
          | none => rfl
          | some tys =>
            simp only [hl, some_bind']
            obtain ⟨f, s, hf, hvt, hsum, hle⟩ := enum_variant he ht hl hvs hm
            subst hf
            have hsum' := foldlM_sizeOf_mono structs f (f + 1)
              (fun t n h => sizeOf_mono structs f t n (f + 1) (by omega) h) tys 0 s hsum
            have hvt' : tys.all (Ty.vType structs (f + 1)) = true := by
              simp only [List.all_eq_true]
              exact fun x hx => Ty.vType_mono structs f x (f + 1) (by omega) (hvt x hx)
            have := foldl_loadV_agree structs (f + 1) (X := X) (Y := Y) (o := o + 32)
              (fun t o' v m n' h1 h2 => State.loadV_size structs X b (f + 1) t o' v m n' h1 h2) ih
              tys [] 0 s hvt' hsum' (by omega)
            simp only [this]
        · simp only [ht, ↓reduceIte]

end Fe.Sonatina.H
