import Fe.Sonatina.Cfg.MemAvail
import Fe.Sonatina.Cfg.AggFacts
import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.Cfg.RunFacts
import Fe.Sonatina.Cfg.PtrValid
import Fe.Sonatina.Cfg.ObjErase

/-!
# What a fact says about memory, and the instructions that make it (`s3/loops`, `load_store`)

`Reads structs st blk off len ty v`: a load of type `ty` from the `len` bytes at `off` of block `blk` gives `v`.  At a value type it
is `State.load` itself, whose result depends on the 32 cells and on the address words of the blocks the cells' fragments point
to; at an aggregate type it is that the cells are `v`'s (`State.loadTy_of_cells` then gives the load).  `Reads.congr`: it holds in
any state that has the same cells and the same address words, so it survives a write elsewhere and an allocation.
-/

namespace Fe.Sonatina.Cfg.MemAvail

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- A load of type `ty` from the `len` bytes at `off` of block `blk` gives `v`. -/
def Reads (structs : List (String × List Ty)) (st : H.State) (blk off len : Nat) (ty : Ty) (v : H.Val) : Prop :=
  if Ty.value ty = true then st.load blk off ty = some v
  else v.fitsIn structs ty = true ∧ st.cellsAt blk off len = v.cells

theorem mapM_val?_congr {a₁ a₂ : Nat → Nat} :
    ∀ (cs : List MByte), (∀ c ∈ cs, c.val? a₂ = c.val? a₁) → cs.mapM (fun c => c.val? a₂) = cs.mapM (fun c => c.val? a₁)
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.mapM_cons, List.mapM_cons, h c (List.mem_cons_self ..),
      mapM_val?_congr cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]

/-- What a fact reads is the same in a state with the same cells, if the cells' fragments name blocks with the same address
    words. -/
theorem Reads.congr {structs : List (String × List Ty)} {st₁ st₂ : H.State} {blk off len : Nat} {ty : Ty} {v : H.Val}
    (hw : st₂.cellsAt blk off len = st₁.cellsAt blk off len)
    (hc : ∀ c ∈ st₁.cellsAt blk off len, c.val? st₂.addrOf = c.val? st₁.addrOf)
    (hl : Ty.value ty = true → len = 32) (h : Reads structs st₁ blk off len ty v) : Reads structs st₂ blk off len ty v := by
  unfold Reads at h ⊢
  by_cases hv : Ty.value ty = true
  · rw [ite_eq_left hv] at h ⊢
    have h32 := hl hv
    subst h32
    rw [← h]
    unfold State.load
    dsimp only
    rw [hw, mapM_val?_congr _ hc]
  · rw [ite_eq_right hv] at h ⊢
    exact ⟨h.1, hw.trans h.2⟩

/-- The same where the address words are the same everywhere. -/
theorem Reads.congr_addr {structs : List (String × List Ty)} {st₁ st₂ : H.State} {blk off len : Nat} {ty : Ty} {v : H.Val}
    (hw : st₂.cellsAt blk off len = st₁.cellsAt blk off len) (ha : st₂.addrOf = st₁.addrOf)
    (hl : Ty.value ty = true → len = 32) (h : Reads structs st₁ blk off len ty v) : Reads structs st₂ blk off len ty v :=
  Reads.congr hw (fun c _ => by rw [ha]) hl h

/-- The cells of a valid state are valid. -/
theorem cellsAt_valid {st : H.State} (hm : MemValid st) (b o len : Nat) :
    ∀ c ∈ st.cellsAt b o len, c.Valid st.blocks.size := by
  intro c hc
  unfold State.cellsAt at hc
  cases hb : st.blocks[b]? with
  | none => simp [hb] at hc
  | some blk =>
    simp only [hb, List.mem_map, List.mem_range] at hc
    obtain ⟨i, -, rfl⟩ := hc
    exact getD_valid (hm b blk hb) (o + i)

/-- The same where the address words agree below the blocks of the first state, which a valid state's cells name. -/
theorem Reads.congr_valid {structs : List (String × List Ty)} {st₁ st₂ : H.State} {blk off len : Nat} {ty : Ty} {v : H.Val}
    (hm : MemValid st₁) (hw : st₂.cellsAt blk off len = st₁.cellsAt blk off len)
    (ha : ∀ b, b < st₁.blocks.size → st₂.addrOf b = st₁.addrOf b)
    (hl : Ty.value ty = true → len = 32) (h : Reads structs st₁ blk off len ty v) : Reads structs st₂ blk off len ty v :=
  Reads.congr hw (fun c hc => by
    have := cellsAt_valid hm blk off len c hc
    cases c <;> simp_all [MByte.val?, MByte.Valid]) hl h

/-- A scalar type has 32 bytes. -/
theorem sizeOf_value {structs : List (String × List Ty)} {ty : Ty} (h : Ty.value ty = true) :
    H.sizeOf structs H.sizeFuel ty = some 32 := by
  cases ty <;> simp_all [Ty.value, H.sizeOf]

/-- What a typed store of `y` leaves at its place. -/
theorem reads_write {structs : List (String × List Ty)} {st : H.State} {blk o n : Nat} {ty : Ty} {y : H.Val}
    (hb : blk < st.blocks.size) (hsz : o + n ≤ st.blocks[blk].bytes.size)
    (hn : H.sizeOf structs H.sizeFuel ty = some n)
    (hfit : (Ty.value ty = true ∧ y.fits ty = true) ∨ (Ty.value ty = false ∧ Ty.hType structs H.sizeFuel ty = true ∧
      y.fitsIn structs ty = true)) :
    Reads structs (st.write (.at blk o) y.cells) blk o n ty y := by
  unfold Reads
  rcases hfit with ⟨hv, hf⟩ | ⟨hv, hh, hf⟩
  · rw [ite_eq_left hv]
    rw [sizeOf_value hv] at hn
    obtain rfl : 32 = n := Option.some.inj hn
    exact load_write_cells st hb hsz hf hv
  · rw [ite_eq_right (by simp [hv])]
    refine ⟨hf, ?_⟩
    have hlen := Val.fitsIn_cells_length structs H.sizeFuel ty y n hh hn hf
    have := cellsAt_write_self st hb y.cells (by rw [hlen]; exact hsz)
    rwa [hlen] at this

/-- The load of a value type at the place gives the value (`Reads`). -/
theorem reads_of_load {structs : List (String × List Ty)} {st : H.State} {blk off : Nat} {ty : Ty} {v : H.Val}
    (hv : Ty.value ty = true) (h : st.load blk off ty = some v) : Reads structs st blk off 32 ty v := by
  unfold Reads
  rw [ite_eq_left hv]
  exact h

/-! ## The instructions -/

/-- A typed store that gives a state: the address and value operands, the range written, and what the value fits. -/
theorem stepInst_mstore_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {a v : Operand} {ty : Ty}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.mstore a v ty)) = .ok vals st') :
    ∃ x y n r, H.evalOp e a = some x ∧ x.isScalar = true ∧ H.evalOp e v = some y ∧ vals = [] ∧
      H.sizeOf c.structs H.sizeFuel ty = some n ∧ st.range x n = some r ∧ st' = st.write r y.cells ∧
      ((Ty.value ty = true ∧ y.fits ty = true) ∨
        (Ty.value ty = false ∧ Ty.hType c.structs H.sizeFuel ty = true ∧ y.fitsIn c.structs ty = true)) := by
  unfold H.stepInst at h
  simp only at h
  cases hx : H.evalOp e a with
  | none => simp [hx] at h
  | some x =>
  cases hsx : x.isScalar
  · simp [hx, hsx] at h
  cases hy : H.evalOp e v with
  | none => simp [hx, hsx, hy] at h
  | some y =>
  cases hv : Ty.value ty
  · cases hh : Ty.hType c.structs H.sizeFuel ty
    · simp [hx, hsx, hy, hv, hh] at h
    cases hf : y.fitsIn c.structs ty
    · simp [hx, hsx, hy, hv, hh, hf] at h
    cases hs : H.sizeOf c.structs H.sizeFuel ty with
    | none => simp [hx, hsx, hy, hv, hh, hf, hs] at h
    | some n =>
      cases hr : st.range x n with
      | none => simp [hx, hsx, hy, hv, hh, hf, hs, hr] at h
      | some r =>
        simp [hx, hsx, hy, hv, hh, hf, hs, hr] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨x, y, n, r, rfl, hsx, rfl, rfl, rfl, hr, rfl, Or.inr ⟨rfl, rfl, hf⟩⟩
  · cases hf : y.fits ty
    · simp [hx, hsx, hy, hv, hf] at h
    cases hr : st.range x 32 with
    | none => simp [hx, hsx, hy, hv, hf, hr] at h
    | some r =>
      simp [hx, hsx, hy, hv, hf, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨x, y, 32, r, rfl, hsx, rfl, rfl, sizeOf_value hv, hr, rfl, Or.inl ⟨rfl, hf⟩⟩

/-- A range of a positive length is not empty. -/
theorem range_ne_empty {st : H.State} {x : H.Val} {n : Nat} (hn : 0 < n) : st.range x n ≠ some .empty := by
  intro h
  unfold State.range at h
  rw [ite_eq_right (by omega)] at h
  cases x with
  | ptr b o =>
    dsimp only at h
    cases hb : st.blocks[b]? with
    | none => simp [hb] at h
    | some blk =>
      simp only [hb] at h
      split at h <;> simp at h
  | int _ _ => simp at h
  | agg _ => simp at h
  | cref _ _ _ => simp at h

/-- A typed load that gives a state: the state is unchanged, the address, and what is read. -/
theorem stepInst_mload_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {a : Operand} {ty : Ty}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.mload a ty)) = .ok vals st') :
    ∃ x v n, H.evalOp e a = some x ∧ st' = st ∧ vals = [v] ∧ H.sizeOf c.structs H.sizeFuel ty = some n ∧
      (Ty.value ty = true → n = 32 ∧ ∃ blk o, st.range x 32 = some (.at blk o) ∧ st.load blk o ty = some v) ∧
      (Ty.value ty = false → Ty.hType c.structs H.sizeFuel ty = true ∧
        (0 < n → ∃ blk o m, st.range x n = some (.at blk o) ∧ st.loadTy c.structs blk H.sizeFuel o ty = some (v, m))) := by
  unfold H.stepInst at h
  simp only at h
  cases hx : H.evalOp e a with
  | none => simp [hx] at h
  | some x =>
  cases hsx : x.isScalar
  · simp [hx, hsx] at h
  cases hv : Ty.value ty
  · cases hh : Ty.hType c.structs H.sizeFuel ty
    · simp [hx, hsx, hv, hh] at h
    cases hs : H.sizeOf c.structs H.sizeFuel ty with
    | none => simp [hx, hsx, hv, hh, hs] at h
    | some n =>
      cases hr : st.range x n with
      | none => simp [hx, hsx, hv, hh, hs, hr] at h
      | some r =>
        cases r with
        | empty =>
          simp only [hx, hsx, hv, hh, hs, hr] at h
          cases hz : Val.zeroOf c.structs H.sizeFuel ty <;> simp [hz] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨x, _, n, rfl, rfl, rfl, rfl, fun h => by simp at h, fun _ => ⟨rfl, fun hn => ?_⟩⟩
          exact absurd hr (range_ne_empty hn)
        | «at» blk o =>
          cases hl : st.loadTy c.structs blk H.sizeFuel o ty with
          | none => simp [hx, hsx, hv, hh, hs, hr, hl] at h
          | some p =>
            obtain ⟨v, m⟩ := p
            simp [hx, hsx, hv, hh, hs, hr, hl] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨x, v, n, rfl, rfl, rfl, rfl, fun h => by simp at h, fun _ => ⟨rfl, fun _ => ⟨blk, o, m, hr, hl⟩⟩⟩
  · cases hr : st.range x 32 with
    | none => simp [hx, hsx, hv, hr] at h
    | some r =>
      cases r with
      | empty => simp [hx, hsx, hv, hr] at h
      | «at» blk o =>
        cases hl : st.load blk o ty with
        | none => simp [hx, hsx, hv, hr, hl] at h
        | some v =>
          simp [hx, hsx, hv, hr, hl] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨x, v, 32, rfl, rfl, rfl, sizeOf_value hv, fun _ => ⟨rfl, blk, o, hr, hl⟩, fun h => by simp at h⟩

/-- An object store that gives a state: what a typed store gives (`stepInst_mstore_ok`). -/
theorem stepInst_objStore_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {a v : Operand} {ty : Ty}
    {vals : List H.Val} (h : H.stepInst c I e st (.objStore ty a v) = .ok vals st') :
    ∃ x y n r, H.evalOp e a = some x ∧ x.isScalar = true ∧ H.evalOp e v = some y ∧ vals = [] ∧
      H.sizeOf c.structs H.sizeFuel ty = some n ∧ st.range x n = some r ∧ st' = st.write r y.cells ∧
      ((Ty.value ty = true ∧ y.fits ty = true) ∨
        (Ty.value ty = false ∧ Ty.hType c.structs H.sizeFuel ty = true ∧ y.fitsIn c.structs ty = true)) := by
  unfold H.stepInst at h
  simp only at h
  cases hx : H.evalOp e a with
  | none => simp [hx] at h
  | some x =>
  cases hsx : x.isScalar
  · simp [hx, hsx] at h
  cases hy : H.evalOp e v with
  | none => simp [hx, hsx, hy] at h
  | some y =>
  cases hh : Ty.hType c.structs H.sizeFuel ty
  · simp [hx, hsx, hy, hh] at h
  cases hf : y.fitsIn c.structs ty
  · simp [hx, hsx, hy, hh, hf] at h
  cases hs : H.sizeOf c.structs H.sizeFuel ty with
  | none => simp [hx, hsx, hy, hh, hf, hs] at h
  | some n =>
    cases hr : st.range x n with
    | none => simp [hx, hsx, hy, hh, hf, hs, hr] at h
    | some r =>
      simp [hx, hsx, hy, hh, hf, hs, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨x, y, n, r, rfl, hsx, rfl, rfl, rfl, hr, rfl, ?_⟩
      cases hv : Ty.value ty
      · exact .inr ⟨rfl, rfl, hf⟩
      · exact .inl ⟨rfl, by rwa [Val.fitsIn_eq_fits_of_value hv] at hf⟩

/-- A typed store, `mstore` or `obj.store`, that gives a state. -/
theorem stepInst_store_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {i : HInst} {a v : Operand}
    {ty : Ty} {vals : List H.Val} (hi : i = .base (.mstore a v ty) ∨ i = .objStore ty a v)
    (h : H.stepInst c I e st i = .ok vals st') :
    ∃ x y n r, H.evalOp e a = some x ∧ x.isScalar = true ∧ H.evalOp e v = some y ∧ vals = [] ∧
      H.sizeOf c.structs H.sizeFuel ty = some n ∧ st.range x n = some r ∧ st' = st.write r y.cells ∧
      ((Ty.value ty = true ∧ y.fits ty = true) ∨
        (Ty.value ty = false ∧ Ty.hType c.structs H.sizeFuel ty = true ∧ y.fitsIn c.structs ty = true)) := by
  rcases hi with rfl | rfl
  · exact stepInst_mstore_ok h
  · exact stepInst_objStore_ok h

/-- The range of a pointer: its block and offset, and the bounds the range check gives. -/
theorem range_ptr {st : H.State} {b o n : Nat} {r : H.Range} (h : st.range (.ptr b o) n = some r) (hn : 0 < n) :
    r = .at b o ∧ ∃ blk, st.blocks[b]? = some blk ∧ o + n ≤ blk.size ∧ o + n < 2 ^ 256 := by
  unfold State.range at h
  rw [ite_eq_right (by omega)] at h
  dsimp only at h
  cases hb : st.blocks[b]? with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb] at h
    split at h
    · next hc =>
      obtain rfl := Option.some.inj h
      exact ⟨rfl, blk, rfl, hc.1, hc.2⟩
    · cases h

/-- An object load at a type of H that gives a value: the state is unchanged, and the address and what is read. -/
theorem stepInst_objLoad_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {a : Operand} {ty : Ty}
    {vals : List H.Val} (hh : Ty.hType c.structs H.sizeFuel ty = true)
    (h : H.stepInst c I e st (.objLoad ty a) = .ok vals st') :
    ∃ x v n, H.evalOp e a = some x ∧ st' = st ∧ vals = [v] ∧ H.sizeOf c.structs H.sizeFuel ty = some n ∧
      (0 < n → ∃ blk o m, st.range x n = some (.at blk o) ∧ st.loadTy c.structs blk H.sizeFuel o ty = some (v, m)) := by
  unfold H.stepInst at h
  simp only at h
  cases hx : H.evalOp e a with
  | none => simp [hx] at h
  | some x =>
  cases hsx : x.isScalar
  · simp [hx, hsx] at h
  cases hs : H.sizeOf c.structs H.sizeFuel ty with
  | none => simp [hx, hsx, hh, hs] at h
  | some n =>
    cases hr : st.range x n with
    | none => simp [hx, hsx, hh, hs, hr] at h
    | some r =>
      cases r with
      | empty =>
        simp only [hx, hsx, hh, hs, hr, ite_true] at h
        cases hz : Val.zeroOf c.structs H.sizeFuel ty <;> simp [hz] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨x, _, n, rfl, rfl, rfl, rfl, fun hn => absurd hr (range_ne_empty hn)⟩
      | «at» blk o =>
        cases hw : (st.cellsAt blk o n).all MByte.written
        · simp [hx, hsx, hh, hs, hr, hw] at h
        · cases hl : st.loadTy c.structs blk H.sizeFuel o ty with
          | none => simp [hx, hsx, hh, hs, hr, hw, hl] at h
          | some p =>
            obtain ⟨v, m⟩ := p
            simp [hx, hsx, hh, hs, hr, hw, hl] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨x, v, n, rfl, rfl, rfl, rfl, fun _ => ⟨blk, o, m, hr, hl⟩⟩

/-- A typed load, `mload` or `obj.load`, at a type of H that gives a value: the state is unchanged, and the address and what
    is read. -/
theorem stepInst_load_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {i : HInst} {a : Operand} {ty : Ty}
    {vals : List H.Val} (hi : i = .base (.mload a ty) ∨ i = .objLoad ty a) (hh : Ty.hType c.structs H.sizeFuel ty = true)
    (h : H.stepInst c I e st i = .ok vals st') :
    ∃ x v n, H.evalOp e a = some x ∧ st' = st ∧ vals = [v] ∧ H.sizeOf c.structs H.sizeFuel ty = some n ∧
      (Ty.value ty = true → n = 32 ∧ ∃ blk o, st.range x 32 = some (.at blk o) ∧ st.load blk o ty = some v) ∧
      (Ty.value ty = false →
        (0 < n → ∃ blk o m, st.range x n = some (.at blk o) ∧ st.loadTy c.structs blk H.sizeFuel o ty = some (v, m))) := by
  rcases hi with rfl | rfl
  · obtain ⟨x, v, n, hx, hst, hv, hn, h1, h2⟩ := stepInst_mload_ok h
    exact ⟨x, v, n, hx, hst, hv, hn, h1, fun hf => (h2 hf).2⟩
  · obtain ⟨x, v, n, hx, hst, hv, hn, h1⟩ := stepInst_objLoad_ok hh h
    refine ⟨x, v, n, hx, hst, hv, hn, fun hval => ?_, fun _ => h1⟩
    have h32 : n = 32 := by
      rw [sizeOf_value hval] at hn
      exact (Option.some.inj hn).symm
    subst h32
    obtain ⟨blk, o, m, hr, hl⟩ := h1 (by omega)
    rw [State.loadTy_value c.structs st blk H.sizeFuel o hval] at hl
    obtain ⟨w, hw, hwm⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨rfl, -⟩ := Prod.mk.inj hwm
    exact ⟨rfl, blk, o, hr, hw⟩

/-- A block with its size and its cells' count equal. -/
theorem dims_blocks {st : H.State} {b m : Nat} (h : st.dims b = some (m, m)) :
    ∃ blk, st.blocks[b]? = some blk ∧ blk.size = m ∧ blk.bytes.size = m := by
  unfold State.dims at h
  cases hb : st.blocks[b]? with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨blk, rfl, h.1, h.2⟩

/-! ## Instructions that write no block -/

/-- The result of an instruction keeps the blocks of the state. -/
def _root_.Fe.Sonatina.H.IRes.Blocks (st : H.State) : IRes → Prop
  | .ok _ st₁ => st₁.blocks = st.blocks
  | _ => True

theorem liftFe_blocks {α : Type} (I : ExecutionEnv) (st : H.State) (m : FeM α) (k : α → H.State → IRes)
    (hk : ∀ a w, (k a { st with world := w }).Blocks st) : (liftFe I st m k).Blocks st := by
  unfold liftFe
  split
  · trivial
  · trivial
  · next a w _ => exact hk a w

/-- An EVM operation that touches no memory keeps the blocks. -/
theorem evmH_blocks_memFree (I : ExecutionEnv) (st : H.State) (op : EvmOp) (args : List H.Val) (h : op.memFree = true) :
    (evmH I st op args).Blocks st := by
  unfold evmH
  dsimp only
  split
  · trivial
  · refine liftFe_blocks I st _ _ fun vals w => ?_
    split
    · exact rfl
    · trivial

/-- An instruction `writeFree` accepts, other than an allocation, keeps the blocks. -/
theorem stepInst_blocks (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) {i : HInst}
    (hw : writeFree i = true) : (H.stepInst c I env st i).Blocks st := by
  cases i with
  | base i =>
    cases i with
    | evm op args =>
      simp only [writeFree] at hw
      unfold H.stepInst
      dsimp only
      split
      · next vs _ =>
        split
        · exact evmH_blocks_memFree I st op vs hw
        · trivial
      · trivial
    | _ =>
      first
      | (simp [writeFree] at hw; done)
      | (unfold H.stepInst; dsimp only; repeat' first | exact trivial | exact rfl | split)
  | _ =>
    first
    | (simp [writeFree] at hw; done)
    | (unfold H.stepInst; dsimp only; repeat' first | exact trivial | exact rfl | split)

end Fe.Sonatina.Cfg.MemAvail
