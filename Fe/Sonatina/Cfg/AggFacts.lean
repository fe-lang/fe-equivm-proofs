import Fe.Sonatina.Cfg.InjW

/-!
# Facts about aggregates in memory

What a proof about the memory legalization (aggregate values to memory slots) needs of `Val.cells`,
`Val.zeroOf`, `sizeOf` and `State.loadTy` (`H/Value.lean`, `H/Memory.lean`):

- `Val.fitsIn_cells_length`: a value of a type of H's values has as many cells as the type's
  `sizeOf`, so the range `mstore` checks is the range it writes.
- `Val.zeroOf_cells`: the cells of `zero.T` are `sizeOf T` zero bytes, the bytes `memzero` writes
  (`cells_int_zero`: the zero integer's cells are 32 zero bytes).
- `write_append`, `write_cellsAll_cons`, `write_agg_cells`: a write of two runs of cells is the
  write of the first, then of the second after it, so the store of an aggregate is its leaves'
  stores in order; `writeBytes_replicate_zero`, `zeroOf_write_eq_memzero`: storing `zero.T` is
  `memzero` of `sizeOf T` bytes.
- `State.loadTy_write`: a typed load of the type of a value, from what a typed store of the value
  wrote, gives the value and the type's size (`load_write_slice` is the scalar leaf,
  `foldl_loadTy_write` the fields one after the other); `pre` and `post` are the cells around the
  value in the written window, as when it is a field of a larger value, so a store of an aggregate
  is also a store of its leaves one after the other (`Val.cells` of an aggregate is the cells of its
  fields in order, `Val.cellsAll`).
-/

namespace Fe.Sonatina.H

open Ethereum Fe Fe.Sonatina

/-- The cells of values that fit their types have the length of the sum of the types' sizes. -/
theorem cellsAll_length_fitsEach (structs : List (String × List Ty)) (fuel : Nat)
    (ih : ∀ (ty : Ty) (v : Val) (n : Nat), Ty.hType structs fuel ty = true →
      sizeOf structs fuel ty = some n → v.fitsIn structs ty = true → v.cells.length = n) :
    ∀ (tys : List Ty) (fs : List Val) (a m : Nat), tys.all (Ty.hType structs fuel) = true →
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some m →
      Val.fitsEach structs fs tys = true → (Val.cellsAll fs).length + a = m
  | [], fs, a, m, _, hs, hf => by
    cases fs with
    | nil => simp [Val.cellsAll] at hs ⊢; omega
    | cons _ _ => simp [Val.fitsEach] at hf
  | t :: tys, fs, a, m, hh, hs, hf => by
    cases fs with
    | nil => simp [Val.fitsEach] at hf
    | cons v fs =>
      simp only [List.all_cons, Bool.and_eq_true] at hh
      simp only [Val.fitsEach, Bool.and_eq_true] at hf
      simp only [List.foldlM_cons] at hs
      cases hso : sizeOf structs fuel t with
      | none => simp [hso] at hs
      | some s =>
        simp only [hso] at hs
        have h1 := ih t v s hh.1 hso hf.1
        have h2 := cellsAll_length_fitsEach structs fuel ih tys fs (a + s) m hh.2 hs hf.2
        simp only [Val.cellsAll, List.length_append]
        omega

/-- A value of an aggregate type fits it, of a type of H's values: its cells are as many bytes as
    the type's size (so a typed store writes exactly the range it checked). -/
theorem Val.fitsIn_cells_length (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) (v : Val) (n : Nat), Ty.hType structs fuel ty = true →
      sizeOf structs fuel ty = some n → v.fitsIn structs ty = true → v.cells.length = n
  | fuel, ty, v, n, hh, hs, hf => by
    by_cases ho : ∃ t, ty = .objRef t
    · obtain ⟨t, rfl⟩ := ho
      have hn : n = 32 := by simp [sizeOf] at hs; omega
      have hsc : v.isScalar = true := by
        cases v <;> simp_all [Val.fitsIn, Val.isScalar, Ty.fieldTys]
      rw [hn]
      exact cells_length v hsc
    by_cases hty : Ty.value ty = true
    · have hs' : sizeOf structs fuel ty = some 32 := by
        cases ty <;> simp_all [Ty.value, sizeOf]
      have hn : n = 32 := by rw [hs'] at hs; exact (Option.some.inj hs).symm
      have hfit : v.fits ty = true := by rw [← Val.fitsIn_eq_fits_of_value hty v]; exact hf
      rw [hn]
      exact cells_length v (Val.isScalar_of_fits hfit)
    · cases fuel with
      | zero => cases ty <;> simp_all [Ty.hType, Ty.value]
      | succ fuel =>
        have ih := fun ty v n => Val.fitsIn_cells_length structs fuel ty v n
        cases ty with
        | int k => simp_all [Ty.hType, Ty.value]
        | ptr _ => simp_all [Ty.value]
        | objRef t => exact absurd ⟨t, rfl⟩ ho
        | unit | constRef _ | enum _ => simp [Ty.hType] at hh
        | struct name =>
          cases v with
          | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
          | agg fs =>
            simp only [Ty.hType] at hh
            simp only [Val.fitsIn, Ty.fieldTys] at hf
            cases hl : structs.lookup name with
            | none => simp [hl] at hh
            | some tys =>
              simp only [hl] at hh hf
              simp only [sizeOf, hl] at hs
              have := cellsAll_length_fitsEach structs fuel ih tys fs 0 n hh hs hf
              simpa [Val.cells] using this
        | array elem len =>
          cases v with
          | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
          | agg fs =>
            simp only [Ty.hType] at hh
            simp only [Val.fitsIn, Ty.fieldTys] at hf
            simp only [sizeOf] at hs
            cases hso : sizeOf structs fuel elem with
            | none => simp [hso] at hs
            | some s =>
              simp only [hso, Option.map_some, Option.some.injEq] at hs
              have key : ∀ (k : Nat) (fs : List Val),
                  Val.fitsEach structs fs (List.replicate k elem) = true →
                  (Val.cellsAll fs).length = k * s := by
                intro k
                induction k with
                | zero => intro fs hf; cases fs with
                  | nil => simp [Val.cellsAll]
                  | cons _ _ => simp [Val.fitsEach] at hf
                | succ k ihk => intro fs hf; cases fs with
                  | nil => simp [List.replicate_succ, Val.fitsEach] at hf
                  | cons v fs =>
                    simp only [List.replicate_succ, Val.fitsEach, Bool.and_eq_true] at hf
                    have h1 : v.cells.length = s := ih elem v s hh hso hf.1
                    simp only [Val.cellsAll, List.length_append, h1, ihk fs hf.2]
                    rw [Nat.succ_mul]; omega
              simpa [Val.cells, ← hs] using key len fs hf


/-- The cells of the zero integer are 32 zero bytes. -/
theorem cells_int_zero (bits : Nat) : (Val.int bits 0).cells = List.replicate 32 (MByte.byte 0) := by
  simp only [Val.cells, wordBytes]
  decide +kernel

/-- The cells of the zeros of types, in order, are as many zero bytes as the sizes sum to. -/
theorem cellsAll_zero_of (structs : List (String × List Ty)) (fuel : Nat)
    (ih : ∀ (ty : Ty) (z : Val) (n : Nat), Val.zeroOf structs fuel ty = some z →
      sizeOf structs fuel ty = some n → z.cells = List.replicate n (MByte.byte 0)) :
    ∀ (tys : List Ty) (zs : List Val) (a m : Nat), tys.mapM (Val.zeroOf structs fuel) = some zs →
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some m →
      a ≤ m ∧ Val.cellsAll zs = List.replicate (m - a) (MByte.byte 0)
  | [], zs, a, m, hz, hs => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hz
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hs
    subst hz hs
    simp [Val.cellsAll]
  | t :: tys, zs, a, m, hz, hs => by
    simp only [List.mapM_cons] at hz
    cases hzt : Val.zeroOf structs fuel t with
    | none => simp [hzt] at hz
    | some z =>
      cases hzs : tys.mapM (Val.zeroOf structs fuel) with
      | none => simp [hzt, hzs] at hz
      | some zs' =>
        have hz' : zs = z :: zs' := by simpa [hzt, hzs] using hz.symm
        subst hz'
        simp only [List.foldlM_cons] at hs
        cases hso : sizeOf structs fuel t with
        | none => simp [hso] at hs
        | some s =>
          simp only [hso] at hs
          have h1 := ih t z s hzt hso
          obtain ⟨hle, h2⟩ := cellsAll_zero_of structs fuel ih tys zs' (a + s) m hzs (by simpa using hs)
          refine ⟨by omega, ?_⟩
          simp only [Val.cellsAll, h1, h2, ← List.replicate_add]
          congr 1
          omega

/-- `zero.T` of a type of H's values has the zero bytes of the size of `T` for cells, as `memzero`
    writes them. -/
theorem Val.zeroOf_cells (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) (z : Val) (n : Nat), Val.zeroOf structs fuel ty = some z →
      sizeOf structs fuel ty = some n → z.cells = List.replicate n (MByte.byte 0)
  | fuel, ty, z, n, hz, hs => by
    by_cases ho : ∃ t, ty = .objRef t
    · obtain ⟨t, rfl⟩ := ho
      simp only [Val.zeroOf, Option.some.injEq] at hz
      simp only [sizeOf, Option.some.injEq] at hs
      subst hz hs
      exact cells_int_zero 256
    by_cases hty : Ty.value ty = true
    · cases ty with
      | int k =>
        have hk : widths.contains k = true := by simpa [Ty.value] using hty
        simp only [Val.zeroOf, hk, ↓reduceIte, Option.some.injEq] at hz
        simp only [sizeOf, Option.some.injEq] at hs
        subst hz hs
        exact cells_int_zero k
      | ptr _ =>
        simp only [Val.zeroOf, Option.some.injEq] at hz
        simp only [sizeOf, Option.some.injEq] at hs
        subst hz hs
        exact cells_int_zero 256
      | _ => simp [Ty.value] at hty
    · cases fuel with
      | zero => cases ty <;> simp_all [Val.zeroOf, Ty.value]
      | succ fuel =>
        have ih := fun ty z n => Val.zeroOf_cells structs fuel ty z n
        cases ty with
        | int k => simp_all [Val.zeroOf, Ty.value]
        | ptr _ => simp_all [Ty.value]
        | objRef t => exact absurd ⟨t, rfl⟩ ho
        | unit | constRef _ | enum _ => simp [Val.zeroOf] at hz
        | struct name =>
          simp only [Val.zeroOf] at hz
          cases hl : structs.lookup name with
          | none => simp [hl] at hz
          | some tys =>
            simp only [hl] at hz
            cases hzs : tys.mapM (Val.zeroOf structs fuel) with
            | none => simp [hzs] at hz
            | some zs =>
              have hz' : z = .agg zs := by simpa [hzs] using hz.symm
              subst hz'
              simp only [sizeOf, hl] at hs
              obtain ⟨-, h⟩ := cellsAll_zero_of structs fuel ih tys zs 0 n hzs hs
              simpa [Val.cells] using h
        | array elem len =>
          simp only [Val.zeroOf] at hz
          simp only [sizeOf] at hs
          cases hso : sizeOf structs fuel elem with
          | none => simp [hso] at hs
          | some s =>
            simp only [hso, Option.map_some, Option.some.injEq] at hs
            cases hze : Val.zeroOf structs fuel elem with
            | none => simp [hze] at hz
            | some z0 =>
              have hz' : z = .agg (List.replicate len z0) := by simpa [hze] using hz.symm
              subst hz'
              have h0 := ih elem z0 s hze hso
              have key : ∀ k : Nat, Val.cellsAll (List.replicate k z0) =
                  List.replicate (k * s) (MByte.byte 0) := by
                intro k
                induction k with
                | zero => simp [Val.cellsAll]
                | succ k ihk =>
                  simp only [List.replicate_succ, Val.cellsAll, h0, ihk, ← List.replicate_add]
                  congr 1
                  rw [Nat.succ_mul]; omega
              simpa [Val.cells, ← hs] using key len


/-! ## Types of H's values have sizes and zeros -/

/-- The sizes of types of H's values, summed from `a`, exist. -/
theorem foldlM_sizeOf_some (structs : List (String × List Ty)) (fuel : Nat)
    (ih : ∀ ty : Ty, Ty.hType structs fuel ty = true → ∃ n, sizeOf structs fuel ty = some n) :
    ∀ (tys : List Ty) (a : Nat), tys.all (Ty.hType structs fuel) = true →
      ∃ m, tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some m
  | [], a, _ => ⟨a, by simp⟩
  | t :: tys, a, hh => by
    simp only [List.all_cons, Bool.and_eq_true] at hh
    obtain ⟨s, hs⟩ := ih t hh.1
    obtain ⟨m, hm⟩ := foldlM_sizeOf_some structs fuel ih tys (a + s) hh.2
    refine ⟨m, ?_⟩
    simp only [List.foldlM_cons, hs]
    exact hm

/-- A type of H's values has a size: `Ty.hType` and `sizeOf` take the same fuel and recurse on
    the same types, a zero-length array's element included. -/
theorem Ty.hType_sizeOf (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty), Ty.hType structs fuel ty = true →
      ∃ n, sizeOf structs fuel ty = some n
  | fuel, ty, hh => by
    cases fuel with
    | zero => cases ty <;> simp_all [Ty.hType, sizeOf]
    | succ fuel =>
      have ih := fun ty h => Ty.hType_sizeOf structs fuel ty h
      cases ty with
      | int k => exact ⟨32, by simp [sizeOf]⟩
      | ptr _ | objRef _ => exact ⟨32, by simp [sizeOf]⟩
      | unit | constRef _ | enum _ => simp [Ty.hType] at hh
      | struct name =>
        simp only [Ty.hType] at hh
        cases hl : structs.lookup name with
        | none => simp [hl] at hh
        | some tys =>
          simp only [hl] at hh
          obtain ⟨m, hm⟩ := foldlM_sizeOf_some structs fuel ih tys 0 hh
          exact ⟨m, by simp only [sizeOf, hl]; exact hm⟩
      | array elem len =>
        simp only [Ty.hType] at hh
        obtain ⟨s, hs⟩ := ih elem hh
        exact ⟨len * s, by simp [sizeOf, hs]⟩

/-- The zeros of types of H's values exist. -/
theorem mapM_zeroOf_some (structs : List (String × List Ty)) (fuel : Nat)
    (ih : ∀ ty : Ty, Ty.hType structs fuel ty = true → ∃ z, Val.zeroOf structs fuel ty = some z) :
    ∀ tys : List Ty, tys.all (Ty.hType structs fuel) = true →
      ∃ zs, tys.mapM (Val.zeroOf structs fuel) = some zs
  | [], _ => ⟨[], by simp⟩
  | t :: tys, hh => by
    simp only [List.all_cons, Bool.and_eq_true] at hh
    obtain ⟨z, hz⟩ := ih t hh.1
    obtain ⟨zs, hzs⟩ := mapM_zeroOf_some structs fuel ih tys hh.2
    exact ⟨z :: zs, by simp [List.mapM_cons, hz, hzs]⟩

/-- A type of H's values has a zero. -/
theorem Ty.hType_zeroOf (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty), Ty.hType structs fuel ty = true →
      ∃ z, Val.zeroOf structs fuel ty = some z
  | fuel, ty, hh => by
    cases fuel with
    | zero => cases ty <;> simp_all [Ty.hType, Val.zeroOf]
    | succ fuel =>
      have ih := fun ty h => Ty.hType_zeroOf structs fuel ty h
      cases ty with
      | int k => simp_all [Ty.hType, Val.zeroOf]
      | ptr _ | objRef _ => exact ⟨.int 256 0, by simp [Val.zeroOf]⟩
      | unit | constRef _ | enum _ => simp [Ty.hType] at hh
      | struct name =>
        simp only [Ty.hType] at hh
        cases hl : structs.lookup name with
        | none => simp [hl] at hh
        | some tys =>
          simp only [hl] at hh
          obtain ⟨zs, hzs⟩ := mapM_zeroOf_some structs fuel ih tys hh
          exact ⟨.agg zs, by simp [Val.zeroOf, hl, hzs]⟩
      | array elem len =>
        simp only [Ty.hType] at hh
        obtain ⟨z, hz⟩ := ih elem hh
        exact ⟨.agg (List.replicate len z), by simp [Val.zeroOf, hz]⟩

/-- The zeros of types, in order, fit them. -/
theorem mapM_zeroOf_fitsEach (structs : List (String × List Ty)) (fuel : Nat)
    (ih : ∀ (ty : Ty) (z : Val), Val.zeroOf structs fuel ty = some z → z.fitsIn structs ty = true) :
    ∀ (tys : List Ty) (zs : List Val), tys.mapM (Val.zeroOf structs fuel) = some zs →
      Val.fitsEach structs zs tys = true
  | [], zs, h => by simp at h; subst h; rfl
  | t :: tys, zs, h => by
    simp only [List.mapM_cons] at h
    cases hz : Val.zeroOf structs fuel t with
    | none => simp [hz] at h
    | some z =>
      cases hzs : tys.mapM (Val.zeroOf structs fuel) with
      | none => simp [hz, hzs] at h
      | some zs' =>
        have h' : zs = z :: zs' := by simpa [hz, hzs] using h.symm
        subst h'
        simp only [Val.fitsEach, ih t z hz, mapM_zeroOf_fitsEach structs fuel ih tys zs' hzs,
          Bool.and_self]

/-- The zero of a type fits it (`zero.T` in an `agg.make`, and the load of a zero-size type). -/
theorem Val.zeroOf_fitsIn (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) (z : Val), Val.zeroOf structs fuel ty = some z →
      z.fitsIn structs ty = true
  | fuel, ty, z, hz => by
    cases ty with
    | int k =>
      simp only [Val.zeroOf] at hz
      split at hz
      · simp only [Option.some.injEq] at hz
        subst hz; simp [Val.fitsIn]
      · cases hz
    | ptr _ | objRef _ =>
      simp only [Val.zeroOf, Option.some.injEq] at hz
      subst hz; simp [Val.fitsIn]
    | unit | constRef _ | enum _ => cases fuel <;> simp [Val.zeroOf] at hz
    | struct name =>
      cases fuel with
      | zero => simp [Val.zeroOf] at hz
      | succ fuel =>
        have ih := fun ty z h => Val.zeroOf_fitsIn structs fuel ty z h
        simp only [Val.zeroOf] at hz
        cases hl : structs.lookup name with
        | none => simp [hl] at hz
        | some tys =>
          simp only [hl] at hz
          cases hzs : tys.mapM (Val.zeroOf structs fuel) with
          | none => simp [hzs] at hz
          | some zs =>
            have hz' : z = .agg zs := by simpa [hzs] using hz.symm
            subst hz'
            simp only [Val.fitsIn, Ty.fieldTys, hl]
            exact mapM_zeroOf_fitsEach structs fuel ih tys zs hzs
    | array elem len =>
      cases fuel with
      | zero => simp [Val.zeroOf] at hz
      | succ fuel =>
        have ih := fun ty z h => Val.zeroOf_fitsIn structs fuel ty z h
        simp only [Val.zeroOf] at hz
        cases hze : Val.zeroOf structs fuel elem with
        | none => simp [hze] at hz
        | some z0 =>
          have hz' : z = .agg (List.replicate len z0) := by simpa [hze] using hz.symm
          subst hz'
          have key : ∀ k : Nat, Val.fitsEach structs (List.replicate k z0) (List.replicate k elem) = true := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk => simp only [List.replicate_succ, Val.fitsEach, ih elem z0 hze, ihk, Bool.and_self]
          simpa [Val.fitsIn, Ty.fieldTys] using key len

/-! ## A typed load of what the memory holds -/

/-- The cells of a window of a window are the matching slice. -/
theorem cellsAt_slice (st : H.State) (b o n i len : Nat) (h : i + len ≤ n) :
    st.cellsAt b (o + i) len = ((st.cellsAt b o n).drop i).take len := by
  unfold State.cellsAt
  cases hb : st.blocks[b]? with
  | none => simp
  | some blk =>
    simp only
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
      omega
    · intro k h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      congr 1
      omega

/-- After a write, the cells at an offset inside the written window are the matching slice of it. -/
theorem cellsAt_write_slice (st : H.State) {b o₀ : Nat} (hb : b < st.blocks.size) (cs : List MByte)
    (hsz : o₀ + cs.length ≤ st.blocks[b].bytes.size) {i len : Nat} (hi : i + len ≤ cs.length) :
    (st.write (.at b o₀) cs).cellsAt b (o₀ + i) len = (cs.drop i).take len := by
  rw [cellsAt_eq (by rw [write_blocks_size]; exact hb)]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [cell_write st b o₀ cs b (o₀ + i + k) hb hsz]
    simp only [true_and, show o₀ ≤ o₀ + i + k from by omega, ↓reduceIte]
    have : o₀ + i + k - o₀ = i + k := by omega
    rw [this, List.getElem?_eq_getElem (by simp at h2; omega)]
    simp

theorem some_bind' {α β : Type} (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl

/-- The sum of the sizes of an element type repeated. -/
theorem foldlM_sizeOf_replicate (structs : List (String × List Ty)) (fuel : Nat) {elem : Ty} {s : Nat}
    (h : sizeOf structs fuel elem = some s) :
    ∀ (k a : Nat), (List.replicate k elem).foldlM
      (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some (a + k * s)
  | 0, a => by simp
  | k + 1, a => by
    have ih := foldlM_sizeOf_replicate structs fuel h k (a + s)
    have e : ((fun x => a + x) <$> some s : Option Nat) = some (a + s) := rfl
    simp only [List.replicate_succ, List.foldlM_cons, h, e]
    show List.foldlM (fun acc t => (fun x => acc + x) <$> sizeOf structs fuel t) (a + s)
      (List.replicate k elem) = some (a + (k + 1) * s)
    rw [ih, Nat.succ_mul]
    congr 1
    omega

/-- Loading the fields of an aggregate one after the other, from memory that holds their cells. -/
theorem foldl_loadTy_of_cells (structs : List (String × List Ty)) (fuel : Nat) (st : H.State)
    (b o : Nat)
    (ih : ∀ (ty : Ty) (v : Val) (n o' : Nat), Ty.hType structs fuel ty = true →
      sizeOf structs fuel ty = some n → v.fitsIn structs ty = true → st.cellsAt b o' n = v.cells →
      st.loadTy structs b fuel o' ty = some (v, n)) :
    ∀ (tys : List Ty) (fs done : List Val) (a m : Nat),
      tys.all (Ty.hType structs fuel) = true →
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some m →
      Val.fitsEach structs fs tys = true →
      st.cellsAt b (o + a) (Val.cellsAll fs).length = Val.cellsAll fs →
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let r ← st.loadTy structs b fuel (o + acc.2) t
        return (acc.1 ++ [r.1], acc.2 + r.2)) (done, a) = some (done ++ fs, m)
  | [], fs, done, a, m, _, hs, hf, _ => by
    cases fs with
    | nil => simp [List.foldlM] at hs ⊢; omega
    | cons _ _ => simp [Val.fitsEach] at hf
  | t :: tys, fs, done, a, m, hh, hs, hf, hc => by
    cases fs with
    | nil => simp [Val.fitsEach] at hf
    | cons v fs =>
      simp only [List.all_cons, Bool.and_eq_true] at hh
      simp only [Val.fitsEach, Bool.and_eq_true] at hf
      simp only [List.foldlM_cons] at hs ⊢
      cases hso : sizeOf structs fuel t with
      | none => simp [hso] at hs
      | some s =>
        simp only [hso] at hs
        have hlen := Val.fitsIn_cells_length structs fuel t v s hh.1 hso hf.1
        have hL : (Val.cellsAll (v :: fs)).length = s + (Val.cellsAll fs).length := by
          simp [Val.cellsAll, hlen]
        have hc1 : st.cellsAt b (o + a) s = v.cells := by
          have := cellsAt_slice st b (o + a) (Val.cellsAll (v :: fs)).length 0 s (by omega)
          simp only [Nat.add_zero, List.drop_zero] at this
          rw [this, hc]
          simp [Val.cellsAll, hlen]
        have hc2 : st.cellsAt b (o + (a + s)) (Val.cellsAll fs).length = Val.cellsAll fs := by
          have := cellsAt_slice st b (o + a) (Val.cellsAll (v :: fs)).length s
            (Val.cellsAll fs).length (by omega)
          rw [← Nat.add_assoc, this, hc]
          simp [Val.cellsAll, hlen]
        have h1 := ih t v s (o + a) hh.1 hso hf.1 hc1
        simp only [h1, Option.pure_def]
        have h2 := foldl_loadTy_of_cells structs fuel st b o ih tys fs (done ++ [v]) (a + s) m hh.2 hs hf.2 hc2
        simpa [List.append_assoc] using h2

/-- A typed load of the type of a value, from memory that holds the value's cells, gives the value
    and the size of the type.  Only the cells of the window matter (`st.cellsAt b o n`, the
    value's cells), not how they got there, so it holds after a call that left block `b` as it
    was (`cellsAt_congr`), where `loadTy_write` needs the write itself. -/
theorem State.loadTy_of_cells (structs : List (String × List Ty)) (st : H.State) (b : Nat) :
    ∀ (fuel : Nat) (ty : Ty) (v : Val) (n o : Nat), Ty.hType structs fuel ty = true →
      sizeOf structs fuel ty = some n → v.fitsIn structs ty = true → st.cellsAt b o n = v.cells →
      st.loadTy structs b fuel o ty = some (v, n)
  | fuel, ty, v, n, o, hh, hs, hf, hc => by
    by_cases ho : ∃ t, ty = .objRef t
    · obtain ⟨t, rfl⟩ := ho
      have hn : n = 32 := by simp [sizeOf] at hs; omega
      have hsc : v.isScalar = true := by
        cases v <;> simp_all [Val.fitsIn, Val.isScalar, Ty.fieldTys]
      subst hn
      have hfit : v.fits (.objRef t) = true := by
        rw [← Val.fitsIn_eq_fits_of_scalar hsc (structs := structs)]; exact hf
      have hl := load_of_cells_leaf hc hfit (Or.inr ⟨t, rfl⟩)
      simp [State.loadTy, hl]
    by_cases hty : Ty.value ty = true
    · have hs' : sizeOf structs fuel ty = some 32 := by
        cases ty <;> simp_all [Ty.value, sizeOf]
      have hn : n = 32 := by rw [hs'] at hs; exact (Option.some.inj hs).symm
      have hfit : v.fits ty = true := by rw [← Val.fitsIn_eq_fits_of_value hty v]; exact hf
      have hl := load_of_cells (hn ▸ hc) hfit hty
      subst hn
      cases ty <;> simp_all [State.loadTy, Ty.value]
    · cases fuel with
      | zero => cases ty <;> simp_all [Ty.hType, Ty.value]
      | succ fuel =>
        have ih := fun ty v n o' h1 h2 h3 h4 =>
          State.loadTy_of_cells structs st b fuel ty v n o' h1 h2 h3 h4
        cases ty with
        | int k => simp_all [Ty.hType, Ty.value]
        | ptr _ => simp_all [Ty.value]
        | objRef t => exact absurd ⟨t, rfl⟩ ho
        | unit | constRef _ | enum _ => simp [Ty.hType] at hh
        | struct name =>
          cases v with
          | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
          | agg fs =>
            simp only [Ty.hType] at hh
            simp only [Val.fitsIn, Ty.fieldTys] at hf
            cases hl : structs.lookup name with
            | none => simp [hl] at hh
            | some tys =>
              simp only [hl] at hh hf
              simp only [sizeOf, hl] at hs
              have hlen := cellsAll_length_fitsEach structs fuel
                (fun ty v n h1 h2 h3 => Val.fitsIn_cells_length structs fuel ty v n h1 h2 h3)
                tys fs 0 n hh hs hf
              have := foldl_loadTy_of_cells structs fuel st b o ih tys fs [] 0 n hh hs hf
                (by simpa [Val.cells, Nat.add_zero] using (by omega : (Val.cellsAll fs).length = n) ▸ hc)
              simp only [State.loadTy, Ty.fieldTys, hl, some_bind']
              rw [this]; rfl
        | array elem len =>
          cases v with
          | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
          | agg fs =>
            simp only [Ty.hType] at hh
            simp only [Val.fitsIn, Ty.fieldTys] at hf
            simp only [sizeOf] at hs
            cases hso : sizeOf structs fuel elem with
            | none => simp [hso] at hs
            | some s =>
              simp only [hso, Option.map_some, Option.some.injEq] at hs
              have hsz := foldlM_sizeOf_replicate structs fuel hso len 0
              rw [Nat.zero_add] at hsz
              have hall : (List.replicate len elem).all (Ty.hType structs fuel) = true := by
                simp [List.all_replicate, hh]
              have hlen := cellsAll_length_fitsEach structs fuel
                (fun ty v n h1 h2 h3 => Val.fitsIn_cells_length structs fuel ty v n h1 h2 h3)
                (List.replicate len elem) fs 0 n hall (by rw [hsz, hs]) hf
              have := foldl_loadTy_of_cells structs fuel st b o ih (List.replicate len elem) fs [] 0 n
                hall (by rw [hsz, hs]) hf
                (by simpa [Val.cells, Nat.add_zero] using (by omega : (Val.cellsAll fs).length = n) ▸ hc)
              simp only [State.loadTy, Ty.fieldTys, some_bind']
              rw [this]; rfl

/-- A typed load of the type of a value, from what a typed store of the value wrote, gives the
    value and the size of the type: a store followed by a load of the same type, for a value that
    fits it.  `pre` and `post` are the cells before and after it in the written window, as when it
    is a field of a larger value. -/
theorem State.loadTy_write (structs : List (String × List Ty)) (st : H.State) {b o₀ : Nat}
    (hb : b < st.blocks.size) :
    ∀ (fuel : Nat) (ty : Ty) (v : Val) (n : Nat), Ty.hType structs fuel ty = true →
      sizeOf structs fuel ty = some n → v.fitsIn structs ty = true →
      ∀ pre post : List MByte, o₀ + (pre ++ v.cells ++ post).length ≤ st.blocks[b].bytes.size →
      (st.write (.at b o₀) (pre ++ v.cells ++ post)).loadTy structs b fuel (o₀ + pre.length) ty =
        some (v, n)
  | fuel, ty, v, n, hh, hs, hf, pre, post, hbd => by
    have hlen := Val.fitsIn_cells_length structs fuel ty v n hh hs hf
    refine State.loadTy_of_cells structs _ b fuel ty v n _ hh hs hf ?_
    rw [cellsAt_write_slice st hb _ hbd (by simp [hlen])]
    simp [hlen]

/-! ## What a load gives fits the type -/

theorem uInt256OfByteArray_toNat_lt (arr : ByteArray) : (uInt256OfByteArray arr).toNat < 2 ^ 256 :=
  (uInt256OfByteArray arr).val.isLt

/-- `State.load`'s result from the pointer found in the cells and the word of their bytes fits the
    type, if the word is in range. -/
theorem loadAux_fits {f : Option (Nat × Nat)} {w : Nat} {ty : Ty} {v : Val}
    (hw : w < 2 ^ 256) (hty : (∃ n, ty = .int n) ∨ (∃ p, ty = .ptr p) ∨ ∃ p, ty = .objRef p)
    (h : Cfg.loadAux f w ty = some v) : v.fits ty = true := by
  rcases hty with ⟨n, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rcases f with _ | ⟨b', o'⟩
    · simp only [Cfg.loadAux] at h
      by_cases hlt : w < 2 ^ n
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [Val.fits, hlt]
      · simp only [hlt, ↓reduceIte] at h
        cases h
    · by_cases hn : n = 256
      · subst hn
        simp only [Cfg.loadAux] at h
        by_cases ho : o' < 2 ^ 256
        · simp only [ho, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Val.fits, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
          exact ho
        · simp only [ho, ↓reduceIte] at h
          cases h
      · simp [Cfg.loadAux, hn] at h
  all_goals
    rcases f with _ | ⟨b', o'⟩
    · simp only [Cfg.loadAux, Option.some.injEq] at h
      subst h
      simp only [Val.fits, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact hw
    · simp only [Cfg.loadAux] at h
      by_cases ho : o' < 2 ^ 256
      · simp only [ho, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Val.fits, decide_eq_true_eq]
        exact ho
      · simp only [ho, ↓reduceIte] at h
        cases h

/-- A scalar load gives a value that fits the type: an integer, a pointer or an object
    reference. -/
theorem State.load_fits_leaf (st : H.State) {b o : Nat} {ty : Ty} {v : Val}
    (hty : (∃ n, ty = .int n) ∨ (∃ p, ty = .ptr p) ∨ ∃ p, ty = .objRef p)
    (h : st.load b o ty = some v) : v.fits ty = true := by
  cases hm : (st.cellsAt b o 32).mapM (fun c => c.val? st.addrOf) with
  | none =>
    have : st.load b o ty = none := by simp [State.load, hm]
    rw [this] at h
    cases h
  | some bs =>
    have h' := h
    simp only [State.load, hm] at h'
    exact loadAux_fits (uInt256OfByteArray_toNat_lt ⟨bs.toArray⟩) hty h'

/-- A scalar load at an integer or pointer type gives a value that fits the type. -/
theorem State.load_fits (st : H.State) {b o : Nat} {ty : Ty} {v : Val}
    (hty : (∃ n, ty = .int n) ∨ ∃ p, ty = .ptr p)
    (h : st.load b o ty = some v) : v.fits ty = true :=
  State.load_fits_leaf st (hty.elim Or.inl fun h => Or.inr (Or.inl h)) h

/-- The fields loaded one after the other fit their types. -/
theorem foldl_loadTy_fitsEach (structs : List (String × List Ty)) (fuel : Nat) (st : H.State)
    (b o : Nat)
    (ih : ∀ (ty : Ty) (o' : Nat) (v : Val) (n : Nat), st.loadTy structs b fuel o' ty = some (v, n) →
      v.fitsIn structs ty = true) :
    ∀ (tys : List Ty) (done : List Val) (a : Nat) (res : List Val × Nat),
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let r ← st.loadTy structs b fuel (o + acc.2) t
        return (acc.1 ++ [r.1], acc.2 + r.2)) (done, a) = some res →
      ∃ rest, res.1 = done ++ rest ∧ Val.fitsEach structs rest tys = true
  | [], done, a, res, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, rfl⟩
  | t :: tys, done, a, res, h => by
    simp only [List.foldlM_cons] at h
    cases hl : st.loadTy structs b fuel (o + a) t with
    | none => simp [hl] at h
    | some r =>
      simp only [hl, some_bind', Option.pure_def] at h
      obtain ⟨rest, hr, hf⟩ := foldl_loadTy_fitsEach structs fuel st b o ih tys (done ++ [r.1])
        (a + r.2) res h
      refine ⟨r.1 :: rest, by simpa using hr, ?_⟩
      simp only [Val.fitsEach, ih t _ r.1 r.2 hl, hf, Bool.and_self]

/-- A successful typed load gives a value that fits the type. -/
theorem State.loadTy_fitsIn (structs : List (String × List Ty)) (st : H.State) (b : Nat) :
    ∀ (fuel : Nat) (ty : Ty) (o : Nat) (v : Val) (n : Nat),
      st.loadTy structs b fuel o ty = some (v, n) → v.fitsIn structs ty = true
  | fuel, ty, o, v, n, h => by
    cases ty with
    | int k =>
      simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', rfl, -⟩ := h
      exact Val.fitsIn_of_fits (State.load_fits st (Or.inl ⟨k, rfl⟩) hv')
    | ptr p =>
      simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', rfl, -⟩ := h
      exact Val.fitsIn_of_fits (State.load_fits st (Or.inr ⟨p, rfl⟩) hv')
    | objRef p =>
      simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', rfl, -⟩ := h
      exact Val.fitsIn_of_fits (State.load_fits_leaf st (Or.inr (Or.inr ⟨p, rfl⟩)) hv')
    | unit | constRef _ | enum _ =>
      cases fuel <;> simp [State.loadTy, Ty.fieldTys] at h
    | struct name =>
      cases fuel with
      | zero => simp [State.loadTy] at h
      | succ fuel =>
        have ih := fun ty o v n h => State.loadTy_fitsIn structs st b fuel ty o v n h
        simp only [State.loadTy, Ty.fieldTys] at h
        cases hl : structs.lookup name with
        | none => simp [hl] at h
        | some tys =>
          simp only [hl, some_bind'] at h
          obtain ⟨res, hres, hv⟩ := Option.bind_eq_some_iff.mp h
          have hv' : Val.agg res.1 = v ∧ res.2 = n := by simpa using hv
          obtain ⟨rfl, -⟩ := hv'
          obtain ⟨rest, hr, hfe⟩ := foldl_loadTy_fitsEach structs fuel st b o ih tys [] 0 res hres
          simp only [Val.fitsIn, Ty.fieldTys, hl]
          simpa [hr] using hfe
    | array elem len =>
      cases fuel with
      | zero => simp [State.loadTy] at h
      | succ fuel =>
        have ih := fun ty o v n h => State.loadTy_fitsIn structs st b fuel ty o v n h
        simp only [State.loadTy, Ty.fieldTys, some_bind'] at h
        obtain ⟨res, hres, hv⟩ := Option.bind_eq_some_iff.mp h
        have hv' : Val.agg res.1 = v ∧ res.2 = n := by simpa using hv
        obtain ⟨rfl, -⟩ := hv'
        obtain ⟨rest, hr, hfe⟩ := foldl_loadTy_fitsEach structs fuel st b o ih
          (List.replicate len elem) [] 0 res hres
        simp only [Val.fitsIn, Ty.fieldTys]
        simpa [hr] using hfe

/-! ## A store of an aggregate is the stores of its leaves, and of a zero is `memzero` -/

theorem foldl_set_shift (o m : Nat) (ds : List MByte) :
    ∀ (arr : Array MByte) (k : Nat),
    (ds.zipIdx (k + m)).foldl (fun a (c, i) => a.set! (o + i) c) arr =
      (ds.zipIdx k).foldl (fun a (c, i) => a.set! (o + m + i) c) arr := by
  induction ds with
  | nil => intro arr k; simp
  | cons c ds ih =>
    intro arr k
    simp only [List.zipIdx_cons, List.foldl_cons]
    have e1 : o + (k + m) = o + m + k := by omega
    have e2 : k + m + 1 = k + 1 + m := by omega
    rw [e1, e2, ih]

/-- A write of two runs of cells is the write of the first and then of the second after it. -/
theorem write_append (st : H.State) (b o : Nat) (cs ds : List MByte) :
    st.write (.at b o) (cs ++ ds) = (st.write (.at b o) cs).write (.at b (o + cs.length)) ds := by
  simp only [State.write]
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2
    by_cases hi : i = b
    · subst hi
      simp only [Array.getElem_modify_self]
      simp only [List.zipIdx_append, List.foldl_append]
      have hb : i < st.blocks.size := by simpa using h1
      have := foldl_set_shift o cs.length ds (cs.zipIdx.foldl (fun a (c, i) => a.set! (o + i) c) (st.blocks[i]'hb).bytes) 0
      simp only [Nat.zero_add] at this
      simp only [Nat.zero_add]
      rw [this]
    · simp [Array.getElem_modify_of_ne (Ne.symm hi)]


/-- A write of the cells of values one after the other: the first value's cells, then the rest at
    the offset after them (an aggregate's store is its leaves' stores in order). -/
theorem write_cellsAll_cons (st : H.State) (b o : Nat) (v : Val) (vs : List Val) :
    st.write (.at b o) (Val.cellsAll (v :: vs)) =
      (st.write (.at b o) v.cells).write (.at b (o + v.cells.length)) (Val.cellsAll vs) :=
  write_append st b o v.cells (Val.cellsAll vs)

/-- The store of an aggregate is the store of its fields' cells, in order. -/
theorem write_agg_cells (st : H.State) (r : Range) (fs : List Val) :
    st.write r (Val.agg fs).cells = st.write r (Val.cellsAll fs) := rfl

/-- `memzero` writes plain zero bytes, as the cells of a zero value are. -/
theorem writeBytes_replicate_zero (st : H.State) (r : Range) (n : Nat) :
    st.writeBytes r ⟨Array.replicate n 0⟩ = st.write r (List.replicate n (MByte.byte 0)) := by
  simp only [State.writeBytes]
  congr 1
  rw [Reasoning.Theory.byteArray_toList_eq]
  simp [List.map_replicate]

/-- Storing `zero.T` is `memzero` of the size of `T`. -/
theorem zeroOf_write_eq_memzero (structs : List (String × List Ty)) (fuel : Nat) (st : H.State)
    (r : Range) {ty : Ty} {z : Val} {n : Nat} (hz : Val.zeroOf structs fuel ty = some z)
    (hs : sizeOf structs fuel ty = some n) :
    st.write r z.cells = st.writeBytes r ⟨Array.replicate n 0⟩ := by
  rw [Val.zeroOf_cells structs fuel ty z n hz hs, writeBytes_replicate_zero]

/-! ## Examples (the kernel evaluates `cells`, `zeroOf` and `fitsIn`) -/

-- A struct of a struct and a word: 96 bytes, as `sizeOf` says.
example : sizeOf [("p", [.int 256, .int 256]), ("q", [.struct "p", .int 256])] sizeFuel (.struct "q") =
    some 96 := by decide +kernel
example : (Val.agg [Val.agg [.int 256 1, .int 256 2], .int 256 3]).cells.length = 96 := by
  decide +kernel
-- The cells of `zero.@q` are 96 zero bytes.
example : ((Val.zeroOf [("p", [.int 256, .int 256]), ("q", [.struct "p", .ptr (.int 256)])] 64
    (.struct "q")).map (·.cells)) = some (List.replicate 96 (MByte.byte 0)) := by decide +kernel
-- The cells of an aggregate are those of its leaves in order.
example : (Val.agg [Val.agg [.int 256 1, .int 256 2], .int 256 3]).cells =
    (Val.int 256 1).cells ++ (Val.int 256 2).cells ++ (Val.int 256 3).cells := by decide +kernel

-- A cell holding the fragments of `ptr 0 (2 ^ 256)`, which no run writes (a store of it is stuck,
-- `Val.fits`), loads as `ub`: before, `loadTy_fitsIn` was false there (it gave that pointer, which
-- fits no type).
example : State.loadTy [] ({ State.init (Fe.EVM.World.init (∅ : AccountMap) default) with blocks :=
    #[⟨32, (Val.ptr 0 (2 ^ 256)).cells.toArray, 0, .alloca⟩] } : State) 0 1 0 (.ptr (.int 256)) =
      none := by decide +kernel
example : State.loadTy [] ({ State.init (Fe.EVM.World.init (∅ : AccountMap) default) with blocks :=
    #[⟨32, (Val.ptr 0 (2 ^ 256 - 1)).cells.toArray, 0, .alloca⟩] } : State) 0 1 0 (.ptr (.int 256)) =
      some (.ptr 0 (2 ^ 256 - 1), 32) := by decide +kernel

end Fe.Sonatina.H
