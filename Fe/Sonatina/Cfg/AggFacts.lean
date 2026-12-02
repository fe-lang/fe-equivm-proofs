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
        | unit | objRef _ | constRef _ => simp [Ty.hType, Ty.fieldTys] at hh
        | struct name =>
          cases v with
          | int _ _ | ptr _ _ => simp [Val.fitsIn] at hf
          | agg fs =>
            simp only [Ty.hType, Ty.fieldTys] at hh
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
          | int _ _ | ptr _ _ => simp [Val.fitsIn] at hf
          | agg fs =>
            simp only [Ty.hType, Ty.fieldTys] at hh
            simp only [Val.fitsIn, Ty.fieldTys] at hf
            simp only [sizeOf] at hs
            cases hso : sizeOf structs fuel elem with
            | none => simp [hso] at hs
            | some s =>
              simp only [hso, Option.map_some, Option.some.injEq] at hs
              have key : ∀ (k : Nat) (fs : List Val), (k = 0 ∨ Ty.hType structs fuel elem = true) →
                  Val.fitsEach structs fs (List.replicate k elem) = true →
                  (Val.cellsAll fs).length = k * s := by
                intro k
                induction k with
                | zero => intro fs _ hf; cases fs with
                  | nil => simp [Val.cellsAll]
                  | cons _ _ => simp [Val.fitsEach] at hf
                | succ k ihk => intro fs hk hf; cases fs with
                  | nil => simp [List.replicate_succ, Val.fitsEach] at hf
                  | cons v fs =>
                    have hel : Ty.hType structs fuel elem = true := hk.resolve_left (Nat.succ_ne_zero k)
                    simp only [List.replicate_succ, Val.fitsEach, Bool.and_eq_true] at hf
                    have h1 : v.cells.length = s := ih elem v s hel hso hf.1
                    simp only [Val.cellsAll, List.length_append, h1, ihk fs (Or.inr hel) hf.2]
                    rw [Nat.succ_mul]; omega
              simpa [Val.cells, ← hs] using key len fs (by simpa [List.all_replicate] using hh) hf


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
        | unit | objRef _ | constRef _ => simp [Val.zeroOf, Ty.fieldTys] at hz
        | struct name =>
          simp only [Val.zeroOf, Ty.fieldTys] at hz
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
          simp only [Val.zeroOf, Ty.fieldTys] at hz
          simp only [sizeOf] at hs
          cases hso : sizeOf structs fuel elem with
          | none => simp [hso] at hs
          | some s =>
            simp only [hso, Option.map_some, Option.some.injEq] at hs
            have key : ∀ (k : Nat) (zs : List Val), (List.replicate k elem).mapM (Val.zeroOf structs fuel) = some zs →
                Val.cellsAll zs = List.replicate (k * s) (MByte.byte 0) := by
              intro k
              induction k with
              | zero => intro zs hzs; simp at hzs; subst hzs; simp [Val.cellsAll]
              | succ k ihk =>
                intro zs hzs
                simp only [List.replicate_succ, List.mapM_cons] at hzs
                cases hze : Val.zeroOf structs fuel elem with
                | none => simp [hze] at hzs
                | some z0 =>
                  cases hzk : (List.replicate k elem).mapM (Val.zeroOf structs fuel) with
                  | none => simp [hze, hzk] at hzs
                  | some zs' =>
                    have hzs' : zs = z0 :: zs' := by simpa [hze, hzk] using hzs.symm
                    subst hzs'
                    
                    simp only [Val.cellsAll, ih elem z0 s hze hso, ihk zs' hzk, ← List.replicate_add]
                    congr 1
                    rw [Nat.succ_mul]; omega
            cases hzs : (List.replicate len elem).mapM (Val.zeroOf structs fuel) with
            | none => simp [hzs] at hz
            | some zs =>
              have hz' : z = .agg zs := by simpa [hzs] using hz.symm
              subst hz'
              simpa [Val.cells, ← hs] using key len zs hzs


/-! ## A typed load after a typed store -/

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

/-- A typed scalar load of a leaf inside what a store wrote gives the value. -/
theorem load_write_slice (st : H.State) {b o₀ : Nat} (hb : b < st.blocks.size)
    (pre post : List MByte) {v : H.Val} {ty : Ty} (hv : v.fits ty = true)
    (hty : Ty.value ty = true)
    (hsz : o₀ + (pre ++ v.cells ++ post).length ≤ st.blocks[b].bytes.size) :
    (st.write (.at b o₀) (pre ++ v.cells ++ post)).load b (o₀ + pre.length) ty = some v := by
  have hl := cells_length v (Val.isScalar_of_fits hv)
  apply load_of_cells _ hv hty
  rw [cellsAt_write_slice st hb _ hsz (by simp [hl])]
  simp [hl]

/-- Loading the fields of an aggregate one after the other, from what a store of them wrote. -/
theorem foldl_loadTy_write (structs : List (String × List Ty)) (fuel : Nat) (st : H.State)
    {b o₀ : Nat} (hb : b < st.blocks.size) (o : Nat)
    (ih : ∀ (ty : Ty) (v : Val) (n : Nat), Ty.hType structs fuel ty = true →
      sizeOf structs fuel ty = some n → v.fitsIn structs ty = true →
      ∀ pre post : List MByte, o₀ + (pre ++ v.cells ++ post).length ≤ st.blocks[b].bytes.size →
      (st.write (.at b o₀) (pre ++ v.cells ++ post)).loadTy structs b fuel (o₀ + pre.length) ty =
        some (v, n)) :
    ∀ (tys : List Ty) (fs done : List Val) (a m : Nat) (pre post : List MByte),
      pre.length + o₀ = o + a → tys.all (Ty.hType structs fuel) = true →
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some m →
      Val.fitsEach structs fs tys = true →
      o₀ + (pre ++ Val.cellsAll fs ++ post).length ≤ st.blocks[b].bytes.size →
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let r ← (st.write (.at b o₀) (pre ++ Val.cellsAll fs ++ post)).loadTy structs b fuel
          (o + acc.2) t
        return (acc.1 ++ [r.1], acc.2 + r.2)) (done, a) = some (done ++ fs, m)
  | [], fs, done, a, m, pre, post, _, _, hs, hf, _ => by
    cases fs with
    | nil => simp [List.foldlM] at hs ⊢; omega
    | cons _ _ => simp [Val.fitsEach] at hf
  | t :: tys, fs, done, a, m, pre, post, hpos, hh, hs, hf, hbd => by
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
        have hcs : pre ++ Val.cellsAll (v :: fs) ++ post = pre ++ v.cells ++ (Val.cellsAll fs ++ post) := by
          simp [Val.cellsAll, List.append_assoc]
        have hbd' : o₀ + (pre ++ v.cells ++ (Val.cellsAll fs ++ post)).length ≤ st.blocks[b].bytes.size := by
          rw [← hcs]; exact hbd
        have h1 := ih t v s hh.1 hso hf.1 pre (Val.cellsAll fs ++ post) hbd'
        have hoff : o + a = o₀ + pre.length := by omega
        rw [hcs]
        simp only [hoff, h1, Option.pure_def]
        have h2 := foldl_loadTy_write structs fuel st hb o ih tys fs (done ++ [v]) (a + s) m
          (pre ++ v.cells) post (by simp [hlen]; omega) hh.2 hs hf.2
          (by simpa [List.append_assoc] using hbd')
        simpa [List.append_assoc, hcs] using h2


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

/-- A typed load of the type of a value, from what a typed store of the value wrote, gives the
    value and the size of the type: a store followed by a load of the same type, for a value that
    fits it, an aggregate leaf by leaf as the scalar cases (`load_write_slice`).  `pre` and `post`
    are the cells before and after it in the written window, as when it is a field of a larger
    value. -/
theorem State.loadTy_write (structs : List (String × List Ty)) (st : H.State) {b o₀ : Nat}
    (hb : b < st.blocks.size) :
    ∀ (fuel : Nat) (ty : Ty) (v : Val) (n : Nat), Ty.hType structs fuel ty = true →
      sizeOf structs fuel ty = some n → v.fitsIn structs ty = true →
      ∀ pre post : List MByte, o₀ + (pre ++ v.cells ++ post).length ≤ st.blocks[b].bytes.size →
      (st.write (.at b o₀) (pre ++ v.cells ++ post)).loadTy structs b fuel (o₀ + pre.length) ty =
        some (v, n)
  | fuel, ty, v, n, hh, hs, hf, pre, post, hbd => by
    by_cases hty : Ty.value ty = true
    · have hs' : sizeOf structs fuel ty = some 32 := by
        cases ty <;> simp_all [Ty.value, sizeOf]
      have hn : n = 32 := by rw [hs'] at hs; exact (Option.some.inj hs).symm
      have hfit : v.fits ty = true := by rw [← Val.fitsIn_eq_fits_of_value hty v]; exact hf
      have := load_write_slice st hb pre post hfit hty hbd
      subst hn
      cases ty <;> simp_all [State.loadTy, Ty.value]
    · cases fuel with
      | zero => cases ty <;> simp_all [Ty.hType, Ty.value]
      | succ fuel =>
        have ih := fun ty v n h1 h2 h3 pre post h4 =>
          State.loadTy_write (o₀ := o₀) structs st hb fuel ty v n h1 h2 h3 pre post h4
        cases ty with
        | int k => simp_all [Ty.hType, Ty.value]
        | ptr _ => simp_all [Ty.value]
        | unit | objRef _ | constRef _ => simp [Ty.hType, Ty.fieldTys] at hh
        | struct name =>
          cases v with
          | int _ _ | ptr _ _ => simp [Val.fitsIn] at hf
          | agg fs =>
            simp only [Ty.hType, Ty.fieldTys] at hh
            simp only [Val.fitsIn, Ty.fieldTys] at hf
            cases hl : structs.lookup name with
            | none => simp [hl] at hh
            | some tys =>
              simp only [hl] at hh hf
              simp only [sizeOf, hl] at hs
              have := foldl_loadTy_write structs fuel st hb (o₀ + pre.length) ih tys fs [] 0 n pre
                post (by omega) hh hs hf (by simpa [Val.cells] using hbd)
              simp only [State.loadTy, Ty.fieldTys, hl, Val.cells, some_bind']
              rw [this]; rfl
        | array elem len =>
          cases v with
          | int _ _ | ptr _ _ => simp [Val.fitsIn] at hf
          | agg fs =>
            simp only [Ty.hType, Ty.fieldTys] at hh
            simp only [Val.fitsIn, Ty.fieldTys] at hf
            simp only [sizeOf] at hs
            cases hso : sizeOf structs fuel elem with
            | none => simp [hso] at hs
            | some s =>
              simp only [hso, Option.map_some, Option.some.injEq] at hs
              have hsz := foldlM_sizeOf_replicate structs fuel hso len 0
              rw [Nat.zero_add] at hsz
              have := foldl_loadTy_write structs fuel st hb (o₀ + pre.length) ih
                (List.replicate len elem) fs [] 0 n pre post (by omega)
                (by simpa [List.all_replicate] using hh) (by rw [hsz, hs]) hf
                (by simpa [Val.cells] using hbd)
              simp only [State.loadTy, Ty.fieldTys, Val.cells, some_bind']
              rw [this]; rfl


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

end Fe.Sonatina.H
