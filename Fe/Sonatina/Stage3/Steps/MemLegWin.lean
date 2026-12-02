import Fe.Sonatina.Stage3.Steps.MemLeg
import Fe.Sonatina.Cfg.AggFacts
import Fe.Sonatina.Cfg.InjW

/-!
# The windows of the memory legalization against H's semantics (`s3/memleg`)

What running the three windows does (`MemLeg.lean`):

* `storeAll`: the leaf stores of an aggregate's fields, `g_j = gep base 0 j; mstore g_j a_j τ_j`,
  into a block.  The state they leave is `writeLeaves`, the writes of the fields' cells one after
  the other, which is the one write of the aggregate's cells that the input's aggregate `mstore`
  makes (`writeLeaves_eq`, `State.write` of `H.Val.cellsAll`, `write_cellsAll_cons`).  Into a private
  slot the relation is kept (`StRelW.write_unmapped_left`), and the cells of field `j` are the
  field's (`cellsAt_writeLeaves`); into a related destination it is kept by `StRelW.write_mapped`.
* `loadStmts`: the leaf load of field `j` of a slot whose cells are the stored fields' gives the
  field (`H.load_of_cells`).

`storeAll_run` and `loadStmts_run` say what a run of a window does: it does not halt (every access
is in the block: the block's size is checked, the `gep`'s offset does not wrap because the offsets
are below `2 ^ 256`), the fields are written, and the environment changes only at the new ids.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.S11a (execBody_cons exec_stmt_ok bindVals_single bindVals_nil
  range_ptr evalOp_var')

/-! ## The leaf stores as one write -/

/-- The state after the leaf stores of `vs` at the offsets `o`, `o + 32`, … of block `b`: the
    writes of the fields' cells, one after the other. -/
def writeLeaves (st : H.State) (b : Nat) : Nat → List H.Val → H.State
  | _, [] => st
  | o, v :: vs => writeLeaves (st.write (.at b o) v.cells) b (o + 32) vs

/-- The leaf stores of scalar fields are the one write of the aggregate's cells. -/
theorem writeLeaves_eq (b : Nat) (v : H.Val) :
    ∀ (vs : List H.Val) (st : H.State) (o : Nat), (∀ w ∈ v :: vs, w.isScalar = true) →
      writeLeaves st b o (v :: vs) = st.write (.at b o) (H.Val.cellsAll (v :: vs))
  | [], st, o, _ => by simp [writeLeaves, H.Val.cellsAll]
  | w :: vs, st, o, hsc => by
    have hv := hsc v (List.mem_cons_self ..)
    rw [writeLeaves, writeLeaves_eq b w vs _ _ (fun x hx => hsc x (List.mem_cons_of_mem _ hx)),
      write_cellsAll_cons st b o v (w :: vs), H.cells_length v hv]

theorem cellsAll_length : ∀ (vs : List H.Val), (∀ v ∈ vs, v.isScalar = true) →
    (H.Val.cellsAll vs).length = 32 * vs.length
  | [], _ => rfl
  | v :: vs, h => by
    simp only [H.Val.cellsAll, List.length_append, List.length_cons]
    rw [H.cells_length v (h v (List.mem_cons_self ..)),
      cellsAll_length vs (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

/-- The cells of field `j` among the cells of the fields. -/
theorem cellsAll_slice : ∀ (vs : List H.Val) (j : Nat) (hj : j < vs.length),
    (∀ v ∈ vs, v.isScalar = true) →
    ((H.Val.cellsAll vs).drop (32 * j)).take 32 = (vs[j]'hj).cells
  | [], j, hj, _ => absurd hj (Nat.not_lt_zero _)
  | v :: vs, 0, _, h => by
    have hl := H.cells_length v (h v (List.mem_cons_self ..))
    simp only [H.Val.cellsAll, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by omega)]
    rw [List.take_of_length_le (by omega)]
  | v :: vs, j + 1, hj, h => by
    have hl := H.cells_length v (h v (List.mem_cons_self ..))
    simp only [H.Val.cellsAll, List.getElem_cons_succ]
    rw [show 32 * (j + 1) = 32 + 32 * j by omega, ← List.drop_drop, List.drop_left' hl]
    exact cellsAll_slice vs j (by simpa using hj) (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- After the write of the fields' cells within a block, the cells of field `j` are its. -/
theorem cellsAt_write_fields (st : H.State) {b o : Nat} (hb : b < st.blocks.size)
    (vs : List H.Val) (hsc : ∀ v ∈ vs, v.isScalar = true)
    (hsz : o + 32 * vs.length ≤ st.blocks[b].bytes.size) {j : Nat} (hj : j < vs.length) :
    (st.write (.at b o) (H.Val.cellsAll vs)).cellsAt b (o + 32 * j) 32 = (vs[j]'hj).cells := by
  have hlen := cellsAll_length vs hsc
  rw [cellsAt_write_slice st hb _ (by omega) (i := 32 * j) (len := 32) (by omega),
    cellsAll_slice vs j hj hsc]

/-- The leaf stores into a block change that block's cells only: its size and its bytes' size,
    and the other blocks, are as they were. -/
theorem write_size_get (st : H.State) (b o : Nat) (cs : List MByte) {b' : Nat} {blk : H.MemBlock}
    (h : st.blocks[b']? = some blk) :
    ∃ blk', (st.write (.at b o) cs).blocks[b']? = some blk' ∧ blk'.size = blk.size ∧
      blk'.bytes.size = blk.bytes.size := by
  have h1 := write_blocks_get? st b o cs b'
  have h2 := write_bytes_size st b o cs b'
  rw [h] at h1 h2
  simp only [Option.map_some] at h1
  rw [h1] at h2 ⊢
  simp only [Option.map_some, Option.some.injEq] at h2
  refine ⟨_, rfl, ?_, h2⟩
  split <;> rfl

/-! ## The `gep` offsets -/

/-- `gepOffset` reads its word function only at the indices. -/
theorem gepOffset_congr (structs : List (String × List Ty)) {w₁ w₂ : H.Val → Nat} :
    ∀ (idxs : List H.Val) (ty : Ty), (∀ i ∈ idxs, w₁ i = w₂ i) →
      gepOffset structs w₁ ty idxs = gepOffset structs w₂ ty idxs
  | [], ty, _ => by cases ty <;> rfl
  | i :: rest, ty, h => by
    have hi := h i (List.mem_cons_self ..)
    have hr := fun ty => gepOffset_congr structs rest ty (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases ty with
    | ptr elem => simp only [gepOffset, hi, hr]
    | array elem n => simp only [gepOffset, hi, hr]
    | struct name => simp only [gepOffset, hi, hr]
    | int _ | unit | objRef _ | constRef _ => rfl

/-- The `gep` offset of field `j` of the aggregate `T`, which the check evaluates once and for
    all (`aggFields`), is that of every state's word function. -/
theorem gepOffset_field (structs : List (String × List Ty)) (st : H.State) (T : Ty) (j : Nat)
    (h : gepOffset structs (H.Val.word fun _ => 0) (.ptr T) [.int 64 0, .int 64 j] = some (32 * j)) :
    gepOffset structs st.word (.ptr T) [.int 64 0, .int 64 j] = some (32 * j) := by
  rw [← h]
  exact gepOffset_congr structs _ _ (by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl)


/-! ## The instructions of the windows -/

section run

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

theorem stepInst_gep (e : HEnv) (st : H.State) {base : Operand} {T : Ty} {d off j : Nat}
    (hb : H.evalOp e base = some (.ptr d off))
    (hoff : gepOffset c.structs st.word (.ptr T) [.int 64 0, .int 64 j] = some (32 * j)) :
    H.stepInst c I e st (.gep (.ptr T) base [.imm 64 0, .imm 64 j]) =
      .ok [.ptr d ((off + 32 * j) % 2 ^ 256)] st := by
  have hm : [Operand.imm 64 0, Operand.imm 64 j].mapM (H.evalOp e) =
      some [H.Val.int 64 0, H.Val.int 64 j] := rfl
  simp [H.stepInst, hb, hm, hoff, H.Val.isScalar]

theorem stepInst_mstore_leaf (e : HEnv) (st : H.State) {g d off : Nat} {o : Operand} {τ : Ty}
    {y : H.Val} (hg : e[g]? = some (.ptr d off)) (hy : H.evalOp e o = some y)
    (hf : y.fits τ = true) (hv : Ty.value τ = true)
    (hr : st.range (.ptr d off) 32 = some (.at d off)) :
    H.stepInst c I e st (.base (.mstore (.var g) o τ)) = .ok [] (st.write (.at d off) y.cells) := by
  have hfi : y.fitsIn c.structs τ = true := H.Val.fitsIn_of_fits hf
  simp [H.stepInst, evalOp_var', hg, hy, hf, hv, hr, H.Val.isScalar]

theorem stepInst_mload_leaf (e : HEnv) (st : H.State) {g d off : Nat} {τ : Ty} {v : H.Val}
    (hg : e[g]? = some (.ptr d off)) (hv : Ty.value τ = true)
    (hr : st.range (.ptr d off) 32 = some (.at d off)) (hl : st.load d off τ = some v) :
    H.stepInst c I e st (.base (.mload (.var g) τ)) = .ok [v] st := by
  simp [H.stepInst, evalOp_var', hg, hv, hr, hl, H.Val.isScalar]

/-- Running a `gep` of a pointer: its result is the pointer at the field's offset. -/
theorem exec_gep {e : HEnv} {st : H.State} {base : Operand} {T : Ty} {g : Nat} {τ : Ty}
    {d off j : Nat} {rest : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (hb : H.evalOp e base = some (.ptr d off))
    (hoff : gepOffset c.structs st.word (.ptr T) [.int 64 0, .int 64 j] = some (32 * j))
    (h : ExecBodyO (HLang c I) C e
      (⟨[(g, .ptr τ)], .gep (.ptr T) base [.imm 64 0, .imm 64 j]⟩ :: rest) st o') :
    ExecBodyO (HLang c I) C (e.insert g (.ptr d ((off + 32 * j) % 2 ^ 256))) rest st o' := by
  have hs := stepInst_gep (c := c) (I := I) e st hb hoff
  obtain ⟨vals, st₂, e₁, hi, hbd, hr⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
    (by simp) (.inl ⟨_, _, hs⟩) h
  have hi' := hs.symm.trans hi
  simp only [IRes.ok.injEq] at hi'
  obtain ⟨rfl, rfl⟩ := hi'
  have hlt : (off + 32 * j) % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by positivity)
  have hbd' : H.bindVals c.structs e [(g, .ptr τ)] [.ptr d ((off + 32 * j) % 2 ^ 256)] = some e₁ :=
    hbd
  rw [bindVals_single _ _ _ _ _ (by simpa [H.Val.fits] using hlt)] at hbd'
  cases hbd'
  exact hr

/-- Running a leaf `mstore`: the operand has a value that fits, and the run goes on after the write
    of the value's cells (a stuck store has no run). -/
theorem exec_mstore_leaf {e : HEnv} {st : H.State} {g d off : Nat} {o : Operand} {τ : Ty}
    {blk : H.MemBlock} {rest : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (hg : e[g]? = some (.ptr d off)) (hv : Ty.value τ = true) (hb : st.blocks[d]? = some blk)
    (hle : off + 32 ≤ blk.size) (hlt : off + 32 < 2 ^ 256)
    (h : ExecBodyO (HLang c I) C e (⟨[], .base (.mstore (.var g) o τ)⟩ :: rest) st o') :
    ∃ y, H.evalOp e o = some y ∧ y.fits τ = true ∧
      ExecBodyO (HLang c I) C e rest (st.write (.at d off) y.cells) o' := by
  have hr : st.range (.ptr d off) 32 = some (.at d off) := S11a.range_ptr hb rfl (by decide) hle hlt
  rcases hy : H.evalOp e o with _ | y
  · exfalso
    have hstuck : stuckI (H.stepInst c I e st (.base (.mstore (.var g) o τ))) = true := by
      simp [H.stepInst, evalOp_var', hg, hy, stuckI, H.Val.isScalar]
    obtain ⟨vals, st₂, e₁, hi, -, -⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
      (by simp) (.inr hstuck) h
    rw [hi] at hstuck
    simp [stuckI] at hstuck
  · by_cases hf : y.fits τ = true
    · refine ⟨y, rfl, hf, ?_⟩
      have hs := stepInst_mstore_leaf (c := c) (I := I) e st hg hy hf hv hr
      obtain ⟨vals, st₂, e₁, hi, hbd, hrest⟩ := exec_stmt_ok (c := c) (I := I) (by simp)
        (by simp) (by simp) (.inl ⟨_, _, hs⟩) h
      have hi' := hs.symm.trans hi
      simp only [IRes.ok.injEq] at hi'
      obtain ⟨rfl, rfl⟩ := hi'
      have hbd' : H.bindVals c.structs e [] [] = some e₁ := hbd
      rw [bindVals_nil] at hbd'
      cases hbd'
      exact hrest
    · exfalso
      have hf' : y.fits τ = false := by simpa using hf
      have hstuck : stuckI (H.stepInst c I e st (.base (.mstore (.var g) o τ))) = true := by
        simp [H.stepInst, evalOp_var', hg, hy, hv, hf', stuckI, H.Val.isScalar]
      obtain ⟨vals, st₂, e₁, hi, -, -⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
        (by simp) (.inr hstuck) h
      rw [hi] at hstuck
      simp [stuckI] at hstuck

/-- Running a leaf `mload`: it gives the value, which is bound. -/
theorem exec_mload_leaf {e : HEnv} {st : H.State} {g l d off : Nat} {τ : Ty} {v : H.Val}
    {blk : H.MemBlock} {rest : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (hg : e[g]? = some (.ptr d off)) (hv : Ty.value τ = true) (hb : st.blocks[d]? = some blk)
    (hle : off + 32 ≤ blk.size) (hlt : off + 32 < 2 ^ 256) (hl : st.load d off τ = some v)
    (hf : v.fits τ = true)
    (h : ExecBodyO (HLang c I) C e (⟨[(l, τ)], .base (.mload (.var g) τ)⟩ :: rest) st o') :
    ExecBodyO (HLang c I) C (e.insert l v) rest st o' := by
  have hr : st.range (.ptr d off) 32 = some (.at d off) := S11a.range_ptr hb rfl (by decide) hle hlt
  have hs := stepInst_mload_leaf (c := c) (I := I) e st hg hv hr hl
  obtain ⟨vals, st₂, e₁, hi, hbd, hrest⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
    (by simp) (.inl ⟨_, _, hs⟩) h
  have hi' := hs.symm.trans hi
  simp only [IRes.ok.injEq] at hi'
  obtain ⟨rfl, rfl⟩ := hi'
  have hbd' : H.bindVals c.structs e [(l, τ)] [v] = some e₁ := hbd
  rw [bindVals_single _ _ _ _ _ hf] at hbd'
  cases hbd'
  exact hrest

/-- A value read through an environment that binds one more id, none the operand names. -/
theorem evalOp_insert_ne' (e : HEnv) {x : Nat} (v : H.Val) {o : Operand} (h : x ∉ o.ids) :
    H.evalOp (e.insert x v) o = H.evalOp e o := by
  cases o with
  | var y =>
    have hxy : x ≠ y := fun hh => h (by simp [Operand.ids, hh])
    simp [H.evalOp, insert_get, hxy]
  | imm b n => rfl

theorem mapM_evalOp_insert_ne (e : HEnv) {x : Nat} (v : H.Val) :
    ∀ {os : List Operand}, (∀ o ∈ os, x ∉ o.ids) →
      os.mapM (H.evalOp (e.insert x v)) = os.mapM (H.evalOp e)
  | [], _ => rfl
  | o :: os, h => by
    rw [List.mapM_cons, List.mapM_cons, evalOp_insert_ne' e v (h o (List.mem_cons_self ..)),
      mapM_evalOp_insert_ne e v (fun p hp => h p (List.mem_cons_of_mem _ hp))]

/-- Running the leaf stores of the fields (types `τs`, operands `os`, new pointers `gs`) from field
    `j` on, at the pointer `base`: the operands have values that fit, the state is `writeLeaves`
    of them, and the environment changes at the new pointers only.  Each access is inside the
    block `d` (the caller's range check), and no offset wraps. -/
theorem storeAll_run {T : Ty} {base : Operand} {d off : Nat} :
    ∀ (τs : List Ty) (gs : List Nat) (os : List Operand) (j : Nat) (e : HEnv)
      (st : H.State) (blk : H.MemBlock) (rest : List HStmt) (o' : BOut H.Val H.State H.Outcome),
    gs.length = τs.length → os.length = τs.length → H.evalOp e base = some (.ptr d off) →
    (∀ τ ∈ τs, Ty.value τ = true) →
    (∀ k, k < τs.length →
      gepOffset c.structs (H.Val.word fun _ => 0) (.ptr T) [.int 64 0, .int 64 (j + k)] =
        some (32 * (j + k))) →
    st.blocks[d]? = some blk → off + 32 * (j + τs.length) ≤ blk.size →
    off + 32 * (j + τs.length) < 2 ^ 256 →
    (∀ g ∈ gs, g ∉ base.ids ∧ ∀ o ∈ os, g ∉ o.ids) →
    ExecBodyO (HLang c I) C e (storeAll T base j gs τs os ++ rest) st o' →
    ∃ vs e₁, os.mapM (H.evalOp e) = some vs ∧ List.Forall₂ (fun v τ => v.fits τ = true) vs τs ∧
      (∀ x, x ∉ gs → e₁[x]? = e[x]?) ∧
      ExecBodyO (HLang c I) C e₁ rest (writeLeaves st d (off + 32 * j) vs) o'
  | [], gs, os, j, e, st, blk, rest, o', hg, ho, _, _, _, _, _, _, _, h => by
    cases gs with
    | cons _ _ => simp at hg
    | nil =>
      cases os with
      | cons _ _ => simp at ho
      | nil =>
        exact ⟨[], e, rfl, .nil, fun _ _ => rfl, by simpa [storeAll, writeLeaves] using h⟩
  | τ :: τs, gs, os, j, e, st, blk, rest, o', hg, ho, hb, hval, hgep, hbl, hle, hlt, hnew, h => by
    cases gs with
    | nil => simp at hg
    | cons g gs =>
    cases os with
    | nil => simp at ho
    | cons o os =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hg ho
    simp only [List.length_cons] at hle hlt
    have hgn := hnew g (List.mem_cons_self ..)
    have hlist : storeAll T base j (g :: gs) (τ :: τs) (o :: os) ++ rest =
        ⟨[(g, .ptr τ)], .gep (.ptr T) base [.imm 64 0, .imm 64 j]⟩ ::
          ⟨[], .base (.mstore (.var g) o τ)⟩ :: (storeAll T base (j + 1) gs τs os ++ rest) := by
      simp [storeAll, storeStmts]
    rw [hlist] at h
    have hjlt : off + 32 * j < 2 ^ 256 := by omega
    have hoff := gepOffset_field c.structs st T j (by simpa using hgep 0 (by simp))
    have h₁ := exec_gep (c := c) (I := I) (C := C) hb hoff h
    rw [Nat.mod_eq_of_lt hjlt] at h₁
    have hbase₁ : H.evalOp (e.insert g (.ptr d (off + 32 * j))) base = some (.ptr d off) := by
      rw [evalOp_insert_ne' e _ hgn.1]; exact hb
    have hg₁ : (e.insert g (.ptr d (off + 32 * j)))[g]? = some (.ptr d (off + 32 * j)) := by
      simp
    have hle₁ : off + 32 * j + 32 ≤ blk.size := by omega
    obtain ⟨v, hvo₁, hfv, h₂⟩ := exec_mstore_leaf (c := c) (I := I) (C := C) hg₁
      (hval τ (List.mem_cons_self ..)) hbl hle₁ (by omega) h₁
    rw [evalOp_insert_ne' e _ (hgn.2 o (List.mem_cons_self ..))] at hvo₁
    obtain ⟨blk₁, hbl₁, hsz₁, -⟩ := write_size_get st d (off + 32 * j) v.cells hbl
    obtain ⟨vs', e₂, hvs, hfit', he₂, hrun⟩ := storeAll_run τs gs os (j + 1)
      (e.insert g (.ptr d (off + 32 * j))) (st.write (.at d (off + 32 * j)) v.cells) blk₁ rest o'
      hg ho hbase₁ (fun t ht => hval t (List.mem_cons_of_mem _ ht))
      (fun k hk => by
        have := hgep (k + 1) (by simp; omega)
        rwa [show j + (k + 1) = j + 1 + k by omega] at this)
      hbl₁ (by rw [hsz₁]; omega) (by omega)
      (fun g' hg' => ⟨(hnew g' (List.mem_cons_of_mem _ hg')).1,
        fun p hp => (hnew g' (List.mem_cons_of_mem _ hg')).2 p (List.mem_cons_of_mem _ hp)⟩) h₂
    rw [mapM_evalOp_insert_ne e _ (fun p hp => hgn.2 p (List.mem_cons_of_mem _ hp))] at hvs
    refine ⟨v :: vs', e₂, ?_, .cons hfv hfit', fun x hx => ?_, ?_⟩
    · rw [List.mapM_cons, hvo₁, hvs]; rfl
    · have hxg : x ≠ g := fun hh => hx (by rw [hh]; exact List.mem_cons_self ..)
      rw [he₂ x (fun hm => hx (List.mem_cons_of_mem _ hm))]
      simp [insert_get, Ne.symm hxg]
    · have : writeLeaves st d (off + 32 * j) (v :: vs') =
          writeLeaves (st.write (.at d (off + 32 * j)) v.cells) d (off + 32 * (j + 1)) vs' := by
        simp only [writeLeaves]
        rw [show off + 32 * j + 32 = off + 32 * (j + 1) by omega]
      rw [this]
      exact hrun

/-- Running the leaf load of field `j` of a slot: the value, bound. -/
theorem loadStmts_run {e : HEnv} {st : H.State} {T : Ty} {sl g l b' j : Nat} {τ : Ty} {v : H.Val}
    {blk : H.MemBlock} {rest : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (he : e[sl]? = some (.ptr b' 0))
    (hoff : gepOffset c.structs (H.Val.word fun _ => 0) (.ptr T) [.int 64 0, .int 64 j] =
      some (32 * j))
    (hlt : 32 * j + 32 < 2 ^ 256) (hb : st.blocks[b']? = some blk) (hsz : 32 * j + 32 ≤ blk.size)
    (hc : st.cellsAt b' (32 * j) 32 = v.cells) (hv : v.fits τ = true) (hty : Ty.value τ = true)
    (h : ExecBodyO (HLang c I) C e (loadStmts T sl j g l τ ++ rest) st o') :
    ExecBodyO (HLang c I) C ((e.insert g (.ptr b' (32 * j))).insert l v) rest st o' := by
  have hlist : loadStmts T sl j g l τ ++ rest =
      ⟨[(g, .ptr τ)], .gep (.ptr T) (.var sl) [.imm 64 0, .imm 64 j]⟩ ::
        ⟨[(l, τ)], .base (.mload (.var g) τ)⟩ :: rest := by simp [loadStmts]
  rw [hlist] at h
  have h₁ := exec_gep (c := c) (I := I) (C := C) (base := .var sl) (by simpa [H.evalOp] using he)
    (gepOffset_field c.structs st T j hoff) h
  rw [show (0 + 32 * j) % 2 ^ 256 = 32 * j from by
    rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)]
    at h₁
  exact exec_mload_leaf (c := c) (I := I) (C := C) (by simp) hty hb hsz hlt
    (H.load_of_cells hc hv hty) hv h₁

end run

/-! ## The relation after the leaf stores -/

theorem writeLeaves_private {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {b' : Nat}
    (hb : w.inj.map b' = none) (hp : w.priv b' = none) (o : Nat) (v : H.Val) (vs : List H.Val)
    (hsc : ∀ x ∈ v :: vs, x.isScalar = true) : StRelW w (writeLeaves st' b' o (v :: vs)) st := by
  rw [writeLeaves_eq b' v vs st' o hsc]
  exact hs.write_unmapped_left hb hp o _

theorem writeLeaves_mapped {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {d' d : Nat}
    (hm : w.inj.map d' = some d) (o : Nat) {v' v : H.Val} {vs' vs : List H.Val}
    (hsc : ∀ x ∈ v' :: vs', x.isScalar = true) (hv : ValsRel w.inj (v' :: vs') (v :: vs)) :
    StRelW w (writeLeaves st' d' o (v' :: vs')) (st.write (.at d o) (H.Val.agg (v :: vs)).cells) := by
  rw [writeLeaves_eq d' v' vs' st' o hsc]
  exact hs.write_mapped (.at hm) (ValsRel.cellsAll hv)

/-- The leaf stores into a block leave the other blocks as they were. -/
theorem writeLeaves_blocks_ne (st : H.State) {b b' : Nat} (hne : b' ≠ b) (o : Nat) (v : H.Val)
    (vs : List H.Val) (hsc : ∀ x ∈ v :: vs, x.isScalar = true) :
    (writeLeaves st b o (v :: vs)).blocks[b']? = st.blocks[b']? := by
  rw [writeLeaves_eq b v vs st o hsc]
  exact write_blocks_get?_ne st _ hne

/-- After the leaf stores into a block of the right size, the cells of field `j` are its. -/
theorem cellsAt_writeLeaves (st : H.State) {b o : Nat} (hb : b < st.blocks.size) (v : H.Val)
    (vs : List H.Val) (hsc : ∀ x ∈ v :: vs, x.isScalar = true)
    (hsz : o + 32 * (v :: vs).length ≤ st.blocks[b].bytes.size) {j : Nat} (hj : j < (v :: vs).length) :
    (writeLeaves st b o (v :: vs)).cellsAt b (o + 32 * j) 32 = ((v :: vs)[j]'hj).cells := by
  rw [writeLeaves_eq b v vs st o hsc]
  exact cellsAt_write_fields st hb (v :: vs) hsc hsz hj

/-! ## The input's steps -/

theorem mapM_evalAggArg_op {c : H.Ctx} (e : HEnv) :
    ∀ (os : List Operand), (os.map AggArg.op).mapM (H.evalAggArg c e) = os.mapM (H.evalOp e)
  | [] => rfl
  | o :: os => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, mapM_evalAggArg_op e os]
    rfl

/-- `agg.make` of operands that evaluate, of a type they fit: the aggregate. -/
theorem stepInst_aggMake (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) {T : Ty}
    {os : List Operand} {vs : List H.Val} (hos : os.mapM (H.evalOp e) = some vs)
    (hh : Ty.hType c.structs sizeFuel T = true) (hf : (H.Val.agg vs).fitsIn c.structs T = true) :
    H.stepInst c I e st (.aggMake T (os.map AggArg.op)) = .ok [.agg vs] st := by
  have hm : (os.map AggArg.op).mapM (H.evalAggArg c e) = some vs := by
    rw [mapM_evalAggArg_op]; exact hos
  simp only [H.stepInst, hm]
  simp [hh, hf]

/-- `extract_value` of a field of an aggregate. -/
theorem stepInst_extractConst (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) {a j : Nat}
    {fs : List H.Val} {v : H.Val} (ha : e[a]? = some (.agg fs)) (hj : fs[j]? = some v) :
    H.stepInst c I e st (.extractConst (.var a) j) = .ok [v] st := by
  simp [H.stepInst, H.evalOp, ha, hj]

/-- An aggregate `mstore` of an aggregate that fits a type of H's values, through a scalar: `ub`
    if the range is out of its block or the address is an integer, else the write of its cells. -/
theorem stepInst_mstore_agg (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State)
    {dst : Operand} {a : Nat} {T : Ty} {x : H.Val} {vs : List H.Val} {n : Nat}
    (hx : H.evalOp e dst = some x) (hxs : x.isScalar = true) (ha : e[a]? = some (.agg vs))
    (hv : Ty.value T = false) (hh : Ty.hType c.structs sizeFuel T = true)
    (hf : (H.Val.agg vs).fitsIn c.structs T = true) (hn : sizeOf c.structs sizeFuel T = some n) :
    (st.range x n = none → H.stepInst c I e st (.base (.mstore dst (.var a) T)) = .ub) ∧
    (∀ r, st.range x n = some r →
      H.stepInst c I e st (.base (.mstore dst (.var a) T)) = .ok [] (st.write r (H.Val.agg vs).cells)) := by
  have ha' : H.evalOp e (.var a) = some (.agg vs) := ha
  constructor
  · intro hr
    simp [H.stepInst, hx, hxs, ha', hv, hh, hf, hn, hr]
  · intro r hr
    simp [H.stepInst, hx, hxs, ha', hv, hh, hf, hn, hr]

end Fe.Sonatina.Stage3.Place.MemLeg
