import Fe.Sonatina.Stage3.Steps.MemLegLeaves
import Fe.Sonatina.Cfg.AggFacts
import Fe.Sonatina.Cfg.InjW

/-!
# The windows of the memory legalization against H's semantics (`s3/memleg2a`)

What running the windows does (`MemLeg.lean`, `copyWin`): for each leaf of an aggregate, in order,
the leaf store `g = gep dst 0 path; mstore g o τ`, or the leaf copy out of another aggregate's slot
`g₁ = gep src 0 path'; l = mload g₁ τ; g₂ = gep dst 0 path; mstore g₂ l τ`.  The state they leave
is `writeLeaves`, the writes of the leaves' cells one after the other, which is the one write of the
aggregate's cells that the input's aggregate `mstore` makes (`writeLeaves_eq`, `State.write` of
`H.Val.cellsAll`, `write_cellsAll_cons`).  Into a private slot the relation is kept
(`StRelW.write_unmapped_left`), and the cells of leaf `k` are the leaf's (`cellsAt_writeLeaves`); into
a related destination it is kept by `StRelW.write_mapped`.

`copyWin_run` says what a run of a window does: it does not halt (every access is in the block: the
block's size is checked, the `gep`'s offset does not wrap because the offsets are below `2 ^ 256`),
each leaf is written with the value its source gives (`SrcAt`), and the environment changes only at
the new ids.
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

/-- The `gep` offset of a leaf of the aggregate `T`, which the layout check evaluates once and for
    all (`aggLayout`), is that of every state's word function. -/
theorem gepOffset_leaf (structs : List (String × List Ty)) (st : H.State) (T : Ty) (l : Leaf)
    {n : Nat} (h : gepOffset structs (H.Val.word fun _ => 0) (.ptr T) l.vals = some n) :
    gepOffset structs st.word (.ptr T) l.vals = some n := by
  rw [← h]
  refine gepOffset_congr structs _ _ (fun i hi => ?_)
  simp only [Leaf.vals, List.mem_cons, List.mem_map] at hi
  rcases hi with rfl | ⟨x, -, rfl⟩ <;> rfl

/-! ## The instructions of the windows -/

section run

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

theorem Leaf.mapM_idxs (e : HEnv) (l : Leaf) : l.idxs.mapM (H.evalOp e) = some l.vals := by
  have : ∀ p : List Nat, (p.map fun n => Operand.imm 64 n).mapM (H.evalOp e) =
      some (p.map fun n => H.Val.int 64 n) := by
    intro p
    induction p with
    | nil => rfl
    | cons n p ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
  unfold Leaf.idxs Leaf.vals
  rw [List.mapM_cons, this]
  rfl

theorem Leaf.vals_scalar (l : Leaf) : l.vals.all H.Val.isScalar = true := by
  rw [List.all_eq_true]
  intro x hx
  simp only [Leaf.vals, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨n, -, rfl⟩ <;> rfl

theorem stepInst_gep_path (e : HEnv) (st : H.State) {base : Operand} {T : Ty} {d off n : Nat}
    (l : Leaf) (hb : H.evalOp e base = some (.ptr d off))
    (hoff : gepOffset c.structs st.word (.ptr T) l.vals = some n) :
    H.stepInst c I e st (.gep (.ptr T) base l.idxs) = .ok [.ptr d ((off + n) % 2 ^ 256)] st := by
  simp [H.stepInst, hb, Leaf.mapM_idxs, hoff, H.Val.isScalar, Leaf.vals_scalar]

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

/-- Running a `gep` of a leaf path of a pointer: its result is the pointer at the leaf's offset. -/
theorem exec_gep_path {e : HEnv} {st : H.State} {base : Operand} {T : Ty} {g : Nat} {τ : Ty}
    {l : Leaf} {d off n : Nat} {rest : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (hb : H.evalOp e base = some (.ptr d off))
    (hoff : gepOffset c.structs st.word (.ptr T) l.vals = some n)
    (h : ExecBodyO (HLang c I) C e
      (⟨[(g, .ptr τ)], .gep (.ptr T) base l.idxs⟩ :: rest) st o') :
    ExecBodyO (HLang c I) C (e.insert g (.ptr d ((off + n) % 2 ^ 256))) rest st o' := by
  have hs := stepInst_gep_path (c := c) (I := I) e st l hb hoff
  obtain ⟨vals, st₂, e₁, hi, hbd, hr⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
    (by simp) (.inl ⟨_, _, hs⟩) h
  have hi' := hs.symm.trans hi
  simp only [IRes.ok.injEq] at hi'
  obtain ⟨rfl, rfl⟩ := hi'
  have hlt : (off + n) % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by positivity)
  have hbd' : H.bindVals c.structs e [(g, .ptr τ)] [.ptr d ((off + n) % 2 ^ 256)] = some e₁ := hbd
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

/-! ## The statements of a window -/

theorem copyWin_nil_inv {T : Ty} {dst : Operand} {ren : Nat → Nat} {srcs : List LeafSrc}
    {body : List HStmt} {gs lds : List Nat} {rest : List HStmt}
    (h : copyWin T dst ren [] srcs body = some (gs, lds, rest)) :
    srcs = [] ∧ gs = [] ∧ lds = [] ∧ rest = body := by
  cases srcs with
  | nil =>
    simp only [copyWin, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | cons s srcs => simp [copyWin] at h

theorem copyWin_op_inv {T : Ty} {dst : Operand} {ren : Nat → Nat} {l : Leaf} {ls : List Leaf}
    {o : Operand} {srcs : List LeafSrc} {body : List HStmt} {gs lds : List Nat}
    {rest : List HStmt}
    (h : copyWin T dst ren (l :: ls) (.op o :: srcs) body = some (gs, lds, rest)) :
    ∃ g gs' body₂, body = storeStmts T dst l g (renOp ren o) ++ body₂ ∧ gs = g :: gs' ∧
      copyWin T dst ren ls srcs body₂ = some (gs', lds, rest) := by
  cases body with
  | nil => simp [copyWin] at h
  | cons s₁ body =>
    cases body with
    | nil => simp [copyWin] at h
    | cons s₂ body₂ =>
      simp only [copyWin] at h
      rcases hd : s₁.dsts with _ | ⟨⟨g, ty⟩, _ | ⟨_, _⟩⟩
      · rw [hd] at h; simp at h
      · rw [hd] at h
        simp only at h
        by_cases hs : [s₁, s₂] = storeStmts T dst l g (renOp ren o)
        · rw [ite_eq_left hs] at h
          rcases hr : copyWin T dst ren ls srcs body₂ with _ | ⟨gs', lds', rest'⟩
          · rw [hr] at h; simp at h
          · rw [hr] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨g, gs', body₂, ?_, rfl, hr⟩
            rw [← hs]
            rfl
        · rw [ite_eq_right hs] at h; simp at h
      · rw [hd] at h; simp at h

theorem copyWin_snap_inv {T : Ty} {dst : Operand} {ren : Nat → Nat} {l : Leaf} {ls : List Leaf}
    {sn : Nat} {srcs : List LeafSrc} {body : List HStmt} {gs lds : List Nat}
    {rest : List HStmt}
    (h : copyWin T dst ren (l :: ls) (.snap sn :: srcs) body = some (gs, lds, rest)) :
    ∃ g gs' body₂, body = storeStmts T dst l g (.var sn) ++ body₂ ∧ gs = g :: gs' ∧
      copyWin T dst ren ls srcs body₂ = some (gs', lds, rest) := by
  cases body with
  | nil => simp [copyWin] at h
  | cons s₁ body =>
    cases body with
    | nil => simp [copyWin] at h
    | cons s₂ body₂ =>
      simp only [copyWin] at h
      rcases hd : s₁.dsts with _ | ⟨⟨g, ty⟩, _ | ⟨_, _⟩⟩
      · rw [hd] at h; simp at h
      · rw [hd] at h
        simp only at h
        by_cases hs : [s₁, s₂] = storeStmts T dst l g (.var sn)
        · rw [ite_eq_left hs] at h
          rcases hr : copyWin T dst ren ls srcs body₂ with _ | ⟨gs', lds', rest'⟩
          · rw [hr] at h; simp at h
          · rw [hr] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨g, gs', body₂, ?_, rfl, hr⟩
            rw [← hs]
            rfl
        · rw [ite_eq_right hs] at h; simp at h
      · rw [hd] at h; simp at h

theorem copyWin_slot_inv {T : Ty} {dst : Operand} {ren : Nat → Nat} {l : Leaf} {ls : List Leaf}
    {sl : Nat} {sT : Ty} {k : Nat} {leaf : Leaf} {srcs : List LeafSrc} {body : List HStmt}
    {gs lds : List Nat} {rest : List HStmt}
    (h : copyWin T dst ren (l :: ls) (.slot sl sT k leaf :: srcs) body = some (gs, lds, rest)) :
    ∃ g₁ g₂ ld gs' lds' body₂, body = loadStmts sT sl leaf g₁ ld ++
        storeStmts T dst l g₂ (.var ld) ++ body₂ ∧ gs = g₁ :: g₂ :: gs' ∧ lds = ld :: lds' ∧
      copyWin T dst ren ls srcs body₂ = some (gs', lds', rest) := by
  cases body with
  | nil => simp [copyWin] at h
  | cons s₁ body =>
  cases body with
  | nil => simp [copyWin] at h
  | cons s₂ body =>
  cases body with
  | nil => simp [copyWin] at h
  | cons s₃ body =>
  cases body with
  | nil => simp [copyWin] at h
  | cons s₄ body₂ =>
    simp only [copyWin] at h
    obtain ⟨d₁, hd₁⟩ : ∃ d₁, s₁.dsts = d₁ := ⟨_, rfl⟩
    obtain ⟨d₂, hd₂⟩ : ∃ d₂, s₂.dsts = d₂ := ⟨_, rfl⟩
    obtain ⟨d₃, hd₃⟩ : ∃ d₃, s₃.dsts = d₃ := ⟨_, rfl⟩
    rw [hd₁, hd₂, hd₃] at h
    rcases d₁ with _ | ⟨⟨g₁, ty₁⟩, _ | ⟨_, _⟩⟩ <;> rcases d₂ with _ | ⟨⟨ld, ty₂⟩, _ | ⟨_, _⟩⟩ <;>
      rcases d₃ with _ | ⟨⟨g₂, ty₃⟩, _ | ⟨_, _⟩⟩ <;> simp only at h <;> try (simp at h; done)
    by_cases hs : [s₁, s₂, s₃, s₄] = loadStmts sT sl leaf g₁ ld ++ storeStmts T dst l g₂ (.var ld)
    · rw [ite_eq_left hs] at h
      rcases hr : copyWin T dst ren ls srcs body₂ with _ | ⟨gs', lds', rest'⟩
      · rw [hr] at h; simp at h
      · rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨g₁, g₂, ld, gs', lds', body₂, ?_, rfl, rfl, hr⟩
        rw [← hs]
        rfl
    · rw [ite_eq_right hs] at h; simp at h

/-! ## What a source gives -/

/-- A source of a window is well-formed: a slot source reads leaf `k` of the layout of its type. -/
def LeafSrc.Ok (structs : List (String × List Ty)) : LeafSrc → Prop
  | .op _ => True
  | .snap _ => True
  | .slot _ sT k leaf => ∃ ls, aggLayout structs sT = some ls ∧ ls[k]? = some leaf

/-- The ids a source reads (the operand renamed, or the slot). -/
def LeafSrc.ids (ren : Nat → Nat) : LeafSrc → List Nat
  | .op o => (renOp ren o).ids
  | .snap l => [l]
  | .slot sl .. => [sl]

/-- What a source gives, in the environment and state where the window starts: an operand's value
    (renamed), or a value that fits, whose cells are leaf `k` of a slot. -/
inductive SrcAt (ren : Nat → Nat) (e : HEnv) (st : H.State) : LeafSrc → H.Val → Prop
  | op {o : Operand} {u : H.Val} : H.evalOp e (renOp ren o) = some u → SrcAt ren e st (.op o) u
  | snap {l : Nat} {u : H.Val} : e[l]? = some u → SrcAt ren e st (.snap l) u
  | slot {sl : Nat} {sT : Ty} {k : Nat} {leaf : Leaf} {b' : Nat} {bs : H.MemBlock} {u : H.Val} :
      e[sl]? = some (.ptr b' 0) → st.blocks[b']? = some bs → 32 * k + 32 ≤ bs.size →
      32 * k + 32 < 2 ^ 256 → st.cellsAt b' (32 * k) 32 = u.cells → u.fits leaf.ty = true →
      Ty.value leaf.ty = true → SrcAt ren e st (.slot sl sT k leaf) u

theorem SrcAt.slot_inv {ren : Nat → Nat} {e : HEnv} {st : H.State} {sl : Nat} {sT : Ty} {k : Nat}
    {leaf : Leaf} {u : H.Val} (h : SrcAt ren e st (.slot sl sT k leaf) u) :
    ∃ b' bs, e[sl]? = some (.ptr b' 0) ∧ st.blocks[b']? = some bs ∧ 32 * k + 32 ≤ bs.size ∧
      32 * k + 32 < 2 ^ 256 ∧ st.cellsAt b' (32 * k) 32 = u.cells ∧ u.fits leaf.ty = true ∧
      Ty.value leaf.ty = true := by
  cases h with
  | slot he hbs hle hlt hc hf hv => exact ⟨_, _, he, hbs, hle, hlt, hc, hf, hv⟩

/-- What a slot source needs to be read: some value; an operand source needs nothing, the run
    shows that it evaluates. -/
def SrcPre (ren : Nat → Nat) (e : HEnv) (st : H.State) : LeafSrc → Prop
  | .op _ => True
  | .snap _ => True
  | .slot sl sT k leaf => ∃ u, SrcAt ren e st (.slot sl sT k leaf) u

/-- A slot source is not in the destination's block. -/
def SrcDisj (d : Nat) (e : HEnv) : LeafSrc → Prop
  | .op _ => True
  | .snap _ => True
  | .slot sl .. => ∀ b', e[sl]? = some (.ptr b' 0) → b' ≠ d

theorem SrcAt.unique {ren : Nat → Nat} {e : HEnv} {st : H.State} {s : LeafSrc} {u u' : H.Val}
    (h : SrcAt ren e st s u) (h' : SrcAt ren e st s u') : u = u' := by
  cases s with
  | op o =>
    cases h with
    | op hv => cases h' with
      | op hv' => exact Option.some.inj (hv.symm.trans hv')
  | snap l =>
    cases h with
    | snap hv => cases h' with
      | snap hv' => exact Option.some.inj (hv.symm.trans hv')
  | slot sl sT k leaf =>
    obtain ⟨b₁, bs₁, he₁, -, -, -, hc₁, hf₁, hv⟩ := h.slot_inv
    obtain ⟨b₂, bs₂, he₂, -, -, -, hc₂, hf₂, -⟩ := h'.slot_inv
    rw [he₁] at he₂
    have hb : b₁ = b₂ := by simpa using he₂
    subst hb
    exact Option.some.inj ((H.load_of_cells hc₁ hf₁ hv).symm.trans (H.load_of_cells hc₂ hf₂ hv))

theorem SrcAt.frame {ren : Nat → Nat} {d : Nat} {e e₁ : HEnv} {st st₁ : H.State} {s : LeafSrc}
    {u : H.Val} (h : SrcAt ren e st s u) (hdj : SrcDisj d e s)
    (he : ∀ x ∈ s.ids ren, e₁[x]? = e[x]?)
    (hst : ∀ b', b' ≠ d → st₁.blocks[b']? = st.blocks[b']?) : SrcAt ren e₁ st₁ s u := by
  cases s with
  | op o =>
    cases h with
    | op hv =>
      refine .op ?_
      rw [← hv]
      cases o with
      | var x =>
        have := he (ren x) (by simp [LeafSrc.ids, renOp, Operand.ids])
        simpa [renOp, H.evalOp] using this
      | imm b n => rfl
  | snap l =>
    cases h with
    | snap hv =>
      refine .snap ?_
      rw [he l (by simp [LeafSrc.ids])]
      exact hv
  | slot sl sT k leaf =>
    obtain ⟨b', bs, hsl, hbs, hle, hlt, hc, hf, hv⟩ := h.slot_inv
    have hne := hdj b' hsl
    refine .slot ?_ (by rw [hst _ hne]; exact hbs) hle hlt ?_ hf hv
    · rw [he sl (by simp [LeafSrc.ids])]; exact hsl
    · rw [cellsAt_congr (hst _ hne)]; exact hc

theorem SrcPre.frame {ren : Nat → Nat} {d : Nat} {e e₁ : HEnv} {st st₁ : H.State} {s : LeafSrc}
    (h : SrcPre ren e st s) (hdj : SrcDisj d e s) (he : ∀ x ∈ s.ids ren, e₁[x]? = e[x]?)
    (hst : ∀ b', b' ≠ d → st₁.blocks[b']? = st.blocks[b']?) : SrcPre ren e₁ st₁ s := by
  cases s with
  | op o => trivial
  | snap l => trivial
  | slot sl sT k leaf =>
    obtain ⟨u, hu⟩ := h
    exact ⟨u, hu.frame hdj he hst⟩

theorem SrcDisj.frame {ren : Nat → Nat} {d : Nat} {e e₁ : HEnv} {s : LeafSrc}
    (h : SrcDisj d e s) (he : ∀ x ∈ s.ids ren, e₁[x]? = e[x]?) : SrcDisj d e₁ s := by
  cases s with
  | op o => trivial
  | snap l => trivial
  | slot sl sT k leaf =>
    intro b' hb'
    apply h
    rw [← he sl (by simp [LeafSrc.ids])]
    exact hb'

theorem forall₂_dep {α β : Type} {R S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (f : ∀ a ∈ l₁, ∀ b, R a b → S a b) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (f _ (List.mem_cons_self ..) _ hr) (ih fun a ha b hb =>
      f a (List.mem_cons_of_mem _ ha) b hb)

theorem mem_cons_left {α : Type} (a : α) {xs ys : List α} {x : α} (h : x ∈ xs ++ ys) :
    x ∈ (a :: xs) ++ ys := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
  · exact List.mem_append_right _ h

theorem mem_cons_left4 {α : Type} (a b c : α) {xs ys : List α} {x : α} (h : x ∈ xs ++ ys) :
    x ∈ (a :: b :: xs) ++ (c :: ys) := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem mem_cons_left4' {α : Type} (a b : α) {xs ys : List α} {x : α} (h : x ∈ xs ++ ys) :
    x ∈ (a :: xs) ++ (b :: ys) := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem insert_get_ne' {e : HEnv} {g x : Nat} {v : H.Val} (h : g ≠ x) : (e.insert g v)[x]? = e[x]? := by
  rw [insert_get, ite_eq_right h]

/-! ## Running the load of a leaf out of a slot -/

/-- Running the leaf load out of the slot `sl` (a block `b'` of the layout of `T`): the value, bound. -/
theorem loadStmts_run {e : HEnv} {st : H.State} {T : Ty} {sl g ld b' k : Nat} {leaf : Leaf}
    {u : H.Val} {bs : H.MemBlock} {rest : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (he : e[sl]? = some (.ptr b' 0))
    (hoff : gepOffset c.structs (H.Val.word fun _ => 0) (.ptr T) leaf.vals = some (32 * k))
    (hlt : 32 * k + 32 < 2 ^ 256) (hb : st.blocks[b']? = some bs) (hsz : 32 * k + 32 ≤ bs.size)
    (hc : st.cellsAt b' (32 * k) 32 = u.cells) (hv : u.fits leaf.ty = true)
    (hty : Ty.value leaf.ty = true)
    (h : ExecBodyO (HLang c I) C e (loadStmts T sl leaf g ld ++ rest) st o') :
    ExecBodyO (HLang c I) C ((e.insert g (.ptr b' (32 * k))).insert ld u) rest st o' := by
  have hlist : loadStmts T sl leaf g ld ++ rest =
      ⟨[(g, .ptr leaf.ty)], .gep (.ptr T) (.var sl) leaf.idxs⟩ ::
        ⟨[(ld, leaf.ty)], .base (.mload (.var g) leaf.ty)⟩ :: rest := by simp [loadStmts, loadAt]
  rw [hlist] at h
  have h₁ := exec_gep_path (c := c) (I := I) (C := C) (base := .var sl)
    (by simpa [H.evalOp] using he) (gepOffset_leaf c.structs st T leaf hoff) h
  rw [show (0 + 32 * k) % 2 ^ 256 = 32 * k from by
    rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)] at h₁
  exact exec_mload_leaf (c := c) (I := I) (C := C) (by simp) hty hb hsz hlt
    (H.load_of_cells hc hv hty) hv h₁

/-! ## Running a window -/

/-- Running the window of the leaves `ls` (from leaf `k₀` of the aggregate at `dst`) from their
    sources: the stores and copies do not halt (the block `d` has the room, no offset wraps), each
    leaf is written with the value of its source (`SrcAt`; an operand's value is shown to exist,
    and to fit the leaf, by the run), and the environment changes at the new ids only. -/
theorem copyWin_run {T : Ty} {dst : Operand} {ren : Nat → Nat} {d off : Nat} :
    ∀ (ls : List Leaf) (srcs : List LeafSrc) (k₀ : Nat) (body : List HStmt) (gs lds : List Nat)
      (rest : List HStmt) (e : HEnv) (st : H.State) (blk : H.MemBlock)
      (o' : BOut H.Val H.State H.Outcome),
    copyWin T dst ren ls srcs body = some (gs, lds, rest) →
    H.evalOp e dst = some (.ptr d off) →
    (∀ i l, ls[i]? = some l → Ty.value l.ty = true ∧
      gepOffset c.structs (H.Val.word fun _ => 0) (.ptr T) l.vals = some (32 * (k₀ + i))) →
    (∀ s ∈ srcs, s.Ok c.structs ∧ SrcPre ren e st s ∧ SrcDisj d e s) →
    st.blocks[d]? = some blk → off + 32 * (k₀ + ls.length) ≤ blk.size →
    off + 32 * (k₀ + ls.length) < 2 ^ 256 →
    (∀ x ∈ gs ++ lds, x ∉ dst.ids ∧ ∀ s ∈ srcs, x ∉ s.ids ren) → (∀ g ∈ gs, g ∉ lds) →
    ExecBodyO (HLang c I) C e body st o' →
    ∃ us e₁, List.Forall₂ (fun (u : H.Val) (l : Leaf) => u.fits l.ty = true) us ls ∧
      List.Forall₂ (SrcAt ren e st) srcs us ∧ (∀ x, x ∉ gs ++ lds → e₁[x]? = e[x]?) ∧
      ExecBodyO (HLang c I) C e₁ rest (writeLeaves st d (off + 32 * k₀) us) o'
  | [], srcs, k₀, body, gs, lds, rest, e, st, blk, o', hw, _, _, _, _, _, _, _, _, h => by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := copyWin_nil_inv hw
    exact ⟨[], e, .nil, .nil, fun _ _ => rfl, by simpa [writeLeaves] using h⟩
  | l :: ls, [], k₀, body, gs, lds, rest, e, st, blk, o', hw, _, _, _, _, _, _, _, _, h => by
    simp [copyWin] at hw
  | l :: ls, .op o :: srcs, k₀, body, gs, lds, rest, e, st, blk, o', hw, hb, hlay, hsrc, hbl, hle,
      hlt, hfr, hdis, h => by
    obtain ⟨g, gs', body₂, hbody, rfl, hw'⟩ := copyWin_op_inv hw
    obtain ⟨hv, hgo⟩ := hlay 0 l (by simp)
    have hgn := hfr g (by simp)
    rw [hbody] at h
    have hlist : storeStmts T dst l g (renOp ren o) ++ body₂ =
        ⟨[(g, .ptr l.ty)], .gep (.ptr T) dst l.idxs⟩ ::
          ⟨[], .base (.mstore (.var g) (renOp ren o) l.ty)⟩ :: body₂ := by
      simp [storeStmts]
    rw [hlist] at h
    simp only [List.length_cons] at hle hlt
    have hjlt : off + 32 * k₀ < 2 ^ 256 := by omega
    have hoff := gepOffset_leaf c.structs st T l (n := 32 * k₀) (by simpa using hgo)
    have h₁ := exec_gep_path (c := c) (I := I) (C := C) hb hoff h
    rw [Nat.mod_eq_of_lt hjlt] at h₁
    have hg₁ : (e.insert g (.ptr d (off + 32 * k₀)))[g]? = some (.ptr d (off + 32 * k₀)) := by
      simp
    obtain ⟨y, hy, hfy, h₂⟩ := exec_mstore_leaf (c := c) (I := I) (C := C) hg₁ hv hbl
      (by omega) (by omega) h₁
    rw [evalOp_insert_ne' e _ (hgn.2 (.op o) (List.mem_cons_self ..))] at hy
    obtain ⟨blk₁, hbl₁, hsz₁, -⟩ := write_size_get st d (off + 32 * k₀) y.cells hbl
    have hst₁ : ∀ b', b' ≠ d → (st.write (.at d (off + 32 * k₀)) y.cells).blocks[b']? =
        st.blocks[b']? := fun b' hne => write_blocks_get?_ne st _ hne
    have hbase₁ : H.evalOp (e.insert g (.ptr d (off + 32 * k₀))) dst = some (.ptr d off) := by
      rw [evalOp_insert_ne' e _ hgn.1]; exact hb
    have hfsrc : ∀ s' ∈ srcs, ∀ x ∈ s'.ids ren, g ≠ x := fun s' hs' x hx hh =>
      hgn.2 s' (List.mem_cons_of_mem _ hs') (by rw [hh]; exact hx)
    obtain ⟨us', e₂, hfit', hsrc', he₂, hrun⟩ := copyWin_run ls srcs (k₀ + 1) body₂ gs' lds rest
      (e.insert g (.ptr d (off + 32 * k₀))) (st.write (.at d (off + 32 * k₀)) y.cells) blk₁ o'
      hw' hbase₁
      (fun i l' hi => by
        have := hlay (i + 1) l' (by simpa using hi)
        rwa [show k₀ + (i + 1) = k₀ + 1 + i by omega] at this)
      (fun s' hs' =>
        have hs'' := hsrc s' (List.mem_cons_of_mem _ hs')
        ⟨hs''.1, hs''.2.1.frame hs''.2.2 (fun x hx => insert_get_ne' (hfsrc s' hs' x hx)) hst₁,
          hs''.2.2.frame (ren := ren) (fun x hx => insert_get_ne' (hfsrc s' hs' x hx))⟩)
      hbl₁ (by rw [hsz₁]; omega) (by omega)
      (fun x hx => by
        have := hfr x (mem_cons_left g hx)
        exact ⟨this.1, fun s' hs' => this.2 s' (List.mem_cons_of_mem _ hs')⟩)
      (fun g' hg' => hdis g' (List.mem_cons_of_mem _ hg')) h₂
    refine ⟨y :: us', e₂, .cons hfy hfit', .cons (.op hy) ?_, fun x hx => ?_, ?_⟩
    · refine forall₂_dep hsrc' (fun s' hs' u' hu' => hu'.frame
        ((hsrc s' (List.mem_cons_of_mem _ hs')).2.2.frame (ren := ren)
          (fun x hx => insert_get_ne' (hfsrc s' hs' x hx)))
        (fun x hx => ?_) (fun b' hne => ?_))
      · exact (insert_get_ne' (hfsrc s' hs' x hx)).symm
      · exact (hst₁ b' hne).symm
    · have hx1 : x ∉ gs' ++ lds := fun hm => hx (mem_cons_left g hm)
      have hxg : g ≠ x := fun hh => hx (List.mem_append_left _ (by rw [← hh]; exact List.mem_cons_self ..))
      rw [he₂ x hx1, insert_get_ne' hxg]
    · have : writeLeaves st d (off + 32 * k₀) (y :: us') =
          writeLeaves (st.write (.at d (off + 32 * k₀)) y.cells) d (off + 32 * (k₀ + 1)) us' := by
        simp only [writeLeaves]
        rw [show off + 32 * k₀ + 32 = off + 32 * (k₀ + 1) by omega]
      rw [this]
      exact hrun
  | l :: ls, .snap sn :: srcs, k₀, body, gs, lds, rest, e, st, blk, o', hw, hb, hlay, hsrc, hbl, hle,
      hlt, hfr, hdis, h => by
    obtain ⟨g, gs', body₂, hbody, rfl, hw'⟩ := copyWin_snap_inv hw
    obtain ⟨hv, hgo⟩ := hlay 0 l (by simp)
    have hgn := hfr g (by simp)
    rw [hbody] at h
    have hlist : storeStmts T dst l g (.var sn) ++ body₂ =
        ⟨[(g, .ptr l.ty)], .gep (.ptr T) dst l.idxs⟩ ::
          ⟨[], .base (.mstore (.var g) (.var sn) l.ty)⟩ :: body₂ := by
      simp [storeStmts]
    rw [hlist] at h
    simp only [List.length_cons] at hle hlt
    have hjlt : off + 32 * k₀ < 2 ^ 256 := by omega
    have hoff := gepOffset_leaf c.structs st T l (n := 32 * k₀) (by simpa using hgo)
    have h₁ := exec_gep_path (c := c) (I := I) (C := C) hb hoff h
    rw [Nat.mod_eq_of_lt hjlt] at h₁
    have hg₁ : (e.insert g (.ptr d (off + 32 * k₀)))[g]? = some (.ptr d (off + 32 * k₀)) := by
      simp
    obtain ⟨y, hy, hfy, h₂⟩ := exec_mstore_leaf (c := c) (I := I) (C := C) hg₁ hv hbl
      (by omega) (by omega) h₁
    rw [evalOp_insert_ne' e _ (hgn.2 (.snap sn) (List.mem_cons_self ..))] at hy
    obtain ⟨blk₁, hbl₁, hsz₁, -⟩ := write_size_get st d (off + 32 * k₀) y.cells hbl
    have hst₁ : ∀ b', b' ≠ d → (st.write (.at d (off + 32 * k₀)) y.cells).blocks[b']? =
        st.blocks[b']? := fun b' hne => write_blocks_get?_ne st _ hne
    have hbase₁ : H.evalOp (e.insert g (.ptr d (off + 32 * k₀))) dst = some (.ptr d off) := by
      rw [evalOp_insert_ne' e _ hgn.1]; exact hb
    have hfsrc : ∀ s' ∈ srcs, ∀ x ∈ s'.ids ren, g ≠ x := fun s' hs' x hx hh =>
      hgn.2 s' (List.mem_cons_of_mem _ hs') (by rw [hh]; exact hx)
    obtain ⟨us', e₂, hfit', hsrc', he₂, hrun⟩ := copyWin_run ls srcs (k₀ + 1) body₂ gs' lds rest
      (e.insert g (.ptr d (off + 32 * k₀))) (st.write (.at d (off + 32 * k₀)) y.cells) blk₁ o'
      hw' hbase₁
      (fun i l' hi => by
        have := hlay (i + 1) l' (by simpa using hi)
        rwa [show k₀ + (i + 1) = k₀ + 1 + i by omega] at this)
      (fun s' hs' =>
        have hs'' := hsrc s' (List.mem_cons_of_mem _ hs')
        ⟨hs''.1, hs''.2.1.frame hs''.2.2 (fun x hx => insert_get_ne' (hfsrc s' hs' x hx)) hst₁,
          hs''.2.2.frame (ren := ren) (fun x hx => insert_get_ne' (hfsrc s' hs' x hx))⟩)
      hbl₁ (by rw [hsz₁]; omega) (by omega)
      (fun x hx => by
        have := hfr x (mem_cons_left g hx)
        exact ⟨this.1, fun s' hs' => this.2 s' (List.mem_cons_of_mem _ hs')⟩)
      (fun g' hg' => hdis g' (List.mem_cons_of_mem _ hg')) h₂
    refine ⟨y :: us', e₂, .cons hfy hfit', .cons (.snap hy) ?_, fun x hx => ?_, ?_⟩
    · refine forall₂_dep hsrc' (fun s' hs' u' hu' => hu'.frame
        ((hsrc s' (List.mem_cons_of_mem _ hs')).2.2.frame (ren := ren)
          (fun x hx => insert_get_ne' (hfsrc s' hs' x hx)))
        (fun x hx => ?_) (fun b' hne => ?_))
      · exact (insert_get_ne' (hfsrc s' hs' x hx)).symm
      · exact (hst₁ b' hne).symm
    · have hx1 : x ∉ gs' ++ lds := fun hm => hx (mem_cons_left g hm)
      have hxg : g ≠ x := fun hh => hx (List.mem_append_left _ (by rw [← hh]; exact List.mem_cons_self ..))
      rw [he₂ x hx1, insert_get_ne' hxg]
    · have : writeLeaves st d (off + 32 * k₀) (y :: us') =
          writeLeaves (st.write (.at d (off + 32 * k₀)) y.cells) d (off + 32 * (k₀ + 1)) us' := by
        simp only [writeLeaves]
        rw [show off + 32 * k₀ + 32 = off + 32 * (k₀ + 1) by omega]
      rw [this]
      exact hrun
  | l :: ls, .slot sl sT k leaf :: srcs, k₀, body, gs, lds, rest, e, st, blk, o', hw, hb, hlay,
      hsrc, hbl, hle, hlt, hfr, hdis, h => by
    obtain ⟨g₁, g₂, ld, gs', lds', body₂, hbody, rfl, rfl, hw'⟩ := copyWin_slot_inv hw
    obtain ⟨hv, hgo⟩ := hlay 0 l (by simp)
    obtain ⟨hok, hpre, hdj⟩ := hsrc _ (List.mem_cons_self ..)
    obtain ⟨lsS, hlsS, hleaf⟩ := hok
    obtain ⟨-, -, -, -, -, hlk⟩ := aggLayout_spec hlsS
    obtain ⟨-, hgl⟩ := hlk k leaf hleaf
    obtain ⟨u, hsl⟩ := hpre
    obtain ⟨b', bs, he, hbs, hle', hlt', hc, hfits, hvl⟩ := hsl.slot_inv
    have hne : b' ≠ d := hdj b' he
    have hgn₁ := hfr g₁ (List.mem_append_left _ (List.mem_cons_self ..))
    have hgn₂ := hfr g₂ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hldn := hfr ld (List.mem_append_right _ (List.mem_cons_self ..))
    have hne₂ : g₂ ≠ ld := fun hh => hdis g₂ (by simp) (by rw [hh]; exact List.mem_cons_self ..)
    rw [hbody, List.append_assoc] at h
    have h₂ := loadStmts_run (c := c) (I := I) (C := C) he hgl hlt' hbs hle' hc hfits hvl h
    have hlist : storeStmts T dst l g₂ (.var ld) ++ body₂ =
        ⟨[(g₂, .ptr l.ty)], .gep (.ptr T) dst l.idxs⟩ ::
          ⟨[], .base (.mstore (.var g₂) (.var ld) l.ty)⟩ :: body₂ := by
      simp [storeStmts]
    rw [hlist] at h₂
    simp only [List.length_cons] at hle hlt
    have hjlt : off + 32 * k₀ < 2 ^ 256 := by omega
    have hbase₂ : H.evalOp ((e.insert g₁ (.ptr b' (32 * k))).insert ld u) dst =
        some (.ptr d off) := by
      rw [evalOp_insert_ne' _ _ hldn.1, evalOp_insert_ne' e _ hgn₁.1]; exact hb
    have hoff := gepOffset_leaf c.structs st T l (n := 32 * k₀) (by simpa using hgo)
    have h₃ := exec_gep_path (c := c) (I := I) (C := C) hbase₂ hoff h₂
    rw [Nat.mod_eq_of_lt hjlt] at h₃
    have hg₂ : (((e.insert g₁ (.ptr b' (32 * k))).insert ld u).insert g₂
        (.ptr d (off + 32 * k₀)))[g₂]? = some (.ptr d (off + 32 * k₀)) := by simp
    obtain ⟨y, hy, hfy, h₄⟩ := exec_mstore_leaf (c := c) (I := I) (C := C) hg₂ hv hbl
      (by omega) (by omega) h₃
    have hyu : y = u := by
      have : H.evalOp (((e.insert g₁ (.ptr b' (32 * k))).insert ld u).insert g₂
          (.ptr d (off + 32 * k₀))) (.var ld) = some u := by
        show (((e.insert g₁ (.ptr b' (32 * k))).insert ld u).insert g₂
          (.ptr d (off + 32 * k₀)))[ld]? = some u
        rw [insert_get_ne' hne₂]
        simp
      rw [this] at hy
      exact (Option.some.inj hy).symm
    subst hyu
    obtain ⟨blk₁, hbl₁, hsz₁, -⟩ := write_size_get st d (off + 32 * k₀) y.cells hbl
    have hst₁ : ∀ b'', b'' ≠ d → (st.write (.at d (off + 32 * k₀)) y.cells).blocks[b'']? =
        st.blocks[b'']? := fun b'' hne => write_blocks_get?_ne st _ hne
    have henv : ∀ x, g₁ ≠ x → ld ≠ x → g₂ ≠ x →
        (((e.insert g₁ (.ptr b' (32 * k))).insert ld y).insert g₂ (.ptr d (off + 32 * k₀)))[x]? =
          e[x]? := by
      intro x h1 h2 h3
      rw [insert_get_ne' h3, insert_get_ne' h2, insert_get_ne' h1]
    have hbase₃ : H.evalOp (((e.insert g₁ (.ptr b' (32 * k))).insert ld y).insert g₂
        (.ptr d (off + 32 * k₀))) dst = some (.ptr d off) := by
      rw [evalOp_insert_ne' _ _ hgn₂.1, evalOp_insert_ne' _ _ hldn.1,
        evalOp_insert_ne' e _ hgn₁.1]
      exact hb
    have hfsrc : ∀ s' ∈ srcs, ∀ x ∈ s'.ids ren, g₁ ≠ x ∧ ld ≠ x ∧ g₂ ≠ x := fun s' hs' x hx =>
      ⟨fun hh => hgn₁.2 s' (List.mem_cons_of_mem _ hs') (by rw [hh]; exact hx),
       fun hh => hldn.2 s' (List.mem_cons_of_mem _ hs') (by rw [hh]; exact hx),
       fun hh => hgn₂.2 s' (List.mem_cons_of_mem _ hs') (by rw [hh]; exact hx)⟩
    have hfe : ∀ s' ∈ srcs, ∀ x ∈ s'.ids ren,
        (((e.insert g₁ (.ptr b' (32 * k))).insert ld y).insert g₂ (.ptr d (off + 32 * k₀)))[x]? =
          e[x]? := fun s' hs' x hx =>
      let q := hfsrc s' hs' x hx
      henv x q.1 q.2.1 q.2.2
    obtain ⟨us', e₂, hfit', hsrc', he₂, hrun⟩ := copyWin_run ls srcs (k₀ + 1) body₂ gs' lds' rest
      (((e.insert g₁ (.ptr b' (32 * k))).insert ld y).insert g₂ (.ptr d (off + 32 * k₀)))
      (st.write (.at d (off + 32 * k₀)) y.cells) blk₁ o' hw' hbase₃
      (fun i l' hi => by
        have := hlay (i + 1) l' (by simpa using hi)
        rwa [show k₀ + (i + 1) = k₀ + 1 + i by omega] at this)
      (fun s' hs' =>
        have hs'' := hsrc s' (List.mem_cons_of_mem _ hs')
        ⟨hs''.1, hs''.2.1.frame hs''.2.2 (hfe s' hs') hst₁,
          hs''.2.2.frame (ren := ren) (hfe s' hs')⟩)
      hbl₁ (by rw [hsz₁]; omega) (by omega)
      (fun x hx => by
        have := hfr x (mem_cons_left4 g₁ g₂ ld hx)
        exact ⟨this.1, fun s' hs' => this.2 s' (List.mem_cons_of_mem _ hs')⟩)
      (fun g' hg' hm => hdis g' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'))
        (List.mem_cons_of_mem _ hm)) h₄
    refine ⟨y :: us', e₂, .cons hfy hfit', .cons (.slot he hbs hle' hlt' hc hfits hvl) ?_,
      fun x hx => ?_, ?_⟩
    · refine forall₂_dep hsrc' (fun s' hs' u' hu' => hu'.frame
        ((hsrc s' (List.mem_cons_of_mem _ hs')).2.2.frame (ren := ren) (hfe s' hs'))
        (fun x hx => ?_) (fun b'' hne => ?_))
      · exact (hfe s' hs' x hx).symm
      · exact (hst₁ b'' hne).symm
    · have hx' : x ∉ gs' ++ lds' := fun hm => hx (mem_cons_left4 g₁ g₂ ld hm)
      have h1 : g₁ ≠ x := fun hh => hx (List.mem_append_left _ (by rw [← hh]; exact List.mem_cons_self ..))
      have h2 : ld ≠ x := fun hh => hx (List.mem_append_right _ (by rw [← hh]; exact List.mem_cons_self ..))
      have h3 : g₂ ≠ x := fun hh => hx (List.mem_append_left _ (by
        rw [← hh]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      rw [he₂ x hx', henv x h1 h2 h3]
    · have : writeLeaves st d (off + 32 * k₀) (y :: us') =
          writeLeaves (st.write (.at d (off + 32 * k₀)) y.cells) d (off + 32 * (k₀ + 1)) us' := by
        simp only [writeLeaves]
        rw [show off + 32 * k₀ + 32 = off + 32 * (k₀ + 1) by omega]
      rw [this]
      exact hrun


/-! ## Running the loads of an aggregate `mload` -/

theorem loadWin_nil_inv {T : Ty} {base : Operand} {ls : List Leaf} {body : List HStmt}
    {gs ids : List Nat} {rest : List HStmt}
    (h : loadWin T base ls [] body = some (gs, ids, rest)) : gs = [] ∧ ids = [] ∧ rest = body := by
  simp only [loadWin, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

theorem loadWin_cons_inv {T : Ty} {base : Operand} {ls : List Leaf} {i l : Nat}
    {ps : List (Nat × Nat)} {body : List HStmt} {gs ids : List Nat} {rest : List HStmt}
    (h : loadWin T base ls ((i, l) :: ps) body = some (gs, ids, rest)) :
    ∃ leaf g gs' ids' body₂, ls[i]? = some leaf ∧ body = loadAt T base leaf g l ++ body₂ ∧
      gs = g :: gs' ∧ ids = l :: ids' ∧ loadWin T base ls ps body₂ = some (gs', ids', rest) := by
  cases body with
  | nil => simp [loadWin] at h
  | cons s₁ body =>
    cases body with
    | nil => simp [loadWin] at h
    | cons s₂ body₂ =>
      simp only [loadWin] at h
      obtain ⟨y, hy⟩ : ∃ y, ls[i]? = y := ⟨_, rfl⟩
      rw [hy] at h
      rcases y with _ | leaf
      · simp at h
      rcases hd : s₁.dsts with _ | ⟨⟨g, ty⟩, _ | ⟨_, _⟩⟩
      · rw [hd] at h; simp at h
      · rw [hd] at h
        simp only at h
        by_cases hs : [s₁, s₂] = loadAt T base leaf g l
        · rw [ite_eq_left hs] at h
          rcases hr : loadWin T base ls ps body₂ with _ | ⟨gs', ids', rest'⟩
          · rw [hr] at h; simp at h
          · rw [hr] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨leaf, g, gs', ids', body₂, hy, ?_, rfl, rfl, hr⟩
            rw [← hs]
            rfl
        · rw [ite_eq_right hs] at h; simp at h
      · rw [hd] at h; simp at h

theorem value_scalarTy {τ : Ty} (h : Ty.value τ = true) : (∃ n, τ = .int n) ∨ ∃ p, τ = .ptr p := by
  cases τ <;> simp_all [Ty.value]

/-- Running the loads of the leaves `pairs` of an aggregate at `base`, a pointer into the block `blk`
    that has the room for each leaf: they do not halt (a leaf the state loads), each load id is
    bound to the value of its leaf, and the environment changes at the new ids only. -/
theorem loadWin_run {T : Ty} {base : Operand} {ls : List Leaf} {d off : Nat} {blk : H.MemBlock}
    {st : H.State} :
    ∀ (pairs : List (Nat × Nat)) (body : List HStmt) (gs ids : List Nat) (rest : List HStmt)
      (e : HEnv) (o' : BOut H.Val H.State H.Outcome),
    loadWin T base ls pairs body = some (gs, ids, rest) →
    H.evalOp e base = some (.ptr d off) →
    (∀ i l, ls[i]? = some l → Ty.value l.ty = true ∧
      gepOffset c.structs (H.Val.word fun _ => 0) (.ptr T) l.vals = some (32 * i)) →
    st.blocks[d]? = some blk →
    (∀ p ∈ pairs, off + 32 * p.1 + 32 ≤ blk.size ∧ off + 32 * p.1 + 32 < 2 ^ 256) →
    (∀ p ∈ pairs, ∃ l u, ls[p.1]? = some l ∧ st.load d (off + 32 * p.1) l.ty = some u) →
    (∀ x ∈ gs ++ ids, x ∉ base.ids) → (∀ g ∈ gs, g ∉ ids) → ids.Nodup →
    ExecBodyO (HLang c I) C e body st o' →
    ∃ e₁, (∀ x, x ∉ gs ++ ids → e₁[x]? = e[x]?) ∧
      (∀ p ∈ pairs, ∃ l u, ls[p.1]? = some l ∧ st.load d (off + 32 * p.1) l.ty = some u ∧
        e₁[p.2]? = some u) ∧
      ExecBodyO (HLang c I) C e₁ rest st o'
  | [], body, gs, ids, rest, e, o', hw, _, _, _, _, _, _, _, _, h => by
    obtain ⟨rfl, rfl, rfl⟩ := loadWin_nil_inv hw
    exact ⟨e, fun _ _ => rfl, fun p hp => by simp at hp, h⟩
  | (i, l) :: ps, body, gs, ids, rest, e, o', hw, hb, hlay, hbl, hroom, hld, hfr, hdis, hnd, h => by
    obtain ⟨leaf, g, gs', ids', body₂, hleaf, hbody, rfl, rfl, hw'⟩ := loadWin_cons_inv hw
    obtain ⟨hv, hgo⟩ := hlay i leaf hleaf
    have hgn := hfr g (by simp)
    have hln := hfr l (by simp)
    rw [hbody] at h
    have hlist : loadAt T base leaf g l ++ body₂ =
        ⟨[(g, .ptr leaf.ty)], .gep (.ptr T) base leaf.idxs⟩ ::
          ⟨[(l, leaf.ty)], .base (.mload (.var g) leaf.ty)⟩ :: body₂ := by simp [loadAt]
    rw [hlist] at h
    obtain ⟨hr₁, hr₂⟩ := hroom (i, l) (by simp)
    simp only at hr₁ hr₂
    have h₁ := exec_gep_path (c := c) (I := I) (C := C) hb
      (gepOffset_leaf c.structs st T leaf hgo) h
    rw [Nat.mod_eq_of_lt (by omega : off + 32 * i < 2 ^ 256)] at h₁
    obtain ⟨leaf', u, hleaf', hu⟩ := hld (i, l) (by simp)
    simp only at hleaf' hu
    rw [hleaf] at hleaf'
    cases hleaf'
    have hfit : u.fits leaf.ty = true :=
      H.State.load_fits st (value_scalarTy hv) hu
    have h₂ := exec_mload_leaf (c := c) (I := I) (C := C) (by simp) hv hbl hr₁ hr₂ hu hfit h₁
    have hbase₂ : H.evalOp ((e.insert g (.ptr d (off + 32 * i))).insert l u) base =
        some (.ptr d off) := by
      rw [evalOp_insert_ne' _ _ hln, evalOp_insert_ne' e _ hgn]; exact hb
    obtain ⟨e₁, hfrm, hpairs, hrest⟩ := loadWin_run ps body₂ gs' ids' rest
      ((e.insert g (.ptr d (off + 32 * i))).insert l u) o' hw' hbase₂ hlay hbl
      (fun p hp => hroom p (List.mem_cons_of_mem _ hp))
      (fun p hp => hld p (List.mem_cons_of_mem _ hp))
      (fun x hx => hfr x (mem_cons_left4' g l hx)) (fun g' hg' hm => hdis g' (List.mem_cons_of_mem _ hg') (List.mem_cons_of_mem _ hm))
      (List.nodup_cons.mp hnd).2 h₂
    refine ⟨e₁, fun x hx => ?_, fun p hp => ?_, hrest⟩
    · have hx' : x ∉ gs' ++ ids' := fun hm => hx (mem_cons_left4' g l hm)
      have hxg : g ≠ x := fun hh => hx (List.mem_append_left _ (by rw [← hh]; exact List.mem_cons_self ..))
      have hxl : l ≠ x := fun hh => hx (List.mem_append_right _ (by rw [← hh]; exact List.mem_cons_self ..))
      rw [hfrm x hx', insert_get_ne' hxl, insert_get_ne' hxg]
    · rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨leaf, u, hleaf, hu, ?_⟩
        have hl' : l ∉ gs' ++ ids' := by
          intro hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hdis l (List.mem_cons_of_mem _ hm) (List.mem_cons_self ..) |>.elim
          · exact (List.nodup_cons.mp hnd).1 hm
        rw [hfrm l hl']
        simp
      · exact hpairs p hp

/-! ## The base of a window -/

/-- A `gep` of a base is stuck, or has a value for it. -/
theorem stepInst_gep_shape (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (T : Ty)
    (base : Operand) (idxs : List Operand) :
    (∃ vals st₂ b, H.stepInst c I e st (.gep (.ptr T) base idxs) = .ok vals st₂ ∧
      H.evalOp e base = some b) ∨
    ∃ msg, H.stepInst c I e st (.gep (.ptr T) base idxs) = .stuck msg := by
  rcases hb : H.evalOp e base with _ | b
  · right
    simp [H.stepInst, hb]
  · rcases hi : idxs.mapM (H.evalOp e) with _ | is
    · right
      simp [H.stepInst, hb, hi]
    · by_cases hs : (b.isScalar && is.all H.Val.isScalar) = true
      · rcases hg : gepOffset c.structs st.word (.ptr T) is with _ | off
        · right
          simp [H.stepInst, hb, hi, hs, hg]
        · left
          cases b with
          | ptr d o =>
            exact ⟨[.ptr d ((o + off) % 2 ^ 256)], st, .ptr d o,
              by simp [H.stepInst, hb, hi, hs, hg], rfl⟩
          | int bits n =>
            exact ⟨[.int 256 ((n + off) % 2 ^ 256)], st, .int bits n,
              by simp [H.stepInst, hb, hi, hs, hg], rfl⟩
          | agg vs => simp [H.Val.isScalar] at hs
      · right
        simp [H.stepInst, hb, hi, hs]

/-- A run that starts with a `gep` has a value for the base. -/
theorem exec_gep_base {C : CallRel (HLang c I)} {T : Ty} {base : Operand} {idxs : List Operand}
    {dsts : List (Nat × Ty)} {rest : List HStmt} {e : HEnv} {st : H.State}
    {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C e (⟨dsts, .gep (.ptr T) base idxs⟩ :: rest) st o') :
    ∃ x, H.evalOp e base = some x := by
  have hshape := stepInst_gep_shape c I e st T base idxs
  rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, -, -⟩ | ⟨x, hs, -⟩ |
      ⟨g', as, vs, rs, st₁, e₁, hi, -⟩ | ⟨g', as, vs, x, hi, -⟩
  · cases hs with
    | ok hi =>
      have hi' : H.stepInst c I e st (.gep (.ptr T) base idxs) = .ok _ _ := hi
      rcases hshape with ⟨vals, st₂, b, -, hb⟩ | ⟨msg, hmsg⟩
      · exact ⟨b, hb⟩
      · rw [hmsg] at hi'
        cases hi'
    | alloca hsx => simp at hsx
    | objAlloc hsx => simp at hsx
    | malloc hsx => simp at hsx
  · cases hs with
    | exit hi =>
      have hi' : H.stepInst c I e st (.gep (.ptr T) base idxs) = .exit _ := hi
      rcases hshape with ⟨vals, st₂, b, hok, -⟩ | ⟨msg, hmsg⟩
      · rw [hok] at hi'
        cases hi'
      · rw [hmsg] at hi'
        cases hi'
    | ub hi =>
      have hi' : H.stepInst c I e st (.gep (.ptr T) base idxs) = .ub := hi
      rcases hshape with ⟨vals, st₂, b, hok, -⟩ | ⟨msg, hmsg⟩
      · rw [hok] at hi'
        cases hi'
      · rw [hmsg] at hi'
        cases hi'
    | exhausted hsx => simp at hsx
  · simp at hi
  · simp at hi

/-- The run of a window starts by evaluating the destination, if the first leaf is a store, or after
    the first leaf's load, if it is a copy: the destination has a value. -/
theorem copyWin_base {C : CallRel (HLang c I)} {T : Ty} {dst : Operand} {ren : Nat → Nat}
    {l : Leaf} {ls : List Leaf} {srcs : List LeafSrc} {body : List HStmt} {gs lds : List Nat}
    {rest : List HStmt} {e : HEnv} {st : H.State} {o' : BOut H.Val H.State H.Outcome}
    (hw : copyWin T dst ren (l :: ls) srcs body = some (gs, lds, rest))
    (hsrc : ∀ s ∈ srcs, s.Ok c.structs ∧ SrcPre ren e st s)
    (hfr : ∀ x ∈ gs ++ lds, x ∉ dst.ids ∧ ∀ s ∈ srcs, x ∉ s.ids ren)
    (h : ExecBodyO (HLang c I) C e body st o') : ∃ x, H.evalOp e dst = some x := by
  cases srcs with
  | nil => simp [copyWin] at hw
  | cons s₀ srcs =>
    cases s₀ with
    | op o =>
      obtain ⟨g, gs', body₂, hbody, -, -⟩ := copyWin_op_inv hw
      rw [hbody] at h
      have hlist : storeStmts T dst l g (renOp ren o) ++ body₂ =
          ⟨[(g, .ptr l.ty)], .gep (.ptr T) dst l.idxs⟩ ::
            ⟨[], .base (.mstore (.var g) (renOp ren o) l.ty)⟩ :: body₂ := by
        simp [storeStmts]
      rw [hlist] at h
      exact exec_gep_base h
    | snap sn =>
      obtain ⟨g, gs', body₂, hbody, -, -⟩ := copyWin_snap_inv hw
      rw [hbody] at h
      have hlist : storeStmts T dst l g (.var sn) ++ body₂ =
          ⟨[(g, .ptr l.ty)], .gep (.ptr T) dst l.idxs⟩ ::
            ⟨[], .base (.mstore (.var g) (.var sn) l.ty)⟩ :: body₂ := by
        simp [storeStmts]
      rw [hlist] at h
      exact exec_gep_base h
    | slot sl sT k leaf =>
      obtain ⟨g₁, g₂, ld, gs', lds', body₂, hbody, rfl, rfl, -⟩ := copyWin_slot_inv hw
      obtain ⟨hok, hpre⟩ := hsrc _ (List.mem_cons_self ..)
      obtain ⟨lsS, hlsS, hleaf⟩ := hok
      obtain ⟨-, -, -, -, -, hlk⟩ := aggLayout_spec hlsS
      obtain ⟨-, hgl⟩ := hlk k leaf hleaf
      obtain ⟨u, hsl⟩ := hpre
      obtain ⟨b', bs, he, hbs, hle', hlt', hc, hfits, hvl⟩ := hsl.slot_inv
      have hgn₁ := hfr g₁ (List.mem_append_left _ (List.mem_cons_self ..))
      have hldn := hfr ld (List.mem_append_right _ (List.mem_cons_self ..))
      rw [hbody, List.append_assoc] at h
      have h₂ := loadStmts_run (c := c) (I := I) (C := C) he hgl hlt' hbs hle' hc hfits hvl h
      have hlist : storeStmts T dst l g₂ (.var ld) ++ body₂ =
          ⟨[(g₂, .ptr l.ty)], .gep (.ptr T) dst l.idxs⟩ ::
            ⟨[], .base (.mstore (.var g₂) (.var ld) l.ty)⟩ :: body₂ := by
        simp [storeStmts]
      rw [hlist] at h₂
      obtain ⟨x, hx⟩ := exec_gep_base h₂
      rw [evalOp_insert_ne' _ _ hldn.1, evalOp_insert_ne' e _ hgn₁.1] at hx
      exact ⟨x, hx⟩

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
    {args : List AggArg} {vs : List H.Val} (hargs : args.mapM (H.evalAggArg c e) = some vs)
    (hh : Ty.hType c.structs sizeFuel T = true) (hf : (H.Val.agg vs).fitsIn c.structs T = true) :
    H.stepInst c I e st (.aggMake T args) = .ok [.agg vs] st := by
  simp only [H.stepInst, hargs]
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
