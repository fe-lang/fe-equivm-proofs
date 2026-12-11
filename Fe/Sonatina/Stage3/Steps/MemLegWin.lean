import Fe.Sonatina.Stage3.Steps.MemLegLeaves
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Steps.S13
import Fe.Sonatina.Cfg.AggFacts
import Fe.Sonatina.Cfg.DefinedH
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
    | int _ | unit | objRef _ | constRef _ | enum _ => rfl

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

theorem stepInst_memzero (e : HEnv) (st : H.State) {g d off m : Nat}
    (hg : e[g]? = some (.ptr d off)) (hr : st.range (.ptr d off) (32 * m) = some (.at d off)) :
    H.stepInst c I e st (.base (.memzero (.var g) (.imm 256 (32 * m)))) =
      .ok [] (st.writeBytes (.at d off) ⟨Array.replicate (32 * m) 0⟩) := by
  simp [H.stepInst, evalOp_var', hg, H.evalOp, H.Val.isScalar, H.State.word, H.Val.word, hr]

/-- Running a `memzero` of `m` leaves: the run goes on after the write of zero bytes. -/
theorem exec_memzero_leaf {e : HEnv} {st : H.State} {g d off m : Nat} {blk : H.MemBlock}
    {rest : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (hg : e[g]? = some (.ptr d off)) (hm : 0 < m) (hb : st.blocks[d]? = some blk)
    (hle : off + 32 * m ≤ blk.size) (hlt : off + 32 * m < 2 ^ 256)
    (h : ExecBodyO (HLang c I) C e
      (⟨[], .base (.memzero (.var g) (.imm 256 (32 * m)))⟩ :: rest) st o') :
    ExecBodyO (HLang c I) C e rest (st.write (.at d off) (List.replicate (32 * m) (MByte.byte 0)))
      o' := by
  have hr : st.range (.ptr d off) (32 * m) = some (.at d off) :=
    S11a.range_ptr hb rfl (by omega) hle hlt
  have hs := stepInst_memzero (c := c) (I := I) e st hg hr
  obtain ⟨vals, st₂, e₁, hi, hbd, hrest⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
    (by simp) (.inl ⟨_, _, hs⟩) h
  have hi' := hs.symm.trans hi
  simp only [IRes.ok.injEq] at hi'
  obtain ⟨rfl, rfl⟩ := hi'
  have hbd' : H.bindVals c.structs e [] [] = some e₁ := hbd
  rw [bindVals_nil] at hbd'
  cases hbd'
  rw [← writeBytes_replicate_zero]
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

theorem copyWin_op_eq {T : Ty} {dst : Operand} {ren : Nat → Nat} {l : Leaf} {ls : List Leaf}
    {o : Operand} {srcs : List LeafSrc} {s₁ s₂ : HStmt} {rest : List HStmt} :
    copyWin T dst ren (l :: ls) (.op o :: srcs) (s₁ :: s₂ :: rest) =
      match s₁.dsts with
      | [(g, _)] =>
        if [s₁, s₂] = storeStmts T dst l g (renOp ren o) then
          (copyWin T dst ren ls srcs rest).map fun r => (g :: r.1, r.2.1, r.2.2)
        else none
      | _ => none := rfl

theorem copyWin_snap_eq {T : Ty} {dst : Operand} {ren : Nat → Nat} {l : Leaf} {ls : List Leaf}
    {sn : Nat} {srcs : List LeafSrc} {s₁ s₂ : HStmt} {rest : List HStmt} :
    copyWin T dst ren (l :: ls) (.snap sn :: srcs) (s₁ :: s₂ :: rest) =
      match s₁.dsts with
      | [(g, _)] =>
        if [s₁, s₂] = storeStmts T dst l g (.var sn) then
          (copyWin T dst ren ls srcs rest).map fun r => (g :: r.1, r.2.1, r.2.2)
        else none
      | _ => none := rfl

theorem copyWin_slot_eq {T : Ty} {dst : Operand} {ren : Nat → Nat} {l : Leaf} {ls : List Leaf}
    {sl : Nat} {sT : Ty} {k : Nat} {leaf : Leaf} {srcs : List LeafSrc} {s₁ s₂ s₃ s₄ : HStmt}
    {rest : List HStmt} :
    copyWin T dst ren (l :: ls) (.slot sl sT k leaf :: srcs) (s₁ :: s₂ :: s₃ :: s₄ :: rest) =
      match s₁.dsts, s₂.dsts, s₃.dsts with
      | [(g₁, _)], [(ld, _)], [(g₂, _)] =>
        if [s₁, s₂, s₃, s₄] = loadStmts sT sl leaf g₁ ld ++ storeStmts T dst l g₂ (.var ld) then
          (copyWin T dst ren ls srcs rest).map fun r => (g₁ :: g₂ :: r.1, ld :: r.2.1, r.2.2)
        else none
      | _, _, _ => none := rfl

theorem copyWin_zero_eq {T : Ty} {dst : Operand} {ren : Nat → Nat} {l : Leaf} {ls : List Leaf}
    {n : Nat} {ty : Ty} {srcs : List LeafSrc} {s₁ s₂ : HStmt} {rest : List HStmt} :
    copyWin T dst ren (l :: ls) (.zeroHead n ty :: srcs) (s₁ :: s₂ :: rest) =
      match s₁.dsts with
      | [(g, _)] =>
        if [s₁, s₂] = zeroStmts T dst l g n && decide (0 < n) && decide (ty = l.ty) then
          (copyWinZ T dst ren (n - 1) ls srcs rest).map fun r => (g :: r.1, r.2.1, r.2.2)
        else none
      | _ => none := rfl

theorem copyWinZ_tails {T : Ty} {dst : Operand} {ren : Nat → Nat} :
    ∀ (z : Nat) (ls : List Leaf) (srcs : List LeafSrc) (body : List HStmt)
      (r : List Nat × List Nat × List HStmt), copyWinZ T dst ren z ls srcs body = some r →
      z ≤ ls.length ∧ ∃ srcs', srcs = (ls.take z).map (fun l => LeafSrc.zeroTail l.ty) ++ srcs' ∧
        copyWinZ T dst ren 0 (ls.drop z) srcs' body = some r
  | 0, ls, srcs, body, r, h => ⟨Nat.zero_le _, srcs, by simp, by simpa using h⟩
  | z + 1, [], srcs, body, r, h => by simp [copyWinZ] at h
  | z + 1, l :: ls, srcs, body, r, h => by
    cases srcs with
    | nil => simp [copyWinZ] at h
    | cons s srcs =>
      cases s with
      | zeroTail ty =>
        simp only [copyWinZ] at h
        by_cases hty : ty = l.ty
        · rw [ite_eq_left hty] at h
          obtain ⟨hz, srcs', hs, hr⟩ := copyWinZ_tails z ls srcs body r h
          refine ⟨by simp; omega, srcs', ?_, by simpa using hr⟩
          simp [hs, hty]
        · rw [ite_eq_right hty] at h; simp at h
      | op o => simp [copyWinZ] at h
      | snap sn => simp [copyWinZ] at h
      | slot sl sT k leaf => simp [copyWinZ] at h
      | zeroHead n ty => simp [copyWinZ] at h

theorem copyWin_nil_inv {T : Ty} {dst : Operand} {ren : Nat → Nat} {srcs : List LeafSrc}
    {body : List HStmt} {gs lds : List Nat} {rest : List HStmt}
    (h : copyWin T dst ren [] srcs body = some (gs, lds, rest)) :
    srcs = [] ∧ gs = [] ∧ lds = [] ∧ rest = body := by
  cases srcs with
  | nil =>
    simp only [copyWin, copyWinZ, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | cons s srcs => simp [copyWin, copyWinZ] at h

theorem copyWin_op_inv {T : Ty} {dst : Operand} {ren : Nat → Nat} {l : Leaf} {ls : List Leaf}
    {o : Operand} {srcs : List LeafSrc} {body : List HStmt} {gs lds : List Nat}
    {rest : List HStmt}
    (h : copyWin T dst ren (l :: ls) (.op o :: srcs) body = some (gs, lds, rest)) :
    ∃ g gs' body₂, body = storeStmts T dst l g (renOp ren o) ++ body₂ ∧ gs = g :: gs' ∧
      copyWin T dst ren ls srcs body₂ = some (gs', lds, rest) := by
  cases body with
  | nil => simp [copyWin, copyWinZ] at h
  | cons s₁ body =>
    cases body with
    | nil => simp [copyWin, copyWinZ] at h
    | cons s₂ body₂ =>
      rw [copyWin_op_eq] at h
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
  | nil => simp [copyWin, copyWinZ] at h
  | cons s₁ body =>
    cases body with
    | nil => simp [copyWin, copyWinZ] at h
    | cons s₂ body₂ =>
      rw [copyWin_snap_eq] at h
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
  | nil => simp [copyWin, copyWinZ] at h
  | cons s₁ body =>
  cases body with
  | nil => simp [copyWin, copyWinZ] at h
  | cons s₂ body =>
  cases body with
  | nil => simp [copyWin, copyWinZ] at h
  | cons s₃ body =>
  cases body with
  | nil => simp [copyWin, copyWinZ] at h
  | cons s₄ body₂ =>
    rw [copyWin_slot_eq] at h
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

theorem copyWin_zero_inv {T : Ty} {dst : Operand} {ren : Nat → Nat} {l : Leaf} {ls : List Leaf}
    {n : Nat} {ty : Ty} {srcs : List LeafSrc} {body : List HStmt} {gs lds : List Nat}
    {rest : List HStmt}
    (h : copyWin T dst ren (l :: ls) (.zeroHead n ty :: srcs) body = some (gs, lds, rest)) :
    ∃ g gs' body₂ srcs', body = zeroStmts T dst l g n ++ body₂ ∧ gs = g :: gs' ∧ 0 < n ∧
      ty = l.ty ∧ n - 1 ≤ ls.length ∧
      srcs = (ls.take (n - 1)).map (fun l' => LeafSrc.zeroTail l'.ty) ++ srcs' ∧
      copyWin T dst ren (ls.drop (n - 1)) srcs' body₂ = some (gs', lds, rest) := by
  cases body with
  | nil => simp [copyWin, copyWinZ] at h
  | cons s₁ body =>
    cases body with
    | nil => simp [copyWin, copyWinZ] at h
    | cons s₂ body₂ =>
      rw [copyWin_zero_eq] at h
      rcases hd : s₁.dsts with _ | ⟨⟨g, ty'⟩, _ | ⟨_, _⟩⟩
      · rw [hd] at h; simp at h
      · rw [hd] at h
        simp only at h
        by_cases hc : ([s₁, s₂] = zeroStmts T dst l g n && decide (0 < n) && decide (ty = l.ty)) = true
        · rw [ite_eq_left hc] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨hs, hn⟩, hty⟩ := hc
          rcases hr : copyWinZ T dst ren (n - 1) ls srcs body₂ with _ | ⟨gs', lds', rest'⟩
          · rw [hr] at h; simp at h
          · rw [hr] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨hz, srcs', hsrcs, hr'⟩ := copyWinZ_tails (n - 1) ls srcs body₂ _ hr
            refine ⟨g, gs', body₂, srcs', ?_, rfl, hn, hty, hz, hsrcs, hr'⟩
            rw [← hs]
            rfl
        · rw [ite_eq_right hc] at h; simp at h
      · rw [hd] at h; simp at h

/-! ## What a source gives -/

/-- The zero a scalar leaf of this type has: `zero.T` of a leaf is this. -/
def zeroLeaf : Ty → H.Val
  | .int n => .int n 0
  | _ => .int 256 0

theorem zeroLeaf_cells (ty : Ty) : (zeroLeaf ty).cells = List.replicate 32 (MByte.byte 0) := by
  cases ty <;> simp only [zeroLeaf] <;> exact cells_int_zero _

theorem zeroLeaf_scalar (ty : Ty) : (zeroLeaf ty).isScalar = true := by
  cases ty <;> simp [zeroLeaf, H.Val.isScalar]

theorem zeroLeaf_fits {ty : Ty} (h : Ty.value ty = true) : (zeroLeaf ty).fits ty = true := by
  cases ty <;> simp_all [zeroLeaf, H.Val.fits, Ty.value]

/-- A source of a window is well-formed: a slot source reads leaf `k` of the layout of its type. -/
def LeafSrc.Ok (structs : List (String × List Ty)) : LeafSrc → Prop
  | .op _ => True
  | .snap _ => True
  | .slot _ sT k leaf => ∃ ls, aggLayout structs sT = some ls ∧ ls[k]? = some leaf
  | .zeroHead _ _ => True
  | .zeroTail _ => True

/-- The ids a source reads (the operand renamed, or the slot). -/
def LeafSrc.ids (ren : Nat → Nat) : LeafSrc → List Nat
  | .op o => (renOp ren o).ids
  | .snap l => [l]
  | .slot sl .. => [sl]
  | .zeroHead .. => []
  | .zeroTail _ => []

/-- What a source gives, in the environment and state where the window starts: an operand's value
    (renamed), or a value that fits, whose cells are leaf `k` of a slot, or the zero of a leaf. -/
inductive SrcAt (ren : Nat → Nat) (e : HEnv) (st : H.State) : LeafSrc → H.Val → Prop
  | op {o : Operand} {u : H.Val} : H.evalOp e (renOp ren o) = some u → SrcAt ren e st (.op o) u
  | snap {l : Nat} {u : H.Val} : e[l]? = some u → SrcAt ren e st (.snap l) u
  | slot {sl : Nat} {sT : Ty} {k : Nat} {leaf : Leaf} {b' : Nat} {bs : H.MemBlock} {u : H.Val} :
      e[sl]? = some (.ptr b' 0) → st.blocks[b']? = some bs → 32 * k + 32 ≤ bs.size →
      32 * k + 32 < 2 ^ 256 → st.cellsAt b' (32 * k) 32 = u.cells → u.fits leaf.ty = true →
      Ty.value leaf.ty = true → SrcAt ren e st (.slot sl sT k leaf) u
  | zeroHead {n : Nat} {ty : Ty} : SrcAt ren e st (.zeroHead n ty) (zeroLeaf ty)
  | zeroTail {ty : Ty} : SrcAt ren e st (.zeroTail ty) (zeroLeaf ty)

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
  | .zeroHead .. => True
  | .zeroTail _ => True

/-- A slot source is not in the destination's block. -/
def SrcDisj (d : Nat) (e : HEnv) : LeafSrc → Prop
  | .slot sl .. => ∀ b', e[sl]? = some (.ptr b' 0) → b' ≠ d
  | _ => True

/-- A slot source that fills leaf `q` of the destination (a block `d`, the window at the offset
    `off`) is not in the destination's block, or is the same leaf of the same slot: the copy of an
    aggregate onto itself writes what is there. -/
def SrcDisjAt (d off q : Nat) (e : HEnv) : LeafSrc → Prop
  | .slot sl _ k _ => ∀ b', e[sl]? = some (.ptr b' 0) → b' ≠ d ∨ (off = 0 ∧ k = q)
  | _ => True

/-- `SrcDisjAt` of the sources of the leaves `q`, `q + 1`, … -/
def SrcsDisj (d off : Nat) (e : HEnv) : Nat → List LeafSrc → Prop
  | _, [] => True
  | q, s :: ss => SrcDisjAt d off q e s ∧ SrcsDisj d off e (q + 1) ss

theorem SrcsDisj.of_forall {d off : Nat} {e : HEnv} {srcs : List LeafSrc}
    (h : ∀ s ∈ srcs, SrcDisj d e s) : ∀ q, SrcsDisj d off e q srcs := by
  induction srcs with
  | nil => intro q; trivial
  | cons s ss ih =>
    intro q
    refine ⟨?_, ih (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) (q + 1)⟩
    have := h s (List.mem_cons_self ..)
    cases s <;> first | trivial | exact fun b' hb' => .inl (this b' hb')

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
  | zeroHead n ty => cases h; cases h'; rfl
  | zeroTail ty => cases h; cases h'; rfl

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
  | zeroHead n ty => cases h; exact .zeroHead
  | zeroTail ty => cases h; exact .zeroTail

/-- What a source gives after a write of one leaf's cells at the leaf `k₀` of the destination, a
    block `d` the window starts at `off` in, when the source is for a later leaf `q`: it gives the
    same value (a source in another block is not touched; the same leaf of the same slot is a
    different leaf of it). -/
theorem SrcAt.write_frame {ren : Nat → Nat} {d off k₀ m q : Nat} {e e₁ : HEnv} {st : H.State}
    {s : LeafSrc} {u : H.Val} {cs : List MByte} {blk : H.MemBlock}
    (h : SrcAt ren e st s u) (hdj : SrcDisjAt d off q e s) (hq : k₀ + m ≤ q)
    (he : ∀ x ∈ s.ids ren, e₁[x]? = e[x]?) (hbl : st.blocks[d]? = some blk)
    (hcs : cs.length = 32 * m) :
    SrcAt ren e₁ (st.write (.at d (off + 32 * k₀)) cs) s u := by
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
    have hsl' : e₁[sl]? = some (.ptr b' 0) := by
      rw [he sl (by simp [LeafSrc.ids])]; exact hsl
    rcases hdj b' hsl with hne | ⟨hoff, hk⟩
    · exact .slot hsl' (by rw [write_blocks_get?_ne st _ hne]; exact hbs) hle hlt
        (by rw [cellsAt_congr (write_blocks_get?_ne st _ hne)]; exact hc) hf hv
    · subst hoff
      subst hk
      by_cases hbd : b' = d
      · subst hbd
        rw [hbl] at hbs
        cases hbs
        obtain ⟨blk', hblk', hsz', -⟩ := write_size_get st b' (0 + 32 * k₀) cs hbl
        refine .slot hsl' hblk' (by rw [hsz']; exact hle) hlt ?_ hf hv
        rw [← hc]
        exact cellsAt_write_disjoint st (Array.getElem?_eq_some_iff.mp hbl).1 cs (by omega)
      · exact .slot hsl' (by rw [write_blocks_get?_ne st _ hbd]; exact hbs) hle hlt
          (by rw [cellsAt_congr (write_blocks_get?_ne st _ hbd)]; exact hc) hf hv
  | zeroHead n ty => cases h; exact .zeroHead
  | zeroTail ty => cases h; exact .zeroTail

theorem SrcPre.write_frame {ren : Nat → Nat} {d off k₀ m q : Nat} {e e₁ : HEnv} {st : H.State}
    {s : LeafSrc} {cs : List MByte} {blk : H.MemBlock} (h : SrcPre ren e st s)
    (hdj : SrcDisjAt d off q e s) (hq : k₀ + m ≤ q) (he : ∀ x ∈ s.ids ren, e₁[x]? = e[x]?)
    (hbl : st.blocks[d]? = some blk) (hcs : cs.length = 32 * m) :
    SrcPre ren e₁ (st.write (.at d (off + 32 * k₀)) cs) s := by
  cases s with
  | op o => trivial
  | snap l => trivial
  | slot sl sT k leaf =>
    obtain ⟨u, hu⟩ := h
    exact ⟨u, hu.write_frame hdj hq he hbl hcs⟩
  | zeroHead n ty => trivial
  | zeroTail ty => trivial

theorem SrcPre.frame {ren : Nat → Nat} {d : Nat} {e e₁ : HEnv} {st st₁ : H.State} {s : LeafSrc}
    (h : SrcPre ren e st s) (hdj : SrcDisj d e s) (he : ∀ x ∈ s.ids ren, e₁[x]? = e[x]?)
    (hst : ∀ b', b' ≠ d → st₁.blocks[b']? = st.blocks[b']?) : SrcPre ren e₁ st₁ s := by
  cases s with
  | op o => trivial
  | snap l => trivial
  | slot sl sT k leaf =>
    obtain ⟨u, hu⟩ := h
    exact ⟨u, hu.frame hdj he hst⟩
  | zeroHead n ty => trivial
  | zeroTail ty => trivial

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
  | zeroHead n ty => trivial
  | zeroTail ty => trivial

theorem SrcsDisj.frame {ren : Nat → Nat} {d off : Nat} {e e₁ : HEnv} :
    ∀ {q : Nat} {srcs : List LeafSrc}, SrcsDisj d off e q srcs →
      (∀ s ∈ srcs, ∀ x ∈ s.ids ren, e₁[x]? = e[x]?) → SrcsDisj d off e₁ q srcs
  | q, [], _, _ => trivial
  | q, s :: ss, h, he => by
    refine ⟨?_, SrcsDisj.frame (ren := ren) h.2 (fun s' hs' => he s' (List.mem_cons_of_mem _ hs'))⟩
    cases s with
    | slot sl sT k leaf =>
      intro b' hb'
      apply h.1 b'
      rw [← he (.slot sl sT k leaf) (List.mem_cons_self ..) sl (by simp [LeafSrc.ids])]
      exact hb'
    | op o => trivial
    | snap l => trivial
    | zeroHead n ty => trivial
    | zeroTail ty => trivial


/-- The sources of the leaves `q`, `q + 1`, … of a window: each is well-formed and readable, and is
    not in the destination's block, or is the same leaf of the same slot. -/
def SrcsPre (structs : List (String × List Ty)) (ren : Nat → Nat) (e : HEnv) (st : H.State)
    (d off : Nat) : Nat → List LeafSrc → Prop
  | _, [] => True
  | q, s :: ss => s.Ok structs ∧ SrcPre ren e st s ∧ SrcDisjAt d off q e s ∧
      SrcsPre structs ren e st d off (q + 1) ss

theorem SrcsPre.of_forall {structs : List (String × List Ty)} {ren : Nat → Nat} {e : HEnv}
    {st : H.State} {d off : Nat} {srcs : List LeafSrc}
    (h : ∀ s ∈ srcs, s.Ok structs ∧ SrcPre ren e st s ∧ SrcDisj d e s) :
    ∀ q, SrcsPre structs ren e st d off q srcs := by
  induction srcs with
  | nil => intro q; trivial
  | cons s ss ih =>
    intro q
    obtain ⟨hok, hpre, hdj⟩ := h s (List.mem_cons_self ..)
    refine ⟨hok, hpre, ?_, ih (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) (q + 1)⟩
    cases s <;> first | trivial | exact fun b' hb' => .inl (hdj b' hb')

theorem SrcsPre.append {structs : List (String × List Ty)} {ren : Nat → Nat} {e : HEnv}
    {st : H.State} {d off : Nat} {xs ys : List LeafSrc} :
    ∀ {q : Nat}, SrcsPre structs ren e st d off q (xs ++ ys) →
      SrcsPre structs ren e st d off (q + xs.length) ys := by
  induction xs with
  | nil => intro q h; simpa using h
  | cons x xs ih =>
    intro q h
    have := ih (q := q + 1) h.2.2.2
    rwa [show q + 1 + xs.length = q + (x :: xs).length by rw [List.length_cons]; omega] at this

/-- The sources of the later leaves are read as before after the write of the cells of `m` leaves
    at the leaf `k₀`, and a change of the environment they do not read. -/
theorem SrcsPre.write_frame {structs : List (String × List Ty)} {ren : Nat → Nat}
    {d off k₀ m : Nat} {e e₁ : HEnv} {st : H.State} {cs : List MByte} {blk : H.MemBlock}
    (hbl : st.blocks[d]? = some blk) (hcs : cs.length = 32 * m) {srcs : List LeafSrc} :
    ∀ {q : Nat}, SrcsPre structs ren e st d off q srcs → k₀ + m ≤ q →
      (∀ s ∈ srcs, ∀ x ∈ s.ids ren, e₁[x]? = e[x]?) →
      SrcsPre structs ren e₁ (st.write (.at d (off + 32 * k₀)) cs) d off q srcs := by
  induction srcs with
  | nil => intro q _ _ _; trivial
  | cons s ss ih =>
    intro q h hq he
    have hes : ∀ x ∈ s.ids ren, e₁[x]? = e[x]? := he s (List.mem_cons_self ..)
    refine ⟨h.1, h.2.1.write_frame h.2.2.1 hq hes hbl hcs, ?_,
      ih h.2.2.2 (by omega) (fun s' hs' => he s' (List.mem_cons_of_mem _ hs'))⟩
    have hdj := h.2.2.1
    cases s with
    | slot sl sT k leaf =>
      intro b' hb'
      apply hdj b'
      rw [← hes sl (by simp [LeafSrc.ids])]
      exact hb'
    | op o => trivial
    | snap l => trivial
    | zeroHead n ty => trivial
    | zeroTail ty => trivial

/-- What the sources gave after the write is what they gave before it. -/
theorem SrcsPre.unframe {structs : List (String × List Ty)} {ren : Nat → Nat}
    {d off k₀ m : Nat} {e e₁ : HEnv} {st : H.State} {cs : List MByte} {blk : H.MemBlock}
    (hbl : st.blocks[d]? = some blk) (hcs : cs.length = 32 * m) {srcs : List LeafSrc}
    {us : List H.Val} :
    ∀ {q : Nat}, SrcsPre structs ren e st d off q srcs → k₀ + m ≤ q →
      (∀ s ∈ srcs, ∀ x ∈ s.ids ren, e₁[x]? = e[x]?) →
      List.Forall₂ (SrcAt ren e₁ (st.write (.at d (off + 32 * k₀)) cs)) srcs us →
      List.Forall₂ (SrcAt ren e st) srcs us := by
  induction srcs generalizing us with
  | nil => intro q _ _ _ hf; cases hf; exact .nil
  | cons s ss ih =>
    intro q h hq he hf
    cases hf with
    | cons hu hus =>
      refine .cons ?_ (ih h.2.2.2 (by omega)
        (fun s' hs' => he s' (List.mem_cons_of_mem _ hs')) hus)
      have hes : ∀ x ∈ s.ids ren, e₁[x]? = e[x]? := he s (List.mem_cons_self ..)
      cases s with
      | op o =>
        cases hu with
        | op hv =>
          refine .op ?_
          rw [← hv]
          cases o with
          | var x =>
            have := hes (ren x) (by simp [LeafSrc.ids, renOp, Operand.ids])
            simpa [renOp, H.evalOp] using this.symm
          | imm b n => rfl
      | snap l =>
        cases hu with
        | snap hv => exact .snap (by rw [← hes l (by simp [LeafSrc.ids])]; exact hv)
      | slot sl sT k leaf =>
        obtain ⟨u₀, hu₀⟩ := h.2.1
        have h₁ := hu₀.write_frame (cs := cs) (k₀ := k₀) (m := m) (e₁ := e₁) h.2.2.1 hq hes hbl hcs
        rw [SrcAt.unique h₁ hu] at hu₀
        exact hu₀
      | zeroHead n ty => cases hu; exact .zeroHead
      | zeroTail ty => cases hu; exact .zeroTail

theorem forall₂_append' {α β : Type} {R : α → β → Prop} {as cs : List α} {bs ds : List β}
    (h₁ : List.Forall₂ R as bs) (h₂ : List.Forall₂ R cs ds) :
    List.Forall₂ R (as ++ cs) (bs ++ ds) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hr _ ih => simpa using List.Forall₂.cons hr ih

theorem forall₂_zeroTails {ren : Nat → Nat} {e : HEnv} {st : H.State} :
    ∀ ls : List Leaf, List.Forall₂ (SrcAt ren e st) (ls.map fun l => LeafSrc.zeroTail l.ty)
      (ls.map fun l => zeroLeaf l.ty)
  | [] => .nil
  | l :: ls => .cons .zeroTail (forall₂_zeroTails ls)

theorem forall₂_zeros_fit : ∀ (ls₁ ls₂ : List Leaf) (us : List H.Val),
    (∀ l ∈ ls₁, Ty.value l.ty = true) → List.Forall₂ (fun (u : H.Val) (l : Leaf) =>
      u.fits l.ty = true) us ls₂ →
    List.Forall₂ (fun (u : H.Val) (l : Leaf) => u.fits l.ty = true)
      ((ls₁.map fun l => zeroLeaf l.ty) ++ us) (ls₁ ++ ls₂)
  | [], _, _, _, h => by simpa using h
  | l :: ls₁, ls₂, us, hv, h => by
    exact .cons (zeroLeaf_fits (hv l (List.mem_cons_self ..)))
      (forall₂_zeros_fit ls₁ ls₂ us (fun x hx => hv x (List.mem_cons_of_mem _ hx)) h)

theorem writeLeaves_append (b : Nat) : ∀ (xs ys : List H.Val) (st : H.State) (o : Nat),
    writeLeaves st b o (xs ++ ys) = writeLeaves (writeLeaves st b o xs) b (o + 32 * xs.length) ys
  | [], ys, st, o => by simp [writeLeaves]
  | x :: xs, ys, st, o => by
    simp only [List.cons_append, writeLeaves, List.length_cons]
    rw [writeLeaves_append b xs ys _ (o + 32), show o + 32 + 32 * xs.length = o + 32 * (xs.length + 1) by
      omega]

theorem cellsAll_zeros : ∀ ls : List Leaf, H.Val.cellsAll (ls.map fun l => zeroLeaf l.ty) =
    List.replicate (32 * ls.length) (MByte.byte 0)
  | [] => rfl
  | l :: ls => by
    simp only [List.map_cons, H.Val.cellsAll, List.length_cons]
    rw [zeroLeaf_cells, cellsAll_zeros ls, show 32 * (ls.length + 1) = 32 + 32 * ls.length by omega,
      List.replicate_add]

/-- The leaf stores of the zeros of leaves are one write of zero bytes. -/
theorem writeLeaves_zeros (b : Nat) (l : Leaf) (ls : List Leaf) (st : H.State) (o : Nat) :
    writeLeaves st b o ((l :: ls).map fun l' => zeroLeaf l'.ty) =
      st.write (.at b o) (List.replicate (32 * (ls.length + 1)) (MByte.byte 0)) := by
  have := writeLeaves_eq b (zeroLeaf l.ty) (ls.map fun l' => zeroLeaf l'.ty) st o (by
    intro w hw
    simp only [List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | ⟨l', -, rfl⟩ <;> exact zeroLeaf_scalar _)
  have h2 := cellsAll_zeros (l :: ls)
  simp only [List.map_cons, List.length_cons] at this h2 ⊢
  rw [this, h2]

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
    SrcsPre c.structs ren e st d off k₀ srcs →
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
    simp [copyWin, copyWinZ] at hw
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
    have hcs : y.cells.length = 32 * 1 := by rw [H.cells_length y (H.Val.isScalar_of_fits hfy)]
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
      (hsrc.2.2.2.write_frame hbl hcs (by omega)
        (fun s' hs' x hx => insert_get_ne' (hfsrc s' hs' x hx)))
      hbl₁ (by rw [hsz₁]; omega) (by omega)
      (fun x hx => by
        have := hfr x (mem_cons_left g hx)
        exact ⟨this.1, fun s' hs' => this.2 s' (List.mem_cons_of_mem _ hs')⟩)
      (fun g' hg' => hdis g' (List.mem_cons_of_mem _ hg')) h₂
    refine ⟨y :: us', e₂, .cons hfy hfit', .cons (.op hy) ?_, fun x hx => ?_, ?_⟩
    · exact SrcsPre.unframe hbl hcs hsrc.2.2.2 (by omega)
        (fun s' hs' x hx => insert_get_ne' (hfsrc s' hs' x hx)) hsrc'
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
    have hcs : y.cells.length = 32 * 1 := by rw [H.cells_length y (H.Val.isScalar_of_fits hfy)]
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
      (hsrc.2.2.2.write_frame hbl hcs (by omega)
        (fun s' hs' x hx => insert_get_ne' (hfsrc s' hs' x hx)))
      hbl₁ (by rw [hsz₁]; omega) (by omega)
      (fun x hx => by
        have := hfr x (mem_cons_left g hx)
        exact ⟨this.1, fun s' hs' => this.2 s' (List.mem_cons_of_mem _ hs')⟩)
      (fun g' hg' => hdis g' (List.mem_cons_of_mem _ hg')) h₂
    refine ⟨y :: us', e₂, .cons hfy hfit', .cons (.snap hy) ?_, fun x hx => ?_, ?_⟩
    · exact SrcsPre.unframe hbl hcs hsrc.2.2.2 (by omega)
        (fun s' hs' x hx => insert_get_ne' (hfsrc s' hs' x hx)) hsrc'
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
    obtain ⟨hok, hpre, -, hsrcT⟩ := hsrc
    obtain ⟨lsS, hlsS, hleaf⟩ := hok
    obtain ⟨-, -, -, -, -, hlk⟩ := aggLayout_spec hlsS
    obtain ⟨-, hgl⟩ := hlk k leaf hleaf
    obtain ⟨u, hsl⟩ := hpre
    obtain ⟨b', bs, he, hbs, hle', hlt', hc, hfits, hvl⟩ := hsl.slot_inv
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
    have hcs : y.cells.length = 32 * 1 := by rw [H.cells_length y (H.Val.isScalar_of_fits hfy)]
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
      (hsrcT.write_frame hbl hcs (by omega) hfe)
      hbl₁ (by rw [hsz₁]; omega) (by omega)
      (fun x hx => by
        have := hfr x (mem_cons_left4 g₁ g₂ ld hx)
        exact ⟨this.1, fun s' hs' => this.2 s' (List.mem_cons_of_mem _ hs')⟩)
      (fun g' hg' hm => hdis g' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'))
        (List.mem_cons_of_mem _ hm)) h₄
    refine ⟨y :: us', e₂, .cons hfy hfit', .cons (.slot he hbs hle' hlt' hc hfits hvl) ?_,
      fun x hx => ?_, ?_⟩
    · exact SrcsPre.unframe hbl hcs hsrcT (by omega) hfe hsrc'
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


  | l :: ls, .zeroHead n ty :: srcs, k₀, body, gs, lds, rest, e, st, blk, o', hw, hb, hlay,
      hsrc, hbl, hle, hlt, hfr, hdis, h => by
    obtain ⟨g, gs', body₂, srcs', hbody, rfl, hn, hty, hnl, rfl, hw'⟩ := copyWin_zero_inv hw
    subst hty
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hnl hw'
    obtain ⟨hv, hgo⟩ := hlay 0 l (by simp)
    have hgn := hfr g (by simp)
    rw [hbody] at h
    have hlist : zeroStmts T dst l g (n' + 1) ++ body₂ =
        ⟨[(g, .ptr l.ty)], .gep (.ptr T) dst l.idxs⟩ ::
          ⟨[], .base (.memzero (.var g) (.imm 256 (32 * (n' + 1))))⟩ :: body₂ := by
      simp [zeroStmts]
    rw [hlist] at h
    simp only [List.length_cons] at hle hlt
    have hjlt : off + 32 * k₀ < 2 ^ 256 := by omega
    have hoff := gepOffset_leaf c.structs st T l (n := 32 * k₀) (by simpa using hgo)
    have h₁ := exec_gep_path (c := c) (I := I) (C := C) hb hoff h
    rw [Nat.mod_eq_of_lt hjlt] at h₁
    have hg₁ : (e.insert g (.ptr d (off + 32 * k₀)))[g]? = some (.ptr d (off + 32 * k₀)) := by
      simp
    have h₂ := exec_memzero_leaf (c := c) (I := I) (C := C) hg₁ (Nat.succ_pos n') hbl
      (by omega) (by omega) h₁
    obtain ⟨blk₁, hbl₁, hsz₁, -⟩ := write_size_get st d (off + 32 * k₀)
      (List.replicate (32 * (n' + 1)) (MByte.byte 0)) hbl
    have hcs : (List.replicate (32 * (n' + 1)) (MByte.byte 0)).length = 32 * (n' + 1) :=
      List.length_replicate ..
    have hbase₁ : H.evalOp (e.insert g (.ptr d (off + 32 * k₀))) dst = some (.ptr d off) := by
      rw [evalOp_insert_ne' e _ hgn.1]; exact hb
    have hfsrc : ∀ s' ∈ srcs', ∀ x ∈ s'.ids ren, g ≠ x := fun s' hs' x hx hh =>
      hgn.2 s' (List.mem_cons_of_mem _ (List.mem_append_right _ hs')) (by rw [hh]; exact hx)
    have hsrcT := (SrcsPre.append (xs := (ls.take n').map fun l' => LeafSrc.zeroTail l'.ty)
      hsrc.2.2.2)
    simp only [List.length_map, List.length_take] at hsrcT
    rw [Nat.min_eq_left hnl, show k₀ + 1 + n' = k₀ + (n' + 1) by omega] at hsrcT
    obtain ⟨us', e₂, hfit', hsrc', he₂, hrun⟩ := copyWin_run (ls.drop n') srcs' (k₀ + (n' + 1))
      body₂ gs' lds rest (e.insert g (.ptr d (off + 32 * k₀)))
      (st.write (.at d (off + 32 * k₀)) (List.replicate (32 * (n' + 1)) (MByte.byte 0))) blk₁ o'
      hw' hbase₁
      (fun i l' hi => by
        rw [List.getElem?_drop] at hi
        have := hlay (n' + i + 1) l' (by rw [List.getElem?_cons_succ]; exact hi)
        rwa [show k₀ + (n' + i + 1) = k₀ + (n' + 1) + i by omega] at this)
      (hsrcT.write_frame hbl hcs (by omega)
        (fun s' hs' x hx => insert_get_ne' (hfsrc s' hs' x hx)))
      hbl₁ (by rw [hsz₁, List.length_drop]; omega) (by rw [List.length_drop]; omega)
      (fun x hx => by
        have := hfr x (mem_cons_left g hx)
        exact ⟨this.1, fun s' hs' => this.2 s' (List.mem_cons_of_mem _
          (List.mem_append_right _ hs'))⟩)
      (fun g' hg' => hdis g' (List.mem_cons_of_mem _ hg')) h₂
    have hvals : ∀ l' ∈ l :: ls.take n', Ty.value l'.ty = true := fun l' hl' => by
      have hm : l' ∈ l :: ls := by
        rcases List.mem_cons.mp hl' with rfl | hm
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hm)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      exact (hlay i l' hi).1
    refine ⟨((l :: ls.take n').map fun l' => zeroLeaf l'.ty) ++ us', e₂, ?_, ?_, fun x hx => ?_, ?_⟩
    · simpa using forall₂_zeros_fit (l :: ls.take n') (ls.drop n') us' hvals hfit'
    · have := forall₂_append' (.cons (SrcAt.zeroHead (ren := ren) (e := e) (st := st) (n := n' + 1) (ty := l.ty))
        (forall₂_zeroTails (ren := ren) (e := e) (st := st) (ls.take n')))
        (SrcsPre.unframe hbl hcs hsrcT (by omega)
          (fun s' hs' x hx => insert_get_ne' (hfsrc s' hs' x hx)) hsrc')
      simpa using this
    · have hx' : x ∉ gs' ++ lds := fun hm => hx (mem_cons_left g hm)
      have hxg : g ≠ x := fun hh => hx (List.mem_append_left _ (by
        rw [← hh]; exact List.mem_cons_self ..))
      rw [he₂ x hx', insert_get_ne' hxg]
    · have hlen : ((l :: ls.take n').map fun l' => zeroLeaf l'.ty).length = n' + 1 := by
        simp only [List.length_map, List.length_cons, List.length_take]; omega
      have hlen' : (ls.take n').length = n' := by simp; omega
      rw [writeLeaves_append, writeLeaves_zeros, hlen, hlen']
      rw [show off + 32 * k₀ + 32 * (n' + 1) = off + 32 * (k₀ + (n' + 1)) by omega]
      exact hrun
  | l :: ls, .zeroTail ty :: srcs, k₀, body, gs, lds, rest, e, st, blk, o', hw, _, _, _, _, _, _,
      _, _, _ => by
    simp [copyWin, copyWinZ] at hw
termination_by ls => ls.length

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
          | cref _ g p => simp [H.Val.isScalar] at hs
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
  | nil => simp [copyWin, copyWinZ] at hw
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
    | zeroHead n ty =>
      obtain ⟨g, gs', body₂, srcs', hbody, -⟩ := copyWin_zero_inv hw
      rw [hbody] at h
      have hlist : zeroStmts T dst l g n ++ body₂ =
          ⟨[(g, .ptr l.ty)], .gep (.ptr T) dst l.idxs⟩ ::
            ⟨[], .base (.memzero (.var g) (.imm 256 (32 * n)))⟩ :: body₂ := by
        simp [zeroStmts]
      rw [hlist] at h
      exact exec_gep_base h
    | zeroTail ty => simp [copyWin, copyWinZ] at hw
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
