import Fe.Sonatina.Stage3.Steps.LsCover
import Fe.Sonatina.Stage3.Steps.LsFacts

/-!
# Overwritten `memzero`s and `mstore`s: the proof (`load_store`, hop E1)

`covSim`: an output that `covOk` accepts refines its input, at `Rel.eqSubV` (`FuncSimV`: the calls keep pointers valid).  The
output's run comes from `FuncSim.refl`, and the input runs each of its blocks (`execBlocks_cov`): the same statements, but for
the removed ones.  The input's run keeps `LsFacts.PointFacts` (`facts_step`, `facts_call`, `body_facts`,
`oneBlock_facts`): an `evm_mcopy` of a window reads another root's block than its destination's (`mcopy_blocks`, from
`LsAvail.norm_sound` and `LsAvail.RootInv`), where the two runs agree.  The input runs a removed one
to `ub`, or to a state that differs from the output's only in the bytes it wrote (`drop_run`; `Agree`, `PendP`).  The statements
of the window after it (`step`) run in both, the same instruction from the same environment: a binary operation, a cast, an
`mstore` and a `memzero` depend on the state only through the address words and the blocks' sizes (`winStep`), and write the
same cells in both; a write at a known offset (`TrackInv`) takes its bytes out of the pending ones.  When none is pending, the
states are equal (`Agree.eq`).
-/

namespace Fe.Sonatina.Stage3.Place.LsCover

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.LsAvail Fe.Sonatina.Stage3.Place.LsFacts
open Fe.Sonatina.Stage3.Place.DefFacts (DefPoint DefBlk)

/-! ## Pending bytes -/

/-- Byte `j` is pending. -/
def InPend (U : Pend) (j : Nat) : Prop := ∃ p ∈ U, p.1 ≤ j ∧ j < p.2

theorem inPend_sub {U : Pend} {lo hi j : Nat} : InPend (U.sub lo hi) j ↔ InPend U j ∧ ¬ (lo ≤ j ∧ j < hi) := by
  simp only [InPend, Pend.sub, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨p, hp, hq, -⟩, h1, h2⟩
    rcases hq with rfl | rfl
    · exact ⟨⟨p, hp, h1, by simp only at h2; omega⟩, by simp only at h2; omega⟩
    · exact ⟨⟨p, hp, by simp only at h1; omega, h2⟩, by simp only at h1; omega⟩
  · rintro ⟨⟨p, hp, h1, h2⟩, hn⟩
    by_cases hj : j < lo
    · exact ⟨(p.1, min p.2 lo), ⟨p, hp, .inl rfl, by simp only; omega⟩, h1, by simp only; omega⟩
    · exact ⟨(max p.1 hi, p.2), ⟨p, hp, .inr rfl, by simp only; omega⟩, by simp only; omega, h2⟩

theorem inPend_after {T : Track} {U : Pend} {s : HStmt} {j : Nat} (h : InPend (pendAfter T U s) j) : InPend U j := by
  unfold pendAfter at h
  split at h
  · exact (inPend_sub.mp h).1
  · exact h

theorem lookup_mem : ∀ {T : Track} {x d : Nat}, T.lookup x = some d → (x, d) ∈ T
  | [], _, _, h => by cases h
  | (y, e) :: T, x, d, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hxy
      cases h
      simp only [beq_iff_eq] at hxy
      subst hxy
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-! ## States that differ in some cells -/

/-- A block but for its bytes' values: its size, address word, kind and byte count. -/
def blkMeta (st : H.State) (x : Nat) : Option (Nat × Nat × H.BlockKind × Nat) :=
  st.blocks[x]?.map fun k => (k.size, k.addr, k.kind, k.bytes.size)

/-- Two states equal but in the cells `P` names. -/
structure Agree (P : Nat → Nat → Prop) (σs σo : H.State) : Prop where
  world : σs.world = σo.world
  heap : σs.heapReq = σo.heapReq
  size : σs.blocks.size = σo.blocks.size
  blk : ∀ x, blkMeta σs x = blkMeta σo x
  cell : ∀ x i, ¬ P x i → σs.cell x i = σo.cell x i

theorem Agree.refl (σ : H.State) : Agree (fun _ _ => False) σ σ :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem Agree.mono {P Q : Nat → Nat → Prop} {σs σo : H.State} (h : Agree P σs σo) (hPQ : ∀ x i, P x i → Q x i) :
    Agree Q σs σo :=
  ⟨h.world, h.heap, h.size, h.blk, fun x i hq => h.cell x i fun hp => hq (hPQ x i hp)⟩

section agree

variable {P : Nat → Nat → Prop} {σs σo : H.State}

theorem Agree.addrOf (h : Agree P σs σo) : σs.addrOf = σo.addrOf := by
  funext x
  have hm := h.blk x
  simp only [blkMeta, State.addrOf] at hm ⊢
  cases hs : σs.blocks[x]? <;> cases ho : σo.blocks[x]? <;> simp_all

theorem Agree.word (h : Agree P σs σo) (v : H.Val) : σs.word v = σo.word v := by
  simp only [State.word, h.addrOf]

theorem Agree.range (h : Agree P σs σo) (v : H.Val) (len : Nat) : σs.range v len = σo.range v len := by
  unfold State.range
  split
  · rfl
  · cases v
    case ptr b o =>
      have hm := h.blk b
      simp only [blkMeta] at hm
      cases hs : σs.blocks[b]? <;> cases ho : σo.blocks[b]? <;> simp_all
    all_goals rfl

theorem Agree.bsz (h : Agree P σs σo) (x : Nat) :
    σs.blocks[x]?.map (·.bytes.size) = σo.blocks[x]?.map (·.bytes.size) := by
  have hm := h.blk x
  simp only [blkMeta] at hm
  cases hs : σs.blocks[x]? <;> cases ho : σo.blocks[x]? <;> simp_all

end agree

theorem cell_write_at (st : H.State) (b o : Nat) (cs : List H.MByte) (x i : Nat) :
    (st.write (.at b o) cs).cell x i =
      if x = b ∧ o ≤ i ∧ i < (st.blocks[x]?.map (·.bytes.size)).getD 0 then (cs[i - o]?).getD (st.cell x i)
      else st.cell x i := by
  simp only [State.cell, write_blocks_get?]
  cases hx : st.blocks[x]? with
  | none => simp
  | some blk =>
    simp only [Option.map_some, Option.getD_some]
    by_cases hb : x = b
    · subst hb
      have := foldl_set_getD o (.byte 0) cs 0 blk.bytes i
      simp only [Nat.add_zero] at this
      simp only [ite_true, true_and, this]
    · simp [hb]

theorem cell_ge {st : H.State} {x i : Nat} (h : (st.blocks[x]?.map (·.bytes.size)).getD 0 ≤ i) :
    st.cell x i = .byte 0 := by
  simp only [State.cell]
  cases hx : st.blocks[x]? with
  | none => rfl
  | some blk =>
    simp only [hx, Option.map_some, Option.getD_some] at h ⊢
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

theorem blkMeta_write (st : H.State) (r : H.Range) (cs : List H.MByte) (x : Nat) :
    blkMeta (st.write r cs) x = blkMeta st x := by
  cases r with
  | empty => rfl
  | «at» b o =>
    simp only [blkMeta, write_blocks_get?]
    cases hx : st.blocks[x]? with
    | none => rfl
    | some blk =>
      simp only [Option.map_some]
      by_cases hb : x = b
      · simp only [hb, ite_true, foldl_set_size]
      · simp only [hb, ite_false]

/-- A write of `n` cells at the range `r` covers cell `i` of block `x`. -/
def WrAt (r : H.Range) (n x i : Nat) : Prop :=
  match r with
  | .empty => False
  | .at b o => x = b ∧ o ≤ i ∧ i < o + n

theorem Agree.write_both {P : Nat → Nat → Prop} {σs σo : H.State} (h : Agree P σs σo) (r : H.Range) (cs : List H.MByte) :
    Agree (fun x i => P x i ∧ ¬ WrAt r cs.length x i) (σs.write r cs) (σo.write r cs) := by
  cases r with
  | empty => exact h.mono fun x i hp => ⟨hp, id⟩
  | «at» b o =>
    refine ⟨h.world, h.heap, by simp only [write_blocks_size, h.size], fun x => by rw [blkMeta_write, blkMeta_write, h.blk],
      fun x i hn => ?_⟩
    rw [cell_write_at, cell_write_at, h.bsz x]
    by_cases hw : x = b ∧ o ≤ i ∧ i < o + cs.length
    · by_cases hlt : i < (σo.blocks[x]?.map (·.bytes.size)).getD 0
      · have hc : cs[i - o]? = some cs[i - o] := List.getElem?_eq_getElem (by omega)
        rw [if_pos ⟨hw.1, hw.2.1, hlt⟩, if_pos ⟨hw.1, hw.2.1, hlt⟩, hc]
        rfl
      · rw [if_neg (by omega), if_neg (by omega), cell_ge (by rw [h.bsz]; omega), cell_ge (by omega)]
    · have hc := h.cell x i fun hp => hn ⟨hp, hw⟩
      by_cases hx : x = b ∧ o ≤ i ∧ i < (σo.blocks[x]?.map (·.bytes.size)).getD 0
      · have hnone : cs[i - o]? = none := List.getElem?_eq_none (by omega)
        rw [if_pos hx, if_pos hx, hnone, Option.getD_none, Option.getD_none, hc]
      · rw [if_neg hx, if_neg hx, hc]

theorem Agree.write_left {P : Nat → Nat → Prop} {σs σo : H.State} (h : Agree P σs σo) (b o : Nat) (cs : List H.MByte) :
    Agree (fun x i => P x i ∨ (x = b ∧ o ≤ i ∧ i < o + cs.length)) (σs.write (.at b o) cs) σo := by
  refine ⟨h.world, h.heap, by simp only [write_blocks_size, h.size], fun x => by rw [blkMeta_write, h.blk],
    fun x i hn => ?_⟩
  rw [cell_write_at]
  have hc := h.cell x i fun hp => hn (.inl hp)
  by_cases hx : x = b ∧ o ≤ i ∧ i < (σs.blocks[x]?.map (·.bytes.size)).getD 0
  · have hnone : cs[i - o]? = none := List.getElem?_eq_none (by omega)
    rw [if_pos hx, hnone, Option.getD_none, hc]
  · rw [if_neg hx, hc]

theorem memBlock_ext {k₁ k₂ : H.MemBlock} (h1 : k₁.size = k₂.size) (h2 : k₁.bytes = k₂.bytes) (h3 : k₁.addr = k₂.addr)
    (h4 : k₁.kind = k₂.kind) : k₁ = k₂ := by
  cases k₁
  cases k₂
  simp_all

/-- States equal in every cell are equal. -/
theorem Agree.eq {σs σo : H.State} (h : Agree (fun _ _ => False) σs σo) : σs = σo := by
  obtain ⟨ws, bs, hs⟩ := σs
  obtain ⟨wo, bo, ho⟩ := σo
  have hw : ws = wo := h.world
  have hh : hs = ho := h.heap
  subst hw hh
  have hsz : bs.size = bo.size := h.size
  suffices hb : bs = bo by rw [hb]
  refine Array.ext hsz fun x h1 h2 => ?_
  have hm := h.blk x
  simp only [blkMeta, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hm
  obtain ⟨hsize, haddr, hkind, hbs⟩ := hm
  refine memBlock_ext hsize (Array.ext hbs fun i i1 i2 => ?_) haddr hkind
  have hc := h.cell x i id
  simp only [State.cell, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Option.map_some, Option.getD_some,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem i1, Array.getElem?_eq_getElem i2] at hc
  exact hc

/-! ## The invariant of a window -/

/-- The cells of block `b` at the offsets from `o` that are pending. -/
def PendP (b o : Nat) (U : Pend) (x i : Nat) : Prop := x = b ∧ o ≤ i ∧ InPend U (i - o)

/-- Each known value is a pointer into block `b`, at its offset from `o`. -/
def TrackInv (b o : Nat) (T : Track) (env : HEnv) : Prop :=
  ∀ p ∈ T, env[p.1]? = some (.ptr b ((o + p.2) % 2 ^ 256))

/-- Outside a window the states are equal; inside one they differ only in the pending cells of the removed statement's range
    `[o, o + n)` of block `b`, which ends below `2 ^ 256`. -/
def WinInv : Option (Track × Pend) → HEnv → H.State → H.State → Prop
  | none, _, σs, σo => σs = σo
  | some (T, U), env, σs, σo => ∃ b o n, Agree (PendP b o U) σs σo ∧ (∀ j, InPend U j → j < n) ∧ o + n < 2 ^ 256 ∧
      TrackInv b o T env

theorem offOf_eval {b o : Nat} {T : Track} {env : HEnv} (hT : TrackInv b o T env) {p : Operand} {d : Nat}
    (h : offOf T p = some d) : H.evalOp env p = some (.ptr b ((o + d) % 2 ^ 256)) := by
  cases p with
  | var y => exact hT (y, d) (lookup_mem h)
  | imm _ _ => cases h

/-! ## The statements of a window -/

/-- What a window's instruction does, apart from the state: its values and the cells it writes, or `ub`. -/
inductive WRes where
  | ok (vs : List H.Val) (r : H.Range) (cs : List H.MByte)
  | ub
  | stuck (msg : String)

def WRes.run (st : H.State) : WRes → H.IRes
  | .ok vs r cs => .ok vs (st.write r cs)
  | .ub => .ub
  | .stuck m => .stuck m

/-- `H.stepInst` of a binary operation, a cast, an `mstore`, a `memzero` and an `evm_mcopy`, apart from the state they write
    (an `evm_mcopy` reads the cells of its source in the state it is given). -/
def winStep (c : H.Ctx) (env : HEnv) (st : H.State) : HInst → WRes
  | .base i =>
    let op (o : Operand) (k : H.Val → WRes) : WRes := match H.evalOp env o with
      | some v => if v.isScalar then k v else .stuck "an aggregate operand of a scalar instruction"
      | none => .stuck "an operand with no value"
    let opt (o : Option H.Val) : WRes := match o with
      | some v => .ok [v] .empty []
      | none => .stuck "ill-typed operands"
    let w := st.word
    match i with
    | .bin bop a b => op a fun x => op b fun y => opt (H.binVal st bop x y)
    | .cast cop a ty => op a fun x => opt (H.castVal st cop x ty)
    | .mstore a v ty => op a fun x => match H.evalOp env v with
      | some y =>
        if Ty.value ty && y.fits ty then match st.range x 32 with
          | some r => .ok [] r y.cells
          | none => .ub
        else if !Ty.value ty && Ty.hType c.structs sizeFuel ty && y.fitsIn c.structs ty then
          match sizeOf c.structs sizeFuel ty with
          | some n => match st.range x n with
            | some r => .ok [] r y.cells
            | none => .ub
          | none => .stuck "a store of a type with no size"
        else .stuck "a store of a type that is not a value, or of a value not of its type"
      | none => .stuck "an operand with no value"
    | .memzero d l => op d fun x => op l fun n => match st.range x (w n) with
      | some r => .ok [] r ((⟨Array.replicate (w n) 0⟩ : ByteArray).toList.map .byte)
      | none => .ub
    | .evm .mcopy args => match args.mapM (H.evalOp env) with
      | some vs =>
        if vs.all H.Val.isScalar then match vs with
          | [x, y, l] => match st.range x (w l) with
            | some rd => match st.range y (w l) with
              | some rs => .ok [] rd ((st.cells rs (w l)).map H.MByte.init)
              | none => .ub
            | none => .ub
          | _ => .stuck "an EVM operation with the wrong number of operands"
        else .stuck "an aggregate operand of a scalar instruction"
      | none => .stuck "an operand with no value"
    | _ => .stuck ""
  | _ => .stuck ""

theorem stepInst_win {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f : HFunc} {T : Track} {env : HEnv}
    {st : H.State} {i : HInst} (hw : winInst structs f T i = true) :
    H.stepInst c I env st i = (winStep c env st i).run st := by
  cases i
  case base i =>
    cases i
    case bin op a b =>
      simp only [H.stepInst, winStep]
      cases H.evalOp env a <;> dsimp only
      · rfl
      rename_i x
      cases x.isScalar
      · rfl
      cases H.evalOp env b <;> dsimp only
      · rfl
      rename_i y
      cases y.isScalar
      · rfl
      cases H.binVal st op x y <;> rfl
    case cast op a ty =>
      simp only [H.stepInst, winStep]
      cases H.evalOp env a <;> dsimp only
      · rfl
      rename_i x
      cases x.isScalar
      · rfl
      cases H.castVal st op x ty <;> rfl
    case mstore a v ty =>
      simp only [H.stepInst, winStep]
      cases H.evalOp env a <;> dsimp only
      · rfl
      rename_i x
      cases x.isScalar
      · rfl
      cases H.evalOp env v <;> dsimp only
      · rfl
      rename_i y
      cases Ty.value ty && y.fits ty
      · cases !Ty.value ty && Ty.hType c.structs sizeFuel ty && y.fitsIn c.structs ty
        · rfl
        cases sizeOf c.structs sizeFuel ty <;> dsimp only
        · rfl
        rename_i n
        cases st.range x n <;> rfl
      · cases st.range x 32 <;> rfl
    case memzero d l =>
      simp only [H.stepInst, winStep]
      cases H.evalOp env d <;> dsimp only
      · rfl
      rename_i x
      cases x.isScalar
      · rfl
      cases H.evalOp env l <;> dsimp only
      · rfl
      rename_i n
      cases n.isScalar
      · rfl
      cases st.range x (st.word n) <;> rfl
    case evm eop args =>
      obtain rfl : eop = .mcopy := by cases eop <;> first | rfl | simp [winInst] at hw
      simp only [H.stepInst, winStep]
      cases args.mapM (H.evalOp env) with
      | none => rfl
      | some vs =>
        dsimp only
        split
        · match vs with
          | [x, y, l] =>
            simp only [H.evmH, EvmOp.arity, EvmOp.memFree, List.length_cons, List.length_nil, Option.map_some,
              bne_self_eq_false, Bool.false_eq_true, ite_false]
            cases st.range x (st.word l) with
            | none => rfl
            | some rd => cases st.range y (st.word l) <;> rfl
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [H.evmH, EvmOp.arity, WRes.run]
        · rfl
    all_goals simp [winInst] at hw
  all_goals simp [winInst] at hw

theorem mapM_three {α β : Type} {g : α → Option β} {a b d : α} {x y z : β} (h : [a, b, d].mapM g = some [x, y, z]) :
    g a = some x ∧ g b = some y ∧ g d = some z := by
  cases ha : g a <;> cases hb : g b <;> cases hd : g d <;> simp_all [List.mapM_cons]

/-- The cells of a range of `n` bytes are `n`. -/
theorem range_cells_length {st : H.State} {y : H.Val} {n : Nat} {rs : H.Range} (h : st.range y n = some rs) :
    (st.cells rs n).length = n := by
  unfold State.range at h
  by_cases hn : n = 0
  · simp only [hn, ite_true, Option.some.injEq] at h
    subst h
    simp [State.cells, hn]
  · simp only [hn, ite_false] at h
    cases y with
    | ptr b o =>
      cases hblk : st.blocks[b]? with
      | none => simp [hblk] at h
      | some blk =>
        simp only [hblk] at h
        split at h
        · cases h
          simp [State.cells, State.cellsAt, hblk]
        · cases h
    | _ => simp at h

/-- A range at a block is the pointer's. -/
theorem range_at {st : H.State} {y : H.Val} {n bq oq : Nat} (h : st.range y n = some (.at bq oq)) : y = .ptr bq oq := by
  unfold State.range at h
  split at h
  · simp at h
  · cases y with
    | ptr b o =>
      simp only at h
      split at h
      · split at h
        · simp only [Option.some.injEq, H.Range.at.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
        · cases h
      · cases h
    | _ => simp at h

/-- States equal but in some cells of other blocks have the same cells in block `b`. -/
theorem Agree.cellsAt {P : Nat → Nat → Prop} {σs σo : H.State} (h : Agree P σs σo) {b : Nat} (hb : ∀ i, ¬ P b i)
    (o n : Nat) : σs.cellsAt b o n = σo.cellsAt b o n := by
  have hm := h.blk b
  simp only [blkMeta] at hm
  unfold State.cellsAt
  cases hs : σs.blocks[b]? <;> cases ho : σo.blocks[b]? <;> simp only [hs, ho, Option.map_none, Option.map_some,
    reduceCtorEq] at hm ⊢
  refine List.map_congr_left fun i _ => ?_
  have hc := h.cell b (o + i) (hb _)
  simpa [State.cell, hs, ho] using hc

/-- A window's instruction does the same in two states equal but in some cells, given that an `evm_mcopy`'s source has the
    same cells in both. -/
theorem winStep_congr {P : Nat → Nat → Prop} {σs σo : H.State} (hA : Agree P σs σo) (c : H.Ctx) (env : HEnv) (i : HInst)
    (hcp : ∀ args vs x y l rs, i = .base (.evm .mcopy args) → args.mapM (H.evalOp env) = some vs → vs = [x, y, l] →
      σo.range y (σo.word l) = some rs → σs.cells rs (σo.word l) = σo.cells rs (σo.word l)) :
    winStep c env σs i = winStep c env σo i := by
  have hw := hA.word
  have hr := hA.range
  have hb : ∀ op x y, H.binVal σs op x y = H.binVal σo op x y := by
    intro op x y
    simp only [H.binVal, hw]
  have hc : ∀ op x ty, H.castVal σs op x ty = H.castVal σo op x ty := by
    intro op x ty
    simp only [H.castVal, hw]
  cases i
  case base i =>
    cases i
    case evm eop args =>
      cases eop
      case mcopy =>
        simp only [winStep, hw, hr]
        cases hv : args.mapM (H.evalOp env) with
        | none => rfl
        | some vs =>
          dsimp only
          split
          · match vs, hv with
            | [x, y, l], hv =>
              dsimp only
              cases σo.range x (σo.word l) with
              | none => rfl
              | some rd =>
                dsimp only
                cases hrs : σo.range y (σo.word l) with
                | none => rfl
                | some rs =>
                  dsimp only
                  rw [hcp args _ x y l rs rfl hv rfl hrs]
            | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => rfl
          · rfl
      all_goals rfl
    all_goals simp only [winStep, hw, hr, hb, hc]
  all_goals rfl

theorem range_ptr' {st : H.State} {b o n : Nat} {r : H.Range} (h : st.range (.ptr b o) n = some r) :
    (n = 0 ∧ r = .empty) ∨ (r = .at b o ∧ o + n < 2 ^ 256) := by
  simp only [State.range] at h
  split at h
  · exact .inl ⟨‹_›, (Option.some.inj h).symm⟩
  · split at h
    · split at h
      · rename_i hc
        exact .inr ⟨(Option.some.inj h).symm, hc.2⟩
      · cases h
    · cases h

theorem zeros_length (m : Nat) : ((⟨Array.replicate m 0⟩ : ByteArray).toList.map H.MByte.byte).length = m := by
  rw [List.length_map, H.toList_length]
  simp [ByteArray.size]

theorem winStep_mstore_at {c : H.Ctx} {env : HEnv} {st : H.State} {p v : Operand} {ty : Ty} {b o' : Nat}
    {vs : List H.Val} {r : H.Range} {cs : List H.MByte} (hty : Ty.value ty = true)
    (hp : H.evalOp env p = some (.ptr b o')) (h : winStep c env st (.base (.mstore p v ty)) = .ok vs r cs) :
    r = .at b o' ∧ cs.length = 32 := by
  simp only [winStep, hp, H.Val.isScalar, ite_true, hty, Bool.true_and, Bool.not_true, Bool.false_and] at h
  cases hv : H.evalOp env v with
  | none => simp [hv] at h
  | some y =>
    simp only [hv] at h
    cases hf : y.fits ty with
    | false => simp [hf] at h
    | true =>
      simp only [hf, ite_true] at h
      cases hr : st.range (.ptr b o') 32 with
      | none => simp [hr] at h
      | some r' =>
        simp only [hr, WRes.ok.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        rcases range_ptr' hr with ⟨h0, -⟩ | ⟨hr', -⟩
        · cases h0
        · exact ⟨hr', cells_length y (Val.isScalar_of_fits hf)⟩

theorem winStep_memzero_at {c : H.Ctx} {env : HEnv} {st : H.State} {p : Operand} {bits m b o' : Nat}
    {vs : List H.Val} {r : H.Range} {cs : List H.MByte} (hp : H.evalOp env p = some (.ptr b o'))
    (h : winStep c env st (.base (.memzero p (.imm bits m))) = .ok vs r cs) :
    cs.length = m ∧ (r = .at b o' ∨ (r = .empty ∧ m = 0)) := by
  have e1 : H.evalOp env (.imm bits m) = some (.int bits m) := rfl
  have s1 : (H.Val.ptr b o').isScalar = true := rfl
  have s2 : (H.Val.int bits m).isScalar = true := rfl
  have w1 : st.word (.int bits m) = m := rfl
  cases hr : st.range (.ptr b o') m with
  | none => simp [winStep, hp, e1, s1, s2, w1, hr] at h
  | some r' =>
    simp [winStep, hp, e1, s1, s2, w1, hr] at h
    obtain ⟨-, rfl, rfl⟩ := h
    refine ⟨zeros_length m, ?_⟩
    rcases range_ptr' hr with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl

/-- What an `evm_mcopy` of a window does: its values and its write. -/
theorem winStep_mcopy {c : H.Ctx} {env : HEnv} {st : H.State} {args : List Operand} {vs : List H.Val} {r : H.Range}
    {cs : List H.MByte} (h : winStep c env st (.base (.evm .mcopy args)) = .ok vs r cs) :
    ∃ x y l rs, args.mapM (H.evalOp env) = some [x, y, l] ∧ st.range x (st.word l) = some r ∧
      st.range y (st.word l) = some rs ∧ vs = [] ∧ cs = (st.cells rs (st.word l)).map H.MByte.init := by
  unfold winStep at h
  dsimp only at h
  split at h
  · rename_i vs' hv
    split at h
    · split at h
      · rename_i x y l _
        split at h
        · rename_i rd hrd
          split at h
          · rename_i rs hrs
            simp only [WRes.ok.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨x, y, l, rs, hv, hrd, hrs, rfl, rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem winStep_mcopy_at {c : H.Ctx} {env : HEnv} {st : H.State} {p q : Operand} {bits m b o' : Nat}
    {vs : List H.Val} {r : H.Range} {cs : List H.MByte} (hp : H.evalOp env p = some (.ptr b o'))
    (h : winStep c env st (.base (.evm .mcopy [p, q, .imm bits m])) = .ok vs r cs) :
    cs.length = m ∧ (r = .at b o' ∨ (r = .empty ∧ m = 0)) := by
  obtain ⟨x, y, l, rs, hv, hrd, hrs, -, rfl⟩ := winStep_mcopy h
  obtain ⟨hx, -, hl⟩ := mapM_three hv
  rw [hp] at hx
  cases hx
  cases hl
  have w1 : st.word (.int bits m) = m := rfl
  rw [w1] at hrd hrs
  refine ⟨by rw [List.length_map, w1, range_cells_length hrs], ?_⟩
  rcases range_ptr' hrd with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl rfl

/-- A write the window credits is at the known offset, of the count it credits. -/
theorem written_at {c : H.Ctx} {b o d m : Nat} {T : Track} {env : HEnv} {st : H.State} {s : HStmt}
    {vs : List H.Val} {r : H.Range} {cs : List H.MByte} (hT : TrackInv b o T env) (hwr : written T s = some (d, m))
    (hs : winStep c env st s.inst = .ok vs r cs) :
    cs.length = m ∧ (r = .at b ((o + d) % 2 ^ 256) ∨ (r = .empty ∧ m = 0)) := by
  unfold written at hwr
  split at hwr
  · rename_i p v ty hi
    rw [hi] at hs
    split at hwr
    · rename_i hty
      obtain ⟨d', hd', hdm⟩ := Option.map_eq_some_iff.mp hwr
      simp only [Prod.mk.injEq] at hdm
      obtain ⟨rfl, rfl⟩ := hdm
      obtain ⟨hr, hl⟩ := winStep_mstore_at hty (offOf_eval hT hd') hs
      exact ⟨hl, .inl hr⟩
    · cases hwr
  · rename_i p bits m' hi
    rw [hi] at hs
    obtain ⟨d', hd', hdm⟩ := Option.map_eq_some_iff.mp hwr
    simp only [Prod.mk.injEq] at hdm
    obtain ⟨rfl, rfl⟩ := hdm
    exact winStep_memzero_at (offOf_eval hT hd') hs
  · rename_i p q bits m' hi
    rw [hi] at hs
    obtain ⟨d', hd', hdm⟩ := Option.map_eq_some_iff.mp hwr
    simp only [Prod.mk.injEq] at hdm
    obtain ⟨rfl, rfl⟩ := hdm
    exact winStep_mcopy_at (offOf_eval hT hd') hs
  · cases hwr

theorem castVal_keep {op : CastOp} {ty : Ty} (h : keepsPtr op ty = true) (st : H.State) (b o : Nat) :
    H.castVal st op (.ptr b o) ty = some (.ptr b o) := by
  unfold keepsPtr at h
  split at h <;> simp_all [H.castVal, Ty.value, widths]

/-- The value of a statement whose offset `resOff` gives. -/
theorem resOff_val {c : H.Ctx} {b o d : Nat} {T : Track} {env : HEnv} {st : H.State} {i : HInst} {vs : List H.Val}
    {r : H.Range} {cs : List H.MByte} (hT : TrackInv b o T env) (h : resOff T i = some d)
    (hs : winStep c env st i = .ok vs r cs) : vs = [.ptr b ((o + d) % 2 ^ 256)] := by
  unfold resOff at h
  split at h
  · rename_i y k
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp h
    have hy : env[y]? = some (.ptr b ((o + d₀) % 2 ^ 256)) := hT (y, d₀) (lookup_mem hd₀)
    simp [winStep, H.evalOp, hy, H.Val.isScalar, H.binVal, H.ptrBin, BinOp.generic, H.Val.bits] at hs
    obtain ⟨rfl, -, -⟩ := hs
    simp [Nat.add_assoc]
  · rename_i k y
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp h
    have hy : env[y]? = some (.ptr b ((o + d₀) % 2 ^ 256)) := hT (y, d₀) (lookup_mem hd₀)
    simp [winStep, H.evalOp, hy, H.Val.isScalar, H.binVal, H.ptrBin, BinOp.generic, H.Val.bits] at hs
    obtain ⟨rfl, -, -⟩ := hs
    simp [Nat.add_assoc]
  · rename_i op y ty
    split at h
    · rename_i hk
      have hy : env[y]? = some (.ptr b ((o + d) % 2 ^ 256)) := hT (y, d) (lookup_mem h)
      simp [winStep, H.evalOp, hy, H.Val.isScalar, castVal_keep hk] at hs
      exact hs.1.symm
    · cases h
  · cases h

theorem bindVals_one {structs : List (String × List Ty)} {env env₂ : HEnv} {x : Nat} {ty : Ty} {v : H.Val}
    (h : H.bindVals structs env [(x, ty)] [v] = some env₂) : env₂[x]? = some v := by
  unfold H.bindVals at h
  split at h
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Option.some.injEq] at h
    subst h
    simp
  · cases h

/-- The known values after a window's statement. -/
theorem track_succ {c : H.Ctx} {b o : Nat} {T : Track} {env env₂ : HEnv} {s : HStmt} {st : H.State} {vs : List H.Val}
    {r : H.Range} {cs : List H.MByte} (hT : TrackInv b o T env) (hs : winStep c env st s.inst = .ok vs r cs)
    (hbind : H.bindVals c.structs env s.dsts vs = some env₂) : TrackInv b o (trackStep T s) env₂ := by
  have hframe := (bindVals_get hbind).1
  have hkeep : TrackInv b o (T.filter fun p => !(s.dsts.any (·.1 == p.1))) env₂ := by
    intro p hp
    rw [List.mem_filter] at hp
    have hn : p.1 ∉ s.dsts.map (·.1) := by
      intro hm
      obtain ⟨d', hd', he⟩ := List.mem_map.mp hm
      have := hp.2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq] at this
      exact this d' hd' he
    rw [hframe p.1 hn]
    exact hT p hp.1
  unfold trackStep
  split
  · rename_i x tyx d hds hd
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · have hv := resOff_val hT hd hs
      subst hv
      rw [hds] at hbind
      exact bindVals_one hbind
    · exact hkeep p hp
  · exact hkeep

theorem hstep_inst {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f : HFunc} {T : Track} {env : HEnv}
    {σ : H.State} {s : HStmt} {R : SRes H.Val H.State H.Outcome} (hw : winInst structs f T s.inst = true)
    (h : HStep c I env σ s R) :
    (∃ vs σ', R = .ok vs σ' ∧ H.stepInst c I env σ s.inst = .ok vs σ') ∨
    (∃ ex, R = .halt (.ends (.error ex)) ∧ H.stepInst c I env σ s.inst = .exit ex) ∨
    (R = .halt .ub ∧ H.stepInst c I env σ s.inst = .ub) := by
  cases h with
  | ok h => exact .inl ⟨_, _, rfl, h⟩
  | exit h => exact .inr (.inl ⟨_, rfl, h⟩)
  | ub h => exact .inr (.inr ⟨rfl, h⟩)
  | alloca hs => rw [hs] at hw; simp [winInst] at hw
  | objAlloc hs => rw [hs] at hw; simp [winInst] at hw
  | malloc hs => rw [hs] at hw; simp [winInst] at hw
  | exhausted hs => rw [hs] at hw; simp [winInst] at hw

/-- A statement of a window, run by the output, is run by the input: the same `ub`, or the same values, the window's invariant
    holding after it.  Given that an `evm_mcopy`'s destination and source point into two blocks. -/
theorem win_next {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {T : Track} {U : Pend} {w' : Option (Track × Pend)} {s : HStmt}
    {env : HEnv} {σs σo : H.State} (hst : step c.structs f T U s = some w') (hW : WinInv (some (T, U)) env σs σo)
    (hsrc : ∀ d q l, s.inst = .base (.evm .mcopy [d, q, l]) → ∀ bd od bq oq, H.evalOp env d = some (.ptr bd od) →
      H.evalOp env q = some (.ptr bq oq) → bd ≠ bq)
    {R : SRes H.Val H.State H.Outcome} (h : HStep c I env σo s R) :
    (∃ x, R = .halt x ∧ HStep c I env σs s (.halt x)) ∨
    ∃ vs σo' σs', R = .ok vs σo' ∧ HStep c I env σs s (.ok vs σs') ∧
      ∀ env₂, H.bindVals c.structs env s.dsts vs = some env₂ → WinInv w' env₂ σs' σo' := by
  have hwin : winInst c.structs f T s.inst = true := by
    unfold step at hst
    split at hst <;> simp_all
  have hw' : w' = if (pendAfter T U s).isEmpty then none else some (trackStep T s, pendAfter T U s) := by
    simp only [step, hwin, ite_true, Option.some.injEq] at hst
    exact hst.symm
  obtain ⟨b, o, n, hA, hn, hon, hT⟩ := hW
  -- an `evm_mcopy` reads a block of the source, another than the destination's, which the window knows: the same cells
  have hcp : ∀ args vs x y l rs, s.inst = .base (.evm .mcopy args) → args.mapM (H.evalOp env) = some vs → vs = [x, y, l] →
      σo.range y (σo.word l) = some rs → σs.cells rs (σo.word l) = σo.cells rs (σo.word l) := by
    intro args vs x y l rs hi hv hvs hrs
    subst hvs
    rw [hi] at hwin
    match args, hv, hwin with
    | [d, q, .imm bits m], hv, hwin =>
      simp only [winInst, Bool.and_eq_true] at hwin
      obtain ⟨dd, hdd⟩ := Option.isSome_iff_exists.mp hwin.1
      obtain ⟨-, hy, -⟩ := mapM_three hv
      cases rs with
      | empty => rfl
      | «at» bq oq =>
        obtain rfl := range_at hrs
        have hne := hsrc d q _ hi b _ bq oq (offOf_eval hT hdd) hy
        exact hA.cellsAt (fun i hp => hne hp.1.symm) oq _
    | [], _, hwin | [_], _, hwin | [_, _], _, hwin | _ :: _ :: _ :: _ :: _, _, hwin => simp [winInst] at hwin
    | [_, _, .var _], _, hwin => simp [winInst] at hwin
  have hcong := winStep_congr hA c env s.inst hcp
  rcases hstep_inst hwin h with ⟨vs, σo', rfl, hok⟩ | ⟨ex, rfl, hex⟩ | ⟨rfl, hub⟩
  · rw [stepInst_win hwin] at hok
    cases hWs : winStep c env σo s.inst with
    | ok vs₁ r cs =>
      rw [hWs] at hok
      simp only [WRes.run, H.IRes.ok.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      refine .inr ⟨vs₁, _, σs.write r cs, rfl, .ok (by rw [stepInst_win hwin, hcong, hWs]; rfl), fun env₂ hbind => ?_⟩
      have hA' := (hA.write_both r cs).mono (Q := PendP b o (pendAfter T U s)) fun x i hp => by
        obtain ⟨⟨hx, hoi, hj⟩, hnw⟩ := hp
        refine ⟨hx, hoi, ?_⟩
        unfold pendAfter
        split
        · rename_i d m hwr
          refine inPend_sub.mpr ⟨hj, fun ⟨h1, h2⟩ => hnw ?_⟩
          have hjn := hn _ hj
          obtain ⟨hcs, hr⟩ := written_at hT hwr hWs
          have hmod : (o + d) % 2 ^ 256 = o + d := Nat.mod_eq_of_lt (by omega)
          rcases hr with rfl | ⟨rfl, rfl⟩
          · simp only [WrAt, hmod, hcs]
            omega
          · omega
        · exact hj
      rw [hw']
      split
      · rename_i hE
        rw [List.isEmpty_iff] at hE
        exact (hA'.mono fun x i hp => by
          obtain ⟨-, -, hj⟩ := hp
          rw [hE] at hj
          obtain ⟨p, hp, -⟩ := hj
          cases hp).eq
      · exact ⟨b, o, n, hA', fun j hj => hn j (inPend_after hj), hon, track_succ hT hWs hbind⟩
    | ub => rw [hWs] at hok; simp [WRes.run] at hok
    | stuck m => rw [hWs] at hok; simp [WRes.run] at hok
  · rw [stepInst_win hwin] at hex
    cases hWs : winStep c env σo s.inst <;> rw [hWs] at hex <;> simp [WRes.run] at hex
  · refine .inl ⟨.ub, rfl, .ub ?_⟩
    rw [stepInst_win hwin] at hub
    rw [stepInst_win hwin, hcong]
    cases hWs : winStep c env σo s.inst <;> rw [hWs] at hub <;> simp [WRes.run] at hub ⊢

/-! ## The removed statements -/

theorem dropOf_spec {decls : List (Nat × Ty)} {s : HStmt} {a n : Nat} (h : dropOf decls s = some (a, n)) :
    s.dsts = [] ∧ AdceH.scalarOp decls (.var a) = true ∧
      ((∃ bits, s.inst = .base (.memzero (.var a) (.imm bits n))) ∨
        n = 32 ∧ ∃ v ty, s.inst = .base (.mstore (.var a) v ty) ∧ AdceH.valOp decls v = true ∧ AdceH.opTy decls v = some ty) := by
  unfold dropOf at h
  split at h
  · rename_i a' bits n' hds hi
    split at h
    · rename_i hsc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hds, hsc, .inl ⟨bits, hi⟩⟩
    · cases h
  · rename_i a' v ty hds hi
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hds, hc.1.1, .inr ⟨rfl, v, ty, hi, hc.1.2, hc.2⟩⟩
    · cases h
  · cases h

/-- A removed statement, at a point where its operands are bound to values of their types, is run by the input: to `ub`, or to a
    state where its window begins (none for no bytes). -/
theorem drop_run {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {s : HStmt} {a n : Nat} {env : HEnv} {σ : H.State}
    (hd : dropOf f.decls s = some (a, n)) (hok : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) :
    HStep c I env σ s (.halt .ub) ∨ ∃ σs', HStep c I env σ s (.ok [] σs') ∧
      WinInv (if n = 0 then none else some ([(a, 0)], [(0, n)])) env σs' σ := by
  obtain ⟨-, hsc, hk⟩ := dropOf_spec hd
  have ha : .var a ∈ s.inst.args := by
    rcases hk with ⟨bits, hi⟩ | ⟨-, v, ty, hi, -⟩ <;> rw [hi] <;> simp [HInst.args, HInst.skel, Inst.args]
  obtain ⟨val, hval, hfit⟩ := hok (.var a) ha
  have hval' : env[a]? = some val := hval
  obtain ⟨ty, hty, hv⟩ : ∃ ty, f.decls.lookup a = some ty ∧ Ty.value ty = true := by
    simp only [AdceH.scalarOp, AdceH.opTy, Option.any_eq_true] at hsc
    exact hsc
  have hsc' : val.isScalar = true := Val.isScalar_of_fits (by
    rw [← Val.fitsIn_eq_fits_of_value (structs := c.structs) hv]
    exact hfit a ty rfl (decl_of_lookup hty))
  -- the cells the statement writes, where its range resolves
  obtain ⟨cs, hcs, hrun⟩ : ∃ cs : List H.MByte, cs.length = n ∧ H.stepInst c I env σ s.inst =
      match σ.range val n with
      | some r => .ok [] (σ.write r cs)
      | none => .ub := by
    rcases hk with ⟨bits, hi⟩ | ⟨rfl, v, ty', hi, hvv, hvt⟩
    · have e1 : H.evalOp env (.imm bits n) = some (.int bits n) := rfl
      have s2 : (H.Val.int bits n).isScalar = true := rfl
      have w1 : σ.word (.int bits n) = n := rfl
      refine ⟨_, zeros_length n, ?_⟩
      rw [hi]
      cases hr : σ.range val n <;> simp [H.stepInst, hval, hsc', e1, s2, w1, hr] <;> rfl
    · obtain ⟨y, t, hy, ht, htv, hf⟩ := AdceH.valOp_eval hvv (hok v (by rw [hi]; simp [HInst.args, HInst.skel, Inst.args]))
      rw [hvt] at ht
      cases ht
      refine ⟨y.cells, H.cells_length y (Val.isScalar_of_fits hf), ?_⟩
      rw [hi]
      cases hr : σ.range val 32 <;> simp [H.stepInst, hval, hsc', hy, htv, hf, hr]
  cases hr : σ.range val n with
  | none => exact .inl (.ub (by rw [hrun, hr]))
  | some r =>
    refine .inr ⟨_, .ok (by rw [hrun, hr]), ?_⟩
    by_cases hn : n = 0
    · subst hn
      simp only [State.range, ite_true, Option.some.injEq] at hr
      subst hr
      simp only [ite_true]
      rfl
    · simp only [hn, ite_false]
      cases val
      case ptr b o =>
        obtain ⟨rfl, hlt⟩ : r = .at b o ∧ o + n < 2 ^ 256 := by
          rcases range_ptr' hr with ⟨h0, -⟩ | h
          · exact absurd h0 hn
          · exact h
        refine ⟨b, o, n, ?_, fun j hj => ?_, hlt, ?_⟩
        · refine ((Agree.refl σ).write_left b o cs).mono fun x i hp => ?_
          rcases hp with hp | ⟨rfl, h1, h2⟩
          · exact hp.elim
          · refine ⟨rfl, h1, ⟨(0, n), List.mem_singleton_self _, Nat.zero_le _, ?_⟩⟩
            rw [hcs] at h2
            omega
        · obtain ⟨p, hp, -, h2⟩ := hj
          simp only [List.mem_singleton] at hp
          subst hp
          exact h2
        · intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          simp only [Nat.add_zero, Nat.mod_eq_of_lt (show o < 2 ^ 256 by omega)]
          exact hval'
      all_goals simp [State.range, hn] at hr

/-! ## What the input's run keeps -/

section facts

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv}
  {st st' : H.State}

/-- A statement that goes on keeps the facts of the run, from the point before it to the point after it. -/
theorem facts_step (hP : hPre f = true) (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) (hK : PointFacts c f b k e st) {vals : List H.Val} (hst : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) : PointFacts c f b (k + 1) e₁ st' := by
  have hext := HStep.ext hst
  obtain ⟨hv, hm₁⟩ := HStep.valid hst hK.ev hK.mv
  have hdp := DefFacts.defPoint_succ (st := st) hP hb hr hs hK.dp hbv (fun hsupp => (addrSpec c).run hsupp trivial hst)
  refine ⟨point_succ hP hb hs hK.pi hbv, hdp, ?_, bindVals_valid (hK.ev.mono hext.size_le) hv hbv, hm₁⟩
  by_cases hroot : isRoot s = true
  · exact rootInv_root hroot hK.ri hK.ev hext hst hbv
  · exact rootInv_nonroot hP hb hs (by simpa using hroot) hK.ri hext hbv

/-- A call answered by a call relation that keeps pointers valid keeps the facts of the run. -/
theorem facts_call {C : CallRel (HLang c I)} (hC : CallValid C) (hP : hPre f = true) (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) (hK : PointFacts c f b k e st) {g : String}
    {as : List Operand} {vs rs : List H.Val} (hsi : s.inst = .base (.call g as)) (ha : as.mapM (H.evalOp e) = some vs)
    (hc : C g vs st (.ret rs st')) (hbv : H.bindVals c.structs e s.dsts rs = some e₁) : PointFacts c f b (k + 1) e₁ st' := by
  obtain ⟨hext, hrs, hm₁, -⟩ := hC g vs st rs st' hc (mapM_evalOp_valid hK.ev ha) hK.mv
  have hdp := DefFacts.defPoint_succ (st := st) hP hb hr hs hK.dp hbv
    (fun hsupp => by simp [addrSpec, addrStep, hsi] at hsupp)
  exact ⟨point_succ hP hb hs hK.pi hbv, hdp,
    rootInv_nonroot hP hb hs (by simp [isRoot, hsi]) hK.ri hext hbv, bindVals_valid (hK.ev.mono hext.size_le) hrs hbv, hm₁⟩

/-- An `evm_mcopy` a window holds: its destination and its source read back to two roots, which hold two blocks. -/
theorem mcopy_blocks (hP : hPre f = true) (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) (hK : PointFacts c f b k e st) {T : Track} (hw : winInst c.structs f T s.inst = true) :
    ∀ d q l, s.inst = .base (.evm .mcopy [d, q, l]) → ∀ bd od bq oq, H.evalOp e d = some (.ptr bd od) →
      H.evalOp e q = some (.ptr bq oq) → bd ≠ bq := by
  intro d q l hi bd od bq oq hd hq
  have hdom : ∀ x, (.var x = d ∨ .var x = q) → DomAt f.skel f.dom b k x := fun x hx =>
    ops_dom hP hb hr hs (.var x) (by rw [hi]; rcases hx with rfl | rfl <;> simp [HInst.ops, Inst.args]) x rfl
  rw [hi] at hw
  have hok : srcOk c.structs f d q = true := by
    cases l with
    | imm _ _ => simp only [winInst, Bool.and_eq_true] at hw; exact hw.2
    | var _ => simp [winInst] at hw
  match d, q, hok with
  | .var xd, .var xq, hok =>
    simp only [srcOk] at hok
    split at hok
    · rename_i rd od' rq oq' hnd hnq
      have hne : rd ≠ rq := by simpa using hok
      obtain ⟨bd', -, hrvd, hrd, hxd, -, -⟩ :=
        norm_sound hP hb hr hK.dp hK.pi hK.ri normFuel xd rd od' hnd (hdom xd (.inl rfl))
      obtain ⟨bq', -, hrvq, hrq, hxq, -, -⟩ :=
        norm_sound hP hb hr hK.dp hK.pi hK.ri normFuel xq rq oq' hnq (hdom xq (.inr rfl))
      have h1 : bd = bd' := by
        simp only [H.evalOp, hxd, Option.some.injEq, H.Val.ptr.injEq] at hd
        exact hd.1.symm
      have h2 : bq = bq' := by
        simp only [H.evalOp, hxq, Option.some.injEq, H.Val.ptr.injEq] at hq
        exact hq.1.symm
      subst h1 h2
      exact hK.ri.2 rd rq bd bq 0 0 hrvd hrvq hne hrd hrq
    · cases hok
  | .var _, .imm _ _, hok => simp [srcOk] at hok
  | .imm _ _, _, hok => simp [srcOk] at hok

/-- What the input's run keeps on entering a block from `prev`: the roots, the address statements above, and a valid
    environment and memory. -/
structure BlkFacts (c : H.Ctx) (f : HFunc) (e : HEnv) (st : H.State) (prev : Option Nat) : Prop where
  ri : RootInv f e st
  dp : DefBlk (addrSpec c) f e st prev
  ev : EnvValid st.blocks.size e
  mv : MemValid st

theorem pointFacts_zero (hP : hPre f = true) {prev : Option Nat} (hb : f.block? b = some blk)
    (hi : BlockInv f c.structs e prev b) (hF : BlkFacts c f e st prev) (he : (HLang c I).enter e prev blk = some e₁) :
    PointFacts c f b 0 e₁ st := by
  have he' : H.enter c.structs e prev blk = some e₁ := by rw [enter_eq c I]; exact he
  exact ⟨point_zero hP hi hb he, DefFacts.defPoint_zero hP hb hi hF.dp he', rootInv_enter hP hb hF.ri he',
    enter_valid hF.ev he', hF.mv⟩

/-- The input's run of the rest `l` of a block, from the point before statement `k`, keeps the facts to its end. -/
theorem body_facts {C : CallRel (HLang c I)} (hC : CallValid C) (hP : hPre f = true) (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {e e' : (HLang c I).Env} {st st' : (HLang c I).St}, blk.body.drop k = l →
      ExecBodyO (HLang c I) C e l st (.cont e' st') → PointFacts c f b k e st → PointFacts c f b (k + l.length) e' st'
  | [], k, e, e', st, st', _, h, hK => by
    cases h
    simpa using hK
  | s :: ss, k, e, e', st, st', hk, h, hK => by
    have hs : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hk
      simpa [List.getElem?_drop] using this
    have hk' : blk.body.drop (k + 1) = ss := by
      have := congrArg (List.drop 1) hk
      rw [List.drop_drop] at this
      simpa [Nat.add_comm] using this
    have hlen : k + (s :: ss).length = k + 1 + ss.length := by simp only [List.length_cons]; omega
    rw [hlen]
    cases h with
    | step hst hbv hrest => exact body_facts hC hP hb hr ss hk' hrest (facts_step hP hb hr hs hK hst hbv)
    | call hcs ha hc hbv hrest =>
      exact body_facts hC hP hb hr ss hk' hrest (facts_call hC hP hb hr hs hK (hSyn_call.mp hcs) ha hc hbv)

/-- One block of the input's run, to the next block state, keeps the facts on entering it. -/
theorem oneBlock_facts {C : CallRel (HLang c I)} (hC : CallValid C) (hP : hPre f = true) {s t : (HLang c I).BState}
    (hbi : BlockInv f c.structs s.1 s.2.1 s.2.2.1) (hF : BlkFacts c f s.1 s.2.2.2 s.2.1)
    (h : OneBlock (HLang c I) C f s (.next t)) : BlkFacts c f t.1 t.2.2.2 t.2.1 := by
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨-, rfl⟩ := hTRes_goto ht
    have hK := body_facts hC hP hb hbi.reach _ (k := 0) rfl hbody (pointFacts_zero hP hb hbi hF he)
    rw [Nat.zero_add] at hK
    exact ⟨hK.ri, DefFacts.defPoint_edge hb hK.dp, hK.ev, hK.mv⟩

end facts

/-! ## A block's statements -/

section body

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

/-- The input runs the statements `inp` of its block from the place `k` as the output runs `out`: or it halts `ub`. -/
theorem body_cov {f : HFunc} (hP : hPre f = true) (hC : CallValid C) {b : Nat} {bb : HBlock} (hbb : f.block? b = some bb)
    (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (inp : List HStmt) (w : Option (Track × Pend)) (out : List HStmt), go c.structs f w inp out = true →
    ∀ {k : Nat}, bb.body.drop k = inp → ∀ {env : (HLang c I).Env} {σs σo : (HLang c I).St} {bo : (HLang c I).BO},
    PointFacts c f b k env σs → WinInv w env σs σo → ExecBodyO (HLang c I) C env out σo bo →
    (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBodyO (HLang c I) C env inp σs (.halt x)) ∨
      ExecBodyO (HLang c I) C env inp σs bo
  | [], w, out, hg, k, hk, env, σs, σo, bo, hK, hW, h => by
    simp only [go, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hg
    obtain ⟨rfl, rfl⟩ := hg
    have hW' : σs = σo := hW
    subst hW'
    cases h
    exact .inr .nil
  | s :: ss, w, out, hg, k, hk, env, σs, σo, bo, hK, hW, h => by
    have hs : bb.body[k]? = some s := by
      have := congrArg (·[0]?) hk
      simpa [List.getElem?_drop] using this
    have hk' : bb.body.drop (k + 1) = ss := by
      have := congrArg (List.drop 1) hk
      rw [List.drop_drop] at this
      simpa [Nat.add_comm] using this
    simp only [go] at hg
    split at hg
    · rename_i hhd
      obtain ⟨ts, rfl⟩ : ∃ ts, out = s :: ts := by
        cases out with
        | nil => simp at hhd
        | cons t ts =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          exact ⟨ts, by rw [hhd]⟩
      simp only [List.tail_cons] at hg
      cases w with
      | none =>
        dsimp only at hg
        have hW' : σs = σo := hW
        subst hW'
        cases h with
        | step hst hbv hrest =>
          rcases body_cov hP hC hbb hr ss none ts hg hk' (facts_step hP hbb hr hs hK hst hbv) rfl hrest with ⟨x, hx, h'⟩ | h'
          · exact .inl ⟨x, hx, .step hst hbv h'⟩
          · exact .inr (.step hst hbv h')
        | halt hst => exact .inr (.halt hst)
        | call hcs ha hc hbv hrest =>
          rcases body_cov hP hC hbb hr ss none ts hg hk' (facts_call hC hP hbb hr hs hK (hSyn_call.mp hcs) ha hc hbv) rfl
            hrest with ⟨x, hx, h'⟩ | h'
          · exact .inl ⟨x, hx, .call hcs ha hc hbv h'⟩
          · exact .inr (.call hcs ha hc hbv h')
        | callHalt hcs ha hc => exact .inr (.callHalt hcs ha hc)
      | some TU =>
        obtain ⟨T, U⟩ := TU
        dsimp only at hg
        split at hg
        · rename_i w' hst
          have hwin : winInst c.structs f T s.inst = true := by
            unfold step at hst
            split at hst <;> simp_all
          have hnc : ∀ {g as}, hSyn.call? s = some (g, as) → False := fun hcs => by
            rw [hSyn_call.mp hcs] at hwin
            simp [winInst] at hwin
          cases h with
          | step hst' hbv hrest =>
            rcases win_next hst hW (mcopy_blocks hP hbb hr hs hK hwin) hst' with
              ⟨x, hx, -⟩ | ⟨vs, σo', σs', hR, hsrc, hW'⟩
            · cases hx
            · cases hR
              rcases body_cov hP hC hbb hr ss w' ts hg hk' (facts_step hP hbb hr hs hK hsrc hbv) (hW' _ hbv) hrest with
                ⟨x, hx, h'⟩ | h'
              · exact .inl ⟨x, hx, .step hsrc hbv h'⟩
              · exact .inr (.step hsrc hbv h')
          | halt hst' =>
            rcases win_next hst hW (mcopy_blocks hP hbb hr hs hK hwin) hst' with
              ⟨x, hx, hsrc⟩ | ⟨vs, σo', σs', hR, -, -⟩
            · cases hx
              exact .inr (.halt hsrc)
            · cases hR
          | call hcs => exact (hnc hcs).elim
          | callHalt hcs => exact (hnc hcs).elim
        · cases hg
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hg
      obtain ⟨rfl, hg⟩ := hg
      have hW' : σs = σo := hW
      subst hW'
      split at hg
      · rename_i a n hd
        have hbv : H.bindVals c.structs env s.dsts [] = some env := by
          simp [(dropOf_spec hd).1, H.bindVals]
        rcases drop_run (I := I) (σ := σs) hd (stmt_uses hP hbb hr hs hK.pi) with hub | ⟨σs', hst, hW'⟩
        · exact .inl ⟨.ub, .inl rfl, .halt hub⟩
        · rcases body_cov hP hC hbb hr ss _ out hg hk' (facts_step hP hbb hr hs hK hst hbv) hW' h with ⟨x, hx, h'⟩ | h'
          · exact .inl ⟨x, hx, .step hst hbv h'⟩
          · exact .inr (.step hst hbv h')
      · cases hg

end body

/-! ## The function -/

/-- What `covOk` checks. -/
structure Spec (structs : List (String × List Ty)) (f f' : HFunc) : Prop where
  pre : hPre f = true
  params : f'.params = f.params
  blocks : List.Forall₂ (fun ob bb : HBlock => ob.id = bb.id ∧ ob.phis = bb.phis ∧ ob.term = bb.term ∧
    go structs f none bb.body ob.body = true) f'.blocks f.blocks

theorem covOk_spec {structs : List (String × List Ty)} {f f' : HFunc} (h : covOk structs f f' = true) : Spec structs f f' := by
  simp only [covOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hP, -⟩, hpar⟩, -⟩, hlen⟩, hall⟩ := h
  refine ⟨hP, hpar, List.forall₂_iff_zip.mpr ⟨hlen, fun hm => ?_⟩⟩
  have := hall _ hm
  simp only at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem find_cov {P : HBlock → HBlock → Prop} {id : Nat} :
    ∀ {l' l : List HBlock}, List.Forall₂ P l' l → (∀ {ob bb}, P ob bb → ob.id = bb.id) → ∀ {ob : HBlock},
      l'.find? (·.id == id) = some ob → ∃ bb, l.find? (·.id == id) = some bb ∧ P ob bb
  | _, _, .nil, _, _, h => by cases h
  | a' :: _, a :: _, .cons hr hl, hid, ob, h => by
    simp only [List.find?_cons] at h ⊢
    rw [hid hr] at h
    cases hh : (a.id == id) with
    | true => rw [hh] at h; cases h; exact ⟨a, rfl, hr⟩
    | false => rw [hh] at h; exact find_cov hl hid h

theorem head_cov {P : HBlock → HBlock → Prop} :
    ∀ {l' l : List HBlock}, List.Forall₂ P l' l → ∀ {ob : HBlock}, l'.head? = some ob → ∃ bb, l.head? = some bb ∧ P ob bb
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr⟩

section func

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

theorem oneBlock_cov {f f' : HFunc} (hS : Spec c.structs f f') (hC : CallValid C) {s : (HLang c I).BState}
    {n : Next (HLang c I)} (hbi : BlockInv f c.structs s.1 s.2.1 s.2.2.1) (hF : BlkFacts c f s.1 s.2.2.2 s.2.1)
    (h : OneBlock (HLang c I) C f' s n) :
    (∃ x, (x = .ub ∨ x = .exhausted) ∧ OneBlock (HLang c I) C f s (.done (.halt x))) ∨ OneBlock (HLang c I) C f s n := by
  obtain ⟨env, prev, id, st⟩ := s
  have key : ∀ {ob : HBlock} {env₁ : HEnv} {bo : (HLang c I).BO}, hSyn.block? f' id = some ob →
      (HLang c I).enter env prev ob = some env₁ → ExecBodyO (HLang c I) C env₁ (hSyn.body ob) st bo →
      ∃ bb, hSyn.block? f id = some bb ∧ (HLang c I).enter env prev bb = some env₁ ∧ hSyn.term ob = hSyn.term bb ∧
        ((∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBodyO (HLang c I) C env₁ (hSyn.body bb) st (.halt x)) ∨
          ExecBodyO (HLang c I) C env₁ (hSyn.body bb) st bo) := by
    intro ob env₁ bo hob he hbody
    obtain ⟨bb, hbb, -, hphis, hterm, hgo⟩ := find_cov hS.blocks (fun h => h.1) hob
    have he' : (HLang c I).enter env prev bb = some env₁ := by
      have : (HLang c I).enter env prev bb = (HLang c I).enter env prev ob := by
        simp only [Lang.enter, hSyn, hphis]
      rw [this]
      exact he
    exact ⟨bb, hbb, he', hterm, body_cov hS.pre hC hbb hbi.reach bb.body none ob.body hgo (k := 0) (by simp)
      (pointFacts_zero hS.pre hbb hbi hF he') rfl hbody⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨bb, hbb, he', hterm, hr⟩ := key hb he hbody
    rcases hr with ⟨x, hx, h'⟩ | h'
    · exact .inl ⟨x, hx, .bodyHalt hbb he' h'⟩
    · exact .inr (.goto hbb he' h' (hterm ▸ ht))
  | ret hb he hbody ht =>
    obtain ⟨bb, hbb, he', hterm, hr⟩ := key hb he hbody
    rcases hr with ⟨x, hx, h'⟩ | h'
    · exact .inl ⟨x, hx, .bodyHalt hbb he' h'⟩
    · exact .inr (.ret hbb he' h' (hterm ▸ ht))
  | halt hb he hbody ht =>
    obtain ⟨bb, hbb, he', hterm, hr⟩ := key hb he hbody
    rcases hr with ⟨x, hx, h'⟩ | h'
    · exact .inl ⟨x, hx, .bodyHalt hbb he' h'⟩
    · exact .inr (.halt hbb he' h' (hterm ▸ ht))
  | bodyHalt hb he hbody =>
    obtain ⟨bb, hbb, he', -, hr⟩ := key hb he hbody
    rcases hr with ⟨x, hx, h'⟩ | h'
    · exact .inl ⟨x, hx, .bodyHalt hbb he' h'⟩
    · exact .inr (.bodyHalt hbb he' h')

theorem execBlocks_cov {f f' : HFunc} (hS : Spec c.structs f f') (hC : CallValid C) {s : (HLang c I).BState}
    {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f' s o) : BlockInv f c.structs s.1 s.2.1 s.2.2.1 →
    BlkFacts c f s.1 s.2.2.2 s.2.1 →
    (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBlocksO (HLang c I) C f s (.halt x)) ∨ ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hbi hF
    rcases oneBlock_cov hS hC hbi hF h₁ with ⟨x, hx, h₁'⟩ | h₁'
    · exact .inl ⟨x, hx, .done h₁'⟩
    · rcases ih (oneBlock_inv hS.pre hbi h₁') (oneBlock_facts hC hS.pre hbi hF h₁') with ⟨x, hx, h₂⟩ | h₂
      · exact .inl ⟨x, hx, .next h₁' h₂⟩
      · exact .inr (.next h₁' h₂)
  | done h₁ =>
    intro hbi hF
    rcases oneBlock_cov hS hC hbi hF h₁ with ⟨x, hx, h₁'⟩ | h₁'
    · exact .inl ⟨x, hx, .done h₁'⟩
    · exact .inr (.done h₁')

end func

/-- An accepted pair is a refinement at `Rel.eqSubV`: from the same valid arguments and state, under calls that keep pointers
    valid, the input's run halts `ub` or `exhausted`, or is the output's. -/
theorem covSim {c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc} (h : covOk c.structs f f' = true) : FuncSimV c I f' f := by
  have hS := covOk_spec h
  intro C hC C' hC' ρ args' args st' st o' ha hs hrun
  obtain ⟨og, ⟨e', env, he', hp, hr⟩, hog⟩ :=
    FuncSim.refl (Rel.eqSubV_fund c I) f' C C' hC' ρ args' args st' st o' ha hs hrun
  obtain ⟨e₀, he₀, hP₀⟩ := head_cov hS.blocks he'
  have hp₂ : H.bindVals c.structs {} f.params args = some env := by
    rw [← hS.params]
    exact hp
  have hid : hSyn.bid e' = hSyn.bid e₀ := hP₀.1
  rw [hid] at hr
  obtain ⟨-, hvs⟩ := Rel.eqSubV_vals ha
  obtain ⟨-, hsz, hm⟩ := hs
  subst hsz
  have hF : BlkFacts c f env st none :=
    ⟨rootInv_init hS.pre hp₂, (fun p hp' => by cases hp'), bindVals_valid (EnvValid.empty _) hvs hp₂, hm⟩
  rcases execBlocks_cov hS hC hr (entry_inv hS.pre he₀ hp₂) hF with ⟨x, hx, hb⟩ | hb
  · exact ⟨.halt x, ⟨e₀, env, he₀, hp₂, hb⟩, .inl ⟨x, rfl, hx⟩⟩
  · exact ⟨og, ⟨e₀, env, he₀, hp₂, hb⟩, hog⟩

end Fe.Sonatina.Stage3.Place.LsCover
