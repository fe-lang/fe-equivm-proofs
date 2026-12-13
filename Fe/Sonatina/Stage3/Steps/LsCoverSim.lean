import Fe.Sonatina.Stage3.Steps.LsCover
import Fe.Sonatina.Stage3.Steps.LsFacts

/-!
# Overwritten `memzero`s and `mstore`s: the proof (`load_store`, hop E1)

`covSim`: an output that `covOk` accepts refines its input, at `Rel.eqSubV` (`FuncSimV`: the calls keep pointers valid).  The
output's run comes from `FuncSim.refl`, and the input runs each of its blocks (`execBlocks_cov`): the same statements, but for
the removed ones.  The input's run keeps `LsFacts.PointFacts` (`facts_step`, `facts_call`, `body_facts`,
`oneBlock_facts`): an `evm_mcopy` of a window reads another root's block than its destination's (`mcopy_blocks`, from
`LsAvail.norm_sound` and `LsAvail.RootInv`), where the two runs agree.

The invariant (`WinsInv W env σs σo`): the input's state `σs` and the output's `σo` are equal but in the cells some open window
of `W` may pend (`WinP`: at a block and an offset that its known values point at, `TrackInv`, the bytes it pends, `PendP`;
`Agree`).  The input runs a removed statement to `ub`, or to a state that differs from the output's only in the bytes it wrote,
which the window it opens pends (`drop_run`, `wins_drop`).  A statement the output keeps while windows are open runs in both, the
same instruction from the same environment (`wins_next`): a binary operation, a comparison, a cast, a `gep`, an `agg.make`, an
`mstore` and a `memzero` depend on the state only through the address words and the blocks' sizes (`winStep`, `winStep_congr`),
and write the same cells in both; an allocation adds the same block to both; a write at a known offset takes its bytes out of the
pending ones (`wins_after`).  With no window open, the states are equal (`winsInv_nil`, `Agree.eq`).  At the block's end an exit
that reads no memory, a `jump`, a `br` or a `br_table` reads the state only through the address words and the accounts
(`stepTerm_agree`); any other terminator runs with no window open.  Entering a block, the windows its claims name are open
(`EdgeInv`): the edge's carried windows lie inside them (`wins_edge`, from `edgeOk`).  A claimed window only adds cells where the
runs may differ, so the claims of the entry block, and of a block entered by an edge that carries no window, hold at once.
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

/-- Both runs add the same block. -/
theorem Agree.alloc {P : Nat → Nat → Prop} {σs σo : H.State} (h : Agree P σs σo) (k : H.BlockKind) (n a : Nat)
    (fr : List UInt8) : Agree P (σs.alloc k n a fr) (σo.alloc k n a fr) := by
  refine ⟨h.world, h.heap, by simp [State.alloc, h.size], fun x => ?_, fun x i hp => ?_⟩
  · have := h.blk x
    simp only [blkMeta, State.alloc, Array.getElem?_push, h.size] at this ⊢
    split
    · rfl
    · exact this
  · have := h.cell x i hp
    simp only [State.cell, State.alloc, Array.getElem?_push, h.size] at this ⊢
    split
    · rfl
    · exact this

/-- Both runs set the same heap requirement. -/
theorem Agree.heapSet {P : Nat → Nat → Prop} {σs σo : H.State} (h : Agree P σs σo) (q : Nat) :
    Agree P { σs with heapReq := q } { σo with heapReq := q } :=
  ⟨h.world, rfl, h.size, h.blk, h.cell⟩

/-! ## The invariant of the windows -/

/-- The cells of block `b` at the offsets from `o` that are pending, below `2 ^ 256`. -/
def PendP (b o : Nat) (U : Pend) (x i : Nat) : Prop := x = b ∧ o ≤ i ∧ i < 2 ^ 256 ∧ InPend U (i - o)

/-- Each known value is a pointer into block `b`, at its offset from `o`. -/
def TrackInv (b o : Nat) (T : Track) (env : HEnv) : Prop :=
  ∀ p ∈ T, env[p.1]? = some (.ptr b ((o + p.2) % 2 ^ 256))

/-- The cells the window `w` may pend: at a block `b`, from an offset `o` below `2 ^ 256`, that its known values point at. -/
def WinP (env : HEnv) (w : Win) (x i : Nat) : Prop := ∃ b o, o < 2 ^ 256 ∧ TrackInv b o w.1 env ∧ PendP b o w.2 x i

/-- The windows `W` open in the output's run at the environment `env`: the input's state `σs` differs from the output's `σo` only
    in cells a window may pend. -/
def WinsInv (W : List Win) (env : HEnv) (σs σo : H.State) : Prop :=
  Agree (fun x i => ∃ w ∈ W, WinP env w x i) σs σo

/-- A state agrees with itself under any windows. -/
theorem winsInv_same (W : List Win) (env : HEnv) (σ : H.State) : WinsInv W env σ σ :=
  (Agree.refl σ).mono fun _ _ h => h.elim

/-- With no window open, the invariant is the equality of the states. -/
theorem winsInv_nil {env : HEnv} {σs σo : H.State} : WinsInv [] env σs σo ↔ σs = σo := by
  constructor
  · intro h
    exact (h.mono fun _ _ ⟨_, hw, _⟩ => by cases hw).eq
  · rintro rfl
    exact winsInv_same [] env σs

theorem offOf_eval {b o : Nat} {T : Track} {env : HEnv} (hT : TrackInv b o T env) {p : Operand} {d : Nat}
    (h : offOf T p = some d) : H.evalOp env p = some (.ptr b ((o + d) % 2 ^ 256)) := by
  cases p with
  | var y => exact hT (y, d) (lookup_mem h)
  | imm _ _ => cases h

/-- Byte `j` pending in `U` is pending in `V` when `pendSub U V`. -/
theorem inPend_fold : ∀ (V U : Pend) (j : Nat),
    InPend (V.foldl (fun U p => U.sub p.1 p.2) U) j ↔ InPend U j ∧ ¬ InPend V j
  | [], U, j => by simp [InPend]
  | p :: V, U, j => by
    rw [List.foldl_cons, inPend_fold V, inPend_sub]
    simp only [InPend, List.mem_cons, exists_eq_or_imp, not_or]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- `pendSub U V`: every cell pending in `U` is pending in `V`. -/
theorem pendSub_spec {U V : Pend} (h : pendSub U V = true) {j : Nat} (hj : InPend U j) : InPend V j := by
  unfold pendSub at h
  rw [List.isEmpty_iff] at h
  by_contra hn
  have := (inPend_fold V U j).mpr ⟨hj, hn⟩
  rw [h] at this
  obtain ⟨p, hp, -⟩ := this
  cases hp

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

/-- `H.stepInst` of the instructions of a window (`winInst`), apart from the state they write (an `evm_mcopy` reads the cells of
    its source in the state it is given; `evm_malloc` and `alloca` are `HStep`'s own rules). -/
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
    | .cmp cop a b => op a fun x => op b fun y =>
      if x.bits == y.bits then .ok [.int 1 (if cop.eval x.bits (w x) (w y) then 1 else 0)] .empty []
      else .stuck "ill-typed operands"
    | .isZero a => op a fun x => .ok [.int 1 (if w x == 0 then 1 else 0)] .empty []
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
    | .malloc _ | .alloca _ => .stuck "an allocation or call outside the relation"
    | _ => .stuck ""
  | .gep baseTy base idxs =>
    match H.evalOp env base, idxs.mapM (H.evalOp env) with
    | some b, some is =>
      if b.isScalar && is.all H.Val.isScalar then
        match H.gepOffset c.structs st.word baseTy is, baseTy with
        | some off, .ptr _ => match b with
          | .ptr blk o => .ok [.ptr blk ((o + off) % 2 ^ 256)] .empty []
          | .int _ n => .ok [.int 256 ((n + off) % 2 ^ 256)] .empty []
          | .agg _ | .cref .. => .stuck "an aggregate operand of a scalar instruction"
        | _, _ => .stuck "a gep H does not define"
      else .stuck "an aggregate operand of a scalar instruction"
    | _, _ => .stuck "an operand with no value"
  | .aggMake ty args =>
    match args.mapM (H.evalAggArg c env) with
    | some vals =>
      if Ty.hType c.structs sizeFuel ty && H.Val.fitsIn c.structs (.agg vals) ty then .ok [.agg vals] .empty []
      else if !Ty.hType c.structs sizeFuel ty && Ty.vType c.structs sizeFuel ty &&
          H.Val.fitsIn c.structs (.agg vals) ty then .ok [.agg vals] .empty []
      else .stuck "agg.make of a type that is not an aggregate type of H, or of fields that do not fit it"
    | none => .stuck "an operand with no value"
  | .extractConst agg k =>
    match H.evalOp env agg with
    | some (.agg fs) => match fs[k]? with
      | some v => .ok [v] .empty []
      | none => .stuck "an extract_value index out of bounds"
    | some _ => .stuck "extract_value of a scalar"
    | none => .stuck "an operand with no value"
  | .objProj baseTy base idxs =>
    match H.evalOp env base, idxs.mapM (H.evalOp env) with
    | some b, some is =>
      if b.isScalar && is.all H.Val.isScalar then
        match H.gepOffset c.structs st.word (.ptr baseTy) (.int 256 0 :: is) with
        | some off => match b with
          | .ptr blk o => .ok [.ptr blk ((o + off) % 2 ^ 256)] .empty []
          | .int _ n => .ok [.int 256 ((n + off) % 2 ^ 256)] .empty []
          | .agg _ | .cref .. => .stuck "an aggregate operand of a scalar instruction"
        | none => .stuck "an obj.proj H does not define"
      else .stuck "an aggregate operand of a scalar instruction"
    | _, _ => .stuck "an operand with no value"
  | .objStore ty obj val =>
    match H.evalOp env obj with
    | some x =>
      if x.isScalar then match H.evalOp env val with
        | some y =>
          if Ty.hType c.structs sizeFuel ty && y.fitsIn c.structs ty then
            match sizeOf c.structs sizeFuel ty with
            | some n => match st.range x n with
              | some r => .ok [] r y.cells
              | none => .ub
            | none => .stuck "a store of a type with no size"
          else .stuck "a store of a type that is not a value, or of a value not of its type"
        | none => .stuck "an operand with no value"
      else .stuck "an aggregate operand of a scalar instruction"
    | none => .stuck "an operand with no value"
  | _ => .stuck ""

theorem stepInst_win {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f : HFunc} {W : List Win}
    {env : HEnv} {st : H.State} {i : HInst} (hw : winInst structs f W i = true) :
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
    case cmp op a b =>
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
      cases x.bits == y.bits <;> rfl
    case isZero a =>
      simp only [H.stepInst, winStep]
      cases H.evalOp env a <;> dsimp only
      · rfl
      rename_i x
      cases x.isScalar <;> rfl
    case malloc a => rfl
    case alloca ty => rfl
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
  case gep baseTy base idxs =>
    simp only [H.stepInst, winStep]
    cases H.evalOp env base <;> cases idxs.mapM (H.evalOp env) <;> dsimp only
    all_goals try rfl
    rename_i b is
    by_cases hs : (b.isScalar && is.all H.Val.isScalar) = true
    · rw [if_pos hs, if_pos hs]
      cases H.gepOffset c.structs st.word baseTy is <;> cases baseTy <;> dsimp only
      all_goals try rfl
      cases b <;> rfl
    · rw [if_neg hs, if_neg hs]
      rfl
  case aggMake ty args =>
    simp only [H.stepInst, winStep]
    cases args.mapM (H.evalAggArg c env) <;> dsimp only
    · rfl
    rename_i vals
    by_cases h1 : (Ty.hType c.structs sizeFuel ty && H.Val.fitsIn c.structs (.agg vals) ty) = true
    · simp only [h1, ite_true]
      rfl
    · by_cases h2 : (!Ty.hType c.structs sizeFuel ty && Ty.vType c.structs sizeFuel ty &&
          H.Val.fitsIn c.structs (.agg vals) ty) = true
      · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false]
        rfl
      · simp only [h1, h2, Bool.false_eq_true, ite_false]
        rfl
  case extractConst agg k =>
    simp only [H.stepInst, winStep]
    cases H.evalOp env agg with
    | none => rfl
    | some v =>
      cases v with
      | agg fs => dsimp only; cases fs[k]? <;> rfl
      | _ => rfl
  case objProj baseTy base idxs =>
    simp only [H.stepInst, winStep]
    cases H.evalOp env base <;> cases idxs.mapM (H.evalOp env) <;> dsimp only
    all_goals try rfl
    rename_i b is
    by_cases hs : (b.isScalar && is.all H.Val.isScalar) = true
    · simp only [hs, ite_true]
      cases H.gepOffset c.structs st.word (.ptr baseTy) (.int 256 0 :: is) <;> dsimp only
      · rfl
      · cases b <;> rfl
    · simp only [hs]
      rfl
  case objStore ty obj val =>
    simp only [H.stepInst, winStep]
    cases H.evalOp env obj with
    | none => rfl
    | some x =>
      dsimp only
      by_cases hxs : x.isScalar = true
      · simp only [hxs, ite_true]
        cases H.evalOp env val with
        | none => rfl
        | some y =>
          dsimp only
          by_cases h1 : (Ty.hType c.structs sizeFuel ty && y.fitsIn c.structs ty) = true
          · simp only [h1, ite_true]
            cases sizeOf c.structs sizeFuel ty with
            | none => rfl
            | some n => dsimp only; cases st.range x n <;> rfl
          · simp only [h1]
            rfl
      · simp only [hxs]
        rfl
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
  have hwf : σs.word = σo.word := funext hA.word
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
  all_goals simp only [winStep, hwf, hr]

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

theorem winStep_objStore_at {c : H.Ctx} {env : HEnv} {st : H.State} {p v : Operand} {ty : Ty} {b o' : Nat}
    {vs : List H.Val} {r : H.Range} {cs : List H.MByte} (hty : Ty.value ty = true)
    (hp : H.evalOp env p = some (.ptr b o')) (h : winStep c env st (.objStore ty p v) = .ok vs r cs) :
    r = .at b o' ∧ cs.length = 32 := by
  simp only [winStep, hp, H.Val.isScalar, ite_true] at h
  cases hv : H.evalOp env v with
  | none => simp [hv] at h
  | some y =>
    simp only [hv] at h
    cases hf : (Ty.hType c.structs sizeFuel ty && y.fitsIn c.structs ty) with
    | false => simp [hf] at h
    | true =>
      have hfit : y.fits ty = true := by
        rw [← Val.fitsIn_eq_fits_of_value (structs := c.structs) hty]
        exact (Bool.and_eq_true _ _ |>.mp hf).2
      have h32 : sizeOf c.structs sizeFuel ty = some 32 := MemAvail.sizeOf_value hty
      simp only [hf, ite_true, h32] at h
      cases hr : st.range (.ptr b o') 32 with
      | none => simp [hr] at h
      | some r' =>
        simp only [hr, WRes.ok.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        rcases range_ptr' hr with ⟨h0, -⟩ | ⟨hr', -⟩
        · cases h0
        · exact ⟨hr', cells_length y (Val.isScalar_of_fits hfit)⟩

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
  · rename_i ty p v hi
    rw [hi] at hs
    split at hwr
    · rename_i hty
      obtain ⟨d', hd', hdm⟩ := Option.map_eq_some_iff.mp hwr
      simp only [Prod.mk.injEq] at hdm
      obtain ⟨rfl, rfl⟩ := hdm
      obtain ⟨hr, hl⟩ := winStep_objStore_at hty (offOf_eval hT hd') hs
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
    {r : H.Range} {cs : List H.MByte} (hT : TrackInv b o T env) (h : resOff c.structs T i = some d)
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
  · rename_i baseTy y idxs
    obtain ⟨d₀, hd₀, hmap⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨off, hoff, rfl⟩ := Option.map_eq_some_iff.mp hmap
    have hy : env[y]? = some (.ptr b ((o + d₀) % 2 ^ 256)) := hT (y, d₀) (lookup_mem hd₀)
    obtain ⟨vs_i, hmap_i, hall_i, hgoff⟩ := LsAvail.gepImm_offset env st hoff
    simp only [List.mapM_cons, H.evalOp, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hmap_i
    cases hm : idxs.mapM (H.evalOp env) with
    | none => simp [hm] at hmap_i
    | some is =>
      simp only [hm, Option.bind_some, Option.some.injEq] at hmap_i
      subst hmap_i
      have his_sc : is.all H.Val.isScalar = true := by
        simp only [List.all_cons, Bool.and_eq_true] at hall_i
        exact hall_i.2
      simp only [winStep, H.evalOp, hy, hm, H.Val.isScalar, his_sc, Bool.and_self, ite_true, hgoff, WRes.ok.injEq] at hs
      obtain ⟨rfl, -, -⟩ := hs
      simp [Nat.add_assoc]
  · cases h

theorem bindVals_one {structs : List (String × List Ty)} {env env₂ : HEnv} {x : Nat} {ty : Ty} {v : H.Val}
    (h : H.bindVals structs env [(x, ty)] [v] = some env₂) : env₂[x]? = some v := by
  unfold H.bindVals at h
  split at h
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Option.some.injEq] at h
    subst h
    simp
  · cases h

/-- The known values a statement does not define stay. -/
theorem track_keep {structs : List (String × List Ty)} {b o : Nat} {T : Track} {env env₂ : HEnv} {s : HStmt}
    {vs : List H.Val} (hT : TrackInv b o T env) (hbind : H.bindVals structs env s.dsts vs = some env₂) :
    TrackInv b o (T.filter fun p => !(s.dsts.any (·.1 == p.1))) env₂ := by
  have hframe := (bindVals_get hbind).1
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

/-- The known values after a statement whose result is no known offset. -/
theorem track_none {structs : List (String × List Ty)} {b o : Nat} {T : Track} {env env₂ : HEnv} {s : HStmt}
    {vs : List H.Val} (hT : TrackInv b o T env) (hr : resOff structs T s.inst = none)
    (hbind : H.bindVals structs env s.dsts vs = some env₂) : TrackInv b o (trackStep structs T s) env₂ := by
  unfold trackStep
  split
  · rename_i hd
    rw [hr] at hd
    cases hd
  · exact track_keep hT hbind

/-- The known values after a window's statement. -/
theorem track_succ {c : H.Ctx} {b o : Nat} {T : Track} {env env₂ : HEnv} {s : HStmt} {st : H.State} {vs : List H.Val}
    {r : H.Range} {cs : List H.MByte} (hT : TrackInv b o T env) (hs : winStep c env st s.inst = .ok vs r cs)
    (hbind : H.bindVals c.structs env s.dsts vs = some env₂) : TrackInv b o (trackStep c.structs T s) env₂ := by
  have hkeep := track_keep hT hbind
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

/-- The windows after a statement that writes `n` cells at `r` in both runs (none for `.empty`), whose writes at known offsets
    are the ones `written` credits, and whose known values `trackStep` gives. -/
theorem wins_after {structs : List (String × List Ty)} {W : List Win} {s : HStmt} {env env₂ : HEnv} {σs' σo' : H.State} {r : H.Range} {n : Nat}
    (hA : Agree (fun x i => (∃ w ∈ W, WinP env w x i) ∧ ¬ WrAt r n x i) σs' σo')
    (hwr : ∀ w ∈ W, ∀ b o d m, TrackInv b o w.1 env → written w.1 s = some (d, m) →
      n = m ∧ (r = .at b ((o + d) % 2 ^ 256) ∨ (r = .empty ∧ m = 0)))
    (htr : ∀ w ∈ W, ∀ b o, TrackInv b o w.1 env → TrackInv b o (trackStep structs w.1 s) env₂) :
    WinsInv (winAfter structs W s) env₂ σs' σo' := by
  refine hA.mono fun x i hp => ?_
  obtain ⟨⟨w, hw, b, o, ho, hT, hx, hoi, hi, hj⟩, hnw⟩ := hp
  have hj' : InPend (pendAfter w.1 w.2 s) (i - o) := by
    unfold pendAfter
    split
    · rename_i d m hwm
      refine inPend_sub.mpr ⟨hj, fun ⟨h1, h2⟩ => hnw ?_⟩
      obtain ⟨hn, hr⟩ := hwr w hw b o d m hT hwm
      have hmod : (o + d) % 2 ^ 256 = o + d := Nat.mod_eq_of_lt (by omega)
      rcases hr with rfl | ⟨rfl, rfl⟩
      · simp only [WrAt, hmod, hn]
        omega
      · omega
    · exact hj
  refine ⟨(trackStep structs w.1 s, pendAfter w.1 w.2 s), List.mem_filterMap.mpr ⟨w, hw, ?_⟩, b, o, ho, htr w hw b o hT, hx,
    hoi, hi, hj'⟩
  rw [if_neg]
  intro hE
  rw [List.isEmpty_iff] at hE
  rw [hE] at hj'
  obtain ⟨p, hp, -⟩ := hj'
  cases hp

/-- A statement of the windows, run by the output, is run by the input: the same `ub` or `exhausted`, or the same values, the
    windows' invariant holding after it.  Given that an `evm_mcopy`'s destination and source point into two blocks. -/
theorem wins_next {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {W : List Win} {s : HStmt} {env : HEnv} {σs σo : H.State}
    (hwin : winInst c.structs f W s.inst = true) (hW : WinsInv W env σs σo)
    (hsrc : ∀ d q l, s.inst = .base (.evm .mcopy [d, q, l]) → ∀ bd od bq oq, H.evalOp env d = some (.ptr bd od) →
      H.evalOp env q = some (.ptr bq oq) → bd ≠ bq)
    {R : SRes H.Val H.State H.Outcome} (h : HStep c I env σo s R) :
    (∃ x, R = .halt x ∧ HStep c I env σs s (.halt x)) ∨
    ∃ vs σo' σs', R = .ok vs σo' ∧ HStep c I env σs s (.ok vs σs') ∧
      ∀ env₂, H.bindVals c.structs env s.dsts vs = some env₂ → WinsInv (winAfter c.structs W s) env₂ σs' σo' := by
  have hA := hW
  -- an `evm_mcopy` reads a block of the source, another than the destination's, which every window knows: the same cells
  have hcp : ∀ args vs x y l rs, s.inst = .base (.evm .mcopy args) → args.mapM (H.evalOp env) = some vs → vs = [x, y, l] →
      σo.range y (σo.word l) = some rs → σs.cells rs (σo.word l) = σo.cells rs (σo.word l) := by
    intro args vs x y l rs hi hv hvs hrs
    subst hvs
    rw [hi] at hwin
    match args, hv, hwin with
    | [d, q, .imm bits m], hv, hwin =>
      simp only [winInst, Bool.and_eq_true, List.all_eq_true] at hwin
      obtain ⟨hx, hy, -⟩ := mapM_three hv
      cases rs with
      | empty => rfl
      | «at» bq oq =>
        obtain rfl := range_at hrs
        refine hA.cellsAt (fun i ⟨w, hw, hP⟩ => ?_) oq _
        obtain ⟨dd, hdd⟩ := Option.isSome_iff_exists.mp (hwin.1 w hw)
        obtain ⟨b, o, -, hT, hxb, -⟩ := hP
        have hd := offOf_eval hT hdd
        rw [hx] at hd
        cases hd
        exact hsrc d q _ hi b _ bq oq hx hy hxb.symm
    | [], _, hwin | [_], _, hwin | [_, _], _, hwin | _ :: _ :: _ :: _ :: _, _, hwin => simp [winInst] at hwin
    | [_, _, .var _], _, hwin => simp [winInst] at hwin
  have hcong := winStep_congr hA c env s.inst hcp
  have hnoWr : ∀ x i, (∃ w ∈ W, WinP env w x i) → (∃ w ∈ W, WinP env w x i) ∧ ¬ WrAt .empty 0 x i :=
    fun _ _ hp => ⟨hp, id⟩
  cases h with
  | ok hok =>
    rw [stepInst_win hwin] at hok
    cases hWs : winStep c env σo s.inst with
    | ok vs₁ r cs =>
      rw [hWs] at hok
      simp only [WRes.run, H.IRes.ok.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      refine .inr ⟨vs₁, _, σs.write r cs, rfl, .ok (by rw [stepInst_win hwin, hcong, hWs]; rfl), fun env₂ hbind => ?_⟩
      exact wins_after (hA.write_both r cs) (fun w _ b o d m hT hwm => written_at hT hwm hWs)
        (fun w _ b o hT => track_succ hT hWs hbind)
    | ub => rw [hWs] at hok; simp [WRes.run] at hok
    | stuck m => rw [hWs] at hok; simp [WRes.run] at hok
  | exit hex =>
    rw [stepInst_win hwin] at hex
    cases hWs : winStep c env σo s.inst <;> rw [hWs] at hex <;> simp [WRes.run] at hex
  | ub hub =>
    refine .inl ⟨.ub, rfl, .ub ?_⟩
    rw [stepInst_win hwin] at hub
    rw [stepInst_win hwin, hcong]
    cases hWs : winStep c env σo s.inst <;> rw [hWs] at hub <;> simp [WRes.run] at hub ⊢
  | alloca hs hn ha hf =>
    have h' := HStep.alloca (c := c) (I := I) (env := env) (st := σs) hs hn ha hf
    rw [hA.size] at h'
    refine .inr ⟨_, _, _, rfl, h', fun env₂ hbind => ?_⟩
    have hr : ∀ T : Track, resOff c.structs T s.inst = none := fun T => by rw [hs]; rfl
    exact wins_after (r := .empty) (n := 0) ((hA.alloc _ _ _ _).mono hnoWr)
      (fun w _ b o d m _ hwm => by simp [written, hs] at hwm) (fun w _ b o hT => track_none hT (hr _) hbind)
  | objAlloc hs => rw [hs] at hwin; simp [winInst] at hwin
  | malloc hs hv hsc hbud ha hf =>
    have hw := hA.word
    have h' := HStep.malloc (c := c) (I := I) (st := σs) hs hv hsc (by rw [hA.heap, hw]; exact hbud) (by rw [hw]; exact ha)
      (by rw [hw]; exact hf)
    rw [hA.size, hw, hA.heap] at h'
    refine .inr ⟨_, _, _, rfl, h', fun env₂ hbind => ?_⟩
    have hr : ∀ T : Track, resOff c.structs T s.inst = none := fun T => by rw [hs]; rfl
    exact wins_after (r := .empty) (n := 0) (((hA.alloc _ _ _ _).heapSet _).mono hnoWr)
      (fun w _ b o d m _ hwm => by simp [written, hs] at hwm) (fun w _ b o hT => track_none hT (hr _) hbind)
  | exhausted hs hv hsc hbud =>
    exact .inl ⟨.exhausted, rfl, .exhausted hs hv hsc (by rw [hA.heap, hA.word]; exact hbud)⟩

/-! ## The removed statements -/

private theorem addrOp_of_scalarOp {decls : List (Nat × Ty)} {o : Operand} (h : AdceH.scalarOp decls o = true) :
    (AdceH.opTy decls o).any (fun t => Ty.value t || Ty.isObjRef t) = true := by
  simp only [AdceH.scalarOp, Option.any_eq_true] at h ⊢
  obtain ⟨ty, hty, hv⟩ := h
  exact ⟨ty, hty, by simp [hv]⟩

theorem dropOf_spec {structs : List (String × List Ty)} {f : HFunc} {decls : List (Nat × Ty)} {s : HStmt} {base d n : Nat}
    (h : dropOf structs f decls s = some (base, d, n)) :
    s.dsts = [] ∧ ∃ a, (AdceH.opTy decls (.var a)).any (fun t => Ty.value t || Ty.isObjRef t) = true ∧
      ((base = a ∧ d = 0) ∨ (MemAvail.norm structs f MemAvail.normFuel (.var a) = some (base, d) ∧ d + n < 2 ^ 256)) ∧
      ((∃ bits, s.inst = .base (.memzero (.var a) (.imm bits n))) ∨
        n = 32 ∧ ∃ v ty, (s.inst = .base (.mstore (.var a) v ty) ∨ s.inst = .objStore ty (.var a) v) ∧
          AdceH.valOp decls v = true ∧ AdceH.opTy decls v = some ty) := by
  unfold dropOf at h
  split at h
  · rename_i a bits n' hds hi
    split at h
    · rename_i hsc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hds, a, addrOp_of_scalarOp hsc, .inl ⟨rfl, rfl⟩, .inl ⟨bits, hi⟩⟩
    · cases h
  · rename_i a v ty hds hi
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hds, a, addrOp_of_scalarOp hc.1.1, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, v, ty, .inl hi, hc.1.2, hc.2⟩⟩
    · cases h
  · rename_i ty a v hds hi
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases hn : MemAvail.norm structs f MemAvail.normFuel (.var a) with
      | none =>
        simp only [hn, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hds, a, hc.1.1, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, v, ty, .inr hi, hc.1.2, hc.2⟩⟩
      | some rd =>
        obtain ⟨r, d'⟩ := rd
        simp only [hn] at h
        split at h
        · rename_i hlt
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hds, a, hc.1.1, .inr ⟨hn, hlt⟩, .inr ⟨rfl, v, ty, .inr hi, hc.1.2, hc.2⟩⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hds, a, hc.1.1, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, v, ty, .inr hi, hc.1.2, hc.2⟩⟩
    · cases h
  · cases h

private theorem hType_of_value {structs : List (String × List Ty)} {ty : Ty} (hv : Ty.value ty = true) :
    Ty.hType structs sizeFuel ty = true := by
  cases ty <;> simp_all [Ty.value, Ty.hType]

/-- A removed statement, at a point where its operands are bound to values of their types, is run by the input: to `ub`, to the
    same state (no bytes), or to a write of its `n` bytes at the pointer `a` holds (and `(base, d)` relates `base` to `a`). -/
theorem drop_run {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {s : HStmt} {base d n : Nat} {env : HEnv} {σ : H.State}
    (hd : dropOf c.structs f f.decls s = some (base, d, n)) (hok : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) :
    HStep c I env σ s (.halt .ub) ∨ (n = 0 ∧ HStep c I env σ s (.ok [] σ)) ∨
      ∃ a b o cs, n ≠ 0 ∧ HStep c I env σ s (.ok [] (σ.write (.at b o) cs)) ∧ cs.length = n ∧ o + n < 2 ^ 256 ∧
        env[a]? = some (.ptr b o) ∧ Operand.var a ∈ s.inst.ops ∧
        ((base = a ∧ d = 0) ∨ (MemAvail.norm c.structs f MemAvail.normFuel (.var a) = some (base, d) ∧ d + n < 2 ^ 256)) := by
  obtain ⟨-, a, hsc, hrel, hk⟩ := dropOf_spec hd
  have ha : .var a ∈ s.inst.args := by
    rcases hk with ⟨bits, hi⟩ | ⟨-, v, ty, hi | hi, -⟩ <;> rw [hi] <;> simp [HInst.args, HInst.skel, Inst.args]
  have ha_ops : .var a ∈ s.inst.ops := by
    rcases hk with ⟨bits, hi⟩ | ⟨-, v, ty, hi | hi, -⟩ <;> rw [hi] <;> simp [HInst.ops, Inst.args]
  obtain ⟨val, hval, hfit⟩ := hok (.var a) ha
  have hval' : env[a]? = some val := hval
  obtain ⟨ty, hty, hv⟩ : ∃ ty, f.decls.lookup a = some ty ∧ (Ty.value ty || Ty.isObjRef ty) = true := by
    simp only [AdceH.opTy, Option.any_eq_true] at hsc
    exact hsc
  have hsc' : val.isScalar = true := by
    have hfi := hfit a ty rfl (decl_of_lookup hty)
    cases val <;> cases ty <;> simp_all [Ty.value, Ty.isObjRef, Val.fitsIn, Val.isScalar, Ty.fieldTys]
  -- the cells the statement writes, where its range resolves
  obtain ⟨cs, hcs, hrun⟩ : ∃ cs : List H.MByte, cs.length = n ∧ H.stepInst c I env σ s.inst =
      match σ.range val n with
      | some r => .ok [] (σ.write r cs)
      | none => .ub := by
    rcases hk with ⟨bits, hi⟩ | ⟨rfl, v, ty', hi | hi, hvv, hvt⟩
    · have e1 : H.evalOp env (.imm bits n) = some (.int bits n) := rfl
      have s2 : (H.Val.int bits n).isScalar = true := rfl
      have w1 : σ.word (.int bits n) = n := rfl
      refine ⟨_, zeros_length n, ?_⟩
      rw [hi]
      cases hr : σ.range val n <;> (simp [H.stepInst, hval, hsc', e1, s2, w1, hr]; try rfl)
    · obtain ⟨y, t, hy, ht, htv, hf⟩ := AdceH.valOp_eval hvv (hok v (by rw [hi]; simp [HInst.args, HInst.skel, Inst.args]))
      rw [hvt] at ht
      cases ht
      refine ⟨y.cells, H.cells_length y (Val.isScalar_of_fits hf), ?_⟩
      rw [hi]
      cases hr : σ.range val 32 <;> simp [H.stepInst, hval, hsc', hy, htv, hf, hr]
    · obtain ⟨y, t, hy, ht, htv, hf⟩ := AdceH.valOp_eval hvv (hok v (by rw [hi]; simp [HInst.args, HInst.skel, Inst.args]))
      rw [hvt] at ht
      cases ht
      have hht : Ty.hType c.structs sizeFuel ty' = true := hType_of_value htv
      have hfitIn : y.fitsIn c.structs ty' = true := by rw [Val.fitsIn_eq_fits_of_value (structs := c.structs) htv]; exact hf
      have h32 : H.sizeOf c.structs sizeFuel ty' = some 32 := MemAvail.sizeOf_value htv
      refine ⟨y.cells, H.cells_length y (Val.isScalar_of_fits hf), ?_⟩
      rw [hi]
      cases hr : σ.range val 32 <;> simp [H.stepInst, hval, hsc', hy, hht, hfitIn, h32, hr]
  cases hr : σ.range val n with
  | none => exact .inl (.ub (by rw [hrun, hr]))
  | some r =>
    have hst : HStep c I env σ s (.ok [] (σ.write r cs)) := .ok (by rw [hrun, hr])
    by_cases hn : n = 0
    · subst hn
      simp only [State.range, ite_true, Option.some.injEq] at hr
      subst hr
      exact .inr (.inl ⟨rfl, hst⟩)
    · cases val
      case ptr b o =>
        obtain ⟨rfl, hlt⟩ : r = .at b o ∧ o + n < 2 ^ 256 := by
          rcases range_ptr' hr with ⟨h0, -⟩ | h
          · exact absurd h0 hn
          · exact h
        exact .inr (.inr ⟨a, b, o, cs, hn, hst, hcs, hlt, hval', ha_ops, hrel⟩)
      all_goals simp [State.range, hn] at hr

/-- A removed statement in the input's run, from the windows `W`: `ub`, or a state where its window is open too. -/
theorem wins_drop {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {bb : HBlock} {b_id k : Nat} {s : HStmt}
    (hbb : f.block? b_id = some bb) (hr : (f.dom.reach.find? b_id).isSome = true) (hs : bb.body[k]? = some s)
    {base d n : Nat} {W : List Win} {env : HEnv} {σs σo : H.State}
    (hd : dropOf c.structs f f.decls s = some (base, d, n)) (hK : PointFacts c f b_id k env σs)
    (hok : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) (hW : WinsInv W env σs σo) :
    HStep c I env σs s (.halt .ub) ∨ ∃ σs', HStep c I env σs s (.ok [] σs') ∧ WinsInv (openWin base d n W) env σs' σo := by
  rcases drop_run (I := I) (σ := σs) hd hok with hub | ⟨rfl, hst⟩ | ⟨a, b, o, cs, hn, hst, hcs, hlt, ha, ha_ops, hrel⟩
  · exact .inl hub
  · exact .inr ⟨σs, hst, by simpa [openWin] using hW⟩
  · refine .inr ⟨_, hst, ?_⟩
    simp only [openWin, hn, ite_false]
    rcases hrel with ⟨rfl, rfl⟩ | ⟨hnorm, hdlt⟩
    · have hT : TrackInv b o [(base, 0)] env := by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [Nat.add_zero, Nat.mod_eq_of_lt (show o < 2 ^ 256 by omega)]
        exact ha
      refine (hW.write_left b o cs).mono fun x i hp => ?_
      rcases hp with ⟨w, hw, hp⟩ | ⟨hx, h1, h2⟩
      · exact ⟨w, List.mem_cons_of_mem _ hw, hp⟩
      · refine ⟨_, List.mem_cons_self .., b, o, by omega, hT, hx, h1, by omega,
          ⟨(0, 0 + n), List.mem_singleton_self _, Nat.zero_le _, ?_⟩⟩
        rw [hcs] at h2
        omega
    · have hadom : DomAt f.skel f.dom b_id k a := ops_dom hP hbb hr hs (.var a) ha_ops a rfl
      obtain ⟨blk', _, _, hrr, hae, _, _⟩ :=
        LsAvail.norm_sound hP hbb hr hK.dp hK.pi hK.ri MemAvail.normFuel a base d hnorm hadom
      rw [ha, Option.some.injEq, H.Val.ptr.injEq] at hae
      obtain ⟨rfl, ho_eq⟩ := hae
      have ho_d : o = d := by rw [ho_eq, Nat.mod_eq_of_lt (by omega)]
      subst ho_d
      have hT : TrackInv b 0 [(base, 0)] env := by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact hrr
      refine (hW.write_left b o cs).mono fun x i hp => ?_
      rcases hp with ⟨w, hw, hp⟩ | ⟨hx, h1, h2⟩
      · exact ⟨w, List.mem_cons_of_mem _ hw, hp⟩
      · refine ⟨_, List.mem_cons_self .., b, 0, by omega, hT, hx, Nat.zero_le _, by omega,
          ⟨(o, o + n), List.mem_singleton_self _, ?_, ?_⟩⟩
        · omega
        · rw [hcs] at h2
          omega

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
    (hs : blk.body[k]? = some s) (hK : PointFacts c f b k e st) {W : List Win} (hw : winInst c.structs f W s.inst = true) :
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

/-- The input runs the statements `inp` of its block from the place `k` as the output runs `out`, from the windows `W`: it halts
    `ub` or `exhausted`, or halts as the output, or goes on as it with the windows `go` gives open. -/
theorem body_cov {f : HFunc} (hP : hPre f = true) (hC : CallValid C) {b : Nat} {bb : HBlock} (hbb : f.block? b = some bb)
    (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (inp : List HStmt) (W : List Win) (out : List HStmt) {Wₑ : List Win}, go c.structs f f.decls W inp out = some Wₑ →
    ∀ {k : Nat}, bb.body.drop k = inp → ∀ {env : (HLang c I).Env} {σs σo : (HLang c I).St} {bo : (HLang c I).BO},
    PointFacts c f b k env σs → WinsInv W env σs σo → ExecBodyO (HLang c I) C env out σo bo →
    (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBodyO (HLang c I) C env inp σs (.halt x)) ∨
    (∃ x, bo = .halt x ∧ ExecBodyO (HLang c I) C env inp σs (.halt x)) ∨
    ∃ env' σo' σs', bo = .cont env' σo' ∧ ExecBodyO (HLang c I) C env inp σs (.cont env' σs') ∧ WinsInv Wₑ env' σs' σo'
  | [], W, out, Wₑ, hg, k, hk, env, σs, σo, bo, hK, hW, h => by
    simp only [go] at hg
    split at hg
    · rename_i hout
      cases hg
      rw [List.isEmpty_iff] at hout
      subst hout
      cases h
      exact .inr (.inr ⟨env, σo, σs, rfl, .nil, hW⟩)
    · cases hg
  | s :: ss, W, out, Wₑ, hg, k, hk, env, σs, σo, bo, hK, hW, h => by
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
      split at hg
      · rename_i hok
        by_cases hE : W = []
        · subst hE
          have hσ : σs = σo := winsInv_nil.mp hW
          subst hσ
          have hnil : winAfter c.structs [] s = [] := rfl
          rw [hnil] at hg
          cases h with
          | step hst hbv hrest =>
            rcases body_cov hP hC hbb hr ss [] ts hg hk' (facts_step hP hbb hr hs hK hst hbv) (winsInv_nil.mpr rfl) hrest
              with ⟨x, hx, h'⟩ | ⟨x, rfl, h'⟩ | ⟨env', σo', σs', rfl, h', hW'⟩
            · exact .inl ⟨x, hx, .step hst hbv h'⟩
            · exact .inr (.inl ⟨x, rfl, .step hst hbv h'⟩)
            · exact .inr (.inr ⟨env', σo', σs', rfl, .step hst hbv h', hW'⟩)
          | halt hst => exact .inr (.inl ⟨_, rfl, .halt hst⟩)
          | call hcs ha hc hbv hrest =>
            rcases body_cov hP hC hbb hr ss [] ts hg hk' (facts_call hC hP hbb hr hs hK (hSyn_call.mp hcs) ha hc hbv)
              (winsInv_nil.mpr rfl) hrest with ⟨x, hx, h'⟩ | ⟨x, rfl, h'⟩ | ⟨env', σo', σs', rfl, h', hW'⟩
            · exact .inl ⟨x, hx, .call hcs ha hc hbv h'⟩
            · exact .inr (.inl ⟨x, rfl, .call hcs ha hc hbv h'⟩)
            · exact .inr (.inr ⟨env', σo', σs', rfl, .call hcs ha hc hbv h', hW'⟩)
          | callHalt hcs ha hc => exact .inr (.inl ⟨_, rfl, .callHalt hcs ha hc⟩)
        · have hwin : winInst c.structs f W s.inst = true := by
            simpa [List.isEmpty_iff, hE] using hok
          have hnc : ∀ {g as}, hSyn.call? s = some (g, as) → False := fun hcs => by
            rw [hSyn_call.mp hcs] at hwin
            simp [winInst] at hwin
          cases h with
          | step hst' hbv hrest =>
            rcases wins_next hwin hW (mcopy_blocks hP hbb hr hs hK hwin) hst' with
              ⟨x, hx, -⟩ | ⟨vs, σo', σs', hR, hsrc, hW'⟩
            · cases hx
            · cases hR
              rcases body_cov hP hC hbb hr ss _ ts hg hk' (facts_step hP hbb hr hs hK hsrc hbv) (hW' _ hbv) hrest with
                ⟨x, hx, h'⟩ | ⟨x, rfl, h'⟩ | ⟨env', σo'', σs'', rfl, h', hW''⟩
              · exact .inl ⟨x, hx, .step hsrc hbv h'⟩
              · exact .inr (.inl ⟨x, rfl, .step hsrc hbv h'⟩)
              · exact .inr (.inr ⟨env', σo'', σs'', rfl, .step hsrc hbv h', hW''⟩)
          | halt hst' =>
            rcases wins_next hwin hW (mcopy_blocks hP hbb hr hs hK hwin) hst' with
              ⟨x, hx, hsrc⟩ | ⟨vs, σo', σs', hR, -, -⟩
            · cases hx
              exact .inr (.inl ⟨_, rfl, .halt hsrc⟩)
            · cases hR
          | call hcs => exact (hnc hcs).elim
          | callHalt hcs => exact (hnc hcs).elim
      · cases hg
    · split at hg
      · rename_i a d n hd
        have hbv : H.bindVals c.structs env s.dsts [] = some env := by
          simp [(dropOf_spec hd).1, H.bindVals]
        rcases wins_drop (I := I) hP hbb hr hs hd hK (stmt_uses hP hbb hr hs hK.pi) hW with hub | ⟨σs', hst, hW'⟩
        · exact .inl ⟨.ub, .inl rfl, .halt hub⟩
        · rcases body_cov hP hC hbb hr ss _ out hg hk' (facts_step hP hbb hr hs hK hst hbv) hW' h with
            ⟨x, hx, h'⟩ | ⟨x, rfl, h'⟩ | ⟨env', σo', σs'', rfl, h', hW''⟩
          · exact .inl ⟨x, hx, .step hst hbv h'⟩
          · exact .inr (.inl ⟨x, rfl, .step hst hbv h'⟩)
          · exact .inr (.inr ⟨env', σo', σs'', rfl, .step hst hbv h', hW''⟩)
      · cases hg

end body

/-! ## The terminators -/

/-- A `jump`, a `br`, a `br_table` or an exit that reads no memory does the same in two states equal but in some cells: it reads
    the state only through `State.word` and the accounts (`H.stepTerm`). -/
theorem stepTerm_agree {P : Nat → Nat → Prop} {σs σo : H.State} (hA : Agree P σs σo) (I : ExecutionEnv) (env : HEnv)
    {t : HTerm} (ht : (quietExit t || jumps t) = true) : H.stepTerm I env σs t = H.stepTerm I env σo t := by
  have hw : σs.word = σo.word := funext hA.word
  have hwo : σs.world = σo.world := hA.world
  cases t with
  | base t =>
    cases t with
    | evmReturn a l =>
      cases l with
      | imm bits v =>
        cases v with
        | zero =>
          simp only [H.stepTerm]
          cases H.evalOp env a with
          | none => rfl
          | some x => simp [H.evalOp, H.Val.word, State.word, State.range, State.readBytes, State.cells, hwo]
        | succ v => simp [quietExit, jumps] at ht
      | var _ => simp [quietExit, jumps] at ht
    | evmRevert a l =>
      cases l with
      | imm bits v =>
        cases v with
        | zero =>
          simp only [H.stepTerm]
          cases H.evalOp env a with
          | none => rfl
          | some x => simp [H.evalOp, H.Val.word, State.word, State.range, State.readBytes, State.cells]
        | succ v => simp [quietExit, jumps] at ht
      | var _ => simp [quietExit, jumps] at ht
    | ret _ => simp [quietExit, jumps] at ht
    | evmSelfDestruct _ => simp [quietExit, jumps] at ht
    | jump d => rfl
    | evmStop => simp [H.stepTerm, hwo]
    | evmInvalid => rfl
    | unreachable => rfl
    | br c nz z => simp [H.stepTerm, hw]
    | brTable s d cs => simp [H.stepTerm, hw]
  | returnCode o l => simp [H.stepTerm, hw, hwo]
  | revertWord s w => simp [H.stepTerm, hw]
  | returnWord w => simp [H.stepTerm, hw, hwo]
  | revertBareWord w => simp [H.stepTerm, hw]

/-- A terminator that may go to a block is a `jump`, a `br` or a `br_table`. -/
theorem jumps_of_succ {t : HTerm} {d : Nat} (h : d ∈ t.succs) : jumps t = true := by
  cases t
  case base t =>
    cases t
    case jump | br | brTable => rfl
    all_goals simp [HTerm.succs, Term.succs] at h
  all_goals simp [HTerm.succs] at h

/-- A terminator that jumps is no quiet exit. -/
theorem quiet_of_jumps {t : HTerm} (h : jumps t = true) : quietExit t = false := by
  cases t
  case base t =>
    cases t
    case jump | br | brTable => rfl
    all_goals simp [jumps] at h
  all_goals simp [jumps] at h

/-- A terminator that returns is a `ret`. -/
theorem ret_quiet {I : ExecutionEnv} {env : HEnv} {σ : H.State} {t : HTerm} {vs : List H.Val}
    (h : H.stepTerm I env σ t = .ret vs) : (quietExit t || jumps t) = false := by
  cases t
  case base t =>
    cases t
    case ret => rfl
    all_goals
      simp only [H.stepTerm] at h
      repeat' split at h
      all_goals cases h
  all_goals
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h

/-- Entering block `id` from `prev` at the environment `env`, the windows its claims `M` name are open. -/
def EdgeInv (c : H.Ctx) (I : ExecutionEnv) (f : HFunc) (M : Steps.NatMap (List Win)) (env : HEnv) (prev : Option Nat)
    (id : Nat) (σs σo : H.State) : Prop :=
  ∀ blk env₁, f.block? id = some blk → (HLang c I).enter env prev blk = some env₁ → WinsInv (claimAt M id) env₁ σs σo

/-- The windows `W` open at the end of a block whose terminator goes to block `d`, which `edgeOk` takes: entering `d`, its
    claims are open. -/
theorem wins_edge {c : H.Ctx} {I : ExecutionEnv} {M : Steps.NatMap (List Win)} {f : HFunc} {W : List Win} {d p : Nat}
    {env : HEnv} {σs σo : H.State} (h : edgeOk M f.blockMap W d = true) (hW : WinsInv W env σs σo) :
    EdgeInv c I f M env (some p) d σs σo := by
  intro blk env₁ hb he
  rw [← enter_eq] at he
  simp only [H.enter, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨vals, -, hbv⟩ := he
  have hkeep : ∀ x, x ∉ blk.phis.map (·.dst) → env₁[x]? = env[x]? := fun x hx =>
    (bindVals_get hbv).1 x (by simpa [List.map_map] using hx)
  simp only [edgeOk, HFunc.blockMap_find?, hb, Option.all_some, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  refine hW.mono fun x i ⟨w₀, hw₀, b, o, ho, hT, hx, hoi, hi, hj⟩ => ?_
  obtain ⟨c', hc', hs, hps⟩ := h _ (List.mem_map.mpr ⟨w₀, hw₀, rfl⟩)
  refine ⟨c', hc', b, o, ho, fun q hq => ?_, hx, hoi, hi, pendSub_spec hps hj⟩
  obtain ⟨hq1, hq2⟩ : q ∈ w₀.1 ∧ q.1 ∉ blk.phis.map (·.dst) := by simpa using (List.all_eq_true.mp hs) q hq
  rw [hkeep q.1 hq2]
  exact hT q hq1

/-! ## The function -/

/-- What `covWith` checks, with the claims indexed by block id `M`. -/
structure Spec (structs : List (String × List Ty)) (f f' : HFunc) (M : Steps.NatMap (List Win)) : Prop where
  pre : hPre f = true
  params : f'.params = f.params
  blocks : List.Forall₂ (fun ob bb : HBlock => ob.id = bb.id ∧ ob.phis = bb.phis ∧ ob.term = bb.term ∧
    ∃ W, go structs f f.decls (claimAt M bb.id) bb.body ob.body = some W ∧ termOk M f.blockMap W bb.term = true)
    f'.blocks f.blocks

/-- `covOk` is `covWith` of some claims: none, or those `claims` finds. -/
theorem covOk_covWith {structs : List (String × List Ty)} {f f' : HFunc} (h : covOk structs f f' = true) :
    ∃ R, covWith structs f f' R = true := by
  unfold covOk at h
  rw [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨hs, hb | hb⟩
  · exact ⟨[], by unfold covWith; rw [Bool.and_eq_true]; exact ⟨hs, hb⟩⟩
  · exact ⟨_, by unfold covWith; rw [Bool.and_eq_true]; exact ⟨hs, hb⟩⟩

/-- What `covWith` checks of the claims `R`, as a `Spec` over their map. -/
theorem covWith_spec {structs : List (String × List Ty)} {f f' : HFunc} {R : Claims} (h : covWith structs f f' R = true) :
    Spec structs f f' (Steps.NatMap.ofList R) := by
  simp only [covWith, blocksOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hP, -⟩, hpar⟩, -⟩, hlen, hall⟩ := h
  refine ⟨hP, hpar, List.forall₂_iff_zip.mpr ⟨hlen, fun hm => ?_⟩⟩
  · have := hall _ hm
    simp only at this
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    refine ⟨h1, h2, h3, ?_⟩
    split at h4
    · exact ⟨_, ‹_›, h4⟩
    · cases h4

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

theorem oneBlock_cov {f f' : HFunc} {M : Steps.NatMap (List Win)} (hS : Spec c.structs f f' M) (hC : CallValid C)
    {env : HEnv} {prev : Option Nat} {id : Nat} {σs σo : H.State} {n : Next (HLang c I)}
    (hbi : BlockInv f c.structs env prev id) (hF : BlkFacts c f env σs prev) (hE : EdgeInv c I f M env prev id σs σo)
    (h : OneBlock (HLang c I) C f' (env, prev, id, σo) n) :
    (∃ x, (x = .ub ∨ x = .exhausted) ∧ OneBlock (HLang c I) C f (env, prev, id, σs) (.done (.halt x))) ∨
    (∃ o, n = .done o ∧ OneBlock (HLang c I) C f (env, prev, id, σs) (.done o)) ∨
    ∃ env' d σo' σs', n = .next (env', some id, d, σo') ∧
      OneBlock (HLang c I) C f (env, prev, id, σs) (.next (env', some id, d, σs')) ∧
        EdgeInv c I f M env' (some id) d σs' σo' := by
  have key : ∀ {ob : HBlock} {env₁ : HEnv} {bo : (HLang c I).BO}, hSyn.block? f' id = some ob →
      (HLang c I).enter env prev ob = some env₁ → ExecBodyO (HLang c I) C env₁ (hSyn.body ob) σo bo →
      ∃ bb W, hSyn.block? f id = some bb ∧ (HLang c I).enter env prev bb = some env₁ ∧ hSyn.term ob = hSyn.term bb ∧
        termOk M f.blockMap W bb.term = true ∧
        ((∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBodyO (HLang c I) C env₁ (hSyn.body bb) σs (.halt x)) ∨
          (∃ x, bo = .halt x ∧ ExecBodyO (HLang c I) C env₁ (hSyn.body bb) σs (.halt x)) ∨
          ∃ env₂ σo₂ σs₂, bo = .cont env₂ σo₂ ∧ ExecBodyO (HLang c I) C env₁ (hSyn.body bb) σs (.cont env₂ σs₂) ∧
            WinsInv W env₂ σs₂ σo₂) := by
    intro ob env₁ bo hob he hbody
    obtain ⟨bb, hbb, -, hphis, hterm, W, hgo, hto⟩ := find_cov hS.blocks (fun h => h.1) hob
    have hid : bb.id = id := by simpa using List.find?_some hbb
    rw [hid] at hgo
    have he' : (HLang c I).enter env prev bb = some env₁ := by
      have : (HLang c I).enter env prev bb = (HLang c I).enter env prev ob := by
        simp only [Lang.enter, hSyn, hphis]
      rw [this]
      exact he
    exact ⟨bb, W, hbb, he', hterm, hto, body_cov hS.pre hC hbb hbi.reach bb.body _ ob.body hgo (k := 0) (by simp)
      (pointFacts_zero hS.pre hbb hbi hF he') (hE bb env₁ hbb he') hbody⟩
  -- the terminator, from the windows open at the end of the body
  have hterm : ∀ {W : List Win} {t : HTerm} {env₂ : HEnv} {σs₂ σo₂ : H.State}, termOk M f.blockMap W t = true →
      WinsInv W env₂ σs₂ σo₂ → (H.stepTerm I env₂ σs₂ t = H.stepTerm I env₂ σo₂ t ∧ (quietExit t || jumps t) = true) ∨
        σs₂ = σo₂ := by
    intro W t env₂ σs₂ σo₂ ht hW
    cases hq : (quietExit t || jumps t)
    · right
      simp only [termOk, Bool.or_eq_true] at ht
      simp only [Bool.or_eq_false_iff] at hq
      rcases ht with ht | ht
      · rw [hq.1] at ht; cases ht
      · simp only [hq.2, Bool.false_eq_true, ite_false, List.isEmpty_iff] at ht
        subst ht
        exact winsInv_nil.mp hW
    · exact .inl ⟨stepTerm_agree hW I env₂ hq, rfl⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨bb, W, hbb, he', hto', hto, hr⟩ := key hb he hbody
    rcases hr with ⟨x, hx, h'⟩ | ⟨x, hx, -⟩ | ⟨env₂, σo₂, σs₂, hbo, h', hW⟩
    · exact .inl ⟨x, hx, .bodyHalt hbb he' h'⟩
    · cases hx
    · cases hbo
      obtain ⟨hg, rfl⟩ := hTRes_goto ht
      rw [hto'] at hg
      have hg₀ : H.stepTerm I _ _ bb.term = .goto _ := hg
      have hj : jumps bb.term = true := jumps_of_succ (DefinedH.stepTerm_goto hg₀)
      have hg' := (stepTerm_agree hW I _ (by simp [hj])).trans hg₀
      simp only [termOk, quiet_of_jumps hj, hj, ite_true, Bool.false_or, List.all_eq_true] at hto
      have hed := hto _ (DefinedH.stepTerm_goto hg')
      refine .inr (.inr ⟨_, _, _, σs₂, rfl, .goto hbb he' h' ?_, wins_edge hed hW⟩)
      show hTRes σs₂ (H.stepTerm I _ σs₂ bb.term) = some (.goto _ σs₂)
      rw [hg']
      rfl
  | ret hb he hbody ht =>
    obtain ⟨bb, W, hbb, he', hto', hto, hr⟩ := key hb he hbody
    rcases hr with ⟨x, hx, h'⟩ | ⟨x, hx, -⟩ | ⟨env₂, σo₂, σs₂, hbo, h', hW⟩
    · exact .inl ⟨x, hx, .bodyHalt hbb he' h'⟩
    · cases hx
    · cases hbo
      obtain ⟨hg, rfl⟩ := hTRes_ret ht
      rw [hto'] at hg
      have hg₀ : H.stepTerm I _ _ bb.term = .ret _ := hg
      rcases hterm hto hW with ⟨-, hq⟩ | rfl
      · rw [ret_quiet hg₀] at hq
        cases hq
      · refine .inr (.inl ⟨_, rfl, .ret hbb he' h' ?_⟩)
        show hTRes σs₂ (H.stepTerm I _ σs₂ bb.term) = some _
        rw [hg₀]
        rfl
  | halt hb he hbody ht =>
    obtain ⟨bb, W, hbb, he', hto', hto, hr⟩ := key hb he hbody
    rcases hr with ⟨x, hx, h'⟩ | ⟨x, hx, -⟩ | ⟨env₂, σo₂, σs₂, hbo, h', hW⟩
    · exact .inl ⟨x, hx, .bodyHalt hbb he' h'⟩
    · cases hx
    · cases hbo
      have hg := hTRes_halt ht
      rw [hto'] at hg
      have hg₀ : H.stepTerm I _ _ bb.term = .halt _ := hg
      refine .inr (.inl ⟨_, rfl, .halt hbb he' h' ?_⟩)
      show hTRes σs₂ (H.stepTerm I _ σs₂ bb.term) = some _
      rcases hterm hto hW with ⟨he₂, -⟩ | rfl
      · rw [he₂, hg₀]
        rfl
      · rw [hg₀]
        rfl
  | bodyHalt hb he hbody =>
    obtain ⟨bb, W, hbb, he', -, -, hr⟩ := key hb he hbody
    rcases hr with ⟨x, hx, h'⟩ | ⟨x, hx, h'⟩ | ⟨env₂, σo₂, σs₂, hbo, -, -⟩
    · exact .inl ⟨x, hx, .bodyHalt hbb he' h'⟩
    · cases hx
      exact .inr (.inl ⟨_, rfl, .bodyHalt hbb he' h'⟩)
    · cases hbo

theorem execBlocks_cov {f f' : HFunc} {M : Steps.NatMap (List Win)} (hS : Spec c.structs f f' M) (hC : CallValid C)
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f' s o) :
    ∀ σs, BlockInv f c.structs s.1 s.2.1 s.2.2.1 → BlkFacts c f s.1 σs s.2.1 →
      EdgeInv c I f M s.1 s.2.1 s.2.2.1 σs s.2.2.2 →
      (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBlocksO (HLang c I) C f (s.1, s.2.1, s.2.2.1, σs) (.halt x)) ∨
        ExecBlocksO (HLang c I) C f (s.1, s.2.1, s.2.2.1, σs) o := by
  induction h with
  | next h₁ _ ih =>
    rename_i s₀ t o₀ _
    obtain ⟨env, prev, id, σo⟩ := s₀
    intro σs hbi hF hE
    rcases oneBlock_cov hS hC hbi hF hE h₁ with ⟨x, hx, h₁'⟩ | ⟨o', ho', -⟩ | ⟨env', d, σo', σs', ht, h₁', hE'⟩
    · exact .inl ⟨x, hx, .done h₁'⟩
    · cases ho'
    · cases ht
      rcases ih σs' (oneBlock_inv (s := (env, prev, id, σs)) (t := (env', some id, d, σs')) hS.pre hbi h₁')
        (oneBlock_facts (s := (env, prev, id, σs)) (t := (env', some id, d, σs')) hC hS.pre hbi hF h₁') hE' with
        ⟨x, hx, h₂⟩ | h₂
      · exact .inl ⟨x, hx, .next h₁' h₂⟩
      · exact .inr (.next h₁' h₂)
  | done h₁ =>
    rename_i s₀ o₀
    obtain ⟨env, prev, id, σo⟩ := s₀
    intro σs hbi hF hE
    rcases oneBlock_cov hS hC hbi hF hE h₁ with ⟨x, hx, h₁'⟩ | ⟨o', ho', h₁'⟩ | ⟨env', d, σo', σs', ht, -, -⟩
    · exact .inl ⟨x, hx, .done h₁'⟩
    · cases ho'
      exact .inr (.done h₁')
    · cases ht

end func

/-- An accepted pair is a refinement at `Rel.eqSubV`: from the same valid arguments and state, under calls that keep pointers
    valid, the input's run halts `ub` or `exhausted`, or is the output's. -/
theorem covSim {c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc} (h : covOk c.structs f f' = true) : FuncSimV c I f' f := by
  obtain ⟨R, hR⟩ := covOk_covWith h
  have hS := covWith_spec hR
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
  have hE : EdgeInv c I f (Steps.NatMap.ofList R) env none (hSyn.bid e₀) st st := fun _ env₁ _ _ =>
    winsInv_same _ env₁ st
  rcases execBlocks_cov hS hC hr st (entry_inv hS.pre he₀ hp₂) hF hE with ⟨x, hx, hb⟩ | hb
  · exact ⟨.halt x, ⟨e₀, env, he₀, hp₂, hb⟩, .inl ⟨x, rfl, hx⟩⟩
  · exact ⟨og, ⟨e₀, env, he₀, hp₂, hb⟩, hog⟩

end Fe.Sonatina.Stage3.Place.LsCover
