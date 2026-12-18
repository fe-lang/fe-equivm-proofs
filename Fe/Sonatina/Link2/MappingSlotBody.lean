import Fe.Sonatina.Link2.MappingSlotHelpers2

/-! # Checked `mapping_slot<K>` (U + N bodies & soundness)

Verifies `std::evm::layout::mapping_slot<K>` for any 32-byte `StorageKey` (`u256`, `Address`, `Wei`,
`u8`..`u128`, `i8`..`i256`, `bool`) end-to-end against both its unoptimized Sonatina H body and its
`fe-spec` N body, with static heap allocation budget `64` bytes (`align32 64 = 64`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HBlock HFunc HModule HInst HTerm HEnv HSection ExecBody ExecBlocks ExecFunc
  BOut FOut stepTerm stepInst bindVals evalOp MByte align32 heapBudget)

/-! ## Section 1: State-relation & stepping helpers -/

private theorem bindVals_two_insert {structs : List (String × List Fe.Sonatina.Ty)}
    {env env' : HEnv} {d0 d1 : Nat} {t0 t1 : Fe.Sonatina.Ty} {v0 v1 : Fe.Sonatina.H.Val}
    (h : bindVals structs env [(d0, t0), (d1, t1)] [v0, v1] = some env') :
    env' = (env.insert d0 v0).insert d1 v1 := by
  simp only [bindVals] at h
  split at h
  · cases h; rfl
  · cases h

private theorem frame_work_succ (fr : Frame) (w : List Item) :
    { fr with work := w }.succ = fr.succ := rfl

private theorem frame_setVal_work_succ (fr : Frame) (w : List Item) (v : ValueId) (val : Value) :
    ({ fr with work := w }.setVal v val).succ = (fr.setVal v val).succ := rfl

private theorem setVal_roots_localSlot {fr : Frame} {rt : Fe.IR.RootInfo} {name : Option String}
    {c : Nat} {v : ValueId} {val : Value}
    (hb : fr.body.roots = #[rt]) (hk : rt.kind = .localSlot name)
    (hr : fr.roots = #[some (.cell c [])]) :
    (fr.setVal v val).roots = #[some (.cell c [])] := by
  simp [Frame.setVal, hb, hr, hk]

private theorem setVal_succ_roots_localSlot {fr : Frame} {rt : Fe.IR.RootInfo} {name : Option String}
    {c : Nat} {v : ValueId} {val : Value}
    (hb : fr.body.roots = #[rt]) (hk : rt.kind = .localSlot name)
    (hr : fr.roots = #[some (.cell c [])]) :
    ((fr.setVal v val).succ).roots = #[some (.cell c [])] := by
  simp [Frame.succ, Frame.setVal, hb, hr, hk]

private theorem fr_stepVal_meta {fr fr' : Frame} {b : Body} {rt : Fe.IR.RootInfo} {name : Option String}
    {c k k' : Nat} {v : ValueId} {val : Value}
    (heq : fr' = (fr.setVal v val).succ) (hk : k + 1 = k')
    (hb : fr.body = b) (hblk : fr.block = 0) (hst : fr.stmt = k)
    (hsz : fr.env.size = b.values.size) (hr : fr.roots = #[some (.cell c [])])
    (hp : fr.pending = none)
    (hbr : b.roots = #[rt]) (hkn : rt.kind = .localSlot name) :
    fr'.body = b ∧ fr'.block = 0 ∧ fr'.stmt = k' ∧ fr'.work = [] ∧
    fr'.env.size = b.values.size ∧ fr'.roots = #[some (.cell c [])] ∧
    fr'.pending = none ∧ fr'.sessions = fr.sessions := by
  subst heq; subst hk
  exact ⟨hb, hblk, by simp [Frame.succ, hst], rfl, by simp [Frame.succ, Frame.setVal, hsz],
    setVal_succ_roots_localSlot (by rw [hb]; exact hbr) hkn hr, hp, rfl⟩

private theorem fr_stepSucc_meta {fr fr' : Frame} {b : Body} {c k k' : Nat}
    (heq : fr' = fr.succ) (hk : k + 1 = k')
    (hb : fr.body = b) (hblk : fr.block = 0) (hst : fr.stmt = k)
    (hsz : fr.env.size = b.values.size) (hr : fr.roots = #[some (.cell c [])])
    (hp : fr.pending = none) :
    fr'.body = b ∧ fr'.block = 0 ∧ fr'.stmt = k' ∧ fr'.work = [] ∧
    fr'.env.size = b.values.size ∧ fr'.roots = #[some (.cell c [])] ∧
    fr'.pending = none ∧ fr'.sessions = fr.sessions := by
  subst heq; subst hk
  exact ⟨hb, hblk, by simp [Frame.succ, hst], rfl, hsz, hr, hp, rfl⟩

private theorem fr_env_self {fr fr' : Frame} {v : ValueId} {val : Value}
    (heq : fr' = (fr.setVal v val).succ) (hlt : v < fr.env.size) :
    fr'.env[v]? = some (some val) := by
  subst heq; exact setVal_env_self hlt

private theorem fr_env_ne {fr fr' : Frame} {u v : ValueId} {val x : Value}
    (heq : fr' = (fr.setVal v val).succ) (hne : u ≠ v) (h : fr.env[u]? = some (some x)) :
    fr'.env[u]? = some (some x) := by
  subst heq; rw [succ_env, setVal_env_ne hne]; exact h

private theorem fr_env_succ {fr fr' : Frame} {u : ValueId} {x : Value}
    (heq : fr' = fr.succ) (h : fr.env[u]? = some (some x)) :
    fr'.env[u]? = some (some x) := by
  subst heq; exact h

private theorem valRel_cellsSome {G : W} {s s' : InterpState}
    (hkeep : ∀ (c : Nat) (v : Value), s.cells[c]? = some (some v) → s'.cells[c]? = some (some v))
    (c : Class) (x : Value) (h : Option Fe.Sonatina.H.Val) (hr : ValRel G s c x h) :
    ValRel G s' c x h := by
  refine Class.rec
    (motive_1 := fun c => ∀ (x : Value) (h : Option Fe.Sonatina.H.Val), ValRel G s c x h → ValRel G s' c x h)
    (motive_2 := fun cs => ∀ (xs : List Value) (hs : List Fe.Sonatina.H.Val), FieldsRel G s cs xs hs →
      FieldsRel G s' cs xs hs)
    (motive_3 := fun vs => ∀ (tag : Nat) (xs : List Value) (hs : List Fe.Sonatina.H.Val), VariantsRel G s vs tag xs hs →
      VariantsRel G s' vs tag xs hs)
    ?word ?erased ?erasedCap ?stateRef ?agg ?snap ?str ?zeroRef ?laneRef ?statePtr ?obj ?memWord ?dynString ?enum ?nil ?cons ?vnil ?vcons c x h hr
  case enum =>
    intro vs ih x h hr
    cases h with
    | none => cases x with | ref r => cases r <;> exact hr | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | variant tag xs => cases v with
        | agg hs =>
          obtain ⟨tb, hfs, hhs, hvr⟩ := hr
          exact ⟨tb, hfs, hhs, ih tag xs.toList hfs hvr⟩
        | _ => exact hr
      | _ => cases v <;> exact hr
  case vnil => intro _ _ _ hr; exact hr
  case vcons =>
    intro fs vs ih₁ ih₂ tag xs hs hr
    cases tag with
    | zero => exact ih₁ xs hs hr
    | succ k => exact ih₂ k xs hs hr
  case agg =>
    intro cs ih x h hr
    cases h with
    | none => cases x with | ref r => cases r <;> exact hr | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | agg xs => cases v with | agg hs => exact ih _ _ hr | _ => exact hr
      | _ => cases v <;> exact hr
  case snap =>
    intro c ih x h hr
    cases x with
    | ref r => cases r with
      | cell id path =>
        obtain ⟨hcell, y, v, hy, hv, hr'⟩ := hr
        exact ⟨hcell, y, v, hkeep id y hy, hv, ih _ _ hr'⟩
      | _ => cases h with | none => exact hr | some v => cases v <;> exact hr
    | _ => cases h with | none => exact hr | some v => cases v <;> exact hr
  case obj =>
    intro c _ x h hr
    cases h with
    | none => cases x with | ref r => cases r <;> exact hr | _ => exact hr
    | some v => cases x with
      | ref r => cases r with
        | cell id path => cases v with
          | ptr blk o =>
            obtain ⟨hnf, ⟨y, hy⟩, e, he, hc, hb, hp⟩ := hr
            exact ⟨hnf, ⟨y, hkeep id y hy⟩, e, he, hc, hb, hp⟩
          | _ => exact hr
        | _ => cases v <;> exact hr
      | _ => cases v <;> exact hr
  case nil =>
    intro xs hs hr; cases xs <;> cases hs <;> exact hr
  case cons =>
    intro c cs ihc ihcs xs hs hr
    cases xs <;> cases hs
    case cons.cons => exact ⟨ihc _ _ hr.1, ihcs _ _ hr.2⟩
    all_goals exact hr
  all_goals
    intros
    rename_i x h hr
    cases h with
    | none => cases x with
      | ref r => cases r with | host _ _ l => cases l <;> exact hr | _ => exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r with | host _ _ l => cases l <;> cases v <;> exact hr | _ => cases v <;> exact hr
      | _ => cases v <;> exact hr

private theorem frame_setVal_sessions (fr : Frame) (v : ValueId) (val : Value) :
    (fr.setVal v val).sessions = fr.sessions := rfl

private theorem frame_setVal_borrows (fr : Frame) (v : ValueId) (val : Value) :
    (fr.setVal v val).borrows = fr.borrows := rfl

private theorem array_setIfInBounds_push_last {α : Type} (xs : Array α) (a b : α) :
    (xs.push a).setIfInBounds xs.size b = xs.push b := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.size_push] at hi1 hi2
    by_cases hi : i = xs.size
    · subst hi
      rw [Array.getElem_setIfInBounds (by simp [Array.size_push])]
      simp [Array.getElem_push]
    · have hlt : i < xs.size := by omega
      rw [Array.getElem_setIfInBounds (by simp [Array.size_push]; omega)]
      simp [Array.getElem_push, hlt]; omega

/-- Allocating a fresh temporary `.obj` block (via `obj.alloc`) preserves `StRel` and yields a
    fresh `ObjBlock` at `st.blocks.size` disjoint from every existing object, heap, and written block. -/
theorem StRel.allocTempObj {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {n addr : Nat} {fresh : List UInt8}
    (hrel : StRel G s w st) (ha : Fe.Sonatina.H.AddrOk addr n) (hf : fresh.length = n) :
    let st' := st.allocObj n addr fresh
    let objBlk := st.blocks.size
    StRel G s w st' ∧
    ObjBlock st' objBlk n ∧
    (∀ e ∈ G.objs, e.block ≠ objBlk) ∧
    (∀ e ∈ G.heap, e.block ≠ objBlk) ∧
    (∀ b lo hi, (b, lo, hi) ∈ G.written → b ≠ objBlk) := by
  intro st' objBlk
  have hsz : st.blocks.size ≤ st'.blocks.size := by
    simp [st', Fe.Sonatina.H.State.allocObj]
  have hb : ∀ b, b < st.blocks.size → st'.blocks[b]? = st.blocks[b]? := fun b hlt => by
    simp [st', Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hlt, hlt]
  have hkeep := hrel.keepBlocks (st' := st') rfl rfl hsz hb
  have hblk_new : st'.blocks[objBlk]? = some ⟨n, (fresh.map MByte.unw).toArray, addr, .obj⟩ := by
    simp [st', objBlk, Fe.Sonatina.H.State.allocObj]
  have hobj_lt : ∀ e ∈ G.objs, e.block < st.blocks.size := by
    intro e he
    obtain ⟨_, _, blk, hblk, _⟩ := hrel.objs.block e he
    exact (Array.getElem?_eq_some_iff.mp hblk).1
  have hheap_lt : ∀ e ∈ G.heap, e.block < st.blocks.size := by
    intro e he
    obtain ⟨blk, hblk, _⟩ := hrel.heap.block e he
    exact (Array.getElem?_eq_some_iff.mp hblk).1
  have hobj_new : ObjBlock st' objBlk n := by
    refine ⟨⟨n, (fresh.map MByte.unw).toArray, addr, .obj⟩, hblk_new, rfl, rfl, by simp [hf], ?_⟩
    exact Nat.lt_of_le_of_lt (Nat.le_add_left n addr) ha.2
  exact ⟨hkeep, hobj_new,
    fun e he => Nat.ne_of_lt (hobj_lt e he),
    fun e he => Nat.ne_of_lt (hheap_lt e he),
    fun b lo hi hm => Nat.ne_of_lt (hrel.writtenLt b lo hi hm)⟩

/-- `StRel` is preserved when `s'` preserves all existing cells `< s.cells.size`. -/
theorem StRel.cellsPush {G : W} {s s' : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    (hrel : StRel G s w st)
    (hkeep : ∀ id, id < s.cells.size → s'.cells[id]? = s.cells[id]?) :
    StRel G s' w st :=
  { world := hrel.world
    heap := hrel.heap
    writtenLt := hrel.writtenLt
    objWritten := hrel.objWritten
    req := hrel.req
    sum := hrel.sum
    objs :=
      { inj := hrel.objs.inj
        cellFree := hrel.objs.cellFree
        tyMatch := hrel.objs.tyMatch
        frags := hrel.objs.frags
        block := hrel.objs.block
        cell := fun e he => by
          obtain ⟨x, hx, hrest⟩ := hrel.objs.cell e he
          have hlt : e.cell < s.cells.size := (Array.getElem?_eq_some_iff.mp hx).1
          refine ⟨x, by rw [hkeep e.cell hlt]; exact hx, ?_⟩
          cases x with
          | none => exact hrest
          | some v =>
            obtain ⟨sz, hv, hsz, hwr, hld, hvr⟩ := hrest
            exact ⟨sz, hv, hsz, hwr, hld, ValRel.cells _ (hrel.objs.cellFree e he) hvr⟩ } }

/-- `ValRel` is preserved whenever `s'` preserves every cell `< s.cells.size`. -/
private theorem ValRel.cellsKeepAll {G : W} {s s' : InterpState} {c : Class} {nv : Value}
    {uv : Option Fe.Sonatina.H.Val}
    (hkeep : ∀ id, id < s.cells.size → s'.cells[id]? = s.cells[id]?)
    (hvr : ValRel G s c nv uv) :
    ValRel G s' c nv uv := by
  have hck : CellsKeep s.cells.size s s' G G := by
    refine ⟨?_, fun id hid _ => hkeep id hid, fun e he _ => ⟨e, he, rfl⟩, fun id hid x hx => ⟨x, by rw [hkeep id hid]; exact hx⟩⟩
    by_cases h0 : s.cells.size = 0
    · omega
    · have hlt : s.cells.size - 1 < s.cells.size := by omega
      have h1 : s.cells[s.cells.size - 1]? = some (s.cells[s.cells.size - 1]) := by simp [hlt]
      have h2 := hkeep (s.cells.size - 1) hlt
      rw [h1] at h2
      have h3 := (Array.getElem?_eq_some_iff.mp h2).1
      omega
  exact ValRel.mono (W.le_refl G) hck _ hvr

/-- Builtin `.PtrOffsetBytes` on `#[.ptr addr, .int off]` returns `.ptr ((addr + off) % 2^256)`. -/
private theorem intrinsic_ptrOffsetBytes {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {ps : Array TypeId} {res : TypeId} {tyArgs : Array TypeId}
    {pt0 pt1 : TypeId} {addr off : Nat} {s : InterpState} {w : World}
    (hps : ps = #[pt0, pt1])
    (hs0 : P.types[pt0]?.isSome = true) (hs1 : P.types[pt1]?.isSome = true)
    (hpt0 : isPtrTy P (unwrapViewTy P pt0) = true)
    (hpt1 : isIntTy P (unwrapViewTy P pt1) 256 false = true)
    (hres : isPtrTy P res = true)
    (_haddr : addr < 2 ^ 256) (hoff : off < 2 ^ 256) :
    ((intrinsic P (specHost regionLen creations) (.builtin .PtrOffsetBytes) ps res tyArgs
        #[.ptr addr, .int off]).run s).run.exec I w =
      some (.ok (.ok (.ptr ((addr + off) % 2 ^ 256), s), w)) := by
  subst hps
  have hsc := scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
    (p0 := pt0) (p1 := pt1) (v0 := .ptr addr) (v1 := .int off)
    (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h) hs0 hs1
  have htw0 := toWord_ptr hpt0 (addr := addr)
  have htw1 := toWord_int hpt1 (n := off) (by omega)
  have how : (ofWord P (P.types.size + 1) res ((addr + off) % 2 ^ 256) : InterpM Fe.EVM.Env World Value) =
      pure (.ptr ((addr + off) % 2 ^ 256)) := by
    unfold isPtrTy at hres
    cases hi : P.types[res]? with
    | none => simp [hi] at hres
    | some ti =>
      rw [hi] at hres; dsimp only at hres
      cases hk : ti.kind <;> simp [hk] at hres
      rw [ofWord]; simp [typeInfo, hi, hk, Fe.Sem.wordMod]
  unfold intrinsic
  simp only [show (#[pt0, pt1].size != #[Value.ptr addr, Value.int off].size) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hsc, pure_bind, Option.orElse_eq_orElse, Option.orElse_some,
    expectSome_some,
    show (#[unwrapViewTy P pt0, unwrapViewTy P pt1])[0]? = some (unwrapViewTy P pt0) from rfl,
    show (#[unwrapViewTy P pt0, unwrapViewTy P pt1])[1]? = some (unwrapViewTy P pt1) from rfl,
    show (#[Value.ptr addr, Value.int off])[0]? = some (Value.ptr addr) from rfl,
    show (#[Value.ptr addr, Value.int off])[1]? = some (Value.int off) from rfl,
    htw0, htw1, Fe.Sem.wordMod, how,
    StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]

/-- Checked `u256` addition `a + b` when `a + b < 2^256`. -/
private theorem step_define_checkedAdd_u256 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {lhs rhs : Fe.IR.Operand} {ty : TypeId} {a b : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.add .checked) lhs rhs)⟩)
    (hl : fr.env[lhs.value]? = some (some (.int a)))
    (hr : fr.env[rhs.value]? = some (some (.int b)))
    (htyV : fr.body.values[lhs.value]?.map (·.ty) = some ty)
    (hty : isIntTy P ty 256 false = true)
    (hfit : a + b < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int ((a + b : Nat) : Int))).succ :: rest⟩ s w := by
  have htyF : (fr.valueTy lhs.value : InterpM Fe.EVM.Env World TypeId) = pure ty := by
    cases hvv : fr.body.values[lhs.value]? with
    | none => simp [hvv] at htyV
    | some vi =>
      rw [hvv] at htyV; cases htyV
      simp [Frame.valueTy, hvv, expectSome_some]
  have hint : intTy? P ty = some ⟨256, false⟩ := by
    unfold isIntTy at hty; unfold intTy?
    cases hi : P.types[ty]? with
    | none => simp [hi] at hty
    | some ti =>
      rw [hi] at hty; dsimp only at hty
      cases ti with | mk _ tk _ _ _ _ _ _ _ =>
      cases tk with
      | int bits sg =>
        simp only [beq_iff_eq] at hty
        rcases hty with ⟨rfl, rfl⟩; rfl
      | _ => simp at hty
  have hbin : (binaryValue P ty (.add .checked) (.int a) (.int b) : InterpM Fe.EVM.Env World Value) =
      pure (.int ((a + b : Nat) : Int)) := by
    have hbp : Fold.binaryP P ty (.add .checked) (.int a) (.int b) = some (.int ((a + b : Nat) : Int)) := by
      unfold Fold.binaryP
      have hle : ((a : Int) + (b : Int)) ≤ (2 : Int) ^ 256 - 1 := by omega
      have hge : (0 : Int) ≤ (a : Int) + (b : Int) := by omega
      simp only [hint, bind, Option.bind, Fe.Sem.IntTy.arith, Fe.Sem.IntTy.checked, Fe.Sem.IntTy.fits,
        Fe.Sem.IntTy.min, Fe.Sem.IntTy.max, Fold.opP,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
        hge, hle, and_self, Nat.cast_add]; rfl
    exact Fold.binaryP_eq hbp
  unfold StepTo; rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hl, hr, htyF, hbin, pure_bind,
    define_eq hv, next_eq (fr := fr.setVal v (.int ((a + b : Nat) : Int))) hat.flags hat.block hat.stmt,
    StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  rfl

/-- `makeView ⟨.root 0, #[], ty⟩ _` on a local root cell `c` defines `v := .ref (.cell c [])`. -/
private theorem steps_makeView_root0 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {ty : TypeId} {acc : Fe.IR.ViewAccess} {rt : Fe.IR.RootInfo} {c : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.makeView ⟨.root 0, #[], ty⟩ acc)⟩)
    (hrt : fr.body.roots[0]? = some rt)
    (hrc : fr.roots[0]? = some (some (.cell c [])))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell c []))).succ :: rest⟩ s w := by
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.borrow v ty false)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, placeBase, hrt, hrc, expectSome_some, pure_bind]
    rfl
  have hs2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.borrow v ty false)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v (.ref (.cell c []))] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, wholeRef,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have hs3 : StepTo P host I
      ⟨{ fr with work := [.define v (.ref (.cell c []))] } :: rest⟩ s w
      ⟨(fr.setVal v (.ref (.cell c []))).succ :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      define_eq (fr := { fr with work := [.define v (.ref (.cell c []))] }) (by simpa using hv),
      next_eq (fr := ({ fr with work := [.define v (.ref (.cell c []))] }).setVal v (.ref (.cell c [])))
        hat.flags hat.block hat.stmt,
      frame_setVal_work_succ, StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  exact .step hs1 (.step hs2 (.step hs3 (.refl _ _ _)))

/-- `makeView ⟨.capabilityTarget car, #[], ty⟩ _` on a capability value `.ref (.cell c [])` defines `v := .ref (.cell c [])`. -/
theorem steps_makeView_capTarget {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v car : ValueId}
    {ty innerTy : TypeId} {ck : Fe.IR.CapabilityKind} {cinfo : Fe.IR.TypeInfo}
    {acc : Fe.IR.ViewAccess} {c : Nat} {vi : Fe.IR.ValueInfo}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.makeView ⟨.capabilityTarget car, #[], ty⟩ acc)⟩)
    (hvi : fr.body.values[car]? = some vi)
    (hcinfo : P.types[vi.ty]? = some cinfo)
    (hck : cinfo.kind = .capability ck innerTy)
    (hcar : fr.env[car]? = some (some (.ref (.cell c []))))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell c []))).succ :: rest⟩ s w := by
  have hcarTy : (fr.valueTy car : InterpM Fe.EVM.Env World TypeId) = pure vi.ty := by
    simp [Frame.valueTy, hvi, expectSome_some]
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) innerTy [] (.borrow v ty false)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, placeBase, Frame.value, hcar, hcarTy, selectAccess,
      typeInfo, hcinfo, hck, expectSome_some, pure_bind]
    rfl
  have hs2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) innerTy [] (.borrow v ty false)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v (.ref (.cell c []))] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, wholeRef,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have hs3 : StepTo P host I
      ⟨{ fr with work := [.define v (.ref (.cell c []))] } :: rest⟩ s w
      ⟨(fr.setVal v (.ref (.cell c []))).succ :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      define_eq (fr := { fr with work := [.define v (.ref (.cell c []))] }) (by simpa using hv),
      next_eq (fr := ({ fr with work := [.define v (.ref (.cell c []))] }).setVal v (.ref (.cell c [])))
        hat.flags hat.block hat.stmt,
      frame_setVal_work_succ, StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  exact .step hs1 (.step hs2 (.step hs3 (.refl _ _ _)))

/-- `drop (.value v)` whose statement drop plan has `parts = #[]` is a no-op stepping to `fr.succ`. -/
private theorem steps_drop_val_empty {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {vi : Fe.IR.ValueInfo}
    {val : Value} {d : Fe.IR.Drops} {dr : Fe.IR.StatementDrops}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .drop (.value v)⟩)
    (hd : fr.body.drops = some d)
    (hdr : d.drops.find? (·.statement == sid) = some dr)
    (hempty : dr.parts = #[])
    (hvi : fr.body.values[v]? = some vi)
    (hv : fr.env[v]? = some (some val)) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  let fw : Bool := ((some vi).map (·.definition) == some (.entryParam 0)) &&
    (match P.funcs[fr.func]? with | some { kind := .body _ _ dropImpl _ _, .. } => dropImpl | _ => false)
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.dropParts (.value val) vi.ty [] fw, .finish] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, hd, hdr, hempty, Frame.valueTy, Frame.value, hvi, hv,
      expectSome_some, map_pure, pure_bind, 
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have hs2 : StepTo P host I
      ⟨{ fr with work := [.dropParts (.value val) vi.ty [] fw, .finish] } :: rest⟩ s w
      ⟨{ fr with work := [.finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork]
    rfl
  have hs3 : StepTo P host I
      ⟨{ fr with work := [.finish] } :: rest⟩ s w
      ⟨fr.succ :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      next_eq (fr := { fr with work := [.finish] }) hat.flags hat.block hat.stmt, frame_work_succ,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  exact .step hs1 (.step hs2 (.step hs3 (.refl _ _ _)))

/-- `drop (.place ⟨.root 0, #[], ty⟩)` with a single empty-flag empty-path drop part invoking
    `gDrop` on the cell's value `val` (where `gDrop` returns `unitValue` leaving `(s, w)` unchanged). -/
theorem steps_drop_root0_call {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {ty : TypeId} {ti : Fe.IR.TypeInfo}
    {d : Fe.IR.Drops} {dr : Fe.IR.StatementDrops} {pt : Fe.IR.DropPart}
    {rt : Fe.IR.RootInfo} {name : Option String} {c : Nat} {gDrop : FuncId} {val : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .drop (.place ⟨.root 0, #[], ty⟩)⟩)
    (hd : fr.body.drops = some d)
    (hdr : d.drops.find? (·.statement == sid) = some dr)
    (hpts : dr.parts.toList = [pt])
    (hptFl : pt.flags = #[]) (hptPth : pt.path = #[])
    (hrt : fr.body.roots[0]? = some rt) (hrtKind : rt.kind = .localSlot name)
    (hrc : fr.roots[0]? = some (some (.cell c [])))
    (hti : P.types[ty]? = some ti) (hglue : ti.dropGlue = true) (himpl : ti.dropImpl = some gDrop)
    (hcell : s.cells[c]? = some (some val))
    (hpend : fr.pending = none)
    (hbodyD : (nBodyOf P gDrop).isSome = true)
    (hdrop : ∀ r', ReturnsTo P (specHost regionLen creations) I gDrop #[val] #[] r' s w unitValue s w) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  let pl : Fe.IR.Place := ⟨.root 0, #[], ty⟩
  have hnotOwn : (fr.body.roots[0]?.map (·.kind) == some (.paramPlace 0)) = false := by
    simp only [hrt, Option.map_some, hrtKind]; rfl
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.dropParts (.place pl) ty [pt] false, .finish] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P (specHost regionLen creations) hat]
    simp only [execStatement, statementWork, hd, hdr, hpts, expectSome_some, map_pure, pure_bind, pl,
      hnotOwn, Bool.false_and, Array.isEmpty_empty, Bool.true_and,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  have hallNil : (#[] : Array Nat).allM (fun flag => expectSome s!"no drop flag {flag}" fr.flags[flag]?) =
      (pure true : InterpM Fe.EVM.Env World Bool) := by
    simp [Array.allM]
  have hfoldNil : (#[] : Array Fe.IR.DropStep).foldlM
      (fun x y => stepTy P x (match y with
        | .field f => .field f
        | .variant v f => .variantField v f
        | .index i => .index (.const i))) ty =
      (pure ty : InterpM Fe.EVM.Env World TypeId) := by
    simp [Array.foldlM]
  have hs2 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.dropParts (.place pl) ty [pt] false, .finish] } :: rest⟩ s w
      ⟨{ fr with work := [.dropPart ⟨.place pl, [], ty, [], false⟩, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      hptFl, hptPth, Array.toList_empty, Array.isEmpty_empty, Bool.false_and,
      hallNil, List.map_nil, List.length_nil, List.range_zero, List.zip_nil_left,
      List.filterMapM_nil, partTy, ↓reduceIte,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
      List.cons_append, List.nil_append]
    rfl
  have hs3 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.dropPart ⟨.place pl, [], ty, [], false⟩, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
      ⟨{ fr with work := [.destroy (.place pl) [] ty false, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have hs4 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.destroy (.place pl) [] ty false, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.dropRead ty (.call gDrop)), .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, typeInfo, hti, hglue, himpl,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, readForDrop, placeBase, pl,
      hrt, hrc, List.nil_append,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, List.cons_append]
    rfl
  have hgetS : (getThe InterpState : InterpM Fe.EVM.Env World InterpState).run s = pure (s, s) := rfl
  have hs5 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.dropRead ty (.call gDrop)), .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
      ⟨{ fr with work := [.call gDrop #[val], .dropped, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      loadRef, readCell, afterDropRead,
      StateT.run_bind, StateT.run_pure, StateT.run_map, hgetS,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_map,
      Fe.M.exec_bind, Fe.M.exec_map,
      hcell, Value.get, List.cons_append, List.nil_append]
    rfl
  let callerPend : Frame := { fr with work := [.dropped, .dropParts (.place pl) ty [] false, .finish], pending := some ⟨.item, #[]⟩ }
  obtain ⟨frD0, sD0, wD0, frDR, hentD, hstepsD, hretD⟩ := hdrop (callerPend :: rest)
  have hfuncD : ∃ fnD, P.funcs[gDrop]? = some fnD ∧ ∃ ow pr dr res bD, fnD.kind = .body ow pr dr res bD := by
    unfold nBodyOf at hbodyD
    cases hfD : P.funcs[gDrop]? with
    | none => simp [hfD] at hbodyD
    | some fnD =>
      rw [hfD] at hbodyD
      cases hkD : fnD.kind with
      | intrinsic _ _ _ _ => simp [hkD] at hbodyD
      | body ow pr dr res bD => exact ⟨fnD, rfl, ow, pr, dr, res, bD, hkD⟩
  obtain ⟨fnD, hfD, owD, prD, drD, resD, bD, hkD⟩ := hfuncD
  have hs6 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.call gDrop #[val], .dropped, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
      ⟨frD0 :: callerPend :: rest⟩ sD0 wD0 := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, hfD, hkD]
    have hE := hentD; unfold EnterOk at hE
    simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
    rw [hE]
    simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have hfrPend : { callerPend with pending := none, work := [.dropParts (.place pl) ty [] false, .finish] } =
      { fr with work := [.dropParts (.place pl) ty [] false, .finish] } := by
    cases fr; simp only [callerPend] at *; subst hpend; rfl
  have hs7 : StepTo P (specHost regionLen creations) I
      ⟨frDR :: callerPend :: rest⟩ s w
      ⟨{ fr with work := [.dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
    unfold StepTo
    obtain ⟨hwR, hsesR, hborR, hflR, blkR, retR, hblkR, hstR, htermR, hrvR⟩ := hretD
    simp only [Sem.step, hblkR, hstR, hwR, expectSome_some, pure_bind,
      StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
    have hfl' := hflR s
    rw [hfl']
    simp only [Fe.M.exec_pure, execTerminator, htermR]
    cases retR with
    | none =>
      simp only [hsesR, hborR, Array.isEmpty_empty, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        callerPend, deliver, List.nil_append, pure_bind,
        StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
      exact congrArg (fun x => some (Except.ok (Except.ok (Sum.inl (Machine.mk (x :: rest)), s), w))) hfrPend
    | some op =>
      simp only [RetVal] at hrvR
      simp only [Frame.value, hrvR, hsesR, hborR, Array.isEmpty_empty, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, callerPend, deliver, List.nil_append, pure_bind,
        StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
      exact congrArg (fun x => some (Except.ok (Except.ok (Sum.inl (Machine.mk (x :: rest)), s), w))) hfrPend
  have hs8 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
      ⟨{ fr with work := [.finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork]
    rfl
  have hs9 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.finish] } :: rest⟩ s w
      ⟨fr.succ :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      next_eq (fr := { fr with work := [.finish] }) hat.flags hat.block hat.stmt, frame_work_succ,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  exact .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.step hs6 (Steps.trans hstepsD (.step hs7 (.step hs8 (.step hs9 (.refl _ _ _))))))))))

/-- Projection call that yields a capability reference and pushes a suspended session frame. -/
theorem steps_call_proj_yield {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {vRes : ValueId} {site : String}
    {callee : FuncId} {args : Array Fe.IR.Operand} {argv : Array Value}
    {fr0 caller' : Frame} {rest : List Frame} {s s0 s1 : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define vRes (.call site callee args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) = (pure argv : InterpM Fe.EVM.Env World (Array Value)))
    (hbody : (nBodyOf P callee).isSome = true)
    (hent : EnterOk P host I callee argv #[] s w fr0 s0 w)
    (hsteps : Steps P host I ⟨fr0 :: { fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest⟩ s0 w
      ⟨caller' :: rest⟩ s1 w) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨caller' :: rest⟩ s1 w := by
  unfold nBodyOf at hbody
  cases hfn' : P.funcs[callee]? with
  | none => simp [hfn'] at hbody
  | some fn =>
  rw [hfn'] at hbody
  cases hfk : fn.kind with
  | intrinsic _ _ _ _ => simp [hfk] at hbody
  | body ow pr dr res b =>
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, hargs, hfn', hfk,
      expectSome_some, pure_bind]
    rfl
  have hs2 : StepTo P host I ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w
      ⟨fr0 :: { fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest⟩ s0 w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork]
    have hE := hent; unfold EnterOk at hE
    simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
    rw [hE]
    simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  exact .step hs1 (.step hs2 hsteps)

/-- Ending a projection session (`end acc`) when `fr.sessions = #[(acc, suspended, #[])]`. -/
theorem steps_end_session {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr suspended : Frame} {blk : Block} {sid : Nat} {acc : ValueId}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .«end» acc⟩)
    (hsess : fr.sessions = #[(acc, suspended, #[])])
    (hslide : Steps P host I
      ⟨suspended :: { fr with sessions := #[], pending := some ⟨.slide, #[]⟩ } :: rest⟩ s w
      ⟨{ fr with sessions := #[], pending := none, work := [] }.succ :: rest⟩ s w) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨{ fr with sessions := #[], pending := none, work := [] }.succ :: rest⟩ s w := by
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨suspended :: { fr with sessions := #[], pending := some ⟨.slide, #[]⟩ } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    have hfilt : (#[(acc, suspended, (#[] : Array Fe.Sem.LaneCopy))]).filter (·.1 != acc) = #[] := by
      simp [Array.filter]
    simp only [execStatement, statementWork, hsess, Array.find?_singleton, beq_self_eq_true,
      ↓reduceIte, hfilt]
    rfl
  exact .step hs1 hslide

/-! ## Section 2: `mappingSlotUOk` and `mappingSlotOk` -/

/-- Check the 9-block U-IR of `mapping_slot<K>` against the N callees extracted from its N body. -/
def mappingSlotUOk (P : Program) (U : HModule) (keyCls : Class) (keyIsView : Bool) (gU : String)
    (gEncN gDownSatN gNewUninitN gPtrN gWriteKeyN gDownUnchkN gKecN : FuncId) : Bool :=
  match U.func? gU with
  | some f =>
    match f.params, f.blocks.head? with
    | [(a0, .int 256), (a1, _)], some b0 =>
      b0.phis.isEmpty &&
      match b0.body, b0.term with
      | [⟨[(v2, .objRef (.struct sSlice))], .objAlloc (.struct sSlice')⟩], .base (.jump id1) =>
        (sSlice' == sSlice) && (U.structs.lookup sSlice == some [.int 256, .int 256]) &&
        match f.block? id1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(v4, .int 256)], .base (.call gEncU [.var ea1])⟩,
             ⟨[(v6, .int 256), (v7, .int 1)], .base (.ovf .uaddo (.var oa4) (.imm 256 32))⟩],
            .base (.br (.var bv7) _ id7) =>
            (ea1 == a1) && (oa4 == v4) && (bv7 == v7) &&
            encodedLen32Ok P U gEncU gEncN keyIsView &&
            match f.block? id7 with
            | some b7 =>
              b7.phis.isEmpty &&
              match b7.body, b7.term with
              | [⟨[(v10, .int 256)], .base (.call gDownSatU [.var dsa6])⟩,
                 ⟨[(v11, .struct _sBuf)], .base (.call gNewUninitU [.var nua10])⟩,
                 ⟨[(v12, .int 256)], .base (.call gPtrU [.var pa11])⟩,
                 ⟨[], .base (.call gWriteKeyU [.var wkp12, .var wkk1])⟩,
                 ⟨[(v16, .int 256)], .base (.call gDownUnchkU [.var du4])⟩,
                 ⟨[(v17, .int 256)], .base (.bin .add (.var ad12) (.var ad16))⟩,
                 ⟨[], .base (.mstore (.var ms17) (.var ms0) (.int 256))⟩,
                 ⟨[(v19, .int 256), (v20, .int 1)], .base (.ovf .uaddo (.var oa4') (.imm 256 32))⟩],
                .base (.br (.var bv20) _ id8) =>
                (dsa6 == v6) && (nua10 == v10) && (pa11 == v11) &&
                (wkp12 == v12) && (wkk1 == a1) && (du4 == v4) &&
                (ad12 == v12) && (ad16 == v16) && (ms17 == v17) && (ms0 == a0) &&
                (oa4' == v4) && (bv20 == v20) &&
                downcastSatOk P U gDownSatU gDownSatN &&
                newUninitOk P U gNewUninitU gNewUninitN &&
                memBufPtrOk P U gPtrU gPtrN &&
                writeKey32Ok P U keyCls gWriteKeyU gWriteKeyN &&
                downcastUncheckedOk P U gDownUnchkU gDownUnchkN &&
                match f.block? id8 with
                | some b8 =>
                  b8.phis.isEmpty &&
                  match b8.body, b8.term with
                  | [⟨[(v21, .int 256)], .base (.call gDownUnchkU' [.var du19])⟩], .base (.jump id3) =>
                    (du19 == v19) &&
                    downcastUncheckedOk P U gDownUnchkU' gDownUnchkN &&
                    match f.block? id3 with
                    | some b3 =>
                      b3.phis.isEmpty &&
                      match b3.body, b3.term with
                      | [⟨[(v27, .struct sSlice1)], .aggMake (.struct sSlice2) [.op (.var am12), .op (.var am21)]⟩,
                         ⟨[], .objStore (.struct sSlice3) (.var os2) (.var os27)⟩], .base (.jump id2) =>
                        (sSlice1 == sSlice) && (sSlice2 == sSlice) && (sSlice3 == sSlice) &&
                        (am12 == v12) && (am21 == v21) && (os2 == v2) && (os27 == v27) &&
                        decide ([a0, a1, v2, v4, v6, v7, v10, v11, v12, v16, v17, v19, v20, v21, v27].Nodup) &&
                        match f.block? id2 with
                        | some b2 =>
                          b2.phis.isEmpty &&
                          match b2.body, b2.term with
                          | [⟨[(v24, .int 256)], .base (.call gKecU [.var ka2])⟩], .base (.jump id5) =>
                            (ka2 == v2) &&
                            keccak256Ok P U gKecU gKecN &&
                            match f.block? id5 with
                            | some b5 =>
                              b5.phis.isEmpty && b5.body.isEmpty &&
                              match b5.term with
                              | .base (.jump id4) =>
                                match f.block? id4 with
                                | some b4 =>
                                  b4.phis.isEmpty && b4.body.isEmpty &&
                                  (b4.term == .base (.ret [.var v24]))
                                | none => false
                              | _ => false
                            | none => false
                          | _, _ => false
                        | none => false
                      | _, _ => false
                    | none => false
                  | _, _ => false
                | none => false
              | _, _ => false
            | none => false
          | _, _ => false
        | none => false
      | _, _ => false
    | _, _ => false
  | none => false

/-- Check that `gPtrN`'s param 0 is a `.view` capability to a `.struct` with at least 1 field
    (for `memBufPtr_sound`). -/
def hasViewStructField0 (P : Program) (gPtrN : FuncId) : Bool :=
  match nBodyOf P gPtrN with
  | some bPtr =>
    match bPtr.values[0]? with
    | some vi =>
      match P.types[vi.ty]? with
      | some cinfo =>
        match cinfo.kind with
        | .capability .view sty =>
          match P.types[sty]? with
          | some sinfo =>
            match sinfo.kind with
            | .struct sfs => decide (0 < sfs.size)
            | _ => false
          | none => false
        | _ => false
      | none => false
    | none => false
  | none => false

private theorem hasViewStructField0_spec {P : Program} {gPtrN : FuncId}
    (h : hasViewStructField0 P gPtrN = true) :
    ∃ capTy sty cinfo sinfo sfs fi,
      (∀ b, nBodyOf P gPtrN = some b → b.values[0]?.map (·.ty) = some capTy) ∧
      P.types[capTy]? = some cinfo ∧ cinfo.kind = .capability .view sty ∧
      P.types[sty]? = some sinfo ∧ sinfo.kind = .struct sfs ∧ sfs[0]? = some fi := by
  unfold hasViewStructField0 at h
  cases hb : nBodyOf P gPtrN with
  | none => simp [hb] at h
  | some bPtr =>
    rw [hb] at h; dsimp only at h
    cases hv : bPtr.values[0]? with
    | none => simp [hv] at h
    | some vi =>
      rw [hv] at h; dsimp only at h
      cases hc : P.types[vi.ty]? with
      | none => simp [hc] at h
      | some cinfo =>
        rw [hc] at h; dsimp only at h
        cases hck : cinfo.kind with
        | capability ck sty =>
          rw [hck] at h
          cases ck with
          | view =>
            dsimp only at h
            cases hs : P.types[sty]? with
            | none => simp [hs] at h
            | some sinfo =>
              rw [hs] at h; dsimp only at h
              cases hsk : sinfo.kind with
              | struct sfs =>
                rw [hsk] at h; dsimp only at h
                simp only [decide_eq_true_eq] at h
                refine ⟨vi.ty, sty, cinfo, sinfo, sfs, sfs[0], ?_, hc, hck, hs, hsk, by simp [h]⟩
                intro b' hb'; cases hb'; simp [hv]
              | _ => simp [hsk] at h
          | _ => simp at h
        | _ => simp [hck] at h

/-- Input + root shape check for `mapping_slot<K>` (1 localSlot root, 2 memory params with
    `sessionCopy = false`; param 0 non-capability, param 1 capability if `keyIsView` else non-capability). -/
def mappingSlotInputsOk (P : Program) (b : Body) (keyIsView : Bool) : Bool :=
  b.entry == 0 && b.paramCount == 2 && simpleNoFlags b &&
  decide (1 < b.values.size) &&
  match b.roots.toList, b.inputs.toList with
  | [rt], [i0, i1] =>
    (match rt.kind with | .localSlot _ => true | _ => false) &&
    (match i0.input, i0.target, i1.input, i1.target, b.values[0]?, b.values[1]? with
      | .param 0 .memory false, .value 0, .param 1 .memory false, .value 1, some vi0, some vi1 =>
        P.types[vi0.ty]?.isSome && !capTy P vi0.ty &&
        P.types[vi1.ty]?.isSome &&
        (if keyIsView then capTy P vi1.ty else !capTy P vi1.ty)
      | _, _, _, _, _, _ => false)
  | _, _ => false

private def isSnapCls : Class → Bool
  | .snap _ => true
  | _ => false

private theorem enterMappingSlot_ok {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {keyCls : Class} {G : W} {s : InterpState} {w : World}
    {slot : Nat} {v1 : Value} {uv1 : Fe.Sonatina.H.Val} {effects : Array (Nat × Ref)}
    (hfn : nBodyOf P fid = some b)
    (hvr1 : match keyCls with
      | .snap c => ValRel G s (.snap c) v1 (some uv1) ∨ ((∀ r, v1 ≠ .ref r) ∧ ValRel G s c v1 (some uv1))
      | cls => ValRel G s cls v1 (some uv1))
    (hin : mappingSlotInputsOk P b (isSnapCls keyCls) = true)
    (hobjsLt : ∀ e ∈ G.objs, e.cell < s.cells.size) :
    ∃ rt s0 v1', b.roots.toList = [rt] ∧ b.entry = 0 ∧ (∃ name, rt.kind = .localSlot name) ∧
    s.cells.size < s0.cells.size ∧
    s0.cells[s.cells.size]? = some none ∧
    (∀ id, id < s.cells.size → s0.cells[id]? = s.cells[id]?) ∧
    ((match keyCls with | .snap _ => true | _ => false) = true → ∃ r, v1' = .ref r) ∧
    ValRel G s0 keyCls v1' (some uv1) ∧
    let fr0 : Frame := ((frame0 fid b effects s.cells.size).setVal 0 (.int slot)).setVal 1 v1'
    EnterOk P host I fid #[.int slot, v1] effects s w fr0 s0 w := by
  unfold nBodyOf at hfn
  cases hf : P.funcs[fid]? with
  | none => simp [hf] at hfn
  | some func =>
    rw [hf] at hfn; cases hk : func.kind <;> simp [hk] at hfn; rename_i _ _ _ _ b_fn; subst b_fn
    unfold mappingSlotInputsOk at hin
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
    obtain ⟨⟨⟨⟨hent, hpc⟩, hnf⟩, hv1⟩, hri⟩ := hin
    have hv0 : 0 < b.values.size := by omega
    split at hri <;> try (simp at hri; done)
    rename_i rt i0 i1 hrt hinp
    simp only [Bool.and_eq_true] at hri
    obtain ⟨hkind, hi01⟩ := hri
    split at hi01 <;> try (simp at hi01; done)
    rename_i vi0 vi1 hi0in hi0tg hi1in hi1tg hvi0 hvi1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi01
    obtain ⟨⟨⟨hsome0, hncap0⟩, hsome1⟩, hcap1⟩ := hi01
    have hbrEq : b.roots = #[rt] := by have := congrArg Array.mk hrt; simpa using this
    have hbiEq : b.inputs = #[i0, i1] := by have := congrArg Array.mk hinp; simpa using this
    rcases rt with ⟨rkind, rty, rsp, rmut⟩
    cases rkind with
    | localSlot rname =>
      let s0Base : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rty }
      let frInit := frame0 fid b effects s.cells.size
      have hfrInit : (Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[some (.cell s.cells.size [])] #[] none #[] [] ((b.drops.map (·.flags)).getD #[])) = frInit := by
        simp [frInit, frame0, rootsFrom, rootRefAt, hrt]
      have hfl : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
        applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags hnf) _
      have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
        simp [Frame.valueTy, frInit, frame0, hvi0, expectSome_some]
      have hvt1 : ((frInit.setVal 0 (.int slot)).valueTy 1 : InterpM Fe.EVM.Env World TypeId) = pure vi1.ty := by
        simp [Frame.valueTy, frInit, Frame.setVal, frame0, hvi1, expectSome_some]
      have hmat0 := materialize_nonCap (v := .int slot) hsome0 hncap0
      have hdef0 : 0 < frInit.env.size := by simp [frInit, frame0, hv0]
      have hdef1 : 1 < (frInit.setVal 0 (.int slot)).env.size := by simp [frInit, Frame.setVal, frame0, hv1]
      have hstep1 : ∃ s0 v1',
          s.cells.size < s0.cells.size ∧
          s0.cells[s.cells.size]? = some none ∧
          (∀ id, id < s.cells.size → s0.cells[id]? = s.cells[id]?) ∧
          ((match keyCls with | .snap _ => true | _ => false) = true → ∃ r, v1' = .ref r) ∧
          ValRel G s0 keyCls v1' (some uv1) ∧
          ((materialize P vi1.ty v1 : InterpM Fe.EVM.Env World Value).run s0Base).run.exec I w =
            some (.ok (.ok (v1', s0), w)) := by
        have hkeepB : ∀ id, id < s.cells.size → s0Base.cells[id]? = s.cells[id]? := by
          intro id hid; simp [s0Base, Array.getElem?_push_lt hid, hid]
        have hs0Bc : s0Base.cells[s.cells.size]? = some none := by
          simp [s0Base]
        cases keyCls with
        | snap c =>
          simp only [isSnapCls, ↓reduceIte] at hcap1
          dsimp only at hvr1
          rcases hvr1 with hRef | ⟨hnr, hOwn⟩
          · cases v1 with
            | ref r =>
              refine ⟨s0Base, .ref r, by simp [s0Base], hs0Bc, hkeepB, fun _ => ⟨r, rfl⟩,
                ValRel.cellsKeepAll hkeepB hRef, ?_⟩
              rw [materialize_ref_view hsome1]; rfl
            | _ => simp [ValRel] at hRef
          · unfold capTy at hcap1
            cases hti1 : P.types[vi1.ty]? with
            | none => simp [hti1] at hcap1
            | some ti1 =>
              rw [hti1] at hcap1
              cases htk1 : ti1.kind with
              | capability ck1 tgt1 =>
                let cKey := s0Base.cells.size
                let s0' : InterpState := { s0Base with cells := s0Base.cells.push (some v1), tys := s0Base.tys.push tgt1 }
                have hkeep' : ∀ id, id < s.cells.size → s0'.cells[id]? = s.cells[id]? := by
                  intro id hid
                  have hltB : id < s0Base.cells.size := by simp [s0Base]; omega
                  have h1 : s0'.cells[id]? = s0Base.cells[id]? := by simp [s0', Array.getElem?_push_lt hltB, hltB]
                  rw [h1]; exact hkeepB id hid
                have hmatOwn : ((materialize P vi1.ty v1 : InterpM Fe.EVM.Env World Value).run s0Base).run.exec I w =
                    some (.ok (.ok (.ref (.cell cKey []), s0'), w)) := by
                  cases v1 with
                  | ref r => exact absurd rfl (hnr r)
                  | _ =>
                    simp [materialize, typeInfo, hti1, htk1, expectSome_some, newCell, cKey, s0',
                      StateT.run_bind, ExceptT.run_pure,
                      Fe.M.exec_pure]
                refine ⟨s0', .ref (.cell cKey []), by simp [s0', s0Base], ?_, hkeep',
                  fun _ => ⟨.cell cKey [], rfl⟩, ?_, hmatOwn⟩
                · have hlt0 : s.cells.size < s0Base.cells.size := by simp [s0Base]
                  have h1 : s0'.cells[s.cells.size]? = s0Base.cells[s.cells.size]? := by
                    simp [s0', Array.getElem?_push_lt hlt0, hlt0]
                  rw [h1]; exact hs0Bc
                · refine ⟨.inr fun ⟨e, he, heq⟩ => by have := hobjsLt e he; simp [cKey, s0Base] at heq; omega,
                    v1, v1, by simp [s0', cKey], rfl, ValRel.cellsKeepAll hkeep' hOwn⟩
              | _ => simp [htk1] at hcap1
        | word _ _ | erased | erasedCap | stateRef _ | agg _ | str | zeroRef | laneRef _ _ _ _ _ | statePtr _ | obj _ | memWord | dynString | enum _ =>
          simp only [isSnapCls, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hcap1
          dsimp only at hvr1
          refine ⟨s0Base, v1, by simp [s0Base], hs0Bc, hkeepB, fun h => Bool.noConfusion h,
            ValRel.cellsKeepAll hkeepB hvr1, ?_⟩
          rw [materialize_nonCap hsome1 hcap1]; rfl
      obtain ⟨s0, v1', hs0lt, hs0c, hs0keep, href1', hvr1', hmat1⟩ := hstep1
      refine ⟨_, s0, v1', hrt, hent, ⟨rname, rfl⟩, hs0lt, hs0c, hs0keep, href1', hvr1', ?_⟩
      unfold EnterOk
      simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, List.size_toArray, List.length_cons,
        List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hbrEq,
        Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil,
        StateT.run_map, StateT.run_bind, StateT.run_pure,
        show (newCell rty none : InterpM Fe.EVM.Env World Nat).run s = pure (s.cells.size, s0Base) from rfl,
        ExceptT.run_bind, ExceptT.run_pure,
        Fe.M.exec_bind, map_pure,
        hfrInit, hfl, hbiEq, ← Array.foldlM_toList, List.foldlM_cons, List.foldlM_nil,
        hi0in, hi0tg, hi1in, hi1tg,
        show #[Value.int slot, v1][0]? = some (.int slot) from rfl,
        show #[Value.int slot, v1][1]? = some v1 from rfl, hvt0, hmat0, define_eq hdef0, hvt1]
      cases v1 with
      | ref r =>
        cases r with
        | host k _ _ =>
          cases k <;> (
            simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
            rw [hmat1]
            simp only [define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl)
        | _ =>
          simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
          rw [hmat1]
          simp only [define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl
      | _ =>
        simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
        rw [hmat1]
        simp only [define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl
    | _ => simp at hkind

/-- Complete U + N checker for `std::evm::layout::mapping_slot<K>` with static budget `≥ 64`. -/
private def mappingSlotBodyOk (P : Program) (U : HModule) (sym : String) (keyCls : Class) (b : Body) : Bool :=
  let keyIsView : Bool := match keyCls with | .snap _ => true | _ => false
  decide (22 ≤ b.values.size) &&
      mappingSlotInputsOk P b keyIsView &&
      match b.roots[0]?, b.drops, b.blocks[0]? with
      | some rt, some d, some blk0 =>
        blk0.params.isEmpty &&
        (match P.types[rt.ty]? with
         | some ti =>
           ti.dropGlue &&
           match ti.dropImpl with
           | some gDrop => memBufferDropNOk P gDrop rt.ty
           | none => false
         | none => false) &&
        (match b.values[3]?, b.values[19]? with
         | some vi3, some vi19 =>
           isIntTy P vi3.ty 256 false &&
           match P.types[vi19.ty]? with
           | some ci => match ci.kind with | .capability _ _ => true | _ => false
           | none => false
         | _, _ => false) &&
        (blk0.statements.size == 24) &&
        (match blk0.statements[0]?, blk0.statements[1]?, blk0.statements[2]?, blk0.statements[3]?,
               blk0.statements[4]?, blk0.statements[5]? with
         | some (Fe.IR.Statement.mk _ (.define 2 (.call _ gEncN a0 e0))),
           some (Fe.IR.Statement.mk _ (.define 3 (.forward f1))),
           some (Fe.IR.Statement.mk _ (.define 4 (.const c2))),
           some (Fe.IR.Statement.mk _ (.define 5 (.binary (.add .checked) b3l b3r))),
           some (Fe.IR.Statement.mk _ (.define 6 (.call _ gDownSatN a4 e4))),
           some (Fe.IR.Statement.mk _ (.define 7 (.call _ gNewUninitN a5 e5))) =>
           (match blk0.statements[6]?, blk0.statements[7]?, blk0.statements[8]?, blk0.statements[9]?,
                  blk0.statements[10]?, blk0.statements[11]? with
            | some (Fe.IR.Statement.mk _ (.define 8 (.forward f6))),
              some (Fe.IR.Statement.mk _ (.store ⟨.root 0, pth7, _⟩ op7)),
              some (Fe.IR.Statement.mk sid8 (.drop (.value 7))),
              some (Fe.IR.Statement.mk _ (.define 9 (.makeView ⟨.root 0, pth9, _⟩ _))),
              some (Fe.IR.Statement.mk _ (.define 10 (.call _ gPtrN a10 e10))),
              some (Fe.IR.Statement.mk _ (.define 11 (.forward f11))) =>
              (match blk0.statements[12]?, blk0.statements[13]?, blk0.statements[14]?, blk0.statements[15]?,
                     blk0.statements[16]?, blk0.statements[17]? with
               | some (Fe.IR.Statement.mk _ (.define 12 (.call _ gWriteKeyN a12 e12))),
                 some (Fe.IR.Statement.mk _ (.define 13 (.call _ gDownUnchkN a13 e13))),
                 some (Fe.IR.Statement.mk _ (.define 14 (.call _ gOffBytes a14 e14))),
                 some (Fe.IR.Statement.mk _ (.define 15 (.call _ gMstore a15 e15))),
                 some (Fe.IR.Statement.mk _ (.define 16 (.const c16))),
                 some (Fe.IR.Statement.mk _ (.define 17 (.binary (.add .checked) b17l b17r))) =>
                 (match blk0.statements[18]?, blk0.statements[19]?, blk0.statements[20]?, blk0.statements[21]?,
                        blk0.statements[22]?, blk0.statements[23]?, blk0.terminator with
        | some (Fe.IR.Statement.mk _ (.define 18 (.call _ gDownUnchkN' a18 e18))),
          some (Fe.IR.Statement.mk _ (.define 19 (.call _ gFromRawParts a19 e19))),
          some (Fe.IR.Statement.mk _ (.define 20 (.makeView ⟨.capabilityTarget 19, pth20, _⟩ _))),
          some (Fe.IR.Statement.mk _ (.define 21 (.call _ gKecN a21 e21))),
          some (Fe.IR.Statement.mk _ (.«end» 19)),
          some (Fe.IR.Statement.mk sid23 (.drop (.place ⟨.root 0, pth23, ty23⟩))),
          .return (some opRet) =>
          (gDownUnchkN' == gDownUnchkN) && (ty23 == rt.ty) &&
          e0.isEmpty && e4.isEmpty && e5.isEmpty && e10.isEmpty && e12.isEmpty &&
          e13.isEmpty && e14.isEmpty && e15.isEmpty && e18.isEmpty && e19.isEmpty && e21.isEmpty &&
          pth7.isEmpty && pth9.isEmpty && pth20.isEmpty && pth23.isEmpty &&
          (f1.value == 2) && (b3l.value == 3) && (b3r.value == 4) &&
          (f6.value == 7) && (op7.value == 8) && (f11.value == 10) &&
          (b17l.value == 3) && (b17r.value == 16) && (opRet.value == 21) &&
          sconstIntIs P c2 32 && sconstIntIs P c16 32 &&
          (match d.drops.find? (·.statement == sid8), d.drops.find? (·.statement == sid23) with
           | some dr8, some dr23 =>
             dr8.parts.isEmpty &&
             match dr23.parts.toList with
             | [pt23] => pt23.flags.isEmpty && pt23.path.isEmpty
             | _ => false
           | _, _ => false) &&
          (match a0.toList, a4.toList, a5.toList, a10.toList, a12.toList, a13.toList,
                 a14.toList, a15.toList, a18.toList, a19.toList, a21.toList with
           | [x0], [x4], [x5], [x10], [x12a, x12b], [x13], [x14a, x14b], [x15a, x15b], [x18], [x19a, x19b], [x21] =>
             (x0.value == 1) && (x4.value == 5) && (x5.value == 6) && (x10.value == 9) &&
             (x12a.value == 11) && (x12b.value == 1) && (x13.value == 3) &&
             (x14a.value == 11) && (x14b.value == 13) &&
             (x15a.value == 14) && (x15b.value == 0) &&
             (x18.value == 17) && (x19a.value == 11) && (x19b.value == 18) && (x21.value == 20)
           | _, _, _, _, _, _, _, _, _, _, _ => false) &&
          (match P.funcs[gOffBytes]?, P.funcs[gMstore]? with
           | some fnO, some fnM =>
             (match fnO.kind with
              | .intrinsic (.builtin .PtrOffsetBytes) psO resO _ =>
                match psO.toList with
                | [op0, op1] =>
                  P.types[op0]?.isSome && P.types[op1]?.isSome &&
                  isPtrTy P (unwrapViewTy P op0) && isIntTy P (unwrapViewTy P op1) 256 false &&
                  isPtrTy P resO
                | _ => false
              | _ => false) &&
             (match fnM.kind with
              | .intrinsic (.builtin .Mstore) psM _ _ =>
                match psM.toList with
                | [mp0, mp1] =>
                  P.types[mp0]?.isSome && P.types[mp1]?.isSome &&
                  isPtrTy P (unwrapViewTy P mp0) && isIntTy P (unwrapViewTy P mp1) 256 false
                | _ => false
              | _ => false)
           | _, _ => false) &&
          hasViewStructField0 P gPtrN &&
          fromRawPartsNOk P gFromRawParts &&
          (nBodyOf P gEncN).isSome && (nBodyOf P gDownSatN).isSome &&
          (nBodyOf P gNewUninitN).isSome && (nBodyOf P gPtrN).isSome &&
          (nBodyOf P gWriteKeyN).isSome && (nBodyOf P gDownUnchkN).isSome &&
          (nBodyOf P gFromRawParts).isSome && (nBodyOf P gKecN).isSome &&
          mappingSlotUOk P U keyCls keyIsView sym
            gEncN gDownSatN gNewUninitN gPtrN gWriteKeyN gDownUnchkN gKecN
                  | _, _, _, _, _, _, _ => false)
               | _, _, _, _, _, _ => false)
            | _, _, _, _, _, _ => false)
         | _, _, _, _, _, _ => false)
      | _, _, _ => false


/-- Complete U + N checker for `std::evm::layout::mapping_slot<K>` with static budget `≥ 64`. -/
def mappingSlotOk (P : Program) (U : HModule) (B : Budgets) (r : FnRec) : Bool :=
  decide (64 ≤ budgetOf B r.symbol) &&
  (r.arity == 2) && (r.ret == .word 256 false) &&
  match r.params, r.origin with
  | [⟨.param 0, .word 256 false⟩, ⟨.param 1, keyCls⟩], .body fid _ _ =>
    match nBodyOf P fid with
    | none => false
    | some b => mappingSlotBodyOk P U r.symbol keyCls b
  | _, _ => false

/-! ## Section 3: Soundness (`mappingSlot_sound`) -/

/-- Tail of `mappingSlotU_exec` (blocks `b8`, `b3`, `b2`, `b5`, `b4`): downcast 64, build & store
    `MemSlice` into temp obj block `objBlk`, call `keccak256`, jump through `b5`/`b4`, and return. -/
private theorem mappingSlotU_tail {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : Fe.Sonatina.H.HFunc} {b8 b3 b2 b5 b4 : Fe.Sonatina.H.HBlock}
    {id7 id8 id3 id2 id5 id4 : Nat} {v2 v12 v19 v21 v27 v24 : Nat}
    {sSlice gDownUnchkU gKecU : String} {gDownUnchkN gKecN : FuncId}
    {envB7 : HEnv} {st4 : Fe.Sonatina.H.State} {o : FOut}
    {G3 : W} {s s0 sDS : InterpState} {w w3 : World}
    {hBlk objBlk : Nat} {restDU64 : List Frame}
    (hduOk' : downcastUncheckedOk P S.module gDownUnchkU gDownUnchkN = true)
    (hkecOk : keccak256Ok P S.module gKecU gKecN = true)
    (hstSlice : S.module.structs.lookup sSlice = some [.int 256, .int 256])
    (hszSlice : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel (.struct sSlice) = some 64)
    (hhTypeSlice : Fe.Sonatina.H.Ty.hType S.module.structs Fe.Sonatina.H.sizeFuel (.struct sSlice) = true)
    (hb8 : f.block? id8 = some b8) (hph8 : b8.phis = [])
    (hbd8 : b8.body = [⟨[(v21, .int 256)], .base (.call gDownUnchkU [.var v19])⟩])
    (ht8 : b8.term = .base (.jump id3))
    (hb3 : f.block? id3 = some b3) (hph3 : b3.phis = [])
    (hbd3 : b3.body =
      [⟨[(v27, .struct sSlice)], .aggMake (.struct sSlice) [.op (.var v12), .op (.var v21)]⟩,
       ⟨[], .objStore (.struct sSlice) (.var v2) (.var v27)⟩])
    (ht3 : b3.term = .base (.jump id2))
    (hb2 : f.block? id2 = some b2) (hph2 : b2.phis = [])
    (hbd2 : b2.body = [⟨[(v24, .int 256)], .base (.call gKecU [.var v2])⟩])
    (ht2 : b2.term = .base (.jump id5))
    (hb5 : f.block? id5 = some b5) (hph5 : b5.phis = []) (hbd5 : b5.body = [])
    (ht5 : b5.term = .base (.jump id4))
    (hb4 : f.block? id4 = some b4) (hph4 : b4.phis = []) (hbd4 : b4.body = [])
    (ht4 : b4.term = .base (.ret [.var v24]))
    (hv19_7 : envB7[v19]? = some (.int 256 64))
    (hv12_7 : envB7[v12]? = some (.ptr hBlk 0))
    (hv2_7 : envB7[v2]? = some (.ptr objBlk 0))
    (hne2_21 : v2 ≠ v21) (hne2_27 : v2 ≠ v27) (hne12_21 : v12 ≠ v21)
    (hs0lt : s.cells.size < s0.cells.size)
    (hkeep0 : ∀ id, id < s.cells.size → s0.cells[id]? = s.cells[id]?)
    (hckDS : CellsKeep s0.cells.size s0 sDS {} {})
    (heN : (⟨w.memory.size, 64, hBlk⟩ : HeapEntry) ∈ G3.heap)
    (hobj4 : ObjBlock st4 objBlk 64)
    (hobjDisj3 : ∀ e ∈ G3.objs, e.block ≠ objBlk)
    (hheapDisj3 : ∀ e ∈ G3.heap, e.block ≠ objBlk)
    (hwrDisj3 : ∀ b lo hi, (b, lo, hi) ∈ G3.written → b ≠ objBlk)
    (hrel4 : StRel G3 s w3 st4)
    (hwr64 : ∀ j < 64, Written G3 hBlk j)
    (hr8 : ExecBlocks S I f envB7 (some id7) id8 st4 o) :
    let cBuf := s.cells.size
    let sBuf : InterpState := { sDS with cells := sDS.cells.setIfInBounds cBuf (some (.agg #[.ptr w.memory.size, .int 64, .int 64])) }
    let h := fromByteArrayBigEndian (KEC (w3.memory.readWithPadding w.memory.size 64)) % 2 ^ 256
    ∃ st5 : Fe.Sonatina.H.State,
      h < 2 ^ 256 ∧
      o = .ret [.int 256 h] st5 ∧
      ReturnsTo P (specHost regionLen creations) I gDownUnchkN #[.int 64] #[] restDU64 sBuf w3 (.int 64) sBuf w3 ∧
      (∀ (sliceTy : TypeId) (restK : List Frame),
        let sSliceI : InterpState := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr w.memory.size, .int 64])), tys := sBuf.tys.push sliceTy }
        ReturnsTo P (specHost regionLen creations) I gKecN #[.ref (.cell sBuf.cells.size [])] #[] restK sSliceI w3 (.int h) sSliceI w3) ∧
      StRel G3 s w3 st5 := by
  intro cBuf sBuf h
  let envB8 := envB7.insert v21 (.int 256 64)
  have hb8_step : ReturnsTo P (specHost regionLen creations) I gDownUnchkN #[.int 64] #[] restDU64 sBuf w3 (.int 64) sBuf w3 ∧
      ExecBlocks S I f envB8 (some id8) id3 st4 o := by
    have hgo : ∀ oB, ExecBody S I envB7 b8.body st4 oB →
        ReturnsTo P (specHost regionLen creations) I gDownUnchkN #[.int 64] #[] restDU64 sBuf w3 (.int 64) sBuf w3 ∧
        oB = .cont envB8 st4 := by
      intro oB hbd; rw [hbd8] at hbd
      have hevDU2 : [Fe.Sonatina.Operand.var v19].mapM (evalOp envB7) = some [.int 256 64] := by
        simp [evalOp, hv19_7]
      rcases hbody_call_step hbd hevDU2 with ⟨_, _, _, hcallDU2, hbvDU2, hrestDU2⟩ | ⟨_, hcallDU2, _⟩
      · obtain ⟨hoDU2, hretDU2⟩ := downcastUnchecked_sound (regionLen := regionLen) (creations := creations)
          (s := sBuf) (w := w3) (rest := restDU64) hduOk' (by decide : 64 < 2 ^ 256) hcallDU2
        cases hoDU2
        have henv21 := bindVals_one_insert hbvDU2; subst henv21
        exact ⟨hretDU2, hbody_nil_eq hrestDU2⟩
      · obtain ⟨hoDU2, _⟩ := downcastUnchecked_sound (regionLen := regionLen) (creations := creations)
          (s := sBuf) (w := w3) (rest := restDU64) hduOk' (by decide : 64 < 2 ^ 256) hcallDU2
        cases hoDU2
    rcases hblocks_step_noPhis hb8 hph8 hr8 with
      ⟨_, _, _, hbd, ht, hr3⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
    · obtain ⟨hretDU2, heq⟩ := hgo _ hbd; cases heq
      rw [ht8] at ht; simp only [stepTerm, Fe.Sonatina.H.TRes.goto.injEq] at ht; subst ht; exact ⟨hretDU2, hr3⟩
    · obtain ⟨_, heq⟩ := hgo _ hbd; cases heq; rw [ht8] at ht; simp only [stepTerm] at ht; cases ht
    · obtain ⟨_, heq⟩ := hgo _ hbd; cases heq; rw [ht8] at ht; simp only [stepTerm] at ht; cases ht
    · obtain ⟨_, heq⟩ := hgo _ hbd; cases heq
  obtain ⟨hretDU2, hr3⟩ := hb8_step
  have hv12_8 : envB8[v12]? = some (.ptr hBlk 0) := by
    rw [insert_ne (Ne.symm hne12_21)]; exact hv12_7
  have hv2_8 : envB8[v2]? = some (.ptr objBlk 0) := by
    rw [insert_ne (Ne.symm hne2_21)]; exact hv2_7
  have hfitsSlice : Fe.Sonatina.H.Val.fitsIn S.module.structs (.agg [.ptr hBlk 0, .int 256 64]) (.struct sSlice) = true := by
    simp [Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.Ty.fieldTys, hstSlice]
  have hagg : stepInst S.ctx I envB8 st4 (.aggMake (.struct sSlice) [.op (.var v12), .op (.var v21)]) =
      .ok [.agg [.ptr hBlk 0, .int 256 64]] st4 := by
    have hv21_8 : envB8[v21]? = some (.int 256 64) := Std.TreeMap.getElem?_insert_self
    simp [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, hv12_8, hv21_8, Fe.Sonatina.H.HSection.ctx, hhTypeSlice, hfitsSlice]
  let envB3 := envB8.insert v27 (.agg [.ptr hBlk 0, .int 256 64])
  have hv2_3 : envB3[v2]? = some (.ptr objBlk 0) := by
    rw [insert_ne (Ne.symm hne2_27)]; exact hv2_8
  have hv27_3 : envB3[v27]? = some (.agg [.ptr hBlk 0, .int 256 64]) := Std.TreeMap.getElem?_insert_self
  let vSlice : Fe.Sonatina.H.Val := .agg [.ptr hBlk 0, .int 256 64]
  let st5 : Fe.Sonatina.H.State := st4.write (.at objBlk 0) vSlice.cells
  have hrel5 : StRel G3 s w3 st5 := StRel.writeUnrelated hrel4 hobjDisj3 hheapDisj3 hwrDisj3
  have hobj5_loads := tempSlice_store_loads (b := hBlk) (o := 0) (len := 64) hobj4 (by decide) (by decide)
  have hrange5 : st4.range (.ptr objBlk 0) 64 = some (.at objBlk 0) := by
    obtain ⟨mb, hmb, _, hmsz, _, _⟩ := hobj4
    simp [Fe.Sonatina.H.State.range, hmb, hmsz]
  have hos : stepInst S.ctx I envB3 st4 (.objStore (.struct sSlice) (.var v2) (.var v27)) = .ok [] st5 := by
    simp only [stepInst, evalOp, hv2_3, hv27_3, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
      Fe.Sonatina.H.HSection.ctx, hhTypeSlice, hfitsSlice, Bool.and_self, hszSlice, hrange5, st5, vSlice]
  have hb3_step : ExecBlocks S I f envB3 (some id3) id2 st5 o := by
    have hgo : ∀ oB, ExecBody S I envB8 b3.body st4 oB → oB = .cont envB3 st5 := by
      intro oB hbd; rw [hbd3] at hbd
      obtain ⟨env', hbv, hrest⟩ := hbody_inst_ok hbd hagg
      have henv' := bindVals_one_insert hbv; subst henv'
      obtain ⟨env'', hbv2, hrest2⟩ := hbody_inst_ok hrest hos
      cases hbv2
      exact hbody_nil_eq hrest2
    rcases hblocks_step_noPhis hb3 hph3 hr3 with
      ⟨_, _, _, hbd, ht, hr2⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
    · cases hgo _ hbd; rw [ht3] at ht; simp only [stepTerm, Fe.Sonatina.H.TRes.goto.injEq] at ht; subst ht; exact hr2
    · cases hgo _ hbd; rw [ht3] at ht; simp only [stepTerm] at ht; cases ht
    · cases hgo _ hbd; rw [ht3] at ht; simp only [stepTerm] at ht; cases ht
    · cases hgo _ hbd
  have hkeepBuf : ∀ id, id < s.cells.size → sBuf.cells[id]? = s.cells[id]? := by
    intro id hid
    have hne : cBuf ≠ id := by simp [cBuf]; omega
    have hid0 : id < s0.cells.size := Nat.lt_trans hid hs0lt
    have hds := hckDS.2.1 id hid0 (by simp)
    simp [sBuf, hne, hds, hkeep0 id hid]
  have hb2_step : h < 2 ^ 256 ∧ ExecBlocks S I f (envB3.insert v24 (.int 256 h)) (some id2) id5 st5 o ∧
      (∀ (sliceTy : TypeId) (restK : List Frame),
        let sSliceI : InterpState := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr w.memory.size, .int 64])), tys := sBuf.tys.push sliceTy }
        ReturnsTo P (specHost regionLen creations) I gKecN #[.ref (.cell sBuf.cells.size [])] #[] restK sSliceI w3 (.int h) sSliceI w3) := by
    have hgo : ∀ oB, ExecBody S I envB3 b2.body st5 oB →
        h < 2 ^ 256 ∧ oB = .cont (envB3.insert v24 (.int 256 h)) st5 ∧
        (∀ (sliceTy : TypeId) (restK : List Frame),
          let sSliceI : InterpState := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr w.memory.size, .int 64])), tys := sBuf.tys.push sliceTy }
          ReturnsTo P (specHost regionLen creations) I gKecN #[.ref (.cell sBuf.cells.size [])] #[] restK sSliceI w3 (.int h) sSliceI w3) := by
      intro oB hbd; rw [hbd2] at hbd
      have hevK : [Fe.Sonatina.Operand.var v2].mapM (evalOp envB3) = some [.ptr objBlk 0] := by
        simp [evalOp, hv2_3]
      have hkeepSl : ∀ sliceTy id, id < s.cells.size →
          ({ sBuf with cells := sBuf.cells.push (some (.agg #[.ptr w.memory.size, .int 64])), tys := sBuf.tys.push sliceTy } : InterpState).cells[id]? = s.cells[id]? := by
        intro sliceTy id hid
        have hltB : id < sBuf.cells.size := by
          have h0 : id < s0.cells.size := Nat.lt_trans hid hs0lt
          have h1 := hckDS.1; simp [sBuf]; omega
        rw [Array.getElem?_push_lt hltB, ← Array.getElem?_eq_getElem hltB, hkeepBuf id hid]
      rcases hbody_call_step hbd hevK with ⟨_, _, _, hcallK, hbvK, hrestK⟩ | ⟨_, hcallK, _⟩
      · have hrel5_0 := StRel.cellsPush hrel5 (hkeepSl 0)
        obtain ⟨hhLt, hoK, _⟩ := keccak256_sound (regionLen := regionLen) (creations := creations)
          (s := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr w.memory.size, .int 64])), tys := sBuf.tys.push 0 })
          (c := sBuf.cells.size)
          hkecOk hrel5_0 heN rfl (by decide : 0 + 64 ≤ 64)
          (fun j hj => by simpa using hwr64 j hj) (by decide : 64 < 2 ^ 256)
          hobj5_loads.1 hobj5_loads.2.1 hobj5_loads.2.2.1 hobj5_loads.2.2.2.1 hobj5_loads.2.2.2.2
          (by simp) hcallK
        cases hoK
        have henv24 := bindVals_one_insert hbvK; subst henv24
        refine ⟨hhLt, hbody_nil_eq hrestK, fun sliceTy restK => ?_⟩
        have hrel5_Sl := StRel.cellsPush hrel5 (hkeepSl sliceTy)
        obtain ⟨_, _, hretK⟩ := keccak256_sound (regionLen := regionLen) (creations := creations)
          (s := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr w.memory.size, .int 64])), tys := sBuf.tys.push sliceTy })
          (c := sBuf.cells.size)
          hkecOk hrel5_Sl heN rfl (by decide : 0 + 64 ≤ 64)
          (fun j hj => by simpa using hwr64 j hj) (by decide : 64 < 2 ^ 256)
          hobj5_loads.1 hobj5_loads.2.1 hobj5_loads.2.2.1 hobj5_loads.2.2.2.1 hobj5_loads.2.2.2.2
          (by simp) hcallK
        exact hretK restK
      · have hrel5_0 := StRel.cellsPush hrel5 (hkeepSl 0)
        obtain ⟨_, hoK, _⟩ := keccak256_sound (regionLen := regionLen) (creations := creations)
          (s := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr w.memory.size, .int 64])), tys := sBuf.tys.push 0 })
          (c := sBuf.cells.size)
          hkecOk hrel5_0 heN rfl (by decide : 0 + 64 ≤ 64)
          (fun j hj => by simpa using hwr64 j hj) (by decide : 64 < 2 ^ 256)
          hobj5_loads.1 hobj5_loads.2.1 hobj5_loads.2.2.1 hobj5_loads.2.2.2.1 hobj5_loads.2.2.2.2
          (by simp) hcallK
        cases hoK
    rcases hblocks_step_noPhis hb2 hph2 hb3_step with
      ⟨_, _, _, hbd, ht, hr5⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
    · obtain ⟨hhLt, heq, hretK⟩ := hgo _ hbd; cases heq
      rw [ht2] at ht; simp only [stepTerm, Fe.Sonatina.H.TRes.goto.injEq] at ht; subst ht
      exact ⟨hhLt, hr5, hretK⟩
    · obtain ⟨_, heq, _⟩ := hgo _ hbd; cases heq; rw [ht2] at ht; simp only [stepTerm] at ht; cases ht
    · obtain ⟨_, heq, _⟩ := hgo _ hbd; cases heq; rw [ht2] at ht; simp only [stepTerm] at ht; cases ht
    · obtain ⟨_, heq, _⟩ := hgo _ hbd; cases heq
  obtain ⟨hhLt, hr5, hretK⟩ := hb2_step
  have hr4 : ExecBlocks S I f (envB3.insert v24 (.int 256 h)) (some id5) id4 st5 o := by
    rcases hblocks_step_noPhis hb5 hph5 hr5 with
      ⟨_, _, _, hbd, ht, hr4⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
    · rw [hbd5] at hbd; cases hbody_nil_eq hbd; rw [ht5] at ht; simp only [stepTerm, Fe.Sonatina.H.TRes.goto.injEq] at ht; subst ht; exact hr4
    · rw [hbd5] at hbd; cases hbody_nil_eq hbd; rw [ht5] at ht; simp only [stepTerm] at ht; cases ht
    · rw [hbd5] at hbd; cases hbody_nil_eq hbd; rw [ht5] at ht; simp only [stepTerm] at ht; cases ht
    · rw [hbd5] at hbd; cases hbody_nil_eq hbd
  have hoRet : o = .ret [.int 256 h] st5 := by
    have hv24 : (envB3.insert v24 (.int 256 h))[v24]? = some (.int 256 h) := Std.TreeMap.getElem?_insert_self
    rcases hblocks_step_noPhis hb4 hph4 hr4 with
      ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, hretO⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
    · rw [hbd4] at hbd; cases hbody_nil_eq hbd; rw [ht4] at ht
      simp [stepTerm, evalOp] at ht
    · rw [hbd4] at hbd; cases hbody_nil_eq hbd; rw [ht4] at ht
      simp [stepTerm, evalOp] at ht; subst ht; exact hretO
    · rw [hbd4] at hbd; cases hbody_nil_eq hbd; rw [ht4] at ht
      simp [stepTerm, evalOp] at ht
    · rw [hbd4] at hbd; cases hbody_nil_eq hbd
  exact ⟨st5, hhLt, hoRet, hretDU2, hretK, hrel5⟩

/-- Block `b7` of `mappingSlotU_exec`: `downcast_saturate(64)`, `new_uninit(64)`, `ptr`,
    `write_key`, `downcast_unchecked(32)`, `add ptr 32`, `mstore slot`, `uaddo(32, 32)`, `br`. -/
private theorem mappingSlotU_b7 {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : Fe.Sonatina.H.HFunc} {b7 : Fe.Sonatina.H.HBlock}
    {id1 id7 id8 id9 : Nat} {a0 a1 v2 v4 v6 v7 v10 v11 v12 v16 v17 v19 v20 v21 v27 : Nat}
    {keyCls : Class} {sBufTy gDownSatU gNewUninitU gPtrU gWriteKeyU gDownUnchkU : String}
    {gDownSatN gNewUninitN gPtrN gWriteKeyN gDownUnchkN : FuncId}
    {slot : Nat} {nvKey : Value} {uvKey : Fe.Sonatina.H.Val}
    {envB1 : HEnv} {st1 : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s s0 : InterpState} {w : World} {objBlk : Nat}
    {capTy sty : TypeId} {cinfo sinfo : Fe.IR.TypeInfo} {sfs : Array Fe.IR.FieldInfo} {fi : Fe.IR.FieldInfo}
    {restDS restNU restPtr restDU32 : List Frame}
    (hdsOk : downcastSatOk P S.module gDownSatU gDownSatN = true)
    (hnuOk : newUninitOk P S.module gNewUninitU gNewUninitN = true)
    (hptrOk : memBufPtrOk P S.module gPtrU gPtrN = true)
    (hwkOk : writeKey32Ok P S.module keyCls gWriteKeyU gWriteKeyN = true)
    (hduOk' : downcastUncheckedOk P S.module gDownUnchkU gDownUnchkN = true)
    (hb7 : f.block? id7 = some b7) (hph7 : b7.phis = [])
    (hbd7 : b7.body =
      [⟨[(v10, .int 256)], .base (.call gDownSatU [.var v6])⟩,
       ⟨[(v11, .struct sBufTy)], .base (.call gNewUninitU [.var v10])⟩,
       ⟨[(v12, .int 256)], .base (.call gPtrU [.var v11])⟩,
       ⟨[], .base (.call gWriteKeyU [.var v12, .var a1])⟩,
       ⟨[(v16, .int 256)], .base (.call gDownUnchkU [.var v4])⟩,
       ⟨[(v17, .int 256)], .base (.bin .add (.var v12) (.var v16))⟩,
       ⟨[], .base (.mstore (.var v17) (.var a0) (.int 256))⟩,
       ⟨[(v19, .int 256), (v20, .int 1)], .base (.ovf .uaddo (.var v4) (.imm 256 32))⟩])
    (ht7 : b7.term = .base (.br (.var v20) id9 id8))
    (hnd : [a0, a1, v2, v4, v6, v7, v10, v11, v12, v16, v17, v19, v20, v21, v27].Nodup)
    (ha0_b1 : envB1[a0]? = some (.int 256 slot))
    (ha1_b1 : envB1[a1]? = some uvKey)
    (hv4_b1 : envB1[v4]? = some (.int 256 32))
    (hv6_1 : envB1[v6]? = some (.int 256 64))
    (hslot : slot < 2 ^ 256)
    (hbud1 : st1.heapReq + align32 64 < heapBudget)
    (hs0lt : s.cells.size < s0.cells.size)
    (hs0c : s0.cells[s.cells.size]? = some none)
    (hkeep0 : ∀ id, id < s.cells.size → s0.cells[id]? = s.cells[id]?)
    (hvrKey0 : ValRel G s0 keyCls nvKey (some uvKey))
    (hcapTy : ∀ b, nBodyOf P gPtrN = some b → b.values[0]?.map (·.ty) = some capTy)
    (hcinfo : P.types[capTy]? = some cinfo) (hck : cinfo.kind = .capability .view sty)
    (hsinfo : P.types[sty]? = some sinfo) (hsk : sinfo.kind = .struct sfs) (hfi : sfs[0]? = some fi)
    (hblkNe1 : st1.blocks.size ≠ objBlk)
    (hrel1 : StRel G s w st1)
    (hobj1 : ObjBlock st1 objBlk 64)
    (hobjDisj : ∀ e ∈ G.objs, e.block ≠ objBlk)
    (hheapDisj : ∀ e ∈ G.heap, e.block ≠ objBlk)
    (hwrDisj : ∀ b lo hi, (b, lo, hi) ∈ G.written → b ≠ objBlk)
    (hr7 : ExecBlocks S I f envB1 (some id1) id7 st1 o) :
    let cBuf := s.cells.size
    ∃ (hBlk : Nat) (G3 : W) (w1 w2 w3 : World) (st4 : Fe.Sonatina.H.State) (sDS : InterpState),
      let eNew : HeapEntry := ⟨w.memory.size, 64, hBlk⟩
      let sBuf : InterpState := { sDS with cells := sDS.cells.setIfInBounds cBuf (some (.agg #[.ptr w.memory.size, .int 64, .int 64])) }
      let envB7 := ((((((envB1.insert v10 (.int 256 64)).insert v11 (.agg [.ptr hBlk 0, .int 256 64, .int 256 64])).insert v12 (.ptr hBlk 0)).insert v16 (.int 256 32)).insert v17 (.ptr hBlk 32)).insert v19 (.int 256 64)).insert v20 (.int 1 0)
      G ≤ G3 ∧ G3.spent = G.spent + 64 ∧ G3.objs = G.objs ∧
      eNew ∈ G3.heap ∧ hBlk ≠ objBlk ∧
      ObjBlock st4 objBlk 64 ∧
      (∀ e ∈ G3.objs, e.block ≠ objBlk) ∧ (∀ e ∈ G3.heap, e.block ≠ objBlk) ∧
      (∀ b lo hi, (b, lo, hi) ∈ G3.written → b ≠ objBlk) ∧
      w.memory.size + 32 < UInt256.size ∧ w.memory.size + 64 ≤ w1.memory.size ∧
      w3 = { w2 with memory := (Fe.Sem.natBytes slot 32).write 0 w2.memory (w.memory.size + 32) 32 } ∧
      CellsKeep s0.cells.size s0 sDS {} {} ∧
      ReturnsTo P (specHost regionLen creations) I gDownSatN #[.int 64] #[] restDS s0 w (.int 64) sDS w ∧
      ReturnsTo P (specHost regionLen creations) I gNewUninitN #[.int 64] #[] restNU sDS w (.agg #[.ptr w.memory.size, .int 64, .int 64]) sDS w1 ∧
      ReturnsTo P (specHost regionLen creations) I gPtrN #[.ref (.cell cBuf [])] #[] restPtr sBuf w1 (.ptr w.memory.size) sBuf w1 ∧
      (∀ restWK, ReturnsTo P (specHost regionLen creations) I gWriteKeyN #[.ptr w.memory.size, nvKey] #[] restWK sBuf w1 unitValue sBuf w2) ∧
      ReturnsTo P (specHost regionLen creations) I gDownUnchkN #[.int 32] #[] restDU32 sBuf w2 (.int 32) sBuf w2 ∧
      StRel G3 s w3 st4 ∧
      (∀ j < 64, Written G3 hBlk j) ∧
      ExecBlocks S I f envB7 (some id7) id8 st4 o := by
  intro cBuf
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hb7_step : ∃ (hBlk : Nat) (G3 : W) (w1 w2 w3 : World) (st4 : Fe.Sonatina.H.State) (sDS : InterpState),
      let eNew : HeapEntry := ⟨w.memory.size, 64, hBlk⟩
      let sBuf : InterpState := { sDS with cells := sDS.cells.setIfInBounds cBuf (some (.agg #[.ptr w.memory.size, .int 64, .int 64])) }
      let envB7 := ((((((envB1.insert v10 (.int 256 64)).insert v11 (.agg [.ptr hBlk 0, .int 256 64, .int 256 64])).insert v12 (.ptr hBlk 0)).insert v16 (.int 256 32)).insert v17 (.ptr hBlk 32)).insert v19 (.int 256 64)).insert v20 (.int 1 0)
      G ≤ G3 ∧ G3.spent = G.spent + 64 ∧ G3.objs = G.objs ∧
      eNew ∈ G3.heap ∧ hBlk ≠ objBlk ∧
      ObjBlock st4 objBlk 64 ∧
      (∀ e ∈ G3.objs, e.block ≠ objBlk) ∧ (∀ e ∈ G3.heap, e.block ≠ objBlk) ∧
      (∀ b lo hi, (b, lo, hi) ∈ G3.written → b ≠ objBlk) ∧
      w.memory.size + 32 < UInt256.size ∧ w.memory.size + 64 ≤ w1.memory.size ∧
      w3 = { w2 with memory := (Fe.Sem.natBytes slot 32).write 0 w2.memory (w.memory.size + 32) 32 } ∧
      CellsKeep s0.cells.size s0 sDS {} {} ∧
      ReturnsTo P (specHost regionLen creations) I gDownSatN #[.int 64] #[] restDS s0 w (.int 64) sDS w ∧
      ReturnsTo P (specHost regionLen creations) I gNewUninitN #[.int 64] #[] restNU sDS w (.agg #[.ptr w.memory.size, .int 64, .int 64]) sDS w1 ∧
      ReturnsTo P (specHost regionLen creations) I gPtrN #[.ref (.cell cBuf [])] #[] restPtr sBuf w1 (.ptr w.memory.size) sBuf w1 ∧
      (∀ restWK, ReturnsTo P (specHost regionLen creations) I gWriteKeyN #[.ptr w.memory.size, nvKey] #[] restWK sBuf w1 unitValue sBuf w2) ∧
      ReturnsTo P (specHost regionLen creations) I gDownUnchkN #[.int 32] #[] restDU32 sBuf w2 (.int 32) sBuf w2 ∧
      StRel G3 s w3 st4 ∧
      (∀ j < 64, Written G3 hBlk j) ∧
      ExecBlocks S I f envB7 (some id7) id8 st4 o := by
    have hgo : ∀ oB, ExecBody S I envB1 b7.body st1 oB →
        ∃ (hBlk : Nat) (G3 : W) (w1 w2 w3 : World) (st4 : Fe.Sonatina.H.State) (sDS : InterpState),
          let eNew : HeapEntry := ⟨w.memory.size, 64, hBlk⟩
          let sBuf : InterpState := { sDS with cells := sDS.cells.setIfInBounds cBuf (some (.agg #[.ptr w.memory.size, .int 64, .int 64])) }
          let envB7 := ((((((envB1.insert v10 (.int 256 64)).insert v11 (.agg [.ptr hBlk 0, .int 256 64, .int 256 64])).insert v12 (.ptr hBlk 0)).insert v16 (.int 256 32)).insert v17 (.ptr hBlk 32)).insert v19 (.int 256 64)).insert v20 (.int 1 0)
          G ≤ G3 ∧ G3.spent = G.spent + 64 ∧ G3.objs = G.objs ∧
          eNew ∈ G3.heap ∧ hBlk ≠ objBlk ∧
          ObjBlock st4 objBlk 64 ∧
          (∀ e ∈ G3.objs, e.block ≠ objBlk) ∧ (∀ e ∈ G3.heap, e.block ≠ objBlk) ∧
          (∀ b lo hi, (b, lo, hi) ∈ G3.written → b ≠ objBlk) ∧
          w.memory.size + 32 < UInt256.size ∧ w.memory.size + 64 ≤ w1.memory.size ∧
          w3 = { w2 with memory := (Fe.Sem.natBytes slot 32).write 0 w2.memory (w.memory.size + 32) 32 } ∧
          CellsKeep s0.cells.size s0 sDS {} {} ∧
          ReturnsTo P (specHost regionLen creations) I gDownSatN #[.int 64] #[] restDS s0 w (.int 64) sDS w ∧
          ReturnsTo P (specHost regionLen creations) I gNewUninitN #[.int 64] #[] restNU sDS w (.agg #[.ptr w.memory.size, .int 64, .int 64]) sDS w1 ∧
          ReturnsTo P (specHost regionLen creations) I gPtrN #[.ref (.cell cBuf [])] #[] restPtr sBuf w1 (.ptr w.memory.size) sBuf w1 ∧
          (∀ restWK, ReturnsTo P (specHost regionLen creations) I gWriteKeyN #[.ptr w.memory.size, nvKey] #[] restWK sBuf w1 unitValue sBuf w2) ∧
          ReturnsTo P (specHost regionLen creations) I gDownUnchkN #[.int 32] #[] restDU32 sBuf w2 (.int 32) sBuf w2 ∧
          StRel G3 s w3 st4 ∧
          (∀ j < 64, Written G3 hBlk j) ∧
          oB = .cont envB7 st4 := by
      intro oB hbd
      rw [hbd7] at hbd
      -- 1. downcast_saturate(v6 = 64) -> v10 = 64 (starting from s0 -> sDS)
      have hevDS : [Fe.Sonatina.Operand.var v6].mapM (evalOp envB1) = some [.int 256 64] := by
        simp [evalOp, hv6_1]
      rcases hbody_call_step hbd hevDS with ⟨_, _, _, hcallDS, hbvDS, hrestDS⟩ | ⟨_, hcallDS, _⟩
      · obtain ⟨hoDS, sDS, hckDS, hretDS⟩ := downcastSat_sound (regionLen := regionLen) (creations := creations)
          (G := {}) (s := s0) (w := w) (rest := restDS) hdsOk (by decide : 64 < 2 ^ 256) hcallDS
        cases hoDS
        have henv10 := bindVals_one_insert hbvDS; subst henv10
        let env10 := envB1.insert v10 (.int 256 64)
        have hkeepDS0 : ∀ id, id < s0.cells.size → sDS.cells[id]? = s0.cells[id]? := fun id hid =>
          hckDS.2.1 id hid (by simp)
        have hkeepDS : ∀ id, id < s.cells.size → sDS.cells[id]? = s.cells[id]? := by
          intro id hid
          have hid0 : id < s0.cells.size := Nat.lt_trans hid hs0lt
          rw [hkeepDS0 id hid0, hkeep0 id hid]
        have hrel1_DS : StRel G sDS w st1 := StRel.cellsPush hrel1 hkeepDS
        let sBuf : InterpState := { sDS with cells := sDS.cells.setIfInBounds cBuf (some (.agg #[.ptr w.memory.size, .int 64, .int 64])) }
        have hcBufLt : cBuf < sDS.cells.size := Nat.lt_of_lt_of_le hs0lt hckDS.1
        have hbufCell : sBuf.cells[cBuf]? = some (some (.agg #[.ptr w.memory.size, .int 64, .int 64])) := by
          simp [sBuf, hcBufLt]
        have hkeepBuf : ∀ id, id < s.cells.size → sBuf.cells[id]? = s.cells[id]? := by
          intro id hid
          have hne : cBuf ≠ id := by simp [cBuf]; omega
          simp [sBuf, hne, hkeepDS id hid]
        have hkeepBuf0_ne : ∀ id, id < s0.cells.size → id ≠ cBuf → sBuf.cells[id]? = s0.cells[id]? := by
          intro id hid hne
          simp [sBuf, Ne.symm hne, hkeepDS0 id hid]
        -- 2. new_uninit(v10 = 64) -> v11 = agg [.ptr hBlk 0, 64, 64]
        have hevNU : [Fe.Sonatina.Operand.var v10].mapM (evalOp env10) = some [.int 256 64] := by
          simp [evalOp, env10]
        rcases hbody_call_step hrestDS hevNU with ⟨_, st2, _, hcallNU, hbvNU, hrestNU⟩ | ⟨_, hcallNU, _⟩
        · obtain ⟨G1, w1, st2', eNew, hG1, hG1eq, hblkOld2, heAddr, heLen, heBlk, _hreq2, hoNU, hretNU, hrel2_DS⟩ :=
            newUninit_sound (regionLen := regionLen) (creations := creations) (rest := restNU)
              hnuOk hrel1_DS (by decide : 64 < 2 ^ 64) hbud1 hcallNU
          cases hoNU
          have henv11 := bindVals_one_insert hbvNU; subst henv11
          cases eNew with | mk ea el eb =>
          simp only at heAddr heLen heBlk
          subst heAddr; subst heLen; subst heBlk
          have hsp1 : G1.spent = G.spent + 64 := by rw [hG1eq]; rfl
          have hobjs1 : G1.objs = G.objs := by rw [hG1eq]
          have hrel2 : StRel G1 s w1 st2 :=
            { world := hrel2_DS.world, heap := hrel2_DS.heap,
              writtenLt := hrel2_DS.writtenLt, objWritten := hrel2_DS.objWritten,
              req := hrel2_DS.req, sum := hrel2_DS.sum,
              objs :=
                { inj := hrel2_DS.objs.inj, cellFree := hrel2_DS.objs.cellFree,
                  tyMatch := hrel2_DS.objs.tyMatch, frags := hrel2_DS.objs.frags,
                  block := hrel2_DS.objs.block,
                  cell := fun e he => by
                    have he0 : e ∈ G.objs := by rw [← hobjs1]; exact he
                    obtain ⟨x0, hx0, _⟩ := hrel1.objs.cell e he0
                    have hlt : e.cell < s.cells.size := (Array.getElem?_eq_some_iff.mp hx0).1
                    obtain ⟨x, hx, hrest⟩ := hrel2_DS.objs.cell e he
                    rw [hkeepDS e.cell hlt] at hx
                    refine ⟨x, hx, ?_⟩
                    cases x with
                    | none => exact hrest
                    | some v =>
                      obtain ⟨sz, hv, hsz, hwr, hld, hvr⟩ := hrest
                      exact ⟨sz, hv, hsz, hwr, hld, ValRel.cells _ (hrel2_DS.objs.cellFree e he) hvr⟩ } }
          have hrel2_Buf : StRel G1 sBuf w1 st2 := StRel.cellsPush hrel2 hkeepBuf
          have hblkNe : st1.blocks.size ≠ objBlk := hblkNe1
          have hobj2 : ObjBlock st2 objBlk 64 := by
            obtain ⟨mb, hmb, hmk, hmsz, hmbs, hmlt⟩ := hobj1
            have hlt : objBlk < st1.blocks.size := (Array.getElem?_eq_some_iff.mp hmb).1
            exact ⟨mb, by rw [hblkOld2 objBlk hlt]; exact hmb, hmk, hmsz, hmbs, hmlt⟩
          have hmem1 : w.memory.size + 64 ≤ w1.memory.size :=
            (hrel2.heap.inMem ⟨w.memory.size, 64, st1.blocks.size⟩ (by rw [hG1eq]; exact List.mem_cons_self)).2
          have haddr32Lt : w.memory.size + 32 < UInt256.size := by have := hrel2.heap.memLt; omega
          let env11 := env10.insert v11 (.agg [.ptr st1.blocks.size 0, .int 256 64, .int 256 64])
          -- 3. MemBuffer::ptr(v11) -> v12 = .ptr hBlk 0
          have hevPtr : [Fe.Sonatina.Operand.var v11].mapM (evalOp env11) =
              some [.agg [.ptr st1.blocks.size 0, .int 256 64, .int 256 64]] := by simp [evalOp, env11]
          rcases hbody_call_step hrestNU hevPtr with ⟨_, _, _, hcallP, hbvP, hrestP⟩ | ⟨_, hcallP, _⟩
          · obtain ⟨hoP, hretP⟩ := memBufPtr_sound (regionLen := regionLen) (creations := creations)
              (s := sBuf) (w := w1) (rest := restPtr) hptrOk hbufCell hcapTy hcinfo hck hsinfo hsk hfi hcallP
            cases hoP
            have henv12 := bindVals_one_insert hbvP; subst henv12
            let env12 := env11.insert v12 (.ptr st1.blocks.size 0)
            -- 4. write_key(v12 = .ptr hBlk 0, a1 = uvKey) -> writes [0, 32)
            have ha1_12 : env12[a1]? = some uvKey := by
              rw [insert_ne (Ne.symm hnd.2.1.2.2.2.2.2.2.1), insert_ne (Ne.symm hnd.2.1.2.2.2.2.2.1),
                insert_ne (Ne.symm hnd.2.1.2.2.2.2.1)]
              exact ha1_b1
            have hevWK : [Fe.Sonatina.Operand.var v12, .var a1].mapM (evalOp env12) =
                some [.ptr st1.blocks.size 0, uvKey] := by simp [evalOp, env12, ha1_12]
            have hvrKey_Buf : ValRel G1 sBuf keyCls nvKey (some uvKey) := by
              have hkeepSome : ∀ (c : Nat) (v : Value), s0.cells[c]? = some (some v) → sBuf.cells[c]? = some (some v) := by
                intro c v hc
                have hlt : c < s0.cells.size := (Array.getElem?_eq_some_iff.mp hc).1
                have hne : c ≠ cBuf := by
                  intro heq; subst heq; rw [hs0c] at hc; cases hc
                rw [hkeepBuf0_ne c hlt hne]; exact hc
              have hvr0' : ValRel G sBuf keyCls nvKey (some uvKey) :=
                valRel_cellsSome hkeepSome keyCls nvKey (some uvKey) hvrKey0
              exact ValRel.mono hG1 ⟨Nat.le_refl _, fun _ _ _ => rfl, fun e he _ => ⟨e, by rw [← hobjs1]; exact he, rfl⟩, fun _ _ x hx => ⟨x, hx⟩⟩ _ hvr0'
            rcases hbody_call_step hrestP hevWK with ⟨_, _, _, hcallWK, hbvWK, hrestWK⟩ | ⟨_, hcallWK, _⟩
            · obtain ⟨keyVal, hkvLt, hG2, hoWK, hretWK, hrel3_Buf, hwr0⟩ :=
                writeKey32_sound (regionLen := regionLen) (creations := creations)
                  hwkOk hvrKey_Buf hrel2_Buf (e := ⟨w.memory.size, 64, st1.blocks.size⟩)
                  (by rw [hG1eq]; exact List.mem_cons_self) rfl (by decide : 0 + 32 ≤ 64) hcallWK
              cases hoWK; cases hbvWK
              let w2 : World := { w1 with memory := (Fe.Sem.natBytes keyVal 32).write 0 w1.memory (w.memory.size + 0) 32 }
              let st3 : Fe.Sonatina.H.State := st2.write (.at st1.blocks.size 0) (Fe.Sonatina.H.Val.int 256 keyVal).cells
              let G2 : W := { G1 with written := (st1.blocks.size, 0, 32) :: G1.written }
              have hobj3 : ObjBlock st3 objBlk 64 := by
                obtain ⟨mb, hmb, hmk, hmsz, hmbs, hmlt⟩ := hobj2
                exact ⟨mb, by rw [Fe.Sonatina.H.write_blocks_get?]; simp [hmb, Ne.symm hblkNe], hmk, hmsz, hmbs, hmlt⟩
              -- 5. downcast_unchecked(v4 = 32) -> v16 = 32
              have hv4_12 : env12[v4]? = some (.int 256 32) := by
                rw [insert_ne (Ne.symm hnd.2.2.2.1.2.2.2.2.1), insert_ne (Ne.symm hnd.2.2.2.1.2.2.2.1),
                  insert_ne (Ne.symm hnd.2.2.2.1.2.2.1)]
                exact hv4_b1
              have hevDU1 : [Fe.Sonatina.Operand.var v4].mapM (evalOp env12) = some [.int 256 32] := by
                simp [evalOp, hv4_12]
              rcases hbody_call_step hrestWK hevDU1 with ⟨_, _, _, hcallDU1, hbvDU1, hrestDU1⟩ | ⟨_, hcallDU1, _⟩
              · obtain ⟨hoDU1, hretDU1⟩ := downcastUnchecked_sound (regionLen := regionLen) (creations := creations)
                  (s := sBuf) (w := w2) (rest := restDU32) hduOk' (by decide : 32 < 2 ^ 256) hcallDU1
                cases hoDU1
                have henv16 := bindVals_one_insert hbvDU1; subst henv16
                let env16 := env12.insert v16 (.int 256 32)
                -- 6. add(v12 = .ptr hBlk 0, v16 = 32) -> v17 = .ptr hBlk 32
                have hadd : stepInst S.ctx I env16 st3 (.base (.bin .add (.var v12) (.var v16))) =
                    .ok [.ptr st1.blocks.size 32] st3 := by
                  have h12' : env16[v12]? = some (.ptr st1.blocks.size 0) := by
                    rw [insert_ne (Ne.symm hnd.2.2.2.2.2.2.2.2.1.1)]; simp [env12]
                  simp [stepInst, evalOp, h12', env16, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
                    Fe.Sonatina.H.ptrBin, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits]
                obtain ⟨env17', hbv17, hrest17⟩ := hbody_inst_ok hrestDU1 hadd
                have henv17 := bindVals_one_insert hbv17; subst henv17
                let env17 := env16.insert v17 (.ptr st1.blocks.size 32)
                -- 7. mstore(v17 = .ptr hBlk 32, a0 = slot, i256) -> writes [32, 64)
                obtain ⟨hrngMS, _, _, hG3, hrel4_Buf, hwr32⟩ := StRel.mstoreWord hrel3_Buf
                  (e := ⟨w.memory.size, 64, st1.blocks.size⟩) (by simp [hG1eq]) rfl (by decide : 32 + 32 ≤ 64) hslot
                have ha0_17 : env17[a0]? = some (.int 256 slot) := by
                  rw [insert_ne (Ne.symm hnd.1.2.2.2.2.2.2.2.2.2.1), insert_ne (Ne.symm hnd.1.2.2.2.2.2.2.2.2.1),
                    insert_ne (Ne.symm hnd.1.2.2.2.2.2.2.2.1), insert_ne (Ne.symm hnd.1.2.2.2.2.2.2.1),
                    insert_ne (Ne.symm hnd.1.2.2.2.2.2.1)]
                  exact ha0_b1
                have hmsInst : stepInst S.ctx I env17 st3 (.base (.mstore (.var v17) (.var a0) (.int 256))) =
                    .ok [] (st3.write (.at st1.blocks.size 32) (Fe.Sonatina.H.Val.int 256 slot).cells) := by
                  have hmem256 : 256 ∈ Fe.Sonatina.H.widths := by decide
                  have hrngMS' : st3.range (.ptr st1.blocks.size 32) 32 = some (.at st1.blocks.size 32) := hrngMS
                  have hslot' : slot < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := hslot
                  simp [stepInst, evalOp, env17, ha0_17, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Ty.value,
                    hmem256, Fe.Sonatina.H.Val.fits, hslot', hrngMS']
                obtain ⟨envMS, hbvMS, hrestMS⟩ := hbody_inst_ok hrest17 hmsInst
                cases hbvMS
                let w3 : World := { w2 with memory := (Fe.Sem.natBytes slot 32).write 0 w2.memory (w.memory.size + 32) 32 }
                let st4 : Fe.Sonatina.H.State := st3.write (.at st1.blocks.size 32) (Fe.Sonatina.H.Val.int 256 slot).cells
                let G3 : W := { G2 with written := (st1.blocks.size, 32, 64) :: G2.written }
                have hobj4 : ObjBlock st4 objBlk 64 := by
                  obtain ⟨mb, hmb, hmk, hmsz, hmbs, hmlt⟩ := hobj3
                  exact ⟨mb, by rw [Fe.Sonatina.H.write_blocks_get?]; simp [hmb, Ne.symm hblkNe], hmk, hmsz, hmbs, hmlt⟩
                -- 8. uaddo(v4 = 32, 32) -> (v19 = 64, v20 = 0)
                have hv4_17 : env17[v4]? = some (.int 256 32) := by
                  rw [insert_ne (Ne.symm hnd.2.2.2.1.2.2.2.2.2.2.1), insert_ne (Ne.symm hnd.2.2.2.1.2.2.2.2.2.1)]
                  exact hv4_12
                have huadd2 : stepInst S.ctx I env17 st4 (.base (.ovf .uaddo (.var v4) (.imm 256 32))) =
                    .ok [.int 256 64, .int 1 0] st4 := by
                  simp [stepInst, evalOp, hv4_17, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
                    Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.OvfOp.eval, Fe.Sonatina.wrap, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.eval, Fe.Sonatina.BinOp.generic]
                obtain ⟨env20', hbv20, hrest20⟩ := hbody_inst_ok hrestMS huadd2
                have henv20 := bindVals_two_insert hbv20; subst henv20
                have hwr64 : ∀ j < 64, Written G3 st1.blocks.size j := by
                  intro j hj
                  by_cases hlt32 : j < 32
                  · have := hwr0 j hlt32; simp only [Nat.zero_add] at this
                    obtain ⟨lo, hi, hmem, h1, h2⟩ := this
                    exact ⟨lo, hi, List.mem_cons_of_mem _ hmem, h1, h2⟩
                  · have hsub : j - 32 < 32 := by omega
                    have := hwr32 (j - 32) hsub
                    rwa [show 32 + (j - 32) = j by omega] at this
                have hrel4 : StRel G3 s w3 st4 :=
                  { world := hrel4_Buf.world, heap := hrel4_Buf.heap,
                    writtenLt := hrel4_Buf.writtenLt, objWritten := hrel4_Buf.objWritten,
                    req := hrel4_Buf.req, sum := hrel4_Buf.sum,
                    objs :=
                      { inj := hrel4_Buf.objs.inj, cellFree := hrel4_Buf.objs.cellFree,
                        tyMatch := hrel4_Buf.objs.tyMatch, frags := hrel4_Buf.objs.frags,
                        block := hrel4_Buf.objs.block,
                        cell := fun e he => by
                          have he0 : e ∈ G.objs := by simp [G3, G2, hG1eq] at he; exact he
                          obtain ⟨x0, hx0, _⟩ := hrel1.objs.cell e he0
                          have hlt : e.cell < s.cells.size := (Array.getElem?_eq_some_iff.mp hx0).1
                          obtain ⟨x, hx, hrest⟩ := hrel4_Buf.objs.cell e he
                          rw [hkeepBuf e.cell hlt] at hx
                          refine ⟨x, hx, ?_⟩
                          cases x with
                          | none => exact hrest
                          | some v =>
                            obtain ⟨sz, hv, hsz, hwr, hld, hvr⟩ := hrest
                            exact ⟨sz, hv, hsz, hwr, hld, ValRel.cells _ (hrel4_Buf.objs.cellFree e he) hvr⟩ } }
                refine ⟨st1.blocks.size, G3, w1, w2, w3, st4, sDS,
                  W.le_trans hG1 (W.le_trans hG2 hG3), by simp [G3, G2, hG1eq, align32], by simp [G3, G2, hG1eq],
                  by simp [G3, G2, hG1eq], hblkNe, hobj4,
                  fun e he => by simp [G3, G2, hG1eq] at he; exact hobjDisj e he,
                  fun e he => by
                    simp [G3, G2, hG1eq] at he
                    rcases he with rfl | he'
                    · exact hblkNe
                    · exact hheapDisj e he',
                  fun b lo hi hm => by
                    simp [G3, G2, hG1eq] at hm
                    rcases hm with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | hm'
                    · exact hblkNe
                    · exact hblkNe
                    · exact hwrDisj b lo hi hm',
                  haddr32Lt, hmem1, rfl, hckDS, hretDS, hretNU, hretP,
                  fun restWK => by simpa [w2] using hretWK restWK,
                  hretDU1, hrel4, hwr64, hbody_nil_eq hrest20⟩
              · obtain ⟨hoDU1, _⟩ := downcastUnchecked_sound (regionLen := regionLen) (creations := creations)
                  (s := sBuf) (w := w2) (rest := restDU32) hduOk' (by decide : 32 < 2 ^ 256) hcallDU1
                cases hoDU1
            · obtain ⟨_, _, _, hoWK, _, _, _⟩ :=
                writeKey32_sound (regionLen := regionLen) (creations := creations)
                  hwkOk hvrKey_Buf hrel2_Buf (e := ⟨w.memory.size, 64, st1.blocks.size⟩)
                  (by rw [hG1eq]; exact List.mem_cons_self) rfl (by decide : 0 + 32 ≤ 64) hcallWK
              cases hoWK
          · obtain ⟨hoP, _⟩ := memBufPtr_sound (regionLen := regionLen) (creations := creations)
              (s := sBuf) (w := w1) (rest := restPtr) hptrOk hbufCell hcapTy hcinfo hck hsinfo hsk hfi hcallP
            cases hoP
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hoNU, _, _⟩ :=
            newUninit_sound (regionLen := regionLen) (creations := creations) (rest := restNU)
              hnuOk hrel1_DS (by decide : 64 < 2 ^ 64) hbud1 hcallNU
          cases hoNU
      · obtain ⟨hoDS, _⟩ := downcastSat_sound (regionLen := regionLen) (creations := creations)
          (G := {}) (s := s0) (w := w) (rest := restDS) hdsOk (by decide) hcallDS
        cases hoDS
    rcases hblocks_step_noPhis hb7 hph7 hr7 with
      ⟨_, _, _, hbd, ht, hr8⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
    · obtain ⟨hBlk, G3, w1, w2, w3, st4, sDS, hG, hsp, hobjs, heN, hbn, hobj4, hod, hhd, hwd,
        ha32, hm1, hw3, hckDS, hretDS, hretNU, hretP, hretWK, hretDU1, hrel4, hwr64, heq⟩ := hgo _ hbd
      cases heq
      have hv20 : (((((((envB1.insert v10 (.int 256 64)).insert v11 (.agg [.ptr hBlk 0, .int 256 64, .int 256 64])).insert v12 (.ptr hBlk 0)).insert v16 (.int 256 32)).insert v17 (.ptr hBlk 32)).insert v19 (.int 256 64)).insert v20 (.int 1 0))[v20]? = some (.int 1 0) :=
        Std.TreeMap.getElem?_insert_self
      rw [ht7] at ht
      simp only [stepTerm, evalOp, hv20, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Fe.Sonatina.H.TRes.goto.injEq] at ht
      subst ht
      exact ⟨hBlk, G3, w1, w2, w3, _, sDS, hG, hsp, hobjs, heN, hbn, hobj4, hod, hhd, hwd,
        ha32, hm1, hw3, hckDS, hretDS, hretNU, hretP, hretWK, hretDU1, hrel4, hwr64, hr8⟩
    · obtain ⟨hBlk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ := hgo _ hbd
      cases heq
      have hv20 : (((((((envB1.insert v10 (.int 256 64)).insert v11 (.agg [.ptr hBlk 0, .int 256 64, .int 256 64])).insert v12 (.ptr hBlk 0)).insert v16 (.int 256 32)).insert v17 (.ptr hBlk 32)).insert v19 (.int 256 64)).insert v20 (.int 1 0))[v20]? = some (.int 1 0) :=
        Std.TreeMap.getElem?_insert_self
      rw [ht7] at ht
      simp only [stepTerm, evalOp, hv20, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht
      cases ht
    · obtain ⟨hBlk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ := hgo _ hbd
      cases heq
      have hv20 : (((((((envB1.insert v10 (.int 256 64)).insert v11 (.agg [.ptr hBlk 0, .int 256 64, .int 256 64])).insert v12 (.ptr hBlk 0)).insert v16 (.int 256 32)).insert v17 (.ptr hBlk 32)).insert v19 (.int 256 64)).insert v20 (.int 1 0))[v20]? = some (.int 1 0) :=
        Std.TreeMap.getElem?_insert_self
      rw [ht7] at ht
      simp only [stepTerm, evalOp, hv20, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht
      cases ht
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ := hgo _ hbd
      cases heq
  exact hb7_step

/-- Helper: U-side execution of `mapping_slot<K>` starting after entry state `s0`,
    producing the exact final state, return word `h`, intermediate `sDS`, and all callee
    `ReturnsTo` witnesses (with `sBuf` and `sSlice` built non-circularly from `sDS`!). -/
private theorem mappingSlotU_exec {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {keyCls : Class} {keyIsView : Bool} {gU : String}
    {gEncN gDownSatN gNewUninitN gPtrN gWriteKeyN gDownUnchkN gKecN : FuncId}
    {slot : Nat} {nvKey : Value} {uvKey : Fe.Sonatina.H.Val}
    {G : W} {s s0 : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {capTy sty : TypeId} {cinfo sinfo : Fe.IR.TypeInfo} {sfs : Array Fe.IR.FieldInfo} {fi : Fe.IR.FieldInfo}
    {restEnc restDS restNU restPtr restDU32 restDU64 : List Frame}
    (huOk : mappingSlotUOk P S.module keyCls keyIsView gU
      gEncN gDownSatN gNewUninitN gPtrN gWriteKeyN gDownUnchkN gKecN = true)
    (hslot : slot < 2 ^ 256)
    (hs0lt : s.cells.size < s0.cells.size)
    (hs0c : s0.cells[s.cells.size]? = some none)
    (hkeep0 : ∀ id, id < s.cells.size → s0.cells[id]? = s.cells[id]?)
    (hrefKey : keyIsView = true → ∃ r, nvKey = .ref r)
    (hvrKey0 : ValRel G s0 keyCls nvKey (some uvKey))
    (hrel : StRel G s w st)
    (hbud : G.req0 + G.spent + 64 < heapBudget)
    (hcapTy : ∀ b, nBodyOf P gPtrN = some b → b.values[0]?.map (·.ty) = some capTy)
    (hcinfo : P.types[capTy]? = some cinfo) (hck : cinfo.kind = .capability .view sty)
    (hsinfo : P.types[sty]? = some sinfo) (hsk : sinfo.kind = .struct sfs) (hfi : sfs[0]? = some fi)
    (hrun : ExecFunc S I gU [.int 256 slot, uvKey] st o) :
    let cBuf := s.cells.size
    ∃ (G' : W) (w1 w2 w3 : World) (st' : Fe.Sonatina.H.State) (h : Nat) (sDS : InterpState),
      let addr := w.memory.size
      let sBuf : InterpState := { sDS with cells := sDS.cells.setIfInBounds cBuf (some (.agg #[.ptr addr, .int 64, .int 64])) }
      G ≤ G' ∧ G'.spent = G.spent + 64 ∧ G'.objs = G.objs ∧
      addr + 32 < UInt256.size ∧ addr + 64 ≤ w1.memory.size ∧
      w3 = { w2 with memory := (Fe.Sem.natBytes slot 32).write 0 w2.memory (addr + 32) 32 } ∧
      h < 2 ^ 256 ∧
      o = .ret [.int 256 h] st' ∧
      StRel G' s w3 st' ∧
      CellsKeep s0.cells.size s0 sDS {} {} ∧
      ReturnsTo P (specHost regionLen creations) I gEncN #[nvKey] #[] restEnc s0 w (.int 32) s0 w ∧
      ReturnsTo P (specHost regionLen creations) I gDownSatN #[.int 64] #[] restDS s0 w (.int 64) sDS w ∧
      ReturnsTo P (specHost regionLen creations) I gNewUninitN #[.int 64] #[] restNU sDS w (.agg #[.ptr addr, .int 64, .int 64]) sDS w1 ∧
      ReturnsTo P (specHost regionLen creations) I gPtrN #[.ref (.cell cBuf [])] #[] restPtr sBuf w1 (.ptr addr) sBuf w1 ∧
      (∀ restWK, ReturnsTo P (specHost regionLen creations) I gWriteKeyN #[.ptr addr, nvKey] #[] restWK sBuf w1 unitValue sBuf w2) ∧
      ReturnsTo P (specHost regionLen creations) I gDownUnchkN #[.int 32] #[] restDU32 sBuf w2 (.int 32) sBuf w2 ∧
      ReturnsTo P (specHost regionLen creations) I gDownUnchkN #[.int 64] #[] restDU64 sBuf w3 (.int 64) sBuf w3 ∧
      (∀ (sliceTy : TypeId) (restK : List Frame),
        let sSlice : InterpState := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr addr, .int 64])), tys := sBuf.tys.push sliceTy }
        ReturnsTo P (specHost regionLen creations) I gKecN #[.ref (.cell sBuf.cells.size [])] #[] restK sSlice w3 (.int h) sSlice w3) := by
  intro cBuf
  unfold mappingSlotUOk at huOk
  cases hf : S.module.func? gU with
  | none => simp [hf] at huOk
  | some f =>
    rw [hf] at huOk; dsimp only at huOk
    generalize hps : f.params = fps at huOk; generalize hb0 : f.blocks.head? = bh at huOk
    split at huOk; swap; · cases huOk
    rename_i a0 a1 t1 b0
    simp only [Bool.and_eq_true, List.isEmpty_iff] at huOk
    obtain ⟨hph0, hm0⟩ := huOk
    split at hm0; swap; · cases hm0
    rename_i v2 sSlice sSlice' id1 hbd0 ht0
    simp only [Bool.and_eq_true, beq_iff_eq] at hm0
    obtain ⟨⟨hsSl, hstSlice⟩, hb1m⟩ := hm0
    subst sSlice'
    split at hb1m; swap; · cases hb1m
    rename_i b1 hb1
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hb1m
    obtain ⟨hph1, hm1⟩ := hb1m
    split at hm1; swap; · cases hm1
    rename_i v4 gEncU ea1 v6 v7 oa4 bv7 id6 id7 hbd1 ht1
    simp only [Bool.and_eq_true, beq_iff_eq] at hm1
    obtain ⟨⟨⟨⟨hea1, hoa4⟩, hbv7⟩, hencOk⟩, hb7m⟩ := hm1
    subst ea1; subst oa4; subst bv7
    split at hb7m; swap; · cases hb7m
    rename_i b7 hb7
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hb7m
    obtain ⟨hph7, hm7⟩ := hb7m
    split at hm7; swap; · cases hm7
    rename_i v10 gDownSatU dsa6 v11 sBufT gNewUninitU nua10 v12 gPtrU pa11
      gWriteKeyU wkp12 wkk1 v16 gDownUnchkU du4 v17 ad12 ad16 ms17 ms0
      v19 v20 oa4' bv20 id6' id8 hbd7 ht7
    simp only [Bool.and_eq_true, beq_iff_eq] at hm7
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdsa6, hnua10⟩, hpa11⟩,
      hwkp12⟩, hwkk1⟩, hdu4⟩, had12⟩, had16⟩, hms17⟩, hms0⟩, hoa4'⟩, hbv20⟩,
      hdsOk⟩, hnuOk⟩, hptrOk⟩, hwkOk⟩, hduOk⟩, hb8m⟩ := hm7
    subst dsa6; subst nua10; subst pa11; subst wkp12; subst wkk1; subst du4
    subst ad12; subst ad16; subst ms17; subst ms0; subst oa4'; subst bv20
    split at hb8m; swap; · cases hb8m
    rename_i b8 hb8
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hb8m
    obtain ⟨hph8, hm8⟩ := hb8m
    split at hm8; swap; · cases hm8
    rename_i v21 gDownUnchkU' du19 id3 hbd8 ht8
    simp only [Bool.and_eq_true, beq_iff_eq] at hm8
    obtain ⟨⟨hdu19, hduOk'⟩, hb3m⟩ := hm8
    subst du19
    split at hb3m; swap; · cases hb3m
    rename_i b3 hb3
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hb3m
    obtain ⟨hph3, hm3⟩ := hb3m
    split at hm3; swap; · cases hm3
    rename_i v27 sSlice1 sSlice2 am12 am21 sSlice3 os2 os27 id2 hbd3 ht3
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm3
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsSl1, hsSl2⟩, hsSl3⟩, ham12⟩, ham21⟩, hos2⟩, hos27⟩, hnd⟩, hb2m⟩ := hm3
    subst sSlice1; subst sSlice2; subst sSlice3; subst am12; subst am21; subst os2; subst os27
    split at hb2m; swap; · cases hb2m
    rename_i b2 hb2
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hb2m
    obtain ⟨hph2, hm2⟩ := hb2m
    split at hm2; swap; · cases hm2
    rename_i v24 gKecU ka2 id5 hbd2 ht2
    simp only [Bool.and_eq_true, beq_iff_eq] at hm2
    obtain ⟨⟨hka2, hkecOk⟩, hb5m⟩ := hm2
    subst ka2
    split at hb5m; swap; · cases hb5m
    rename_i b5 hb5
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hb5m
    obtain ⟨⟨hph5, hbd5⟩, ht5m⟩ := hb5m
    split at ht5m; swap; · cases ht5m
    rename_i id4 ht5
    split at ht5m; swap; · cases ht5m
    rename_i b4 hb4
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at ht5m
    obtain ⟨⟨hph4, hbd4⟩, ht4⟩ := ht5m
    have hndRaw := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hszSlice : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel (.struct sSlice) = some 64 := by
      simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hstSlice]
    have hhTypeSlice : Fe.Sonatina.H.Ty.hType S.module.structs Fe.Sonatina.H.sizeFuel (.struct sSlice) = true := by
      have hw256 : 256 ∈ Fe.Sonatina.H.widths := by decide
      simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, hstSlice, hw256]
    -- Step through `hrun`
    cases hrun with
    | mk hf' hb0' hp hr =>
      rw [hf] at hf'; cases hf'
      rw [hb0] at hb0'; cases hb0'
      rw [hps] at hp
      have henv0 := bindVals_empty_two hp; subst henv0
      let env0 : HEnv := (({} : HEnv).insert a0 (.int 256 slot)).insert a1 uvKey
      let objBlk := st.blocks.size
      let envB0 := env0.insert v2 (.ptr objBlk 0)
      -- b0: obj.alloc @sSlice (64 bytes) -> v2 = .ptr objBlk 0, jump id1
      have hb0_step : ∃ (addrObj : Nat) (freshObj : List UInt8),
          Fe.Sonatina.H.AddrOk addrObj 64 ∧ freshObj.length = 64 ∧
          ExecBlocks S I f envB0 (some b0.id) id1 (st.allocObj 64 addrObj freshObj) o := by
        have hgo : ∀ oB, ExecBody S I env0 b0.body st oB →
            ∃ (addrObj : Nat) (freshObj : List UInt8),
              Fe.Sonatina.H.AddrOk addrObj 64 ∧ freshObj.length = 64 ∧
              oB = .cont envB0 (st.allocObj 64 addrObj freshObj) := by
          intro oB hbd; rw [hbd0] at hbd
          cases hbd with
          | step hi _ _ => simp [stepInst] at hi
          | exit hi => simp [stepInst] at hi
          | ub hi => simp [stepInst] at hi
          | alloca hs _ _ _ _ _ => cases hs
          | objAlloc hs hn ha hfr hbv hrest =>
            cases hs; rw [hszSlice] at hn; cases hn
            have henv := bindVals_one_insert hbv; subst henv
            exact ⟨_, _, ha, hfr, hbody_nil_eq hrest⟩
          | malloc hs _ _ _ _ _ _ _ => cases hs
          | exhausted hs _ _ _ => cases hs
          | call hs _ _ _ _ => cases hs
          | callHalt hs _ _ => cases hs
        have hb0' : f.block? b0.id = some b0 := by
          unfold Fe.Sonatina.H.HFunc.block?
          cases hbl : f.blocks with
          | nil => simp [hbl] at hb0
          | cons hd tl => simp [hbl] at hb0; subst hb0; simp
        rcases hblocks_step_noPhis hb0' hph0 hr with
          ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
        · obtain ⟨addrObj, freshObj, ha, hfr, heq⟩ := hgo _ hbd; cases heq
          rw [ht0] at ht; simp [stepTerm] at ht; subst ht; exact ⟨addrObj, freshObj, ha, hfr, hr1⟩
        · obtain ⟨_, _, _, _, heq⟩ := hgo _ hbd; cases heq; rw [ht0] at ht; simp [stepTerm] at ht
        · obtain ⟨_, _, _, _, heq⟩ := hgo _ hbd; cases heq; rw [ht0] at ht; simp [stepTerm] at ht
        · obtain ⟨_, _, _, _, heq⟩ := hgo _ hbd; cases heq
      obtain ⟨addrObj, freshObj, haObj, hfrObj, hr1⟩ := hb0_step
      let st1 := st.allocObj 64 addrObj freshObj
      obtain ⟨hrel1, hobj1, hobjDisj, hheapDisj, hwrDisj⟩ := StRel.allocTempObj hrel haObj hfrObj
      -- b1: call gEncU [a1] -> v4 = 32; uaddo v4 32 -> (v6 = 64, v7 = 0); br v7 id6 id7
      let envB1 := ((envB0.insert v4 (.int 256 32)).insert v6 (.int 256 64)).insert v7 (.int 1 0)
      have hb1_step : ReturnsTo P (specHost regionLen creations) I gEncN #[nvKey] #[] restEnc s0 w (.int 32) s0 w ∧
          ExecBlocks S I f envB1 (some id1) id7 st1 o := by
        have hgo : ∀ oB, ExecBody S I envB0 b1.body st1 oB →
            ReturnsTo P (specHost regionLen creations) I gEncN #[nvKey] #[] restEnc s0 w (.int 32) s0 w ∧
            oB = .cont envB1 st1 := by
          intro oB hbd
          rw [hbd1] at hbd
          have ha1_0 : envB0[a1]? = some uvKey := by
            rw [insert_ne (Ne.symm hnd.2.1.1)]; simp [env0]
          have hevEnc : [Fe.Sonatina.Operand.var a1].mapM (evalOp envB0) = some [uvKey] := by
            simp [evalOp, ha1_0]
          rcases hbody_call_step hbd hevEnc with ⟨_, _, _, hcall, hbv, hrest⟩ | ⟨_, hcall, _⟩
          · obtain ⟨hoEnc, hretEnc⟩ := encodedLen32_sound (regionLen := regionLen) (creations := creations)
              (s := s0) (w := w) (rest := restEnc) hencOk hrefKey hcall
            cases hoEnc
            have henv2 := bindVals_one_insert hbv; subst henv2
            have huadd : stepInst S.ctx I (envB0.insert v4 (.int 256 32)) st1
                (.base (.ovf .uaddo (.var v4) (.imm 256 32))) =
                .ok [.int 256 64, .int 1 0] st1 := by
              simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
                Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.OvfOp.eval, Fe.Sonatina.wrap, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.eval, Fe.Sonatina.BinOp.generic]
            obtain ⟨env3, hbv3, hrest3⟩ := hbody_inst_ok hrest huadd
            have henv3 := bindVals_two_insert hbv3; subst henv3
            exact ⟨hretEnc, hbody_nil_eq hrest3⟩
          · obtain ⟨hoEnc, _⟩ := encodedLen32_sound (regionLen := regionLen) (creations := creations)
              (s := s0) (w := w) (rest := restEnc) hencOk hrefKey hcall
            cases hoEnc
        rcases hblocks_step_noPhis hb1 hph1 hr1 with
          ⟨_, _, _, hbd, ht, hr7⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
        · obtain ⟨hretEnc, heq⟩ := hgo _ hbd; cases heq
          rw [ht1] at ht; simp [stepTerm, evalOp, envB1, Fe.Sonatina.H.Val.isScalar,
            Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
          subst ht; exact ⟨hretEnc, hr7⟩
        · obtain ⟨_, heq⟩ := hgo _ hbd; cases heq; rw [ht1] at ht
          simp [stepTerm, evalOp, envB1, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
        · obtain ⟨_, heq⟩ := hgo _ hbd; cases heq; rw [ht1] at ht
          simp [stepTerm, evalOp, envB1, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
        · obtain ⟨_, heq⟩ := hgo _ hbd; cases heq
      obtain ⟨hretEnc, hr7⟩ := hb1_step
      -- b7: 8 instructions
      have hbud1 : st1.heapReq + align32 64 < heapBudget := by
        have hrq : st1.heapReq ≤ G.req0 + G.spent := hrel1.req
        simp only [align32] at *; omega
      have ha0_b1 : envB1[a0]? = some (.int 256 slot) := by
        rw [insert_ne (Ne.symm hnd.1.2.2.2.2.1), insert_ne (Ne.symm hnd.1.2.2.2.1),
          insert_ne (Ne.symm hnd.1.2.2.1), insert_ne (Ne.symm hnd.1.2.1), insert_ne (Ne.symm hnd.1.1)]
        exact Std.TreeMap.getElem?_insert_self
      have ha1_b1 : envB1[a1]? = some uvKey := by
        rw [insert_ne (Ne.symm hnd.2.1.2.2.2.1), insert_ne (Ne.symm hnd.2.1.2.2.1),
          insert_ne (Ne.symm hnd.2.1.2.1), insert_ne (Ne.symm hnd.2.1.1)]
        exact Std.TreeMap.getElem?_insert_self
      have hv4_b1 : envB1[v4]? = some (.int 256 32) := by
        rw [insert_ne (Ne.symm hnd.2.2.2.1.2.1), insert_ne (Ne.symm hnd.2.2.2.1.1)]
        exact Std.TreeMap.getElem?_insert_self
      have hv6_1 : envB1[v6]? = some (.int 256 64) := by
        rw [insert_ne (Ne.symm hnd.2.2.2.2.1.1)]
        exact Std.TreeMap.getElem?_insert_self
      have hblkNe1 : st1.blocks.size ≠ objBlk := by
        simp [st1, objBlk, Fe.Sonatina.H.State.allocObj]
      have hb7_step := mappingSlotU_b7
        (regionLen := regionLen) (creations := creations) (I := I)
        (a0 := a0) (a1 := a1) (v2 := v2) (v4 := v4) (v6 := v6) (v7 := v7)
        (v21 := v21) (v27 := v27)
        (restDS := restDS) (restNU := restNU) (restPtr := restPtr) (restDU32 := restDU32)
        hdsOk hnuOk hptrOk hwkOk hduOk hb7 hph7 hbd7 ht7 hndRaw
        ha0_b1 ha1_b1 hv4_b1 hv6_1 hslot hbud1 hs0lt hs0c hkeep0 hvrKey0
        hcapTy hcinfo hck hsinfo hsk hfi hblkNe1 hrel1 hobj1 hobjDisj hheapDisj hwrDisj hr7
      obtain ⟨hBlk, G3, w1, w2, w3, st4, sDS, hG, hsp, hobjs, heN, hblkNe, hobj4, hobjDisj3, hheapDisj3, hwrDisj3,
        ha32, hm1, hw3, hckDS, hretDS, hretNU, hretP, hretWK, hretDU1, hrel4, hwr64, hr8⟩ := hb7_step
      let envB7 := ((((((envB1.insert v10 (.int 256 64)).insert v11 (.agg [.ptr hBlk 0, .int 256 64, .int 256 64])).insert v12 (.ptr hBlk 0)).insert v16 (.int 256 32)).insert v17 (.ptr hBlk 32)).insert v19 (.int 256 64)).insert v20 (.int 1 0)
      have hv19_7 : envB7[v19]? = some (.int 256 64) := by
        rw [insert_ne (Ne.symm hnd.2.2.2.2.2.2.2.2.2.2.2.1.1)]; exact Std.TreeMap.getElem?_insert_self
      have hv12_7 : envB7[v12]? = some (.ptr hBlk 0) := by
        rw [insert_ne (Ne.symm hnd.2.2.2.2.2.2.2.2.1.2.2.2.1), insert_ne (Ne.symm hnd.2.2.2.2.2.2.2.2.1.2.2.1),
          insert_ne (Ne.symm hnd.2.2.2.2.2.2.2.2.1.2.1), insert_ne (Ne.symm hnd.2.2.2.2.2.2.2.2.1.1)]
        exact Std.TreeMap.getElem?_insert_self
      have hv2_7 : envB7[v2]? = some (.ptr objBlk 0) := by
        rw [insert_ne (Ne.symm hnd.2.2.1.2.2.2.2.2.2.2.2.2.1), insert_ne (Ne.symm hnd.2.2.1.2.2.2.2.2.2.2.2.1),
          insert_ne (Ne.symm hnd.2.2.1.2.2.2.2.2.2.2.1), insert_ne (Ne.symm hnd.2.2.1.2.2.2.2.2.2.1),
          insert_ne (Ne.symm hnd.2.2.1.2.2.2.2.2.1), insert_ne (Ne.symm hnd.2.2.1.2.2.2.2.1),
          insert_ne (Ne.symm hnd.2.2.1.2.2.2.1), insert_ne (Ne.symm hnd.2.2.1.2.2.1),
          insert_ne (Ne.symm hnd.2.2.1.2.1), insert_ne (Ne.symm hnd.2.2.1.1)]
        exact Std.TreeMap.getElem?_insert_self
      obtain ⟨st5, hhLt, hoRet, hretDU2, hretK, hrel5⟩ := mappingSlotU_tail
        (regionLen := regionLen) (creations := creations) (I := I)
        (restDU64 := restDU64)
        hduOk' hkecOk hstSlice hszSlice hhTypeSlice
        hb8 hph8 hbd8 ht8 hb3 hph3 hbd3 ht3 hb2 hph2 hbd2 ht2
        hb5 hph5 hbd5 ht5 hb4 hph4 hbd4 ht4
        hv19_7 hv12_7 hv2_7
        hnd.2.2.1.2.2.2.2.2.2.2.2.2.2.1 hnd.2.2.1.2.2.2.2.2.2.2.2.2.2.2
        hnd.2.2.2.2.2.2.2.2.1.2.2.2.2.1
        hs0lt hkeep0 hckDS heN hobj4 hobjDisj3 hheapDisj3 hwrDisj3 hrel4 hwr64 hr8
      exact ⟨G3, w1, w2, w3, st5, _, sDS, hG, hsp, hobjs, ha32, hm1, hw3, hhLt, hoRet, hrel5, hckDS,
        hretEnc, hretDS, hretNU, hretP, hretWK, hretDU1, hretDU2, hretK⟩

private theorem mappingSlotOk_elim {P : Program} {U : HModule} {B : Budgets} {r : FnRec}
    {fid : FuncId} {effs : List Class} {unw : Bool}
    (hok : mappingSlotOk P U B r = true) (horig : r.origin = .body fid effs unw) :
    ∃ keyCls b,
      64 ≤ budgetOf B r.symbol ∧
      r.arity = 2 ∧
      r.ret = .word 256 false ∧
      r.params = [⟨.param 0, .word 256 false⟩, ⟨.param 1, keyCls⟩] ∧
      nBodyOf P fid = some b ∧
      mappingSlotBodyOk P U r.symbol keyCls b = true := by
  unfold mappingSlotOk at hok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hbud64, harity⟩, hretCls⟩, hpm⟩ := hok
  simp only [decide_eq_true_eq] at hbud64
  simp only [beq_iff_eq] at harity hretCls
  rw [horig] at hpm
  split at hpm
  · rename_i keyCls fid' effs' unw' hp heq
    cases heq
    cases hbN : nBodyOf P fid with
    | none => simp [hbN] at hpm
    | some b =>
      rw [hbN] at hpm
      exact ⟨keyCls, b, hbud64, harity, hretCls, hp, rfl, hpm⟩
  · cases hpm

theorem mappingSlot_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {B : Budgets} {r : FnRec} {fid : FuncId} {nparams : List Class} {unw : Bool}
    {G : W} {s : InterpState} {w : World}
    {args : Array Value} {effects : Array (Nat × Ref)} {vs : List Fe.Sonatina.H.Val}
    {hs : Fe.Sonatina.H.State} {o : FOut} {rest : List Frame}
    (hok : mappingSlotOk P S.module B r = true)
    (horig : r.origin = .body fid nparams unw)
    (hbud : G.req0 + G.spent + budgetOf B r.symbol < heapBudget)
    (hargs : ArgsRelB G s r args effects vs)
    (hrel : StRel G s w hs)
    (hrun : ExecFunc S I r.symbol vs hs o) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → False) := by
  obtain ⟨keyCls, b, hbud64, harity, hretCls, hparams, hbN, hpm⟩ := mappingSlotOk_elim hok horig
  unfold mappingSlotBodyOk at hpm
  rw [Bool.and_eq_true, Bool.and_eq_true] at hpm
  obtain ⟨⟨hvsz, hin⟩, hm⟩ := hpm
  simp only [decide_eq_true_eq] at hvsz
  cases hrt0 : b.roots[0]? with
  | none => simp [hrt0] at hm
  | some rt =>
  cases hd : b.drops with
  | none => simp [hrt0, hd] at hm
  | some d =>
  cases h0 : b.blocks[0]? with
  | none => simp [hrt0, hd, h0] at hm
  | some blk0 =>
  rw [hrt0, hd, h0] at hm; dsimp only at hm
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨hp0, hrtDrop⟩, hvals3_19⟩, hstmts⟩, hstM⟩ := hm
  simp only [Array.isEmpty_iff] at hp0
  simp only [beq_iff_eq] at hstmts
  cases hti : P.types[rt.ty]? with
  | none => simp [hti] at hrtDrop
  | some ti =>
  rw [hti] at hrtDrop; dsimp only at hrtDrop
  simp only [Bool.and_eq_true] at hrtDrop
  obtain ⟨hglue, hdiM⟩ := hrtDrop
  cases hdi : ti.dropImpl with
  | none => simp [hdi] at hdiM
  | some gDrop =>
  rw [hdi] at hdiM; dsimp only at hdiM
  cases hv3i : b.values[3]? with
  | none => simp [hv3i] at hvals3_19
  | some vi3 =>
  cases hv19i : b.values[19]? with
  | none => simp [hv3i, hv19i] at hvals3_19
  | some vi19 =>
  rw [hv3i, hv19i] at hvals3_19; dsimp only at hvals3_19
  simp only [Bool.and_eq_true] at hvals3_19
  obtain ⟨hvi3Int, hvi19Cap⟩ := hvals3_19
  cases hc19 : P.types[vi19.ty]? with
  | none => simp [hc19] at hvi19Cap
  | some ci19 =>
  rw [hc19] at hvi19Cap; dsimp only at hvi19Cap
  have h19Cap : ∃ ck19 inner19, ci19.kind = .capability ck19 inner19 := by
    cases h : ci19.kind with
    | capability ck19 inner19 => exact ⟨ck19, inner19, rfl⟩
    | _ => simp [h] at hvi19Cap
  obtain ⟨ck19, inner19, hck19⟩ := h19Cap
  split at hstM; swap; · cases hstM
  rename_i sid0 sp0 gEncN a0 e0 sid1 f1 sid2 c2 sid3 b3l b3r
    sid4 sp4 gDownSatN a4 e4 sid5 sp5 gNewUninitN a5 e5 hs0_at hs1_at hs2_at hs3_at hs4_at hs5_at
  split at hstM; swap; · cases hstM
  rename_i sid6 f6 sid7 pth7 ty7 op7 sid8 sid9 pth9 ty9 acc9
    sid10 sp10 gPtrN a10 e10 sid11 f11 hs6_at hs7_at hs8_at hs9_at hs10_at hs11_at
  split at hstM; swap; · cases hstM
  rename_i sid12 sp12 gWriteKeyN a12 e12 sid13 sp13 gDownUnchkN a13 e13
    sid14 sp14 gOffBytes a14 e14 sid15 sp15 gMstore a15 e15
    sid16 c16 sid17 b17l b17r hs12_at hs13_at hs14_at hs15_at hs16_at hs17_at
  split at hstM; swap; · cases hstM
  rename_i sid18 sp18 gDownUnchkN' a18 e18 sid19 sp19 gFromRawParts a19 e19
    sid20 pth20 ty20 acc20 sid21 sp21 gKecN a21 e21 sid22 sid23 pth23 ty23 opRet
    hs18_at hs19_at hs20_at hs21_at hs22_at hs23_at hterm0
  repeat rw [Bool.and_eq_true] at hstM
  rcases hstM with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hduEq, hty23⟩,
    he0⟩, he4⟩, he5⟩, he10⟩, he12⟩, he13⟩, he14⟩, he15⟩, he18⟩, he19⟩, he21⟩,
    hpth7⟩, hpth9⟩, hpth20⟩, hpth23⟩,
    hf1⟩, hb3l⟩, hb3r⟩, hf6⟩, hop7⟩, hf11⟩, hb17l⟩, hb17r⟩, hopRet⟩,
    hc2⟩, hc16⟩, hdropsM⟩, hargsM⟩, hbiM⟩, hhasV⟩, hfrpOk⟩,
    hbEncS⟩, hbDSS⟩, hbNUS⟩, hbPtrS⟩, hbWKS⟩, hbDUS⟩, hbFRPS⟩, hbKecS⟩, huOk⟩
  simp only [beq_iff_eq] at hduEq hty23 hf1 hb3l hb3r hf6 hop7 hf11 hb17l hb17r hopRet
  simp only [Array.isEmpty_iff] at he0 he4 he5 he10 he12 he13 he14 he15 he18 he19 he21 hpth7 hpth9 hpth20 hpth23
  subst gDownUnchkN'; subst ty23
  -- Unpack drops
  cases hdr8 : d.drops.find? (·.statement == sid8) with
  | none => simp [hdr8] at hdropsM
  | some dr8 =>
  cases hdr23 : d.drops.find? (·.statement == sid23) with
  | none => simp [hdr8, hdr23] at hdropsM
  | some dr23 =>
  rw [hdr8, hdr23] at hdropsM; dsimp only at hdropsM
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hdropsM
  obtain ⟨hdr8E, hdr23M⟩ := hdropsM
  split at hdr23M; swap; · cases hdr23M
  rename_i pt23 hpts23
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hdr23M
  obtain ⟨hpt23Fl, hpt23Pth⟩ := hdr23M
  -- Unpack call arg lists
  split at hargsM; swap; · cases hargsM
  rename_i x0 x4 x5 x10 x12a x12b x13 x14a x14b x15a x15b x18 x19a x19b x21
    ha0L ha4L ha5L ha10L ha12L ha13L ha14L ha15L ha18L ha19L ha21L
  simp only [Bool.and_eq_true, beq_iff_eq] at hargsM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx0, hx4⟩, hx5⟩, hx10⟩, hx12a⟩, hx12b⟩, hx13⟩,
    hx14a⟩, hx14b⟩, hx15a⟩, hx15b⟩, hx18⟩, hx19a⟩, hx19b⟩, hx21⟩ := hargsM
  have ha0Eq : a0 = #[x0] := by have := congrArg Array.mk ha0L; simpa using this
  have ha4Eq : a4 = #[x4] := by have := congrArg Array.mk ha4L; simpa using this
  have ha5Eq : a5 = #[x5] := by have := congrArg Array.mk ha5L; simpa using this
  have ha10Eq : a10 = #[x10] := by have := congrArg Array.mk ha10L; simpa using this
  have ha12Eq : a12 = #[x12a, x12b] := by have := congrArg Array.mk ha12L; simpa using this
  have ha13Eq : a13 = #[x13] := by have := congrArg Array.mk ha13L; simpa using this
  have ha14Eq : a14 = #[x14a, x14b] := by have := congrArg Array.mk ha14L; simpa using this
  have ha15Eq : a15 = #[x15a, x15b] := by have := congrArg Array.mk ha15L; simpa using this
  have ha18Eq : a18 = #[x18] := by have := congrArg Array.mk ha18L; simpa using this
  have ha19Eq : a19 = #[x19a, x19b] := by have := congrArg Array.mk ha19L; simpa using this
  have ha21Eq : a21 = #[x21] := by have := congrArg Array.mk ha21L; simpa using this
  -- Unpack builtins `PtrOffsetBytes` and `Mstore`
  cases hfnO : P.funcs[gOffBytes]? with
  | none => simp [hfnO] at hbiM
  | some fnO =>
  cases hfnM : P.funcs[gMstore]? with
  | none => simp [hfnO, hfnM] at hbiM
  | some fnM =>
  rw [hfnO, hfnM] at hbiM; dsimp only at hbiM
  simp only [Bool.and_eq_true] at hbiM
  obtain ⟨hOffM, hMsM⟩ := hbiM
  split at hOffM; swap; · cases hOffM
  rename_i psO resO tyArgsO hfkO
  split at hOffM; swap; · cases hOffM
  rename_i op0 op1 hpsOL
  simp only [Bool.and_eq_true] at hOffM
  obtain ⟨⟨⟨⟨hop0S, hop1S⟩, hop0Ptr⟩, hop1Int⟩, hresOPtr⟩ := hOffM
  have hpsOEq : psO = #[op0, op1] := by have := congrArg Array.mk hpsOL; simpa using this
  split at hMsM; swap; · cases hMsM
  rename_i psM resM tyArgsM hfkM
  split at hMsM; swap; · cases hMsM
  rename_i mp0 mp1 hpsML
  simp only [Bool.and_eq_true] at hMsM
  obtain ⟨⟨⟨hmp0S, hmp1S⟩, hmp0Ptr⟩, hmp1Int⟩ := hMsM
  have hpsMEq : psM = #[mp0, mp1] := by have := congrArg Array.mk hpsML; simpa using this
  -- Unpack `ArgsRelB`
  obtain ⟨har, hvlen, hpaR, _⟩ := hargs
  rw [harity] at har; rw [hparams] at hvlen
  cases args with | mk al =>
  cases al with
  | nil => simp at har
  | cons nv0 al1 =>
  cases al1 with
  | nil => simp at har
  | cons nvKeyIn al2 =>
  cases al2 with
  | cons _ _ => simp at har
  | nil =>
  cases vs with
  | nil => simp at hvlen
  | cons uv0 vs1 =>
  cases vs1 with
  | nil => simp at hvlen
  | cons uvKey vs2 =>
  cases vs2 with
  | cons _ _ => simp at hvlen
  | nil =>
  have hinp0 := hpaR 0 ⟨.param 0, .word 256 false⟩ uv0 (by simp [hparams]) rfl
  have hinp1 := hpaR 1 ⟨.param 1, keyCls⟩ uvKey (by simp [hparams]) rfl
  simp only [InputRelB, show #[nv0, nvKeyIn][0]? = some nv0 from rfl,
    show #[nv0, nvKeyIn][1]? = some nvKeyIn from rfl] at hinp0 hinp1
  obtain ⟨_, h0eq, hvr0⟩ := hinp0; cases h0eq
  obtain ⟨_, h1eq, hvrKeyIn⟩ := hinp1; cases h1eq
  cases nv0 <;> cases uv0 <;> try (simp [ValRel] at hvr0; done)
  rename_i nSlot ub0 xSlot
  simp only [ValRel, Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max,
    Fe.Sem.IntTy.pattern, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hvr0
  obtain ⟨rfl, rfl, _, hgeS, hltS⟩ := hvr0
  have hslotLt : nSlot.toNat < 2 ^ 256 := by omega
  have hslotEq : (nSlot.toNat : Int) = nSlot := by omega
  have hslotMod : (nSlot % ((2 ^ 256 : Nat) : Int)).toNat = nSlot.toNat := by
    rw [Int.emod_eq_of_lt hgeS (by omega)]
  rw [hslotMod] at hrun
  -- Enter N-side function (handles both `.ref` and non-ref `nvKeyIn` for `view`!)
  have hobjsLt : ∀ e ∈ G.objs, e.cell < s.cells.size := by
    intro e he; obtain ⟨_, hx, _⟩ := hrel.objs.cell e he
    exact (Array.getElem?_eq_some_iff.mp hx).1
  obtain ⟨rt', s0, nvKey, hrtL, hent0, ⟨rtName, hrtName⟩, hs0lt, hs0c, hkeep0, hrefKey, hvrKey0, hent⟩ :=
    enterMappingSlot_ok (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (slot := nSlot.toNat) (v1 := nvKeyIn) (uv1 := uvKey) (effects := effects)
      hbN hvrKeyIn (by cases keyCls <;> exact hin) hobjsLt
  have hrtEq : rt' = rt := by
    have := hrt0; rw [← Array.getElem?_toList, hrtL] at this; exact Option.some.inj this
  subst hrtEq
  have hnf : NoFlags b := by
    unfold mappingSlotInputsOk at hin; simp only [Bool.and_eq_true] at hin
    exact simpleNoFlags_noFlags hin.1.1.2
  obtain ⟨capTy, sty, cinfo, sinfo, sfs, fi, hcapTy, hcinfo, hck, hsinfo, hsk, hfi⟩ :=
    hasViewStructField0_spec hhasV
  let cBuf := s.cells.size
  let fr0 : Frame := ((frame0 fid b effects s.cells.size).setVal 0 (.int nSlot.toNat)).setVal 1 nvKey
  rw [ha0Eq, he0] at hs0_at
  rw [ha4Eq, he4] at hs4_at
  rw [ha5Eq, he5] at hs5_at
  rw [hpth7] at hs7_at
  rw [hpth9] at hs9_at
  rw [ha10Eq, he10] at hs10_at
  rw [ha12Eq, he12] at hs12_at
  rw [ha13Eq, he13] at hs13_at
  rw [ha14Eq, he14] at hs14_at
  rw [ha15Eq, he15] at hs15_at
  rw [ha18Eq, he18] at hs18_at
  rw [ha19Eq, he19] at hs19_at
  rw [hpth20] at hs20_at
  rw [ha21Eq, he21] at hs21_at
  rw [hpth23] at hs23_at
  let addr := w.memory.size
  let mbVal : Value := .agg #[.ptr addr, .int 64, .int 64]
  obtain ⟨fr1, hfr1⟩ : ∃ x, x = (fr0.setVal 2 (.int 32)).succ := ⟨_, rfl⟩
  obtain ⟨fr2, hfr2⟩ : ∃ x, x = (fr1.setVal 3 (.int 32)).succ := ⟨_, rfl⟩
  obtain ⟨fr3, hfr3⟩ : ∃ x, x = (fr2.setVal 4 (.int 32)).succ := ⟨_, rfl⟩
  obtain ⟨fr4, hfr4⟩ : ∃ x, x = (fr3.setVal 5 (.int 64)).succ := ⟨_, rfl⟩
  obtain ⟨fr5, hfr5⟩ : ∃ x, x = (fr4.setVal 6 (.int 64)).succ := ⟨_, rfl⟩
  obtain ⟨fr6, hfr6⟩ : ∃ x, x = (fr5.setVal 7 mbVal).succ := ⟨_, rfl⟩
  obtain ⟨fr7, hfr7⟩ : ∃ x, x = (fr6.setVal 8 mbVal).succ := ⟨_, rfl⟩
  obtain ⟨fr8, hfr8⟩ : ∃ x, x = fr7.succ := ⟨_, rfl⟩
  obtain ⟨fr9, hfr9⟩ : ∃ x, x = fr8.succ := ⟨_, rfl⟩
  obtain ⟨fr10, hfr10⟩ : ∃ x, x = (fr9.setVal 9 (.ref (.cell cBuf []))).succ := ⟨_, rfl⟩
  obtain ⟨fr11, hfr11⟩ : ∃ x, x = (fr10.setVal 10 (.ptr addr)).succ := ⟨_, rfl⟩
  obtain ⟨fr12, hfr12⟩ : ∃ x, x = (fr11.setVal 11 (.ptr addr)).succ := ⟨_, rfl⟩
  obtain ⟨fr13, hfr13⟩ : ∃ x, x = (fr12.setVal 12 unitValue).succ := ⟨_, rfl⟩
  obtain ⟨fr14, hfr14⟩ : ∃ x, x = (fr13.setVal 13 (.int 32)).succ := ⟨_, rfl⟩
  obtain ⟨fr15, hfr15⟩ : ∃ x, x = (fr14.setVal 14 (.ptr (addr + 32))).succ := ⟨_, rfl⟩
  obtain ⟨fr16, hfr16⟩ : ∃ x, x = (fr15.setVal 15 unitValue).succ := ⟨_, rfl⟩
  obtain ⟨fr17, hfr17⟩ : ∃ x, x = (fr16.setVal 16 (.int 32)).succ := ⟨_, rfl⟩
  obtain ⟨fr18, hfr18⟩ : ∃ x, x = (fr17.setVal 17 (.int 64)).succ := ⟨_, rfl⟩
  obtain ⟨fr19, hfr19⟩ : ∃ x, x = (fr18.setVal 18 (.int 64)).succ := ⟨_, rfl⟩
  obtain ⟨G', w1, w2, w3, st', h, sDS, hG, hsp, hobjs, ha32, hm1, hw3, hhLt, hoEq, hrel',
    hckDS, hretEnc, hretDS, hretNU, hretP, hretWK, hretDU1, hretDU2, hretK⟩ :=
    mappingSlotU_exec (regionLen := regionLen) (creations := creations) (s0 := s0)
      (restEnc := { fr0 with work := [], pending := some ⟨.define 2, #[]⟩ } :: rest)
      (restDS := { fr4 with work := [], pending := some ⟨.define 6, #[]⟩ } :: rest)
      (restNU := { fr5 with work := [], pending := some ⟨.define 7, #[]⟩ } :: rest)
      (restPtr := { fr10 with work := [], pending := some ⟨.define 10, #[]⟩ } :: rest)
      (restDU32 := { fr13 with work := [], pending := some ⟨.define 13, #[]⟩ } :: rest)
      (restDU64 := { fr18 with work := [], pending := some ⟨.define 18, #[]⟩ } :: rest)
      huOk hslotLt hs0lt hs0c hkeep0 hrefKey hvrKey0 hrel (by omega) hcapTy hcinfo hck hsinfo hsk hfi hrun
  constructor
  · intro vals hs' hoRet
    rw [hoEq] at hoRet; cases hoRet
    let sBuf : InterpState := { sDS with cells := sDS.cells.setIfInBounds cBuf (some mbVal) }
    have hfr0_b : fr0.body = b := rfl
    have hfr0_blk : fr0.block = 0 := hent0
    have hfr0_st : fr0.stmt = 0 := rfl
    have hfr0_w : fr0.work = [] := rfl
    have hfr0_sz : fr0.env.size = b.values.size := by simp [fr0, Frame.setVal, frame0]
    have hfr0_p : fr0.pending = none := rfl
    have hfr0_sess : fr0.sessions = #[] := rfl
    have hbrEq : b.roots = #[rt'] := by have := congrArg Array.mk hrtL; simpa using this
    have hfr0_r : fr0.roots = #[some (.cell cBuf [])] := by
      have hBase : (frame0 fid b effects cBuf).roots = #[some (.cell cBuf [])] := by
        simp [frame0, rootsFrom, rootRefAt, hrtL, hrtName]
      have h1 : ((frame0 fid b effects cBuf).setVal 0 (.int nSlot.toNat)).roots = #[some (.cell cBuf [])] :=
        setVal_roots_localSlot (by exact hbrEq) hrtName hBase
      exact setVal_roots_localSlot (by exact hbrEq) hrtName h1
    have hfr0_e0 : fr0.env[0]? = some (some (.int nSlot.toNat)) := by
      have h0 : 0 < (frame0 fid b effects cBuf).env.size := by simp only [frame0, Array.size_replicate]; exact Nat.lt_of_lt_of_le (by decide) hvsz
      rw [setVal_env_ne (by decide : 0 ≠ 1), setVal_env_self h0]
    have hfr0_e1 : fr0.env[1]? = some (some nvKey) := by
      have h1 : 1 < ((frame0 fid b effects cBuf).setVal 0 (.int nSlot.toNat)).env.size := by simp only [Frame.setVal, frame0, Array.size_setIfInBounds, Array.size_replicate]; exact Nat.lt_of_lt_of_le (by decide) hvsz
      rw [setVal_env_self h1]
    obtain ⟨hfr1_b, hfr1_blk, hfr1_st, hfr1_w, hfr1_sz, hfr1_r, hfr1_p, hfr1_sess⟩ := fr_stepVal_meta (k' := 1) hfr1 rfl hfr0_b hfr0_blk hfr0_st hfr0_sz hfr0_r hfr0_p hbrEq hrtName
    obtain ⟨hfr2_b, hfr2_blk, hfr2_st, hfr2_w, hfr2_sz, hfr2_r, hfr2_p, hfr2_sess⟩ := fr_stepVal_meta (k' := 2) hfr2 rfl hfr1_b hfr1_blk hfr1_st hfr1_sz hfr1_r hfr1_p hbrEq hrtName
    obtain ⟨hfr3_b, hfr3_blk, hfr3_st, hfr3_w, hfr3_sz, hfr3_r, hfr3_p, hfr3_sess⟩ := fr_stepVal_meta (k' := 3) hfr3 rfl hfr2_b hfr2_blk hfr2_st hfr2_sz hfr2_r hfr2_p hbrEq hrtName
    obtain ⟨hfr4_b, hfr4_blk, hfr4_st, hfr4_w, hfr4_sz, hfr4_r, hfr4_p, hfr4_sess⟩ := fr_stepVal_meta (k' := 4) hfr4 rfl hfr3_b hfr3_blk hfr3_st hfr3_sz hfr3_r hfr3_p hbrEq hrtName
    obtain ⟨hfr5_b, hfr5_blk, hfr5_st, hfr5_w, hfr5_sz, hfr5_r, hfr5_p, hfr5_sess⟩ := fr_stepVal_meta (k' := 5) hfr5 rfl hfr4_b hfr4_blk hfr4_st hfr4_sz hfr4_r hfr4_p hbrEq hrtName
    obtain ⟨hfr6_b, hfr6_blk, hfr6_st, hfr6_w, hfr6_sz, hfr6_r, hfr6_p, hfr6_sess⟩ := fr_stepVal_meta (k' := 6) hfr6 rfl hfr5_b hfr5_blk hfr5_st hfr5_sz hfr5_r hfr5_p hbrEq hrtName
    obtain ⟨hfr7_b, hfr7_blk, hfr7_st, hfr7_w, hfr7_sz, hfr7_r, hfr7_p, hfr7_sess⟩ := fr_stepVal_meta (k' := 7) hfr7 rfl hfr6_b hfr6_blk hfr6_st hfr6_sz hfr6_r hfr6_p hbrEq hrtName
    obtain ⟨hfr8_b, hfr8_blk, hfr8_st, hfr8_w, hfr8_sz, hfr8_r, hfr8_p, hfr8_sess⟩ := fr_stepSucc_meta (k' := 8) hfr8 rfl hfr7_b hfr7_blk hfr7_st hfr7_sz hfr7_r hfr7_p
    obtain ⟨hfr9_b, hfr9_blk, hfr9_st, hfr9_w, hfr9_sz, hfr9_r, hfr9_p, hfr9_sess⟩ := fr_stepSucc_meta (k' := 9) hfr9 rfl hfr8_b hfr8_blk hfr8_st hfr8_sz hfr8_r hfr8_p
    obtain ⟨hfr10_b, hfr10_blk, hfr10_st, hfr10_w, hfr10_sz, hfr10_r, hfr10_p, hfr10_sess⟩ := fr_stepVal_meta (k' := 10) hfr10 rfl hfr9_b hfr9_blk hfr9_st hfr9_sz hfr9_r hfr9_p hbrEq hrtName
    obtain ⟨hfr11_b, hfr11_blk, hfr11_st, hfr11_w, hfr11_sz, hfr11_r, hfr11_p, hfr11_sess⟩ := fr_stepVal_meta (k' := 11) hfr11 rfl hfr10_b hfr10_blk hfr10_st hfr10_sz hfr10_r hfr10_p hbrEq hrtName
    obtain ⟨hfr12_b, hfr12_blk, hfr12_st, hfr12_w, hfr12_sz, hfr12_r, hfr12_p, hfr12_sess⟩ := fr_stepVal_meta (k' := 12) hfr12 rfl hfr11_b hfr11_blk hfr11_st hfr11_sz hfr11_r hfr11_p hbrEq hrtName
    obtain ⟨hfr13_b, hfr13_blk, hfr13_st, hfr13_w, hfr13_sz, hfr13_r, hfr13_p, hfr13_sess⟩ := fr_stepVal_meta (k' := 13) hfr13 rfl hfr12_b hfr12_blk hfr12_st hfr12_sz hfr12_r hfr12_p hbrEq hrtName
    obtain ⟨hfr14_b, hfr14_blk, hfr14_st, hfr14_w, hfr14_sz, hfr14_r, hfr14_p, hfr14_sess⟩ := fr_stepVal_meta (k' := 14) hfr14 rfl hfr13_b hfr13_blk hfr13_st hfr13_sz hfr13_r hfr13_p hbrEq hrtName
    obtain ⟨hfr15_b, hfr15_blk, hfr15_st, hfr15_w, hfr15_sz, hfr15_r, hfr15_p, hfr15_sess⟩ := fr_stepVal_meta (k' := 15) hfr15 rfl hfr14_b hfr14_blk hfr14_st hfr14_sz hfr14_r hfr14_p hbrEq hrtName
    obtain ⟨hfr16_b, hfr16_blk, hfr16_st, hfr16_w, hfr16_sz, hfr16_r, hfr16_p, hfr16_sess⟩ := fr_stepVal_meta (k' := 16) hfr16 rfl hfr15_b hfr15_blk hfr15_st hfr15_sz hfr15_r hfr15_p hbrEq hrtName
    obtain ⟨hfr17_b, hfr17_blk, hfr17_st, hfr17_w, hfr17_sz, hfr17_r, hfr17_p, hfr17_sess⟩ := fr_stepVal_meta (k' := 17) hfr17 rfl hfr16_b hfr16_blk hfr16_st hfr16_sz hfr16_r hfr16_p hbrEq hrtName
    obtain ⟨hfr18_b, hfr18_blk, hfr18_st, hfr18_w, hfr18_sz, hfr18_r, hfr18_p, hfr18_sess⟩ := fr_stepVal_meta (k' := 18) hfr18 rfl hfr17_b hfr17_blk hfr17_st hfr17_sz hfr17_r hfr17_p hbrEq hrtName
    obtain ⟨hfr19_b, hfr19_blk, hfr19_st, hfr19_w, hfr19_sz, hfr19_r, hfr19_p, hfr19_sess'⟩ := fr_stepVal_meta (k' := 19) hfr19 rfl hfr18_b hfr18_blk hfr18_st hfr18_sz hfr18_r hfr18_p hbrEq hrtName
    have hfr19_sess : fr19.sessions = #[] := by
      rw [hfr19_sess', hfr18_sess, hfr17_sess, hfr16_sess, hfr15_sess, hfr14_sess, hfr13_sess, hfr12_sess,
        hfr11_sess, hfr10_sess, hfr9_sess, hfr8_sess, hfr7_sess, hfr6_sess, hfr5_sess, hfr4_sess,
        hfr3_sess, hfr2_sess, hfr1_sess, hfr0_sess]
    have h1_2 : fr1.env[2]? = some (some (.int 32)) := fr_env_self hfr1 (hfr0_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h2_3 : fr2.env[3]? = some (some (.int 32)) := fr_env_self hfr2 (hfr1_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h3_3 : fr3.env[3]? = some (some (.int 32)) := fr_env_ne hfr3 (by decide) h2_3
    have h3_4 : fr3.env[4]? = some (some (.int 32)) := fr_env_self hfr3 (hfr2_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h4_5 : fr4.env[5]? = some (some (.int 64)) := fr_env_self hfr4 (hfr3_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h5_6 : fr5.env[6]? = some (some (.int 64)) := fr_env_self hfr5 (hfr4_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h6_7 : fr6.env[7]? = some (some mbVal) := fr_env_self hfr6 (hfr5_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h7_8 : fr7.env[8]? = some (some mbVal) := fr_env_self hfr7 (hfr6_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h10_9 : fr10.env[9]? = some (some (.ref (.cell cBuf []))) := fr_env_self hfr10 (hfr9_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h11_10 : fr11.env[10]? = some (some (.ptr addr)) := fr_env_self hfr11 (hfr10_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h12_11 : fr12.env[11]? = some (some (.ptr addr)) := fr_env_self hfr12 (hfr11_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h12_1 : fr12.env[1]? = some (some nvKey) :=
      fr_env_ne hfr12 (by decide) (fr_env_ne hfr11 (by decide) (fr_env_ne hfr10 (by decide)
        (fr_env_succ hfr9 (fr_env_succ hfr8 (fr_env_ne hfr7 (by decide) (fr_env_ne hfr6 (by decide)
          (fr_env_ne hfr5 (by decide) (fr_env_ne hfr4 (by decide) (fr_env_ne hfr3 (by decide)
            (fr_env_ne hfr2 (by decide) (fr_env_ne hfr1 (by decide) hfr0_e1)))))))))))
    have h13_3 : fr13.env[3]? = some (some (.int 32)) :=
      fr_env_ne hfr13 (by decide) (fr_env_ne hfr12 (by decide) (fr_env_ne hfr11 (by decide)
        (fr_env_ne hfr10 (by decide) (fr_env_succ hfr9 (fr_env_succ hfr8 (fr_env_ne hfr7 (by decide)
          (fr_env_ne hfr6 (by decide) (fr_env_ne hfr5 (by decide) (fr_env_ne hfr4 (by decide) h3_3)))))))))
    have h14_11 : fr14.env[11]? = some (some (.ptr addr)) :=
      fr_env_ne hfr14 (by decide) (fr_env_ne hfr13 (by decide) h12_11)
    have h14_13 : fr14.env[13]? = some (some (.int 32)) := fr_env_self hfr14 (hfr13_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h15_14 : fr15.env[14]? = some (some (.ptr (addr + 32))) := fr_env_self hfr15 (hfr14_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h15_0 : fr15.env[0]? = some (some (.int nSlot.toNat)) :=
      fr_env_ne hfr15 (by decide) (fr_env_ne hfr14 (by decide) (fr_env_ne hfr13 (by decide)
        (fr_env_ne hfr12 (by decide) (fr_env_ne hfr11 (by decide) (fr_env_ne hfr10 (by decide)
          (fr_env_succ hfr9 (fr_env_succ hfr8 (fr_env_ne hfr7 (by decide) (fr_env_ne hfr6 (by decide)
            (fr_env_ne hfr5 (by decide) (fr_env_ne hfr4 (by decide) (fr_env_ne hfr3 (by decide)
              (fr_env_ne hfr2 (by decide) (fr_env_ne hfr1 (by decide) hfr0_e0))))))))))))))
    have h17_3 : fr17.env[3]? = some (some (.int 32)) :=
      fr_env_ne hfr17 (by decide) (fr_env_ne hfr16 (by decide) (fr_env_ne hfr15 (by decide)
        (fr_env_ne hfr14 (by decide) h13_3)))
    have h17_16 : fr17.env[16]? = some (some (.int 32)) := fr_env_self hfr17 (hfr16_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h18_17 : fr18.env[17]? = some (some (.int 64)) := fr_env_self hfr18 (hfr17_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have h19_11 : fr19.env[11]? = some (some (.ptr addr)) :=
      fr_env_ne hfr19 (by decide) (fr_env_ne hfr18 (by decide) (fr_env_ne hfr17 (by decide)
        (fr_env_ne hfr16 (by decide) (fr_env_ne hfr15 (by decide) h14_11))))
    have h19_18 : fr19.env[18]? = some (some (.int 64)) := fr_env_self hfr19 (hfr18_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    -- Step 0: call gEncN #[x0] -> v2 = 32
    have hS0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s0 w ⟨fr1 :: rest⟩ s0 w := by
      rw [hfr1]
      have hat : AtStmt fr0 blk0 ⟨sid0, .define 2 (.call sp0 gEncN #[x0] #[])⟩ :=
        ⟨by rw [hfr0_b]; exact hnf, by rw [hfr0_b, hfr0_blk]; exact h0, by rw [hfr0_st]; exact hs0_at, hfr0_w⟩
      have hargs0 : (#[x0] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
          (pure #[nvKey] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, pure_bind, map_pure, hx0, hfr0_e1]
      exact steps_call_body_define hat hargs0 hbEncS (hfr0_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz) hfr0_p hretEnc
    -- Step 1: forward f1 -> v3 = 32
    have hS1 : Steps P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s0 w ⟨fr2 :: rest⟩ s0 w := by
      rw [hfr2]; exact .step (step_define_forward ⟨by rw [hfr1_b]; exact hnf, by rw [hfr1_b, hfr1_blk]; exact h0, by rw [hfr1_st]; exact hs1_at, hfr1_w⟩
        (by rw [hf1]; exact h1_2) (hfr1_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)) (.refl _ _ _)
    -- Step 2: const c2 -> v4 = 32
    have hS2 : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s0 w ⟨fr3 :: rest⟩ s0 w := by
      rw [hfr3]; exact .step (step_define_const ⟨by rw [hfr2_b]; exact hnf, by rw [hfr2_b, hfr2_blk]; exact h0, by rw [hfr2_st]; exact hs2_at, hfr2_w⟩
        (evalExpr_sconstInt (by decide : 32 < 2 ^ 256) hc2) (hfr2_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)) (.refl _ _ _)
    -- Step 3: checked add v3 + v4 -> v5 = 64
    have hS3 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s0 w ⟨fr4 :: rest⟩ s0 w := by
      rw [hfr4]; exact .step (step_define_checkedAdd_u256 ⟨by rw [hfr3_b]; exact hnf, by rw [hfr3_b, hfr3_blk]; exact h0, by rw [hfr3_st]; exact hs3_at, hfr3_w⟩
        (by rw [hb3l]; exact h3_3) (by rw [hb3r]; exact h3_4)
        (by rw [hfr3_b, hb3l, hv3i]; rfl) hvi3Int (by decide : 32 + 32 < 2 ^ 256) (hfr3_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)) (.refl _ _ _)
    -- Step 4: call gDownSatN #[x4] -> v6 = 64, state s0 -> sDS
    have hS4 : Steps P (specHost regionLen creations) I ⟨fr4 :: rest⟩ s0 w ⟨fr5 :: rest⟩ sDS w := by
      rw [hfr5]
      have hat : AtStmt fr4 blk0 ⟨sid4, .define 6 (.call sp4 gDownSatN #[x4] #[])⟩ :=
        ⟨by rw [hfr4_b]; exact hnf, by rw [hfr4_b, hfr4_blk]; exact h0, by rw [hfr4_st]; exact hs4_at, hfr4_w⟩
      have hargs4 : (#[x4] : Array Fe.IR.Operand).mapM (fun o => fr4.value o.value) =
          (pure #[.int 64] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, pure_bind, map_pure, hx4, h4_5]
      exact steps_call_body_define hat hargs4 hbDSS (hfr4_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz) hfr4_p hretDS
    -- Step 5: call gNewUninitN #[x5] -> v7 = mbVal, world w -> w1
    have hS5 : Steps P (specHost regionLen creations) I ⟨fr5 :: rest⟩ sDS w ⟨fr6 :: rest⟩ sDS w1 := by
      rw [hfr6]
      have hat : AtStmt fr5 blk0 ⟨sid5, .define 7 (.call sp5 gNewUninitN #[x5] #[])⟩ :=
        ⟨by rw [hfr5_b]; exact hnf, by rw [hfr5_b, hfr5_blk]; exact h0, by rw [hfr5_st]; exact hs5_at, hfr5_w⟩
      have hargs5 : (#[x5] : Array Fe.IR.Operand).mapM (fun o => fr5.value o.value) =
          (pure #[.int 64] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, pure_bind, map_pure, hx5, h5_6]
      exact steps_call_body_define hat hargs5 hbNUS (hfr5_sz ▸ Nat.lt_of_lt_of_le (by decide) hvsz) hfr5_p hretNU
    -- Step 6: forward f6 -> v8 = mbVal
    have hS6 : Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ sDS w1 ⟨fr7 :: rest⟩ sDS w1 := by
      rw [hfr7]; exact .step (step_define_forward ⟨by rw [hfr6_b]; exact hnf, by rw [hfr6_b, hfr6_blk]; exact h0, by rw [hfr6_st]; exact hs6_at, hfr6_w⟩
        (by rw [hf6]; exact h6_7) (hfr6_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)) (.refl _ _ _)
    -- Step 7: store root 0 <- v8 = mbVal, state sDS -> sBuf
    have hcBufLt : cBuf < sDS.cells.size := Nat.lt_of_lt_of_le hs0lt hckDS.1
    have hsDS_cBuf : sDS.cells[cBuf]? = some none := by
      rw [hckDS.2.1 cBuf hs0lt (by simp)]; exact hs0c
    have hS7 : Steps P (specHost regionLen creations) I ⟨fr7 :: rest⟩ sDS w1 ⟨fr8 :: rest⟩ sBuf w1 := by
      rw [hfr8]
      have hat : AtStmt fr7 blk0 ⟨sid7, .store ⟨.root 0, #[], ty7⟩ op7⟩ :=
        ⟨by rw [hfr7_b]; exact hnf, by rw [hfr7_b, hfr7_blk]; exact h0, by rw [hfr7_st]; exact hs7_at, hfr7_w⟩
      exact steps_store_root0 (c := cBuf) hat (by rw [hfr7_b]; exact hrt0) (by rw [hfr7_r]; rfl)
        (by rw [hop7]; exact h7_8) hsDS_cBuf
    -- Step 8: drop value 7 (empty parts)
    have h7lt : 7 < b.values.size := Nat.lt_of_lt_of_le (by decide) hvsz
    have hvi7 : ∃ vi7, b.values[7]? = some vi7 := ⟨b.values[7]'h7lt, Array.getElem?_eq_getElem h7lt⟩
    obtain ⟨vi7, hvi7Eq⟩ := hvi7
    have h8_7 : fr8.env[7]? = some (some mbVal) := fr_env_succ hfr8 (fr_env_ne hfr7 (by decide) h6_7)
    have hS8 : Steps P (specHost regionLen creations) I ⟨fr8 :: rest⟩ sBuf w1 ⟨fr9 :: rest⟩ sBuf w1 := by
      rw [hfr9]; exact steps_drop_val_empty ⟨by rw [hfr8_b]; exact hnf, by rw [hfr8_b, hfr8_blk]; exact h0, by rw [hfr8_st]; exact hs8_at, hfr8_w⟩
        (by rw [hfr8_b]; exact hd) hdr8 hdr8E (by rw [hfr8_b]; exact hvi7Eq) h8_7
    -- Step 9: makeView root 0 -> v9 = .ref (.cell cBuf [])
    have hS9 : Steps P (specHost regionLen creations) I ⟨fr9 :: rest⟩ sBuf w1 ⟨fr10 :: rest⟩ sBuf w1 := by
      rw [hfr10]; exact steps_makeView_root0 ⟨by rw [hfr9_b]; exact hnf, by rw [hfr9_b, hfr9_blk]; exact h0, by rw [hfr9_st]; exact hs9_at, hfr9_w⟩
        (by rw [hfr9_b]; exact hrt0) (by rw [hfr9_r]; rfl) (hfr9_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    -- Step 10: call gPtrN #[x10] -> v10 = .ptr addr
    have hS10 : Steps P (specHost regionLen creations) I ⟨fr10 :: rest⟩ sBuf w1 ⟨fr11 :: rest⟩ sBuf w1 := by
      rw [hfr11]
      have hat : AtStmt fr10 blk0 ⟨sid10, .define 10 (.call sp10 gPtrN #[x10] #[])⟩ :=
        ⟨by rw [hfr10_b]; exact hnf, by rw [hfr10_b, hfr10_blk]; exact h0, by rw [hfr10_st]; exact hs10_at, hfr10_w⟩
      have hargs10 : (#[x10] : Array Fe.IR.Operand).mapM (fun o => fr10.value o.value) =
          (pure #[.ref (.cell cBuf [])] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, pure_bind, map_pure, hx10, h10_9]
      exact steps_call_body_define hat hargs10 hbPtrS (hfr10_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz) hfr10_p hretP
    -- Step 11: forward f11 -> v11 = .ptr addr
    have hS11 : Steps P (specHost regionLen creations) I ⟨fr11 :: rest⟩ sBuf w1 ⟨fr12 :: rest⟩ sBuf w1 := by
      rw [hfr12]; exact .step (step_define_forward ⟨by rw [hfr11_b]; exact hnf, by rw [hfr11_b, hfr11_blk]; exact h0, by rw [hfr11_st]; exact hs11_at, hfr11_w⟩
        (by rw [hf11]; exact h11_10) (hfr11_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)) (.refl _ _ _)
    -- Step 12: call gWriteKeyN #[x12a, x12b] -> v12 = unitValue, world w1 -> w2
    have hS12 : Steps P (specHost regionLen creations) I ⟨fr12 :: rest⟩ sBuf w1 ⟨fr13 :: rest⟩ sBuf w2 := by
      rw [hfr13]
      have hat : AtStmt fr12 blk0 ⟨sid12, .define 12 (.call sp12 gWriteKeyN #[x12a, x12b] #[])⟩ :=
        ⟨by rw [hfr12_b]; exact hnf, by rw [hfr12_b, hfr12_blk]; exact h0, by rw [hfr12_st]; exact hs12_at, hfr12_w⟩
      have hargs12 : (#[x12a, x12b] : Array Fe.IR.Operand).mapM (fun o => fr12.value o.value) =
          (pure #[.ptr addr, nvKey] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, pure_bind, map_pure, hx12a, hx12b, h12_11, h12_1]
      exact steps_call_body_define hat hargs12 hbWKS (hfr12_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz) hfr12_p
        (hretWK ({ fr12 with work := [], pending := some ⟨.define 12, #[]⟩ } :: rest))
    -- Step 13: call gDownUnchkN #[x13] -> v13 = 32
    have hS13 : Steps P (specHost regionLen creations) I ⟨fr13 :: rest⟩ sBuf w2 ⟨fr14 :: rest⟩ sBuf w2 := by
      rw [hfr14]
      have hat : AtStmt fr13 blk0 ⟨sid13, .define 13 (.call sp13 gDownUnchkN #[x13] #[])⟩ :=
        ⟨by rw [hfr13_b]; exact hnf, by rw [hfr13_b, hfr13_blk]; exact h0, by rw [hfr13_st]; exact hs13_at, hfr13_w⟩
      have hargs13 : (#[x13] : Array Fe.IR.Operand).mapM (fun o => fr13.value o.value) =
          (pure #[.int 32] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, pure_bind, map_pure, hx13, h13_3]
      exact steps_call_body_define hat hargs13 hbDUS (hfr13_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz) hfr13_p hretDU1
    -- Step 14: intrinsic PtrOffsetBytes(v11, v13) -> v14 = .ptr (addr + 32)
    have hS14 : Steps P (specHost regionLen creations) I ⟨fr14 :: rest⟩ sBuf w2 ⟨fr15 :: rest⟩ sBuf w2 := by
      rw [hfr15]
      have hat : AtStmt fr14 blk0 ⟨sid14, .define 14 (.call sp14 gOffBytes #[x14a, x14b] #[])⟩ :=
        ⟨by rw [hfr14_b]; exact hnf, by rw [hfr14_b, hfr14_blk]; exact h0, by rw [hfr14_st]; exact hs14_at, hfr14_w⟩
      have hargs14 : (#[x14a, x14b] : Array Fe.IR.Operand).mapM (fun o => fr14.value o.value) =
          (pure #[.ptr addr, .int 32] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, pure_bind, map_pure, hx14a, hx14b, h14_11, h14_13]
      have haddrLt : addr < 2 ^ 256 := by
        have : UInt256.size = 2 ^ 256 := by decide
        omega
      have hmod32 : (addr + 32) % 2 ^ 256 = addr + 32 := by
        have : UInt256.size = 2 ^ 256 := by decide
        exact Nat.mod_eq_of_lt (by omega)
      have hsc14 := scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
        (p0 := op0) (p1 := op1) (v0 := .ptr addr) (v1 := .int 32)
        (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h) hop0S hop1S
      have hint := intrinsic_ptrOffsetBytes (regionLen := regionLen) (creations := creations) (I := I) (tyArgs := #[])
        (s := sBuf) (w := w2) hpsOEq hop0S hop1S hop0Ptr hop1Int hresOPtr haddrLt (by decide : 32 < 2 ^ 256)
      rw [hmod32] at hint
      exact .step (step_call_builtin_define hat hargs14 hfnO hfkO
        ⟨by decide, by decide, by decide, by decide, by decide⟩ (by rw [hpsOEq]; exact hsc14) hint (hfr14_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)) (.refl _ _ _)
    -- Step 15: intrinsic Mstore(v14, v0) -> v15 = unitValue, world w2 -> w3
    have hS15 : Steps P (specHost regionLen creations) I ⟨fr15 :: rest⟩ sBuf w2 ⟨fr16 :: rest⟩ sBuf w3 := by
      rw [hfr16]
      have hat : AtStmt fr15 blk0 ⟨sid15, .define 15 (.call sp15 gMstore #[x15a, x15b] #[])⟩ :=
        ⟨by rw [hfr15_b]; exact hnf, by rw [hfr15_b, hfr15_blk]; exact h0, by rw [hfr15_st]; exact hs15_at, hfr15_w⟩
      have hargs15 : (#[x15a, x15b] : Array Fe.IR.Operand).mapM (fun o => fr15.value o.value) =
          (pure #[.ptr (addr + 32), .int nSlot.toNat] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, pure_bind, map_pure, hx15a, hx15b, h15_14, h15_0]
      have hsc15 := scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
        (p0 := mp0) (p1 := mp1) (v0 := .ptr (addr + 32)) (v1 := .int nSlot.toNat)
        (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h) hmp0S hmp1S
      have hint := intrinsic_mstore (regionLen := regionLen) (creations := creations) (I := I) (tyArgs := #[]) (res := resM)
        (s := sBuf) (w := w2) hpsMEq hmp0S hmp1S hmp0Ptr hmp1Int ha32 hslotLt
      rw [← hw3] at hint
      exact .step (step_call_builtin_define hat hargs15 hfnM hfkM
        ⟨by decide, by decide, by decide, by decide, by decide⟩ (by rw [hpsMEq]; exact hsc15) hint (hfr15_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)) (.refl _ _ _)
    -- Step 16: const c16 -> v16 = 32
    have hS16 : Steps P (specHost regionLen creations) I ⟨fr16 :: rest⟩ sBuf w3 ⟨fr17 :: rest⟩ sBuf w3 := by
      rw [hfr17]; exact .step (step_define_const ⟨by rw [hfr16_b]; exact hnf, by rw [hfr16_b, hfr16_blk]; exact h0, by rw [hfr16_st]; exact hs16_at, hfr16_w⟩
        (evalExpr_sconstInt (by decide : 32 < 2 ^ 256) hc16) (hfr16_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)) (.refl _ _ _)
    -- Step 17: checked add v3 + v16 -> v17 = 64
    have hS17 : Steps P (specHost regionLen creations) I ⟨fr17 :: rest⟩ sBuf w3 ⟨fr18 :: rest⟩ sBuf w3 := by
      rw [hfr18]; exact .step (step_define_checkedAdd_u256 ⟨by rw [hfr17_b]; exact hnf, by rw [hfr17_b, hfr17_blk]; exact h0, by rw [hfr17_st]; exact hs17_at, hfr17_w⟩
        (by rw [hb17l]; exact h17_3) (by rw [hb17r]; exact h17_16)
        (by rw [hfr17_b, hb17l, hv3i]; rfl) hvi3Int (by decide : 32 + 32 < 2 ^ 256) (hfr17_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)) (.refl _ _ _)
    -- Step 18: call gDownUnchkN #[x18] -> v18 = 64
    have hS18 : Steps P (specHost regionLen creations) I ⟨fr18 :: rest⟩ sBuf w3 ⟨fr19 :: rest⟩ sBuf w3 := by
      rw [hfr19]
      have hat : AtStmt fr18 blk0 ⟨sid18, .define 18 (.call sp18 gDownUnchkN #[x18] #[])⟩ :=
        ⟨by rw [hfr18_b]; exact hnf, by rw [hfr18_b, hfr18_blk]; exact h0, by rw [hfr18_st]; exact hs18_at, hfr18_w⟩
      have hargs18 : (#[x18] : Array Fe.IR.Operand).mapM (fun o => fr18.value o.value) =
          (pure #[.int 64] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, pure_bind, map_pure, hx18, h18_17]
      exact steps_call_body_define hat hargs18 hbDUS (hfr18_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz) hfr18_p hretDU2
    -- Step 19: projection call gFromRawParts(v11, v18) -> yields v19 = .ref (.cell cSlice []), pushes session
    obtain ⟨rtSl, susp, ⟨frSl0, hentSl, hstepsSl⟩, hslideSl⟩ :=
      fromRawPartsN_sound (regionLen := regionLen) (creations := creations) (I := I)
        (caller := { fr19 with work := [], pending := some ⟨.define 19, #[]⟩ })
        (resV := 19) (addr := addr) (len := 64) (s := sBuf) (w := w3) (rest := rest)
        hfrpOk rfl (by simp [hfr19_sess]) (by rw [show ({ fr19 with work := [], pending := some ⟨.define 19, #[]⟩ } : Frame).env.size = fr19.env.size from rfl, hfr19_sz]; exact Nat.lt_of_lt_of_le (by decide) hvsz) (by rw [hfr19_b]; exact hnf)
        ⟨blk0, ⟨sid19, .define 19 (.call sp19 gFromRawParts #[x19a, x19b] #[])⟩,
          by rw [hfr19_b, hfr19_blk]; exact h0, by rw [hfr19_st]; exact hs19_at⟩
    let cSlice := sBuf.cells.size
    let sSlice : InterpState := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr addr, .int 64])), tys := sBuf.tys.push rtSl.ty }
    obtain ⟨fr20, hfr20⟩ : ∃ x, x = ({ fr19 with work := [], pending := none, sessions := #[(19, susp, #[])] }.setVal 19 (.ref (.cell cSlice []))).succ := ⟨_, rfl⟩
    obtain ⟨hfr20_b, hfr20_blk, hfr20_st, hfr20_w, hfr20_sz, hfr20_r, hfr20_p, hfr20_sess⟩ :=
      fr_stepVal_meta (k' := 20) hfr20 rfl hfr19_b hfr19_blk hfr19_st hfr19_sz hfr19_r rfl hbrEq hrtName
    have h20_19 : fr20.env[19]? = some (some (.ref (.cell cSlice []))) :=
      fr_env_self hfr20 (hfr19_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have hS19 : Steps P (specHost regionLen creations) I ⟨fr19 :: rest⟩ sBuf w3 ⟨fr20 :: rest⟩ sSlice w3 := by
      rw [hfr20]
      have hat : AtStmt fr19 blk0 ⟨sid19, .define 19 (.call sp19 gFromRawParts #[x19a, x19b] #[])⟩ :=
        ⟨by rw [hfr19_b]; exact hnf, by rw [hfr19_b, hfr19_blk]; exact h0, by rw [hfr19_st]; exact hs19_at, hfr19_w⟩
      have hargs19 : (#[x19a, x19b] : Array Fe.IR.Operand).mapM (fun o => fr19.value o.value) =
          (pure #[.ptr addr, .int 64] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, pure_bind, map_pure, hx19a, hx19b, h19_11, h19_18]
      have hfr20Eq : ({ ({ fr19 with work := [], pending := some ⟨.define 19, #[]⟩ }) with
          pending := none, sessions := ({ fr19 with work := [], pending := some ⟨.define 19, #[]⟩ }).sessions.push (19, susp, #[]) }.setVal 19 (.ref (.cell cSlice []))).succ =
          ({ fr19 with work := [], pending := none, sessions := #[(19, susp, #[])] }.setVal 19 (.ref (.cell cSlice []))).succ := by
        simp only [hfr19_sess, Array.push_empty]
      rw [hfr20Eq] at hstepsSl
      exact steps_call_proj_yield hat hargs19 hbFRPS hentSl hstepsSl
    -- Step 20: makeView capabilityTarget 19 -> v20 = .ref (.cell cSlice [])
    obtain ⟨fr21, hfr21⟩ : ∃ x, x = (fr20.setVal 20 (.ref (.cell cSlice []))).succ := ⟨_, rfl⟩
    obtain ⟨hfr21_b, hfr21_blk, hfr21_st, hfr21_w, hfr21_sz, hfr21_r, hfr21_p, hfr21_sess'⟩ :=
      fr_stepVal_meta (k' := 21) hfr21 rfl hfr20_b hfr20_blk hfr20_st hfr20_sz hfr20_r hfr20_p hbrEq hrtName
    have hfr21_sess : fr21.sessions = #[(19, susp, #[])] := by rw [hfr21_sess', hfr20_sess]
    have h21_20 : fr21.env[20]? = some (some (.ref (.cell cSlice []))) :=
      fr_env_self hfr21 (hfr20_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have hS20 : Steps P (specHost regionLen creations) I ⟨fr20 :: rest⟩ sSlice w3 ⟨fr21 :: rest⟩ sSlice w3 := by
      rw [hfr21]
      exact steps_makeView_capTarget ⟨by rw [hfr20_b]; exact hnf, by rw [hfr20_b, hfr20_blk]; exact h0, by rw [hfr20_st]; exact hs20_at, hfr20_w⟩
        (by rw [hfr20_b]; exact hv19i) hc19 hck19 h20_19 (hfr20_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    -- Step 21: call gKecN #[x21] -> v21 = .int h
    obtain ⟨fr22, hfr22⟩ : ∃ x, x = (fr21.setVal 21 (.int h)).succ := ⟨_, rfl⟩
    obtain ⟨hfr22_b, hfr22_blk, hfr22_st, hfr22_w, hfr22_sz, hfr22_r, hfr22_p, hfr22_sess'⟩ :=
      fr_stepVal_meta (k' := 22) hfr22 rfl hfr21_b hfr21_blk hfr21_st hfr21_sz hfr21_r hfr21_p hbrEq hrtName
    have hfr22_sess : fr22.sessions = #[(19, susp, #[])] := by rw [hfr22_sess', hfr21_sess]
    have h22_21 : fr22.env[21]? = some (some (.int h)) :=
      fr_env_self hfr22 (hfr21_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz)
    have hS21 : Steps P (specHost regionLen creations) I ⟨fr21 :: rest⟩ sSlice w3 ⟨fr22 :: rest⟩ sSlice w3 := by
      rw [hfr22]
      have hat : AtStmt fr21 blk0 ⟨sid21, .define 21 (.call sp21 gKecN #[x21] #[])⟩ :=
        ⟨by rw [hfr21_b]; exact hnf, by rw [hfr21_b, hfr21_blk]; exact h0, by rw [hfr21_st]; exact hs21_at, hfr21_w⟩
      have hargs21 : (#[x21] : Array Fe.IR.Operand).mapM (fun o => fr21.value o.value) =
          (pure #[.ref (.cell cSlice [])] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, pure_bind, map_pure, hx21, h21_20]
      exact steps_call_body_define hat hargs21 hbKecS (hfr21_sz.symm ▸ Nat.lt_of_lt_of_le (by decide) hvsz) hfr21_p
        (hretK rtSl.ty ({ fr21 with work := [], pending := some ⟨.define 21, #[]⟩ } :: rest))
    -- Step 22: end 19 -> resumes `susp` and slides to fr23
    obtain ⟨fr23, hfr23⟩ : ∃ x, x = { fr22 with sessions := #[], pending := none, work := [] }.succ := ⟨_, rfl⟩
    obtain ⟨hfr23_b, hfr23_blk, hfr23_st, hfr23_w, hfr23_sz, hfr23_r, hfr23_p, _⟩ :=
      fr_stepSucc_meta (k' := 23) hfr23 rfl hfr22_b hfr22_blk hfr22_st hfr22_sz hfr22_r rfl
    have h23_21 : fr23.env[21]? = some (some (.int h)) := fr_env_succ hfr23 h22_21
    have hS22 : Steps P (specHost regionLen creations) I ⟨fr22 :: rest⟩ sSlice w3 ⟨fr23 :: rest⟩ sSlice w3 := by
      rw [hfr23]
      have hat : AtStmt fr22 blk0 ⟨sid22, .«end» 19⟩ :=
        ⟨by rw [hfr22_b]; exact hnf, by rw [hfr22_b, hfr22_blk]; exact h0, by rw [hfr22_st]; exact hs22_at, hfr22_w⟩
      have hsl := hslideSl { fr22 with sessions := #[], pending := some ⟨.slide, #[]⟩ } sSlice w3 rest
        rfl (by rw [hfr22_b]; exact hnf)
        ⟨blk0, ⟨sid22, .«end» 19⟩, by rw [hfr22_b, hfr22_blk]; exact h0, by rw [hfr22_st]; exact hs22_at⟩
      exact steps_end_session hat hfr22_sess hsl
    -- Step 23: drop root 0 -> calls MemBuffer::drop(mbVal)
    obtain ⟨fr24, hfr24⟩ : ∃ x, x = fr23.succ := ⟨_, rfl⟩
    obtain ⟨hfr24_b, hfr24_blk, hfr24_st, hfr24_w, _, _, _, _⟩ :=
      fr_stepSucc_meta (k' := 24) hfr24 rfl hfr23_b hfr23_blk hfr23_st hfr23_sz hfr23_r hfr23_p
    have h24_21 : fr24.env[21]? = some (some (.int h)) := fr_env_succ hfr24 h23_21
    have hsSlice_cBuf : sSlice.cells[cBuf]? = some (some mbVal) := by
      have hcBufLtB : cBuf < sBuf.cells.size := by simp only [sBuf, Array.size_setIfInBounds]; exact hcBufLt
      rw [show sSlice.cells[cBuf]? = sBuf.cells[cBuf]? from by
        rw [show sSlice.cells = sBuf.cells.push _ from rfl, Array.getElem?_push_lt hcBufLtB,
          Array.getElem?_eq_getElem hcBufLtB]]
      simp only [sBuf, Array.getElem?_setIfInBounds, hcBufLt, ↓reduceIte]
    have hbodyD : (nBodyOf P gDrop).isSome = true := by
      unfold memBufferDropNOk at hdiM; unfold nBodyOf
      cases hfD : P.funcs[gDrop]? with
      | none => simp [hfD] at hdiM
      | some fnD =>
        rw [hfD] at hdiM; dsimp only at hdiM ⊢
        cases hkD : fnD.kind with
        | intrinsic _ _ _ _ => rw [hkD] at hdiM; cases hdiM
        | body _ _ _ _ _ => rfl
    have haddrLt256 : addr < 2 ^ 256 := Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 32)) ha32
    have hS23 : Steps P (specHost regionLen creations) I ⟨fr23 :: rest⟩ sSlice w3 ⟨fr24 :: rest⟩ sSlice w3 := by
      rw [hfr24]; exact steps_drop_root0_call ⟨by rw [hfr23_b]; exact hnf, by rw [hfr23_b, hfr23_blk]; exact h0, by rw [hfr23_st]; exact hs23_at, hfr23_w⟩
        (by rw [hfr23_b]; exact hd) hdr23 hpts23 hpt23Fl hpt23Pth
        (by rw [hfr23_b]; exact hrt0) hrtName (by rw [hfr23_r]; rfl) hti hglue hdi hsSlice_cBuf hfr23_p hbodyD
        (memBufferDropN_sound hdiM (by decide : 64 ≠ 0) (by decide : 64 < 2 ^ 256))
    -- Compose all 24 steps + return v21
    have hAll : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s0 w ⟨fr24 :: rest⟩ sSlice w3 :=
      Steps.trans hS0 (Steps.trans hS1 (Steps.trans hS2 (Steps.trans hS3 (Steps.trans hS4
        (Steps.trans hS5 (Steps.trans hS6 (Steps.trans hS7 (Steps.trans hS8 (Steps.trans hS9
          (Steps.trans hS10 (Steps.trans hS11 (Steps.trans hS12 (Steps.trans hS13 (Steps.trans hS14
            (Steps.trans hS15 (Steps.trans hS16 (Steps.trans hS17 (Steps.trans hS18 (Steps.trans hS19
              (Steps.trans hS20 (Steps.trans hS21 (Steps.trans hS22 hS23))))))))))))))))))))))
    have hfr24_sess : fr24.sessions = #[] := by rw [hfr24, hfr23]; rfl
    have hfr24_br : fr24.borrows = #[] := by
      rw [hfr24, hfr23, hfr22, hfr21, hfr20, hfr19, hfr18, hfr17, hfr16, hfr15, hfr14, hfr13, hfr12,
          hfr11, hfr10, hfr9, hfr8, hfr7, hfr6, hfr5, hfr4, hfr3, hfr2, hfr1]
      rfl
    have hret : ReturnsTo P (specHost regionLen creations) I fid #[.int nSlot, nvKeyIn] effects rest s w (.int h) sSlice w3 := by
      rw [← hslotEq]
      refine ⟨fr0, s0, w, fr24, hent, hAll, atReturn_of (by rw [hfr24_b]; exact hnf)
        (by rw [hfr24_b, hfr24_blk]; exact h0)
        (by rw [hfr24_st]; exact Array.getElem?_eq_none (by rw [hstmts]))
        hterm0 hfr24_w hfr24_sess hfr24_br ?_⟩
      simpa [RetVal, hopRet] using h24_21
    -- CellsKeep & final StRel & ValRel
    have hkeepFinal : ∀ id, id < s.cells.size → sSlice.cells[id]? = s.cells[id]? := by
      intro id hid
      have hne : cBuf ≠ id := Nat.ne_of_gt hid
      have hid0 : id < s0.cells.size := Nat.lt_trans hid hs0lt
      have hds := hckDS.2.1 id hid0 (by simp)
      have hltDS : id < sDS.cells.size := Nat.lt_of_lt_of_le hid0 hckDS.1
      have hltB : id < sBuf.cells.size := by simp only [sBuf, Array.size_setIfInBounds]; exact hltDS
      rw [show sSlice.cells[id]? = sBuf.cells[id]? from by
        rw [show sSlice.cells = sBuf.cells.push _ from rfl, Array.getElem?_push_lt hltB,
          Array.getElem?_eq_getElem hltB]]
      rw [show sBuf.cells[id]? = sDS.cells[id]? from by
        simp only [sBuf, Array.getElem?_setIfInBounds, hne, ↓reduceIte]]
      rw [hds, hkeep0 id hid]
    have hckFinal : CellsKeep s.cells.size s sSlice G G' := by
      refine ⟨?_, fun id hid _ => hkeepFinal id hid,
        fun e he _ => ⟨e, by rw [← hobjs]; exact he, rfl⟩,
        fun id hid x hx => ⟨x, by rw [hkeepFinal id hid]; exact hx⟩⟩
      simp only [sSlice, sBuf, Array.size_push, Array.size_setIfInBounds]
      exact Nat.le_trans (Nat.le_of_lt hs0lt) (Nat.le_trans hckDS.1 (Nat.le_succ _))
    have hrelFinal : StRel G' sSlice w3 st' := StRel.cellsPush hrel' hkeepFinal
    have hvrRet : ValRel G' sSlice r.ret (.int h) (some (.int 256 h)) := by
      rw [hretCls]
      simp only [ValRel, Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max,
        Fe.Sem.IntTy.pattern, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      have hnonneg : (0 : Int) ≤ (h : Int) := Int.natCast_nonneg h
      have hlt256 : (h : Int) < ((2 ^ 256 : Nat) : Int) := Int.ofNat_lt.mpr hhLt
      have hle256 : (h : Int) ≤ (2 : Int) ^ 256 - 1 := by
        have hpow : ((2 ^ 256 : Nat) : Int) = (2 : Int) ^ 256 := by norm_cast
        exact Int.le_sub_one_of_lt (hpow ▸ hlt256)
      have hmod : ((h : Int) % ((2 ^ 256 : Nat) : Int)) = (h : Int) := Int.emod_eq_of_lt hnonneg hlt256
      exact ⟨trivial, by rw [hmod]; rfl, by decide, hnonneg, hle256⟩
    have hspLe : G'.spent ≤ G.spent + budgetOf B r.symbol := by
      rw [hsp]; exact Nat.add_le_add_left hbud64 G.spent
    exact ⟨G', .int h, sSlice, w3, hG, hspLe, hckFinal, hret, hvrRet, hrelFinal⟩
  · intro out hoHalt
    rw [hoEq] at hoHalt; cases hoHalt

end Fe.Link2
