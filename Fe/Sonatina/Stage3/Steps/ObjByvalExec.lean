import Fe.Sonatina.Stage3.Steps.ObjByvalInv

/-!
# Running the windows of the by-value object ABI (`s3/s4b`)

The statements a window is made of (`obj.alloc`, `obj.store`, `obj.load` of the output) and the runs of
a window's parts: the allocation of the hidden outputs (`exec_allocs`) and the copies of the by-value
arguments (`exec_copies`), each of which keeps the output's states related to the input's at the same
world.
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-! ## The statements a window is made of -/

theorem hstep_alloc {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {o : Nat} {T : Ty}
    {r : SRes H.Val H.State H.Outcome} (h : HStep c I env st (allocStmt o T) r) :
    ∃ (n addr : Nat) (fresh : List UInt8), H.sizeOf c.structs sizeFuel T = some n ∧ AddrOk addr n ∧
      fresh.length = n ∧ r = .ok [.ptr st.blocks.size 0] (st.allocObj n addr fresh) := by
  cases h with
  | ok hi => simp [allocStmt, H.stepInst] at hi
  | exit hi => simp [allocStmt, H.stepInst] at hi
  | ub hi => simp [allocStmt, H.stepInst] at hi
  | alloca hs => simp [allocStmt] at hs
  | objAlloc hs hn ha hf =>
    simp only [allocStmt, HInst.objAlloc.injEq] at hs
    subst hs
    exact ⟨_, _, _, hn, ha, hf, rfl⟩
  | malloc hs => simp [allocStmt] at hs
  | exhausted hs => simp [allocStmt] at hs

/-- A statement that is neither an allocation nor a `malloc` has the result `stepInst` gives. -/
theorem HStep.of_ok {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st st₁ : H.State} {s : HStmt}
    {vs : List H.Val} {r : SRes H.Val H.State H.Outcome}
    (hna : ∀ ty, s.inst ≠ .base (.alloca ty)) (hno : ∀ ty, s.inst ≠ .objAlloc ty)
    (hnm : ∀ a, s.inst ≠ .base (.malloc a))
    (hs : H.stepInst c I env st s.inst = .ok vs st₁) (h : HStep c I env st s r) :
    r = .ok vs st₁ := by
  cases h with
  | ok hi =>
    rw [hs] at hi
    cases hi
    rfl
  | exit hi => rw [hs] at hi; cases hi
  | ub hi => rw [hs] at hi; cases hi
  | alloca hs' => exact absurd hs' (hna _)
  | objAlloc hs' => exact absurd hs' (hno _)
  | malloc hs' => exact absurd hs' (hnm _)
  | exhausted hs' => exact absurd hs' (hnm _)

theorem range_ptr_zero {st : H.State} {b n : Nat} {blk : H.MemBlock} (hb : st.blocks[b]? = some blk)
    (hsz : n ≤ blk.size) (hlt : n < 2 ^ 256) (hn : n ≠ 0) : st.range (.ptr b 0) n = some (.at b 0) := by
  unfold State.range
  rw [if_neg hn]
  simp only [hb]
  rw [if_pos ⟨by simpa using hsz, by simpa using hlt⟩]

/-- A store of a value in the block `b` at the type `T`, whose size the block has: the value fits `T`
    and the block's cells are the value's. -/
theorem hstep_store {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {cc : Nat} {T : Ty}
    {v : Operand} {r : SRes H.Val H.State H.Outcome} {b n : Nat} {y : H.Val} {blk : H.MemBlock}
    (hc : env[cc]? = some (.ptr b 0)) (hv : H.evalOp env v = some y)
    (hn : H.sizeOf c.structs sizeFuel T = some n) (hn0 : n ≠ 0) (hblk : st.blocks[b]? = some blk)
    (hsz : n ≤ blk.size) (hlt : n < 2 ^ 256) (h : HStep c I env st (storeStmt cc T v) r) :
    Ty.hType c.structs sizeFuel T = true ∧ y.fitsIn c.structs T = true ∧
      r = .ok [] (st.write (.at b 0) y.cells) := by
  have hc' : H.evalOp env (.var cc) = some (.ptr b 0) := hc
  have hrange := range_ptr_zero hblk hsz hlt hn0
  have key : H.stepInst c I env st (storeStmt cc T v).inst =
      if Ty.hType c.structs sizeFuel T && y.fitsIn c.structs T then
        .ok [] (st.write (.at b 0) y.cells)
      else .stuck "a store of a type that is not a value, or of a value not of its type" := by
    simp [storeStmt, H.stepInst, hc', hv, hn, hrange, H.Val.isScalar]
  by_cases hf : (Ty.hType c.structs sizeFuel T && y.fitsIn c.structs T) = true
  · rw [if_pos hf] at key
    have := HStep.of_ok (s := storeStmt cc T v) (by simp [storeStmt]) (by simp [storeStmt])
      (by simp [storeStmt]) key h
    simp only [Bool.and_eq_true] at hf
    exact ⟨hf.1, hf.2, this⟩
  · rw [if_neg hf] at key
    cases h with
    | ok hi => rw [key] at hi; cases hi
    | exit hi => rw [key] at hi; cases hi
    | ub hi => rw [key] at hi; cases hi
    | alloca hs => simp [storeStmt] at hs
    | objAlloc hs => simp [storeStmt] at hs
    | malloc hs => simp [storeStmt] at hs
    | exhausted hs => simp [storeStmt] at hs


/-- The first statement of a run that is not a call. -/
theorem exec_cons_nocall {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}
    {env : (HLang c I).Env} {st : (HLang c I).St} {s : HStmt} {rest : List HStmt} {bo : (HLang c I).BO}
    (hnc : ∀ g as, s.inst ≠ .base (.call g as))
    (h : ExecBodyO (HLang c I) C env (s :: rest) st bo) :
    (∃ (vs : List H.Val) (st₁ : H.State) (env₁ : HEnv), HStep c I env st s (.ok vs st₁) ∧
        H.bindVals c.structs env s.dsts vs = some env₁ ∧ ExecBodyO (HLang c I) C env₁ rest st₁ bo) ∨
      ∃ x, HStep c I env st s (.halt x) ∧ bo = .halt x := by
  cases h with
  | step h hb hr => exact .inl ⟨_, _, _, h, hb, hr⟩
  | halt h => exact .inr ⟨_, h, rfl⟩
  | call hs => exact absurd (hSyn_call.mp hs) (hnc _ _)
  | callHalt hs => exact absurd (hSyn_call.mp hs) (hnc _ _)

theorem allocStmt_nocall (o : Nat) (T : Ty) : ∀ g as, (allocStmt o T).inst ≠ .base (.call g as) := by
  intro g as h; simp [allocStmt] at h

theorem storeStmt_nocall (o : Nat) (T : Ty) (v : Operand) : ∀ g as, (storeStmt o T v).inst ≠ .base (.call g as) := by
  intro g as h; simp [storeStmt] at h

theorem loadStmt_nocall (l : Nat) (T : Ty) (o : Nat) : ∀ g as, (loadStmt l T o).inst ≠ .base (.call g as) := by
  intro g as h; simp [loadStmt] at h

/-- The blocks a run of allocations made hold what a fresh object does, and the ids name them. -/
def FreshFrom (structs : List (String × List Ty)) (st₁' : H.State) (env₁' : HEnv) :
    Nat → List (Nat × Ty) → Prop
  | _, [] => True
  | b, (o, T) :: l => env₁'[o]? = some (.ptr b 0) ∧
      (∃ blk, st₁'.blocks[b]? = some blk ∧ FreshBlk structs T blk) ∧ FreshFrom structs st₁' env₁' (b + 1) l

theorem FreshBlk.of_alloc {structs : List (String × List Ty)} {T : Ty} {n addr : Nat} {fresh : List UInt8}
    (hn : H.sizeOf structs sizeFuel T = some n) (ha : AddrOk addr n) (hf : fresh.length = n) :
    FreshBlk structs T ⟨n, (fresh.map MByte.unw).toArray, addr, .obj⟩ :=
  ⟨n, hn, rfl, by simp [hf], rfl, ha, fun i h => ⟨fresh[i]'(by simpa [hf] using h), by simp⟩⟩

/-- Allocating the blocks of a list: nothing halts, and the output's states stay related. -/
theorem exec_allocs {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c I)} :
    ∀ (l : List (Nat × Ty)) (rest : List HStmt) (env' : HEnv) (st' : H.State) (bo : (HLang c I).BO),
      (l.map (·.1)).Nodup →
      ExecBodyO (HLang c I) C' env' (l.map (fun p => allocStmt p.1 p.2) ++ rest) st' bo →
      ∃ (env₁' : HEnv) (st₁' : H.State), st₁'.blocks.size = st'.blocks.size + l.length ∧
        (∀ b, b < st'.blocks.size → st₁'.blocks[b]? = st'.blocks[b]?) ∧ st₁'.world = st'.world ∧
        st₁'.heapReq = st'.heapReq ∧ (∀ x, x ∉ l.map (·.1) → env₁'[x]? = env'[x]?) ∧
        FreshFrom c.structs st₁' env₁' st'.blocks.size l ∧
        (∀ (w : InjW) (st : H.State), StRelW w st' st → StRelW w st₁' st) ∧
        ExecBodyO (HLang c I) C' env₁' rest st₁' bo
  | [], rest, env', st', bo, _, h => ⟨env', st', by simp, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl,
      trivial, fun _ _ hs => hs, by simpa using h⟩
  | (o, T) :: l, rest, env', st', bo, hnd, h => by
    simp only [List.map_cons, List.cons_append] at h
    rcases exec_cons_nocall (allocStmt_nocall o T) h with ⟨vs, st₁, env₁, hst, hbind, hrest⟩ | ⟨x, hst, rfl⟩
    · obtain ⟨n, addr, fresh, hn, ha, hf, he⟩ := hstep_alloc hst
      simp only [SRes.ok.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbind
      simp only [allocStmt, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil] at hrest
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨env₂, st₂, hsz, hold, hw, hh, henv, hfresh, hrel, hexec⟩ :=
        exec_allocs l rest _ _ bo hnd.2 hrest
      refine ⟨env₂, st₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hexec⟩
      · rw [hsz, H.allocObj_size]; simp; omega
      · intro b hb
        rw [hold b (by rw [H.allocObj_size]; omega), H.allocObj_get?, if_neg (by omega)]
      · rw [hw]; rfl
      · rw [hh]; rfl
      · intro x hx
        simp only [List.map_cons, List.mem_cons, not_or] at hx
        rw [henv x hx.2, insert_get, if_neg (fun e => hx.1 e.symm)]
      · refine ⟨?_, ⟨_, by rw [hold _ (by rw [H.allocObj_size]; omega), H.allocObj_get?, if_pos rfl],
          FreshBlk.of_alloc hn ha hf⟩, ?_⟩
        · rw [henv o (fun hm => hnd.1 hm), insert_get, if_pos rfl]
        · have : (st'.allocObj n addr fresh).blocks.size = st'.blocks.size + 1 := H.allocObj_size _ _ _ _
          rw [this] at hfresh
          exact hfresh
      · intro w st hs
        exact hrel w st (StRelW.allocObj_left hs n addr fresh).1
    · exfalso
      obtain ⟨n, addr, fresh, -, -, -, h⟩ := hstep_alloc hst
      cases h


theorem HoldsBlk.mono {structs : List (String × List Ty)} {inj inj₁ : Inj} (hle : Inj.le inj inj₁) {T : Ty}
    {a : H.Val} {blk : H.MemBlock} (h : HoldsBlk structs inj T a blk) : HoldsBlk structs inj₁ T a blk := by
  obtain ⟨n, a', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨n, a', h1, h2, h3, h4, h5, h6, h7, h8.mono hle, h9⟩

/-- A fresh block of the type, written with a value that fits it, holds the value. -/
theorem holds_of_write {structs : List (String × List Ty)} {inj : Inj} {T : Ty} {st : H.State} {b : Nat}
    {blk : H.MemBlock} {y v : H.Val} (hb : st.blocks[b]? = some blk) (hF : FreshBlk structs T blk)
    (hht : Ty.hType structs sizeFuel T = true) (hfit : y.fitsIn structs T = true) (hv : ValRel inj y v) :
    ∃ blk₁, (st.write (.at b 0) y.cells).blocks[b]? = some blk₁ ∧ HoldsBlk structs inj T v blk₁ := by
  obtain ⟨n, hn, hsz, hby, hk, hA, -⟩ := hF
  have hlen := Val.fitsIn_cells_length structs sizeFuel T y n hht hn hfit
  refine ⟨{ blk with bytes := y.cells.zipIdx.foldl (fun a (c, i) => a.set! (0 + i) c) blk.bytes }, ?_, ?_⟩
  · rw [H.write_blocks_get?, hb]
    simp
  · refine ⟨n, y, hn, hht, hsz, ?_, hk, hA, hfit, hv, fun i hi => ?_⟩
    · show (y.cells.zipIdx.foldl (fun a (c, i) => a.set! (0 + i) c) blk.bytes).size = n
      rw [H.foldl_set_size, hby]
    · show (y.cells.zipIdx.foldl (fun a (c, i) => a.set! (0 + i) c) blk.bytes).getD i (.byte 0) = _
      rw [H.foldl_set_getD 0 (.byte 0) y.cells 0 blk.bytes i]
      rw [if_pos ⟨by omega, by omega⟩]
      have hc : y.cells[i]? = some (y.cells[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simp [List.getD_eq_getElem?_getD, hc]


theorem evalOp_agree {e₁ e₂ : HEnv} {o : Operand} (h : ∀ x ∈ o.ids, e₁[x]? = e₂[x]?) :
    H.evalOp e₁ o = H.evalOp e₂ o := by
  cases o with
  | var x => exact h x (by simp [Operand.ids])
  | imm _ _ => rfl

theorem StRelW.map_none_ge {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {b : Nat}
    (hb : st'.blocks.size ≤ b) : w.inj.map b = none := by
  cases h : w.inj.map b with
  | none => rfl
  | some x => exact absurd (hs.base.lt_left h) (by omega)

theorem StRelW.priv_none_ge {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {b : Nat}
    (hb : st'.blocks.size ≤ b) : w.priv b = none := by
  cases h : w.priv b with
  | none => rfl
  | some blk =>
    have := (hs.priv_ok h).2
    rw [Array.getElem?_eq_none hb] at this
    cases this

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {ys : List β}, List.Forall₂ R l ys → (∀ a ∈ l, ∀ b, R a b → S a b) →
      List.Forall₂ S l ys
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hm => .cons (hm _ (List.mem_cons_self ..) _ h)
      (forall₂_imp_mem hs fun a ha b hb => hm a (List.mem_cons_of_mem _ ha) b hb)

/-- The by-value copies of a call: a block for each, the pointers to them as the callee's arguments. -/
theorem exec_copies {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c I)} (rn : Operand → Operand) :
    ∀ (l : List (Operand × ArgMode)) (cs : List Nat) (ss : List HStmt) (as : List Operand)
      (ys vs : List H.Val) (rest : List HStmt) (env' : HEnv) (st' : H.State) (bo : (HLang c I).BO)
      (w : InjW) (st : H.State),
      copyStmts rn l cs = some (ss, as) → cs.Nodup → (∀ p ∈ l, ∀ x ∈ (rn p.1).ids, x ∉ cs) →
      (∀ p ∈ l, ∀ T, p.2 = .byval T → ∃ n, H.sizeOf c.structs sizeFuel T = some n ∧ 0 < n ∧
        Ty.hType c.structs sizeFuel T = true) →
      List.Forall₂ (fun p y => H.evalOp env' (rn p.1) = some y) l ys →
      List.Forall₂ (ValRel w.inj) ys vs → StRelW w st' st →
      ExecBodyO (HLang c I) C' env' (ss ++ rest) st' bo →
      ∃ (env₁' : HEnv) (st₁' : H.State) (vs' : List H.Val) (bs : List Nat),
        st'.blocks.size ≤ st₁'.blocks.size ∧ (∀ b, b < st'.blocks.size → st₁'.blocks[b]? = st'.blocks[b]?) ∧
        st₁'.world = st'.world ∧ st₁'.heapReq = st'.heapReq ∧ (∀ x, x ∉ cs → env₁'[x]? = env'[x]?) ∧
        StRelW w st₁' st ∧ as.mapM (H.evalOp env₁') = some vs' ∧
        ArgsRel c.structs w st₁' (l.map (·.2)) vs' vs bs ∧
        (∀ b ∈ bs, st'.blocks.size ≤ b ∧ b < st₁'.blocks.size) ∧ bs.Nodup ∧
        ExecBodyO (HLang c I) C' env₁' rest st₁' bo
  | [], cs, ss, as, ys, vs, rest, env', st', bo, w, st, hcp, hcs, hfr, hpos, hys, hvs, hs, h => by
    cases cs with
    | cons _ _ => simp [copyStmts] at hcp
    | nil =>
      simp only [copyStmts, Option.some.injEq, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      cases hys; cases hvs
      exact ⟨env', st', [], [], Nat.le_refl _, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl, hs,
        by simp, .nil, by simp, List.nodup_nil, by simpa using h⟩
  | (a, .direct T) :: l, cs, ss, as, ys, vs, rest, env', st', bo, w, st, hcp, hcs, hfr, hpos, hys, hvs, hs, h => by
    simp only [copyStmts, Option.map_eq_some_iff, Prod.exists] at hcp
    obtain ⟨ss', as', hcp', hss⟩ := hcp
    simp only [Prod.mk.injEq] at hss
    obtain ⟨rfl, rfl⟩ := hss
    cases ys with
    | nil => cases hys
    | cons y ys' =>
    cases vs with
    | nil => cases hvs
    | cons v vs₀ =>
    obtain ⟨hy, hys'⟩ := List.forall₂_cons.mp hys
    obtain ⟨hv, hvs'⟩ := List.forall₂_cons.mp hvs
    obtain ⟨env₁, st₁, vs'', bs, hsz, hold, hw, hh, henv, hrel, hmap, hargs, hbs, hnd, hexec⟩ :=
      exec_copies rn l cs ss' as' ys' vs₀ rest env' st' bo w st hcp' hcs
        (fun p hp => hfr p (List.mem_cons_of_mem _ hp))
        (fun p hp T hT => hpos p (List.mem_cons_of_mem _ hp) T hT) hys' hvs' hs h
    refine ⟨env₁, st₁, y :: vs'', bs, hsz, hold, hw, hh, henv, hrel, ?_, ?_, hbs, hnd, hexec⟩
    · simp only [List.mapM_cons, hmap]
      have : H.evalOp env₁ (rn a) = H.evalOp env' (rn a) :=
        evalOp_agree fun x hx => henv x (hfr (a, .direct T) (List.mem_cons_self ..) x hx)
      rw [this]
      simp only [List.map_cons] at hy
      rw [hy]
      rfl
    · exact .direct hv hargs
  | (a, .byval T) :: l, cs, ss, as, ys, vs, rest, env', st', bo, w, st, hcp, hcs, hfr, hpos, hys, hvs, hs, h => by
    cases cs with
    | nil => simp [copyStmts] at hcp
    | cons c₀ cs₀ =>
    simp only [copyStmts, Option.map_eq_some_iff, Prod.exists] at hcp
    obtain ⟨ss', as', hcp', hss⟩ := hcp
    simp only [Prod.mk.injEq] at hss
    obtain ⟨rfl, rfl⟩ := hss
    cases ys with
    | nil => cases hys
    | cons y ys' =>
    cases vs with
    | nil => cases hvs
    | cons v vs₀ =>
    obtain ⟨hy, hys'⟩ := List.forall₂_cons.mp hys
    obtain ⟨hv, hvs'⟩ := List.forall₂_cons.mp hvs
    simp only [List.cons_append] at h
    rcases exec_cons_nocall (allocStmt_nocall c₀ T) h with ⟨vsA, st₂, env₂, hstA, hbindA, hrestA⟩ | ⟨x, hstA, rfl⟩
    · obtain ⟨n, addr, fresh, hn, ha, hf, he⟩ := hstep_alloc hstA
      simp only [SRes.ok.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbindA
      simp only [allocStmt, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil] at hrestA
      obtain ⟨n₁, hn₁, hpos₁, hht⟩ := hpos (a, .byval T) (List.mem_cons_self ..) T rfl
      rw [hn] at hn₁
      obtain rfl := Option.some.inj hn₁
      have hlt : n < 2 ^ 256 := by
        have := ha.2
        omega
      have hNew := H.allocObj_get? st' n addr fresh st'.blocks.size
      rw [if_pos rfl] at hNew
      have hc₀ : (env'.insert c₀ (H.Val.ptr st'.blocks.size 0))[c₀]? = some (.ptr st'.blocks.size 0) := by
        rw [insert_get, if_pos rfl]
      have hy' : H.evalOp (env'.insert c₀ (H.Val.ptr st'.blocks.size 0)) (rn a) = some y := by
        simp only [List.map_cons] at hy
        rw [← hy]
        exact evalOp_agree fun x hx => by
          rw [insert_get, if_neg (fun e => hfr (a, .byval T) (List.mem_cons_self ..) x hx
            (by rw [← e]; exact List.mem_cons_self ..))]
      rcases exec_cons_nocall (storeStmt_nocall c₀ T (rn a)) hrestA with
        ⟨vsS, st₃, env₃, hstS, hbindS, hrestS⟩ | ⟨x, hstS, rfl⟩
      · obtain ⟨-, hfitY, hSt⟩ := hstep_store (b := st'.blocks.size)
          (blk := ⟨n, (fresh.map MByte.unw).toArray, addr, .obj⟩) hc₀ hy' hn (by omega) hNew
          (by simp [hf]) hlt hstS
        simp only [SRes.ok.injEq] at hSt
        obtain ⟨-, rfl⟩ := hSt
        obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbindS
        simp only [storeStmt, List.zip_nil_left, List.foldl_nil] at hrestS
        obtain ⟨hAL, hnL, hdom, hpriv⟩ := StRelW.allocObj_left hs n addr fresh
        have hs₃ := hAL.write_unmapped_left (b' := st'.blocks.size) hdom hpriv 0 y.cells
        obtain ⟨blk₁, hblk₁, hHold⟩ := holds_of_write (inj := w.inj) (v := v) hNew
          (FreshBlk.of_alloc hn ha hf) hht hfitY hv
        have hsz₂ : (st'.allocObj n addr fresh).blocks.size = st'.blocks.size + 1 := H.allocObj_size _ _ _ _
        have hsz₃ : ((st'.allocObj n addr fresh).write (.at st'.blocks.size 0) y.cells).blocks.size =
            st'.blocks.size + 1 := by rw [H.write_blocks_size, hsz₂]
        have henv₃ : ∀ x, x ≠ c₀ → (env'.insert c₀ (H.Val.ptr st'.blocks.size 0))[x]? = env'[x]? := by
          intro x hx
          rw [insert_get, if_neg (fun e => hx e.symm)]
        obtain ⟨env₄, st₄, vs'', bs, hsz, hold, hw, hh, henv, hrel, hmap, hargs, hbs, hnd, hexec⟩ :=
          exec_copies rn l cs₀ ss' as' ys' vs₀ rest (env'.insert c₀ (H.Val.ptr st'.blocks.size 0))
          ((st'.allocObj n addr fresh).write (.at st'.blocks.size 0) y.cells) bo w st hcp'
          (List.nodup_cons.mp hcs).2
          (fun p hp x hx hm => hfr p (List.mem_cons_of_mem _ hp) x hx (List.mem_cons_of_mem _ hm))
          (fun p hp T' hT' => hpos p (List.mem_cons_of_mem _ hp) T' hT')
          (forall₂_imp_mem hys' fun p hp y' h' => by
            rw [← h']
            exact evalOp_agree fun x hx => henv₃ x (fun e => hfr p (List.mem_cons_of_mem _ hp) x hx
              (by rw [← e]; exact List.mem_cons_self ..)))
          hvs' hs₃ (by simpa using hrestS)
        have hc₀' : c₀ ∉ cs₀ := (List.nodup_cons.mp hcs).1
        have hbN : ((st'.allocObj n addr fresh).write (.at st'.blocks.size 0) y.cells).blocks[st'.blocks.size]? =
            some blk₁ := hblk₁
        have hold₁ : ∀ b, b < st'.blocks.size →
            ((st'.allocObj n addr fresh).write (.at st'.blocks.size 0) y.cells).blocks[b]? = st'.blocks[b]? := by
          intro b hb
          rw [H.write_blocks_get?_ne _ _ (by omega), H.allocObj_get?, if_neg (by omega)]
        refine ⟨env₄, st₄, (H.Val.ptr st'.blocks.size 0) :: vs'', st'.blocks.size :: bs, ?_, ?_, ?_, ?_, ?_, hrel, ?_, ?_, ?_, ?_, hexec⟩
        · rw [hsz₃] at hsz; omega
        · intro b hb
          rw [hold b (by rw [hsz₃]; omega), hold₁ b hb]
        · rw [hw]; rfl
        · rw [hh]; rfl
        · intro x hx
          simp only [List.mem_cons, not_or] at hx
          rw [henv x hx.2, henv₃ x hx.1]
        · simp only [List.mapM_cons, hmap]
          have : H.evalOp env₄ (.var c₀) = some (.ptr st'.blocks.size 0) := by
            show env₄[c₀]? = _
            rw [henv c₀ hc₀', hc₀]
          show (do let a ← H.evalOp env₄ (.var c₀); let r ← _; pure (a :: r)) = _
          simp only [this, hmap]
          rfl
        · simp only [List.map_cons]
          refine .byval (blk := blk₁) hnL hdom hpriv ?_ ?_ hargs
          · rw [hold _ (by rw [hsz₃]; omega)]
            exact hbN
          · exact hHold
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact ⟨Nat.le_refl _, by rw [hsz₃] at hsz; omega⟩
          · have := hbs b hb
            rw [hsz₃] at this
            exact ⟨by omega, this.2⟩
        · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩
          have := hbs _ hm
          rw [hsz₃] at this
          omega
      · exfalso
        obtain ⟨-, -, hh⟩ := hstep_store (b := st'.blocks.size)
          (blk := ⟨n, (fresh.map MByte.unw).toArray, addr, .obj⟩) hc₀ hy' hn (by omega) hNew
          (by simp [hf]) hlt hstS
        cases hh
    · exfalso
      obtain ⟨n, addr, fresh, -, -, -, h⟩ := hstep_alloc hstA
      cases h

end Fe.Sonatina.Stage3.Place.ObjByval
