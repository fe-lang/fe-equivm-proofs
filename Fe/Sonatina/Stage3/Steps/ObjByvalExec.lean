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

theorem storeInst_cases (structs : List (String × List Ty)) (T : Ty) (o v : Operand) :
    storeInst structs T o v = .objStore T o v ∨ storeInst structs T o v = .objStoreV T o v := by
  unfold storeInst
  split <;> simp

theorem storeStmt_inst_ne (structs : List (String × List Ty)) (c : Nat) (T : Ty) (v : Operand) :
    (∀ ty, (storeStmt structs c T v).inst ≠ .base (.alloca ty)) ∧ (∀ ty, (storeStmt structs c T v).inst ≠ .objAlloc ty) ∧
      (∀ a, (storeStmt structs c T v).inst ≠ .base (.malloc a)) := by
  rcases storeInst_cases structs T (.var c) v with h | h <;> simp [storeStmt, h]

/-- A store of a value in the block `b` at the type `T`, whose size the block has: the value fits `T`
    and the block's cells are the value's `Val.cellsOf`. -/
theorem hstep_store {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {cc : Nat} {T : Ty}
    {v : Operand} {r : SRes H.Val H.State H.Outcome} {b n : Nat} {y : H.Val} {blk : H.MemBlock}
    (hc : env[cc]? = some (.ptr b 0)) (hv : H.evalOp env v = some y)
    (hn : H.sizeOf c.structs sizeFuel T = some n) (hn0 : n ≠ 0) (hblk : st.blocks[b]? = some blk)
    (hsz : n ≤ blk.size) (hlt : n < 2 ^ 256) (hvt : Ty.vType c.structs sizeFuel T = true)
    (h : HStep c I env st (storeStmt c.structs cc T v) r) :
    y.fitsIn c.structs T = true ∧ ∃ cs, Val.cellsOf c.structs sizeFuel T y = some cs ∧
      r = .ok [] (st.write (.at b 0) cs) := by
  have hc' : H.evalOp env (.var cc) = some (.ptr b 0) := hc
  have hrange := range_ptr_zero hblk hsz hlt hn0
  obtain ⟨hna, hno, hnm⟩ := storeStmt_inst_ne c.structs cc T v
  by_cases hfit : y.fitsIn c.structs T = true
  · obtain ⟨cs, hcs, -⟩ := Val.cellsOf_length c.structs sizeFuel T y n hvt hn hfit
    have key : H.stepInst c I env st (storeStmt c.structs cc T v).inst = .ok [] (st.write (.at b 0) cs) := by
      by_cases hht : Ty.hType c.structs sizeFuel T = true
      · have := Val.cellsOf_hType c.structs sizeFuel T y hht hfit
        rw [hcs] at this
        obtain rfl := Option.some.inj this
        simp [storeStmt, storeInst, hht, H.stepInst, hc', hv, hn, hrange, hfit, H.Val.isScalar]
      · simp [storeStmt, storeInst, hht, hvt, H.stepInst, hc', hv, hn, hrange, hfit, hcs, H.Val.isScalar]
    exact ⟨hfit, cs, hcs, HStep.of_ok hna hno hnm key h⟩
  · exfalso
    have key : ∃ m, H.stepInst c I env st (storeStmt c.structs cc T v).inst = .stuck m := by
      by_cases hht : Ty.hType c.structs sizeFuel T = true
      · exact ⟨"a store of a type that is not a value, or of a value not of its type",
          by simp [storeStmt, storeInst, hht, H.stepInst, hc', hv, hn, hrange, hfit, H.Val.isScalar]⟩
      · exact ⟨"a store at a type that holds no enum, or of a value not of its type",
          by simp [storeStmt, storeInst, hht, hvt, H.stepInst, hc', hv, hn, hrange, hfit, H.Val.isScalar]⟩
    obtain ⟨m, hm⟩ := key
    cases h with
    | ok hi => rw [hm] at hi; cases hi
    | exit hi => rw [hm] at hi; cases hi
    | ub hi => rw [hm] at hi; cases hi
    | alloca hs => exact hna _ hs
    | objAlloc hs => exact hno _ hs
    | malloc hs => exact hnm _ hs
    | exhausted hs => exact hnm _ hs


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

theorem storeStmt_nocall (structs : List (String × List Ty)) (o : Nat) (T : Ty) (v : Operand) :
    ∀ g as, (storeStmt structs o T v).inst ≠ .base (.call g as) := by
  intro g as h
  rcases storeInst_cases structs T (.var o) v with h' | h' <;> simp [storeStmt, h'] at h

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
  obtain ⟨n, a', cs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨n, a', cs, h1, h2, h3, h4, h5, h6, h7, h8.mono hle, h9, h10⟩

/-- A fresh block of the type, written with the cells of a value that fits it, holds the value. -/
theorem holds_of_write {structs : List (String × List Ty)} {inj : Inj} {T : Ty} {st : H.State} {b : Nat}
    {blk : H.MemBlock} {y v : H.Val} {cs : List MByte} (hb : st.blocks[b]? = some blk)
    (hF : FreshBlk structs T blk) (hvt : Ty.vType structs sizeFuel T = true) (hfit : y.fitsIn structs T = true)
    (hcs : Val.cellsOf structs sizeFuel T y = some cs) (hv : ValRel inj y v) :
    ∃ blk₁, (st.write (.at b 0) cs).blocks[b]? = some blk₁ ∧ HoldsBlk structs inj T v blk₁ := by
  obtain ⟨n, hn, hsz, hby, hk, hA, -⟩ := hF
  obtain ⟨cs', hcs', hlen⟩ := Val.cellsOf_length structs sizeFuel T y n hvt hn hfit
  rw [hcs] at hcs'
  obtain rfl := Option.some.inj hcs'
  refine ⟨{ blk with bytes := cs.zipIdx.foldl (fun a (c, i) => a.set! (0 + i) c) blk.bytes }, ?_, ?_⟩
  · rw [H.write_blocks_get?, hb]
    simp
  · refine ⟨n, y, cs, hn, hvt, hsz, ?_, hk, hA, hfit, hv, hcs, fun i hi => ?_⟩
    · show (cs.zipIdx.foldl (fun a (c, i) => a.set! (0 + i) c) blk.bytes).size = n
      rw [H.foldl_set_size, hby]
    · show (cs.zipIdx.foldl (fun a (c, i) => a.set! (0 + i) c) blk.bytes).getD i (.byte 0) = _
      rw [H.foldl_set_getD 0 (.byte 0) cs 0 blk.bytes i]
      rw [if_pos ⟨by omega, by omega⟩]
      have hc : cs[i]? = some (cs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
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
      (w ρ : InjW) (st : H.State), ρ.inj = w.inj → ρ.nL ≤ st'.blocks.size →
      (∀ b, st'.blocks.size ≤ b → ρ.inj.map b = none ∧ ρ.priv b = none) →
      copyStmts c.structs rn l cs = some (ss, as) → cs.Nodup → (∀ p ∈ l, ∀ x ∈ (rn p.1).ids, x ∉ cs) →
      (∀ p ∈ l, ∀ T, p.2 = .byval T → ∃ n, H.sizeOf c.structs sizeFuel T = some n ∧ 0 < n ∧
        Ty.vType c.structs sizeFuel T = true) →
      List.Forall₂ (fun p y => H.evalOp env' (rn p.1) = some y) l ys →
      List.Forall₂ (ValRel w.inj) ys vs → StRelW w st' st →
      ExecBodyO (HLang c I) C' env' (ss ++ rest) st' bo →
      ∃ (env₁' : HEnv) (st₁' : H.State) (vs' : List H.Val) (bs : List Nat),
        st'.blocks.size ≤ st₁'.blocks.size ∧ (∀ b, b < st'.blocks.size → st₁'.blocks[b]? = st'.blocks[b]?) ∧
        st₁'.world = st'.world ∧ st₁'.heapReq = st'.heapReq ∧ (∀ x, x ∉ cs → env₁'[x]? = env'[x]?) ∧
        StRelW w st₁' st ∧ as.mapM (H.evalOp env₁') = some vs' ∧
        ArgsRel c.structs ρ st₁' (l.map (·.2)) vs' vs bs ∧
        (∀ b ∈ bs, st'.blocks.size ≤ b ∧ b < st₁'.blocks.size) ∧ bs.Nodup ∧
        ExecBodyO (HLang c I) C' env₁' rest st₁' bo
  | [], cs, ss, as, ys, vs, rest, env', st', bo, w, ρ, st, hρ, hnL, hρ', hcp, hcs, hfr, hpos, hys, hvs, hs, h => by
    cases cs with
    | cons _ _ => simp [copyStmts] at hcp
    | nil =>
      simp only [copyStmts, Option.some.injEq, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      cases hys; cases hvs
      exact ⟨env', st', [], [], Nat.le_refl _, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl, hs,
        by simp, .nil, by simp, List.nodup_nil, by simpa using h⟩
  | (a, .direct T) :: l, cs, ss, as, ys, vs, rest, env', st', bo, w, ρ, st, hρ, hnL, hρ', hcp, hcs, hfr, hpos, hys, hvs, hs, h => by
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
      exec_copies rn l cs ss' as' ys' vs₀ rest env' st' bo w ρ st hρ hnL hρ' hcp' hcs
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
    · exact .direct (hρ ▸ hv) hargs
  | (a, .byval T) :: l, cs, ss, as, ys, vs, rest, env', st', bo, w, ρ, st, hρ, hnL, hρ', hcp, hcs, hfr, hpos, hys, hvs, hs, h => by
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
      obtain ⟨n₁, hn₁, hpos₁, hvt⟩ := hpos (a, .byval T) (List.mem_cons_self ..) T rfl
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
      rcases exec_cons_nocall (storeStmt_nocall c.structs c₀ T (rn a)) hrestA with
        ⟨vsS, st₃, env₃, hstS, hbindS, hrestS⟩ | ⟨x, hstS, rfl⟩
      · obtain ⟨hfitY, cs, hcsY, hSt⟩ := hstep_store (b := st'.blocks.size)
          (blk := ⟨n, (fresh.map MByte.unw).toArray, addr, .obj⟩) hc₀ hy' hn (by omega) hNew
          (by simp [hf]) hlt hvt hstS
        simp only [SRes.ok.injEq] at hSt
        obtain ⟨-, rfl⟩ := hSt
        obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbindS
        simp only [storeStmt, List.zip_nil_left, List.foldl_nil] at hrestS
        obtain ⟨hAL, -, hdom, hpriv⟩ := StRelW.allocObj_left hs n addr fresh
        have hs₃ := hAL.write_unmapped_left (b' := st'.blocks.size) hdom hpriv 0 cs
        obtain ⟨blk₁, hblk₁, hHold⟩ := holds_of_write (inj := ρ.inj) (v := v) hNew
          (FreshBlk.of_alloc hn ha hf) hvt hfitY hcsY (hρ ▸ hv)
        have hsz₂ : (st'.allocObj n addr fresh).blocks.size = st'.blocks.size + 1 := H.allocObj_size _ _ _ _
        have hsz₃ : ((st'.allocObj n addr fresh).write (.at st'.blocks.size 0) cs).blocks.size =
            st'.blocks.size + 1 := by rw [H.write_blocks_size, hsz₂]
        have henv₃ : ∀ x, x ≠ c₀ → (env'.insert c₀ (H.Val.ptr st'.blocks.size 0))[x]? = env'[x]? := by
          intro x hx
          rw [insert_get, if_neg (fun e => hx e.symm)]
        obtain ⟨env₄, st₄, vs'', bs, hsz, hold, hw, hh, henv, hrel, hmap, hargs, hbs, hnd, hexec⟩ :=
          exec_copies rn l cs₀ ss' as' ys' vs₀ rest (env'.insert c₀ (H.Val.ptr st'.blocks.size 0))
          ((st'.allocObj n addr fresh).write (.at st'.blocks.size 0) cs) bo w ρ st hρ (by rw [hsz₃]; omega)
          (fun b hb => hρ' b (by rw [hsz₃] at hb; omega)) hcp'
          (List.nodup_cons.mp hcs).2
          (fun p hp x hx hm => hfr p (List.mem_cons_of_mem _ hp) x hx (List.mem_cons_of_mem _ hm))
          (fun p hp T' hT' => hpos p (List.mem_cons_of_mem _ hp) T' hT')
          (forall₂_imp_mem hys' fun p hp y' h' => by
            rw [← h']
            exact evalOp_agree fun x hx => henv₃ x (fun e => hfr p (List.mem_cons_of_mem _ hp) x hx
              (by rw [← e]; exact List.mem_cons_self ..)))
          hvs' hs₃ (by simpa using hrestS)
        have hc₀' : c₀ ∉ cs₀ := (List.nodup_cons.mp hcs).1
        have hbN : ((st'.allocObj n addr fresh).write (.at st'.blocks.size 0) cs).blocks[st'.blocks.size]? =
            some blk₁ := hblk₁
        have hold₁ : ∀ b, b < st'.blocks.size →
            ((st'.allocObj n addr fresh).write (.at st'.blocks.size 0) cs).blocks[b]? = st'.blocks[b]? := by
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
          refine .byval (blk := blk₁) hnL (hρ' _ (Nat.le_refl _)).1 (hρ' _ (Nat.le_refl _)).2 ?_ ?_ hargs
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
        obtain ⟨-, cs, -, hh⟩ := hstep_store (b := st'.blocks.size)
          (blk := ⟨n, (fresh.map MByte.unw).toArray, addr, .obj⟩) hc₀ hy' hn (by omega) hNew
          (by simp [hf]) hlt hvt hstS
        cases hh
    · exfalso
      obtain ⟨n, addr, fresh, -, -, -, h⟩ := hstep_alloc hstA
      cases h


/-- The load of a block `obj.load` can read, and the value it reads. -/
theorem hstep_load {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {l o : Nat} {T : Ty}
    {r : SRes H.Val H.State H.Outcome} {b : Nat} {inj : Inj} {v : H.Val}
    (hc : env[o]? = some (.ptr b 0)) (hl : ObjLoadable c.structs inj st b T v)
    (h : HStep c I env st (loadStmt l T o) r) :
    ∃ v', ValRel inj v' v ∧ r = .ok [v'] st := by
  obtain ⟨n, blk, v', hn, hn0, hvt, hblk, hsz, hlt, hload, hrel⟩ := hl
  have hc' : H.evalOp env (.var o) = some (.ptr b 0) := hc
  have hrange := range_ptr_zero hblk hsz hlt (by omega)
  have key : H.stepInst c I env st (loadStmt l T o).inst = .ok [v'] st := by
    by_cases hht : Ty.hType c.structs sizeFuel T = true
    · obtain ⟨hw, hlt'⟩ := (State.loadV_hType c.structs st b sizeFuel T 0 n (v', n) hht hn).mp hload
      simp [loadStmt, H.stepInst, hc', hht, hn, hrange, hw, hlt', H.Val.isScalar]
    · simp [loadStmt, H.stepInst, hc', hht, hvt, hn, hrange, hload, H.Val.isScalar]
  have := HStep.of_ok (s := loadStmt l T o) (by simp [loadStmt]) (by simp [loadStmt]) (by simp [loadStmt]) key h
  exact ⟨v', hrel, this⟩



theorem nodup_mid_ds {os ds ls : List Nat} {d : Nat} (h : (os ++ d :: ds ++ ls).Nodup) :
    d ∉ os ++ ds ++ ls ∧ (os ++ ds ++ ls).Nodup := by
  have hp : (os ++ d :: ds ++ ls).Perm (d :: (os ++ ds ++ ls)) := by
    have := (List.perm_middle (l₁ := os) (l₂ := ds) (a := d)).append_right ls
    simpa using this
  exact List.nodup_cons.mp (hp.nodup_iff.mp h)

theorem nodup_mid_ls {os ds ls : List Nat} {l : Nat} (h : (os ++ ds ++ l :: ls).Nodup) :
    l ∉ os ++ ds ++ ls ∧ (os ++ ds ++ ls).Nodup := by
  have hp : (os ++ ds ++ l :: ls).Perm (l :: (os ++ ds ++ ls)) := List.perm_middle
  exact List.nodup_cons.mp (hp.nodup_iff.mp h)

theorem nodup_head_os {os ds ls : List Nat} {o : Nat} (h : (o :: os ++ ds ++ ls).Nodup) :
    o ∉ os ++ ds ++ ls ∧ (os ++ ds ++ ls).Nodup := by
  simpa using List.nodup_cons.mp (by simpa using h : (o :: (os ++ ds ++ ls)).Nodup)


/-- The loads after a call and the aliases of the results they bind. -/
theorem exec_results {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c I)} (cx : Cx) (inj : Inj)
    (st₁' : H.State) :
    ∀ (dm : List ((Nat × Ty) × RetMode)) (ds' os ls : List Nat) (lds : List HStmt) (al : List (Nat × Nat))
      (us outBs : List Nat) (vs' vs : List H.Val) (rest : List HStmt) (env'' : HEnv)
      (bo : (HLang c I).BO),
      (dm.map (·.1.1)).Nodup → cx.resultStmts dm ds' os ls = some (lds, al, us) →
      RetsRel c.structs inj st₁' (dm.map (·.2)) outBs vs' vs →
      List.Forall₂ (fun o b => env''[o]? = some (.ptr b 0)) os outBs →
      List.Forall₂ (fun d' v' => env''[d']? = some v') ds' vs' → (os ++ ds' ++ ls).Nodup →
      ExecBodyO (HLang c I) C' env'' (lds ++ rest) st₁' bo →
      ∃ env₃ : HEnv, ExecBodyO (HLang c I) C' env₃ rest st₁' bo ∧ (∀ x, x ∉ ls → env₃[x]? = env''[x]?) ∧
        (∀ p ∈ al, p.1 ∈ dm.map (·.1.1)) ∧
        ∀ p ∈ al, ∀ v, ((dm.map (·.1.1)).zip vs).lookup p.1 = some v →
          ∃ v', env₃[p.2]? = some v' ∧ ValRel inj v' v := by
  intro dm
  induction dm with
  | nil =>
    intro ds' os ls lds al us outBs vs' vs rest env'' bo hdn hres hrel hos hds hnd hrun
    cases ds' <;> cases os <;> cases ls <;> simp [Cx.resultStmts] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres
    exact ⟨env'', by simpa using hrun, fun _ _ => rfl, by simp, by simp⟩
  | cons dmh dmt ih =>
    obtain ⟨⟨d, Td⟩, md⟩ := dmh
    intro ds' os ls lds al us outBs vs' vs rest env'' bo hdn hres hrel hos hds hnd hrun
    simp only [List.map_cons, List.nodup_cons] at hdn
    cases md with
    | direct T =>
      cases ds' with
      | nil => simp [Cx.resultStmts] at hres
      | cons d' ds'' =>
        simp only [Cx.resultStmts] at hres
        split at hres
        · obtain ⟨⟨ss₀, al₀, us₀⟩, h₀, hres⟩ := Option.map_eq_some_iff.mp hres
          simp only [Prod.mk.injEq] at hres
          obtain ⟨rfl, rfl, rfl⟩ := hres
          simp only [List.map_cons] at hrel
          cases hrel with
          | direct hv hrel' =>
          rename_i v' v vs'₀ vs₀
          obtain ⟨hd', hds'⟩ := List.forall₂_cons.mp hds
          obtain ⟨hdn1, hnd'⟩ := nodup_mid_ds hnd
          obtain ⟨env₃, hexec, henv, hdom, halias⟩ := ih ds'' os ls _ al₀ us₀ outBs vs'₀ vs₀ rest env'' bo hdn.2
            h₀ hrel' hos hds' hnd' hrun
          refine ⟨env₃, hexec, henv, ?_, ?_⟩
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · simp
            · exact List.mem_cons_of_mem _ (hdom p hp)
          · intro p hp v₁ hv₁
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · simp only [List.map_cons, List.zip_cons_cons, List.lookup, beq_self_eq_true, ↓reduceIte,
                Option.some.injEq] at hv₁
              subst hv₁
              refine ⟨v', ?_, hv⟩
              rw [henv d' (fun hm => hdn1 (by simp [hm]))]
              exact hd'
            · refine halias p hp v₁ ?_
              have hne : p.1 ≠ d := fun e => hdn.1 (e ▸ hdom p hp)
              simpa [List.lookup, beq_eq_false_iff_ne.mpr hne] using hv₁
        · simp at hres
    | out T =>
      cases os with
      | nil => simp [Cx.resultStmts] at hres
      | cons o os' =>
        simp only [Cx.resultStmts] at hres
        simp only [List.map_cons] at hrel
        cases hrel with
        | out hl hrel' =>
        rename_i b bs v vs₀
        obtain ⟨ho, hos'⟩ := List.forall₂_cons.mp hos
        by_cases hu : cx.used.contains d = true
        · rw [if_pos hu] at hres
          cases ls with
          | nil => simp at hres
          | cons l ls' =>
            simp only at hres
            split at hres
            · obtain ⟨⟨ss₀, al₀, us₀⟩, h₀, hres⟩ := Option.map_eq_some_iff.mp hres
              simp only [Prod.mk.injEq] at hres
              obtain ⟨rfl, rfl, rfl⟩ := hres
              obtain ⟨hl1, hnd1⟩ := nodup_mid_ls hnd
              obtain ⟨ho1, hnd2⟩ := nodup_head_os hnd1
              simp only [List.cons_append] at hrun
              rcases exec_cons_nocall (loadStmt_nocall l T o) hrun with
                ⟨vs₂, st₂, env₂, hst, hbind, hrest⟩ | ⟨x, hst, rfl⟩
              · obtain ⟨v'', hv'', he⟩ := hstep_load ho hl hst
                simp only [SRes.ok.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbind
                simp only [loadStmt, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
                  List.foldl_nil] at hrest
                simp only [List.mem_append, List.mem_cons, not_or] at hl1
                obtain ⟨⟨⟨hlo, hlos⟩, hlds⟩, hlls⟩ := hl1
                obtain ⟨env₃, hexec, henv, hdom, halias⟩ := ih ds' os' ls' _ al₀ us₀ bs vs' vs₀ rest
                  (env''.insert l v'') bo hdn.2 h₀ hrel'
                  (forall₂_imp_mem hos' fun o' ho' b' h => by
                    rw [insert_get, if_neg (fun e => hlos (by rw [e]; exact ho'))]; exact h)
                  (forall₂_imp_mem hds fun d' hd' v' h => by
                    rw [insert_get, if_neg (fun e => hlds (by rw [e]; exact hd'))]; exact h) hnd2 hrest
                refine ⟨env₃, hexec, ?_, ?_, ?_⟩
                · intro x hx
                  simp only [List.mem_cons, not_or] at hx
                  rw [henv x hx.2, insert_get, if_neg (fun e => hx.1 e.symm)]
                · intro p hp
                  simp only [List.mem_cons] at hp
                  rcases hp with rfl | hp
                  · simp
                  · exact List.mem_cons_of_mem _ (hdom p hp)
                · intro p hp v₁ hv₁
                  simp only [List.mem_cons] at hp
                  rcases hp with rfl | hp
                  · simp only [List.map_cons, List.zip_cons_cons, List.lookup, beq_self_eq_true, ↓reduceIte,
                      Option.some.injEq] at hv₁
                    subst hv₁
                    refine ⟨v'', ?_, hv''⟩
                    rw [henv l hlls, insert_get, if_pos rfl]
                  · refine halias p hp v₁ ?_
                    have hne : p.1 ≠ d := fun e => hdn.1 (e ▸ hdom p hp)
                    simpa [List.lookup, beq_eq_false_iff_ne.mpr hne] using hv₁
              · exfalso
                obtain ⟨v'', -, he⟩ := hstep_load ho hl hst
                cases he
            · simp at hres
        · rw [if_neg hu] at hres
          split at hres
          · obtain ⟨⟨ss₀, al₀, us₀⟩, h₀, hres⟩ := Option.map_eq_some_iff.mp hres
            simp only [Prod.mk.injEq] at hres
            obtain ⟨rfl, rfl, rfl⟩ := hres
            obtain ⟨-, hnd'⟩ := nodup_head_os hnd
            obtain ⟨env₃, hexec, henv, hdom, halias⟩ := ih ds' os' ls _ al₀ us₀ bs vs' vs₀ rest env'' bo hdn.2
              h₀ hrel' hos' hds hnd' hrun
            refine ⟨env₃, hexec, henv, fun p hp => List.mem_cons_of_mem _ (hdom p hp), ?_⟩
            intro p hp v₁ hv₁
            refine halias p hp v₁ ?_
            have hne : p.1 ≠ d := fun e => hdn.1 (e ▸ hdom p hp)
            simpa [List.lookup, beq_eq_false_iff_ne.mpr hne] using hv₁
          · simp at hres



/-- The block ids `b, b + 1, …`, `n` of them. -/
def outBlocks : Nat → Nat → List Nat
  | _, 0 => []
  | b, n + 1 => b :: outBlocks (b + 1) n

theorem outBlocks_length : ∀ (b n : Nat), (outBlocks b n).length = n
  | _, 0 => rfl
  | b, n + 1 => by simp [outBlocks, outBlocks_length (b + 1) n]

theorem mem_outBlocks : ∀ {b n x : Nat}, x ∈ outBlocks b n ↔ b ≤ x ∧ x < b + n
  | b, 0, x => by simp [outBlocks]
  | b, n + 1, x => by
    simp only [outBlocks, List.mem_cons, mem_outBlocks (b := b + 1) (n := n)]
    omega

theorem outBlocks_nodup : ∀ (b n : Nat), (outBlocks b n).Nodup
  | _, 0 => List.nodup_nil
  | b, n + 1 => by
    simp only [outBlocks, List.nodup_cons]
    exact ⟨fun h => by have := mem_outBlocks.mp h; omega, outBlocks_nodup (b + 1) n⟩

theorem freshFrom_spec {structs : List (String × List Ty)} {st : H.State} {env : HEnv} :
    ∀ (l : List (Nat × Ty)) (b : Nat), FreshFrom structs st env b l →
      List.Forall₂ (fun o bb => env[o]? = some (.ptr bb 0)) (l.map (·.1)) (outBlocks b l.length) ∧
      List.Forall₂ (fun bb T => ∃ blk, st.blocks[bb]? = some blk ∧ FreshBlk structs T blk)
        (outBlocks b l.length) (l.map (·.2))
  | [], _, _ => ⟨.nil, .nil⟩
  | (o, T) :: l, b, ⟨h1, h2, h3⟩ => by
    obtain ⟨a1, a2⟩ := freshFrom_spec l (b + 1) h3
    simp only [List.map_cons, List.length_cons, outBlocks]
    exact ⟨.cons h1 a1, .cons h2 a2⟩

theorem forall₂_zip_fst {α β γ : Type} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List γ} {ys : List β}, l₂.length = l₁.length → List.Forall₂ P l₁ ys →
      List.Forall₂ (fun p y => P p.1 y) (l₁.zip l₂) ys
  | [], [], _, _, .nil => .nil
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: l₁, c :: l₂, _, h, .cons hp hs => .cons hp (forall₂_zip_fst (by simpa using h) hs)

/-- Binding values is checking each fits its id's type. -/
theorem bindVals_fitsEach {structs : List (String × List Ty)} {env env₁ : HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (h : H.bindVals structs env ds vs = some env₁) :
    vs.length = ds.length ∧ H.Val.fitsEach structs vs (ds.map (·.2)) = true := by
  obtain ⟨hl, hf, -⟩ := Cfg.AdceH.bindVals_iff.mp h
  refine ⟨hl.symm, ?_⟩
  clear h
  induction ds generalizing vs with
  | nil => cases vs <;> simp_all [H.Val.fitsEach]
  | cons d ds ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, List.map_cons, H.Val.fitsEach,
        Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, ih (by simpa using hl) (fun z hz => hf.2 z hz)⟩

theorem bindVals_of_fitsEach {structs : List (String × List Ty)} {env : HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (hl : vs.length = ds.length) (hf : H.Val.fitsEach structs vs (ds.map (·.2)) = true) :
    H.bindVals structs env ds vs = some ((ds.zip vs).foldl (fun e x => e.insert x.1.1 x.2) env) := by
  refine Cfg.AdceH.bindVals_iff.mpr ⟨hl.symm, ?_, rfl⟩
  clear env
  induction ds generalizing vs with
  | nil => intro z hz; simp at hz
  | cons d ds ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.map_cons, H.Val.fitsEach, Bool.and_eq_true] at hf
      intro z hz
      simp only [List.zip_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hf.1
      · exact ih (by simpa using hl) hf.2 z hz

/-- The results the convention gives, fit the callee's types if the direct ones do. -/
theorem retsRel_fitsEach {structs : List (String × List Ty)} {inj : Inj} {st' : H.State} :
    ∀ {ms : List RetMode} {bs : List Nat} {vs' vs : List H.Val}, RetsRel structs inj st' ms bs vs' vs →
      H.Val.fitsEach structs vs' (ms.filterMap fun | .direct t => some t | .out _ => none) = true →
      H.Val.fitsEach structs vs (ms.map RetMode.ty) = true
  | _, _, _, _, .nil, _ => by simp [H.Val.fitsEach]
  | _, _, _, _, @RetsRel.direct _ _ _ T ms bs v' v vs' vs hv hr, h => by
    simp only [List.filterMap_cons, H.Val.fitsEach, Bool.and_eq_true] at h
    simp only [List.map_cons, H.Val.fitsEach, Bool.and_eq_true, RetMode.ty]
    exact ⟨by rw [← ValRel.fitsIn_eq structs hv]; exact h.1, retsRel_fitsEach hr h.2⟩
  | _, _, _, _, @RetsRel.out _ _ _ T ms b bs v vs' vs hl hr, h => by
    simp only [List.filterMap_cons] at h
    simp only [List.map_cons, H.Val.fitsEach, Bool.and_eq_true, RetMode.ty]
    refine ⟨?_, retsRel_fitsEach hr h⟩
    obtain ⟨n, blk, v', hn, hn0, hvt, hblk, hsz, hlt, hload, hrel⟩ := hl
    rw [← ValRel.fitsIn_eq structs hrel]
    exact State.loadV_fitsIn structs st' b sizeFuel T 0 v' n hload


/-- What the checker says of the window of a call it accepts. -/
theorem callWin_spec {cx : Cx} {s : HStmt} {g : String} {args : List Operand} {gp : SigPlan} {h : CallHint}
    {out rest : List HStmt} {a : Nat} {zs us : List Nat}
    (hw : cx.callWin s g args gp h out = .ok (rest, a, zs, us)) :
    ∃ (cps : List HStmt) (newArgs : List Operand) (lds : List HStmt) (al : List (Nat × Nat)),
      copyStmts cx.structs cx.rn (args.zip gp.args) h.cs = some (cps, newArgs) ∧
      cx.resultStmts (s.dsts.zip gp.rets) h.ds' h.os h.ls = some (lds, al, us) ∧
      out = ((h.os.zip gp.outTys).map (fun p => allocStmt p.1 p.2) ++ cps ++
        [⟨h.ds'.zip gp.outRetTys, .base (.call g (h.os.map Operand.var ++ newArgs))⟩] ++ lds) ++ rest ∧
      zs = h.os ++ h.cs ++ h.ds' ++ h.ls ∧ a = al.length ∧ s.dsts.map (·.2) = gp.inRets ∧
      args.length = gp.args.length ∧ h.os.length = gp.outTys.length ∧
      h.ds'.length = gp.outRetTys.length ∧ (s.dsts.map (·.1)).Nodup ∧
      (∀ x ∈ h.os ++ h.cs, ∀ p ∈ cx.ren, p.2 ≠ x) ∧ (∀ o ∈ args, ∀ x ∈ o.ids, x ∉ cx.hints.foldParams) := by
  unfold Cx.callWin at hw
  split at hw
  · cases hw
  · rename_i h1
    split at hw
    · cases hw
    · rename_i h2
      split at hw
      · cases hw
      · rename_i h2b
        split at hw
        · rename_i cps newArgs lds al us' hcp hres
          split at hw
          · cases hw
          · rename_i h3
            dsimp only at hw
            split at hw
            · rename_i h4
              simp only [Except.ok.injEq, Prod.mk.injEq] at hw
              obtain ⟨hr, ha, hz, hu⟩ := hw
              subst ha hz hu
              have h4' := of_decide_eq_true h4
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, bne_iff_ne, ne_eq, beq_iff_eq,
                decide_eq_true_eq, decide_eq_false_iff_not, not_not, Bool.not_eq_true] at h2 h1
              refine ⟨cps, newArgs, lds, al, hcp, hres, ?_, rfl, rfl, ?_, h2.1.1.1, h2.1.1.2, h2.1.2, h2.2, ?_, ?_⟩
              · rw [← List.take_append_drop _ out, h4', hr]
              · simpa using h1
              · intro x hx p hp
                have h3' : ((h.os ++ h.cs).all fun x => !(cx.ren.any fun p => p.2 == x)) = true := by
                  generalize ((h.os ++ h.cs).all fun x => !(cx.ren.any fun p => p.2 == x)) = X at h3 ⊢
                  cases X <;> simp_all
                rw [List.all_eq_true] at h3'
                have h5 := h3' x hx
                simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h5
                exact fun e => h5 p hp e
              · intro o ho x hx hxp
                have hall : (args.all fun o => o.ids.all fun x => !cx.hints.foldParams.contains x) = true := by
                  simpa using h2b
                have := List.all_eq_true.mp (List.all_eq_true.mp hall o ho) x hx
                simp [hxp] at this
            · cases hw
        · cases hw


end Fe.Sonatina.Stage3.Place.ObjByval
