import Fe.Sonatina.Cfg.RangeFacts
import Fe.Sonatina.Cfg.HInst

/-!
# The facts after a statement (tier 3 of `known_bits_simplify`, `s3/kb3`)

`stepFacts F s` is the claim after statement `s` from the claim `F` before it: the facts about the values `s` defines are
erased, and `s` adds an interval for its result when a rule gives one (`resultIv`: `binIv` on operands that have intervals;
`and x m` for a mask `m` below the word's maximum, whatever `x` is; the size of the calldata, which is below `2 ^ 64` where
`CalldataFits`), and the comparison it makes when its operands have intervals (`resultCond`).  `stepFacts_holds` is the soundness.
-/

namespace Fe.Sonatina.Cfg.RangeH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- An `and` with an immediate mask `m` below the word's maximum: the result is below `m` whatever the other operand is
    (a pointer's origin is kept only by the full mask). -/
def maskIv : Operand → Operand → Option Iv
  | _, .imm 256 m => if m < 2 ^ 256 - 1 then some ⟨0, m⟩ else none
  | .imm 256 m, _ => if m < 2 ^ 256 - 1 then some ⟨0, m⟩ else none
  | _, _ => none

/-- The interval of the value a statement defines. -/
def resultIv (F : Facts) (s : HStmt) : Option Iv :=
  match s.inst with
  | .base (.bin op a b) =>
    let viaIv : Option Iv := match F.opIv a, F.opIv b with
      | some ia, some ib => binIv op ia ib
      | _, _ => none
    match viaIv with
    | some i => some i
    | none => if op = .and then maskIv a b else none
  | .base (.evm .calldataSize []) => some ⟨0, 2 ^ 64 - 1⟩
  | _ => none

/-- The comparison a statement makes, on operands that have intervals, to a value it does not use. -/
def resultCond (F : Facts) (s : HStmt) : Option Cond :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cmp op a b) =>
    if (op = .lt || op = .gt || op = .le || op = .ge) && (F.opIv a).isSome && (F.opIv b).isSome &&
        !([a, b].any fun | .var u => u == v | _ => false) then some (.cmp v op a b) else none
  | [(v, _)], .base (.isZero a) =>
    if (F.opIv a).isSome && !([a].any fun | .var u => u == v | _ => false) then some (.isZero v a) else none
  | _, _ => none

/-- The claim after the statement `s` from the claim `F` before it. -/
def stepFacts (F : Facts) (s : HStmt) : Facts :=
  let F' := F.erase (s.dsts.map (·.1))
  match s.dsts with
  | [(v, _)] =>
    let F₁ : Facts := match resultIv F s with
      | some i => ⟨(v, i) :: F'.iv, F'.cond⟩
      | none => F'
    match resultCond F s with
    | some k => ⟨F₁.iv, k :: F₁.cond⟩
    | none => F₁
  | _ => F'

/-! ## Auxiliary facts about the statement forms -/

theorem bindVals_single_env {structs : List (String × List Ty)} {e e₁ : HEnv} {d : Nat × Ty} {v : H.Val}
    (h : H.bindVals structs e [d] [v] = some e₁) : e₁ = e.insert d.1 v := by
  unfold H.bindVals at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · cases h

theorem Facts.holds_cons_cond {F : Facts} {e : HEnv} {k : Cond} (hF : F.Holds e) (hk : k.Holds e) :
    Facts.Holds e ⟨F.iv, k :: F.cond⟩ := by
  obtain ⟨hiv, hc⟩ := hF
  refine And.intro hiv (fun k' hk' => ?_)
  rcases List.mem_cons.mp hk' with rfl | hm
  · exact hk
  · exact hc k' hm

/-- The facts without the one value `v` hold in the environment that binds `v` (to anything). -/
theorem Facts.holds_erase_insert {F : Facts} {e e' : HEnv} {v : Nat} {val : H.Val} (hF : F.Holds e)
    (he : e' = e.insert v val) : (F.erase [v]).Holds e' := by
  refine Facts.holds_erase hF fun u hu => ?_
  have hne : ¬ v = u := fun h => hu (List.mem_singleton.mpr h.symm)
  rw [he, insert_get, ite_eq_right hne]

theorem stepFacts_eq_erase {F : Facts} {s : HStmt} (hr : resultIv F s = none) (hk : resultCond F s = none) :
    stepFacts F s = F.erase (s.dsts.map (·.1)) := by
  unfold stepFacts
  rcases hd : s.dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩ <;> simp [hr, hk]

theorem stepFacts_not_single {F : Facts} {s : HStmt} (h : ∀ v ty, s.dsts ≠ [(v, ty)]) :
    stepFacts F s = F.erase (s.dsts.map (·.1)) := by
  unfold stepFacts
  rcases hd : s.dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
  · simp
  · exact absurd hd (h v ty)
  · simp

theorem stepFacts_single_iv {F : Facts} {s : HStmt} {v : Nat} {ty : Ty} {i : Iv} (hsd : s.dsts = [(v, ty)])
    (hr : resultIv F s = some i) (hk : resultCond F s = none) :
    stepFacts F s = (F.erase [v]).setIv (.var v) i := by
  unfold stepFacts
  simp only [hsd, hr, hk, List.map_cons, List.map_nil, Facts.setIv]

theorem stepFacts_single_cond {F : Facts} {s : HStmt} {v : Nat} {ty : Ty} {k : Cond}
    (hsd : s.dsts = [(v, ty)]) (hr : resultIv F s = none) (hk : resultCond F s = some k) :
    stepFacts F s = ⟨(F.erase [v]).iv, k :: (F.erase [v]).cond⟩ := by
  unfold stepFacts
  simp only [hsd, hr, hk, List.map_cons, List.map_nil]

theorem resultIv_none {F : Facts} {s : HStmt} (h1 : ∀ op a b, s.inst ≠ .base (.bin op a b))
    (h2 : s.inst ≠ .base (.evm .calldataSize [])) : resultIv F s = none := by
  unfold resultIv
  split
  · exfalso; exact h1 _ _ _ ‹_›
  · exfalso; exact h2 ‹_›
  · rfl

theorem resultCond_none {F : Facts} {s : HStmt} (h1 : ∀ op a b, s.inst ≠ .base (.cmp op a b))
    (h2 : ∀ a, s.inst ≠ .base (.isZero a)) : resultCond F s = none := by
  unfold resultCond
  split
  · exfalso; exact h1 _ _ _ ‹_›
  · exfalso; exact h2 _ ‹_›
  · rfl

theorem maskIv_eq {a b : Operand} {i : Iv} (h : maskIv a b = some i) :
    ∃ m, m < 2 ^ 256 - 1 ∧ i = ⟨0, m⟩ ∧ (b = .imm 256 m ∨ a = .imm 256 m) := by
  unfold maskIv at h
  split at h
  · split at h
    · cases h
      exact ⟨_, ‹_›, rfl, Or.inl (by first | rfl | assumption)⟩
    · cases h
  · split at h
    · cases h
      exact ⟨_, ‹_›, rfl, Or.inr (by first | rfl | assumption)⟩
    · cases h
  · cases h

theorem resultIv_some {F : Facts} {s : HStmt} {i : Iv} (h : resultIv F s = some i) :
    (∃ op a b, s.inst = .base (.bin op a b) ∧
      ((∃ ia ib, F.opIv a = some ia ∧ F.opIv b = some ib ∧ binIv op ia ib = some i) ∨
        (op = .and ∧ maskIv a b = some i))) ∨
    (s.inst = .base (.evm .calldataSize []) ∧ i = ⟨0, 2 ^ 64 - 1⟩) := by
  unfold resultIv at h
  split at h
  · rename_i op a b hsi
    refine Or.inl ⟨op, a, b, hsi, ?_⟩
    try dsimp only at h
    split at h
    · rename_i i' hv
      cases h
      left
      split at hv
      · rename_i ia ib hia hib
        exact ⟨ia, ib, hia, hib, hv⟩
      · cases hv
    · rename_i hv
      right
      split at h
      · rename_i hop
        exact ⟨hop, h⟩
      · cases h
  · rename_i hsi
    right
    cases h
    exact ⟨hsi, rfl⟩
  · cases h

theorem resultCond_some {F : Facts} {s : HStmt} {v : Nat} {ty : Ty} {k : Cond} (hsd : s.dsts = [(v, ty)])
    (h : resultCond F s = some k) :
    (∃ op a b, s.inst = .base (.cmp op a b) ∧ k = .cmp v op a b ∧ (F.opIv a).isSome = true ∧
      (F.opIv b).isSome = true ∧ (∀ u, a = .var u → u ≠ v) ∧ (∀ u, b = .var u → u ≠ v)) ∨
    (∃ a, s.inst = .base (.isZero a) ∧ k = .isZero v a ∧ (F.opIv a).isSome = true ∧
      (∀ u, a = .var u → u ≠ v)) := by
  unfold resultCond at h
  rw [hsd] at h
  revert h
  generalize hsi : s.inst = ins
  intro h
  cases ins <;> try (simp at h; done)
  next i =>
    cases i <;> try (simp at h; done)
    · next op a b =>
      try dsimp only at h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨-, hsa⟩, hsb⟩, hnot⟩ := hc
        refine Or.inl ⟨op, a, b, rfl, rfl, hsa, hsb, ?_, ?_⟩
        · intro u hu huv
          subst hu huv
          simp at hnot
        · intro u hu huv
          subst hu huv
          simp at hnot
      · cases h
    · next a =>
      try dsimp only at h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hsa, hnot⟩ := hc
        refine Or.inr ⟨a, rfl, rfl, hsa, ?_⟩
        intro u hu huv
        subst hu huv
        simp at hnot
      · cases h

/-- A binary operation on integers: the result of `binVal` at the masks of `maskIv`. -/
theorem binVal_and_mask {st : H.State} {x y r : H.Val} {m : Nat} (hm : m < 2 ^ 256 - 1)
    (h : H.binVal st .and x y = some r) (hxy : y = .int 256 m ∨ x = .int 256 m) :
    ∃ n, r = .int 256 n ∧ n ≤ m := by
  have hmk : m ≠ 2 ^ 256 - 1 := by omega
  have hp : ∀ bl o pf, H.ptrBin .and bl o m pf = none := fun bl o pf => ite_eq_right hmk
  rcases hxy with rfl | rfl
  · cases x with
    | int bx k =>
      by_cases hb : bx = 256
      · subst hb
        simp [H.binVal, BinOp.generic, H.Val.bits, BinOp.eval] at h
        subst h
        exact ⟨_, rfl, Nat.and_le_right⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, hb] at h
    | ptr bl o =>
      simp [H.binVal, BinOp.generic, H.Val.bits, hp, BinOp.eval] at h
      subst h
      exact ⟨_, rfl, Nat.and_le_right⟩
    | agg fs => simp [H.binVal, BinOp.generic, H.Val.bits] at h
    | cref ty g p => simp [H.binVal, BinOp.generic, H.Val.bits] at h
  · cases y with
    | int bx k =>
      by_cases hb : bx = 256
      · subst hb
        simp [H.binVal, BinOp.generic, H.Val.bits, BinOp.eval] at h
        subst h
        exact ⟨_, rfl, Nat.and_le_left⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, hb, Ne.symm hb] at h
    | ptr bl o =>
      simp [H.binVal, BinOp.generic, H.Val.bits, hp, BinOp.eval] at h
      subst h
      exact ⟨_, rfl, Nat.and_le_left⟩
    | agg fs => simp [H.binVal, BinOp.generic, H.Val.bits] at h
    | cref ty g p => simp [H.binVal, BinOp.generic, H.Val.bits] at h

/-- The value of a binary statement is an integer of 256 bits in the interval its rule gives. -/
theorem bin_result {F : Facts} {e : HEnv} {st : H.State} {op : BinOp} {a b : Operand} {i : Iv} {x y r : H.Val}
    (hF : F.Holds e) (hxa : evalOp e a = some x) (hyb : evalOp e b = some y)
    (hbin : H.binVal st op x y = some r)
    (hcase : (∃ ia ib, F.opIv a = some ia ∧ F.opIv b = some ib ∧ binIv op ia ib = some i) ∨
      (op = .and ∧ maskIv a b = some i)) :
    ∃ n, r = .int 256 n ∧ n < 2 ^ 256 ∧ i.Sat n := by
  rcases hcase with ⟨ia, ib, hia, hib, hbi⟩ | ⟨hop, hmi⟩
  · obtain ⟨n, hn, hn1, hn2⟩ := Facts.holds_opIv hF hia
    obtain ⟨m, hm, hm1, hm2⟩ := Facts.holds_opIv hF hib
    rw [hn] at hxa
    rw [hm] at hyb
    obtain rfl := Option.some.inj hxa
    obtain rfl := Option.some.inj hyb
    have hg : op.generic = false := by
      cases op <;> first | rfl | (exfalso; simp [binIv] at hbi)
    have h' : H.binVal st op (.int 256 n) (.int 256 m) = some (.int 256 (op.eval 256 n m)) := by
      simp [H.binVal, hg, H.Val.bits]
    rw [h'] at hbin
    obtain rfl := Option.some.inj hbin
    exact ⟨_, rfl, binIv_lt hbi hn1 hm1, binIv_sound hbi hn2 hm2 hn1 hm1⟩
  · subst hop
    obtain ⟨m, hm', rfl, hab⟩ := maskIv_eq hmi
    have hxy : y = .int 256 m ∨ x = .int 256 m := by
      rcases hab with rfl | rfl
      · left; simpa [evalOp] using hyb.symm
      · right; simpa [evalOp] using hxa.symm
    obtain ⟨n, hrn, hnm⟩ := binVal_and_mask hm' hbin hxy
    subst hrn
    refine ⟨n, rfl, by omega, ?_⟩
    simp only [Iv.Sat]
    omega

theorem stepInst_bin {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {op : BinOp} {a b : Operand}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.bin op a b)) = .ok vals st') :
    ∃ x y r, evalOp e a = some x ∧ evalOp e b = some y ∧ H.binVal st op x y = some r ∧ vals = [r] := by
  rcases hxa : evalOp e a with _ | x
  · simp [H.stepInst, hxa] at h
  rcases hxs : x.isScalar
  · simp [H.stepInst, hxa, hxs] at h
  rcases hyb : evalOp e b with _ | y
  · simp [H.stepInst, hxa, hxs, hyb] at h
  rcases hys : y.isScalar
  · simp [H.stepInst, hxa, hxs, hyb, hys] at h
  rcases hbv : H.binVal st op x y with _ | r
  · simp [H.stepInst, hxa, hxs, hyb, hys, hbv] at h
  simp [H.stepInst, hxa, hxs, hyb, hys, hbv] at h
  exact ⟨x, y, r, rfl, rfl, hbv, h.1.symm⟩

theorem stepInst_cmp {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {op : CmpOp} {a b : Operand}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.cmp op a b)) = .ok vals st') :
    ∃ x y, evalOp e a = some x ∧ evalOp e b = some y ∧
      vals = [.int 1 (if op.eval x.bits (st.word x) (st.word y) then 1 else 0)] := by
  rcases hxa : evalOp e a with _ | x
  · simp [H.stepInst, hxa] at h
  rcases hxs : x.isScalar
  · simp [H.stepInst, hxa, hxs] at h
  rcases hyb : evalOp e b with _ | y
  · simp [H.stepInst, hxa, hxs, hyb] at h
  rcases hys : y.isScalar
  · simp [H.stepInst, hxa, hxs, hyb, hys] at h
  simp [H.stepInst, hxa, hxs, hyb, hys] at h
  split at h
  · exact ⟨x, y, rfl, rfl, (IRes.ok.inj h).1.symm⟩
  · simp at h

theorem stepInst_isZero {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {a : Operand}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.isZero a)) = .ok vals st') :
    ∃ x, evalOp e a = some x ∧ vals = [.int 1 (if st.word x == 0 then 1 else 0)] := by
  rcases hxa : evalOp e a with _ | x
  · simp [H.stepInst, hxa] at h
  rcases hxs : x.isScalar
  · simp [H.stepInst, hxa, hxs] at h
  simp [H.stepInst, hxa, hxs] at h
  exact ⟨x, rfl, by simpa using h.1.symm⟩

theorem evmH_calldataSize (I : ExecutionEnv) (st : H.State) :
    H.evmH I st .calldataSize [] = .ok [.int 256 (UInt256.ofNat I.calldata.size).toNat] st := by
  unfold H.evmH
  simp [EvmOp.arity, EvmOp.memFree, H.liftFe, EvmOp.run, Fe.EVM.calldatasize, Fe.Sonatina.word,
    H.ofSonatina]

theorem stepInst_calldataSize {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.evm .calldataSize [])) = .ok vals st') :
    vals = [.int 256 (UInt256.ofNat I.calldata.size).toNat] := by
  simp [H.stepInst, evmH_calldataSize] at h
  exact h.1.symm

/-! ## The soundness of a step -/

/-- A call, or any statement whose results no rule bounds, only defines its results. -/
theorem stepFacts_erase {F : Facts} {e e' : HEnv} {s : HStmt} {vals : List H.Val} {structs : List (String × List Ty)}
    (hF : F.Holds e) (hbv : H.bindVals structs e s.dsts vals = some e') (hr : resultIv F s = none)
    (hk : resultCond F s = none) : (stepFacts F s).Holds e' := by
  rw [stepFacts_eq_erase hr hk]
  exact Facts.holds_erase hF (DefinedH.bindVals_get hbv).1

/-- A statement of one result that a rule gives an interval: the result is an integer in it. -/
theorem stepFacts_iv {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {v : Nat} {ty : Ty} {i : Iv} (hcf : CalldataFits I) (hF : F.Holds e)
    (hsd : s.dsts = [(v, ty)]) (hi : H.stepInst c I e st s.inst = .ok vals st')
    (hbv : H.bindVals c.structs e s.dsts vals = some e') (hr : resultIv F s = some i) :
    (stepFacts F s).Holds e' := by
  have hnat : ∃ n, vals = [.int 256 n] ∧ n < 2 ^ 256 ∧ i.Sat n ∧ resultCond F s = none := by
    rcases resultIv_some hr with ⟨op, a, b, hsi, hcase⟩ | ⟨hsi, hii⟩
    · rw [hsi] at hi
      obtain ⟨x, y, r, hxa, hyb, hbin, hvals⟩ := stepInst_bin hi
      obtain ⟨n, hrn, hn, hs⟩ := bin_result hF hxa hyb hbin hcase
      exact ⟨n, by rw [hvals, hrn], hn, hs,
        resultCond_none (fun _ _ _ => by simp [hsi]) (fun _ => by simp [hsi])⟩
    · rw [hsi] at hi
      have hv := stepInst_calldataSize hi
      have hcf' : I.calldata.size < 2 ^ 64 := hcf
      have hu : (UInt256.ofNat I.calldata.size).toNat = I.calldata.size := by
        have h1 : (UInt256.ofNat I.calldata.size).toNat = I.calldata.size % 2 ^ 256 := rfl
        rw [h1]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨I.calldata.size, by rw [hv, hu], by omega, ?_,
        resultCond_none (fun _ _ _ => by simp [hsi]) (fun _ => by simp [hsi])⟩
      subst hii
      simp only [Iv.Sat]
      omega
  obtain ⟨n, hvals, hn, hs, hk⟩ := hnat
  subst hvals
  have he' : e' = e.insert v (.int 256 n) := by
    rw [hsd] at hbv
    exact bindVals_single_env hbv
  rw [stepFacts_single_iv hsd hr hk]
  refine Facts.holds_setIv (o := .var v) (Facts.holds_erase_insert hF he') fun w hw => ?_
  obtain rfl := Operand.var.inj hw
  exact ⟨n, by rw [he', insert_get, ite_eq_left rfl], hn, hs⟩

/-- A comparison a statement makes that has operands with intervals: it holds of the values it binds. -/
theorem stepFacts_cond {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {v : Nat} {ty : Ty} {k : Cond} (hF : F.Holds e) (hsd : s.dsts = [(v, ty)])
    (hi : H.stepInst c I e st s.inst = .ok vals st')
    (hbv : H.bindVals c.structs e s.dsts vals = some e') (hr : resultIv F s = none)
    (hk : resultCond F s = some k) : (stepFacts F s).Holds e' := by
  rw [stepFacts_single_cond hsd hr hk]
  rcases resultCond_some hsd hk with ⟨op, a, b, hsi, rfl, hsa, hsb, hna, hnb⟩ | ⟨a, hsi, rfl, hsa, hna⟩
  · rw [hsi] at hi
    obtain ⟨x, y, hxa, hyb, hvals⟩ := stepInst_cmp hi
    rcases hia : F.opIv a with _ | ia
    · simp [hia] at hsa
    rcases hib : F.opIv b with _ | ib
    · simp [hib] at hsb
    obtain ⟨n, hn, -, -⟩ := Facts.holds_opIv hF hia
    obtain ⟨m, hm, -, -⟩ := Facts.holds_opIv hF hib
    rw [hn] at hxa
    rw [hm] at hyb
    obtain rfl := Option.some.inj hxa
    obtain rfl := Option.some.inj hyb
    subst hvals
    have he' : e' = e.insert v (.int 1 (if op.eval 256 n m then 1 else 0)) := by
      rw [hsd] at hbv
      exact bindVals_single_env hbv
    refine Facts.holds_cons_cond (Facts.holds_erase_insert hF he') ?_
    have hA : evalOp e' a = evalOp e a := evalOp_frame fun u hu => by
      have hne : ¬ v = u := fun h => hna u hu h.symm
      rw [he', insert_get, ite_eq_right hne]
    have hB : evalOp e' b = evalOp e b := evalOp_frame fun u hu => by
      have hne : ¬ v = u := fun h => hnb u hu h.symm
      rw [he', insert_get, ite_eq_right hne]
    unfold Cond.Holds
    exact ⟨n, m, hA.trans hn, hB.trans hm, by rw [he', insert_get, ite_eq_left rfl]⟩
  · rw [hsi] at hi
    obtain ⟨x, hxa, hvals⟩ := stepInst_isZero hi
    rcases hia : F.opIv a with _ | ia
    · simp [hia] at hsa
    obtain ⟨n, hn, -, -⟩ := Facts.holds_opIv hF hia
    rw [hn] at hxa
    obtain rfl := Option.some.inj hxa
    subst hvals
    have he' : e' = e.insert v (.int 1 (if n == 0 then 1 else 0)) := by
      rw [hsd] at hbv
      exact bindVals_single_env hbv
    refine Facts.holds_cons_cond (Facts.holds_erase_insert hF he') ?_
    have hA : evalOp e' a = evalOp e a := evalOp_frame fun u hu => by
      have hne : ¬ v = u := fun h => hna u hu h.symm
      rw [he', insert_get, ite_eq_right hne]
    unfold Cond.Holds
    exact ⟨n, hA.trans hn, by rw [he', insert_get, ite_eq_left rfl]⟩

/-- A statement that gives values and binds them: the claim after it holds, under the bound on the calldata. -/
theorem stepFacts_holds {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} (hcf : CalldataFits I) (hF : F.Holds e) (hs : Cfg.HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e') : (stepFacts F s).Holds e' := by
  cases hs with
  | alloca hsi _ _ _ =>
    exact stepFacts_erase hF hbv (resultIv_none (fun _ _ _ => by simp [hsi]) (by simp [hsi]))
      (resultCond_none (fun _ _ _ => by simp [hsi]) (fun _ => by simp [hsi]))
  | objAlloc hsi _ _ _ =>
    exact stepFacts_erase hF hbv (resultIv_none (fun _ _ _ => by simp [hsi]) (by simp [hsi]))
      (resultCond_none (fun _ _ _ => by simp [hsi]) (fun _ => by simp [hsi]))
  | malloc hsi _ _ _ _ _ =>
    exact stepFacts_erase hF hbv (resultIv_none (fun _ _ _ => by simp [hsi]) (by simp [hsi]))
      (resultCond_none (fun _ _ _ => by simp [hsi]) (fun _ => by simp [hsi]))
  | ok hi =>
    by_cases hsd : ∃ v ty, s.dsts = [(v, ty)]
    · obtain ⟨v, ty, hsd⟩ := hsd
      rcases hr : resultIv F s with _ | i
      · rcases hk : resultCond F s with _ | k
        · exact stepFacts_erase hF hbv hr hk
        · exact stepFacts_cond hF hsd hi hbv hr hk
      · exact stepFacts_iv hcf hF hsd hi hbv hr
    · rw [stepFacts_not_single fun v ty h => hsd ⟨v, ty, h⟩]
      exact Facts.holds_erase hF (DefinedH.bindVals_get hbv).1

end Fe.Sonatina.Cfg.RangeH
