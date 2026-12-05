import Fe.Sonatina.Stage3.Steps.ConstDataWin

/-!
# The value of an address form (`s3/constdata`, stage 2)

`Lin.eval sym wd l` is the number a form stands for, over the naturals: the symbol's offset, the constant, and each term's
coefficient times the word of its variable.  Adding and scaling forms adds and scales it (`eval_add`, `eval_scale`).  The output
computes a form modulo `2 ^ 256`, and `Lin.val` is its value there: the integer an address statement of the output gives
(`absorb_run`) when the form reads only the reference parameters.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

/-! ## Evaluation -/

/-- The number a form stands for: the symbol's offset, the constant, the terms at the words `wd`. -/
def Lin.eval (sym : String → Nat) (wd : Nat → Nat) (l : Lin) : Nat :=
  (match l.base with | some b => sym b | none => 0) + l.off + (l.terms.map fun t => t.2 * wd t.1).sum

theorem addTerm_sum (wd : Nat → Nat) (x c : Nat) :
    ∀ l : List (Nat × Nat), ((addTerm x c l).map fun t => t.2 * wd t.1).sum =
      (l.map fun t => t.2 * wd t.1).sum + c * wd x
  | [] => by simp [addTerm]
  | (y, d) :: rest => by
    unfold addTerm
    by_cases hxy : x == y
    · have : x = y := beq_iff_eq.mp hxy
      subst this
      simp [Nat.add_mul]
      omega
    · by_cases hlt : x < y
      · simp [hxy, hlt]
        omega
      · simp [hxy, hlt, addTerm_sum wd x c rest]
        omega

theorem addTerms_sum (wd : Nat → Nat) (a b : List (Nat × Nat)) :
    ((addTerms a b).map fun t => t.2 * wd t.1).sum =
      (a.map fun t => t.2 * wd t.1).sum + (b.map fun t => t.2 * wd t.1).sum := by
  unfold addTerms
  induction b generalizing a with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, addTerm_sum]
    omega

theorem eval_add {a b l : Lin} (h : Lin.add a b = some l) (sym : String → Nat) (wd : Nat → Nat) :
    l.eval sym wd = a.eval sym wd + b.eval sym wd := by
  unfold Lin.add at h
  split at h
  · cases h
  · next hab =>
    simp only [Option.some.injEq] at h
    subst h
    unfold Lin.eval
    simp only [addTerms_sum]
    cases ha : a.base <;> cases hb : b.base <;> simp [ha, hb] at hab ⊢ <;> omega

theorem eval_scale {a l : Lin} {c : Nat} (h : Lin.scale c a = some l) (sym : String → Nat) (wd : Nat → Nat) :
    l.eval sym wd = c * a.eval sym wd := by
  unfold Lin.scale at h
  split at h
  · cases h
  · next hb =>
    simp only [Option.some.injEq] at h
    subst h
    have key : ∀ ts : List (Nat × Nat), ((ts.map fun (x, k) => (x, c * k)).map fun t => t.2 * wd t.1).sum =
        c * (ts.map fun t => t.2 * wd t.1).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, Nat.mul_add, Nat.mul_assoc]
    unfold Lin.eval
    simp only [hb]
    rw [key]
    simp [Nat.mul_add]

/-! ## Forms that read only the reference parameters -/

theorem stable_iff {params : List Nat} {l : Lin} :
    l.stable params = true ↔ ∀ t ∈ l.terms, t.1 ∈ params := by
  simp [Lin.stable]

theorem mem_addTerm (x c : Nat) : ∀ (l : List (Nat × Nat)) (y : Nat),
    y ∈ (addTerm x c l).map (·.1) ↔ y = x ∨ y ∈ l.map (·.1)
  | [], y => by simp [addTerm, eq_comm]
  | (z, d) :: rest, y => by
    unfold addTerm
    by_cases hxz : x == z
    · have : x = z := beq_iff_eq.mp hxz
      subst this
      simp
    · by_cases hlt : x < z
      · simp [hxz, hlt]
      · simp [hxz, hlt, mem_addTerm x c rest y]
        tauto

theorem mem_addTerms (a b : List (Nat × Nat)) (y : Nat) :
    y ∈ (addTerms a b).map (·.1) ↔ y ∈ a.map (·.1) ∨ y ∈ b.map (·.1) := by
  unfold addTerms
  induction b generalizing a with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.mem_cons]
    rw [ih, mem_addTerm]
    tauto

theorem stable_add {a b l : Lin} {params : List Nat} (h : Lin.add a b = some l) :
    l.stable params = true ↔ a.stable params = true ∧ b.stable params = true := by
  unfold Lin.add at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [stable_iff]
    constructor
    · intro hl
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have := (mem_addTerms a.terms b.terms t.1).mpr (Or.inl (List.mem_map_of_mem ht))
        obtain ⟨t'', ht'', he⟩ := List.mem_map.mp this
        exact he ▸ hl t'' ht''
      · have := (mem_addTerms a.terms b.terms t.1).mpr (Or.inr (List.mem_map_of_mem ht))
        obtain ⟨t'', ht'', he⟩ := List.mem_map.mp this
        exact he ▸ hl t'' ht''
    · rintro ⟨ha, hb⟩ t ht
      have hmem : t.1 ∈ (addTerms a.terms b.terms).map (·.1) := List.mem_map_of_mem ht
      rcases (mem_addTerms a.terms b.terms t.1).mp hmem with hm | hm
      · obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
        exact he ▸ ha u hu
      · obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
        exact he ▸ hb u hu

theorem stable_scale {a l : Lin} {c : Nat} {params : List Nat} (h : Lin.scale c a = some l) :
    l.stable params = true ↔ a.stable params = true := by
  unfold Lin.scale at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [stable_iff, List.mem_map]
    constructor
    · intro hl t ht
      exact hl (t.1, c * t.2) ⟨t, ht, rfl⟩
    · rintro hl t ⟨u, hu, rfl⟩
      exact hl u hu


/-! ## The value of a stable form, and what the output's statements give -/

/-- The word of a variable in the state `σ`: an integer's value, a pointer's address plus offset, `0` for an id the environment does
    not bind.  The parameters' words are all a stable form reads. -/
def wordOf (σ : H.State) (e : HEnv) (x : Nat) : Nat :=
  match e[x]? with
  | some v => σ.word v
  | none => 0

theorem wordOf_int {σ : H.State} {e : HEnv} {x bits n : Nat} (h : e[x]? = some (.int bits n)) : wordOf σ e x = n := by
  simp [wordOf, h, H.State.word, H.Val.word]

def Lin.sym (c' : H.Ctx) (b : String) : Nat := ((c'.symbol b).map (·.1)).getD 0

/-- The integer a stable form stands for in the output's context and environment: modulo `2 ^ 256`, the way the output computes it. -/
def Lin.val (c' : H.Ctx) (σ : H.State) (e : HEnv) (l : Lin) : Nat := l.eval (Lin.sym c') (wordOf σ e) % 2 ^ 256

/-- Each key of the forms holds, wherever it is bound, the form's value. -/
def LinOk (c' : H.Ctx) (σ : H.State) (e : HEnv) (lin : List (Nat × Lin)) : Prop :=
  ∀ k l, lin.lookup k = some l → ∀ v, e[k]? = some v → v = .int 256 (l.val c' σ e)

/-- The reference parameters hold integers. -/
def ParamsOk (e : HEnv) (params : List Nat) : Prop :=
  ∀ p ∈ params, ∃ n, e[p]? = some (.int 256 n) ∧ n < 2 ^ 256

/-- Every form of the table reads only the reference parameters. -/
def LinStable (params : List Nat) (lin : List (Nat × Lin)) : Prop :=
  ∀ k l, lin.lookup k = some l → l.stable params = true

theorem linOf_stable_var {params : List Nat} {lin : List (Nat × Lin)} (hs : LinStable params lin) (x : Nat)
    (h : (linOf lin (.var x)).stable params = true) : (lin.lookup x).isSome = true ∨ x ∈ params := by
  simp only [linOf] at h
  cases hl : lin.lookup x with
  | some l => simp
  | none =>
    simp only [hl, Option.getD_none, stable_iff, List.mem_singleton, forall_eq] at h
    exact .inr h

/-- An operand of an address computation of integers: its value is an integer word whose residue is the form's value. -/
theorem operand256 {c' : H.Ctx} {σ : H.State} {e : HEnv} {params : List Nat} {lin : List (Nat × Lin)} (hlin : LinOk c' σ e lin)
    (hfr : ∀ k, (lin.lookup k).isSome = true → k ∉ params) (hpar : ParamsOk e params) {o : Operand}
    (ho : addOperand params lin o = true) {v : H.Val} (hv : H.evalOp e o = some v) :
    ∃ n, v = .int 256 n ∧ n % 2 ^ 256 = (linOf lin o).val c' σ e := by
  cases o with
  | imm b n =>
    simp only [addOperand, beq_iff_eq] at ho
    subst ho
    simp only [H.evalOp, Option.some.injEq] at hv
    subst hv
    refine ⟨n, rfl, ?_⟩
    simp [linOf, Lin.val, Lin.eval]
  | var x =>
    simp only [addOperand, Bool.or_eq_true] at ho
    simp only [H.evalOp] at hv
    rcases ho with ho | ho
    · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ho
      have := hlin x l hl v hv
      subst this
      refine ⟨l.val c' σ e, rfl, ?_⟩
      simp [linOf, hl, Lin.val]
    · obtain ⟨n, hn, hlt⟩ := hpar x (List.contains_iff_mem.mp ho)
      rw [hn] at hv
      cases hv
      refine ⟨n, rfl, ?_⟩
      cases hl : lin.lookup x with
      | some l => exact absurd (List.contains_iff_mem.mp ho) (hfr x (by simp [hl]))
      | none =>
        simp [linOf, hl, Lin.val, Lin.eval, wordOf, hn, H.State.word, H.Val.word, Nat.mod_eq_of_lt hlt]


theorem addrStmt_spec {blobs : List String} {params : List Nat} {lin : List (Nat × Lin)} {s : HStmt} {d : Nat} {l : Lin}
    (h : addrStmt blobs params lin s = some (d, l)) :
    (∃ b, s = ⟨[(d, .int 256)], .base (.symAddr b)⟩ ∧ blobs.contains b = true ∧ l = ⟨some b, 0, []⟩) ∨
    (∃ a b, s = ⟨[(d, .int 256)], .base (.bin .add a b)⟩ ∧ addOperand params lin a = true ∧ addOperand params lin b = true ∧
      Lin.add (linOf lin a) (linOf lin b) = some l) ∨
    (∃ c b, s = ⟨[(d, .int 256)], .base (.bin .mul (.imm 256 c) b)⟩ ∧ Lin.scale c (linOf lin b) = some l) ∨
    (∃ a c, s = ⟨[(d, .int 256)], .base (.bin .mul a (.imm 256 c))⟩ ∧ Lin.scale c (linOf lin a) = some l) ∨
    (∃ k a, s = ⟨[(d, .int 256)], .base (.bin .shl (.imm 256 k) a)⟩ ∧ k < 256 ∧ Lin.scale (2 ^ k) (linOf lin a) = some l) ∨
    (∃ a, s = ⟨[(d, .int 256)], .base (.cast .zext a (.int 256))⟩ ∧ l = linOf lin a) := by
  unfold addrStmt at h
  split at h
  · next d' b =>
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨b, rfl, by assumption, rfl⟩
    · cases h
  · next d' a b =>
    split at h
    · obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      rename_i hop
      simp only [Bool.and_eq_true] at hop
      exact .inr (.inl ⟨a, b, rfl, hop.1.2, hop.2, hx⟩)
    · cases h
  · next d' c b =>
    obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨rfl, rfl⟩ := hxe
    exact .inr (.inr (.inl ⟨c, b, rfl, hx⟩))
  · next d' a c _ =>
    obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨rfl, rfl⟩ := hxe
    exact .inr (.inr (.inr (.inl ⟨a, c, rfl, hx⟩)))
  · next d' k a =>
    split at h
    · obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      rename_i hk
      exact .inr (.inr (.inr (.inr (.inl ⟨k, a, rfl, hk, hx⟩))))
    · cases h
  · next d' a =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr (.inr (.inr (.inr (.inr ⟨a, rfl, rfl⟩))))
  · cases h

theorem bindVals_single_eq {structs : List (String × List Ty)} {e e₁ : HEnv} {d : Nat} {ty : Ty} {v : H.Val}
    (h : H.bindVals structs e [(d, ty)] [v] = some e₁) : e₁ = e.insert d v := by
  unfold H.bindVals at h
  split at h
  · simp only [Option.some.injEq] at h
    rw [← h]
    rfl
  · cases h

theorem two_pow_pos' : 0 < 2 ^ 256 := Nat.two_pow_pos _

theorem wrap256 (n : Nat) : wrap 256 (n : Int) = n % 2 ^ 256 := by
  rw [wrap_nat]


section run

variable {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}

theorem stepInst_bin_okstuck (e : HEnv) (st : H.State) (op : BinOp) (a b : Operand) :
    (∃ vs, H.stepInst c' I e st (.base (.bin op a b)) = .ok vs st) ∨
      stuckI (H.stepInst c' I e st (.base (.bin op a b))) = true := by
  simp only [H.stepInst]
  rcases H.evalOp e a with _ | x
  · right; simp [stuckI]
  · by_cases hx : x.isScalar = true
    · simp only [hx, ite_true]
      rcases H.evalOp e b with _ | y
      · right; simp [stuckI]
      · by_cases hy : y.isScalar = true
        · simp only [hy, ite_true]
          rcases hv : H.binVal st op x y with _ | v
          · right; simp [stuckI]
          · left; exact ⟨_, rfl⟩
        · right; simp [hy, stuckI]
    · right; simp [hx, stuckI]

theorem stepInst_cast_okstuck (e : HEnv) (st : H.State) (op : CastOp) (a : Operand) (ty : Ty) :
    (∃ vs, H.stepInst c' I e st (.base (.cast op a ty)) = .ok vs st) ∨
      stuckI (H.stepInst c' I e st (.base (.cast op a ty))) = true := by
  simp only [H.stepInst]
  rcases H.evalOp e a with _ | x
  · right; simp [stuckI]
  · by_cases hx : x.isScalar = true
    · simp only [hx, ite_true]
      rcases hv : H.castVal st op x ty with _ | v
      · right; simp [stuckI]
      · left; exact ⟨_, rfl⟩
    · right; simp [hx, stuckI]

theorem stepInst_symAddr_okstuck (e : HEnv) (st : H.State) (b : String) :
    (∃ vs, H.stepInst c' I e st (.base (.symAddr b)) = .ok vs st) ∨
      stuckI (H.stepInst c' I e st (.base (.symAddr b))) = true := by
  simp only [H.stepInst]
  rcases c'.symbol b with _ | ⟨off, N⟩
  · right; simp [stuckI]
  · left; exact ⟨_, rfl⟩

/-- A statement that only reads, and does not allocate or call, and whose step is `ok` or stuck, steps to what `stepInst` gives. -/
theorem pure_run {e : HEnv} {s : HStmt} {rest : List HStmt} {st : H.State}
    {o' : BOut H.Val H.State H.Outcome}
    (hcl : (∃ vals, H.stepInst c' I e st s.inst = .ok vals st) ∨ stuckI (H.stepInst c' I e st s.inst) = true)
    (hnc : ∀ g as, s.inst ≠ .base (.call g as)) (hna : ∀ ty, s.inst ≠ .base (.alloca ty))
    (hnm : ∀ a, s.inst ≠ .base (.malloc a)) (hno : ∀ ty, s.inst ≠ .objAlloc ty)
    (h : ExecBodyO (HLang c' I) C' e (s :: rest) st o') :
    ∃ vals e₁, H.stepInst c' I e st s.inst = .ok vals st ∧ H.bindVals c'.structs e s.dsts vals = some e₁ ∧
      ExecBodyO (HLang c' I) C' e₁ rest st o' := by
  obtain ⟨vals, st₁, e₁, hi, hb, hr⟩ := exec_stmt_ok (c := c') (I := I) hnc hna hnm
    (hcl.imp (fun ⟨v, h⟩ => ⟨v, st, h⟩) id) h hno
  rcases hcl with ⟨v, hv⟩ | hs
  · rw [hv] at hi
    cases hi
    exact ⟨_, e₁, hv, hb, hr⟩
  · rw [hi] at hs
    simp [stuckI] at hs

end run


theorem binVal_int (st : H.State) (op : BinOp) (hg : op.generic = false) (N x y : Nat) :
    H.binVal st op (.int N x) (.int N y) = some (.int N (op.eval N x y)) := by
  simp [H.binVal, hg, H.Val.bits]

theorem stepInst_bin_int {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp} (hg : op.generic = false)
    {N : Nat} {a b : Operand} {x y : Nat} (ha : H.evalOp e a = some (.int N x)) (hb : H.evalOp e b = some (.int N y)) :
    H.stepInst c I e st (.base (.bin op a b)) = .ok [.int N (op.eval N x y)] st := by
  simp [H.stepInst, ha, hb, binVal_int st op hg, H.Val.isScalar]

theorem eval_add_wrap (N x y : Nat) : BinOp.eval .add N x y = (x + y) % 2 ^ N := by
  simp only [BinOp.eval]
  rw [← Nat.cast_add, wrap_nat]

theorem eval_mul_wrap (N x y : Nat) : BinOp.eval .mul N x y = (x * y) % 2 ^ N := by
  simp only [BinOp.eval]
  rw [← Nat.cast_mul, wrap_nat]

theorem eval_shl256 (k y : Nat) (hk : k < 256) : BinOp.eval .shl 256 k y = (y * 2 ^ k) % 2 ^ 256 := by
  simp only [BinOp.eval, Nat.not_le.mpr hk, ite_false]
  rw [Nat.shiftLeft_eq, ← wrap256]

/-- The two operands of a statement that is `ok` are bound, to scalars. -/
theorem bin_bound {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {op : BinOp} {a b : Operand} {vals : List H.Val}
    (hi : H.stepInst c I e st (.base (.bin op a b)) = .ok vals st') :
    (∃ va, H.evalOp e a = some va ∧ va.isScalar = true) ∧ ∃ vb, H.evalOp e b = some vb ∧ vb.isScalar = true := by
  simp only [H.stepInst] at hi
  rcases hea : H.evalOp e a with _ | va
  · simp [hea] at hi
  · by_cases hx : va.isScalar = true
    · rcases heb : H.evalOp e b with _ | vb
      · simp [hea, heb, hx] at hi
      · by_cases hy : vb.isScalar = true
        · exact ⟨⟨va, rfl, hx⟩, ⟨vb, rfl, hy⟩⟩
        · simp [hea, heb, hx, hy] at hi
    · simp [hea, hx] at hi

theorem cast_bound {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {op : CastOp} {a : Operand} {ty : Ty}
    {vals : List H.Val} (hi : H.stepInst c I e st (.base (.cast op a ty)) = .ok vals st') :
    ∃ va, H.evalOp e a = some va ∧ va.isScalar = true := by
  simp only [H.stepInst] at hi
  rcases hea : H.evalOp e a with _ | va
  · simp [hea] at hi
  · by_cases hx : va.isScalar = true
    · exact ⟨va, rfl, hx⟩
    · simp [hea, hx] at hi

/-- The value is a word of 256 bits: an integer of that width or a pointer. -/
def IsW256 (v : H.Val) : Prop := (∃ y, v = .int 256 y) ∨ ∃ b o, v = .ptr b o

/-- An operand whose form reads only ids the block does not rebind: a word of 256 bits (an integer or a pointer) whose word's residue is
    the form's value, or an integer of another width. -/
theorem operand_ok {c' : H.Ctx} {σ : H.State} {e : HEnv} {rp fz : List Nat} {lin : List (Nat × Lin)} (hlin : LinOk c' σ e lin)
    (hfr : ∀ k, (lin.lookup k).isSome = true → k ∉ rp) (hpar : ParamsOk e rp) (hls : LinStable fz lin)
    {o : Operand} (hs : (linOf lin o).stable fz = true) {v : H.Val} (hv : H.evalOp e o = some v) (hsc : v.isScalar = true) :
    (IsW256 v ∧ σ.word v % 2 ^ 256 = (linOf lin o).val c' σ e) ∨
      (∃ bb n, bb ≠ 256 ∧ v = .int bb n ∧ n % 2 ^ 256 = (linOf lin o).val c' σ e) := by
  cases o with
  | imm bb n =>
    by_cases hbb : bb = 256
    · subst hbb
      obtain ⟨n', hn', hh⟩ := operand256 hlin hfr hpar (by simp [addOperand]) hv
      subst hn'
      exact .inl ⟨.inl ⟨n', rfl⟩, by simpa [H.State.word, H.Val.word] using hh⟩
    · simp only [H.evalOp, Option.some.injEq] at hv
      exact .inr ⟨bb, n, hbb, hv.symm, by simp [linOf, Lin.val, Lin.eval]⟩
  | var x =>
    by_cases hk : (lin.lookup x).isSome = true
    · obtain ⟨n, hn, hh⟩ := operand256 hlin hfr hpar (by simp [addOperand, hk]) hv
      subst hn
      exact .inl ⟨.inl ⟨n, rfl⟩, by simpa [H.State.word, H.Val.word] using hh⟩
    · by_cases hr : x ∈ rp
      · obtain ⟨n, hn, hh⟩ := operand256 hlin hfr hpar (by simp [addOperand]; exact Or.inr hr) hv
        subst hn
        exact .inl ⟨.inl ⟨n, rfl⟩, by simpa [H.State.word, H.Val.word] using hh⟩
      · have hl : lin.lookup x = none := by
          cases h : lin.lookup x with
          | none => rfl
          | some l => exact absurd (by simp [h]) hk
        have hval : (linOf lin (.var x)).val c' σ e = σ.word v % 2 ^ 256 := by
          simp only [H.evalOp] at hv
          simp [linOf, hl, Lin.val, Lin.eval, wordOf, hv]
        rw [hval]
        cases v with
        | int bb n =>
          by_cases hbb : bb = 256
          · subst hbb; exact .inl ⟨.inl ⟨n, rfl⟩, rfl⟩
          · exact .inr ⟨bb, n, hbb, rfl, by simp [H.State.word, H.Val.word]⟩
        | ptr b off => exact .inl ⟨.inr ⟨b, off, rfl⟩, rfl⟩
        | agg vs => simp [H.Val.isScalar] at hsc
        | cref ty g path => simp [H.Val.isScalar] at hsc

theorem add_mod_congr {M x y A B : Nat} (hx : x % M = A % M) (hy : y % M = B % M) : (x + y) % M = (A + B) % M := by
  rw [Nat.add_mod, hx, hy, ← Nat.add_mod]

theorem mul_mod_congr {M x A : Nat} (c : Nat) (hx : x % M = A % M) : (c * x) % M = (c * A) % M := by
  rw [Nat.mul_mod, hx, ← Nat.mul_mod]

/-- `mul` and `shl` of a 256-bit integer and a word of 256 bits (an integer or a pointer, which takes its address word: `ptrBin` has no
    case for them) give the integer of the operation on the word. -/
theorem stepInst_mulshl_word {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp} {a b : Operand} {x : Nat}
    {v : H.Val} (hop : op = .mul ∨ op = .shl) (ha : H.evalOp e a = some (.int 256 x)) (hb : H.evalOp e b = some v)
    (hv : IsW256 v) :
    H.stepInst c I e st (.base (.bin op a b)) = .ok [.int 256 (op.eval 256 x (st.word v))] st := by
  have hg : op.generic = false := by rcases hop with rfl | rfl <;> rfl
  rcases hv with ⟨y, rfl⟩ | ⟨b₀, o, rfl⟩
  · simp [H.stepInst, ha, hb, H.binVal, hg, H.Val.bits, H.Val.isScalar, H.State.word, H.Val.word]
  · rcases hop with rfl | rfl <;> simp [H.stepInst, ha, hb, H.binVal, H.Val.bits, H.Val.isScalar, H.ptrBin, BinOp.generic]

/-- The same with the word first. -/
theorem stepInst_mulshl_word' {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp} {a b : Operand} {y : Nat}
    {v : H.Val} (hop : op = .mul ∨ op = .shl) (ha : H.evalOp e a = some v) (hb : H.evalOp e b = some (.int 256 y))
    (hv : IsW256 v) :
    H.stepInst c I e st (.base (.bin op a b)) = .ok [.int 256 (op.eval 256 (st.word v) y)] st := by
  have hg : op.generic = false := by rcases hop with rfl | rfl <;> rfl
  rcases hv with ⟨x, rfl⟩ | ⟨b₀, o, rfl⟩
  · simp [H.stepInst, ha, hb, H.binVal, hg, H.Val.bits, H.Val.isScalar, H.State.word, H.Val.word]
  · rcases hop with rfl | rfl <;> simp [H.stepInst, ha, hb, H.binVal, H.Val.bits, H.Val.isScalar, H.ptrBin, BinOp.generic]

/-- `zext` to 256 bits of an integer or a pointer is the integer of its word. -/
theorem stepInst_zext_word {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a : Operand} {v : H.Val}
    (hea : H.evalOp e a = some v) (hv : (∃ bb n, v = .int bb n) ∨ ∃ b o, v = .ptr b o) :
    H.stepInst c I e st (.base (.cast .zext a (.int 256))) = .ok [.int 256 (st.word v % 2 ^ 256)] st := by
  rcases hv with ⟨bb, n, rfl⟩ | ⟨b₀, o, rfl⟩
  · simp [H.stepInst, hea, H.castVal, H.Val.isScalar, H.Ty.value, widths, CastOp.eval, H.Val.bits,
      H.State.word, H.Val.word, Ty.bits, wrap256]
  · simp [H.stepInst, hea, H.castVal, H.Val.isScalar, H.Ty.value, widths, CastOp.eval, H.Val.bits, Ty.bits, wrap256]

section absorb

variable {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}

/-- An address statement of the output, which reads only ids the block does not rebind, binds the integer its form stands for, and the
    run goes on from what follows. -/
theorem absorb_run {st : H.State} {e : HEnv} {blobs : List String} {rp fz : List Nat} {lin : List (Nat × Lin)} {s : HStmt} {d : Nat}
    {l : Lin} (hs : addrStmt blobs rp lin s = some (d, l)) (hst : l.stable fz = true)
    (hlin : LinOk c' st e lin) (hfr : ∀ k, (lin.lookup k).isSome = true → k ∉ rp) (hpar : ParamsOk e rp)
    (hls : LinStable fz lin) (hblob : ∀ b ∈ blobs, ∃ off N, c'.symbol b = some (off, N) ∧ off + N < 2 ^ 256)
    {rest : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c' I) C' e (s :: rest) st o') :
    ExecBodyO (HLang c' I) C' (e.insert d (.int 256 (l.val c' st e))) rest st o' := by
  rcases addrStmt_spec hs with ⟨b, rfl, hb, rfl⟩ | ⟨a, b, rfl, hoa, hob, hl⟩ | ⟨c, b, rfl, hl⟩ | ⟨a, c, rfl, hl⟩ |
    ⟨k, a, rfl, hk, hl⟩ | ⟨a, rfl, rfl⟩
  · obtain ⟨vals, e₁, hi, hbd, hr⟩ := pure_run (stepInst_symAddr_okstuck e st b) (by simp) (by simp) (by simp) (by simp) h
    obtain ⟨off, N, hsym, hlt⟩ := hblob b (List.contains_iff_mem.mp hb)
    have hv : vals = [.int 256 off] := by
      have := hi
      simp [H.stepInst, hsym] at this
      exact this.symm
    subst hv
    have he₁ := bindVals_single_eq hbd
    rw [he₁] at hr
    have : (⟨some b, 0, []⟩ : Lin).val c' st e = off := by
      simp [Lin.val, Lin.eval, Lin.sym, hsym]
      omega
    rw [this]
    exact hr
  · -- add
    obtain ⟨vals, e₁, hi, hbd, hr⟩ := pure_run (stepInst_bin_okstuck e st .add a b) (by simp) (by simp) (by simp) (by simp) h
    obtain ⟨⟨va, hea, -⟩, ⟨vb, heb, -⟩⟩ := bin_bound hi
    obtain ⟨x, rfl, hx⟩ := operand256 hlin hfr hpar hoa hea
    obtain ⟨y, rfl, hy⟩ := operand256 hlin hfr hpar hob heb
    have hv : vals = [.int 256 ((x + y) % 2 ^ 256)] := by
      have := hi
      rw [stepInst_bin_int (by rfl) hea heb, eval_add_wrap] at this
      simp at this
      exact this.symm
    subst hv
    rw [bindVals_single_eq hbd] at hr
    have : l.val c' st e = (x + y) % 2 ^ 256 := by
      unfold Lin.val at hx hy ⊢
      rw [eval_add hl]
      exact (add_mod_congr hx hy).symm
    rw [this]
    exact hr
  · -- mul, the immediate first
    have hsb : (linOf lin b).stable fz = true := (stable_scale hl).mp hst
    obtain ⟨vals, e₁, hi, hbd, hr⟩ := pure_run (stepInst_bin_okstuck e st .mul (.imm 256 c) b) (by simp) (by simp)
      (by simp) (by simp) h
    obtain ⟨-, ⟨vb, heb, hsc⟩⟩ := bin_bound hi
    have hea : H.evalOp e (.imm 256 c) = some (.int 256 c) := rfl
    rcases operand_ok hlin hfr hpar hls hsb heb hsc with ⟨hw, hy⟩ | ⟨bb, n, hbb, rfl, -⟩
    · have hv : vals = [.int 256 ((c * st.word vb) % 2 ^ 256)] := by
        have := hi
        rw [stepInst_mulshl_word (Or.inl rfl) hea heb hw, eval_mul_wrap] at this
        simp at this
        exact this.symm
      subst hv
      rw [bindVals_single_eq hbd] at hr
      have : l.val c' st e = (c * st.word vb) % 2 ^ 256 := by
        unfold Lin.val at hy ⊢
        rw [eval_scale hl]
        exact (mul_mod_congr c hy).symm
      rw [this]
      exact hr
    · simp [H.stepInst, hea, heb, H.binVal, H.Val.bits, Ne.symm hbb, H.Val.isScalar] at hi
  · -- mul, the immediate last
    have hsa : (linOf lin a).stable fz = true := (stable_scale hl).mp hst
    obtain ⟨vals, e₁, hi, hbd, hr⟩ := pure_run (stepInst_bin_okstuck e st .mul a (.imm 256 c)) (by simp) (by simp)
      (by simp) (by simp) h
    obtain ⟨⟨va, hea, hsc⟩, -⟩ := bin_bound hi
    have heb : H.evalOp e (.imm 256 c) = some (.int 256 c) := rfl
    rcases operand_ok hlin hfr hpar hls hsa hea hsc with ⟨hw, hx⟩ | ⟨bb, n, hbb, rfl, -⟩
    · have hv : vals = [.int 256 ((st.word va * c) % 2 ^ 256)] := by
        have := hi
        rw [stepInst_mulshl_word' (Or.inl rfl) hea heb hw, eval_mul_wrap] at this
        simp at this
        exact this.symm
      subst hv
      rw [bindVals_single_eq hbd] at hr
      have : l.val c' st e = (st.word va * c) % 2 ^ 256 := by
        unfold Lin.val at hx ⊢
        rw [eval_scale hl, Nat.mul_comm (st.word va) c]
        exact (mul_mod_congr c hx).symm
      rw [this]
      exact hr
    · simp [H.stepInst, hea, heb, H.binVal, H.Val.bits, hbb, H.Val.isScalar] at hi
  · -- shl, the amount first
    have hsa : (linOf lin a).stable fz = true := (stable_scale hl).mp hst
    obtain ⟨vals, e₁, hi, hbd, hr⟩ := pure_run (stepInst_bin_okstuck e st .shl (.imm 256 k) a) (by simp) (by simp)
      (by simp) (by simp) h
    obtain ⟨-, ⟨vb, heb, hsc⟩⟩ := bin_bound hi
    have hea : H.evalOp e (.imm 256 k) = some (.int 256 k) := rfl
    rcases operand_ok hlin hfr hpar hls hsa heb hsc with ⟨hw, hy⟩ | ⟨bb, n, hbb, rfl, -⟩
    · have hv : vals = [.int 256 ((st.word vb * 2 ^ k) % 2 ^ 256)] := by
        have := hi
        rw [stepInst_mulshl_word (Or.inr rfl) hea heb hw, eval_shl256 k _ hk] at this
        simp at this
        exact this.symm
      subst hv
      rw [bindVals_single_eq hbd] at hr
      have : l.val c' st e = (st.word vb * 2 ^ k) % 2 ^ 256 := by
        unfold Lin.val at hy ⊢
        rw [eval_scale hl, Nat.mul_comm (st.word vb) (2 ^ k)]
        exact (mul_mod_congr (2 ^ k) hy).symm
      rw [this]
      exact hr
    · simp [H.stepInst, hea, heb, H.binVal, H.Val.bits, Ne.symm hbb, H.Val.isScalar] at hi
  · -- zext
    obtain ⟨vals, e₁, hi, hbd, hr⟩ := pure_run (stepInst_cast_okstuck e st .zext a (.int 256)) (by simp) (by simp)
      (by simp) (by simp) h
    obtain ⟨va, hea, hsc⟩ := cast_bound hi
    have hsw : (∃ bb n, va = .int bb n) ∨ ∃ b o, va = .ptr b o := by
      cases va with
      | int bb n => exact .inl ⟨bb, n, rfl⟩
      | ptr b o => exact .inr ⟨b, o, rfl⟩
      | agg vs => simp [H.Val.isScalar] at hsc
      | cref ty g path => simp [H.Val.isScalar] at hsc
    have key : st.word va % 2 ^ 256 = (linOf lin a).val c' st e →
        ExecBodyO (HLang c' I) C' (e.insert d (.int 256 ((linOf lin a).val c' st e))) rest st o' := by
      intro hval
      have hv : vals = [.int 256 (st.word va % 2 ^ 256)] := by
        have := hi
        rw [stepInst_zext_word hea hsw] at this
        simp at this
        exact this.symm
      subst hv
      rw [bindVals_single_eq hbd, hval] at hr
      exact hr
    rcases operand_ok hlin hfr hpar hls hst hea hsc with ⟨-, hx⟩ | ⟨bb, n, -, rfl, hx⟩
    · exact key hx
    · exact key (by simpa [H.State.word, H.Val.word] using hx)

end absorb


/-! ## Running the leading address statements of the output -/

theorem wordOf_insert (σ : H.State) (e : HEnv) {d x : Nat} (v : H.Val) (h : x ≠ d) : wordOf σ (e.insert d v) x = wordOf σ e x := by
  simp [wordOf, insert_get, Ne.symm h]

/-- A stable form's value does not depend on an id that is no parameter. -/
theorem Lin.val_insert {c' : H.Ctx} {σ : H.State} {params : List Nat} {l : Lin} (hs : l.stable params = true) (e : HEnv) {d : Nat}
    (hd : d ∉ params) (v : H.Val) : l.val c' σ (e.insert d v) = l.val c' σ e := by
  unfold Lin.val Lin.eval
  have : (l.terms.map fun t => t.2 * wordOf σ (e.insert d v) t.1) = l.terms.map fun t => t.2 * wordOf σ e t.1 := by
    apply List.map_congr_left
    intro t ht
    have : t.1 ∈ params := stable_iff.mp hs t ht
    rw [wordOf_insert σ e v (fun h => hd (by rw [← h]; exact this))]
  rw [this]

/-- A form has the same value in two states and environments that agree on the ids it reads, if each of them has the same word in both
    states (an integer; a pointer into a block that exists in the first state, in a later state of a run: `State.Ext.word`). -/
theorem Lin.val_congr_on {c' : H.Ctx} {σ σ₁ : H.State} {e e₁ : HEnv} {P : Nat → Prop} {l : Lin} (hl : ∀ t ∈ l.terms, P t.1)
    (hp : ∀ q, P q → e₁[q]? = e[q]?) (hw : ∀ q, P q → ∀ v, e[q]? = some v → σ₁.word v = σ.word v) :
    l.val c' σ₁ e₁ = l.val c' σ e := by
  unfold Lin.val Lin.eval
  have : (l.terms.map fun t => t.2 * wordOf σ₁ e₁ t.1) = l.terms.map fun t => t.2 * wordOf σ e t.1 := by
    apply List.map_congr_left
    intro t ht
    unfold wordOf
    rw [hp t.1 (hl t ht)]
    cases hv : e[t.1]? with
    | none => rfl
    | some v => exact congrArg (t.2 * ·) (hw t.1 (hl t ht) v hv)
  rw [this]

theorem Lin.val_congr {c' : H.Ctx} {σ σ₁ : H.State} {e e₁ : HEnv} {fz : List Nat} {l : Lin} (hl : l.stable fz = true)
    (hp : ∀ q ∈ fz, e₁[q]? = e[q]?) (hw : ∀ q ∈ fz, ∀ v, e[q]? = some v → σ₁.word v = σ.word v) :
    l.val c' σ₁ e₁ = l.val c' σ e :=
  Lin.val_congr_on (P := (· ∈ fz)) (fun t ht => stable_iff.mp hl t ht) hp hw

/-- The same where the ids are the reference parameters, which hold integers (an integer's word does not depend on the state). -/
theorem Lin.val_agree {c' : H.Ctx} {σ σ₁ : H.State} {e e₁ : HEnv} {params : List Nat} {l : Lin} (hl : l.stable params = true)
    (hP : ParamsOk e params) (hp : ∀ q ∈ params, e₁[q]? = e[q]?) : l.val c' σ₁ e₁ = l.val c' σ e :=
  Lin.val_congr hl hp fun q hq v hv => by
    obtain ⟨n, hn, -⟩ := hP q hq
    rw [hn] at hv
    cases hv
    simp [H.State.word, H.Val.word]

/-- What the address statements of the output keep true of their forms, the reference parameters `rp` (integers) and the ids `fz` the
    block does not rebind (the forms read only those). -/
structure LinInv (c' : H.Ctx) (rp fz : List Nat) (σ : H.State) (e : HEnv) (lin : List (Nat × Lin)) : Prop where
  ok : LinOk c' σ e lin
  stable : LinStable fz lin
  fresh : ∀ k, (lin.lookup k).isSome = true → k ∉ fz
  params : ParamsOk e rp
  rpfz : ∀ p ∈ rp, p ∈ fz

/-- The forms keep their values in a state where the words of the ids they may read are the same. -/
theorem LinInv.ext {c' : H.Ctx} {rp fz : List Nat} {σ σ₁ : H.State} {e : HEnv} {lin : List (Nat × Lin)}
    (h : LinInv c' rp fz σ e lin) (hw : ∀ q ∈ fz, ∀ v, e[q]? = some v → σ₁.word v = σ.word v) : LinInv c' rp fz σ₁ e lin where
  ok k l hl v hv := by
    rw [Lin.val_congr (σ := σ) (h.stable k l hl) (fun _ _ => rfl) hw]
    exact h.ok k l hl v hv
  stable := h.stable
  fresh := h.fresh
  params := h.params
  rpfz := h.rpfz

/-- Freezing more ids keeps the forms' invariant, when none of them is a key of the forms. -/
theorem LinInv.fz_extend {c' : H.Ctx} {rp fz : List Nat} {σ : H.State} {e : HEnv} {lin : List (Nat × Lin)}
    (h : LinInv c' rp fz σ e lin) {N : List Nat} (hN : ∀ k, (lin.lookup k).isSome = true → k ∉ N) :
    LinInv c' rp (N ++ fz) σ e lin where
  ok := h.ok
  stable k l hl := stable_iff.mpr fun t ht => List.mem_append_right _ (stable_iff.mp (h.stable k l hl) t ht)
  fresh k hk hkz := (List.mem_append.mp hkz).elim (hN k hk) (h.fresh k hk)
  params := h.params
  rpfz p hp := List.mem_append_right _ (h.rpfz p hp)

theorem LinInv.fresh_rp {c' : H.Ctx} {rp fz : List Nat} {σ : H.State} {e : HEnv} {lin : List (Nat × Lin)}
    (h : LinInv c' rp fz σ e lin) : ∀ k, (lin.lookup k).isSome = true → k ∉ rp :=
  fun k hk hr => h.fresh k hk (h.rpfz k hr)

theorem LinInv.insert {c' : H.Ctx} {rp fz : List Nat} {σ : H.State} {e : HEnv} {lin : List (Nat × Lin)}
    (hi : LinInv c' rp fz σ e lin) {d : Nat} {l : Lin} (hd : d ∉ fz) (hs : l.stable fz = true) :
    LinInv c' rp fz σ (e.insert d (.int 256 (l.val c' σ e))) ((d, l) :: lin) where
  ok k l' hl' v hv := by
    by_cases hk : k = d
    · subst hk
      simp only [List.lookup, beq_self_eq_true, ite_true, Option.some.injEq] at hl'
      subst hl'
      rw [insert_get, if_pos rfl] at hv
      cases hv
      rw [Lin.val_insert hs e hd]
    · have hk' : (k == d) = false := by simpa using hk
      simp only [List.lookup, hk', Bool.false_eq_true, ite_false] at hl'
      rw [insert_get, if_neg (Ne.symm hk)] at hv
      rw [Lin.val_insert (hi.stable k l' hl') e hd]
      exact hi.ok k l' hl' v hv
  stable k l' hl' := by
    by_cases hk : k = d
    · subst hk
      simp only [List.lookup, beq_self_eq_true, ite_true, Option.some.injEq] at hl'
      subst hl'
      exact hs
    · have hk' : (k == d) = false := by simpa using hk
      simp only [List.lookup, hk', Bool.false_eq_true, ite_false] at hl'
      exact hi.stable k l' hl'
  fresh k hk := by
    by_cases hkd : k = d
    · subst hkd; exact hd
    · have hk' : (k == d) = false := by simpa using hkd
      simp only [List.lookup, hk', Bool.false_eq_true, ite_false] at hk
      exact hi.fresh k hk
  params p hp := by
    obtain ⟨n, hn, hlt⟩ := hi.params p hp
    have hpd : p ≠ d := fun h => hd (h ▸ hi.rpfz p hp)
    exact ⟨n, by rw [insert_get, if_neg (Ne.symm hpd)]; exact hn, hlt⟩
  rpfz := hi.rpfz


section skip

variable {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}

/-- The run of the output, past the leading address statements `skipFresh` takes: the same run from the environment they bind, the
    forms they add still true, and nothing but the table of forms and the ids taken changed.  The ids it takes are `new`, each
    claimed under itself, and the environment changed only at them. -/
theorem skipFresh_run {fx : Fx} {fz : List Nat} (hfx : ∀ p ∈ fz, fx.fresh p = false)
    (hblob : ∀ b ∈ fx.cx.blobs, ∃ off N, c'.symbol b = some (off, N) ∧ off + N < 2 ^ 256) :
    ∀ (bo : List HStmt) (st : St) (e : HEnv) (stt : H.State) (o' : BOut H.Val H.State H.Outcome), st.fz = fz →
      LinInv c' fx.refParams fz stt e st.lin → ExecBodyO (HLang c' I) C' e bo stt o' →
      ∃ e₁, ExecBodyO (HLang c' I) C' e₁ (skipFresh fx st bo).2 stt o' ∧
        LinInv c' fx.refParams fz stt e₁ (skipFresh fx st bo).1.lin ∧ (∀ x, fx.fresh x = false → e₁[x]? = e[x]?) ∧
        ∃ (L : List (Nat × Lin)) (new : List Nat), (skipFresh fx st bo).1 = { st with lin := L, owned := new.map (fun d => (d, d)) ++ st.owned } ∧
          (∀ d ∈ new, fx.fresh d = true ∧ d ∉ st.owned.map (·.1)) ∧ (∀ x, x ∉ new → e₁[x]? = e[x]?) ∧
          ∀ k, (L.lookup k).isSome = true → (st.lin.lookup k).isSome = true ∨ k ∈ new
  | [], st, e, stt, o', _, hi, h => ⟨e, h, hi, fun _ _ => rfl, st.lin, [], rfl, fun _ h => by simp at h, fun _ _ => rfl,
      fun _ hk => .inl hk⟩
  | s :: rest, st, e, stt, o', hfz, hi, h => by
    unfold skipFresh
    cases hs : addrStmt fx.cx.blobs fx.refParams st.lin s with
    | none => exact ⟨e, h, hi, fun _ _ => rfl, st.lin, [], rfl, fun _ h => by simp at h, fun _ _ => rfl, fun _ hk => .inl hk⟩
    | some dl =>
      obtain ⟨d, l⟩ := dl
      by_cases hc : (l.stable st.fz && fx.fresh d && !(st.isOwned d) && noClobber d l rest) = true
      · simp only [hc, ite_true]
        have hst : l.stable fz = true := by
          simp only [Bool.and_eq_true] at hc
          rw [← hfz]
          exact hc.1.1.1
        have hfd : fx.fresh d = true := by
          simp only [Bool.and_eq_true] at hc
          exact hc.1.1.2
        have hdp : d ∉ fz := fun hp => by rw [hfx d hp] at hfd; cases hfd
        have hr := absorb_run hs hst hi.ok hi.fresh_rp hi.params hi.stable hblob h
        obtain ⟨e₁, hrun, hli, hfr, L, new, hL, hnew, hag, hlk⟩ := skipFresh_run hfx hblob rest
          { st with lin := (d, l) :: st.lin, owned := (d, d) :: st.owned } _ stt o' hfz (hi.insert hdp hst) hr
        refine ⟨e₁, hrun, hli, fun x hx => ?_, L, new ++ [d], ?_, ?_, fun x hx => ?_, fun k hk => ?_⟩
        · rw [hfr x hx, insert_get, if_neg]
          intro hxd
          have : fx.fresh x = true := hxd ▸ hfd
          rw [this] at hx
          cases hx
        · simpa using hL
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · obtain ⟨h1, h2⟩ := hnew x hx
            refine ⟨h1, fun hm => h2 ?_⟩
            simp only [List.map_cons, List.mem_cons]
            exact Or.inr hm
          · refine ⟨hfd, ?_⟩
            have : st.isOwned x = false := by
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
              exact hc.1.2
            simpa [St.isOwned, List.contains_iff_mem] using this
        · simp only [List.mem_append, List.mem_singleton, not_or] at hx
          rw [hag x hx.1, insert_get, if_neg (Ne.symm hx.2)]
        · rcases hlk k hk with hk' | hk'
          · by_cases hkd : k = d
            · exact .inr (by simp [hkd])
            · refine .inl ?_
              have hkd' : (k == d) = false := by simp [hkd]
              simpa only [List.lookup, hkd'] using hk'
          · exact .inr (by simp [hk'])
      · simp only [hc, ite_false]
        exact ⟨e, h, hi, fun _ _ => rfl, st.lin, [], rfl, fun _ h => by simp at h, fun _ _ => rfl, fun _ hk => .inl hk⟩

end skip


/-- A variable operand of an address computation of integers is an integer word, and its value is the form's. -/
theorem operand_var256 {c' : H.Ctx} {σ : H.State} {e : HEnv} {params : List Nat} {lin : List (Nat × Lin)} (hlin : LinOk c' σ e lin)
    (hfr : ∀ k, (lin.lookup k).isSome = true → k ∉ params) (hpar : ParamsOk e params) {x : Nat}
    (hx : (lin.lookup x).isSome = true ∨ x ∈ params) {v : H.Val} (hv : H.evalOp e (.var x) = some v) :
    ∃ n, v = .int 256 n ∧ n = (linOf lin (.var x)).val c' σ e := by
  rcases hx with hx | hx
  · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hx
    have := hlin x l hl v hv
    refine ⟨l.val c' σ e, this, ?_⟩
    simp [linOf, hl]
  · obtain ⟨n, hn, hlt⟩ := hpar x hx
    have hv' : e[x]? = some v := hv
    rw [hn] at hv'
    cases hv'
    refine ⟨n, rfl, ?_⟩
    cases hl : lin.lookup x with
    | some l => exact absurd hx (hfr x (by simp [hl]))
    | none =>
      simp [linOf, hl, Lin.val, Lin.eval, wordOf, hn, H.State.word, H.Val.word]
      exact (Nat.mod_eq_of_lt hlt).symm


end Fe.Sonatina.Stage3.Place.ConstData
