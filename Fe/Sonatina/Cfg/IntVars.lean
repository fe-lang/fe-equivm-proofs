import Fe.Sonatina.Stage3.Steps.MemLegBlock
import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.Cfg.DefinedH
import Fe.Sonatina.Cfg.AdceHSim

/-!
# Which variables hold integers (`s3/loops`)

An `i256` variable may hold a pointer (`Val.ptr`), whose word depends on the state.  A checker that reads a value off its definition
at an environment, with no state, needs the operands that must not be pointers to be integers.  `IntVars X e` says the variables of
`X` that `e` binds hold `i256` integers; `intVarsOk f X` is the decidable shape that keeps it: a variable of `X` is defined only by a
phi whose operands are in `X` or `i256` immediates, or by an `add`, `sub` or `mul` of such operands (so never a parameter or a call
result), and `binVal` of two integers is an integer.  The shape is a universal one (every definition site of a member of `X`), so
it needs no uniqueness of definitions, and `X` may be circular (an induction variable and its step).

* `intVars_init`: the parameters are bound.
* `intVars_step`, `intVars_call`: a statement of the function binds its results.
* `intVars_enter`: entering a block binds its phis.
-/

namespace Fe.Sonatina.Cfg.IntVars

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.MemLeg

/-- The `i256` variables of `X` that `e` binds hold integers. -/
def IntVars (X : List Nat) (e : HEnv) : Prop := ∀ x ∈ X, ∀ v, e[x]? = some v → ∃ n, v = .int 256 n

/-- An operand that is an integer: a variable of `X`, or an `i256` immediate. -/
def opOk (X : List Nat) : Operand → Bool
  | .var x => X.contains x
  | .imm bits _ => bits == 256

/-- The operations that keep integers integers. -/
def arithOp : BinOp → Bool
  | .add | .sub | .mul => true
  | _ => false

/-- A statement that defines an integer: one result of `add`, `sub` or `mul` of integer operands. -/
def arithOk (X : List Nat) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [_], .base (.bin op a b) => arithOp op && opOk X a && opOk X b
  | _, _ => false

/-- A phi whose operands are integers. -/
def phiOk (X : List Nat) (φ : Phi) : Bool := φ.incoming.all fun q => opOk X q.1

/-- Each member of `X` is defined only as an integer: no parameter is in `X`; a phi that defines one has integer operands; a
    statement that defines one is an arithmetic statement over integer operands. -/
def intVarsOk (f : HFunc) (X : List Nat) : Bool :=
  f.params.all (fun p => !X.contains p.1) &&
    f.blocks.all fun b => b.phis.all (fun φ => !X.contains φ.dst || phiOk X φ) &&
      b.body.all fun s => s.dsts.all (fun d => !X.contains d.1) || arithOk X s

theorem opOk_int {X : List Nat} {e : HEnv} (hX : IntVars X e) {o : Operand} (h : opOk X o = true) {v : H.Val}
    (hv : H.evalOp e o = some v) : ∃ n, v = .int 256 n := by
  cases o with
  | var x => exact hX x (by simpa [opOk] using h) v hv
  | imm bits n =>
    simp only [opOk, beq_iff_eq] at h
    subst h
    simp only [H.evalOp, Option.some.injEq] at hv
    exact ⟨n, hv.symm⟩

theorem arithOp_cases {op : BinOp} (h : arithOp op = true) : op = .add ∨ op = .sub ∨ op = .mul := by
  cases op <;> simp_all [arithOp]

/-- Two 256-bit integers under `add`, `sub` or `mul` give a 256-bit integer. -/
theorem binVal_int {st : H.State} {op : BinOp} (h : arithOp op = true) (a b : Nat) :
    ∃ n, H.binVal st op (.int 256 a) (.int 256 b) = some (.int 256 n) := by
  exact ⟨op.eval 256 a b, by rcases arithOp_cases h with rfl | rfl | rfl <;> simp [H.binVal, BinOp.generic, H.Val.bits]⟩

/-! ## Binding values -/

/-- Binding values whose members of `X` are integers keeps `IntVars`. -/
theorem intVars_bind {structs : List (String × List Ty)} {X : List Nat} {e e₁ : HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (hX : IntVars X e) (hz : ∀ z ∈ ds.zip vs, z.1.1 ∈ X → ∃ n, z.2 = .int 256 n)
    (hb : H.bindVals structs e ds vs = some e₁) : IntVars X e₁ := by
  obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hb
  suffices ∀ (zs : List ((Nat × Ty) × H.Val)) (e₀ : HEnv), IntVars X e₀ → (∀ z ∈ zs, z.1.1 ∈ X → ∃ n, z.2 = .int 256 n) →
      IntVars X (zs.foldl (fun env x => env.insert x.1.1 x.2) e₀) from this _ _ hX hz
  intro zs
  induction zs with
  | nil => exact fun e₀ h _ => h
  | cons z zs ih =>
    intro e₀ h0 hzs
    refine ih _ ?_ fun z' hz' => hzs z' (List.mem_cons_of_mem _ hz')
    intro x hx v hv
    rw [insert_get] at hv
    by_cases hxz : z.1.1 = x
    · rw [if_pos hxz] at hv
      obtain ⟨n, hn⟩ := hzs z (List.mem_cons_self ..) (hxz ▸ hx)
      exact ⟨n, by rw [← Option.some.inj hv]; exact hn⟩
    · rw [if_neg hxz] at hv
      exact h0 x hx v hv

/-! ## Statements -/

/-- A statement of the function that binds a result in `X` is arithmetic over integer operands. -/
theorem arith_of_intVarsOk {f : HFunc} {X : List Nat} (h : intVarsOk f X = true) {blk : HBlock} (hb : blk ∈ f.blocks)
    {s : HStmt} (hs : s ∈ blk.body) {x : Nat} (hx : x ∈ X) (hxd : x ∈ s.dsts.map (·.1)) : arithOk X s = true := by
  simp only [intVarsOk, Bool.and_eq_true, List.all_eq_true] at h
  have := (h.2 blk hb).2 s hs
  simp only [Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at this
  rcases this with h1 | h1
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hxd
    have := h1 d hd
    simp [List.contains_iff_mem, hx] at this
  · exact h1

/-- A statement that is no arithmetic one binds nothing in `X`. -/
theorem intVars_other {structs : List (String × List Ty)} {f : HFunc} {X : List Nat} (h : intVarsOk f X = true)
    {blk : HBlock} (hb : blk ∈ f.blocks) {s : HStmt} (hs : s ∈ blk.body) (hna : ∀ op a b, s.inst ≠ .base (.bin op a b))
    {e e₁ : HEnv} {vals : List H.Val} (hX : IntVars X e) (hbv : H.bindVals structs e s.dsts vals = some e₁) :
    IntVars X e₁ := by
  intro x hx v hv
  by_cases hxd : x ∈ s.dsts.map (·.1)
  · have := arith_of_intVarsOk h hb hs hx hxd
    unfold arithOk at this
    split at this
    · next _ op a b _ hi => exact absurd hi (hna op a b)
    · cases this
  · rw [(bindVals_get hbv).1 x hxd] at hv
    exact hX x hx v hv

/-- A statement of the function that gives values keeps `IntVars`. -/
theorem intVars_step {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {X : List Nat} (h : intVarsOk f X = true) {blk : HBlock}
    (hb : blk ∈ f.blocks) {s : HStmt} (hs : s ∈ blk.body) {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val}
    (hX : IntVars X e) (hst : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    IntVars X e₁ := by
  by_cases hna : ∀ op a b, s.inst ≠ .base (.bin op a b)
  · exact intVars_other h hb hs hna hX hbv
  push_neg at hna
  obtain ⟨op, a, b, hi⟩ := hna
  refine intVars_bind hX (fun z hz hzX => ?_) hbv
  have hzd : z.1 ∈ s.dsts := (List.of_mem_zip hz).1
  have hari := arith_of_intVarsOk h hb hs hzX (List.mem_map_of_mem hzd)
  unfold arithOk at hari
  split at hari
  · next d op' a' b' hd hi' =>
    rw [hi] at hi'
    cases hi'
    simp only [Bool.and_eq_true] at hari
    obtain ⟨⟨hop, ha⟩, hb'⟩ := hari
    cases hst with
    | ok hok =>
      rw [hi] at hok
      cases hea : H.evalOp e a with
      | none => simp [H.stepInst, hea] at hok
      | some x =>
        obtain ⟨n₁, rfl⟩ := opOk_int hX ha hea
        cases heb : H.evalOp e b with
        | none => simp [H.stepInst, hea, heb, H.Val.isScalar] at hok
        | some y =>
          obtain ⟨n₂, rfl⟩ := opOk_int hX hb' heb
          obtain ⟨m, hm⟩ := binVal_int (st := st) hop n₁ n₂
          simp [H.stepInst, hea, heb, H.Val.isScalar, hm] at hok
          rw [hd] at hz
          obtain ⟨rfl, -⟩ := hok
          simp at hz
          subst hz
          exact ⟨m, rfl⟩
    | alloca h' => rw [hi] at h'; cases h'
    | objAlloc h' => rw [hi] at h'; cases h'
    | malloc h' => rw [hi] at h'; cases h'
  · cases hari

/-- A call (or any statement that is no arithmetic one) keeps `IntVars`. -/
theorem intVars_call {structs : List (String × List Ty)} {f : HFunc} {X : List Nat} (h : intVarsOk f X = true) {blk : HBlock}
    (hb : blk ∈ f.blocks) {s : HStmt} (hs : s ∈ blk.body) {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    {e e₁ : HEnv} {vals : List H.Val} (hX : IntVars X e) (hbv : H.bindVals structs e s.dsts vals = some e₁) :
    IntVars X e₁ :=
  intVars_other h hb hs (fun op a b hh => by rw [hsi] at hh; cases hh) hX hbv

/-- The values the phis of a block take, entering from `prev`, are integers where the phi is in `X`. -/
theorem phiVals_int {X : List Nat} {e : HEnv} {prev : Option Nat} (hX : IntVars X e) :
    ∀ (phis : List Phi) (vals : List H.Val), phiVals e prev phis = some vals →
      (∀ φ ∈ phis, φ.dst ∈ X → phiOk X φ = true) →
      ∀ z ∈ (phis.map fun φ => (φ.dst, φ.ty)).zip vals, z.1.1 ∈ X → ∃ n, z.2 = .int 256 n
  | [], vals, _, _, z, hz, _ => by simp at hz
  | φ₀ :: phis, vals, h, hok, z, hz, hzX => by
    obtain ⟨v₀, vs, hv₀, hvs, rfl⟩ := (mapM_cons_some (phiVal e prev) φ₀ phis vals).mp h
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · have hφ := hok φ₀ (List.mem_cons_self ..) hzX
      cases prev with
      | none => simp [phiVal] at hv₀
      | some p =>
        simp only [phiVal] at hv₀
        cases hq : φ₀.incoming.find? (·.2 == p) with
        | none => simp [hq] at hv₀
        | some q =>
          simp [hq] at hv₀
          exact opOk_int hX (List.all_eq_true.mp hφ q (List.mem_of_find?_eq_some hq)) hv₀
    · exact phiVals_int hX phis vs hvs (fun φ hφ' => hok φ (List.mem_cons_of_mem _ hφ')) z hz hzX

/-- Entering a block keeps `IntVars`. -/
theorem intVars_enter {structs : List (String × List Ty)} {f : HFunc} {X : List Nat} (h : intVarsOk f X = true)
    {blk : HBlock} (hb : blk ∈ f.blocks) {e e₁ : HEnv} {prev : Option Nat} (hX : IntVars X e)
    (he : H.enter structs e prev blk = some e₁) : IntVars X e₁ := by
  rw [enter_phiVals] at he
  cases hpv : phiVals e prev blk.phis with
  | none => rw [hpv] at he; cases he
  | some vals =>
    rw [hpv] at he
    simp only [Option.bind_some] at he
    refine intVars_bind hX (phiVals_int hX blk.phis vals hpv (fun φ hφ hφX => ?_)) he
    simp only [intVarsOk, Bool.and_eq_true, List.all_eq_true] at h
    have := ((h.2 blk hb).1) φ hφ
    simpa [List.contains_iff_mem, hφX] using this

/-- The parameters are bound: `IntVars`, since no parameter is in `X`. -/
theorem intVars_init {structs : List (String × List Ty)} {f : HFunc} {X : List Nat} (h : intVarsOk f X = true)
    {args : List H.Val} {env : HEnv} (hp : H.bindVals structs {} f.params args = some env) : IntVars X env := by
  intro x hx v hv
  have hn : x ∉ f.params.map (·.1) := by
    intro hxp
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hxp
    simp only [intVarsOk, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1 p hp'
    simp [List.contains_iff_mem, hx] at this
  rw [(bindVals_get hp).1 x hn] at hv
  simp at hv

end Fe.Sonatina.Cfg.IntVars
