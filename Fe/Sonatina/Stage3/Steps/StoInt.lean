import Fe.Sonatina.Stage3.Steps.StoWorld
import Fe.Sonatina.Cfg.PtrValidInst
import Fe.Sonatina.Stage3.Steps.MemLegBlock

/-!
# The integer class holds no pointer (`load_store`, facts from stores)

A store makes a storage fact only of a value of the integer class (`StoFwd.storeVal`), since a load gives the stored word back as
an integer (`.int 256 w`) and an `i256` value may be a pointer.  `IntEnv C e`: each variable of `C` that `e` binds holds an
`i256` integer below `2 ^ 256`.  In such an environment an instruction of `intInst C` gives no pointer (`stepInst_int`, case by
case: `IntRes`), and so does a `narrowCast` where its operand is bound to a value of its declared type (`stepInst_narrowCast`:
`Val.fitsIn` admits a pointer only at `i256`); its one result, bound at `i256` (`bindVals` checks `Val.fitsIn`), is then such
an integer.  So, when the class is closed (`intOk C f`), a statement keeps `IntEnv` (`intEnv_step`), and so do a call, whose
results are in no class (`intEnv_call`), the phis (`intEnv_enter`) and the parameters (`intEnv_init`), none of which is in it.
A store's value of the class is an integer the load reads back (`storeVal_int`).
-/

namespace Fe.Sonatina.Stage3.Place.StoFwd

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place

/-- Each variable of `C` that `e` binds holds an `i256` integer. -/
def IntEnv (C : Nat → Bool) (e : HEnv) : Prop :=
  ∀ x, C x = true → ∀ v, e[x]? = some v → ∃ n, v = .int 256 n ∧ n < 2 ^ 256

/-- The values an instruction that goes on gives are no pointers; any other result says nothing. -/
def IntRes : IRes → Prop
  | .ok vals _ => ∀ v ∈ vals, v.isPtr = false
  | _ => True

section ops

variable {C : Nat → Bool} {e : HEnv}

theorem intOp_spec (hI : IntEnv C e) {o : Operand} (h : intOp C o = true) {v : H.Val} (he : H.evalOp e o = some v) :
    v.isPtr = false := by
  cases o with
  | var x =>
    obtain ⟨n, rfl, -⟩ := hI x h v he
    rfl
  | imm w n =>
    simp only [H.evalOp, Option.some.injEq] at he
    subst he
    rfl

/-- A store's value of the class is an `i256` integer below `2 ^ 256`. -/
theorem storeVal_int (hI : IntEnv C e) {o : Operand} (h : storeVal C o = true) {v : H.Val} (he : H.evalOp e o = some v) :
    ∃ n, v = .int 256 n ∧ n < 2 ^ 256 := by
  cases o with
  | var x => exact hI x h v he
  | imm w n =>
    simp only [storeVal, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hn⟩ := h
    simp only [H.evalOp, Option.some.injEq] at he
    exact ⟨n, he.symm, hn⟩

end ops

/-! ## Instructions of the class give no pointer -/

theorem IntRes.one {v : H.Val} (h : v.isPtr = false) (st : H.State) : IntRes (.ok [v] st) := by
  intro w hw
  simp only [List.mem_singleton] at hw
  subst hw
  exact h

theorem IntRes.int (bits n : Nat) (st : H.State) : IntRes (.ok [.int bits n] st) := IntRes.one rfl st

theorem ptrBin_none {op : BinOp} (h : ptrKeep op = false) (b o k : Nat) (p : Bool) : H.ptrBin op b o k p = none := by
  cases op <;> first | rfl | simp [ptrKeep] at h

theorem binVal_int {st : H.State} {op : BinOp} {x y v : H.Val}
    (hxy : ptrKeep op = false ∨ (x.isPtr = false ∧ y.isPtr = false)) (h : H.binVal st op x y = some v) : v.isPtr = false := by
  unfold H.binVal at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · rcases hxy with hk | ⟨hx, -⟩
      · rw [ptrBin_none hk] at h
        cases h
        rfl
      · simp [H.Val.isPtr] at hx
    · rcases hxy with hk | ⟨-, hy⟩
      · rw [ptrBin_none hk] at h
        cases h
        rfl
      · simp [H.Val.isPtr] at hy
    · cases h; rfl
    · cases h

/-- `ptrBin` keeps no pointer through `and` with `k` other than all ones, nor through `or` and `xor` with `k` other than `0`. -/
theorem ptrBin_none_at {op : BinOp} {k : Nat}
    (h : (op = .and ∧ (k == 2 ^ 256 - 1) = false) ∨ ((op = .or ∨ op = .xor) ∧ (k == 0) = false)) (b o : Nat) (p : Bool) :
    H.ptrBin op b o k p = none := by
  rcases h with ⟨rfl, hk⟩ | ⟨rfl | rfl, hk⟩ <;> simp only [H.ptrBin] <;> split <;> first | rfl | (subst_vars; simp at hk)

/-- `binVal` with an integer of word `k` as one operand, through which `ptrBin` keeps no pointer: no pointer. -/
theorem binVal_int_imm {st : H.State} {op : BinOp} {x y v : H.Val} {k : Nat} (hp : ∀ b o p, H.ptrBin op b o k p = none)
    (hxy : (∃ n, y = .int n k) ∨ ∃ n, x = .int n k) (h : H.binVal st op x y = some v) : v.isPtr = false := by
  unfold H.binVal at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · rcases hxy with ⟨n, hy⟩ | ⟨n, hx⟩
      · cases hy
        rw [hp] at h
        cases h
        rfl
      · cases hx
    · rcases hxy with ⟨n, hy⟩ | ⟨n, hx⟩
      · cases hy
      · cases hx
        rw [hp] at h
        cases h
        rfl
    · cases h; rfl
    · cases h

/-- `binVal` of the operands `a` and `b` of an operation that keeps no pointer through them (`ptrKeepAt`): no pointer. -/
theorem binVal_int_at {st : H.State} {e : HEnv} {op : BinOp} {a b : Operand} {x y v : H.Val}
    (hk : ptrKeepAt op a b = false) (ha : H.evalOp e a = some x) (hb : H.evalOp e b = some y)
    (h : H.binVal st op x y = some v) : v.isPtr = false := by
  unfold ptrKeepAt at hk
  split at hk
  all_goals first
    | exact binVal_int (.inl hk) h
    | (simp only [H.evalOp, Option.some.injEq] at ha hb
       subst_vars
       first
         | exact binVal_int_imm (ptrBin_none_at (.inl ⟨rfl, hk⟩)) (.inl ⟨_, rfl⟩) h
         | exact binVal_int_imm (ptrBin_none_at (.inl ⟨rfl, hk⟩)) (.inr ⟨_, rfl⟩) h
         | exact binVal_int_imm (ptrBin_none_at (.inr ⟨.inl rfl, hk⟩)) (.inl ⟨_, rfl⟩) h
         | exact binVal_int_imm (ptrBin_none_at (.inr ⟨.inl rfl, hk⟩)) (.inr ⟨_, rfl⟩) h
         | exact binVal_int_imm (ptrBin_none_at (.inr ⟨.inr rfl, hk⟩)) (.inl ⟨_, rfl⟩) h
         | exact binVal_int_imm (ptrBin_none_at (.inr ⟨.inr rfl, hk⟩)) (.inr ⟨_, rfl⟩) h)

theorem castVal_int {st : H.State} {op : CastOp} {x v : H.Val} {ty : Ty}
    (hx : castKeep op = false ∨ x.isPtr = false) (h : H.castVal st op x ty = some v) : v.isPtr = false := by
  unfold H.castVal at h
  split at h
  · cases h
  · split at h
    all_goals first
      | (simp [castKeep, H.Val.isPtr] at hx; done)
      | (simp only [Option.some.injEq] at *; subst_vars; rfl)
      | simp_all

theorem mapM_ofSonatina_int {rs : List Sonatina.Val} {vs : List H.Val} (h : rs.mapM ofSonatina = some vs) :
    ∀ v ∈ vs, v.isPtr = false :=
  mapM_some_forall h fun r _ v hv => by
    cases r with
    | int bits n =>
      simp only [ofSonatina, Option.some.injEq] at hv
      subst hv
      rfl
    | agg _ => simp [ofSonatina] at hv

/-- The EVM operations that read no memory give integers, and so does `evm_keccak256`. -/
theorem evmH_int {I : ExecutionEnv} {st : H.State} {op : EvmOp} {args : List H.Val} (h : intInst C (.base (.evm op [])) = true) :
    IntRes (H.evmH I st op args) := by
  unfold H.evmH
  simp only []
  split
  · trivial
  split
  · unfold H.liftFe
    split
    · trivial
    · trivial
    · dsimp only
      split
      · next vs hvs => exact mapM_ofSonatina_int hvs
      · trivial
  · next hmf =>
    cases op <;> simp_all [intInst]
    repeat' split
    all_goals first
      | trivial
      | exact IntRes.int _ _ _

section inst

variable {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {C : Nat → Bool}

set_option hygiene false in
/-- Closes a leaf of an instruction's case analysis: it stops, or gives an integer. -/
macro "int_close" : tactic => `(tactic| first
  | trivial
  | exact IntRes.int _ _ _
  | (refine IntRes.one ?_ _; rfl))

theorem stepInst_int_bin (hI : IntEnv C e) {op : BinOp} {a b : Operand} (h : intInst C (.base (.bin op a b)) = true) :
    IntRes (H.stepInst c I e st (.base (.bin op a b))) := by
  simp only [intInst, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
  unfold H.stepInst
  simp only []
  repeat' split
  all_goals first
    | int_close
    | exact IntRes.one (h.elim (fun hk => binVal_int_at hk ‹H.evalOp e a = some _› ‹H.evalOp e b = some _›
        ‹H.binVal _ _ _ _ = some _›) fun h => binVal_int (.inr ⟨intOp_spec hI h.1 ‹H.evalOp e a = some _›,
        intOp_spec hI h.2 ‹H.evalOp e b = some _›⟩) ‹H.binVal _ _ _ _ = some _›) _

theorem stepInst_int_cast (hI : IntEnv C e) {op : CastOp} {a : Operand} {ty : Ty}
    (h : intInst C (.base (.cast op a ty)) = true) : IntRes (H.stepInst c I e st (.base (.cast op a ty))) := by
  simp only [intInst, Bool.or_eq_true, Bool.not_eq_true'] at h
  unfold H.stepInst
  simp only []
  repeat' split
  all_goals first
    | int_close
    | exact IntRes.one (castVal_int (h.imp id fun h => intOp_spec hI h ‹H.evalOp e a = some _›) ‹H.castVal _ _ _ _ = some _›) _

/-- A `narrowCast` gives no pointer: its operand, bound where its value fits its declared integer type other than `i256`, is
    an integer. -/
theorem stepInst_narrowCast {f : HFunc} {i : HInst} (h : narrowCast f.decls i = true)
    (hok : ∀ o ∈ i.args, DefinedH.OperandOk f c.structs e o) : IntRes (H.stepInst c I e st i) := by
  obtain ⟨op, a, ty, w, rfl, hd, hw⟩ : ∃ op a ty w, i = .base (.cast op (.var a) ty) ∧ f.decls.lookup a = some (.int w) ∧
      w ≠ 256 := by
    unfold narrowCast at h
    split at h
    · rename_i op a ty
      split at h
      · rename_i w hd
        exact ⟨op, a, ty, w, rfl, hd, by simpa using h⟩
      · cases h
    · cases h
  obtain ⟨v, hv, hfit⟩ := hok (.var a) (by simp [HInst.args, HInst.skel, Inst.args])
  have hp : v.isPtr = false := by
    have hf := hfit a (.int w) rfl (DefinedH.decl_of_lookup hd)
    cases v <;> simp_all [Val.fitsIn, H.Val.isPtr]
  unfold H.stepInst
  simp only []
  repeat' split
  all_goals first
    | int_close
    | (obtain rfl := Option.some.inj (hv.symm.trans ‹H.evalOp e (.var a) = some _›)
       exact IntRes.one (castVal_int (.inr hp) ‹H.castVal _ _ _ _ = some _›) _)

theorem stepInst_int_select (hI : IntEnv C e) {x a b : Operand} (h : intInst C (.base (.select x a b)) = true) :
    IntRes (H.stepInst c I e st (.base (.select x a b))) := by
  simp only [intInst, Bool.and_eq_true] at h
  unfold H.stepInst
  simp only []
  repeat' split
  all_goals first
    | int_close
    | exact IntRes.one (intOp_spec hI h.1 ‹H.evalOp e a = some _›) _
    | exact IntRes.one (intOp_spec hI h.2 ‹H.evalOp e b = some _›) _

theorem stepInst_int_blackBox (hI : IntEnv C e) {a : Operand} (h : intInst C (.base (.blackBox a)) = true) :
    IntRes (H.stepInst c I e st (.base (.blackBox a))) := by
  simp only [intInst] at h
  unfold H.stepInst
  simp only []
  repeat' split
  all_goals first
    | int_close
    | exact IntRes.one (intOp_spec hI h ‹H.evalOp e a = some _›) _

theorem stepInst_int_evm {op : EvmOp} {args : List Operand} (h : intInst C (.base (.evm op args)) = true) :
    IntRes (H.stepInst c I e st (.base (.evm op args))) := by
  have h' : intInst C (.base (.evm op [])) = true := by cases op <;> simp_all [intInst]
  rw [StoWorld.stepInst_evm]
  split
  · split
    · exact evmH_int h'
    · trivial
  · trivial

/-- A base instruction that always gives integers. -/
theorem stepInst_int_pure {i : Inst} (h : intInst C (.base i) = true)
    (hp : ∀ op a b, i ≠ .bin op a b) (hc : ∀ op a ty, i ≠ .cast op a ty) (hs : ∀ x a b, i ≠ .select x a b)
    (he : ∀ op args, i ≠ .evm op args) (hb : ∀ a, i ≠ .blackBox a) : IntRes (H.stepInst c I e st (.base i)) := by
  cases i with
  | bin op a b => exact absurd rfl (hp op a b)
  | cast op a ty => exact absurd rfl (hc op a ty)
  | select x a b => exact absurd rfl (hs x a b)
  | evm op args => exact absurd rfl (he op args)
  | blackBox a => exact absurd rfl (hb a)
  | cmp | isZero | «not» | neg | clz | ctz | sat | symAddr | symSize | keccakWords =>
    unfold H.stepInst
    simp only []
    repeat' split
    all_goals int_close
  | _ => simp [intInst] at h

/-- An offset or reference from a base of the class: an integer. -/
theorem stepInst_int_base (hI : IntEnv C e) {i : HInst} {b : Operand} (h : intOp C b = true)
    (hi : (∃ ty idxs, i = .gep ty b idxs) ∨ (∃ ty idxs, i = .objProj ty b idxs) ∨ (∃ ty idx, i = .objIndex ty b idx) ∨
      (∃ n v k, i = .enumProj n b v k) ∨ (∃ n v, i = .enumAssertVariantRef n b v)) :
    IntRes (H.stepInst c I e st i) := by
  rcases hi with ⟨ty, idxs, rfl⟩ | ⟨ty, idxs, rfl⟩ | ⟨ty, idx, rfl⟩ | ⟨n, v, k, rfl⟩ | ⟨n, v, rfl⟩
  all_goals
    unfold H.stepInst
    simp only []
    repeat' split
  all_goals first
    | int_close
    | exact IntRes.one (intOp_spec hI h ‹H.evalOp e b = some _›) _
    | (have := intOp_spec hI h ‹H.evalOp e b = some _›; simp [H.Val.isPtr] at this)

/-- The other instructions of the class: integers. -/
theorem stepInst_int_other {i : HInst}
    (hi : (∃ a l, i = .mloadBytes a l) ∨ (∃ a ty, i = .truncNuw a ty) ∨ (∃ a, i = .bswap a) ∨ (∃ a, i = .enumTag a) ∨
      (∃ a v, i = .enumIsVariant a v) ∨ (∃ n a, i = .enumGetTag n a)) :
    IntRes (H.stepInst c I e st i) := by
  rcases hi with ⟨a, l, rfl⟩ | ⟨a, ty, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, v, rfl⟩ | ⟨n, a, rfl⟩
  all_goals
    unfold H.stepInst
    simp only []
    repeat' split
  all_goals int_close

/-- An instruction of the class, in an environment where the class holds integers, gives no pointer. -/
theorem stepInst_int (hI : IntEnv C e) {i : HInst} (h : intInst C i = true) : IntRes (H.stepInst c I e st i) := by
  cases i with
  | base i =>
    cases i with
    | bin op a b => exact stepInst_int_bin hI h
    | cast op a ty => exact stepInst_int_cast hI h
    | select x a b => exact stepInst_int_select hI h
    | evm op args => exact stepInst_int_evm h
    | blackBox a => exact stepInst_int_blackBox hI h
    | _ => exact stepInst_int_pure h (by simp) (by simp) (by simp) (by simp) (by simp)
  | gep ty b idxs => exact stepInst_int_base hI (by simpa [intInst] using h) (.inl ⟨ty, idxs, rfl⟩)
  | objProj ty b idxs => exact stepInst_int_base hI (by simpa [intInst] using h) (.inr (.inl ⟨ty, idxs, rfl⟩))
  | objIndex ty b idx => exact stepInst_int_base hI (by simpa [intInst] using h) (.inr (.inr (.inl ⟨ty, idx, rfl⟩)))
  | enumProj n b v k => exact stepInst_int_base hI (by simpa [intInst] using h) (.inr (.inr (.inr (.inl ⟨n, v, k, rfl⟩))))
  | enumAssertVariantRef n b v => exact stepInst_int_base hI (by simpa [intInst] using h) (.inr (.inr (.inr (.inr ⟨n, v, rfl⟩))))
  | mloadBytes a l => exact stepInst_int_other (.inl ⟨a, l, rfl⟩)
  | truncNuw a ty => exact stepInst_int_other (.inr (.inl ⟨a, ty, rfl⟩))
  | bswap a => exact stepInst_int_other (.inr (.inr (.inl ⟨a, rfl⟩)))
  | enumTag a => exact stepInst_int_other (.inr (.inr (.inr (.inl ⟨a, rfl⟩))))
  | enumIsVariant a v => exact stepInst_int_other (.inr (.inr (.inr (.inr (.inl ⟨a, v, rfl⟩)))))
  | enumGetTag n a => exact stepInst_int_other (.inr (.inr (.inr (.inr (.inr ⟨n, a, rfl⟩)))))
  | _ => simp [intInst] at h

end inst

/-! ## The class along a run -/

section run

variable {C : Nat → Bool} {f : HFunc}

theorem intOk_params (h : intOk C f = true) : ∀ p ∈ f.params, C p.1 = false := fun p hp => by
  simp only [intOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  exact h.1 p hp

theorem intOk_phis (h : intOk C f = true) {blk : HBlock} (hb : blk ∈ f.blocks) : ∀ φ ∈ blk.phis, C φ.dst = false :=
  fun φ hφ => by
    simp only [intOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    exact (h.2 blk hb).1 φ hφ

/-- A statement of `f` binds a variable of `C` only as the one `i256` result of an instruction of the class or a
    `narrowCast`. -/
theorem intOk_stmt (h : intOk C f = true) {blk : HBlock} (hb : blk ∈ f.blocks) {s : HStmt} (hs : s ∈ blk.body) :
    (∀ d ∈ s.dsts, C d.1 = false) ∨
      (∃ x, s.dsts = [(x, .int 256)]) ∧ (intInst C s.inst = true ∨ narrowCast f.decls s.inst = true) := by
  simp only [intOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  rcases (h.2 blk hb).2 s hs with h1 | ⟨⟨hl, ht⟩, hi⟩
  · exact .inl h1
  · refine .inr ⟨?_, hi⟩
    match hd : s.dsts, hl with
    | [(x, ty)], _ =>
      have hty : ty = .int 256 := ht (x, ty) (by simp [hd])
      exact ⟨x, by rw [hty]⟩
    | [], hl => simp at hl
    | _ :: _ :: _, hl => simp at hl

theorem intEnv_frame {e e₁ : HEnv} (hI : IntEnv C e) (hf : ∀ x, C x = true → e₁[x]? = e[x]?) : IntEnv C e₁ :=
  fun x hx v hv => hI x hx v (by rw [← hf x hx]; exact hv)

/-- Binding variables none of which is in the class keeps it. -/
theorem intEnv_bind_out {structs : List (String × List Ty)} {e e₁ : HEnv} {ds : List (Nat × Ty)} {vals : List H.Val}
    (hn : ∀ d ∈ ds, C d.1 = false) (hbv : H.bindVals structs e ds vals = some e₁) (hI : IntEnv C e) : IntEnv C e₁ :=
  intEnv_frame hI fun y hy => (DefinedH.bindVals_get hbv).1 y fun hm => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    rw [hn d hd] at hy
    cases hy

theorem fitsIn_int256 {structs : List (String × List Ty)} {v : H.Val} (h : v.fitsIn structs (.int 256) = true)
    (hp : v.isPtr = false) : ∃ n, v = .int 256 n ∧ n < 2 ^ 256 := by
  cases v with
  | int bits n =>
    simp only [Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hn⟩ := h
    exact ⟨n, rfl, hn⟩
  | ptr => simp [H.Val.isPtr] at hp
  | agg fs => simp [Val.fitsIn, Ty.fieldTys] at h
  | cref => simp [Val.fitsIn] at h

/-- A statement of `f` that goes on, its operands bound to values of their declared types, keeps the class's values
    integers. -/
theorem intEnv_step {c : H.Ctx} {I : ExecutionEnv} (hC : intOk C f = true) {blk : HBlock} (hb : blk ∈ f.blocks) {s : HStmt}
    (hs : s ∈ blk.body) {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hI : IntEnv C e)
    (hok : ∀ o ∈ s.inst.args, DefinedH.OperandOk f c.structs e o)
    (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) : IntEnv C e₁ := by
  rcases intOk_stmt hC hb hs with hn | ⟨⟨x, hd⟩, hi⟩
  · exact intEnv_bind_out hn hbv hI
  have hvals : ∀ v ∈ vals, v.isPtr = false := by
    cases h with
    | ok hi' =>
      have hR : IntRes (H.stepInst c I e st s.inst) := hi.elim (stepInst_int hI) (stepInst_narrowCast · hok)
      rw [hi'] at hR
      exact hR
    | alloca hs' => rw [hs'] at hi; simp [intInst, narrowCast] at hi
    | objAlloc hs' => rw [hs'] at hi; simp [intInst, narrowCast] at hi
    | malloc hs' => rw [hs'] at hi; simp [intInst, narrowCast] at hi
  have hframe := (DefinedH.bindVals_get hbv).1
  rw [hd] at hbv hframe
  match vals, hbv, hvals with
  | [v], hbv, hvals =>
    obtain ⟨hfit, hrest⟩ := MemLeg.bindVals_cons hbv
    have he₁ : e₁ = e.insert x v := by simpa [H.bindVals] using hrest.symm
    intro y hy w hw
    by_cases hxy : y = x
    · subst hxy
      rw [he₁, insert_get] at hw
      simp only [ite_true, Option.some.injEq] at hw
      subst hw
      exact fitsIn_int256 hfit (hvals _ (List.mem_singleton_self _))
    · rw [hframe y (by simpa using hxy)] at hw
      exact hI y hy w hw
  | [], hbv, _ => simp [H.bindVals] at hbv
  | _ :: _ :: _, hbv, _ => simp [H.bindVals] at hbv

/-- A call keeps them: its results are in no class. -/
theorem intEnv_call {structs : List (String × List Ty)} (hC : intOk C f = true) {blk : HBlock} (hb : blk ∈ f.blocks)
    {s : HStmt} (hs : s ∈ blk.body) {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as)) {e e₁ : HEnv}
    {vals : List H.Val} (hI : IntEnv C e) (hbv : H.bindVals structs e s.dsts vals = some e₁) : IntEnv C e₁ := by
  rcases intOk_stmt hC hb hs with hn | ⟨-, hi⟩
  · exact intEnv_bind_out hn hbv hI
  · rw [hsi] at hi
    simp [intInst, narrowCast] at hi

/-- Entering a block keeps them: its phis are in no class. -/
theorem intEnv_enter {structs : List (String × List Ty)} (hC : intOk C f = true) {blk : HBlock} (hb : blk ∈ f.blocks)
    {e e₁ : HEnv} {prev : Option Nat} (he : H.enter structs e prev blk = some e₁) (hI : IntEnv C e) : IntEnv C e₁ :=
  intEnv_frame hI fun y hy => MemLeg.enter_get he y fun hm => by
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hm
    rw [intOk_phis hC hb φ hφ] at hy
    cases hy

/-- The parameters bound, the class has no value: none is in it. -/
theorem intEnv_init {structs : List (String × List Ty)} (hC : intOk C f = true) {args : List H.Val} {e : HEnv}
    (hbv : H.bindVals structs {} f.params args = some e) : IntEnv C e :=
  intEnv_bind_out (fun p hp => intOk_params hC p hp) hbv fun _ _ _ h => by simp at h

/-- With no class (facts from loads only), the check passes. -/
theorem intOk_none (f : HFunc) : intOk (fun _ => false) f = true := by
  simp [intOk]

end run

end Fe.Sonatina.Stage3.Place.StoFwd
