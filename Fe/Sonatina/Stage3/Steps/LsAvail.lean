import Fe.Sonatina.Cfg.MemAvailRead
import Fe.Sonatina.Stage3.Steps.AliasGen
import Fe.Sonatina.Stage3.Steps.DefFacts
import Fe.Sonatina.Stage3.Steps.LsrVal
import Fe.Sonatina.Stage3.Steps.LsrSpec
import Fe.Sonatina.Stage3.Steps.GepFold

/-!
# The availability facts of `load_store`: the addresses (`s3/loops`, tier A)

The address statements (`MemAvail.addrStep`: a `gep` or `obj.proj` with immediate indices, an `obj.index` by an immediate in
bounds, `bitcast` to a pointer, `ptr_to_int` to `i256`, `int_to_ptr` to a pointer, `add` of an `i256` immediate) are a `DefFacts.DefSpec` (`addrSpec`): each gives a value that depends on its base's value alone
(`addrVal`), so `DefPoint` carries "an address variable in scope holds what its definition computes from its base".  The roots
(`alloca`, `evm_malloc`, `obj.alloc`) are not in the spec (their value depends on the state); `RootInv` says what a run keeps of them: a bound
root is a pointer at offset 0 to a block whose size and cell count are equal (from the allocation, and `State.Ext.dims` after), and
two roots are two blocks.  `norm_sound`: an address operand that `norm` reads to `(r, d)` is, where it is in scope, the pointer
`d` bytes into the block of the root `r`.
-/

namespace Fe.Sonatina.Stage3.Place.LsAvail

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.AliasGen (same_stmt mem_of_idx domAt_after)
open Fe.Sonatina.Stage3.Place.GepFold (gepOffset_congr)

/-! ## The definition a variable has -/

theorem defStmt_pos {f : HFunc} (hP : hPre f = true) {x : Nat} {s : HStmt} (h : defStmt f x = some s) :
    ∃ (b k : Nat) (blk : HBlock), f.block? b = some blk ∧ blk.body[k]? = some s ∧ x ∈ s.dsts.map (·.1) := by
  unfold defStmt at h
  obtain ⟨blk, hbm, hf⟩ := List.exists_of_findSome?_eq_some h
  have hs := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
  refine ⟨blk.id, k, blk, hblock?_of_mem hP hbm, hk, ?_⟩
  simp only [List.any_eq_true, beq_iff_eq] at hp
  obtain ⟨d, hd, hdx⟩ := hp
  exact List.mem_map.mpr ⟨d, hd, hdx⟩

/-- The statement at `(b, k)` that defines `x` is the one `defStmt` finds. -/
theorem defStmt_of_pos {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} {x : Nat}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hx : x ∈ s.dsts.map (·.1)) :
    defStmt f x = some s := by
  have hdef : ∃ s', defStmt f x = some s' := by
    cases hn : defStmt f x with
    | some s' => exact ⟨s', rfl⟩
    | none =>
      exfalso
      unfold defStmt at hn
      rw [List.findSome?_eq_none_iff] at hn
      have hmem := List.mem_of_find?_eq_some hb
      have h1 := hn blk hmem
      rw [List.find?_eq_none] at h1
      have hsm := List.mem_of_getElem? hs
      obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hx
      have := h1 s hsm
      simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at this
      exact this d hd hdx
  obtain ⟨s', hs'⟩ := hdef
  obtain ⟨b', k', blk', hb', hs'', hx'⟩ := defStmt_pos hP hs'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs hx hb' hs'' hx'
  exact hs'

/-- A root: a variable whose definition is an `alloca` or an `evm_malloc`. -/
def RootVar (f : HFunc) (x : Nat) : Prop := ∃ s, defStmt f x = some s ∧ isRoot s = true

/-! ## The address statements as a `DefSpec` -/

/-- The value an address statement gives from its base's value. -/
def addrVal : AddrStep → H.Val → Option H.Val
  | .gep _ _ d, .ptr b o => some (.ptr b ((o + d) % 2 ^ 256))
  | .gep _ _ d, .int _ n => some (.int 256 ((n + d) % 2 ^ 256))
  | .gep .., _ => none
  | .cast op _ ty, v => LsrVal.castV op ty v
  | .add _ k, .ptr b o => some (.ptr b ((o + k) % 2 ^ 256))
  | .add _ k, .int bits n => if bits = 256 then some (.int 256 (BinOp.add.eval 256 n k)) else none
  | .add .., _ => none

theorem add_eval_comm (bits x y : Nat) : BinOp.add.eval bits x y = BinOp.add.eval bits y x := by
  simp [BinOp.eval, Int.add_comm]

theorem castVal_addr (st : H.State) {op : CastOp} {ty : Ty}
    (h : (op = .bitcast ∧ ∃ t, ty = .ptr t) ∨ (op = .ptrToInt ∧ ty = .int 256) ∨ (op = .intToPtr ∧ ∃ t, ty = .ptr t))
    (x : H.Val) : H.castVal st op x ty = LsrVal.castV op ty x := by
  rcases h with ⟨rfl, t, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, t, rfl⟩ <;> cases x <;>
    simp [H.castVal, LsrVal.castV, Ty.value, Ty.bits, widths, H.State.word, H.Val.word, H.Val.bits]

/-- What an address statement is: one result, and either a `gep`, an `obj.proj` (the `gep` with a leading `0`) or an
    `obj.index` by an immediate below the array's length, of its base with the immediate indices `is` that add `d` bytes, a
    cast that keeps a pointer, or an `add` of the base and the `i256` immediate `k`, in either order. -/
theorem addrStep_spec {structs : List (String × List Ty)} {s : HStmt} {a : AddrStep}
    (h : addrStep structs s = some a) :
    (∃ y ty, s.dsts = [(y, ty)]) ∧
      ((∃ b τ is d, a = .gep b (.ptr τ) d ∧ gepImm structs (.ptr τ) is = some d ∧
          (s.inst = .gep (.ptr τ) (.var b) is ∨
            (∃ idxs, is = .imm 256 0 :: idxs ∧ s.inst = .objProj τ (.var b) idxs) ∨
            (∃ el len w i, τ = .array el len ∧ is = [.imm 256 0, .imm w i] ∧ i < len ∧
              s.inst = .objIndex (.array el len) (.var b) (.imm w i)))) ∨
       (∃ op x ty, s.inst = .base (.cast op (.var x) ty) ∧ a = .cast op x ty ∧
         ((op = .bitcast ∧ ∃ t, ty = .ptr t) ∨ (op = .ptrToInt ∧ ty = .int 256) ∨ (op = .intToPtr ∧ ∃ t, ty = .ptr t))) ∨
       (∃ b k, a = .add b k ∧ (s.inst = .base (.bin .add (.var b) (.imm 256 k)) ∨
         s.inst = .base (.bin .add (.imm 256 k) (.var b))))) := by
  unfold addrStep at h
  split at h
  · next ds i d τ b idxs hd hi =>
    cases hg : gepImm structs (.ptr τ) idxs with
    | none => simp [hg] at h
    | some dd =>
      simp only [hg, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨⟨d.1, d.2, hd⟩, Or.inl ⟨b, τ, idxs, dd, rfl, hg, .inl hi⟩⟩
  · next ds i d τ b idxs hd hi =>
    cases hg : gepImm structs (.ptr τ) (.imm 256 0 :: idxs) with
    | none => simp [hg] at h
    | some dd =>
      simp only [hg, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨⟨d.1, d.2, hd⟩, Or.inl ⟨b, τ, _, dd, rfl, hg, .inr (.inl ⟨idxs, rfl, hi⟩)⟩⟩
  · next ds i d el len b w k hd hi =>
    split at h
    · next hk =>
      cases hg : gepImm structs (.ptr (.array el len)) [.imm 256 0, .imm w k] with
      | none => simp [hg] at h
      | some dd =>
        simp only [hg, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨⟨d.1, d.2, hd⟩, Or.inl ⟨b, _, _, dd, rfl, hg, .inr (.inr ⟨el, len, w, k, rfl, rfl, hk, hi⟩)⟩⟩
    · cases h
  · next ds i d x t hd hi =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨⟨d.1, d.2, hd⟩, Or.inr (Or.inl ⟨.bitcast, x, .ptr t, hi, rfl, Or.inl ⟨rfl, t, rfl⟩⟩)⟩
  · next ds i d x hd hi =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨⟨d.1, d.2, hd⟩, Or.inr (Or.inl ⟨.ptrToInt, x, .int 256, hi, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)⟩
  · next ds i d x t hd hi =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨⟨d.1, d.2, hd⟩, Or.inr (Or.inl ⟨.intToPtr, x, .ptr t, hi, rfl, Or.inr (Or.inr ⟨rfl, t, rfl⟩)⟩)⟩
  · next ds i d b k hd hi =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨⟨d.1, d.2, hd⟩, Or.inr (Or.inr ⟨b, k, rfl, .inl hi⟩)⟩
  · next ds i d k b hd hi =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨⟨d.1, d.2, hd⟩, Or.inr (Or.inr ⟨b, k, rfl, .inr hi⟩)⟩
  · cases h

/-- An address statement's base is an operand of its instruction. -/
theorem addrStep_base_op {structs : List (String × List Ty)} {s : HStmt} {a : AddrStep}
    (h : addrStep structs s = some a) : Operand.var a.base ∈ s.inst.ops := by
  rcases (addrStep_spec h).2 with ⟨b, τ, is, d, rfl, -, hi | ⟨idxs, -, hi⟩ | ⟨el, len, w, i, -, -, -, hi⟩⟩ |
      ⟨op, x, ty, hi, rfl, -⟩ | ⟨b, k, rfl, hi | hi⟩ <;> simp [hi, HInst.ops, Inst.args, AddrStep.base]

/-- An address statement calls nothing. -/
theorem addrStep_not_call {structs : List (String × List Ty)} {s : HStmt} {a : AddrStep}
    (h : addrStep structs s = some a) (g : String) (as : List Operand) : s.inst ≠ .base (.call g as) := by
  rcases (addrStep_spec h).2 with ⟨b, τ, is, d, -, -, hi | ⟨idxs, -, hi⟩ | ⟨el, len, w, i, -, -, -, hi⟩⟩ |
      ⟨op, x, ty, hi, -, -⟩ | ⟨b, k, -, hi | hi⟩ <;> rw [hi] <;> intro hc <;> cases hc

/-- An immediate index list's operands are immediates. -/
theorem mapM_immVal_imm : ∀ {idxs : List Operand} {vs : List H.Val}, idxs.mapM immVal = some vs →
    ∀ o ∈ idxs, ∃ b k, o = .imm b k
  | [], vs, _, o, ho => by cases ho
  | x :: xs, vs, h, o, ho => by
    rw [List.mapM_cons] at h
    cases x with
    | var y => simp [immVal] at h
    | imm b k =>
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨b, k, rfl⟩
      · cases hl : xs.mapM immVal with
        | none => simp [immVal, hl] at h
        | some ws => exact mapM_immVal_imm hl o ho

theorem gepImm_imm {structs : List (String × List Ty)} {ty : Ty} {is : List Operand} {d : Nat}
    (hg : gepImm structs ty is = some d) : ∀ o ∈ is, ∃ b k, o = .imm b k := by
  unfold gepImm at hg
  cases hm : is.mapM immVal with
  | none => simp [hm] at hg
  | some vs => exact mapM_immVal_imm hm

/-- An address statement's operands are its base and immediates. -/
theorem addrStep_ops {structs : List (String × List Ty)} {s : HStmt} {a : AddrStep}
    (h : addrStep structs s = some a) : ∀ o ∈ s.inst.ops, o = .var a.base ∨ ∃ b k, o = .imm b k := by
  intro o ho
  rcases (addrStep_spec h).2 with ⟨b, τ, is, d, rfl, hg, hi | ⟨idxs, rfl, hi⟩ | ⟨el, len, w, i, rfl, rfl, -, hi⟩⟩ |
      ⟨op, x, ty, hi, rfl, -⟩ | ⟨b, k, rfl, hi | hi⟩
  · rw [hi] at ho
    simp only [HInst.ops, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact .inl rfl
    · exact .inr (gepImm_imm hg o ho)
  · rw [hi] at ho
    simp only [HInst.ops, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact .inl rfl
    · exact .inr (gepImm_imm hg o (List.mem_cons_of_mem _ ho))
  · rw [hi] at ho
    simp only [HInst.ops, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨w, i, rfl⟩
  · rw [hi] at ho
    simp only [HInst.ops, Inst.args, List.mem_singleton] at ho
    exact .inl ho
  · rw [hi] at ho
    simp only [HInst.ops, Inst.args, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨256, k, rfl⟩
  · rw [hi] at ho
    simp only [HInst.ops, Inst.args, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact .inr ⟨256, k, rfl⟩
    · exact .inl rfl

/-- An address statement is no root statement. -/
theorem addrStep_not_root {structs : List (String × List Ty)} {s : HStmt} {a : AddrStep}
    (h : addrStep structs s = some a) : isRoot s = false := by
  rcases (addrStep_spec h).2 with ⟨b, τ, is, d, -, -, hi | ⟨idxs, -, hi⟩ | ⟨el, len, w, i, -, -, -, hi⟩⟩ |
      ⟨op, x, ty, hi, -, -⟩ | ⟨b, k, -, hi | hi⟩ <;> simp [isRoot, hi]

/-- An address statement allocates nothing. -/
theorem addrStep_not_alloc {structs : List (String × List Ty)} {s : HStmt} {a : AddrStep}
    (h : addrStep structs s = some a) :
    (∀ ty, s.inst ≠ .base (.alloca ty)) ∧ (∀ ty, s.inst ≠ .objAlloc ty) ∧ ∀ x, s.inst ≠ .base (.malloc x) := by
  rcases (addrStep_spec h).2 with ⟨b, τ, is, d, -, -, hi | ⟨idxs, -, hi⟩ | ⟨el, len, w, i, -, -, -, hi⟩⟩ |
      ⟨op, x, ty, hi, -, -⟩ | ⟨b, k, -, hi | hi⟩ <;> refine ⟨fun _ hc => ?_, fun _ hc => ?_, fun _ hc => ?_⟩ <;> rw [hi] at hc <;>
      cases hc

/-- Immediate indices evaluate to their integers, whatever the environment. -/
theorem mapM_imm (e : HEnv) : ∀ {idxs : List Operand} {vs : List H.Val},
    idxs.mapM immVal = some vs →
      idxs.mapM (H.evalOp e) = some vs ∧ ∀ v ∈ vs, ∃ b k, v = .int b k
  | [], vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun v hv => by cases hv⟩
  | o :: os, vs, h => by
    rw [List.mapM_cons] at h
    cases o with
    | var x => simp [immVal] at h
    | imm b k =>
      simp only [immVal, Option.bind_eq_bind, Option.bind_some] at h
      cases hl : os.mapM immVal with
      | none => simp [hl] at h
      | some ws =>
        simp only [hl, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := mapM_imm e hl
        refine ⟨?_, fun v hv => ?_⟩
        · rw [List.mapM_cons, h1]; rfl
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact ⟨b, k, rfl⟩
          · exact h2 v hv

theorem word_int (st : H.State) (b k : Nat) : st.word (.int b k) = k := rfl

/-- The offset `gepImm` reads is the one H computes at any state: the indices are immediates. -/
theorem gepImm_offset {structs : List (String × List Ty)} (e : HEnv) (st : H.State) {ty : Ty} {is : List Operand} {d : Nat}
    (hg : gepImm structs ty is = some d) :
    ∃ vs, is.mapM (H.evalOp e) = some vs ∧ vs.all H.Val.isScalar = true ∧ H.gepOffset structs st.word ty vs = some d := by
  unfold gepImm at hg
  cases hm : is.mapM immVal with
  | none => simp [hm] at hg
  | some vs =>
    simp only [hm] at hg
    obtain ⟨hmap, hint⟩ := mapM_imm e hm
    refine ⟨vs, hmap, List.all_eq_true.mpr fun v hv => ?_, ?_⟩
    · obtain ⟨b', k', rfl⟩ := hint v hv
      rfl
    · rw [gepOffset_congr structs (w' := immWord) vs ty (fun v hv => by
        obtain ⟨b', k', rfl⟩ := hint v hv
        rfl)]
      exact hg

/-- An address statement gives what `addrVal` computes from its base's value, and is stuck where that is none. -/
theorem stepInst_addr_val {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt} {a : AddrStep}
    (ha : addrStep c.structs s = some a) :
    (∀ w, (e[a.base]?).bind (addrVal a) = some w → H.stepInst c I e st s.inst = .ok [w] st) ∧
      ((e[a.base]?).bind (addrVal a) = none → ∃ why, H.stepInst c I e st s.inst = .stuck why) := by
  rcases (addrStep_spec ha).2 with ⟨b, τ, is, d, rfl, hg, hi | ⟨idxs, rfl, hi⟩ | ⟨el, len, w₀, i, rfl, rfl, hlt, hi⟩⟩ |
      ⟨op, x, ty, hi, rfl, hop⟩ | ⟨b, k, rfl, hi⟩
  · obtain ⟨vs, hmap, hall, hoff⟩ := gepImm_offset e st hg
    rw [hi]
    cases hb : e[b]? with
    | none => exact ⟨fun w hw => by simp [AddrStep.base, hb] at hw, fun _ => by simp [H.stepInst, H.evalOp, hb]⟩
    | some v =>
      cases v with
      | ptr blk o =>
        exact ⟨fun w hw => by
          simp only [AddrStep.base, hb, Option.bind_some, addrVal, Option.some.injEq] at hw
          subst hw
          simp [H.stepInst, H.evalOp, hmap, hb, hall, hoff, H.Val.isScalar], fun hn => by
          simp [AddrStep.base, hb, addrVal] at hn⟩
      | int n k =>
        exact ⟨fun w hw => by
          simp only [AddrStep.base, hb, Option.bind_some, addrVal, Option.some.injEq] at hw
          subst hw
          simp [H.stepInst, H.evalOp, hmap, hb, hall, hoff, H.Val.isScalar], fun hn => by
          simp [AddrStep.base, hb, addrVal] at hn⟩
      | agg _ =>
        exact ⟨fun w hw => by simp [AddrStep.base, hb, addrVal] at hw,
          fun _ => by simp [H.stepInst, H.evalOp, hmap, hb, H.Val.isScalar]⟩
      | cref _ _ _ =>
        exact ⟨fun w hw => by simp [AddrStep.base, hb, addrVal] at hw,
          fun _ => by simp [H.stepInst, H.evalOp, hmap, hb, H.Val.isScalar]⟩
  · obtain ⟨vs, hmap, hall, hoff⟩ := gepImm_offset e st hg
    rw [List.mapM_cons] at hmap
    simp only [H.evalOp, Option.bind_eq_bind, Option.bind_some] at hmap
    cases hm : idxs.mapM (H.evalOp e) with
    | none => simp [hm] at hmap
    | some vs' =>
      simp only [hm, Option.bind_some, Option.pure_def, Option.some.injEq] at hmap
      subst hmap
      have hall' : vs'.all H.Val.isScalar = true := by simpa [H.Val.isScalar] using hall
      rw [hi]
      cases hb : e[b]? with
      | none => exact ⟨fun w hw => by simp [AddrStep.base, hb] at hw, fun _ => by simp [H.stepInst, H.evalOp, hb]⟩
      | some v =>
        cases v with
        | ptr blk o =>
          exact ⟨fun w hw => by
            simp only [AddrStep.base, hb, Option.bind_some, addrVal, Option.some.injEq] at hw
            subst hw
            simp [H.stepInst, H.evalOp, hm, hb, hall', hoff, H.Val.isScalar], fun hn => by
            simp [AddrStep.base, hb, addrVal] at hn⟩
        | int n k =>
          exact ⟨fun w hw => by
            simp only [AddrStep.base, hb, Option.bind_some, addrVal, Option.some.injEq] at hw
            subst hw
            simp [H.stepInst, H.evalOp, hm, hb, hall', hoff, H.Val.isScalar], fun hn => by
            simp [AddrStep.base, hb, addrVal] at hn⟩
        | agg _ =>
          exact ⟨fun w hw => by simp [AddrStep.base, hb, addrVal] at hw,
            fun _ => by simp [H.stepInst, H.evalOp, hm, hb, H.Val.isScalar]⟩
        | cref _ _ _ =>
          exact ⟨fun w hw => by simp [AddrStep.base, hb, addrVal] at hw,
            fun _ => by simp [H.stepInst, H.evalOp, hm, hb, H.Val.isScalar]⟩
  · obtain ⟨vs, hmap, -, hoff⟩ := gepImm_offset e st hg
    simp only [List.mapM_cons, List.mapM_nil, H.evalOp, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at hmap
    subst hmap
    rw [hi]
    cases hb : e[b]? with
    | none => exact ⟨fun w hw => by simp [AddrStep.base, hb] at hw, fun _ => by simp [H.stepInst, H.evalOp, hb]⟩
    | some v =>
      cases v with
      | ptr blk o =>
        exact ⟨fun w hw => by
          simp only [AddrStep.base, hb, Option.bind_some, addrVal, Option.some.injEq] at hw
          subst hw
          simp [H.stepInst, H.evalOp, hb, hoff, H.Val.isScalar, word_int, hlt], fun hn => by
          simp [AddrStep.base, hb, addrVal] at hn⟩
      | int n k =>
        exact ⟨fun w hw => by
          simp only [AddrStep.base, hb, Option.bind_some, addrVal, Option.some.injEq] at hw
          subst hw
          simp [H.stepInst, H.evalOp, hb, hoff, H.Val.isScalar], fun hn => by
          simp [AddrStep.base, hb, addrVal] at hn⟩
      | agg _ =>
        exact ⟨fun w hw => by simp [AddrStep.base, hb, addrVal] at hw,
          fun _ => by simp [H.stepInst, H.evalOp, hb, H.Val.isScalar]⟩
      | cref _ _ _ =>
        exact ⟨fun w hw => by simp [AddrStep.base, hb, addrVal] at hw,
          fun _ => by simp [H.stepInst, H.evalOp, hb, H.Val.isScalar]⟩
  · rw [hi]
    cases hx : e[x]? with
    | none => exact ⟨fun w hw => by simp [AddrStep.base, hx] at hw, fun _ => by simp [H.stepInst, H.evalOp, hx]⟩
    | some v =>
      have hc := castVal_addr st hop v
      cases v with
      | agg _ =>
        exact ⟨fun w hw => by simp [AddrStep.base, hx, addrVal, LsrVal.castV] at hw,
          fun _ => by simp [H.stepInst, H.evalOp, hx, H.Val.isScalar]⟩
      | cref _ _ _ =>
        exact ⟨fun w hw => by simp [AddrStep.base, hx, addrVal, LsrVal.castV] at hw,
          fun _ => by simp [H.stepInst, H.evalOp, hx, H.Val.isScalar]⟩
      | ptr blk o =>
        exact ⟨fun w hw => by
          simp only [AddrStep.base, hx, Option.bind_some, addrVal] at hw
          rw [← hc] at hw
          simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, hw], fun hn => by
          simp [AddrStep.base, hx, addrVal, LsrVal.castV] at hn⟩
      | int n k =>
        exact ⟨fun w hw => by
          simp only [AddrStep.base, hx, Option.bind_some, addrVal] at hw
          rw [← hc] at hw
          simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, hw], fun hn => by
          simp [AddrStep.base, hx, addrVal, LsrVal.castV] at hn⟩
  · have hgen : BinOp.add.generic = false := rfl
    cases hb : e[b]? with
    | none =>
      exact ⟨fun w hw => by simp [AddrStep.base, hb] at hw, fun _ => by
        rcases hi with hi | hi <;> simp [hi, H.stepInst, H.evalOp, hb, H.Val.isScalar]⟩
    | some v =>
      cases v with
      | ptr blk o =>
        exact ⟨fun w hw => by
          simp only [AddrStep.base, hb, Option.bind_some, addrVal, Option.some.injEq] at hw
          subst hw
          rcases hi with hi | hi <;>
            simp [hi, H.stepInst, H.evalOp, hb, H.Val.isScalar, H.binVal, H.ptrBin, H.Val.bits, hgen], fun hn => by
          simp [AddrStep.base, hb, addrVal] at hn⟩
      | int bits n =>
        by_cases hbits : bits = 256
        · subst hbits
          exact ⟨fun w hw => by
            simp only [AddrStep.base, hb, Option.bind_some, addrVal, ite_true, Option.some.injEq] at hw
            subst hw
            rcases hi with hi | hi <;>
              simp [hi, H.stepInst, H.evalOp, hb, H.Val.isScalar, H.binVal, H.Val.bits, hgen, add_eval_comm 256 k n],
            fun hn => by simp [AddrStep.base, hb, addrVal] at hn⟩
        · exact ⟨fun w hw => by simp [AddrStep.base, hb, addrVal, hbits] at hw, fun _ => by
            rcases hi with hi | hi <;> simp [hi, H.stepInst, H.evalOp, hb, H.Val.isScalar, H.binVal, H.Val.bits, hgen, hbits,
              Ne.symm hbits]⟩
      | agg _ =>
        exact ⟨fun w hw => by simp [AddrStep.base, hb, addrVal] at hw, fun _ => by
          rcases hi with hi | hi <;> simp [hi, H.stepInst, H.evalOp, hb, H.Val.isScalar]⟩
      | cref _ _ _ =>
        exact ⟨fun w hw => by simp [AddrStep.base, hb, addrVal] at hw, fun _ => by
          rcases hi with hi | hi <;> simp [hi, H.stepInst, H.evalOp, hb, H.Val.isScalar]⟩

/-- A statement of the address analysis that gives values gives what its definition computes from its base. -/
theorem stepInst_addr {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {a : AddrStep}
    {vals : List H.Val} (ha : addrStep c.structs s = some a) (hi : H.stepInst c I e st s.inst = .ok vals st') :
    ∃ w, (e[a.base]?).bind (addrVal a) = some w ∧ vals = [w] ∧ st' = st := by
  have hv := stepInst_addr_val (I := I) (e := e) (st := st) ha
  cases hw : (e[a.base]?).bind (addrVal a) with
  | none =>
    obtain ⟨why, hs⟩ := hv.2 hw
    rw [hs] at hi
    cases hi
  | some w =>
    rw [hv.1 w hw] at hi
    cases hi
    exact ⟨w, rfl, rfl, rfl⟩

/-- The address statements, with the values they compute from their bases. -/
def addrSpec (c : H.Ctx) : DefSpec c where
  supp s := (addrStep c.structs s).isSome
  val s e _ := (addrStep c.structs s).bind fun a => (e[a.base]?).bind (addrVal a)
  Q _ := True
  single {s} h := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    exact (addrStep_spec ha).1
  run {I e st st' s vals} h _ hs := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    cases hs with
    | ok hi =>
      obtain ⟨w, hw, rfl, -⟩ := stepInst_addr ha hi
      exact ⟨w, by simp [ha, hw], rfl⟩
    | alloca hs' => exact absurd hs' ((addrStep_not_alloc ha).1 _)
    | objAlloc hs' => exact absurd hs' ((addrStep_not_alloc ha).2.1 _)
    | malloc hs' => exact absurd hs' ((addrStep_not_alloc ha).2.2 _)
  agree {s e e' st} h hn := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    have hb : e'[a.base]? = e[a.base]? := hn _ (addrStep_base_op ha) a.base (by simp [Operand.ids])
    simp only [ha, Option.bind_some, hb]
  stab _ _ _ := rfl

/-! ## The roots

What a run keeps of the values of the roots: a bound root is a pointer to offset 0 of a block whose size and cell count are
one number (the allocation made it so, `State.Ext.dims` keeps it), and two roots are two blocks (an allocation takes the next
block id, above every pointer the environment holds). -/

def RootInv (f : HFunc) (e : HEnv) (st : H.State) : Prop :=
  (∀ x v, RootVar f x → e[x]? = some v → ∃ blk m, v = .ptr blk 0 ∧ st.dims blk = some (m, m)) ∧
  (∀ x y b₁ b₂ o₁ o₂, RootVar f x → RootVar f y → x ≠ y → e[x]? = some (.ptr b₁ o₁) → e[y]? = some (.ptr b₂ o₂) →
    b₁ ≠ b₂)

theorem dims_lt {st : H.State} {b : Nat} {p : Nat × Nat} (h : st.dims b = some p) : b < st.blocks.size := by
  unfold State.dims at h
  cases hb : st.blocks[b]? with
  | none => simp [hb] at h
  | some blk => exact (Array.getElem?_eq_some_iff.mp hb).1

/-- An environment and a state with the same roots' values and a state that keeps the blocks. -/
theorem rootInv_frame {f : HFunc} {e e₁ : HEnv} {st st' : H.State} (hR : RootInv f e st) (hext : st.Ext st')
    {dd : List Nat} (hfr : ∀ x, RootVar f x → x ∉ dd)
    (hb : ∀ k, k ∉ dd → e₁[k]? = e[k]?) : RootInv f e₁ st' := by
  refine ⟨fun x v hx hv => ?_, fun x y b₁ b₂ o₁ o₂ hx hy hxy h1 h2 => ?_⟩
  · rw [hb x (hfr x hx)] at hv
    obtain ⟨blk, m, rfl, hd⟩ := hR.1 x v hx hv
    exact ⟨blk, m, rfl, by rw [hext.dims blk (dims_lt hd)]; exact hd⟩
  · rw [hb x (hfr x hx)] at h1
    rw [hb y (hfr y hy)] at h2
    exact hR.2 x y b₁ b₂ o₁ o₂ hx hy hxy h1 h2

theorem dims_alloc_new (st : H.State) (k : H.BlockKind) (n addr : Nat) (fresh : List UInt8) (hf : fresh.length = n) :
    (st.alloc k n addr fresh).dims st.blocks.size = some (n, n) := by
  unfold State.dims
  rw [alloc_get?]
  simp [hf]

theorem dims_allocObj_new (st : H.State) (n addr : Nat) (fresh : List UInt8) (hf : fresh.length = n) :
    (st.allocObj n addr fresh).dims st.blocks.size = some (n, n) := by
  unfold State.dims
  rw [allocObj_get?]
  simp [hf]

/-- A root statement that runs gives a pointer to a new block, whose size and cell count are one number. -/
theorem root_run {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    (hr : isRoot s = true) (h : HStep c I e st s (.ok vals st')) :
    ∃ n, vals = [.ptr st.blocks.size 0] ∧ st'.dims st.blocks.size = some (n, n) := by
  unfold isRoot at hr
  split at hr
  · next d ty hd hi =>
    cases h with
    | ok hi' => rw [hi] at hi'; simp [H.stepInst] at hi'
    | alloca hs' hn ha hf => exact ⟨_, rfl, dims_alloc_new _ _ _ _ _ hf⟩
    | objAlloc hs' => rw [hi] at hs'; cases hs'
    | malloc hs' => rw [hi] at hs'; cases hs'
  · next d a hd hi =>
    cases h with
    | ok hi' => rw [hi] at hi'; simp [H.stepInst] at hi'
    | alloca hs' => rw [hi] at hs'; cases hs'
    | objAlloc hs' => rw [hi] at hs'; cases hs'
    | malloc hs' hv hsc hbud ha hf =>
      exact ⟨_, rfl, dims_alloc_new st .malloc _ _ _ hf⟩
  · next d ty hd hi =>
    cases h with
    | ok hi' => rw [hi] at hi'; simp [H.stepInst] at hi'
    | alloca hs' => rw [hi] at hs'; cases hs'
    | objAlloc hs' hn ha hf => exact ⟨_, rfl, dims_allocObj_new _ _ _ _ hf⟩
    | malloc hs' => rw [hi] at hs'; cases hs'
  · cases hr

theorem isRoot_dsts {s : HStmt} (h : isRoot s = true) : ∃ d, s.dsts = [d] := by
  unfold isRoot at h
  split at h
  · next d _ hd _ => exact ⟨d, hd⟩
  · next d _ hd _ => exact ⟨d, hd⟩
  · next d _ hd _ => exact ⟨d, hd⟩
  · cases h

/-- A root variable is no result of a statement that is not a root statement. -/
theorem rootVar_not_dst {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hnr : isRoot s = false) {x : Nat}
    (hx : RootVar f x) : x ∉ s.dsts.map (·.1) := by
  intro hm
  obtain ⟨s', hd, hr⟩ := hx
  rw [defStmt_of_pos hP hb hs hm] at hd
  obtain rfl := Option.some.inj hd
  rw [hnr] at hr
  cases hr

/-- A root variable is no phi of any block. -/
theorem rootVar_not_phi {f : HFunc} (hP : hPre f = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    {x : Nat} (hx : RootVar f x) : x ∉ blk.phis.map (·.dst) := by
  intro hm
  obtain ⟨s, hd, -⟩ := hx
  obtain ⟨ba, ka, bl, hbA, hsA, hxA⟩ := defStmt_pos hP hd
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  obtain ⟨φ, hφ, hφx⟩ := List.mem_map.mp hm
  exact (stmtAt_of_hblock hbA hsA hxA).not_phi (uniqueDefs_of hP) hmem (φ := φ) (by simpa [H.HBlock.skel] using hφ) hφx

/-- Entering a block keeps the roots' values. -/
theorem rootInv_enter {f : HFunc} (hP : hPre f = true) {structs : List (String × List Ty)} {e e₁ : HEnv} {st : H.State}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hR : RootInv f e st)
    (he : H.enter structs e prev blk = some e₁) : RootInv f e₁ st :=
  rootInv_frame hR (H.State.Ext.refl st) (fun _ hx => rootVar_not_phi hP hb hx) (enter_get he)

/-- A statement that is not a root statement keeps the roots' values. -/
theorem rootInv_nonroot {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) (hnr : isRoot s = false) {structs : List (String × List Ty)} {e e₁ : HEnv}
    {st st' : H.State} (hR : RootInv f e st) (hext : st.Ext st') {vals : List H.Val}
    (hbv : H.bindVals structs e s.dsts vals = some e₁) : RootInv f e₁ st' :=
  rootInv_frame hR hext (fun _ hx => rootVar_not_dst hP hb hs hnr hx) (DefinedH.bindVals_get hbv).1

/-- A root statement that runs: the new root is a pointer to the new block, and the old ones are other blocks. -/
theorem rootInv_root {f : HFunc} {c : H.Ctx} {I : ExecutionEnv} {s : HStmt} (hr : isRoot s = true)
    {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hR : RootInv f e st) (hV : EnvValid st.blocks.size e)
    (hext : st.Ext st') (h : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) : RootInv f e₁ st' := by
  obtain ⟨n, rfl, hdn⟩ := root_run hr h
  obtain ⟨d, hd⟩ := isRoot_dsts hr
  rw [hd] at hbv
  have he₁ := DefFacts.bindVals_single hbv
  subst he₁
  have hdx : ∀ x, RootVar f x → x = d.1 ∨ x ∉ s.dsts.map (·.1) := by
    intro x hx
    by_cases hm : x ∈ s.dsts.map (·.1)
    · left
      rw [hd] at hm
      simpa using hm
    · exact .inr hm
  have hold : ∀ x, RootVar f x → x ≠ d.1 → (e.insert d.1 (H.Val.ptr st.blocks.size 0))[x]? = e[x]? := by
    intro x _ hne
    rw [insert_get, ite_eq_right (Ne.symm hne)]
  refine ⟨fun x v hx hv => ?_, fun x y b₁ b₂ o₁ o₂ hx hy hxy h1 h2 => ?_⟩
  · by_cases hxd : x = d.1
    · subst hxd
      rw [insert_get, ite_eq_left rfl] at hv
      obtain rfl := Option.some.inj hv
      exact ⟨_, n, rfl, hdn⟩
    · rw [hold x hx hxd] at hv
      obtain ⟨blk', m, rfl, hdm⟩ := hR.1 x v hx hv
      exact ⟨blk', m, rfl, by rw [hext.dims blk' (dims_lt hdm)]; exact hdm⟩
  · by_cases hxd : x = d.1
    · subst hxd
      have hyd : y ≠ d.1 := fun h => hxy h.symm
      rw [insert_get, ite_eq_left rfl] at h1
      obtain rfl := (Val.ptr.inj (Option.some.inj h1)).1
      rw [hold y hy hyd] at h2
      have := hV y _ h2
      simp only [Val.Valid] at this
      omega
    · by_cases hyd : y = d.1
      · subst hyd
        rw [insert_get, ite_eq_left rfl] at h2
        obtain rfl := (Val.ptr.inj (Option.some.inj h2)).1
        rw [hold x hx hxd] at h1
        have := hV x _ h1
        simp only [Val.Valid] at this
        omega
      · rw [hold x hx hxd] at h1
        rw [hold y hy hyd] at h2
        exact hR.2 x y b₁ b₂ o₁ o₂ hx hy hxy h1 h2

/-- At the entry of a function no root is bound: a root is no parameter. -/
theorem rootVar_init_none {f : HFunc} (hP : hPre f = true) {structs : List (String × List Ty)} {env : HEnv}
    {args : List H.Val} (hp : H.bindVals structs {} f.params args = some env) {x : Nat} (hx : RootVar f x) :
    env[x]? = none := by
  obtain ⟨s, hd, -⟩ := hx
  obtain ⟨ba, ka, bl, hbA, hsA, hxA⟩ := defStmt_pos hP hd
  by_cases hm : x ∈ f.params.map (·.1)
  · obtain ⟨p, hp', hpx⟩ := List.mem_map.mp hm
    exact ((stmtAt_of_hblock hbA hsA hxA).not_param (uniqueDefs_of hP) hp' hpx).elim
  · rw [(DefinedH.bindVals_get hp).1 x hm]
    simp

/-- The entry of a function: no root is bound. -/
theorem rootInv_init {f : HFunc} (hP : hPre f = true) {structs : List (String × List Ty)} {env : HEnv} {st : H.State}
    {args : List H.Val} (hp : H.bindVals structs {} f.params args = some env) : RootInv f env st := by
  refine ⟨fun x v hx hv => ?_, fun x y b₁ b₂ o₁ o₂ hx _ _ h1 _ => ?_⟩
  · rw [rootVar_init_none hP hp hx] at hv; cases hv
  · rw [rootVar_init_none hP hp hx] at h1; cases h1

/-- An address operand that `norm` reads to `(r, d)` is, where it is in scope, the pointer `d` bytes into the block of the
    root `r`, a block whose size and cell count are one number. -/
theorem norm_sound {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hD : DefPoint (addrSpec c) f b k e st) (hpi : PointInv f c.structs b k e) (hR : RootInv f e st) :
    ∀ (n x r d : Nat), MemAvail.norm c.structs f n (.var x) = some (r, d) → DomAt f.skel f.dom b k x →
      ∃ blk' m, RootVar f r ∧ e[r]? = some (.ptr blk' 0) ∧ e[x]? = some (.ptr blk' (d % 2 ^ 256)) ∧
        DomAt f.skel f.dom b k r ∧ st.dims blk' = some (m, m) := by
  intro n
  induction n with
  | zero => intro x r d h; simp [MemAvail.norm] at h
  | succ n ih =>
    intro x r d h hdom
    unfold MemAvail.norm at h
    cases hdef : defStmt f x with
    | none => simp [hdef] at h
    | some s =>
      simp only [hdef] at h
      by_cases hroot : isRoot s = true
      · rw [ite_eq_left hroot] at h
        obtain ⟨rfl, rfl⟩ : x = r ∧ 0 = d := by simpa using h
        obtain ⟨val, hval, -⟩ := hpi x hdom
        obtain ⟨blk', m, rfl, hdm⟩ := hR.1 x val ⟨s, hdef, hroot⟩ hval
        exact ⟨blk', m, ⟨s, hdef, hroot⟩, hval, by simpa using hval, hdom, hdm⟩
      · rw [ite_eq_right hroot] at h
        have hsome : ∃ a, addrStep c.structs s = some a := by
          cases ha : addrStep c.structs s with
          | none => simp [ha] at h
          | some a => exact ⟨a, rfl⟩
        obtain ⟨a, ha⟩ := hsome
        obtain ⟨ba, ka, blkA, hbA, hsA, hxA⟩ := defStmt_pos hP hdef
        have hsupp : (addrSpec c).supp s = true := by simp [addrSpec, ha]
        obtain ⟨hops, w, hxw, hval⟩ := hD ba ka blkA s hbA hsA hsupp x hxA hdom
        obtain ⟨e₀, hroot', hre⟩ := root_anc hP hb hr
        have hSa := stmtAt_of_hblock hbA hsA hxA
        have hbase : ∀ y, (Operand.var y ∈ s.inst.ops) → DomAt f.skel f.dom b k y := fun y hy =>
          domAt_after (uniqueDefs_of hP) hroot' hre hSa hdom (.inr (hops _ hy y rfl))
        have hop := addrStep_base_op ha
        cases a with
        | gep b' τ d₁ =>
          simp only [ha] at h
          cases hn : MemAvail.norm c.structs f n (.var b') with
          | none => simp [hn] at h
          | some p =>
            obtain ⟨r₀, k₀⟩ := p
            simp only [hn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨blk', m, hrv, hr₀, hb', hdr, hdm⟩ := ih b' r₀ k₀ hn (hbase b' hop)
            refine ⟨blk', m, hrv, hr₀, ?_, hdr, hdm⟩
            simp only [addrSpec, ha, AddrStep.base, hb', addrVal, Option.bind_some] at hval
            obtain rfl := Option.some.inj hval
            rw [hxw, Nat.mod_add_mod]
        | cast op x' ty =>
          simp only [ha] at h
          obtain ⟨blk', m, hrv, hr₀, hb', hdr, hdm⟩ := ih x' r d h (hbase x' hop)
          refine ⟨blk', m, hrv, hr₀, ?_, hdr, hdm⟩
          simp only [addrSpec, ha, AddrStep.base, hb', addrVal, Option.bind_some, LsrVal.castV] at hval
          obtain rfl := Option.some.inj hval
          exact hxw
        | add b' k =>
          simp only [ha] at h
          cases hn : MemAvail.norm c.structs f n (.var b') with
          | none => simp [hn] at h
          | some p =>
            obtain ⟨r₀, k₀⟩ := p
            simp only [hn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨blk', m, hrv, hr₀, hb', hdr, hdm⟩ := ih b' r₀ k₀ hn (hbase b' hop)
            refine ⟨blk', m, hrv, hr₀, ?_, hdr, hdm⟩
            simp only [addrSpec, ha, AddrStep.base, hb', addrVal, Option.bind_some] at hval
            obtain rfl := Option.some.inj hval
            rw [hxw, Nat.mod_add_mod]

end Fe.Sonatina.Stage3.Place.LsAvail
