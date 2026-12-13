import Fe.Sonatina.Link2.MappingSlot

/-!
# T5d Checked Preconditioned Library Helpers (both U and N)

100% kernel-verified checkers and soundness theorems for every stdlib raw-heap & layout helper
invoked by `std::evm::layout::mapping_slot<K>`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HBlock HFunc HModule HTerm HEnv HSection ExecBody ExecBlocks ExecFunc BOut FOut
  stepTerm stepInst bindVals evalOp MByte align32 heapBudget)

/-! ## Section 1: Compact U-side & N-side stepping primitives -/

theorem hblocks_step_noPhis {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {prev : Option Nat}
    {id : Nat} {st : Fe.Sonatina.H.State} {o : FOut} {b : HBlock}
    (hb : f.block? id = some b) (hp : b.phis = []) (h : ExecBlocks S I f env prev id st o) :
    (∃ env₂ st₂ d, ExecBody S I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .goto d ∧ ExecBlocks S I f env₂ (some id) d st₂ o) ∨
      (∃ env₂ st₂ vals, ExecBody S I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .ret vals ∧ o = .ret vals st₂) ∨
      (∃ env₂ st₂ out, ExecBody S I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .halt out ∧ o = .halt out) ∨
      (∃ out, ExecBody S I env b.body st (.halt out) ∧ o = .halt out) := by
  have heq : Fe.Sonatina.H.enter S.module.structs env prev b = some env := by
    simp [Fe.Sonatina.H.enter, hp, bindVals]
  cases h with
  | goto hb' he hbody ht hr => rw [hb] at hb'; cases hb'; rw [heq] at he; cases he; exact .inl ⟨_, _, _, hbody, ht, hr⟩
  | ret hb' he hbody ht => rw [hb] at hb'; cases hb'; rw [heq] at he; cases he; exact .inr (.inl ⟨_, _, _, hbody, ht, rfl⟩)
  | halt hb' he hbody ht => rw [hb] at hb'; cases hb'; rw [heq] at he; cases he; exact .inr (.inr (.inl ⟨_, _, _, hbody, ht, rfl⟩))
  | bodyHalt hb' he hbody => rw [hb] at hb'; cases hb'; rw [heq] at he; cases he; exact .inr (.inr (.inr ⟨_, hbody, rfl⟩))

theorem hbody_call_step {S : HSection} {I : ExecutionEnv} {env : HEnv} {dsts : List (Nat × Fe.Sonatina.Ty)}
    {g : String} {ops : List Fe.Sonatina.Operand} {rest : List HStmt} {st : Fe.Sonatina.H.State} {o : BOut}
    {vs : List Fe.Sonatina.H.Val}
    (h : ExecBody S I env (⟨dsts, .base (.call g ops)⟩ :: rest) st o)
    (ha : ops.mapM (evalOp env) = some vs) :
    (∃ vals st₁ env₁, ExecFunc S I g vs st (.ret vals st₁) ∧
        bindVals S.module.structs env dsts vals = some env₁ ∧ ExecBody S I env₁ rest st₁ o) ∨
      (∃ out, ExecFunc S I g vs st (.halt out) ∧ o = .halt out) := by
  cases h with
  | step hi => simp [stepInst] at hi
  | exit hi => simp [stepInst] at hi
  | ub hi => simp [stepInst] at hi
  | alloca hi => cases hi
  | objAlloc hi => cases hi
  | malloc hi => cases hi
  | exhausted hi => cases hi
  | call hs ha' hrun hbv hrest =>
    cases hs; rw [ha] at ha'; cases ha'; exact .inl ⟨_, _, _, hrun, hbv, hrest⟩
  | callHalt hs ha' hrun =>
    cases hs; rw [ha] at ha'; cases ha'; exact .inr ⟨_, hrun, rfl⟩

theorem hbody_inst_ok {S : HSection} {I : ExecutionEnv} {env : HEnv} {s : HStmt} {rest : List HStmt}
    {st st₁ : Fe.Sonatina.H.State} {o : BOut} {vals : List Fe.Sonatina.H.Val}
    (h : ExecBody S I env (s :: rest) st o)
    (hstep : stepInst S.ctx I env st s.inst = .ok vals st₁) :
    ∃ env₁, bindVals S.module.structs env s.dsts vals = some env₁ ∧ ExecBody S I env₁ rest st₁ o := by
  cases h with
  | step hi hbv hr => rw [hstep] at hi; cases hi; exact ⟨_, hbv, hr⟩
  | exit hi => rw [hstep] at hi; cases hi
  | ub hi => rw [hstep] at hi; cases hi
  | alloca hi => rw [hi] at hstep; simp [stepInst] at hstep
  | objAlloc hi => rw [hi] at hstep; simp [stepInst] at hstep
  | malloc hi => rw [hi] at hstep; simp [stepInst] at hstep
  | exhausted hi => rw [hi] at hstep; simp [stepInst] at hstep
  | call hi => rw [hi] at hstep; simp [stepInst] at hstep
  | callHalt hi => rw [hi] at hstep; simp [stepInst] at hstep

theorem hbody_nil_eq {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State} {o : BOut}
    (h : ExecBody S I env [] st o) : o = .cont env st := by
  cases h; rfl

theorem hblock_head_eq {f : HFunc} {e : HBlock} (h : f.blocks.head? = some e) :
    f.block? e.id = some e := by
  cases hbl : f.blocks with
  | nil => rw [hbl] at h; cases h
  | cons b bs =>
    rw [hbl] at h; simp only [List.head?_cons, Option.some.injEq] at h; subst h
    simp [HFunc.block?, hbl]

theorem bindVals_empty_one {structs : List (String × List Fe.Sonatina.Ty)} {env' : HEnv}
    {v : Nat} {ty : Fe.Sonatina.Ty} {x : Fe.Sonatina.H.Val}
    (h : bindVals structs ({} : HEnv) [(v, ty)] [x] = some env') :
    env' = ({} : HEnv).insert v x := by
  unfold bindVals at h; split at h
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Option.some.injEq] at h
    exact h.symm
  · cases h

theorem bindVals_empty_two {structs : List (String × List Fe.Sonatina.Ty)} {env' : HEnv}
    {v0 v1 : Nat} {t0 t1 : Fe.Sonatina.Ty} {x0 x1 : Fe.Sonatina.H.Val}
    (h : bindVals structs ({} : HEnv) [(v0, t0), (v1, t1)] [x0, x1] = some env') :
    env' = (({} : HEnv).insert v0 x0).insert v1 x1 := by
  unfold bindVals at h; split at h
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Option.some.injEq] at h
    exact h.symm
  · cases h

theorem bindVals_one_insert {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    {v : Nat} {ty : Fe.Sonatina.Ty} {x : Fe.Sonatina.H.Val}
    (h : bindVals structs env [(v, ty)] [x] = some env') :
    env' = env.insert v x := by
  unfold bindVals at h; split at h
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Option.some.injEq] at h
    exact h.symm
  · cases h

theorem bindVals_nil_keep {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    (h : bindVals structs env [] [] = some env') : env' = env := by
  simp [bindVals] at h; exact h.symm

/-! ### N-side type & constant predicates -/

def isIntTy (P : Program) (ty : TypeId) (bits : Nat) (signed : Bool) : Bool :=
  match P.types[ty]? with
  | some info => info.kind == .int bits signed
  | none => false

def isPtrTy (P : Program) (ty : TypeId) : Bool :=
  match P.types[ty]? with
  | some info => match info.kind with | .ptr _ _ => true | _ => false
  | none => false

def isBoolTy (P : Program) (ty : TypeId) : Bool :=
  match P.types[ty]? with
  | some info => info.kind == .bool
  | none => false

def isUnitTy (P : Program) (ty : TypeId) : Bool :=
  match P.types[ty]? with
  | some info => info.kind == .tuple #[]
  | none => false

def isViewTy (P : Program) (ty : TypeId) : Bool :=
  match P.types[ty]? with
  | some info => match info.kind with | .capability .view _ => true | _ => false
  | none => false

def unwrapViewTy (P : Program) (ty : TypeId) : TypeId :=
  match P.types[ty]? with
  | some info => match info.kind with | .capability _ tgt => tgt | _ => ty
  | none => ty

def noDropGlue (P : Program) (ty : TypeId) : Bool :=
  match P.types[ty]? with
  | some info => !info.dropGlue
  | none => false

def nBodyOf (P : Program) (fid : FuncId) : Option Body :=
  match P.funcs[fid]? with
  | some f => match f.kind with | .body _ _ _ _ b => some b | _ => none
  | none => none

def simpleNoFlags (b : Body) : Bool :=
  match b.drops with
  | none => true
  | some d => d.flags.isEmpty && d.updates.isEmpty

theorem simpleNoFlags_noFlags {b : Body} (h : simpleNoFlags b = true) : NoFlags b := by
  intro d hd
  unfold simpleNoFlags at h
  rw [hd] at h
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at h
  exact h.2

def sconstIntIs (P : Program) (c : SConst) (k : Nat) : Bool :=
  match c with
  | .value (.int ty lit) | .ref _ _ (some (.int ty lit)) =>
    isIntTy P ty 256 false && lit.val == (k : Int)
  | _ => false

def sconstBoolIs (P : Program) (c : SConst) (bv : Bool) : Bool :=
  match c with
  | .value (.bool ty b) | .ref _ _ (some (.bool ty b)) =>
    isBoolTy P ty && b == bv
  | _ => false

def sconstUnitIs (c : SConst) : Bool :=
  match c with
  | .value .unit | .ref _ _ (some .unit) => true
  | _ => false

theorem evalExpr_sconstInt {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {fr : Frame} {c : SConst} {k : Nat}
    (hk : k < 2 ^ 256) (h : sconstIntIs P c k = true) :
    (evalExpr P host fr (.const c) : InterpM Fe.EVM.Env World (Value × Frame)) = pure (.int k, fr) := by
  unfold sconstIntIs at h
  have hgo : ∀ ty lit, isIntTy P ty 256 false = true → lit.val = (k : Int) →
      (constValue P host (.int ty lit) : InterpM Fe.EVM.Env World Value) = pure (.int k) := by
    intro ty lit hty hval
    unfold isIntTy at hty
    cases hi : P.types[ty]? with
    | none => simp [hi] at hty
    | some info =>
      rw [hi] at hty; simp only [beq_iff_eq] at hty
      have hit : intTy? P ty = some ⟨256, false⟩ := by cases info; simp_all [intTy?]
      have hfits : (Sem.IntTy.mk 256 false).fits lit.val = true := by
        rw [hval]; simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true,
          ↓reduceIte, decide_eq_true_eq]; omega
      rw [constValue_int P host hit hfits, hval]
  cases c with
  | value cv =>
    cases cv with
    | int ty lit => simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [evalExpr, hgo ty lit h.1 h.2]
    | _ => simp at h
  | ref _ _ ov =>
    cases ov with
    | none => simp at h
    | some cv =>
      cases cv with
      | int ty lit => simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [evalExpr, hgo ty lit h.1 h.2]
      | _ => simp at h
  | _ => simp at h

theorem evalExpr_sconstBool {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {fr : Frame} {c : SConst} {bv : Bool}
    (h : sconstBoolIs P c bv = true) :
    (evalExpr P host fr (.const c) : InterpM Fe.EVM.Env World (Value × Frame)) = pure (.bool bv, fr) := by
  unfold sconstBoolIs at h
  cases c with
  | value cv =>
    cases cv with
    | bool ty b => simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨_, rfl⟩ := h; simp [evalExpr, constValue]
    | _ => simp at h
  | ref _ _ ov =>
    cases ov with
    | none => simp at h
    | some cv =>
      cases cv with
      | bool ty b => simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨_, rfl⟩ := h; simp [evalExpr, constValue]
      | _ => simp at h
  | _ => simp at h

theorem evalExpr_sconstUnit {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {fr : Frame} {c : SConst}
    (h : sconstUnitIs c = true) :
    (evalExpr P host fr (.const c) : InterpM Fe.EVM.Env World (Value × Frame)) = pure (unitValue, fr) := by
  unfold sconstUnitIs at h
  cases c with
  | value cv => cases cv <;> simp at h; simp [evalExpr, constValue]
  | ref _ _ ov => cases ov with | none => simp at h | some cv => cases cv <;> simp at h; simp [evalExpr, constValue]
  | _ => simp at h

theorem ofWord_int256 {P : Program} {ty : TypeId} {w : Nat}
    (h : isIntTy P ty 256 false = true) (hw : w < 2 ^ 256) :
    (ofWord P (P.types.size + 1) ty w : InterpM Fe.EVM.Env World Value) = pure (.int w) := by
  unfold isIntTy at h
  cases hi : P.types[ty]? with
  | none => simp [hi] at h
  | some info =>
    rw [hi] at h; simp only [beq_iff_eq] at h
    rw [ofWord]
    simp only [typeInfo, hi, expectSome_some, pure_bind, h, Sem.IntTy.ofPattern,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hw]

theorem ofWord_ptr {P : Program} {ty : TypeId} {w : Nat}
    (h : isPtrTy P ty = true) :
    (ofWord P (P.types.size + 1) ty w : InterpM Fe.EVM.Env World Value) = pure (.ptr (w % wordMod)) := by
  unfold isPtrTy at h
  cases hi : P.types[ty]? with
  | none => simp [hi] at h
  | some info =>
    rw [hi] at h
    cases hk : info.kind <;> try (simp [hk] at h; done)
    rw [ofWord]
    simp only [typeInfo, hi, expectSome_some, pure_bind, hk]

theorem toWord_int {P : Program} {ty : TypeId} {n : Nat}
    (h : isIntTy P ty 256 false = true) (hn : n < 2 ^ 256) :
    (toWord P ty (.int n) : InterpM Fe.EVM.Env World Nat) = pure n := by
  unfold isIntTy at h
  cases hi : P.types[ty]? with
  | none => simp [hi] at h
  | some info =>
    rw [hi] at h; simp only [beq_iff_eq] at h
    unfold toWord
    rw [peelScalar]
    simp only [typeInfo, hi, expectSome_some, pure_bind, oneField, Value.single?]
    have hmod : ((n : Int) % (wordMod : Int)).toNat = n := by
      have : (n : Int) % (wordMod : Int) = (n : Int) := Int.emod_eq_of_lt (Int.natCast_nonneg n) (by unfold wordMod; omega)
      rw [this]; exact Int.toNat_natCast n
    simp [hmod]

theorem toWord_ptr {P : Program} {ty : TypeId} {addr : Nat}
    (h : isPtrTy P ty = true) :
    (toWord P ty (.ptr addr) : InterpM Fe.EVM.Env World Nat) = pure addr := by
  unfold isPtrTy at h
  cases hi : P.types[ty]? with
  | none => simp [hi] at h
  | some info =>
    rw [hi] at h
    cases hk : info.kind <;> try (simp [hk] at h; done)
    unfold toWord
    rw [peelScalar]
    simp only [typeInfo, hi, expectSome_some, pure_bind, oneField, fieldTys, hk, Value.single?]; rfl

/-! ### `CellsKeep` & simple `enter` lemmas -/

theorem cellsKeep_push {base : Nat} (s : InterpState) (hb : base ≤ s.cells.size) (G : W) (v : Option Value) (ty : TypeId) :
    CellsKeep base s { s with cells := s.cells.push v, tys := s.tys.push ty } G G := by
  refine ⟨by simp, fun id hid _ => ?_, fun e he _ => ⟨e, he, rfl⟩, fun id hid x hx => ?_⟩
  · have hlt : id < s.cells.size := Nat.lt_of_lt_of_le hid hb
    rw [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]
  · have hlt : id < s.cells.size := Nat.lt_of_lt_of_le hid hb
    exact ⟨x, by rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact hx⟩

theorem cellsKeep_set_ge {base : Nat} {s : InterpState} {G : W} {idx : Nat} {v : Option Value}
    (hge : base ≤ idx) :
    CellsKeep base s { s with cells := s.cells.set! idx v } G G := by
  refine ⟨by simp, fun id hid _ => ?_, fun e he _ => ⟨e, he, rfl⟩, fun id hid x hx => ?_⟩
  · have hne : idx ≠ id := by omega
    simp [hne]
  · have hne : idx ≠ id := by omega
    exact ⟨x, by simp [hne, hx]⟩

theorem cellsKeep_trans {base : Nat} {s0 s1 s2 : InterpState} {G0 G1 G2 : W}
    (h1 : CellsKeep base s0 s1 G0 G1) (h2 : CellsKeep base s1 s2 G1 G2)
    (hfr : G0.frozen = G1.frozen) :
    CellsKeep base s0 s2 G0 G2 :=
  CellsKeep.trans h1 h2 hfr.symm

theorem cellsKeep_le {base base' : Nat} {s s' : InterpState} {G G' : W}
    (hle : base' ≤ base) (h : CellsKeep base s s' G G') :
    CellsKeep base' s s' G G' :=
  CellsKeep.mono h hle

def simpleInputs0 (P : Program) (b : Body) (n : Nat) (viewIdx? : Option Nat := none) : Bool :=
  b.entry == 0 && b.paramCount == n && b.roots.isEmpty && simpleNoFlags b &&
  b.inputs.size == n && decide (n ≤ b.values.size) &&
  (List.range n).all fun i =>
    match b.inputs[i]?, b.values[i]? with
    | some ⟨.param j .memory false, .value v⟩, some vi =>
      j == i && v == i && P.types[vi.ty]?.isSome &&
      (if viewIdx? == some i then isViewTy P vi.ty else !capTy P vi.ty)
    | _, _ => false

def simpleInputs1Root (P : Program) (b : Body) (rootTyOk : TypeId → Bool) : Bool :=
  b.entry == 0 && b.paramCount == 1 && simpleNoFlags b &&
  decide (0 < b.values.size) &&
  match b.roots.toList, b.inputs.toList with
  | [rt], [i0] =>
    (match rt.kind with | .localSlot _ => true | _ => false) && rootTyOk rt.ty &&
    (match i0.input, i0.target, b.values[0]? with
      | .param 0 .memory false, .value 0, some vi0 => P.types[vi0.ty]?.isSome && !capTy P vi0.ty
      | _, _, _ => false)
  | _, _ => false

def simpleInputs1Root2 (P : Program) (b : Body) (rootTyOk : TypeId → Bool) : Bool :=
  b.entry == 0 && b.paramCount == 2 && simpleNoFlags b &&
  decide (1 < b.values.size) &&
  match b.roots.toList, b.inputs.toList with
  | [rt], [i0, i1] =>
    (match rt.kind with | .localSlot _ => true | _ => false) && rootTyOk rt.ty &&
    (match i0.input, i0.target, i1.input, i1.target, b.values[0]?, b.values[1]? with
      | .param 0 .memory _, .value 0, .param 1 .memory _, .value 1, some vi0, some vi1 =>
        P.types[vi0.ty]?.isSome && !capTy P vi0.ty && P.types[vi1.ty]?.isSome && !capTy P vi1.ty
      | _, _, _, _, _, _ => false)
  | _, _ => false

theorem materialize_nonCap {P : Program} {ty : TypeId} {v : Value}
    (hsome : P.types[ty]?.isSome = true) (hncap : capTy P ty = false) :
    (materialize P ty v : InterpM Fe.EVM.Env World Value) = pure v := by
  cases hi : P.types[ty]? with
  | none => simp [hi] at hsome
  | some info =>
    unfold materialize
    simp only [typeInfo, hi, expectSome_some, pure_bind]
    cases hk : info.kind with
    | capability _ _ => exfalso; unfold capTy at hncap; simp [hi, hk] at hncap
    | _ => rfl

theorem materialize_ref_view {P : Program} {ty : TypeId} {ref : Ref}
    (hsome : P.types[ty]?.isSome = true) :
    (materialize P ty (.ref ref) : InterpM Fe.EVM.Env World Value) = pure (.ref ref) := by
  cases hi : P.types[ty]? with
  | none => simp [hi] at hsome
  | some info =>
    unfold materialize
    simp only [typeInfo, hi, expectSome_some, pure_bind]
    cases info.kind <;> rfl

theorem enterSimple0_1 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {s : InterpState} {w : World} {v0 : Value}
    (hfn : nBodyOf P fid = some b) (hin : simpleInputs0 P b 1 none = true) :
    let fr0 : Frame := (frame0 fid b #[] s.cells.size).setVal 0 v0
    EnterOk P host I fid #[v0] #[] s w fr0 s w := by
  unfold nBodyOf at hfn
  cases hf : P.funcs[fid]? with
  | none => simp [hf] at hfn
  | some func =>
    rw [hf] at hfn; cases hk : func.kind <;> simp [hk] at hfn; rename_i _ _ _ _ b_fn; subst b_fn
    unfold simpleInputs0 at hin
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, List.range_succ,
      List.range_zero, List.nil_append, List.all_cons, List.all_nil, Bool.and_true] at hin
    obtain ⟨⟨⟨⟨⟨⟨hent, hpc⟩, hroots⟩, hnf⟩, hisz⟩, hvsz⟩, hi0⟩ := hin
    cases h0 : b.inputs[0]? with
    | none => simp [h0] at hi0
    | some inp0 =>
      cases hv0 : b.values[0]? with
      | none => simp [h0, hv0] at hi0
      | some vi0 =>
        rw [h0, hv0] at hi0
        rcases inp0 with ⟨ik0, it0⟩
        cases ik0 <;> cases it0 <;> try (simp at hi0; done)
        case param.value j0 sp0 sc0 u0 =>
          cases sp0 <;> cases sc0 <;> try (simp at hi0; done)
          simp only [Bool.and_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte, Bool.not_eq_true'] at hi0
          obtain ⟨⟨⟨rfl, rfl⟩, hsome0⟩, hncap⟩ := hi0
          have hinputs : b.inputs = #[⟨.param 0 .memory false, .value 0⟩] := by
            have hlen : b.inputs.toList.length = 1 := by simp [hisz]
            obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
            have hx0 : b.inputs[0]? = some x := by rw [← Array.getElem?_toList, hx]; rfl
            rw [h0] at hx0; cases hx0
            have := congrArg Array.mk hx; simpa using this
          have hv0lt : 0 < b.values.size := by omega
          have hrootsL : b.roots.toList = [] := by simp [hroots]
          let frInit := frame0 fid b #[] s.cells.size
          have hfrInit : (Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] [] ((b.drops.map (·.flags)).getD #[])) = frInit := by
            simp [frInit, frame0, rootsFrom, hrootsL]
          have hfl : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
            applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags hnf) _
          have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
            simp [Frame.valueTy, frInit, frame0, hv0, expectSome_some]
          have hmat := materialize_nonCap (v := v0) hsome0 hncap
          have hdef0 : 0 < frInit.env.size := by simp [frInit, frame0, hv0lt]
          unfold EnterOk
          simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, List.size_toArray, List.length_cons,
            List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hroots, Array.mapM_empty,
            hfrInit, hfl, hinputs, ← Array.foldlM_toList, List.foldlM_cons, List.foldlM_nil,
            Array.getElem?_singleton, hvt0]
          cases v0 with
          | ref r =>
            cases r with
            | host sp _ _ => cases sp <;> simp only [hmat, pure_bind, define_eq hdef0, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
            | _ => simp only [hmat, pure_bind, define_eq hdef0, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
          | _ => simp only [hmat, pure_bind, define_eq hdef0, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]

theorem enterSimple0_1_ref {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {s : InterpState} {w : World} {ref : Ref}
    (hfn : nBodyOf P fid = some b) (hin : simpleInputs0 P b 1 (some 0) = true) :
    let fr0 : Frame := (frame0 fid b #[] s.cells.size).setVal 0 (.ref ref)
    EnterOk P host I fid #[.ref ref] #[] s w fr0 s w := by
  unfold nBodyOf at hfn
  cases hf : P.funcs[fid]? with
  | none => simp [hf] at hfn
  | some func =>
    rw [hf] at hfn; cases hk : func.kind <;> simp [hk] at hfn; rename_i _ _ _ _ b_fn; subst b_fn
    unfold simpleInputs0 at hin
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, List.range_succ,
      List.range_zero, List.nil_append, List.all_cons, List.all_nil, Bool.and_true] at hin
    obtain ⟨⟨⟨⟨⟨⟨hent, hpc⟩, hroots⟩, hnf⟩, hisz⟩, hvsz⟩, hi0⟩ := hin
    cases h0 : b.inputs[0]? with
    | none => simp [h0] at hi0
    | some inp0 =>
      cases hv0 : b.values[0]? with
      | none => simp [h0, hv0] at hi0
      | some vi0 =>
        rw [h0, hv0] at hi0
        rcases inp0 with ⟨ik0, it0⟩
        cases ik0 <;> cases it0 <;> try (simp at hi0; done)
        case param.value j0 sp0 sc0 u0 =>
          cases sp0 <;> cases sc0 <;> try (simp at hi0; done)
          simp only [Bool.and_eq_true, beq_iff_eq, ↓reduceIte] at hi0
          obtain ⟨⟨⟨rfl, rfl⟩, hsome0⟩, _⟩ := hi0
          have hinputs : b.inputs = #[⟨.param 0 .memory false, .value 0⟩] := by
            have hlen : b.inputs.toList.length = 1 := by simp [hisz]
            obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
            have hx0 : b.inputs[0]? = some x := by rw [← Array.getElem?_toList, hx]; rfl
            rw [h0] at hx0; cases hx0
            have := congrArg Array.mk hx; simpa using this
          have hv0lt : 0 < b.values.size := by omega
          have hrootsL : b.roots.toList = [] := by simp [hroots]
          let frInit := frame0 fid b #[] s.cells.size
          have hfrInit : (Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] [] ((b.drops.map (·.flags)).getD #[])) = frInit := by
            simp [frInit, frame0, rootsFrom, hrootsL]
          have hfl : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
            applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags hnf) _
          have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
            simp [Frame.valueTy, frInit, frame0, hv0, expectSome_some]
          have hmat := materialize_ref_view (ref := ref) hsome0
          have hdef0 : 0 < frInit.env.size := by simp [frInit, frame0, hv0lt]
          unfold EnterOk
          simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, List.size_toArray, List.length_cons,
            List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hroots, Array.mapM_empty,
            hfrInit, hfl, hinputs, ← Array.foldlM_toList, List.foldlM_cons, List.foldlM_nil,
            Array.getElem?_singleton, hvt0]
          cases ref with
          | host sp _ _ => cases sp <;> simp only [hmat, pure_bind, define_eq hdef0, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
          | _ => simp only [hmat, pure_bind, define_eq hdef0, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]

theorem enterSimple0_2_nonCap {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {s : InterpState} {w : World} {v0 v1 : Value}
    (hfn : nBodyOf P fid = some b) (hin : simpleInputs0 P b 2 none = true) :
    let fr0 : Frame := ((frame0 fid b #[] s.cells.size).setVal 0 v0).setVal 1 v1
    EnterOk P host I fid #[v0, v1] #[] s w fr0 s w := by
  unfold nBodyOf at hfn
  cases hf : P.funcs[fid]? with
  | none => simp [hf] at hfn
  | some func =>
    rw [hf] at hfn; cases hk : func.kind <;> simp [hk] at hfn; rename_i _ _ _ _ b_fn; subst b_fn
    unfold simpleInputs0 at hin
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, List.range_succ,
      List.range_zero, List.nil_append, List.all_append, List.all_cons, List.all_nil, Bool.and_true] at hin
    obtain ⟨⟨⟨⟨⟨⟨hent, hpc⟩, hroots⟩, hnf⟩, hisz⟩, hvsz⟩, ⟨hi0, hi1⟩⟩ := hin
    cases h0 : b.inputs[0]? <;> try (simp [h0] at hi0; done)
    cases hv0 : b.values[0]? <;> try (simp [h0, hv0] at hi0; done)
    cases h1 : b.inputs[1]? <;> try (simp [h1] at hi1; done)
    cases hv1 : b.values[1]? <;> try (simp [h1, hv1] at hi1; done)
    rename_i inp0 vi0 inp1 vi1
    rw [h0, hv0] at hi0; rw [h1, hv1] at hi1
    rcases inp0 with ⟨ik0, it0⟩; rcases inp1 with ⟨ik1, it1⟩
    cases ik0 <;> cases it0 <;> try (simp at hi0; done)
    cases ik1 <;> cases it1 <;> try (simp at hi1; done)
    rename_i j0 sp0 sc0 u0 j1 sp1 sc1 u1
    cases sp0 <;> cases sc0 <;> try (simp at hi0; done)
    cases sp1 <;> cases sc1 <;> try (simp at hi1; done)
    simp only [Bool.and_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte, Bool.not_eq_true'] at hi0 hi1
    obtain ⟨⟨⟨rfl, rfl⟩, hsome0⟩, hncap0⟩ := hi0
    obtain ⟨⟨⟨rfl, rfl⟩, hsome1⟩, hncap1⟩ := hi1
    have hinputs : b.inputs = #[⟨.param 0 .memory false, .value 0⟩, ⟨.param 1 .memory false, .value 1⟩] := by
      have hlen : b.inputs.toList.length = 2 := by simp [hisz]
      match hL : b.inputs.toList with
      | [x, y] =>
        have hx0 : b.inputs[0]? = some x := by rw [← Array.getElem?_toList, hL]; rfl
        have hy1 : b.inputs[1]? = some y := by rw [← Array.getElem?_toList, hL]; rfl
        rw [h0] at hx0; cases hx0; rw [h1] at hy1; cases hy1
        have := congrArg Array.mk hL; simpa using this
      | [] | [_] | _ :: _ :: _ :: _ => simp [hL] at hlen
    have hv0lt : 0 < b.values.size := by omega
    have hv1lt : 1 < b.values.size := by omega
    have hrootsL : b.roots.toList = [] := by simp [hroots]
    let frInit := frame0 fid b #[] s.cells.size
    let frMid := frInit.setVal 0 v0
    have hfrInit : (Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] [] ((b.drops.map (·.flags)).getD #[])) = frInit := by
      simp [frInit, frame0, rootsFrom, hrootsL]
    have hfl : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
      applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags hnf) _
    have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
      simp [Frame.valueTy, frInit, frame0, hv0, expectSome_some]
    have hvt1 : ((frInit.setVal 0 v0).valueTy 1 : InterpM Fe.EVM.Env World TypeId) = pure vi1.ty := by
      simp [Frame.valueTy, frInit, Frame.setVal, frame0, hv1, expectSome_some]
    have hmat0 := materialize_nonCap (v := v0) hsome0 hncap0
    have hmat1 := materialize_nonCap (v := v1) hsome1 hncap1
    have hdef0 : 0 < frInit.env.size := by simp [frInit, frame0, hv0lt]
    have hdef1 : 1 < (frInit.setVal 0 v0).env.size := by simp [frInit, Frame.setVal, frame0, hv1lt]
    unfold EnterOk
    simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, List.size_toArray, List.length_cons,
      List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hroots, Array.mapM_empty,
      hfrInit, hfl, hinputs, ← Array.foldlM_toList, List.foldlM_cons, List.foldlM_nil,
      show #[v0, v1][0]? = some v0 from rfl, show #[v0, v1][1]? = some v1 from rfl, hvt0]
    cases v0 with
    | ref r0 =>
      cases r0 with
      | host sp0 _ _ =>
        cases sp0 <;> (
          simp only [hmat0, pure_bind, define_eq hdef0, hvt1]
          cases v1 with
          | ref r1 =>
            cases r1 with
            | host sp1 _ _ => cases sp1 <;> simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
            | _ => simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
          | _ => simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit])
      | _ =>
        simp only [hmat0, pure_bind, define_eq hdef0, hvt1]
        cases v1 with
        | ref r1 =>
          cases r1 with
          | host sp1 _ _ => cases sp1 <;> simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
          | _ => simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
        | _ => simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
    | _ =>
      simp only [hmat0, pure_bind, define_eq hdef0, hvt1]
      cases v1 with
      | ref r1 =>
        cases r1 with
        | host sp1 _ _ => cases sp1 <;> simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
        | _ => simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
      | _ => simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]

theorem enterSimple0_2_view1_ref {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {s : InterpState} {w : World} {v0 : Value} {ref1 : Ref}
    (hfn : nBodyOf P fid = some b) (hin : simpleInputs0 P b 2 (some 1) = true) :
    let fr0 : Frame := ((frame0 fid b #[] s.cells.size).setVal 0 v0).setVal 1 (.ref ref1)
    EnterOk P host I fid #[v0, .ref ref1] #[] s w fr0 s w := by
  unfold nBodyOf at hfn
  cases hf : P.funcs[fid]? with
  | none => simp [hf] at hfn
  | some func =>
    rw [hf] at hfn; cases hk : func.kind <;> simp [hk] at hfn; rename_i _ _ _ _ b_fn; subst b_fn
    unfold simpleInputs0 at hin
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, List.range_succ,
      List.range_zero, List.nil_append, List.all_append, List.all_cons, List.all_nil, Bool.and_true] at hin
    obtain ⟨⟨⟨⟨⟨⟨hent, hpc⟩, hroots⟩, hnf⟩, hisz⟩, hvsz⟩, ⟨hi0, hi1⟩⟩ := hin
    cases h0 : b.inputs[0]? <;> try (simp [h0] at hi0; done)
    cases hv0 : b.values[0]? <;> try (simp [h0, hv0] at hi0; done)
    cases h1 : b.inputs[1]? <;> try (simp [h1] at hi1; done)
    cases hv1 : b.values[1]? <;> try (simp [h1, hv1] at hi1; done)
    rename_i inp0 vi0 inp1 vi1
    rw [h0, hv0] at hi0; rw [h1, hv1] at hi1
    rcases inp0 with ⟨ik0, it0⟩; rcases inp1 with ⟨ik1, it1⟩
    cases ik0 <;> cases it0 <;> try (simp at hi0; done)
    cases ik1 <;> cases it1 <;> try (simp at hi1; done)
    rename_i j0 sp0 sc0 u0 j1 sp1 sc1 u1
    cases sp0 <;> cases sc0 <;> try (simp at hi0; done)
    cases sp1 <;> cases sc1 <;> try (simp at hi1; done)
    simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, Nat.one_ne_zero, ↓reduceIte, Bool.not_eq_true'] at hi0 hi1
    obtain ⟨⟨⟨rfl, rfl⟩, hsome0⟩, hncap0⟩ := hi0
    obtain ⟨⟨⟨rfl, rfl⟩, hsome1⟩, _⟩ := hi1
    have hinputs : b.inputs = #[⟨.param 0 .memory false, .value 0⟩, ⟨.param 1 .memory false, .value 1⟩] := by
      have hlen : b.inputs.toList.length = 2 := by simp [hisz]
      match hL : b.inputs.toList with
      | [x, y] =>
        have hx0 : b.inputs[0]? = some x := by rw [← Array.getElem?_toList, hL]; rfl
        have hy1 : b.inputs[1]? = some y := by rw [← Array.getElem?_toList, hL]; rfl
        rw [h0] at hx0; cases hx0; rw [h1] at hy1; cases hy1
        have := congrArg Array.mk hL; simpa using this
      | [] | [_] | _ :: _ :: _ :: _ => simp [hL] at hlen
    have hv0lt : 0 < b.values.size := by omega
    have hv1lt : 1 < b.values.size := by omega
    have hrootsL : b.roots.toList = [] := by simp [hroots]
    let frInit := frame0 fid b #[] s.cells.size
    let frMid := frInit.setVal 0 v0
    have hfrInit : (Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] [] ((b.drops.map (·.flags)).getD #[])) = frInit := by
      simp [frInit, frame0, rootsFrom, hrootsL]
    have hfl : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
      applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags hnf) _
    have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
      simp [Frame.valueTy, frInit, frame0, hv0, expectSome_some]
    have hvt1 : ((frInit.setVal 0 v0).valueTy 1 : InterpM Fe.EVM.Env World TypeId) = pure vi1.ty := by
      simp [Frame.valueTy, frInit, Frame.setVal, frame0, hv1, expectSome_some]
    have hmat0 := materialize_nonCap (v := v0) hsome0 hncap0
    have hmat1 := materialize_ref_view (ref := ref1) hsome1
    have hdef0 : 0 < frInit.env.size := by simp [frInit, frame0, hv0lt]
    have hdef1 : 1 < (frInit.setVal 0 v0).env.size := by simp [frInit, Frame.setVal, frame0, hv1lt]
    unfold EnterOk
    simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, List.size_toArray, List.length_cons,
      List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hroots, Array.mapM_empty,
      hfrInit, hfl, hinputs, ← Array.foldlM_toList, List.foldlM_cons, List.foldlM_nil,
      show #[v0, .ref ref1][0]? = some v0 from rfl, show #[v0, .ref ref1][1]? = some (.ref ref1) from rfl, hvt0]
    cases v0 with
    | ref r0 =>
      cases r0 with
      | host sp0 _ _ =>
        cases sp0 <;> (
          simp only [hmat0, pure_bind, define_eq hdef0, hvt1]
          cases ref1 with
          | host sp1 _ _ => cases sp1 <;> simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
          | _ => simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit])
      | _ =>
        simp only [hmat0, pure_bind, define_eq hdef0, hvt1]
        cases ref1 with
        | host sp1 _ _ => cases sp1 <;> simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
        | _ => simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
    | _ =>
      simp only [hmat0, pure_bind, define_eq hdef0, hvt1]
      cases ref1 with
      | host sp1 _ _ => cases sp1 <;> simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
      | _ => simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]

theorem enterSimple1Root_1 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {rootTyOk : TypeId → Bool} {s : InterpState} {w : World} {v0 : Value}
    (hfn : nBodyOf P fid = some b) (hin : simpleInputs1Root P b rootTyOk = true) :
    ∃ rt, b.roots.toList = [rt] ∧ rootTyOk rt.ty = true ∧
    let s1 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt.ty }
    let fr0 : Frame := (frame0 fid b #[] s.cells.size).setVal 0 v0
    EnterOk P host I fid #[v0] #[] s w fr0 s1 w := by
  unfold nBodyOf at hfn
  cases hf : P.funcs[fid]? with
  | none => simp [hf] at hfn
  | some func =>
    rw [hf] at hfn; cases hk : func.kind <;> simp [hk] at hfn; rename_i _ _ _ _ b_fn; subst b_fn
    unfold simpleInputs1Root at hin
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
    obtain ⟨⟨⟨⟨hent, hpc⟩, hnf⟩, hv0⟩, hri⟩ := hin
    split at hri <;> try (simp at hri; done)
    rename_i rt i0 hrt hinp
    simp only [Bool.and_eq_true] at hri
    obtain ⟨⟨hkind, hrtTy⟩, hi0⟩ := hri
    split at hi0 <;> try (simp at hi0; done)
    rename_i vi0 hi0in hi0tg hvi0
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi0
    obtain ⟨hsome0, hncap0⟩ := hi0
    have hbrEq : b.roots = #[rt] := by have := congrArg Array.mk hrt; simpa using this
    have hbiEq : b.inputs = #[i0] := by have := congrArg Array.mk hinp; simpa using this
    rcases rt with ⟨rkind, rty, rsp, rmut⟩
    cases rkind with
    | localSlot rname =>
      refine ⟨_, hrt, hrtTy, ?_⟩
      let frInit := frame0 fid b #[] s.cells.size
      have hfrInit : (Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[some (.cell s.cells.size [])] #[] none #[] [] ((b.drops.map (·.flags)).getD #[])) = frInit := by
        simp [frInit, frame0, rootsFrom, rootRefAt, hrt]
      have hfl : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
        applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags hnf) _
      have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
        simp [Frame.valueTy, frInit, frame0, hvi0, expectSome_some]
      have hmat := materialize_nonCap (v := v0) hsome0 hncap0
      have hdef0 : 0 < frInit.env.size := by simp [frInit, frame0, hv0]
      unfold EnterOk
      simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, List.size_toArray, List.length_cons,
        List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hbrEq,
        Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil,
        StateT.run_map, StateT.run_bind, StateT.run_pure,
        show (newCell rty none : InterpM Fe.EVM.Env World Nat).run s =
          pure (s.cells.size, { s with cells := s.cells.push none, tys := s.tys.push rty }) from rfl,
        ExceptT.run_bind, ExceptT.run_pure,
        Fe.M.exec_bind, map_pure, pure_bind,
        hfrInit, hfl, hbiEq, ← Array.foldlM_toList, List.foldlM_cons, List.foldlM_nil,
        hi0in, hi0tg, Array.getElem?_singleton, hvt0]
      cases v0 with
      | ref r =>
        cases r with
        | host sp _ _ => cases sp <;> simp only [hmat, pure_bind, define_eq hdef0, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
        | _ => simp only [hmat, pure_bind, define_eq hdef0, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
      | _ => simp only [hmat, pure_bind, define_eq hdef0, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
    | _ => simp at hkind

theorem enterSimple1Root_2 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {rootTyOk : TypeId → Bool} {s : InterpState} {w : World} {v0 v1 : Value}
    (hfn : nBodyOf P fid = some b) (hin : simpleInputs1Root2 P b rootTyOk = true)
    (h0nr : ¬ ∃ r, v0 = .ref r) (h1nr : ¬ ∃ r, v1 = .ref r) :
    ∃ rt, b.roots.toList = [rt] ∧ rootTyOk rt.ty = true ∧
    let s1 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt.ty }
    let fr0 : Frame := ((frame0 fid b #[] s.cells.size).setVal 0 v0).setVal 1 v1
    EnterOk P host I fid #[v0, v1] #[] s w fr0 s1 w := by
  unfold nBodyOf at hfn
  cases hf : P.funcs[fid]? with
  | none => simp [hf] at hfn
  | some func =>
    rw [hf] at hfn; cases hk : func.kind <;> simp [hk] at hfn; rename_i _ _ _ _ b_fn; subst b_fn
    unfold simpleInputs1Root2 at hin
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
    obtain ⟨⟨⟨⟨hent, hpc⟩, hnf⟩, hv1⟩, hri⟩ := hin
    have hv0 : 0 < b.values.size := by omega
    split at hri <;> try (simp at hri; done)
    rename_i rt i0 i1 hrt hinp
    simp only [Bool.and_eq_true] at hri
    obtain ⟨⟨hkind, hrtTy⟩, hi01⟩ := hri
    split at hi01 <;> try (simp at hi01; done)
    rename_i sc0 sc1 vi0 vi1 hi0in hi0tg hi1in hi1tg hvi0 hvi1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi01
    obtain ⟨⟨⟨hsome0, hncap0⟩, hsome1⟩, hncap1⟩ := hi01
    have hbrEq : b.roots = #[rt] := by have := congrArg Array.mk hrt; simpa using this
    have hbiEq : b.inputs = #[i0, i1] := by have := congrArg Array.mk hinp; simpa using this
    rcases rt with ⟨rkind, rty, rsp, rmut⟩
    cases rkind with
    | localSlot rname =>
      refine ⟨_, hrt, hrtTy, ?_⟩
      let frInit := frame0 fid b #[] s.cells.size
      have hfrInit : (Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[some (.cell s.cells.size [])] #[] none #[] [] ((b.drops.map (·.flags)).getD #[])) = frInit := by
        simp [frInit, frame0, rootsFrom, rootRefAt, hrt]
      have hfl : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
        applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags hnf) _
      have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
        simp [Frame.valueTy, frInit, frame0, hvi0, expectSome_some]
      have hvt1 : ((frInit.setVal 0 v0).valueTy 1 : InterpM Fe.EVM.Env World TypeId) = pure vi1.ty := by
        simp [Frame.valueTy, frInit, Frame.setVal, frame0, hvi1, expectSome_some]
      have hmat0 := materialize_nonCap (v := v0) hsome0 hncap0
      have hmat1 := materialize_nonCap (v := v1) hsome1 hncap1
      have hdef0 : 0 < frInit.env.size := by simp [frInit, frame0, hv0]
      have hdef1 : 1 < (frInit.setVal 0 v0).env.size := by simp [frInit, Frame.setVal, frame0, hv1]
      unfold EnterOk
      simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, List.size_toArray, List.length_cons,
        List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hbrEq,
        Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil,
        StateT.run_map, StateT.run_bind, StateT.run_pure,
        show (newCell rty none : InterpM Fe.EVM.Env World Nat).run s =
          pure (s.cells.size, { s with cells := s.cells.push none, tys := s.tys.push rty }) from rfl,
        ExceptT.run_bind, ExceptT.run_pure,
        Fe.M.exec_bind, map_pure, pure_bind,
        hfrInit, hfl, hbiEq, ← Array.foldlM_toList, List.foldlM_cons, List.foldlM_nil,
        hi0in, hi0tg, hi1in, hi1tg,
        show #[v0, v1][0]? = some v0 from rfl, show #[v0, v1][1]? = some v1 from rfl, hvt0]
      cases v0 with
      | ref r => exact absurd ⟨r, rfl⟩ h0nr
      | _ =>
        simp only [hmat0, pure_bind, define_eq hdef0, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_bind, Fe.M.exec_pure, hvt1]
        cases v1 with
        | ref r => exact absurd ⟨r, rfl⟩ h1nr
        | _ => simp only [hmat1, pure_bind, define_eq hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, frInit]
    | _ => simp at hkind

def _root_.Fe.Sem.Frame.goto (fr : Frame) (blk : BlockId) : Frame :=
  { fr with block := blk, stmt := 0, work := [] }

@[simp] theorem _root_.Fe.Sem.Frame.goto_func (fr : Frame) (blk : BlockId) : (fr.goto blk).func = fr.func := rfl
@[simp] theorem _root_.Fe.Sem.Frame.goto_body (fr : Frame) (blk : BlockId) : (fr.goto blk).body = fr.body := rfl
@[simp] theorem _root_.Fe.Sem.Frame.goto_block (fr : Frame) (blk : BlockId) : (fr.goto blk).block = blk := rfl
@[simp] theorem _root_.Fe.Sem.Frame.goto_stmt (fr : Frame) (blk : BlockId) : (fr.goto blk).stmt = 0 := rfl
@[simp] theorem _root_.Fe.Sem.Frame.goto_env (fr : Frame) (blk : BlockId) : (fr.goto blk).env = fr.env := rfl
@[simp] theorem _root_.Fe.Sem.Frame.goto_roots (fr : Frame) (blk : BlockId) : (fr.goto blk).roots = fr.roots := rfl
@[simp] theorem _root_.Fe.Sem.Frame.goto_borrows (fr : Frame) (blk : BlockId) : (fr.goto blk).borrows = fr.borrows := rfl
@[simp] theorem _root_.Fe.Sem.Frame.goto_pending (fr : Frame) (blk : BlockId) : (fr.goto blk).pending = fr.pending := rfl
@[simp] theorem _root_.Fe.Sem.Frame.goto_sessions (fr : Frame) (blk : BlockId) : (fr.goto blk).sessions = fr.sessions := rfl
@[simp] theorem _root_.Fe.Sem.Frame.goto_work (fr : Frame) (blk : BlockId) : (fr.goto blk).work = [] := rfl
@[simp] theorem _root_.Fe.Sem.Frame.goto_flags (fr : Frame) (blk : BlockId) : (fr.goto blk).flags = fr.flags := rfl
@[simp] theorem _root_.Fe.Sem.Frame.setVal_body (fr : Frame) (v : ValueId) (val : Value) : (fr.setVal v val).body = fr.body := rfl
@[simp] theorem _root_.Fe.Sem.Frame.setVal_block (fr : Frame) (v : ValueId) (val : Value) : (fr.setVal v val).block = fr.block := rfl
@[simp] theorem _root_.Fe.Sem.Frame.setVal_stmt (fr : Frame) (v : ValueId) (val : Value) : (fr.setVal v val).stmt = fr.stmt := rfl
@[simp] theorem _root_.Fe.Sem.Frame.setVal_env_size (fr : Frame) (v : ValueId) (val : Value) : (fr.setVal v val).env.size = fr.env.size := by
  simp [Frame.setVal]
@[simp] theorem _root_.Fe.Sem.Frame.succ_body (fr : Frame) : fr.succ.body = fr.body := rfl
@[simp] theorem _root_.Fe.Sem.Frame.succ_block (fr : Frame) : fr.succ.block = fr.block := rfl
@[simp] theorem _root_.Fe.Sem.Frame.succ_stmt (fr : Frame) : fr.succ.stmt = fr.stmt + 1 := rfl
@[simp] theorem _root_.Fe.Sem.Frame.succ_env (fr : Frame) : fr.succ.env = fr.env := rfl
@[simp] theorem _root_.Fe.Sem.Frame.setVal_sessions (fr : Frame) (v : ValueId) (val : Value) : (fr.setVal v val).sessions = fr.sessions := rfl
@[simp] theorem _root_.Fe.Sem.Frame.setVal_borrows (fr : Frame) (v : ValueId) (val : Value) : (fr.setVal v val).borrows = fr.borrows := rfl
@[simp] theorem _root_.Fe.Sem.Frame.succ_sessions (fr : Frame) : fr.succ.sessions = fr.sessions := rfl
@[simp] theorem _root_.Fe.Sem.Frame.succ_borrows (fr : Frame) : fr.succ.borrows = fr.borrows := rfl

/-! ### Compact N-side single-step lemmas -/

theorem step_define_forward {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {op : Fe.IR.Operand}
    {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.forward op)⟩)
    (hval : fr.env[op.value]? = some (some val)) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v val).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hval, pure_bind,
    define_eq hv, next_eq (fr := fr.setVal v val) hat.flags hat.block hat.stmt]
  rfl

theorem step_define_const {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {c : SConst}
    {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.const c)⟩)
    (heval : (evalExpr P host fr (.const c) : InterpM Fe.EVM.Env World (Value × Frame)) = pure (val, fr))
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v val).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P _ hat]
  simp only [execStatement, statementWork, heval, pure_bind,
    define_eq hv, next_eq (fr := fr.setVal v val) hat.flags hat.block hat.stmt]
  rfl

theorem step_define_unary_not {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {op : Fe.IR.Operand}
    {c : Bool} {ty : TypeId} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.unary .not op)⟩)
    (hval : fr.env[op.value]? = some (some (.bool c)))
    (hty : fr.body.values[op.value]?.map (·.ty) = some ty)
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.bool (!c))).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P _ hat]
  have hvt : (fr.valueTy op.value : InterpM Fe.EVM.Env World TypeId) = pure ty := by
    unfold Frame.valueTy
    cases h : fr.body.values[op.value]? with
    | none => simp [h] at hty
    | some vi => simp [h] at hty; subst hty; simp [expectSome_some]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hval, hvt, pure_bind,
    unaryValue, define_eq hv, next_eq (fr := fr.setVal v (.bool (!c))) hat.flags hat.block hat.stmt]
  rfl

theorem step_define_cmp {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {cop : CompOp} {lhs rhs : Fe.IR.Operand}
    {a b : Int} {ty : TypeId} {bits : Nat} {sg : Bool} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.comp cop) lhs rhs)⟩)
    (hl : fr.env[lhs.value]? = some (some (.int a)))
    (hr : fr.env[rhs.value]? = some (some (.int b)))
    (hty : fr.body.values[lhs.value]?.map (·.ty) = some ty)
    (htk : isIntTy P ty bits sg = true)
    (hv : v < fr.env.size) :
    let res : Bool := match cop with
      | .eq => a == b | .notEq => a != b | .lt => decide (a < b)
      | .ltEq => decide (a ≤ b) | .gt => decide (a > b) | .gtEq => decide (a ≥ b)
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.bool res)).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P _ hat]
  have hvt : (fr.valueTy lhs.value : InterpM Fe.EVM.Env World TypeId) = pure ty := by
    unfold Frame.valueTy
    cases h : fr.body.values[lhs.value]? with
    | none => simp [h] at hty
    | some vi => simp [h] at hty; subst hty; simp [expectSome_some]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hl, hr, hvt, pure_bind,
    binaryValue, Sem.IntTy.compare]
  cases cop <;> (simp only [define_eq hv, pure_bind, next_eq (fr := fr.setVal v _) hat.flags hat.block hat.stmt]; rfl)

theorem step_define_scalarCast_int {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {op : Fe.IR.Operand}
    {srcTy dstTy : TypeId} {bits1 bits2 : Nat} {sg1 sg2 : Bool} {a : Int}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.scalarCast op dstTy)⟩)
    (hval : fr.env[op.value]? = some (some (.int a)))
    (hsrc : fr.body.values[op.value]?.map (·.ty) = some srcTy)
    (h1 : isIntTy P srcTy bits1 sg1 = true)
    (h2 : isIntTy P dstTy bits2 sg2 = true)
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int ((Sem.IntTy.mk bits2 sg2).wrap a))).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P _ hat]
  have hvt : (fr.valueTy op.value : InterpM Fe.EVM.Env World TypeId) = pure srcTy := by
    unfold Frame.valueTy
    cases h : fr.body.values[op.value]? with
    | none => simp [h] at hsrc
    | some vi => simp [h] at hsrc; subst hsrc; simp [expectSome_some]
  have hi1 : ∃ ti1, P.types[srcTy]? = some ti1 ∧ ti1.kind = .int bits1 sg1 := by
    unfold isIntTy at h1; cases h : P.types[srcTy]? with
    | none => simp [h] at h1
    | some ti1 => rw [h] at h1; simp only [beq_iff_eq] at h1; exact ⟨ti1, rfl, h1⟩
  have hi2 : ∃ ti2, P.types[dstTy]? = some ti2 ∧ ti2.kind = .int bits2 sg2 := by
    unfold isIntTy at h2; cases h : P.types[dstTy]? with
    | none => simp [h] at h2
    | some ti2 => rw [h] at h2; simp only [beq_iff_eq] at h2; exact ⟨ti2, rfl, h2⟩
  obtain ⟨ti1, hti1, hk1⟩ := hi1
  obtain ⟨ti2, hti2, hk2⟩ := hi2
  have hcastP : Fold.castP P srcTy dstTy (.int a) = some (.int ((Sem.IntTy.mk bits2 sg2).wrap a)) := by
    simp [Fold.castP, Fold.castWrapP, hti1, hti2, hk1, hk2, oneField, fieldTys]
  have hcast := Fold.castP_eq (ρ := Fe.EVM.Env) (σ := World) hcastP (P.types.size + 1)
  simp only [execStatement, statementWork, evalExpr, Frame.value, hval, hvt, pure_bind,
    hcast, define_eq hv,
    next_eq (fr := fr.setVal v (.int ((Sem.IntTy.mk bits2 sg2).wrap a))) hat.flags hat.block hat.stmt]
  rfl

theorem step_define_aggMake {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {ty : TypeId}
    {ops : Array Fe.IR.Operand} {vals : Array Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.aggregateMake ty ops)⟩)
    (hvals : ops.mapM (fun o => fr.value o.value) = (pure vals : InterpM Fe.EVM.Env World (Array Value)))
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.agg vals)).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P _ hat]
  simp only [execStatement, statementWork, evalExpr, hvals, pure_bind,
    define_eq hv, next_eq (fr := fr.setVal v _) hat.flags hat.block hat.stmt]
  rfl

theorem step_define_projField {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {op : Fe.IR.Operand} {idx : Nat}
    {fields : Array Value} {fv : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.projectValue op #[.field idx])⟩)
    (hval : fr.env[op.value]? = some (some (.agg fields)))
    (hf : fields[idx]? = some fv) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v fv).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P _ hat]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hval, expectSome_some, pure_bind,
    ← Array.foldlM_toList, List.foldlM_cons, List.foldlM_nil,
    projectValue, hf, define_eq hv, next_eq (fr := fr.setVal v fv) hat.flags hat.block hat.stmt]
  rfl

theorem step_term_goto0 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk blkT : Block} {tgt : BlockId} {rest : List Frame} {s : InterpState} {w : World}
    (hfl : NoFlags fr.body) (hblk : fr.body.blocks[fr.block]? = some blk)
    (hst : blk.statements[fr.stmt]? = none) (hwk : fr.work = [])
    (hterm : blk.terminator = .goto ⟨tgt, #[]⟩)
    (htgt : fr.body.blocks[tgt]? = some blkT) (hpar : blkT.params = #[]) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.goto tgt :: rest⟩ s w := by
  unfold StepTo
  have hfl1 : (fr.applyFlags (.beforeTerminator fr.block) : InterpM Fe.EVM.Env World Frame) = pure fr :=
    applyFlags_eq hfl (.beforeTerminator fr.block)
  have hfl2 : ({ fr with block := tgt, stmt := 0, work := [] }.applyFlags (.blockStart tgt) : InterpM Fe.EVM.Env World Frame) =
      pure { fr with block := tgt, stmt := 0, work := [] } := applyFlags_eq (fr := { fr with block := tgt, stmt := 0, work := [] }) hfl (.blockStart tgt)
  simp only [Sem.step, hblk, hst, hwk, expectSome_some, pure_bind, hfl1,
    execTerminator, hterm, jump, htgt, hpar, Array.size_empty, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, Array.mapM_empty, ← Array.foldlM_toList, Array.toList_zip, Array.toList_empty,
    List.zip_nil_left, List.foldlM_nil, hfl2, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Fe.Sem.Frame.goto]

theorem step_term_goto1 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk blkT : Block} {tgt : BlockId} {argOp : Fe.IR.Operand} {pId : ValueId}
    {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hfl : NoFlags fr.body) (hblk : fr.body.blocks[fr.block]? = some blk)
    (hst : blk.statements[fr.stmt]? = none) (hwk : fr.work = [])
    (hterm : blk.terminator = .goto ⟨tgt, #[argOp]⟩)
    (htgt : fr.body.blocks[tgt]? = some blkT) (hpar : blkT.params = #[pId])
    (hval : fr.env[argOp.value]? = some (some val)) (hp : pId < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal pId val).goto tgt :: rest⟩ s w := by
  unfold StepTo
  have hfl1 : (fr.applyFlags (.beforeTerminator fr.block) : InterpM Fe.EVM.Env World Frame) = pure fr :=
    applyFlags_eq hfl (.beforeTerminator fr.block)
  have hfl2 : ({ fr.setVal pId val with block := tgt, stmt := 0, work := [] }.applyFlags (.blockStart tgt) : InterpM Fe.EVM.Env World Frame) =
      pure { fr.setVal pId val with block := tgt, stmt := 0, work := [] } :=
    applyFlags_eq (fr := { fr.setVal pId val with block := tgt, stmt := 0, work := [] }) hfl (.blockStart tgt)
  have hmap : (#[argOp].mapM (fun o => fr.value o.value) : InterpM Fe.EVM.Env World (Array Value)) = pure #[val] := by
    rw [Array.mapM_eq_mapM_toList]
    simp [Frame.value, hval]
  simp only [Sem.step, hblk, hst, hwk, expectSome_some, pure_bind, hfl1,
    execTerminator, hterm, jump, htgt, hpar, hmap, List.size_toArray, List.length_cons, List.length_nil,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    ← Array.foldlM_toList, Array.toList_zip, List.zip_cons_cons, List.zip_nil_left,
    List.foldlM_cons, List.foldlM_nil, define_eq hp, hfl2, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Fe.Sem.Frame.goto]

theorem step_term_branch0 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk blkT : Block} {cond : Fe.IR.Operand} {bVal : Bool}
    {thenT elseT : Fe.IR.Successor} {rest : List Frame} {s : InterpState} {w : World}
    (hfl : NoFlags fr.body) (hblk : fr.body.blocks[fr.block]? = some blk)
    (hst : blk.statements[fr.stmt]? = none) (hwk : fr.work = [])
    (hterm : blk.terminator = .branch cond thenT elseT)
    (hval : fr.env[cond.value]? = some (some (.bool bVal)))
    (hargs : (if bVal then thenT else elseT).args = #[])
    (htgt : fr.body.blocks[(if bVal then thenT else elseT).block]? = some blkT)
    (hpar : blkT.params = #[]) :
    StepTo P host I ⟨fr :: rest⟩ s w
      ⟨fr.goto (if bVal then thenT else elseT).block :: rest⟩ s w := by
  unfold StepTo
  have hfl1 : (fr.applyFlags (.beforeTerminator fr.block) : InterpM Fe.EVM.Env World Frame) = pure fr :=
    applyFlags_eq hfl (.beforeTerminator fr.block)
  cases bVal
  · simp only [Bool.false_eq_true, ↓reduceIte] at htgt hargs
    have hfl2 : ({ fr with block := elseT.block, stmt := 0, work := [] }.applyFlags (.blockStart elseT.block) : InterpM Fe.EVM.Env World Frame) =
        pure { fr with block := elseT.block, stmt := 0, work := [] } :=
      applyFlags_eq (fr := { fr with block := elseT.block, stmt := 0, work := [] }) hfl (.blockStart elseT.block)
    simp only [Sem.step, hblk, hst, hwk, expectSome_some, pure_bind, hfl1,
      execTerminator, hterm, Frame.value, hval, Bool.false_eq_true, ↓reduceIte, jump, htgt, hpar, hargs,
      Array.size_empty, bne_self_eq_false, Array.mapM_empty, ← Array.foldlM_toList,
      Array.toList_zip, Array.toList_empty, List.zip_nil_left, List.foldlM_nil, hfl2,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Fe.Sem.Frame.goto]
  · simp only [↓reduceIte] at htgt hargs
    have hfl2 : ({ fr with block := thenT.block, stmt := 0, work := [] }.applyFlags (.blockStart thenT.block) : InterpM Fe.EVM.Env World Frame) =
        pure { fr with block := thenT.block, stmt := 0, work := [] } :=
      applyFlags_eq (fr := { fr with block := thenT.block, stmt := 0, work := [] }) hfl (.blockStart thenT.block)
    simp only [Sem.step, hblk, hst, hwk, expectSome_some, pure_bind, hfl1,
      execTerminator, hterm, Frame.value, hval, ↓reduceIte, jump, htgt, hpar, hargs,
      Array.size_empty, bne_self_eq_false, Bool.false_eq_true, Array.mapM_empty, ← Array.foldlM_toList,
      Array.toList_zip, Array.toList_empty, List.zip_nil_left, List.foldlM_nil, hfl2,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Fe.Sem.Frame.goto]

theorem steps_store_root0 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {ty : TypeId} {op : Fe.IR.Operand}
    {rinfo : RootInfo} {c : Nat} {old : Option Value} {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .store ⟨.root 0, #[], ty⟩ op⟩)
    (hrinfo : fr.body.roots[0]? = some rinfo)
    (hroot : fr.roots[0]? = some (some (.cell c [])))
    (hval : fr.env[op.value]? = some (some val))
    (hc : s.cells[c]? = some old) :
    Steps P host I ⟨fr :: rest⟩ s w
      ⟨fr.succ :: rest⟩ { s with cells := s.cells.set! c (some val) } w := by
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) rinfo.ty [] (.store ty val)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, Frame.value, hval, placeBase, hrinfo, hroot,
      expectSome_some, pure_bind, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) rinfo.ty [] (.store ty val)] } :: rest⟩ s w
      ⟨{ fr with work := [.finish] } :: rest⟩
      { s with cells := s.cells.set! c (some val) } w := by
    have hlt : c < s.cells.size := by
      by_contra hge; simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      storeRef, StateT.run_map, StateT.run_bind, writeCell_run hlt, pure_bind, 
      InterpState.setCell, Array.set!_eq_setIfInBounds]
    rfl
  have h3 : StepTo P host I ⟨{ fr with work := [.finish] } :: rest⟩
      { s with cells := s.cells.set! c (some val) } w
      ⟨fr.succ :: rest⟩ { s with cells := s.cells.set! c (some val) } w :=
    stepTo_finish P host I hat.flags hat.block hat.stmt rfl
  exact .step h1 (.step h2 (.single h3))

theorem steps_load_root0 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {ty : TypeId} {m : ReadMode}
    {rinfo : RootInfo} {c : Nat} {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.load ⟨.root 0, #[], ty⟩ m)⟩)
    (hrinfo : fr.body.roots[0]? = some rinfo)
    (hroot : fr.roots[0]? = some (some (.cell c [])))
    (hc : s.cells[c]? = some (some val))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v val).succ :: rest⟩ s w := by
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) rinfo.ty [] (.load v ty)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, hrinfo, hroot, expectSome_some, pure_bind, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) rinfo.ty [] (.load v ty)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v val] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      loadRef, StateT.run_map, StateT.run_bind, readCell_run hc (by rfl : val.get [] = .ok val),
      pure_bind]
    rfl
  have h3 : StepTo P host I ⟨{ fr with work := [.define v val] } :: rest⟩ s w
      ⟨(fr.setVal v val).succ :: rest⟩ s w :=
    stepTo_define P host I hat.flags hat.block hat.stmt rfl hv
  exact .step h1 (.step h2 (.single h3))

theorem steps_load_capField {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v carrier : ValueId} {idx : Nat} {fty capTy sty : TypeId} {m : ReadMode}
    {c : Nat} {cinfo sinfo : TypeInfo} {ck : CapabilityKind} {sfields : Array FieldInfo} {fi : FieldInfo}
    {fields : Array Value} {fv : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.load ⟨.capabilityTarget carrier, #[.field idx], fty⟩ m)⟩)
    (hcar : fr.env[carrier]? = some (some (.ref (.cell c []))))
    (hcarTy : fr.body.values[carrier]?.map (·.ty) = some capTy)
    (hcinfo : P.types[capTy]? = some cinfo) (hck : cinfo.kind = .capability ck sty)
    (hc : s.cells[c]? = some (some (.agg fields)))
    (hsinfo : P.types[sty]? = some sinfo) (hsk : sinfo.kind = .struct sfields)
    (hfi : sfields[idx]? = some fi) (hfv : fields[idx]? = some fv)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v fv).succ :: rest⟩ s w := by
  have hvt : (fr.valueTy carrier : InterpM Fe.EVM.Env World TypeId) = pure capTy := by
    unfold Frame.valueTy
    cases h : fr.body.values[carrier]? with
    | none => simp [h] at hcarTy
    | some vi => simp [h] at hcarTy; subst hcarTy; simp [expectSome_some]
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) sty [.field idx] (.load v fty)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, Frame.value, hcar, hvt, expectSome_some, pure_bind,
      selectAccess, typeInfo, hcinfo, hck, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) sty [.field idx] (.load v fty)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v fv] } :: rest⟩ s w := by
    have hget : (Value.agg fields).get [.field idx] = .ok fv := by simp [Value.get, hfv]
    have hstTy : (stepTy P sty (.field idx) : InterpM Fe.EVM.Env World TypeId) = pure fi.ty :=
      stepTy_field hsinfo (by rw [fieldTys, hsk]; simp [hfi])
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep,
      hstTy, typeInfo, hsinfo, pinRef, afterPlace, loadRef, List.nil_append,
      StateT.run_map, StateT.run_bind, readCell_run hc hget, pure_bind]
    rfl
  have h3 : StepTo P host I ⟨{ fr with work := [.define v fv] } :: rest⟩ s w
      ⟨(fr.setVal v fv).succ :: rest⟩ s w :=
    stepTo_define P host I hat.flags hat.block hat.stmt rfl hv
  exact .step h1 (.step h2 (.single h3))

theorem steps_call_body_define {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {vRes : ValueId} {site : String} {callee : FuncId}
    {args : Array Fe.IR.Operand} {argv : Array Value} {val : Value}
    {rest : List Frame} {s s' : InterpState} {w w' : World}
    (hat : AtStmt fr blk ⟨sid, .define vRes (.call site callee args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) = (pure argv : InterpM Fe.EVM.Env World (Array Value)))
    (hbody : (nBodyOf P callee).isSome = true)
    (hv : vRes < fr.env.size) (hpend : fr.pending = none)
    (hret : ReturnsTo P host I callee argv #[] ({ fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest) s w val s' w') :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal vRes val).succ :: rest⟩ s' w' := by
  obtain ⟨fr₀, s₀, w₀, frR, hent, hsteps, hatR⟩ := hret
  cases hfn : P.funcs[callee]? with
  | none => unfold nBodyOf at hbody; simp [hfn] at hbody
  | some fn =>
    cases hfk : fn.kind <;> try (unfold nBodyOf at hbody; simp [hfn, hfk] at hbody; done)
    have hstep1 : StepTo P host I ⟨fr :: rest⟩ s w
        ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w := by
      unfold StepTo; rw [step_atStmt P _ hat]
      simp only [execStatement, statementWork, hfn, hfk, expectSome_some, pure_bind, hargs]
      rfl
    have hstep2 : StepTo P host I
        ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w
        ⟨fr₀ :: { fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest⟩ s₀ w₀ := by
      unfold StepTo; unfold EnterOk at hent
      simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, map_eq_pure_bind,
        bind_assoc, StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure,
        Fe.M.exec_bind, Fe.M.exec_pure, hent]
    have hstepRet : StepTo P host I
        ⟨frR :: { fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest⟩ s' w'
        ⟨{ fr with work := [.storeBacks [], .define vRes val], pending := none } :: rest⟩ s' w' := by
      obtain ⟨hwkR, hssR, hbrR, hflR, blkR, retR, hblkR, hstR, htermR, hretV⟩ := hatR
      unfold StepTo
      cases retR with
      | none =>
        simp only [RetVal] at hretV; subst hretV
        simp only [Sem.step, hblkR, hstR, hwkR, expectSome_some, pure_bind,
          StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure, hflR s',
          Fe.M.exec_pure, execTerminator,
          htermR, hssR, hbrR, Array.isEmpty_empty, Bool.not_true, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte]
      | some opR =>
        simp only [RetVal] at hretV
        simp only [Sem.step, hblkR, hstR, hwkR, expectSome_some, pure_bind,
          StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure, hflR s',
          Fe.M.exec_pure, execTerminator,
          htermR, hssR, hbrR, Array.isEmpty_empty, Bool.not_true, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, Frame.value, hretV]
    have hstepSB : StepTo P host I
        ⟨{ fr with work := [.storeBacks [], .define vRes val], pending := none } :: rest⟩ s' w'
        ⟨{ fr with work := [.define vRes val], pending := none } :: rest⟩ s' w' := by
      unfold StepTo
      simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork]
      rfl
    have hstepDef : StepTo P host I
        ⟨{ fr with work := [.define vRes val], pending := none } :: rest⟩ s' w'
        ⟨(fr.setVal vRes val).succ :: rest⟩ s' w' := by
      have hfrEq : { fr with work := [.define vRes val], pending := none } = { fr with work := [.define vRes val] } := by
        cases fr; simp_all
      rw [hfrEq]; exact stepTo_define P host I hat.flags hat.block hat.stmt rfl hv
    exact .step hstep1 (.step hstep2 (hsteps.trans (.step hstepRet (.step hstepSB (.single hstepDef)))))

theorem step_call_bitcast_define {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {sp : String} {g : FuncId}
    {args : Array Fe.IR.Operand} {argv : Array Value}
    {params : Array TypeId} {result : TypeId} {tyArgs : Array TypeId} {fn : Func}
    {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call sp g args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) = (pure argv : InterpM Fe.EVM.Env World (Array Value)))
    (hfn : P.funcs[g]? = some fn)
    (hfk : fn.kind = .intrinsic .bitcast params result tyArgs)
    (hint : (intrinsic P host .bitcast params result tyArgs argv : InterpM Fe.EVM.Env World Value) = pure val)
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v val).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P _ hat]
  simp only [execStatement, statementWork, hfn, hfk, expectSome_some, pure_bind, hargs, hint,
    define_eq hv, next_eq (fr := fr.setVal v val) hat.flags hat.block hat.stmt]
  rfl

theorem scalarArgs_1_nonRef {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {p0 : TypeId} {v0 : Value}
    (hnr : ¬ ∃ r, v0 = .ref r) (hp0 : P.types[p0]?.isSome = true) :
    (scalarArgs P host false #[p0] #[v0] : InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P p0], #[v0]) := by
  cases h : P.types[p0]? with
  | none => simp [h] at hp0
  | some ti =>
    simp only [scalarArgs, Array.mapM_eq_mapM_toList, Array.toList_zip,
      List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil,
      typeInfo, h, expectSome_some, pure_bind, unwrapViewTy]
    cases hk : ti.kind <;> cases v0 with
    | ref r => exact absurd ⟨r, rfl⟩ hnr
    | _ => simp

theorem scalarArgs_2_nonRef {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {p0 p1 : TypeId} {v0 v1 : Value}
    (hnr0 : ¬ ∃ r, v0 = .ref r) (hnr1 : ¬ ∃ r, v1 = .ref r)
    (hp0 : P.types[p0]?.isSome = true) (hp1 : P.types[p1]?.isSome = true) :
    (scalarArgs P host false #[p0, p1] #[v0, v1] : InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P p0, unwrapViewTy P p1], #[v0, v1]) := by
  cases h0 : P.types[p0]? with
  | none => simp [h0] at hp0
  | some t0 =>
    cases h1 : P.types[p1]? with
    | none => simp [h1] at hp1
    | some t1 =>
      simp only [scalarArgs, Array.mapM_eq_mapM_toList, Array.toList_zip, List.zip_cons_cons, List.zip_nil_left,
        List.mapM_cons, List.mapM_nil, typeInfo, h0, h1, expectSome_some, pure_bind]
      split
      · exact absurd ⟨_, rfl⟩ hnr0
      · rename_i ck0 tg0 _ h0k _
        simp only [pure_bind]
        split
        · exact absurd ⟨_, rfl⟩ hnr1
        · rename_i ck1 tg1 _ h1k _
          simp [unwrapViewTy, h0, h1, h0k, h1k]
        · rename_i _ _ h1k
          simp only [pure_bind, map_pure, unwrapViewTy, h0, h1, h0k]
          cases hk : t1.kind with
          | capability ck tg => simp_all
          | _ => simp
      · rename_i _ _ h0k
        simp only [pure_bind]
        split
        · exact absurd ⟨_, rfl⟩ hnr1
        · rename_i ck1 tg1 _ h1k _
          simp only [pure_bind, map_pure, unwrapViewTy, h0, h1, h1k]
          cases hk : t0.kind with
          | capability ck tg => simp_all
          | _ => simp
        · rename_i _ _ h1k
          simp only [pure_bind, map_pure, unwrapViewTy, h0, h1]
          cases hk0 : t0.kind with
          | capability ck tg => simp_all
          | _ =>
            cases hk1 : t1.kind with
            | capability ck tg => simp_all
            | _ => simp

private theorem interpM_exec_map {α β : Type} {f : α → β} {m : InterpM Fe.EVM.Env World α}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv} {a : α}
    (hm : (m.run s).run.exec I w = some (.ok (.ok (a, s'), w'))) :
    ((f <$> m).run s).run.exec I w = some (.ok (.ok (f a, s'), w')) := by
  simp only [go_map, Fe.M.exec_bind, hm]; rfl

theorem step_call_builtin_define {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {sp : String} {g : FuncId}
    {args : Array Fe.IR.Operand} {argv : Array Value} {bn : Fe.IR.Builtin}
    {params : Array TypeId} {result : TypeId} {tyArgs : Array TypeId} {fn : Func}
    {params' : Array TypeId} {argv' : Array Value} {val : Value}
    {rest : List Frame} {s s' : InterpState} {w w' : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call sp g args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) = (pure argv : InterpM Fe.EVM.Env World (Array Value)))
    (hfn : P.funcs[g]? = some fn)
    (hfk : fn.kind = .intrinsic (.builtin bn) params result tyArgs)
    (hnh : bn ≠ .ReturnData ∧ bn ≠ .ReturnWord ∧ bn ≠ .Stop ∧ bn ≠ .SelfDestruct ∧ bn ≠ .Clear)
    (hsc : (scalarArgs P host false params argv : InterpM Fe.EVM.Env World (Array TypeId × Array Value)) = pure (params', argv'))
    (hint : ((intrinsic P host (.builtin bn) params result tyArgs argv).run s).run.exec I w = some (.ok (.ok (val, s'), w')))
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v val).succ :: rest⟩ s' w' := by
  unfold StepTo; rw [step_atStmt P _ hat]
  rcases hnh with ⟨h1, h2, h3, h4, h5⟩
  have hgo : ((do
      let v_1 ← intrinsic P host (.builtin bn) params result tyArgs argv
      let fr₁ ← fr.define v v_1
      let fr₂ ← fr₁.next
      pure ({ frames := fr₂ :: rest } : Machine) : InterpM Fe.EVM.Env World Machine).run s).run.exec I w =
      some (.ok (.ok (⟨(fr.setVal v val).succ :: rest⟩, s'), w')) := by
    simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hint,
      define_eq hv, pure_bind, next_eq (fr := fr.setVal v val) hat.flags hat.block hat.stmt,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  have hres := interpM_exec_map (β := Machine ⊕ Value) (f := Sum.inl) hgo
  simp only [execStatement, statementWork, hfn, hfk, expectSome_some, pure_bind, hargs, hsc]
  cases bn <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5 | exact hres

/-! ## Section 2: Checked stdlib helpers -/

/-! #### 1. `encoded_len` (returns `32`) -/

def encodedLen32Ok (P : Program) (U : HModule) (gU : String) (gN : FuncId) (keyIsView : Bool) : Bool :=
  constWordUOk U gU 32 &&
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 1 (if keyIsView then some 0 else none) &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.const c)⟩], .return (some opR) =>
        decide (v1 < b.values.size) && sconstIntIs P c 32 && opR.value == v1
      | _, _ => false
    | none => false

theorem encodedLen32_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {keyIsView : Bool}
    {hArg : Fe.Sonatina.H.Val} {nArg : Value} {st : Fe.Sonatina.H.State} {o : FOut}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : encodedLen32Ok P S.module gU gN keyIsView = true)
    (href : keyIsView = true → ∃ r, nArg = .ref r)
    (hrun : ExecFunc S I gU [hArg] st o) :
    o = .ret [.int 256 32] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[nArg] #[] rest s w (.int 32) s w := by
  unfold encodedLen32Ok at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hu, hn⟩ := hok
  refine ⟨constWordU_sound hu hrun, ?_⟩
  cases hb : nBodyOf P gN with
  | none => simp [hb] at hn
  | some b =>
    rw [hb] at hn; simp only [Bool.and_eq_true] at hn
    obtain ⟨hin, hblk⟩ := hn
    cases h0 : b.blocks[0]? with
    | none => simp [h0] at hblk
    | some blk =>
      rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hst⟩ := hblk
      split at hst <;> try (simp at hst; done)
      next sid1 v1 c opR hsts hterm =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
        obtain ⟨⟨hv1, hc⟩, hopR⟩ := hst
        have hent : EnterOk P (specHost regionLen creations) I gN #[nArg] #[] s w
            ((frame0 gN b #[] s.cells.size).setVal 0 nArg) s w := by
          cases keyIsView with
          | false => exact enterSimple0_1 hb hin
          | true => obtain ⟨r, rfl⟩ := href rfl; exact enterSimple0_1_ref hb hin
        have hnf : NoFlags b := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
          exact simpleNoFlags_noFlags hin.1.1.1.2
        have hfr0_blk : b.entry = 0 := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
        have hsz1 : blk.statements.size = 1 := by have := congrArg List.length hsts; simpa using this
        have hst0 : blk.statements[0]? = some ⟨sid1, .define v1 (.const c)⟩ := by
          simp [← Array.getElem?_toList, hsts]
        let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 nArg
        let fr1 := (fr0.setVal v1 (.int 32)).succ
        have hs1 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr1 :: rest⟩ s w := step_define_const (blk := blk) (sid := sid1)
          ⟨hnf, by simp [fr0, frame0, Frame.setVal, hfr0_blk, h0], by simp [fr0, frame0, Frame.setVal, hst0], rfl⟩
          (evalExpr_sconstInt (by decide) hc) (by simp [fr0, Frame.setVal, frame0, hv1])
        have hret : AtReturn fr1 (.int 32) :=
          atReturn_of hnf
            (by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0])
            (by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, hsz1]) hterm rfl rfl rfl
            (by simp only [RetVal]; rw [hopR]; simp [fr1, fr0, Frame.setVal, Frame.succ, frame0, hv1])
        exact ⟨fr0, s, w, fr1, hent, .single hs1, hret⟩

/-! #### 2. `<u256 as IntWord>::to_word` & `<usize as IntWord>::from_word` (N-only helpers) -/

def toWordU256NOk (P : Program) (gN : FuncId) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 1 none &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [], .return (some opR) => opR.value == 0
      | [⟨_, .define v1 (.forward op0)⟩], .return (some opR) =>
        decide (v1 < b.values.size) && op0.value == 0 && opR.value == v1
      | _, _ => false
    | none => false

theorem toWordU256N_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gN : FuncId} {n : Nat} {s : InterpState} {w : World} {rest : List Frame}
    (hok : toWordU256NOk P gN = true) :
    ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int n) s w := by
  unfold toWordU256NOk at hok
  cases hb : nBodyOf P gN with
  | none => simp [hb] at hok
  | some b =>
    rw [hb] at hok; simp only [Bool.and_eq_true] at hok
    obtain ⟨hin, hblk⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => simp [h0] at hblk
    | some blk =>
      rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hst⟩ := hblk
      have hent := enterSimple0_1 (host := specHost regionLen creations) (I := I) (s := s) (w := w) (v0 := .int n) hb hin
      have hnf : NoFlags b := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
        exact simpleNoFlags_noFlags hin.1.1.1.2
      have hv0lt : 0 < b.values.size := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
      have hfr0_blk : b.entry = 0 := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
      let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
      split at hst <;> try (simp at hst; done)
      · next opR hsts hterm =>
        simp only [beq_iff_eq] at hst
        have hsz0 : blk.statements.size = 0 := by have := congrArg List.length hsts; simpa using this
        exact ⟨fr0, s, w, fr0, hent, .refl _ _ _,
          atReturn_of hnf (by simp [fr0, frame0, Frame.setVal, hfr0_blk, h0])
            (by simp [fr0, frame0, Frame.setVal, hsz0]) hterm rfl rfl rfl
            (by simp only [RetVal]; rw [hst]; simp [fr0, Frame.setVal, frame0, hv0lt])⟩
      · next sid1 v1 op0 opR hsts hterm =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
        obtain ⟨⟨hv1, hop0⟩, hopR⟩ := hst
        have hsz1 : blk.statements.size = 1 := by have := congrArg List.length hsts; simpa using this
        have hst0 : blk.statements[0]? = some ⟨sid1, .define v1 (.forward op0)⟩ := by
          simp [← Array.getElem?_toList, hsts]
        let fr1 := (fr0.setVal v1 (.int n)).succ
        have hs1 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr1 :: rest⟩ s w := step_define_forward (blk := blk) (sid := sid1) (op := op0)
          ⟨hnf, by simp [fr0, frame0, Frame.setVal, hfr0_blk, h0], by simp [fr0, frame0, Frame.setVal, hst0], rfl⟩
          (by rw [hop0]; simp [fr0, Frame.setVal, frame0, hv0lt]) (by simp [fr0, Frame.setVal, frame0, hv1])
        exact ⟨fr0, s, w, fr1, hent, .single hs1,
          atReturn_of hnf (by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0])
            (by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, hsz1]) hterm rfl rfl rfl
            (by simp only [RetVal]; rw [hopR]; simp [fr1, fr0, Frame.setVal, Frame.succ, frame0, hv1])⟩

def fromWordUsizeNOk (P : Program) (gN : FuncId) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 1 none &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ gCast args eff)⟩], .return (some opR) =>
        decide (v1 < b.values.size) && eff.isEmpty && opR.value == v1 &&
        (match args.toList with
          | [a0] =>
            a0.value == 0 &&
            match P.funcs[gCast]? with
            | some fn =>
              match fn.kind with
              | .intrinsic .bitcast ps res _ =>
                match ps.toList with
                | [pt0] => P.types[pt0]?.isSome && isIntTy P (unwrapViewTy P pt0) 256 false && isIntTy P res 256 false
                | _ => false
              | _ => false
            | none => false
          | _ => false)
      | _, _ => false
    | none => false

theorem fromWordUsizeN_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gN : FuncId} {n : Nat} {s : InterpState} {w : World} {rest : List Frame}
    (hok : fromWordUsizeNOk P gN = true) (hn : n < 2 ^ 256) :
    ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int n) s w := by
  unfold fromWordUsizeNOk at hok
  cases hb : nBodyOf P gN with
  | none => simp [hb] at hok
  | some b =>
    rw [hb] at hok; simp only [Bool.and_eq_true] at hok
    obtain ⟨hin, hblk⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => simp [h0] at hblk
    | some blk =>
      rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hst⟩ := hblk
      split at hst <;> try (simp at hst; done)
      next sid1 v1 sp1 gCast args eff opR hsts hterm =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff, beq_iff_eq] at hst
        obtain ⟨⟨⟨hv1, heff⟩, hopR⟩, hargs⟩ := hst
        cases ha : args.toList <;> rw [ha] at hargs <;> try (simp at hargs)
        case cons a0 ar => cases ar with | cons _ _ => simp at hargs | nil =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hargs
        obtain ⟨ha0, hcast⟩ := hargs
        split at hcast; swap; · cases hcast
        rename_i fnC hfnC
        split at hcast; swap; · cases hcast
        rename_i psC resC tyArgsC hfkC
        split at hcast; swap; · cases hcast
        rename_i pt0 hpsC
        simp only [Bool.and_eq_true] at hcast
        obtain ⟨⟨hpt0S, hpt0I⟩, hresI⟩ := hcast
        have hpsEq : psC = #[pt0] := by have := congrArg Array.mk hpsC; simpa using this
        have hargsEq : args = #[a0] := by have := congrArg Array.mk ha; simpa using this
        have hent := enterSimple0_1 (host := specHost regionLen creations) (I := I) (s := s) (w := w) (v0 := .int n) hb hin
        have hnf : NoFlags b := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
          exact simpleNoFlags_noFlags hin.1.1.1.2
        have hv0lt : 0 < b.values.size := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
        have hfr0_blk : b.entry = 0 := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
        have hintC : (intrinsic P (specHost regionLen creations) .bitcast psC resC tyArgsC #[.int n] : InterpM Fe.EVM.Env World Value) = pure (.int n) := by
          rw [hpsEq]
          have hsc := scalarArgs_1_nonRef (P := P) (host := specHost regionLen creations) (p0 := pt0) (v0 := .int n)
            (by rintro ⟨_, h⟩; cases h) hpt0S
          unfold isIntTy at hpt0I hresI
          cases hti1 : P.types[unwrapViewTy P pt0]? with
          | none => simp [hti1] at hpt0I
          | some t1 =>
            cases hti2 : P.types[resC]? with
            | none => simp [hti2] at hresI
            | some t2 =>
              rw [hti1] at hpt0I; rw [hti2] at hresI; simp only [beq_iff_eq] at hpt0I hresI
              have hwr : (Sem.IntTy.mk 256 false).wrap n = n := by
                simp only [Sem.IntTy.wrap, Sem.IntTy.ofPattern, Sem.IntTy.pattern, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                have hm : (n : Int) % ((2 ^ 256 : Nat) : Int) = (n : Int) :=
                  Int.emod_eq_of_lt (Int.natCast_nonneg n) (by omega)
                rw [hm, Int.toNat_natCast, Nat.mod_eq_of_lt hn]
              have hcastP : Fold.castP P (unwrapViewTy P pt0) resC (.int n) = some (.int n) := by
                simp [Fold.castP, Fold.castWrapP, hti1, hti2, hpt0I, hresI, oneField, fieldTys, hwr]
              have hcast := Fold.castP_eq (ρ := Fe.EVM.Env) (σ := World) hcastP (P.types.size + 1)
              unfold intrinsic
              simp only [show (#[pt0].size != #[Value.int n].size) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                hsc, pure_bind, expectSome_some, Array.getElem?_singleton, Option.orElse_eq_orElse,
                Option.orElse_some, hcast]
        have hst0 : blk.statements[0]? = some ⟨sid1, .define v1 (.call sp1 gCast args #[])⟩ := by
          rw [← heff]; simp [← Array.getElem?_toList, hsts]
        have hsz1 : blk.statements.size = 1 := by have := congrArg List.length hsts; simpa using this
        let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
        let fr1 := (fr0.setVal v1 (.int n)).succ
        have hs1 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr1 :: rest⟩ s w := step_call_bitcast_define (blk := blk) (sid := sid1) (sp := sp1) (g := gCast) (args := args)
          ⟨hnf, by simp [fr0, frame0, Frame.setVal, hfr0_blk, h0], by simp [fr0, frame0, Frame.setVal, hst0], rfl⟩
          (by rw [hargsEq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha0, fr0, Frame.setVal, frame0, hv0lt])
          hfnC hfkC hintC (by simp [fr0, Frame.setVal, frame0, hv1])
        refine ⟨fr0, s, w, fr1, hent, .single hs1, rfl, rfl, rfl, fun s => by rw [applyFlags_eq hnf]; rfl, blk, some opR,
          by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0],
          by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, hsz1], hterm, ?_⟩
        simp only [RetVal]; rw [hopR]; simp [fr1, fr0, Frame.setVal, Frame.succ, frame0, hv1]

/-! #### 3. `downcast_unchecked` (`u256 -> usize`) -/

def downcastUncheckedOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  downcastUncheckedUOk U gU &&
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 1 none &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ gTo args1 eff1)⟩,
         ⟨_, .define v2 (.forward opF)⟩,
         ⟨_, .define v3 (.call _ gFrom args2 eff2)⟩], .return (some opR) =>
        decide (v1 < b.values.size) && decide (v2 < b.values.size) && decide (v3 < b.values.size) &&
        eff1.isEmpty && eff2.isEmpty &&
        (match args1.toList, args2.toList with
          | [a0], [a1] =>
            a0.value == 0 && opF.value == v1 && a1.value == v2 && opR.value == v3 &&
            toWordU256NOk P gTo && fromWordUsizeNOk P gFrom
          | _, _ => false)
      | _, _ => false
    | none => false

theorem downcastUnchecked_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : downcastUncheckedOk P S.module gU gN = true) (hn : n < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    o = .ret [.int 256 n] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int n) s w := by
  unfold downcastUncheckedOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hu, hnOk⟩ := hok
  refine ⟨downcastUncheckedU_sound hu hrun, ?_⟩
  cases hb : nBodyOf P gN with
  | none => simp [hb] at hnOk
  | some b =>
    rw [hb] at hnOk; simp only [Bool.and_eq_true] at hnOk
    obtain ⟨hin, hblk⟩ := hnOk
    cases h0 : b.blocks[0]? with
    | none => simp [h0] at hblk
    | some blk =>
      rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hst⟩ := hblk
      split at hst <;> try (simp at hst; done)
      next sid1 v1 sp1 gTo args1 eff1 sid2 v2 opF sid3 v3 sp2 gFrom args2 eff2 opR hsts hterm =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff] at hst
        obtain ⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, heff1⟩, heff2⟩, hrest⟩ := hst
        cases ha1 : args1.toList <;> rw [ha1] at hrest <;> try (simp at hrest)
        case cons a0 a1r => cases a1r with | cons _ _ => simp at hrest | nil =>
        cases ha2 : args2.toList <;> rw [ha2] at hrest <;> try (simp at hrest)
        case cons a1 a2r => cases a2r with | cons _ _ => simp at hrest | nil =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest
        obtain ⟨⟨⟨⟨⟨ha0, hopF⟩, ha1Eq⟩, hopR⟩, hto⟩, hfrom⟩ := hrest
        have ha1Eq' : args1 = #[a0] := by have := congrArg Array.mk ha1; simpa using this
        have ha2Eq' : args2 = #[a1] := by have := congrArg Array.mk ha2; simpa using this
        have hent := enterSimple0_1 (host := specHost regionLen creations) (I := I) (s := s) (w := w) (v0 := .int n) hb hin
        have hnf : NoFlags b := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
          exact simpleNoFlags_noFlags hin.1.1.1.2
        have hv0lt : 0 < b.values.size := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
        have hfr0_blk : b.entry = 0 := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
        have hsz3 : blk.statements.size = 3 := by have := congrArg List.length hsts; simpa using this
        have hst0 : blk.statements[0]? = some ⟨sid1, .define v1 (.call sp1 gTo args1 #[])⟩ := by
          rw [← heff1]; simp [← Array.getElem?_toList, hsts]
        have hst1 : blk.statements[1]? = some ⟨sid2, .define v2 (.forward opF)⟩ := by
          simp [← Array.getElem?_toList, hsts]
        have hst2 : blk.statements[2]? = some ⟨sid3, .define v3 (.call sp2 gFrom args2 #[])⟩ := by
          rw [← heff2]; simp [← Array.getElem?_toList, hsts]
        let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
        let fr1 := (fr0.setVal v1 (.int n)).succ
        let fr2 := (fr1.setVal v2 (.int n)).succ
        let fr3 := (fr2.setVal v3 (.int n)).succ
        have htoSome : (nBodyOf P gTo).isSome = true := by
          unfold toWordU256NOk at hto; cases h : nBodyOf P gTo <;> simp [h] at hto ⊢
        have hfromSome : (nBodyOf P gFrom).isSome = true := by
          unfold fromWordUsizeNOk at hfrom; cases h : nBodyOf P gFrom <;> simp [h] at hfrom ⊢
        have hs1 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr1 :: rest⟩ s w :=
          steps_call_body_define (blk := blk) (sid := sid1) (site := sp1) (callee := gTo) (args := args1)
            ⟨hnf, by simp [fr0, frame0, Frame.setVal, hfr0_blk, h0], by simp [fr0, frame0, Frame.setVal, hst0], rfl⟩
            (by rw [ha1Eq']; simp [Array.mapM_eq_mapM_toList, Frame.value, ha0, fr0, Frame.setVal, frame0, hv0lt])
            htoSome (by simp [fr0, Frame.setVal, frame0, hv1]) rfl (toWordU256N_sound hto)
        have hs2 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w ⟨fr2 :: rest⟩ s w :=
          step_define_forward (blk := blk) (sid := sid2) (op := opF)
            ⟨hnf, by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0], by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, hst1], rfl⟩
            (by rw [hopF]; simp [fr1, fr0, Frame.setVal, Frame.succ, frame0, hv1]) (by simp [fr1, fr0, Frame.setVal, Frame.succ, frame0, hv2])
        have hs3 : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w ⟨fr3 :: rest⟩ s w :=
          steps_call_body_define (blk := blk) (sid := sid3) (site := sp2) (callee := gFrom) (args := args2)
            ⟨hnf, by simp [fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0],
              by simp [fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, hst2], rfl⟩
            (by rw [ha2Eq']; simp [Array.mapM_eq_mapM_toList, Frame.value, ha1Eq, fr2, fr1, fr0, Frame.setVal, Frame.succ, frame0, hv2])
            hfromSome (by simp [fr2, fr1, fr0, Frame.setVal, Frame.succ, frame0, hv3]) rfl (fromWordUsizeN_sound hfrom hn)
        refine ⟨fr0, s, w, fr3, hent, hs1.trans (.step hs2 hs3), rfl, rfl, rfl, fun s => by rw [applyFlags_eq hnf]; rfl, blk, some opR,
          by simp [fr3, fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0],
          by simp [fr3, fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, hsz3], hterm, ?_⟩
        simp only [RetVal]; rw [hopR]; simp [fr3, fr2, fr1, fr0, Frame.setVal, Frame.succ, frame0, hv3]

/-! #### 4. `downcast_saturate` (`u256 -> usize`) -/

def downcastSatNOk (P : Program) (gN : FuncId) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs1Root P b (fun ty => isIntTy P ty 256 false) &&
    match b.blocks[0]?, b.blocks[1]?, b.blocks[5]?, b.blocks[6]?, b.blocks[9]?, b.blocks[10]?, b.blocks[3]? with
    | some blk0, some blk1, some blk5, some blk6, some blk9, some blk10, some blk3 =>
      blk0.params.isEmpty && blk1.params.isEmpty && blk5.params.isEmpty &&
      blk6.params.isEmpty && blk9.params.isEmpty &&
      match blk0.statements.toList, blk0.terminator,
            blk1.statements.toList, blk1.terminator,
            blk5.statements.toList, blk5.terminator,
            blk6.statements.toList, blk6.terminator,
            blk9.statements.toList, blk9.terminator,
            blk10.params.toList, blk10.statements.toList, blk10.terminator,
            blk3.params.toList, blk3.statements.toList, blk3.terminator with
      | [⟨_, .define v8 (.call _ gTo args0 eff0)⟩,
         ⟨_, .define v9 (.forward op8)⟩,
         ⟨_, .define v10 (.const cS1)⟩,
         ⟨_, .define v11 (.unary .not op10)⟩],
        .branch op11 ⟨1, a0t⟩ ⟨_, _⟩,
        [⟨_, .define v12 (.forward op9)⟩,
         ⟨_, .store ⟨.root 0, p1, _⟩ op12⟩,
         ⟨_, .define v13 (.const cS2)⟩],
        .branch op13 ⟨_, _⟩ ⟨5, a1e⟩,
        [⟨_, .define v22 (.const cU)⟩,
         ⟨_, .define v23 (.forward op22)⟩],
        .goto ⟨6, a5g⟩,
        [⟨_, .define v24 (.load ⟨.root 0, p6, _⟩ _)⟩,
         ⟨_, .define v25 (.forward op24)⟩,
         ⟨_, .define v26 (.const cMask)⟩,
         ⟨_, .define v27 (.binary (.comp .gt) op25 op26)⟩],
        .branch op27 ⟨_, _⟩ ⟨9, a6e⟩,
        [⟨_, .define v31 (.load ⟨.root 0, p9, _⟩ _)⟩,
         ⟨_, .define v32 (.forward op31)⟩,
         ⟨_, .define v33 (.call _ gFrom args9 eff9)⟩,
         ⟨_, .define v34 (.forward op33)⟩],
        .goto ⟨10, a9g⟩,
        [p10],
        [⟨_, .define v35 (.forward op10p)⟩],
        .goto ⟨3, a10g⟩,
        [p3],
        [],
        .return (some opRet) =>
        decide (v8 < b.values.size) && decide (v9 < b.values.size) &&
        decide (v10 < b.values.size) && decide (v11 < b.values.size) &&
        decide (v12 < b.values.size) && decide (v13 < b.values.size) &&
        decide (v22 < b.values.size) && decide (v23 < b.values.size) &&
        decide (v24 < b.values.size) && decide (v25 < b.values.size) &&
        decide (v26 < b.values.size) && decide (v27 < b.values.size) &&
        decide (v31 < b.values.size) && decide (v32 < b.values.size) &&
        decide (v33 < b.values.size) && decide (v34 < b.values.size) &&
        decide (v35 < b.values.size) && decide (p10 < b.values.size) &&
        decide (p3 < b.values.size) &&
        v9 != v10 && v9 != v11 && v25 != v26 &&
        eff0.isEmpty && eff9.isEmpty && p1.isEmpty && p6.isEmpty && p9.isEmpty &&
        a0t.isEmpty && a1e.isEmpty && a5g.isEmpty && a6e.isEmpty &&
        (match args0.toList, args9.toList, a9g.toList, a10g.toList with
          | [a0], [a9], [g9], [g10] =>
            a0.value == 0 && op8.value == v8 && sconstBoolIs P cS1 false &&
            op10.value == v10 && op11.value == v11 &&
            op9.value == v9 && op12.value == v12 && sconstBoolIs P cS2 false && op13.value == v13 &&
            sconstUnitIs cU && op22.value == v22 &&
            op24.value == v24 && op25.value == v25 &&
            sconstIntIs P cMask (2 ^ 256 - 1) && op26.value == v26 && op27.value == v27 &&
            (match b.values[v25]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
            op31.value == v31 && a9.value == v32 && op33.value == v33 && g9.value == v34 &&
            op10p.value == p10 && g10.value == v35 && opRet.value == p3 &&
            toWordU256NOk P gTo && fromWordUsizeNOk P gFrom
          | _, _, _, _ => false)
      | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false
    | _, _, _, _, _, _, _ => false

def downcastSatOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  downcastSatUOk U gU && downcastSatNOk P gN

theorem downcastSat_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {rest : List Frame}
    (hok : downcastSatOk P S.module gU gN = true) (hn : n < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    o = .ret [.int 256 n] st ∧
    ∃ s', CellsKeep s.cells.size s s' G G ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int n) s' w := by
  unfold downcastSatOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hu, hnOk⟩ := hok
  refine ⟨downcastSatU_sound hu hn hrun, ?_⟩
  unfold downcastSatNOk at hnOk
  cases hb : nBodyOf P gN with
  | none => simp [hb] at hnOk
  | some b =>
    rw [hb] at hnOk; simp only [Bool.and_eq_true] at hnOk
    obtain ⟨hin, hblks⟩ := hnOk
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblks; cases hblks
    | some blk0 =>
    rw [h0] at hblks
    cases h1 : b.blocks[1]? with
    | none => rw [h1] at hblks; cases hblks
    | some blk1 =>
    rw [h1] at hblks
    cases h5 : b.blocks[5]? with
    | none => rw [h5] at hblks; cases hblks
    | some blk5 =>
    rw [h5] at hblks
    cases h6 : b.blocks[6]? with
    | none => rw [h6] at hblks; cases hblks
    | some blk6 =>
    rw [h6] at hblks
    cases h9 : b.blocks[9]? with
    | none => rw [h9] at hblks; cases hblks
    | some blk9 =>
    rw [h9] at hblks
    cases h10 : b.blocks[10]? with
    | none => rw [h10] at hblks; cases hblks
    | some blk10 =>
    rw [h10] at hblks
    cases h3 : b.blocks[3]? with
    | none => rw [h3] at hblks; cases hblks
    | some blk3 =>
    rw [h3] at hblks
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
    obtain ⟨⟨⟨⟨⟨hp0, hp1⟩, hp5⟩, hp6⟩, hp9⟩, hst⟩ := hblks
    split at hst <;> try (simp at hst; done)
    next sid8 v8 sp8 gTo args0 eff0 sid9 v9 op8 sid10 v10 cS1 sid11 v11 op10 op11 a0t _ _
         sid12 v12 op9 sid12s p1 ty12 op12 sid13 v13 cS2 op13 _ _ a1e
         sid22 v22 cU sid23 v23 op22 a5g
         sid24 v24 p6 ty24 m24 sid25 v25 op24 sid26 v26 cMask sid27 v27 op25 op26 op27 _ _ a6e
         sid31 v31 p9 ty31 m31 sid32 v32 op31 sid33 v33 sp33 gFrom args9 eff9 sid34 v34 op33 a9g
         p10 sid35 v35 op10p a10g p3 opRet
         hs0 ht0 hs1 ht1 hs5 ht5 hs6 ht6 hs9 ht9 hpar10 hs10 ht10 hpar3 hs3 ht3 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff, bne_iff_ne] at hst
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv8, hv9⟩, hv10⟩, hv11⟩, hv12⟩, hv13⟩, hv22⟩, hv23⟩, hv24⟩, hv25⟩, hv26⟩, hv27⟩,
        hv31⟩, hv32⟩, hv33⟩, hv34⟩, hv35⟩, hp10lt⟩, hp3lt⟩, hv9n10⟩, hv9n11⟩, hv25n26⟩,
        heff0⟩, heff9⟩, hp1e⟩, hp6e⟩, hp9e⟩, ha0t⟩, ha1e⟩, ha5g⟩, ha6e⟩, hrest⟩ := hst
      split at hrest; swap; · cases hrest
      rename_i a0 a9 g9 g10 ha0 ha9 hg9 hg10
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0v, hop8⟩, hcS1⟩, hop10⟩, hop11⟩,
        hop9⟩, hop12⟩, hcS2⟩, hop13⟩, hcU⟩, hop22⟩, hop24⟩, hop25⟩,
        hcMask⟩, hop26⟩, hop27⟩, hty25⟩, hop31⟩, ha9v⟩, hop33⟩, hg9v⟩,
        hop10p⟩, hg10v⟩, hopRet⟩, htoOk⟩, hfromOk⟩ := hrest
      obtain ⟨rt, hrt, _, hent⟩ := enterSimple1Root_1 (host := specHost regionLen creations) (I := I)
        (s := s) (w := w) (v0 := .int n) hb hin
      have hnf : NoFlags b := by
        unfold simpleInputs1Root at hin; simp only [Bool.and_eq_true] at hin
        exact simpleNoFlags_noFlags hin.1.1.2
      have hv0lt : 0 < b.values.size := by
        unfold simpleInputs1Root at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1.2
      have hfr0_blk : b.entry = 0 := by
        unfold simpleInputs1Root at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1
      have hrtKind : ∃ name, rt.kind = .localSlot name := by
        unfold simpleInputs1Root at hin
        simp only [Bool.and_eq_true] at hin
        have hri := hin.2; rw [hrt] at hri
        cases hiL : b.inputs.toList with
        | nil => simp [hiL] at hri
        | cons i0' ir =>
          cases ir with
          | cons _ _ => simp [hiL] at hri
          | nil =>
            rw [hiL] at hri; dsimp only at hri; simp only [Bool.and_eq_true] at hri
            cases hrtk : rt.kind <;> simp [hrtk] at hri
            exact ⟨_, rfl⟩
      have hrtLocal : allocRoot #[] rt = true := by
        obtain ⟨name, hname⟩ := hrtKind; simp [allocRoot, hname]
      have hrt0 : b.roots[0]? = some rt := by rw [← Array.getElem?_toList, hrt]; rfl
      have hrootKeep : ∀ (fr : Frame) (u : ValueId) (val : Value),
          fr.body = b → fr.roots[0]? = some (some (.cell s.cells.size [])) →
          (fr.setVal u val).roots[0]? = some (some (.cell s.cells.size [])) := by
        intro fr u val hbd hr0
        obtain ⟨name, hname⟩ := hrtKind
        have hz : (fr.roots.zip fr.body.roots)[0]? = some (some (.cell s.cells.size []), rt) := Array.getElem?_zip_eq_some.mpr ⟨hr0, hbd ▸ hrt0⟩
        simp [Frame.setVal, Array.getElem?_map, hz, hname]
      let s1 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt.ty }
      let s2 : InterpState := { s1 with cells := s1.cells.set! s.cells.size (some (.int n)) }
      have hkeep : CellsKeep s.cells.size s s2 G G :=
        cellsKeep_trans (cellsKeep_push s (Nat.le_refl _) G none rt.ty) (cellsKeep_set_ge (Nat.le_refl _)) rfl
      refine ⟨s2, hkeep, ?_⟩
      let fr0 : Frame := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
      have hbrEq : b.roots = #[rt] := by have := congrArg Array.mk hrt; simpa using this
      have hfr0_root0 : fr0.roots[0]? = some (some (.cell s.cells.size [])) :=
        hrootKeep (frame0 gN b #[] s.cells.size) 0 (.int n) rfl (by obtain ⟨name, hname⟩ := hrtKind; simp [frame0, rootsFrom, rootRefAt, hbrEq, hname])
      have htoSome : (nBodyOf P gTo).isSome = true := by
        unfold toWordU256NOk at htoOk; cases h : nBodyOf P gTo <;> simp [h] at htoOk ⊢
      have hfromSome : (nBodyOf P gFrom).isSome = true := by
        unfold fromWordUsizeNOk at hfromOk; cases h : nBodyOf P gFrom <;> simp [h] at hfromOk ⊢
      have ha0Eq : args0 = #[a0] := by have := congrArg Array.mk ha0; simpa using this
      have ha9Eq : args9 = #[a9] := by have := congrArg Array.mk ha9; simpa using this
      -- bb0
      have h0_0 : blk0.statements[0]? = some ⟨sid8, .define v8 (.call sp8 gTo args0 #[])⟩ := by
        rw [← heff0]; simp [← Array.getElem?_toList, hs0]
      have h0_1 : blk0.statements[1]? = some ⟨sid9, .define v9 (.forward op8)⟩ := by simp [← Array.getElem?_toList, hs0]
      have h0_2 : blk0.statements[2]? = some ⟨sid10, .define v10 (.const cS1)⟩ := by simp [← Array.getElem?_toList, hs0]
      have h0_3 : blk0.statements[3]? = some ⟨sid11, .define v11 (.unary .not op10)⟩ := by simp [← Array.getElem?_toList, hs0]
      have h0_sz : blk0.statements.size = 4 := by have := congrArg List.length hs0; simpa using this
      let fr0_1 := (fr0.setVal v8 (.int n)).succ
      let fr0_2 := (fr0_1.setVal v9 (.int n)).succ
      let fr0_3 := (fr0_2.setVal v10 (.bool false)).succ
      let fr0_4 := (fr0_3.setVal v11 (.bool true)).succ
      let fr1 : Frame := fr0_4.goto 1
      have hbb0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr1 :: rest⟩ s1 w := by
        have hstep0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr0_1 :: rest⟩ s1 w :=
          steps_call_body_define (blk := blk0) (sid := sid8) (site := sp8) (callee := gTo) (args := args0)
            ⟨hnf, by simp [fr0, frame0, Frame.setVal, hfr0_blk, h0], by simp [fr0, frame0, Frame.setVal, h0_0], rfl⟩
            (by rw [ha0Eq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha0v, fr0, Frame.setVal, frame0, hv0lt])
            htoSome (by simp [fr0, Frame.setVal, frame0, hv8]) rfl (toWordU256N_sound htoOk)
        have hstep1 : StepTo P (specHost regionLen creations) I ⟨fr0_1 :: rest⟩ s1 w ⟨fr0_2 :: rest⟩ s1 w := step_define_forward (blk := blk0) (sid := sid9) (op := op8)
          ⟨hnf, by simp [fr0_1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0], by simp [fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h0_1], rfl⟩
          (by rw [hop8]; simp [fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv8]) (by simp [fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv9])
        have hstep2 : StepTo P (specHost regionLen creations) I ⟨fr0_2 :: rest⟩ s1 w ⟨fr0_3 :: rest⟩ s1 w := step_define_const (blk := blk0) (sid := sid10)
          ⟨hnf, by simp [fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0], by simp [fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h0_2], rfl⟩
          (evalExpr_sconstBool hcS1) (by simp [fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv10])
        have hty10 : ∃ t, b.values[op10.value]?.map (·.ty) = some t := by
          rw [hop10]; simp [Array.getElem?_eq_getElem hv10]
        obtain ⟨t10, ht10⟩ := hty10
        have hstep3 := step_define_unary_not (P := P) (host := specHost regionLen creations) (I := I) (fr := fr0_3) (blk := blk0) (sid := sid11) (v := v11) (op := op10) (c := false) (ty := t10) (rest := rest) (s := s1) (w := w)
          ⟨hnf, by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0], by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h0_3], rfl⟩
          (by rw [hop10]; simp [fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv10]) ht10 (by simp [fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv11])
        have hstepT := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I) (fr := fr0_4) (rest := rest) (s := s1) (w := w)
          (bVal := true) (blk := blk0) (blkT := blk1) hnf
          (by simp [fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0])
          (by simp [fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h0_sz]) rfl
          ht0
          (by rw [hop11]; simp [fr0_4, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv11])
          (by simp [ha0t]) (by simp [fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, h1]) hp1
        exact hstep0.trans (.step hstep1 (.step hstep2 (.step hstep3 (.single hstepT))))
      -- bb1
      have h1_0 : blk1.statements[0]? = some ⟨sid12, .define v12 (.forward op9)⟩ := by simp [← Array.getElem?_toList, hs1]
      have h1_1 : blk1.statements[1]? = some ⟨sid12s, .store ⟨.root 0, #[], ty12⟩ op12⟩ := by rw [← hp1e]; simp [← Array.getElem?_toList, hs1]
      have h1_2 : blk1.statements[2]? = some ⟨sid13, .define v13 (.const cS2)⟩ := by simp [← Array.getElem?_toList, hs1]
      have h1_sz : blk1.statements.size = 3 := by have := congrArg List.length hs1; simpa using this
      let fr1_1 := (fr1.setVal v12 (.int n)).succ
      let fr1_2 := fr1_1.succ
      let fr1_3 := (fr1_2.setVal v13 (.bool false)).succ
      let fr5 : Frame := fr1_3.goto 5
      have hbb1 : Steps P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s1 w ⟨fr5 :: rest⟩ s2 w := by
        have hv9_1 : fr1.env[op9.value]? = some (some (.int n)) := by
          rw [hop9]
          simp [fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv9,
            Ne.symm hv9n10, Ne.symm hv9n11]
        have hs1_0 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s1 w ⟨fr1_1 :: rest⟩ s1 w := step_define_forward (blk := blk1) (sid := sid12) (op := op9)
          ⟨hnf, by simp [fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h1], by simp [fr1, h1_0], rfl⟩
          hv9_1 (by simp [fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv12])
        have hs1_1 : Steps P (specHost regionLen creations) I ⟨fr1_1 :: rest⟩ s1 w ⟨fr1_2 :: rest⟩ s2 w :=
          steps_store_root0 (blk := blk1) (sid := sid12s) (ty := ty12) (op := op12) (rinfo := rt) (c := s.cells.size) (old := none)
            ⟨hnf, by simp [fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h1],
              by simp [fr1_1, fr1, Frame.setVal, Frame.succ, h1_1], rfl⟩
            (by simp [fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, hrt0])
            (by simp only [fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, succ_roots]
                apply hrootKeep _ _ _ (by simp [fr0, frame0, Frame.setVal, Frame.succ])
                simp only [Fe.Sem.Frame.goto_roots, succ_roots]
                apply hrootKeep _ _ _ (by simp [fr0, frame0, Frame.setVal, Frame.succ])
                simp only [succ_roots]
                apply hrootKeep _ _ _ (by simp [fr0, frame0, Frame.setVal, Frame.succ])
                simp only [succ_roots]
                apply hrootKeep _ _ _ (by simp [fr0, frame0, Frame.setVal, Frame.succ])
                simp only [succ_roots]
                exact hrootKeep _ _ _ (by simp [fr0, frame0, Frame.setVal]) hfr0_root0)
            (by rw [hop12]; simp [fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv12])
            (by simp [s1])
        have hs1_2 : StepTo P (specHost regionLen creations) I ⟨fr1_2 :: rest⟩ s2 w ⟨fr1_3 :: rest⟩ s2 w := step_define_const (blk := blk1) (sid := sid13)
          ⟨hnf, by simp [fr1_2, fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h1],
            by simp [fr1_2, fr1_1, fr1, Frame.setVal, Frame.succ, h1_2], rfl⟩
          (evalExpr_sconstBool hcS2) (by simp [fr1_2, fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv13])
        have hs1_T := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I) (fr := fr1_3) (rest := rest) (s := s2) (w := w)
          (bVal := false) (blk := blk1) (blkT := blk5) hnf
          (by simp [fr1_3, fr1_2, fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h1])
          (by simp [fr1_3, fr1_2, fr1_1, fr1, Frame.setVal, Frame.succ, h1_sz]) rfl
          ht1
          (by rw [hop13]; simp [fr1_3, fr1_2, fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv13])
          (by simp [ha1e]) (by simp [fr1_3, fr1_2, fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, h5]) hp5
        exact .step hs1_0 (hs1_1.trans (.step hs1_2 (.single hs1_T)))
      -- bb5
      have h5_0 : blk5.statements[0]? = some ⟨sid22, .define v22 (.const cU)⟩ := by simp [← Array.getElem?_toList, hs5]
      have h5_1 : blk5.statements[1]? = some ⟨sid23, .define v23 (.forward op22)⟩ := by simp [← Array.getElem?_toList, hs5]
      have h5_sz : blk5.statements.size = 2 := by have := congrArg List.length hs5; simpa using this
      let fr5_1 := (fr5.setVal v22 unitValue).succ
      let fr5_2 := (fr5_1.setVal v23 unitValue).succ
      let fr6 : Frame := fr5_2.goto 6
      have hbb5 : Steps P (specHost regionLen creations) I ⟨fr5 :: rest⟩ s2 w ⟨fr6 :: rest⟩ s2 w := by
        have hs5_0 : StepTo P (specHost regionLen creations) I ⟨fr5 :: rest⟩ s2 w ⟨fr5_1 :: rest⟩ s2 w := step_define_const (blk := blk5) (sid := sid22)
          ⟨hnf, by simp [fr5, fr1_3, fr1_2, fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h5], by simp [fr5, h5_0], rfl⟩
          (evalExpr_sconstUnit hcU) (by simp [fr5, fr1_3, fr1_2, fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv22])
        have hs5_1 : StepTo P (specHost regionLen creations) I ⟨fr5_1 :: rest⟩ s2 w ⟨fr5_2 :: rest⟩ s2 w := step_define_forward (blk := blk5) (sid := sid23) (op := op22)
          ⟨hnf, by simp [fr5_1, fr5, fr1_3, fr1_2, fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h5],
            by simp [fr5_1, fr5, Frame.setVal, Frame.succ, h5_1], rfl⟩
          (by rw [hop22]; simp [fr5_1, fr5, fr1_3, fr1_2, fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv22])
          (by simp [fr5_1, fr5, fr1_3, fr1_2, fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv23])
        have hs5_T := step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I) (fr := fr5_2) (rest := rest) (s := s2) (w := w)
          (blk := blk5) (blkT := blk6) hnf
          (by simp [fr5_2, fr5_1, fr5, fr1_3, fr1_2, fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h5])
          (by simp [fr5_2, fr5_1, fr5, Frame.setVal, Frame.succ, h5_sz]) rfl
          (by rw [ha5g] at ht5; exact ht5) h6 hp6
        exact .step hs5_0 (.step hs5_1 (.single hs5_T))
      -- bb6
      have hs2_c : s2.cells[s.cells.size]? = some (some (.int n)) := by
        simp [s2, s1]
      have h6_0 : blk6.statements[0]? = some ⟨sid24, .define v24 (.load ⟨.root 0, #[], ty24⟩ m24)⟩ := by rw [← hp6e]; simp [← Array.getElem?_toList, hs6]
      have h6_1 : blk6.statements[1]? = some ⟨sid25, .define v25 (.forward op24)⟩ := by simp [← Array.getElem?_toList, hs6]
      have h6_2 : blk6.statements[2]? = some ⟨sid26, .define v26 (.const cMask)⟩ := by simp [← Array.getElem?_toList, hs6]
      have h6_3 : blk6.statements[3]? = some ⟨sid27, .define v27 (.binary (.comp .gt) op25 op26)⟩ := by simp [← Array.getElem?_toList, hs6]
      have h6_sz : blk6.statements.size = 4 := by have := congrArg List.length hs6; simpa using this
      have hfr1_b : fr1.body = b := by simp [fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0]
      have hfr1_sz : fr1.env.size = b.values.size := by simp [fr1, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0]
      have hfr5_b : fr5.body = b := by simp [fr5, fr1_3, fr1_2, fr1_1, hfr1_b]
      have hfr5_sz : fr5.env.size = b.values.size := by simp [fr5, fr1_3, fr1_2, fr1_1, hfr1_sz]
      have hfr6_b : fr6.body = b := by simp [fr6, fr5_2, fr5_1, hfr5_b]
      have hfr6_blk : fr6.block = 6 := rfl
      have hfr6_st : fr6.stmt = 0 := rfl
      have hfr6_sz : fr6.env.size = b.values.size := by simp [fr6, fr5_2, fr5_1, hfr5_sz]
      have hfr6_r : fr6.roots[0]? = some (some (.cell s.cells.size [])) := by
        have h1_r : fr1_1.roots[0]? = some (some (.cell s.cells.size [])) := by
          simp only [fr1_1, fr1, fr0_4, fr0_3, fr0_2, fr0_1, succ_roots]
          apply hrootKeep _ _ _ (by simp [fr0, frame0])
          simp only [Fe.Sem.Frame.goto_roots, succ_roots]
          apply hrootKeep _ _ _ (by simp [fr0, frame0])
          simp only [succ_roots]
          apply hrootKeep _ _ _ (by simp [fr0, frame0])
          simp only [succ_roots]
          apply hrootKeep _ _ _ (by simp [fr0, frame0])
          simp only [succ_roots]
          exact hrootKeep _ _ _ (by simp [fr0, frame0]) hfr0_root0
        have h5_r : fr5.roots[0]? = some (some (.cell s.cells.size [])) := by
          simp only [fr5, fr1_3, fr1_2, succ_roots, Fe.Sem.Frame.goto_roots]
          exact hrootKeep _ _ _ (by simp [fr1_1, hfr1_b]) (by simp only [succ_roots]; exact h1_r)
        simp only [fr6, fr5_2, fr5_1, succ_roots, Fe.Sem.Frame.goto_roots]
        apply hrootKeep _ _ _ (by simp [hfr5_b])
        simp only [succ_roots]
        exact hrootKeep _ _ _ hfr5_b h5_r
      let fr6_1 := (fr6.setVal v24 (.int n)).succ
      let fr6_2 := (fr6_1.setVal v25 (.int n)).succ
      obtain ⟨mask, hmask⟩ : ∃ m : Nat, m = 2 ^ 256 - 1 := ⟨_, rfl⟩
      let fr6_3 := (fr6_2.setVal v26 (.int mask)).succ
      have hgtF : decide ((n : Int) > (mask : Int)) = false := by
        simp only [decide_eq_false_iff_not]; rw [hmask]; omega
      let fr6_4 := (fr6_3.setVal v27 (.bool false)).succ
      let fr9 : Frame := fr6_4.goto 9
      have hfr9_body : fr9.body = b := by simp [fr9, fr6_4, fr6_3, fr6_2, fr6_1, hfr6_b]
      have hfr9_blk : fr9.block = 9 := rfl
      have hfr9_st : fr9.stmt = 0 := rfl
      have hfr9_sz : fr9.env.size = b.values.size := by simp [fr9, fr6_4, fr6_3, fr6_2, fr6_1, hfr6_sz]
      have hfr9_r : fr9.roots[0]? = some (some (.cell s.cells.size [])) := by
        simp only [fr9, fr6_4, fr6_3, fr6_2, fr6_1, succ_roots, Fe.Sem.Frame.goto_roots]
        apply hrootKeep _ _ _ (by simp [hfr6_b])
        simp only [succ_roots]
        apply hrootKeep _ _ _ (by simp [hfr6_b])
        simp only [succ_roots]
        apply hrootKeep _ _ _ (by simp [hfr6_b])
        simp only [succ_roots]
        exact hrootKeep _ _ _ hfr6_b hfr6_r
      have hbb6 : Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ s2 w ⟨fr9 :: rest⟩ s2 w := by
        have hs6_0 : Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ s2 w ⟨fr6_1 :: rest⟩ s2 w := steps_load_root0 (blk := blk6) (sid := sid24) (ty := ty24) (m := m24) (rinfo := rt) (c := s.cells.size)
          ⟨hnf, by simp [hfr6_b, hfr6_blk, h6], by simp [hfr6_st, h6_0], rfl⟩
          (by simp [hfr6_b, hrt0]) hfr6_r hs2_c (by simp [hfr6_sz, hv24])
        have hs6_1 : StepTo P (specHost regionLen creations) I ⟨fr6_1 :: rest⟩ s2 w ⟨fr6_2 :: rest⟩ s2 w := step_define_forward (blk := blk6) (sid := sid25) (op := op24)
          ⟨hnf, by simp [fr6_1, hfr6_b, hfr6_blk, h6], by simp [fr6_1, hfr6_st, h6_1], rfl⟩
          (by rw [hop24]; simp only [fr6_1, Frame.succ_env, Frame.setVal, Array.getElem?_setIfInBounds, ↓reduceIte, hfr6_sz, hv24])
          (by simp [fr6_1, hfr6_sz, hv25])
        have hs6_2 : StepTo P (specHost regionLen creations) I ⟨fr6_2 :: rest⟩ s2 w ⟨fr6_3 :: rest⟩ s2 w := step_define_const (blk := blk6) (sid := sid26) (c := cMask)
          ⟨hnf, by simp [fr6_2, fr6_1, hfr6_b, hfr6_blk, h6], by simp [fr6_2, fr6_1, hfr6_st, h6_2], rfl⟩
          (by rw [hmask]; exact evalExpr_sconstInt (by decide) hcMask)
          (by simp [fr6_2, fr6_1, hfr6_sz, hv26])
        cases hv25i : b.values[v25]? with
        | none => simp [hv25i] at hty25
        | some vi25 =>
          rw [hv25i] at hty25
          have hfr6_1_sz : fr6_1.env.size = b.values.size := by simp [fr6_1, hfr6_sz]
          have hfr6_2_sz : fr6_2.env.size = b.values.size := by simp [fr6_2, hfr6_1_sz]
          have hfr6_3_sz : fr6_3.env.size = b.values.size := by simp [fr6_3, hfr6_2_sz]
          have hs6_3_raw := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I) (fr := fr6_3) (blk := blk6) (sid := sid27) (v := v27) (cop := .gt) (lhs := op25) (rhs := op26) (a := n) (b := mask) (rest := rest) (s := s2) (w := w)
            (ty := vi25.ty) (bits := 256) (sg := false)
            ⟨hnf, by simp [fr6_3, fr6_2, fr6_1, hfr6_b, hfr6_blk, h6], by simp [fr6_3, fr6_2, fr6_1, hfr6_st, h6_3], rfl⟩
            (by rw [hop25]; simp only [fr6_3, fr6_2, Frame.succ_env, Frame.setVal, Array.getElem?_setIfInBounds,
              Ne.symm hv25n26, beq_iff_eq, ↓reduceIte, hfr6_1_sz, hv25])
            (by rw [hop26]; simp only [fr6_3, Frame.succ_env, Frame.setVal, Array.getElem?_setIfInBounds,
              ↓reduceIte, hfr6_2_sz, hv26])
            (by rw [hop25]; simp [fr6_3, fr6_2, fr6_1, hfr6_b, hv25i])
            hty25 (by rw [hfr6_3_sz]; exact hv27)
          dsimp only at hs6_3_raw; rw [hgtF] at hs6_3_raw
          have hs6_3 : StepTo P (specHost regionLen creations) I ⟨fr6_3 :: rest⟩ s2 w ⟨fr6_4 :: rest⟩ s2 w := hs6_3_raw
          have hs6_T_raw := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I) (fr := fr6_4) (rest := rest) (s := s2) (w := w)
            (bVal := false) (blk := blk6) (blkT := blk9) hnf
            (by simp [fr6_4, fr6_3, fr6_2, fr6_1, hfr6_b, hfr6_blk, h6])
            (by simp [fr6_4, fr6_3, fr6_2, fr6_1, hfr6_st, h6_sz]) rfl ht6
            (by rw [hop27]; simp only [fr6_4, Frame.succ_env, Frame.setVal, Array.getElem?_setIfInBounds,
              ↓reduceIte, hfr6_3_sz, hv27])
            (by simp [ha6e]) (by simp [fr6_4, fr6_3, fr6_2, fr6_1, hfr6_b, h9]) hp9
          have hs6_T : StepTo P (specHost regionLen creations) I ⟨fr6_4 :: rest⟩ s2 w ⟨fr9 :: rest⟩ s2 w := hs6_T_raw
          exact hs6_0.trans (.step hs6_1 (.step hs6_2 (.step hs6_3 (.single hs6_T))))
      -- bb9 -> bb10 -> bb3 -> return
      have h9_0 : blk9.statements[0]? = some ⟨sid31, .define v31 (.load ⟨.root 0, #[], ty31⟩ m31)⟩ := by rw [← hp9e]; simp [← Array.getElem?_toList, hs9]
      have h9_1 : blk9.statements[1]? = some ⟨sid32, .define v32 (.forward op31)⟩ := by simp [← Array.getElem?_toList, hs9]
      have h9_2 : blk9.statements[2]? = some ⟨sid33, .define v33 (.call sp33 gFrom args9 #[])⟩ := by rw [← heff9]; simp [← Array.getElem?_toList, hs9]
      have h9_3 : blk9.statements[3]? = some ⟨sid34, .define v34 (.forward op33)⟩ := by simp [← Array.getElem?_toList, hs9]
      have h9_sz : blk9.statements.size = 4 := by have := congrArg List.length hs9; simpa using this
      let fr9_1 := (fr9.setVal v31 (.int n)).succ
      let fr9_2 := (fr9_1.setVal v32 (.int n)).succ
      let fr9_3 := (fr9_2.setVal v33 (.int n)).succ
      let fr9_4 := (fr9_3.setVal v34 (.int n)).succ
      let fr10 : Frame := (fr9_4.setVal p10 (.int n)).goto 10
      let fr10_1 := (fr10.setVal v35 (.int n)).succ
      let fr3 : Frame := (fr10_1.setVal p3 (.int n)).goto 3
      have hbb9_3 : Steps P (specHost regionLen creations) I ⟨fr9 :: rest⟩ s2 w ⟨fr3 :: rest⟩ s2 w := by
        have hs9_0 : Steps P (specHost regionLen creations) I ⟨fr9 :: rest⟩ s2 w ⟨fr9_1 :: rest⟩ s2 w := steps_load_root0 (blk := blk9) (sid := sid31) (ty := ty31) (m := m31) (rinfo := rt) (c := s.cells.size)
          ⟨hnf, by simp [hfr9_body, hfr9_blk, h9], by simp [hfr9_st, h9_0], rfl⟩
          (by simp [hfr9_body, hrt0]) hfr9_r
          hs2_c (by simp [hfr9_sz, hv31])
        have hs9_1 : StepTo P (specHost regionLen creations) I ⟨fr9_1 :: rest⟩ s2 w ⟨fr9_2 :: rest⟩ s2 w := step_define_forward (blk := blk9) (sid := sid32) (op := op31)
          ⟨hnf, by simp [fr9_1, hfr9_body, hfr9_blk, hfr9_st, Frame.setVal, h9],
            by simp [fr9_1, hfr9_st, h9_1], rfl⟩
          (by rw [hop31]; simp [fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hv31])
          (by simp [fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hv32])
        have hs9_2 : Steps P (specHost regionLen creations) I ⟨fr9_2 :: rest⟩ s2 w ⟨fr9_3 :: rest⟩ s2 w :=
          steps_call_body_define (blk := blk9) (sid := sid33) (site := sp33) (callee := gFrom) (args := args9) ⟨hnf, by simp [fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, Frame.setVal, h9],
            by simp [fr9_2, fr9_1, hfr9_st, h9_2], rfl⟩
            (by rw [ha9Eq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha9v, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hv32])
            hfromSome (by simp [fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hv33])
            rfl (fromWordUsizeN_sound hfromOk hn)
        have hs9_3 : StepTo P (specHost regionLen creations) I ⟨fr9_3 :: rest⟩ s2 w ⟨fr9_4 :: rest⟩ s2 w := step_define_forward (blk := blk9) (sid := sid34) (op := op33)
          ⟨hnf, by simp [fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, Frame.setVal, h9],
            by simp [fr9_3, fr9_2, fr9_1, hfr9_st, h9_3], rfl⟩
          (by rw [hop33]; simp [fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hv33])
          (by simp [fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hv34])
        have ha9gEq : a9g = #[g9] := by have := congrArg Array.mk hg9; simpa using this
        have hp10Eq : blk10.params = #[p10] := by have := congrArg Array.mk hpar10; simpa using this
        have hs9_T := step_term_goto1 (P := P) (host := specHost regionLen creations) (I := I) (fr := fr9_4) (rest := rest) (s := s2) (w := w)
          (blk := blk9) (blkT := blk10) (val := .int n) hnf
          (by simp [fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, Frame.setVal, h9])
          (by simp [fr9_4, fr9_3, fr9_2, fr9_1, hfr9_st, h9_sz]) rfl
          (by rw [ha9gEq] at ht9; exact ht9) (by simp [fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, h10]) hp10Eq
          (by rw [hg9v]; simp [fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hv34])
          (by simp [fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hp10lt])
        have h10_0 : blk10.statements[0]? = some ⟨sid35, .define v35 (.forward op10p)⟩ := by simp [← Array.getElem?_toList, hs10]
        have h10_sz : blk10.statements.size = 1 := by have := congrArg List.length hs10; simpa using this
        have hs10_0 : StepTo P (specHost regionLen creations) I ⟨fr10 :: rest⟩ s2 w ⟨fr10_1 :: rest⟩ s2 w := step_define_forward (blk := blk10) (sid := sid35) (op := op10p)
          ⟨hnf, by simp [fr10, fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, Frame.setVal, h10],
            by simp [fr10, h10_0], rfl⟩
          (by rw [hop10p]; simp [fr10, fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hp10lt])
          (by simp [fr10, fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hv35])
        have ha10gEq : a10g = #[g10] := by have := congrArg Array.mk hg10; simpa using this
        have hp3Eq : blk3.params = #[p3] := by have := congrArg Array.mk hpar3; simpa using this
        have hs10_T := step_term_goto1 (P := P) (host := specHost regionLen creations) (I := I) (fr := fr10_1) (rest := rest) (s := s2) (w := w)
          (blk := blk10) (blkT := blk3) (val := .int n) hnf
          (by simp [fr10_1, fr10, fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, Frame.setVal, h10])
          (by simp [fr10_1, fr10, Frame.setVal, Frame.succ, h10_sz]) rfl
          (by rw [ha10gEq] at ht10; exact ht10) (by simp [fr10_1, fr10, fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, h3]) hp3Eq
          (by rw [hg10v]; simp [fr10_1, fr10, fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hv35])
          (by simp [fr10_1, fr10, fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hp3lt])
        exact hs9_0.trans (.step hs9_1 (hs9_2.trans (.step hs9_3 (.step hs9_T (.step hs10_0 (.single hs10_T))))))
      have h3_sz : blk3.statements.size = 0 := by have := congrArg List.length hs3; simpa using this
      have hfr9_ss : fr9.sessions = #[] := rfl
      have hfr9_br : fr9.borrows = #[] := rfl
      refine ⟨fr0, s1, w, fr3, hent, hbb0.trans (hbb1.trans (hbb5.trans (hbb6.trans hbb9_3))),
        rfl, rfl,
        rfl,
        fun s => by rw [applyFlags_eq (fr := fr3) (by simp [fr3, fr10_1, fr10, fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hnf])]; rfl,
        blk3, some opRet,
        by simp [fr3, fr10_1, fr10, fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, Frame.setVal, h3],
        by simp [fr3, h3_sz], ht3, ?_⟩
      simp only [RetVal]; rw [hopRet]
      simp [fr3, fr10_1, fr10, fr9_4, fr9_3, fr9_2, fr9_1, hfr9_body, hfr9_blk, hfr9_st, hfr9_sz, Frame.setVal, hp3lt]

/-! #### 5. `alloc_bytes`, `new_uninit`, `MemBuffer::ptr` -/

def allocBytesUOk (U : HModule) (gU : String) : Bool :=
  match U.func? gU with
  | none => false
  | some f =>
    match f.params, f.blocks.head? with
    | [(p0, .int 256)], some b0 =>
      match b0.phis, b0.body, b0.term with
      | [], [], .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          match b1.phis, b1.body, b1.term with
          | [], [⟨[(v3, .int 1)], .base (.cmp .gt (.var a) (.imm 256 c))⟩], .base (.br (.var vc) _ id3) =>
            if a == p0 && c == 2 ^ 64 - 1 && vc == v3 && v3 != p0 then
              match f.block? id3 with
              | some b3 =>
                match b3.phis, b3.body, b3.term with
                | [], [], .base (.jump id4) =>
                  match f.block? id4 with
                  | some b4 =>
                    match b4.phis, b4.body, b4.term with
                    | [],
                      [⟨[(v7, .ptr _)], .base (.malloc (.var a4))⟩,
                       ⟨[(v8, .int 256)], .base (.cast .ptrToInt (.var p4) (.int 256))⟩],
                      .base (.ret [.var r4]) =>
                      a4 == p0 && p4 == v7 && r4 == v8
                    | _, _, _ => false
                  | none => false
                | _, _, _ => false
              | none => false
            else false
          | _, _, _ => false
        | none => false
      | _, _, _ => false
    | _, _ => false

def allocBytesNOk (P : Program) (gN : FuncId) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 1 none &&
    match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
    | some blk0, some blk2, some blk3 =>
      blk0.params.isEmpty && blk2.params.isEmpty && blk3.params.isEmpty &&
      match blk0.statements.toList, blk0.terminator,
            blk2.statements.toList, blk2.terminator,
            blk3.statements.toList, blk3.terminator with
      | [⟨_, .define v1 (.forward op0)⟩,
         ⟨_, .define v2 (.const cMax)⟩,
         ⟨_, .define v3 (.binary (.comp .gt) op1 op2)⟩],
        .branch op3 ⟨_, _⟩ ⟨2, a0e⟩,
        [⟨_, .define v6 (.const cU)⟩,
         ⟨_, .define v7 (.forward op6)⟩],
        .goto ⟨3, a2g⟩,
        [⟨_, .define v8 (.call _ gMalloc args3 eff3)⟩],
        .return (some opRet) =>
        decide (v1 < b.values.size) && decide (v2 < b.values.size) &&
        decide (v3 < b.values.size) && decide (v6 < b.values.size) &&
        decide (v7 < b.values.size) && decide (v8 < b.values.size) &&
        v1 != v2 && v1 != 0 && v2 != 0 && v3 != 0 && v6 != 0 && v7 != 0 &&
        a0e.isEmpty && a2g.isEmpty && eff3.isEmpty &&
        (match args3.toList with
          | [a3] =>
            op0.value == 0 && sconstIntIs P cMax (2 ^ 64 - 1) &&
            op1.value == v1 && op2.value == v2 && op3.value == v3 &&
            (match b.values[v1]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
            sconstUnitIs cU && op6.value == v6 && a3.value == 0 && opRet.value == v8 &&
            (match P.funcs[gMalloc]? with
              | some fn =>
                match fn.kind with
                | .intrinsic (.builtin .Malloc) ps res _ =>
                  match ps.toList with
                  | [pt0] => P.types[pt0]?.isSome && isIntTy P (unwrapViewTy P pt0) 256 false && isPtrTy P res
                  | _ => false
                | _ => false
              | none => false)
          | _ => false)
      | _, _, _, _, _, _ => false
    | _, _, _ => false

def allocBytesOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  allocBytesUOk U gU && allocBytesNOk P gN

theorem allocBytes_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {rest : List Frame}
    (hok : allocBytesOk P S.module gU gN = true)
    (hrel : StRel G s w st)
    (hn : n < 2 ^ 64)
    (hbud : st.heapReq + align32 n < heapBudget)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    ∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry),
      G ≤ G' ∧
      G' = { G with heap := e :: G.heap, spent := G.spent + align32 n } ∧
      (∀ b < st.blocks.size, st'.blocks[b]? = st.blocks[b]?) ∧
      e.addr = w.memory.size ∧ e.len = n ∧ e.block = st.blocks.size ∧
      st'.heapReq = st.heapReq + align32 n ∧
      o = .ret [.ptr st.blocks.size 0] st' ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.ptr e.addr) s w' ∧
      StRel G' s w' st' := by
  unfold allocBytesOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hu, hnOk⟩ := hok
  have hU : ∃ addr fresh, fresh.length = n ∧
      o = .ret [.ptr st.blocks.size 0] { st.alloc .malloc n addr fresh with heapReq := st.heapReq + align32 n } := by
    unfold allocBytesUOk at hu
    cases hf : S.module.func? gU with
    | none => rw [hf] at hu; cases hu
    | some f =>
    rw [hf] at hu; dsimp only at hu
    split at hu; swap; · cases hu
    rename_i p0 b0 hps hb0
    split at hu; swap; · cases hu
    rename_i id1 hph0 hbd0 ht0
    split at hu; swap; · cases hu
    rename_i b1 hb1
    split at hu; swap; · cases hu
    rename_i v3 a c vc _ id3 hph1 hbd1 ht1
    split at hu; swap; · cases hu
    rename_i hc1
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc1
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hv3ne⟩ := hc1
    split at hu; swap; · cases hu
    rename_i b3 hb3
    split at hu; swap; · cases hu
    rename_i id4 hph3 hbd3 ht3
    split at hu; swap; · cases hu
    rename_i b4 hb4
    split at hu; swap; · cases hu
    rename_i v7 pty a4 v8 p4 r4 hph4 hbd4 ht4
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hu
    cases hrun with
    | mk hf' hb0' hp hr =>
      rw [hf] at hf'; cases hf'; rw [hb0] at hb0'; cases hb0'; rw [hps] at hp
      have henv0 := bindVals_empty_one hp; subst henv0
      -- b0 -> b1
      have hr1 : ExecBlocks S I f (({} : HEnv).insert a4 (.int 256 n)) (some b0.id) id1 st o := by
        rcases hblocks_step_noPhis (hblock_head_eq hb0) hph0 hr with
          ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
        · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; simp [stepTerm] at ht; subst ht; exact hr1
        · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; simp [stepTerm] at ht
        · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; simp [stepTerm] at ht
        · rw [hbd0] at hbd; cases hbd
      -- b1 -> b3
      let env1 := (({} : HEnv).insert a4 (.int 256 n)).insert vc (.int 1 0)
      have hgt : stepInst S.ctx I (({} : HEnv).insert a4 (.int 256 n)) st
          (.base (.cmp .gt (.var a4) (.imm 256 (2 ^ 64 - 1)))) = .ok [.int 1 0] st := by
        simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.bits,
          Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
          beq_self_eq_true, ↓reduceIte, Fe.Sonatina.CmpOp.eval]
        simp; omega
      have hr3 : ExecBlocks S I f env1 (some id1) id3 st o := by
        rcases hblocks_step_noPhis hb1 hph1 hr1 with
          ⟨_, _, _, hbd, ht, hr3⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
        · rw [hbd1] at hbd
          obtain ⟨envA, hbvA, hbdA⟩ := hbody_inst_ok hbd hgt
          have heA := bindVals_one_insert hbvA; subst heA; cases hbdA
          rw [ht1] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht
          subst ht; exact hr3
        · rw [hbd1] at hbd
          obtain ⟨envA, hbvA, hbdA⟩ := hbody_inst_ok hbd hgt
          have heA := bindVals_one_insert hbvA; subst heA; cases hbdA
          rw [ht1] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht
        · rw [hbd1] at hbd
          obtain ⟨envA, hbvA, hbdA⟩ := hbody_inst_ok hbd hgt
          have heA := bindVals_one_insert hbvA; subst heA; cases hbdA
          rw [ht1] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht
        · rw [hbd1] at hbd
          obtain ⟨envA, hbvA, hbdA⟩ := hbody_inst_ok hbd hgt
          have heA := bindVals_one_insert hbvA; subst heA; cases hbdA
      -- b3 -> b4
      have hr4 : ExecBlocks S I f env1 (some id3) id4 st o := by
        rcases hblocks_step_noPhis hb3 hph3 hr3 with
          ⟨_, _, _, hbd, ht, hr4⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
        · rw [hbd3] at hbd; cases hbd; rw [ht3] at ht; simp [stepTerm] at ht; subst ht; exact hr4
        · rw [hbd3] at hbd; cases hbd; rw [ht3] at ht; simp [stepTerm] at ht
        · rw [hbd3] at hbd; cases hbd; rw [ht3] at ht; simp [stepTerm] at ht
        · rw [hbd3] at hbd; cases hbd
      -- b4: malloc + ptrToInt + ret
      have haEv : evalOp env1 (.var a4) = some (.int 256 n) := by
        simp only [evalOp, env1]; rw [insert_ne hv3ne]; simp
      have hbd4_go : ∀ {oB}, ExecBody S I env1 b4.body st oB →
          ∃ addr fresh, fresh.length = n ∧
            oB = .cont ((env1.insert p4 (.ptr st.blocks.size 0)).insert r4 (.ptr st.blocks.size 0))
              { st.alloc .malloc n addr fresh with heapReq := st.heapReq + align32 n } := by
        intro oB hbd
        rw [hbd4] at hbd
        cases hbd with
        | step hi => simp [stepInst] at hi
        | exit hi => simp [stepInst] at hi
        | ub hi => simp [stepInst] at hi
        | alloca hi => cases hi
        | objAlloc hi => cases hi
        | call hi => cases hi
        | callHalt hi => cases hi
        | exhausted hs hevM _ hge =>
          cases hs; rw [haEv] at hevM; cases hevM; simp [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at hge; omega
        | malloc hs hevM _ _ _ hlenF hbvM hrest =>
          cases hs; rw [haEv] at hevM; cases hevM
          simp only [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at hlenF hbvM hrest
          have henvM := bindVals_one_insert hbvM; subst henvM
          have hcast : ∀ stM, stepInst S.ctx I (env1.insert p4 (.ptr st.blocks.size 0)) stM
              (.base (.cast .ptrToInt (.var p4) (.int 256))) =
              .ok [.ptr st.blocks.size 0] stM := fun stM => by
            simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.castVal, Fe.Sonatina.H.Ty.value, Fe.Sonatina.H.widths]
          obtain ⟨envC, hbvC, hrest2⟩ := hbody_inst_ok hrest (hcast _)
          have henvC := bindVals_one_insert hbvC; subst henvC
          rw [hbody_nil_eq hrest2]
          exact ⟨_, _, hlenF, rfl⟩
      rcases hblocks_step_noPhis hb4 hph4 hr4 with
        ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, ho⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
      · obtain ⟨_, _, _, hcont⟩ := hbd4_go hbd; cases hcont
        rw [ht4] at ht; simp [stepTerm, evalOp] at ht
      · obtain ⟨addr, fresh, hlenF, hcont⟩ := hbd4_go hbd; cases hcont
        rw [ht4] at ht; simp [stepTerm, evalOp] at ht; subst ht
        exact ⟨addr, fresh, hlenF, ho⟩
      · obtain ⟨_, _, _, hcont⟩ := hbd4_go hbd; cases hcont
        rw [ht4] at ht; simp [stepTerm, evalOp] at ht
      · obtain ⟨_, _, _, hcont⟩ := hbd4_go hbd; cases hcont
  obtain ⟨addr, fresh, hlenF, hoEq⟩ := hU
  obtain ⟨hmemLt, hG, hrel', _⟩ := StRel.allocHeap (addr := addr) hrel hbud hlenF
  let w' : World := { w with memory := w.memory ++ ⟨Array.replicate n 0⟩ }
  let st' : Fe.Sonatina.H.State := { st.alloc .malloc n addr fresh with heapReq := st.heapReq + align32 n }
  let e : HeapEntry := ⟨w.memory.size, n, st.blocks.size⟩
  let G' : W := { G with heap := e :: G.heap, spent := G.spent + align32 n }
  have hblkOld : ∀ b < st.blocks.size, st'.blocks[b]? = st.blocks[b]? := by
    intro b hb; simp [st', Fe.Sonatina.H.State.alloc, Array.getElem?_push_lt hb]
  refine ⟨G', w', st', e, hG, rfl, hblkOld, rfl, rfl, rfl, rfl, hoEq, ?_, hrel'⟩
  -- N side
  unfold allocBytesNOk at hnOk
  cases hb : nBodyOf P gN with
  | none => simp [hb] at hnOk
  | some b =>
    rw [hb] at hnOk; simp only [Bool.and_eq_true] at hnOk
    obtain ⟨hin, hblks⟩ := hnOk
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblks; cases hblks
    | some blk0 =>
    rw [h0] at hblks
    cases h2 : b.blocks[2]? with
    | none => rw [h2] at hblks; cases hblks
    | some blk2 =>
    rw [h2] at hblks
    cases h3 : b.blocks[3]? with
    | none => rw [h3] at hblks; cases hblks
    | some blk3 =>
    rw [h3] at hblks
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
    obtain ⟨⟨⟨hp0, hp2⟩, hp3⟩, hst⟩ := hblks
    split at hst <;> try (simp at hst; done)
    next sid1 v1 op0 sid2 v2 cMax sid3 v3 op1 op2 op3 _ _ a0e
         sid6 v6 cU sid7 v7 op6 a2g sid8 v8 sp8 gMalloc args3 eff3 opRet
         hs0 ht0 hs2 ht2 hs3 ht3 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Array.isEmpty_iff] at hst
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv6⟩, hv7⟩, hv8⟩, hv12⟩, hv10⟩, hv20⟩, hv30⟩, hv60⟩, hv70⟩,
        ha0e⟩, ha2g⟩, heff3⟩, hrest⟩ := hst
      split at hrest; swap; · cases hrest
      rename_i a3 ha3
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hop0, hcMax⟩, hop1⟩, hop2⟩, hop3⟩, hty1⟩, hcU⟩, hop6⟩, ha3v⟩, hopRet⟩, hmal⟩ := hrest
      have ha3Eq : args3 = #[a3] := by have := congrArg Array.mk ha3; simpa using this
      have hent := enterSimple0_1 (host := specHost regionLen creations) (I := I) (s := s) (w := w) (v0 := .int n) hb hin
      have hnf : NoFlags b := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
        exact simpleNoFlags_noFlags hin.1.1.1.2
      have hv0lt : 0 < b.values.size := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
      have hfr0_blk : b.entry = 0 := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
      let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
      -- bb0
      have h0_0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.forward op0)⟩ := by simp [← Array.getElem?_toList, hs0]
      have h0_1 : blk0.statements[1]? = some ⟨sid2, .define v2 (.const cMax)⟩ := by simp [← Array.getElem?_toList, hs0]
      have h0_2 : blk0.statements[2]? = some ⟨sid3, .define v3 (.binary (.comp .gt) op1 op2)⟩ := by simp [← Array.getElem?_toList, hs0]
      have h0_sz : blk0.statements.size = 3 := by have := congrArg List.length hs0; simpa using this
      let fr0_1 := (fr0.setVal v1 (.int n)).succ
      let fr0_2 := (fr0_1.setVal v2 (.int (2 ^ 64 - 1 : Nat))).succ
      have hgtF : decide ((n : Int) > ((2 ^ 64 - 1 : Nat) : Int)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      let fr0_3 := (fr0_2.setVal v3 (.bool false)).succ
      let fr2 : Frame := fr0_3.goto 2
      have hbb0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr2 :: rest⟩ s w := by
        have hs0_0 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr0_1 :: rest⟩ s w := step_define_forward (blk := blk0) (sid := sid1) (op := op0)
          ⟨hnf, by simp [fr0, frame0, Frame.setVal, hfr0_blk, h0], by simp [fr0, frame0, Frame.setVal, h0_0], rfl⟩
          (by rw [hop0]; simp [fr0, Frame.setVal, frame0, hv0lt]) (by simp [fr0, Frame.setVal, frame0, hv1])
        have hs0_1 : StepTo P (specHost regionLen creations) I ⟨fr0_1 :: rest⟩ s w ⟨fr0_2 :: rest⟩ s w := step_define_const (blk := blk0) (sid := sid2)
          ⟨hnf, by simp [fr0_1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0], by simp [fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h0_1], rfl⟩
          (evalExpr_sconstInt (by decide) hcMax) (by simp [fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv2])
        cases hv1i : b.values[v1]? with
        | none => simp [hv1i] at hty1
        | some vi1 =>
          rw [hv1i] at hty1
          have hs0_2 := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I) (fr := fr0_2) (blk := blk0) (sid := sid3) (v := v3) (cop := .gt) (lhs := op1) (rhs := op2) (a := n) (b := (2 ^ 64 - 1 : Nat)) (ty := vi1.ty) (bits := 256) (sg := false) (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0],
              by simp [fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h0_2], rfl⟩
            (by rw [hop1]; simp [fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv1, Ne.symm hv12])
            (by rw [hop2]; simp [fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv2])
            (by rw [hop1]; simp [fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, hv1i])
            hty1 (by simp [fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv3])
          dsimp only at hs0_2; rw [hgtF] at hs0_2
          have hs0_T := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I) (fr := fr0_3) (rest := rest) (s := s) (w := w)
            (bVal := false) (blk := blk0) (blkT := blk2) hnf
            (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0])
            (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h0_sz]) rfl
            ht0
            (by rw [hop3]; simp [fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv3])
            (by simp [ha0e]) (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, h2]) hp2
          exact .step hs0_0 (.step hs0_1 (.step hs0_2 (.single hs0_T)))
      -- bb2
      have h2_0 : blk2.statements[0]? = some ⟨sid6, .define v6 (.const cU)⟩ := by simp [← Array.getElem?_toList, hs2]
      have h2_1 : blk2.statements[1]? = some ⟨sid7, .define v7 (.forward op6)⟩ := by simp [← Array.getElem?_toList, hs2]
      have h2_sz : blk2.statements.size = 2 := by have := congrArg List.length hs2; simpa using this
      let fr2_1 := (fr2.setVal v6 unitValue).succ
      let fr2_2 := (fr2_1.setVal v7 unitValue).succ
      let fr3 : Frame := fr2_2.goto 3
      have hbb2 : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w ⟨fr3 :: rest⟩ s w := by
        have hs2_0 : StepTo P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w ⟨fr2_1 :: rest⟩ s w := step_define_const (blk := blk2) (sid := sid6)
          ⟨hnf, by simp [fr2, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h2], by simp [fr2, h2_0], rfl⟩
          (evalExpr_sconstUnit hcU) (by simp [fr2, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv6])
        have hs2_1 : StepTo P (specHost regionLen creations) I ⟨fr2_1 :: rest⟩ s w ⟨fr2_2 :: rest⟩ s w := step_define_forward (blk := blk2) (sid := sid7) (op := op6)
          ⟨hnf, by simp [fr2_1, fr2, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h2],
            by simp [fr2_1, fr2, Frame.setVal, Frame.succ, h2_1], rfl⟩
          (by rw [hop6]; simp [fr2_1, fr2, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv6])
          (by simp [fr2_1, fr2, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv7])
        have hs2_T := step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I) (fr := fr2_2) (rest := rest) (s := s) (w := w)
          (blk := blk2) (blkT := blk3) hnf
          (by simp [fr2_2, fr2_1, fr2, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h2])
          (by simp [fr2_2, fr2_1, fr2, Frame.setVal, Frame.succ, h2_sz]) rfl
          (by rw [ha2g] at ht2; exact ht2) h3 hp3
        exact .step hs2_0 (.step hs2_1 (.single hs2_T))
      -- bb3: call Malloc
      split at hmal; swap; · cases hmal
      rename_i fnM hfnM
      split at hmal; swap; · cases hmal
      rename_i psM resM tyArgsM hfkM
      split at hmal; swap; · cases hmal
      rename_i pt0 hpsM
      simp only [Bool.and_eq_true] at hmal
      obtain ⟨⟨hpt0Some, hpt0Int⟩, hresPtr⟩ := hmal
      have hpsEq : psM = #[pt0] := by have := congrArg Array.mk hpsM; simpa using this
      have hsc := scalarArgs_1_nonRef (P := P) (host := specHost regionLen creations) (p0 := pt0) (v0 := .int n)
        (by rintro ⟨_, h⟩; cases h) hpt0Some
      have hintM : ((intrinsic P (specHost regionLen creations) (.builtin .Malloc) psM resM tyArgsM #[.int n]).run s).run.exec I w =
          some (.ok (.ok (.ptr w.memory.size, s), w')) := by
        rw [hpsEq]
        have htw := toWord_int hpt0Int (n := n) (by omega)
        have how := ofWord_ptr hresPtr (w := w.memory.size)
        have hmodW : w.memory.size % wordMod = w.memory.size := Nat.mod_eq_of_lt (by unfold UInt256.size at hmemLt; unfold wordMod; omega)
        unfold intrinsic
        simp only [show (#[pt0].size != #[Value.int n].size) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, hsc, pure_bind, expectSome_some,
          Array.getElem?_singleton, Option.orElse_eq_orElse, Option.orElse_some, htw,
          liftHost, StateT.run_bind, ExceptT.run_bind, 
          Fe.M.exec_bind]
        have hmemLtW : w.memory.size < UInt256.size := by omega
        dsimp only [Fe.EVM.specHost, Fe.EVM.alloc]
        simp only [StateT.run, ExceptT.run, ExceptT.mk, Fe.M.exec_get, Fe.M.exec_bind, Fe.M.exec_set, Fe.M.exec_pure, Fe.M.exec_map,
          UInt256.toNat_ofNat_of_lt (by unfold UInt256.size; omega : n < UInt256.size),
          hmemLt, ↓reduceIte, UInt256.toNat_ofNat_of_lt hmemLtW, how, hmodW, w']
        rfl
      have h3_0 : blk3.statements[0]? = some ⟨sid8, .define v8 (.call sp8 gMalloc args3 #[])⟩ := by
        rw [← heff3]; simp [← Array.getElem?_toList, hs3]
      have h3_sz : blk3.statements.size = 1 := by have := congrArg List.length hs3; simpa using this
      let fr3_1 := (fr3.setVal v8 (.ptr w.memory.size)).succ
      have hbb3 : StepTo P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w ⟨fr3_1 :: rest⟩ s w' := step_call_builtin_define (blk := blk3) (sid := sid8) (sp := sp8) (g := gMalloc) (args := args3)
        ⟨hnf, by simp [fr3, fr2_2, fr2_1, fr2, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h3],
          by simp [fr3, h3_0], rfl⟩
        (by rw [ha3Eq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha3v, fr3, fr2_2, fr2_1, fr2, fr0_3, fr0_2, fr0_1, fr0,
          Frame.setVal, Frame.succ, frame0, hv0lt, hv10, hv20, hv30, hv60, hv70])
        hfnM hfkM (by decide) (by rw [hpsEq]; exact hsc) hintM
        (by simp [fr3, fr2_2, fr2_1, fr2, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv8])
      refine ⟨fr0, s, w, fr3_1, hent, hbb0.trans (hbb2.trans (.single hbb3)),
        rfl, rfl, rfl, fun s => by rw [applyFlags_eq hnf]; rfl, blk3, some opRet,
        by simp [fr3_1, fr3, fr2_2, fr2_1, fr2, fr0_3, fr0_2, fr0_1, fr0, frame0, Frame.setVal, Frame.succ, h3],
        by simp [fr3_1, fr3, Frame.setVal, Frame.succ, h3_sz], ht3, ?_⟩
      simp only [RetVal]; rw [hopRet]
      simp [fr3_1, fr3, fr2_2, fr2_1, fr2, fr0_3, fr0_2, fr0_1, fr0, Frame.setVal, Frame.succ, frame0, hv8, e]
def newUninitOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, nBodyOf P gN with
  | some f, some b =>
    match f.params, f.blocks.head? with
    | [(p0, .int 256)], some b0 =>
      match b0.phis, b0.body, b0.term with
      | [], [], .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          match b1.phis, b1.body, b1.term with
          | [],
            [⟨[(v2, .int 256)], .base (.call gAllocU [.var a0])⟩,
             ⟨[(v3, .struct sName)], .aggMake (.struct sName2) [.op (.var p), .op (.var l), .op (.var c)]⟩],
            .base (.ret [.var r]) =>
            a0 == p0 && sName2 == sName && p == v2 && l == p0 && c == p0 && r == v3 && v2 != p0 &&
            (match U.structs.lookup sName with | some [.int 256, .int 256, .int 256] => true | _ => false) &&
            simpleInputs0 P b 1 none &&
            (match b.blocks[0]? with
              | some blk =>
                blk.params.isEmpty &&
                match blk.statements.toList, blk.terminator with
                | [⟨_, .define nv1 (.call _ gAllocN argsN effN)⟩,
                   ⟨_, .define nv2 (.forward op2)⟩,
                   ⟨_, .define nv3 (.forward op3)⟩,
                   ⟨_, .define nv4 (.aggregateMake _ fops)⟩], .return (some opR) =>
                  decide (nv1 < b.values.size) && decide (nv2 < b.values.size) &&
                  decide (nv3 < b.values.size) && decide (nv4 < b.values.size) &&
                  nv1 != 0 && nv2 != 0 && nv1 != nv2 && nv1 != nv3 && nv2 != nv3 && effN.isEmpty &&
                  (match argsN.toList, fops.toList with
                    | [an0], [fo0, fo1, fo2] =>
                      an0.value == 0 && op2.value == 0 && op3.value == 0 &&
                      fo0.value == nv1 && fo1.value == nv2 && fo2.value == nv3 && opR.value == nv4 &&
                      allocBytesOk P U gAllocU gAllocN
                    | _, _ => false)
                | _, _ => false
              | none => false)
          | _, _, _ => false
        | none => false
      | _, _, _ => false
    | _, _ => false
  | _, _ => false

theorem newUninit_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {rest : List Frame}
    (hok : newUninitOk P S.module gU gN = true)
    (hrel : StRel G s w st) (hn : n < 2 ^ 64) (hbud : st.heapReq + align32 n < heapBudget)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    ∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry),
      G ≤ G' ∧
      G' = { G with heap := e :: G.heap, spent := G.spent + align32 n } ∧
      (∀ b < st.blocks.size, st'.blocks[b]? = st.blocks[b]?) ∧
      e.addr = w.memory.size ∧ e.len = n ∧ e.block = st.blocks.size ∧
      st'.heapReq = st.heapReq + align32 n ∧
      o = .ret [.agg [.ptr st.blocks.size 0, .int 256 n, .int 256 n]] st' ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w
        (.agg #[.ptr e.addr, .int n, .int n]) s w' ∧
      StRel G' s w' st' := by
  unfold newUninitOk at hok
  split at hok; swap; · cases hok
  rename_i f b hf hb
  split at hok; swap; · cases hok
  rename_i p0 b0 hps hb0
  split at hok; swap; · cases hok
  rename_i id1 hph0 hbd0 htU0
  split at hok; swap; · cases hok
  rename_i b1 hb1
  split at hok; swap; · cases hok
  rename_i v2 gAllocU a0 v3 sName sName2 p l c r hph1 hbd1 ht1
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hv2ne⟩, hstruct⟩, hin⟩, hblk0⟩ := hok
  cases hstS : S.module.structs.lookup sName2 with
  | none => simp [hstS] at hstruct
  | some sfields =>
  rw [hstS] at hstruct
  split at hstruct; swap; · cases hstruct
  rename_i hsfEq; cases hsfEq
  cases h0 : b.blocks[0]? <;> rw [h0] at hblk0 <;> try (simp at hblk0; done)
  case some blk0 =>
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
  obtain ⟨_, hst0⟩ := hblk0
  split at hst0 <;> try (simp at hst0; done)
  next sid1 nv1 sp1 gAllocN argsN effN sid2 nv2 op2 sid3 nv3 op3 sid4 nv4 aggTy fops opR hs0 ht0 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Array.isEmpty_iff] at hst0
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnv1, hnv2⟩, hnv3⟩, hnv4⟩, h1n0⟩, h2n0⟩, h1n2⟩, h1n3⟩, h2n3⟩, heffN⟩, hrestN⟩ := hst0
    split at hrestN; swap; · cases hrestN
    rename_i an0 fo0 fo1 fo2 han hfop
    simp only [Bool.and_eq_true, beq_iff_eq] at hrestN
    obtain ⟨⟨⟨⟨⟨⟨⟨han0, hop2⟩, hop3⟩, hfo0⟩, hfo1⟩, hfo2⟩, hopR⟩, hallocOk⟩ := hrestN
    have hanEq : argsN = #[an0] := by have := congrArg Array.mk han; simpa using this
    have hfopEq : fops = #[fo0, fo1, fo2] := by have := congrArg Array.mk hfop; simpa using this
    -- Step U: b0 -> b1 -> call gAllocU -> aggMake -> ret
    cases hrun with
    | mk hf' hb0' hp hr =>
      rw [hf] at hf'; cases hf'; rw [hb0] at hb0'; cases hb0'; rw [hps] at hp
      have henv0 := bindVals_empty_one hp; subst henv0
      have hr1 : ExecBlocks S I f (({} : HEnv).insert c (.int 256 n)) (some b0.id) id1 st o := by
        rcases hblocks_step_noPhis (hblock_head_eq hb0) hph0 hr with
          ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
        · rw [hbd0] at hbd; cases hbd; rw [htU0] at ht; simp [stepTerm] at ht; subst ht; exact hr1
        · rw [hbd0] at hbd; cases hbd; rw [htU0] at ht; simp [stepTerm] at ht
        · rw [hbd0] at hbd; cases hbd; rw [htU0] at ht; simp [stepTerm] at ht
        · rw [hbd0] at hbd; cases hbd
      have hbd1_go : ∀ {oB}, ExecBody S I (({} : HEnv).insert c (.int 256 n)) b1.body st oB →
          ∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry),
            G ≤ G' ∧
            G' = { G with heap := e :: G.heap, spent := G.spent + align32 n } ∧
            (∀ b < st.blocks.size, st'.blocks[b]? = st.blocks[b]?) ∧
            e.addr = w.memory.size ∧ e.len = n ∧ e.block = st.blocks.size ∧
            st'.heapReq = st.heapReq + align32 n ∧
            oB = .cont (((({} : HEnv).insert c (.int 256 n)).insert p (.ptr st.blocks.size 0)).insert r
              (.agg [.ptr st.blocks.size 0, .int 256 n, .int 256 n])) st' ∧
            ReturnsTo P (specHost regionLen creations) I gAllocN #[.int n] #[]
              ({ (frame0 gN b #[] s.cells.size).setVal 0 (.int n) with work := [], pending := some ⟨.define nv1, #[]⟩ } :: rest)
              s w (.ptr e.addr) s w' ∧
            StRel G' s w' st' := by
        intro oB hbd
        rw [hbd1] at hbd
        rcases hbody_call_step (vs := [.int 256 n]) hbd (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with ⟨vals, st1, env1, hcall, hbv1, hrest⟩ | ⟨out, hcall, _⟩
        · obtain ⟨G', w', st', e, hG, hsp, he, hea, hel, heb, hhr, hoA, hretA, hrel'⟩ :=
            allocBytes_sound (regionLen := regionLen) (creations := creations)
              (rest := { (frame0 gN b #[] s.cells.size).setVal 0 (.int n) with work := [], pending := some ⟨.define nv1, #[]⟩ } :: rest)
              hallocOk hrel hn hbud hcall
          cases hoA
          have henv1 := bindVals_one_insert hbv1; subst henv1
          have hagg : stepInst S.ctx I ((({} : HEnv).insert c (.int 256 n)).insert p (.ptr st.blocks.size 0)) st1
              (.aggMake (.struct sName2) [.op (.var p), .op (.var c), .op (.var c)]) =
              .ok [.agg [.ptr st.blocks.size 0, .int 256 n, .int 256 n]] st1 := by
            have hstC : S.ctx.structs.lookup sName2 = some [.int 256, .int 256, .int 256] := hstS
            have hht : Fe.Sonatina.H.Ty.hType S.ctx.structs Fe.Sonatina.H.sizeFuel (.struct sName2) = true := by
              unfold Fe.Sonatina.H.sizeFuel; simp [Fe.Sonatina.H.Ty.hType, hstC]; decide
            have hfit : Fe.Sonatina.H.Val.fitsIn S.ctx.structs
                (.agg [.ptr st.blocks.size 0, .int 256 n, .int 256 n]) (.struct sName2) = true := by
              simp [Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.Ty.fieldTys, Fe.Sonatina.H.Val.fitsEach, hstC]; omega
            have hlookupC : ((({} : HEnv).insert c (.int 256 n)).insert p (.ptr st.blocks.size 0))[c]? = some (.int 256 n) := by
              rw [insert_ne hv2ne]; simp
            have hlc : ((({} : HEnv).insert c (.int 256 n)).insert p (.ptr st.blocks.size 0))[c] = .int 256 n :=
              Option.some.inj (Eq.trans (Std.TreeMap.getElem?_eq_some_getElem _).symm hlookupC)
            simp [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, hlc, hht, hfit]
          obtain ⟨env2, hbv2, hrest2⟩ := hbody_inst_ok hrest hagg
          have henv2 := bindVals_one_insert hbv2; subst henv2
          rw [hbody_nil_eq hrest2]
          exact ⟨G', w', st1, e, hG, hsp, he, hea, hel, heb, hhr, rfl, hretA, hrel'⟩
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hoA, _, _⟩ :=
            allocBytes_sound (regionLen := regionLen) (creations := creations) (rest := rest) hallocOk hrel hn hbud hcall
          cases hoA
      rcases hblocks_step_noPhis hb1 hph1 hr1 with
        ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, ho⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcont, _, _⟩ := hbd1_go hbd; cases hcont
        rw [ht1] at ht; simp [stepTerm, evalOp] at ht
      · obtain ⟨G', w', st', e, hG, hsp, he, hea, hel, heb, hhr, hcont, hretA, hrel'⟩ := hbd1_go hbd; cases hcont
        rw [ht1] at ht; simp [stepTerm, evalOp] at ht; subst ht
        refine ⟨G', w', _, e, hG, hsp, he, hea, hel, heb, hhr, ho, ?_, hrel'⟩
        -- N side
        have hent := enterSimple0_1 (host := specHost regionLen creations) (I := I) (s := s) (w := w) (v0 := .int n) hb hin
        have hnf : NoFlags b := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
          exact simpleNoFlags_noFlags hin.1.1.1.2
        have hv0lt : 0 < b.values.size := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
        have hfr0_blk : b.entry = 0 := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
        have hallocSome : (nBodyOf P gAllocN).isSome = true := by
          unfold allocBytesOk allocBytesNOk at hallocOk
          cases h : nBodyOf P gAllocN <;> simp [h] at hallocOk ⊢
        have h0_0 : blk0.statements[0]? = some ⟨sid1, .define nv1 (.call sp1 gAllocN argsN #[])⟩ := by
          rw [← heffN]; simp [← Array.getElem?_toList, hs0]
        have h0_1 : blk0.statements[1]? = some ⟨sid2, .define nv2 (.forward op2)⟩ := by simp [← Array.getElem?_toList, hs0]
        have h0_2 : blk0.statements[2]? = some ⟨sid3, .define nv3 (.forward op3)⟩ := by simp [← Array.getElem?_toList, hs0]
        have h0_3 : blk0.statements[3]? = some ⟨sid4, .define nv4 (.aggregateMake aggTy fops)⟩ := by simp [← Array.getElem?_toList, hs0]
        have h0_sz : blk0.statements.size = 4 := by have := congrArg List.length hs0; simpa using this
        let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
        let fr1 := (fr0.setVal nv1 (.ptr e.addr)).succ
        let fr2 := (fr1.setVal nv2 (.int n)).succ
        let fr3 := (fr2.setVal nv3 (.int n)).succ
        let fr4 := (fr3.setVal nv4 (.agg #[.ptr e.addr, .int n, .int n])).succ
        have hs1 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr1 :: rest⟩ s w' :=
          steps_call_body_define (blk := blk0) (sid := sid1) (site := sp1) (callee := gAllocN) (args := argsN)
            ⟨hnf, by simp [fr0, frame0, Frame.setVal, hfr0_blk, h0], by simp [fr0, frame0, Frame.setVal, h0_0], rfl⟩
            (by rw [hanEq]; simp [Array.mapM_eq_mapM_toList, Frame.value, han0, fr0, Frame.setVal, frame0, hv0lt])
            hallocSome (by simp [fr0, Frame.setVal, frame0, hnv1]) rfl hretA
        have hs2 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w' ⟨fr2 :: rest⟩ s w' := step_define_forward (blk := blk0) (sid := sid2) (op := op2)
          ⟨hnf, by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0], by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, h0_1], rfl⟩
          (by rw [hop2]; dsimp only [fr1, fr0]; rw [succ_env, setVal_env_ne h1n0.symm, setVal_env_self (by simp [frame0, hv0lt])])
          (by simp [fr1, fr0, Frame.setVal, Frame.succ, frame0, hnv2])
        have hs3 : StepTo P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w' ⟨fr3 :: rest⟩ s w' := step_define_forward (blk := blk0) (sid := sid3) (op := op3)
          ⟨hnf, by simp [fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0], by simp [fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, h0_2], rfl⟩
          (by rw [hop3]; dsimp only [fr2, fr1, fr0]; rw [succ_env, setVal_env_ne h2n0.symm, succ_env, setVal_env_ne h1n0.symm, setVal_env_self (by simp [frame0, hv0lt])])
          (by simp [fr2, fr1, fr0, Frame.setVal, Frame.succ, frame0, hnv3])
        have hs4 : StepTo P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w' ⟨fr4 :: rest⟩ s w' := step_define_aggMake (blk := blk0) (sid := sid4) (ty := aggTy) (ops := fops)
          (vals := #[.ptr e.addr, .int n, .int n])
          ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0], by simp [fr3, fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, h0_3], rfl⟩
          (by
            rw [hfopEq]
            simp [Array.mapM_eq_mapM_toList, Frame.value, hfo0, hfo1, hfo2,
              fr3, fr2, fr1, fr0, Frame.setVal, Frame.succ, frame0,
              hnv1, hnv2, hnv3, Ne.symm h1n2, Ne.symm h1n3, Ne.symm h2n3])
          (by simp [fr3, fr2, fr1, fr0, Frame.setVal, Frame.succ, frame0, hnv4])
        refine ⟨fr0, s, w, fr4, hent, hs1.trans (.step hs2 (.step hs3 (.single hs4))),
          rfl, rfl, rfl, fun s => by rw [applyFlags_eq hnf]; rfl, blk0, some opR,
          by simp [fr4, fr3, fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0],
          by simp [fr4, fr3, fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, h0_sz], ht0, ?_⟩
        simp only [RetVal]; rw [hopR]; simp [fr4, fr3, fr2, fr1, fr0, Frame.setVal, Frame.succ, frame0, hnv4]
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcont, _, _⟩ := hbd1_go hbd; cases hcont
        rw [ht1] at ht; simp [stepTerm, evalOp] at ht
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcont, _, _⟩ := hbd1_go hbd; cases hcont

def memBufPtrOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, nBodyOf P gN with
  | some f, some b =>
    (match f.params, f.blocks.head? with
      | [(p0, .struct _sName)], some b0 =>
        match b0.phis, b0.body, b0.term with
        | [], [], .base (.jump id1) =>
          match f.block? id1 with
          | some b1 =>
            match b1.phis, b1.body, b1.term with
            | [], [⟨[(v3, .int 256)], .extractConst (.var a0) 0⟩], .base (.ret [.var r]) =>
              a0 == p0 && r == v3
            | _, _, _ => false
          | none => false
        | _, _, _ => false
      | _, _ => false) &&
    simpleInputs0 P b 1 (some 0) &&
    (match b.blocks[0]? with
      | some blk =>
        blk.params.isEmpty &&
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v1 (.load ⟨.capabilityTarget 0, path, _⟩ _)⟩], .return (some opR) =>
          decide (v1 < b.values.size) && (match path.toList with | [.field 0] => true | _ => false) && opR.value == v1
        | _, _ => false
      | none => false)
  | _, _ => false

theorem memBufPtr_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {hptr hlen hcap : Fe.Sonatina.H.Val} {addr : Nat} {nv1 nv2 : Value}
    {capTy sty : TypeId} {c : Nat} {cinfo sinfo : TypeInfo} {sfields : Array FieldInfo} {fi : FieldInfo}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : memBufPtrOk P S.module gU gN = true)
    (hc : s.cells[c]? = some (some (.agg #[.ptr addr, nv1, nv2])))
    (hcapTy : ∀ b, nBodyOf P gN = some b → b.values[0]?.map (·.ty) = some capTy)
    (hcinfo : P.types[capTy]? = some cinfo) (hck : cinfo.kind = .capability .view sty)
    (hsinfo : P.types[sty]? = some sinfo) (hsk : sinfo.kind = .struct sfields) (hfi : sfields[0]? = some fi)
    (hrun : ExecFunc S I gU [.agg [hptr, hlen, hcap]] st o) :
    o = .ret [hptr] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c [])] #[] rest s w (.ptr addr) s w := by
  unfold memBufPtrOk at hok
  split at hok; swap; · cases hok
  rename_i f b hf hb
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hu, hin⟩, hblk0⟩ := hok
  constructor
  · split at hu; swap; · cases hu
    rename_i p0 sName b0 hps hb0
    split at hu; swap; · cases hu
    rename_i id1 hph0 hbd0 ht0
    split at hu; swap; · cases hu
    rename_i b1 hb1
    split at hu; swap; · cases hu
    rename_i v3 a0 r hph1 hbd1 ht1
    simp only [Bool.and_eq_true, beq_iff_eq] at hu; obtain ⟨rfl, rfl⟩ := hu
    cases hrun with
    | mk hf' hb0' hp hr =>
      rw [hf] at hf'; cases hf'; rw [hb0] at hb0'; cases hb0'; rw [hps] at hp
      have henv0 := bindVals_empty_one hp; subst henv0
      have hr1 : ExecBlocks S I f (({} : HEnv).insert a0 (.agg [hptr, hlen, hcap])) (some b0.id) id1 st o := by
        rcases hblocks_step_noPhis (hblock_head_eq hb0) hph0 hr with
          ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
        · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; simp [stepTerm] at ht; subst ht; exact hr1
        · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; simp [stepTerm] at ht
        · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; simp [stepTerm] at ht
        · rw [hbd0] at hbd; cases hbd
      have hext : stepInst S.ctx I (({} : HEnv).insert a0 (.agg [hptr, hlen, hcap])) st
          (.extractConst (.var a0) 0) = .ok [hptr] st := by
        simp [stepInst, evalOp]
      rcases hblocks_step_noPhis hb1 hph1 hr1 with
        ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, ho⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
      · rw [hbd1] at hbd; obtain ⟨env1, hbv1, hbdA⟩ := hbody_inst_ok hbd hext
        have he1 := bindVals_one_insert hbv1; subst he1; cases hbdA
        rw [ht1] at ht; simp [stepTerm, evalOp] at ht
      · rw [hbd1] at hbd; obtain ⟨env1, hbv1, hbdA⟩ := hbody_inst_ok hbd hext
        have he1 := bindVals_one_insert hbv1; subst he1; cases hbdA
        rw [ht1] at ht; simp [stepTerm, evalOp] at ht; subst ht; exact ho
      · rw [hbd1] at hbd; obtain ⟨env1, hbv1, hbdA⟩ := hbody_inst_ok hbd hext
        have he1 := bindVals_one_insert hbv1; subst he1; cases hbdA
        rw [ht1] at ht; simp [stepTerm, evalOp] at ht
      · rw [hbd1] at hbd; obtain ⟨env1, hbv1, hbdA⟩ := hbody_inst_ok hbd hext
        have he1 := bindVals_one_insert hbv1; subst he1; cases hbdA
  · cases h0 : b.blocks[0]? <;> try (simp [h0] at hblk0; done)
    case some blk0 =>
    rw [h0] at hblk0
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
    obtain ⟨_, hst0⟩ := hblk0
    split at hst0 <;> try (simp at hst0; done)
    next sid1 v1 path fty m1 opR hs0 ht0 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst0
      obtain ⟨⟨hv1, hpath⟩, hopR⟩ := hst0
      have hent := enterSimple0_1_ref (host := specHost regionLen creations) (I := I) (s := s) (w := w)
        (ref := .cell c []) hb hin
      have hnf : NoFlags b := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
        exact simpleNoFlags_noFlags hin.1.1.1.2
      have hv0lt : 0 < b.values.size := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
      have hfr0_blk : b.entry = 0 := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
      have h0_0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.load ⟨.capabilityTarget 0, #[.field 0], fty⟩ m1)⟩ := by
        have hpathEq : path = #[.field 0] := by
          cases hpl : path.toList with
          | nil => simp [hpl] at hpath
          | cons s0 sr =>
            cases s0 <;> try (simp [hpl] at hpath; done)
            case field k =>
              cases k <;> try (simp [hpl] at hpath; done)
              cases sr <;> try (simp [hpl] at hpath; done)
              have := congrArg Array.mk hpl; simpa using this
        rw [← hpathEq, ← Array.getElem?_toList, hs0]; rfl
      have h0_sz : blk0.statements.size = 1 := by have := congrArg List.length hs0; simpa using this
      let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c []))
      let fr1 := (fr0.setVal v1 (.ptr addr)).succ
      have hs1 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr1 :: rest⟩ s w :=
        steps_load_capField (blk := blk0) (sid := sid1) (fty := fty) (m := m1) ⟨hnf, by simp [fr0, frame0, Frame.setVal, hfr0_blk, h0], by simp [fr0, frame0, Frame.setVal, h0_0], rfl⟩
          (by simp [fr0, Frame.setVal, frame0, hv0lt]) (hcapTy b hb) hcinfo hck hc hsinfo hsk hfi rfl
          (by simp [fr0, Frame.setVal, frame0, hv1])
      exact ⟨fr0, s, w, fr1, hent, hs1,
        atReturn_of hnf (by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, hfr0_blk, h0])
          (by simp [fr1, fr0, frame0, Frame.setVal, Frame.succ, h0_sz]) ht0 rfl rfl rfl
          (by simp only [RetVal]; rw [hopR]; simp [fr1, fr0, Frame.setVal, Frame.succ, frame0, hv1])⟩
