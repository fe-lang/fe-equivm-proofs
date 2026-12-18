import Fe.Sonatina.Link2.Slots

/-!
# Object-held cell operations (`Class.obj`) and `CodePtr` (`evm_code_load`) (T5c / B3)

Templates for reading/projecting object-held cells (`Class.obj`) and dereferencing `CodePtr` via `evm_code_load`:
- 0-instruction `pointerCast` between `u256`/`i256` and non-memory raw pointers (`Class.statePtr`), and
  0-instruction `makeView`/`borrow` of `(capabilityTarget c) []` on `Class.obj`;
- 1-instruction `load (deref ptr) []` on `Class.statePtr .code` against `evm_code_load`;
- 1-instruction `load (root k) []` of an immutable field, a provider root in code, against `evm_code_load`;
- 1-instruction `load (capabilityTarget c) []` on `Class.obj` against `obj.load`;
- 1-instruction `borrow`/`makeView (capabilityTarget c) [.field k]` on `Class.obj (.agg cs)` against `obj.proj`;
- 2-instruction `load (capabilityTarget c) [.field k]` on `Class.obj (.agg cs)` against `obj.proj; obj.load`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HEnv HSection BOut stepInst bindVals evalOp IRes MByte)

/-! ## Checks -/

/-- `ty` is a 256-bit integer type whose memory layout is 32 bytes; returns its signedness. -/
def int256Mem32? (P : Program) (ty : TypeId) : Option Bool :=
  match P.types[ty]? with
  | some info =>
    match info.kind, info.memory with
    | .int 256 sg, some m => if m.size == 32 then some sg else none
    | _, _ => none
  | none => none

theorem int256Mem32?_some {P : Program} {ty : TypeId} {sg : Bool} (h : int256Mem32? P ty = some sg) :
    ∃ info ml, P.types[ty]? = some info ∧ info.kind = .int 256 sg ∧ info.memory = some ml ∧ ml.size = 32 := by
  unfold int256Mem32? at h
  split at h
  · next info hi =>
    split at h
    · next hk hm =>
      split at h
      · next hs => cases h; exact ⟨info, _, hi, hk, hm, by simpa using hs⟩
      · cases h
    · cases h
  · cases h

/-- `ty` is a pointer type in address space `sp`. -/
def ptrSpace? (P : Program) (ty : TypeId) : Option AddressSpace :=
  match P.types[ty]? with
  | some info =>
    match info.kind with
    | .ptr _ sp => some sp
    | _ => none
  | none => none

/-- Target type `T` of a capability value `c` of `b`, together with its `k`-th field type if `T` is a product. -/
def capFieldTy? (P : Program) (b : Body) (c : ValueId) (k : Nat) : Option (TypeId × TypeId) :=
  match b.values[c]? with
  | some ci =>
    match P.types[ci.ty]? with
    | some ti =>
      match ti.kind with
      | .capability _ T =>
        match P.types[T]? with
        | some Ti =>
          match (fieldTys Ti).bind (·[k]?) with
          | some ft => some (T, ft)
          | none => none
        | none => none
      | _ => none
    | none => none
  | none => none

/-- Target type `T` of a capability value `c` of `b`. -/
def capTargetTy? (P : Program) (b : Body) (c : ValueId) : Option TypeId :=
  match b.values[c]? with
  | some ci =>
    match P.types[ci.ty]? with
    | some ti =>
      match ti.kind with
      | .capability _ T => some T
      | _ => none
    | none => none
  | none => none

/-- 0-instruction `pointerCast u to dst` into a non-memory raw pointer (`Class.statePtr`). -/
def ptrCast0Ok (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (u : Operand) (dst : TypeId) :
    Option Abs :=
  if v < b.values.size ∧ valEq r v u.value = true then
    match a.cls u.value with
    | some (.word 256 _) =>
      match ptrSpace? P dst with
      | some sp =>
        if sp != .memory && valClass P b v == some (.statePtr sp) then
          some { a with dN := (v, .statePtr sp) :: a.dN }
        else none
      | none => none
    | some (.statePtr sp) =>
      if sp != .memory then
        match ptrSpace? P dst with
        | some sp' =>
          if sp' != .memory && valClass P b v == some (.statePtr sp') then
            some { a with dN := (v, .statePtr sp') :: a.dN }
          else none
        | none => none
      else none
    | _ => none
  else none

/-- 0-instruction `makeView` / `borrow` on `(capabilityTarget c) []` where `c` is `Class.obj C`. -/
def objRef0Ok (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) : Option Abs :=
  match place.base, place.path.toList with
  | .capabilityTarget c, [] =>
    match a.cls c, capTargetTy? P b c with
    | some (.obj C), some _ =>
      if v < b.values.size ∧ (b.values[v]?).any (fun info => capTy P info.ty) = true ∧ valEq r v c = true then
        some { a with dN := (v, .obj C) :: a.dN }
      else none
    | _, _ => none
  | _, _ => none

/-- 1-instruction `load (deref ptr) []` of a 256-bit int from `CodePtr` (`Class.statePtr .code`), against
    `x = evm_code_load off`. -/
def codeLoad1Ok (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) (i : HStmt) :
    Option Abs :=
  match place.base, place.path.toList, i.dsts, i.inst with
  | .deref ptr, [], [(x, .int 256)], .base (.evm .codeLoad [off]) =>
    match a.cls ptr, (b.values[ptr]?).bind (fun info => ptrSpace? P info.ty), int256Mem32? P place.ty, valClass P b v with
    | some (.statePtr .code), some .code, some sg, some (.word 256 sg') =>
      if sg' = sg ∧ v < b.values.size ∧ x ∉ a.dU ∧ valIs r ptr (some off) = true ∧
          valIs r v (some (.var x)) = true then
        some { a with dN := (v, .word 256 sg) :: a.dN, dU := x :: a.dU }
      else none
    | _, _, _, _ => none
  | _, _, _, _ => none

/-- 1-instruction `load (root k) []` of a 256-bit int from a root in the code (an immutable field: a provider root the U
    parameter `p` holds as `.stateRef .code`, the field's byte offset), against `x = evm_code_load p`. -/
def codeRoot1Ok (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) (i : HStmt) :
    Option Abs :=
  match place.base, place.path.toList, i.dsts, i.inst with
  | .root k, [], [(x, .int 256)], .base (.evm .codeLoad [.var p]) =>
    match (b.roots[k]?).bind (fun info => match info.kind with | .provider _ => some info.space | _ => none),
      int256Mem32? P place.ty, valClass P b v with
    | some .code, some sg, some (.word 256 sg') =>
      if sg' = sg ∧ r.root k = some (.param p) ∧ v < b.values.size ∧ x ∉ a.dU ∧ valIs r v (some (.var x)) = true then
        some { a with dN := (v, .word 256 sg) :: a.dN, dU := x :: a.dU }
      else none
    | _, _, _ => none
  | _, _, _, _ => none

/-- 1-instruction `load (capabilityTarget c) []` on `Class.obj C`, against `x = obj.load ty o`. -/
def objLoad1Ok (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (r : FnRec) (a : Abs)
    (v : ValueId) (place : IR.Place) (i : HStmt) : Option Abs :=
  match place.base, place.path.toList, i.dsts, i.inst with
  | .capabilityTarget c, [], [(x, _)], .objLoad ty o =>
    match a.cls c, capTargetTy? P b c with
    | some (.obj C), some _ =>
      if tyMatchesClass structs Fe.Sonatina.H.sizeFuel ty C = true ∧ C.byteSize.any (· > 0) = true ∧
          valClass P b v = some C ∧ v < b.values.size ∧ x ∉ a.dU ∧ valIs r c (some o) = true ∧
          valIs r v (some (.var x)) = true then
        some { a with dN := (v, C) :: a.dN, dU := x :: a.dU }
      else none
    | _, _ => none
  | _, _, _, _ => none

/-- 1-instruction `borrow` / `makeView` on `(capabilityTarget c) [.field k]` of `Class.obj (.agg cs)`, against
    `x = obj.proj baseTy o [k.i256]`. -/
def objProj1Ok (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (r : FnRec) (a : Abs)
    (v : ValueId) (place : IR.Place) (i : HStmt) : Option Abs :=
  match place.base, place.path.toList, i.dsts, i.inst with
  | .capabilityTarget c, [.field k], [(x, _)], .objProj baseTy o [.imm 256 k'] =>
    match a.cls c, capFieldTy? P b c k with
    | some (.obj (.agg cs)), some _ =>
      match cs.get? k with
      | some ck =>
        if k' = k ∧ k < 2 ^ 256 ∧ tyMatchesClass structs Fe.Sonatina.H.sizeFuel baseTy (.agg cs) = true ∧
            v < b.values.size ∧ (b.values[v]?).any (fun info => capTy P info.ty) = true ∧
            x ∉ a.dU ∧ valIs r c (some o) = true ∧ valIs r v (some (.var x)) = true then
          some { a with dN := (v, .obj ck) :: a.dN, dU := x :: a.dU }
        else none
      | none => none
    | _, _ => none
  | _, _, _, _ => none

/-- 2-instruction `load (capabilityTarget c) [.field k]` on `Class.obj (.agg cs)`, against
    `p = obj.proj baseTy o [k.i256]; x = obj.load ty p`. -/
def objLoad2Ok (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (r : FnRec) (a : Abs)
    (v : ValueId) (place : IR.Place) (i1 i2 : HStmt) : Option Abs :=
  match place.base, place.path.toList, i1.dsts, i1.inst, i2.dsts, i2.inst with
  | .capabilityTarget c, [.field k], [(p, _)], .objProj baseTy o [.imm 256 k'], [(x, _)], .objLoad ty (.var p') =>
    match a.cls c, capFieldTy? P b c k with
    | some (.obj (.agg cs)), some _ =>
      match cs.get? k with
      | some ck =>
        if k' = k ∧ k < 2 ^ 256 ∧ p' = p ∧ tyMatchesClass structs Fe.Sonatina.H.sizeFuel baseTy (.agg cs) = true ∧
            tyMatchesClass structs Fe.Sonatina.H.sizeFuel ty ck = true ∧ ck.byteSize.any (· > 0) = true ∧
            valClass P b v = some ck ∧ v < b.values.size ∧ p ∉ a.dU ∧ x ∉ a.dU ∧ x ≠ p ∧
            valIs r c (some o) = true ∧ valIs r v (some (.var x)) = true then
          some { a with dN := (v, ck) :: a.dN, dU := x :: p :: a.dU }
        else none
      | none => none
    | _, _ => none
  | _, _, _, _, _, _ => none

/-- Dispatcher for object-held cell and `CodePtr` templates. -/
def objOk (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (r : FnRec) (a : Abs)
    (st : Statement) : List HStmt → Option Abs
  | [] =>
    match st.kind with
    | .define v (.pointerCast u dst) => ptrCast0Ok P b r a v u dst
    | .define v (.makeView place _) => objRef0Ok P b r a v place
    | .define v (.borrow place _ _) => objRef0Ok P b r a v place
    | _ => none
  | [i] =>
    match st.kind with
    | .define v (.load place _) =>
      match codeLoad1Ok P b r a v place i with
      | some a' => some a'
      | none =>
        match codeRoot1Ok P b r a v place i with
        | some a' => some a'
        | none => objLoad1Ok structs P b r a v place i
    | .define v (.makeView place _) => objProj1Ok structs P b r a v place i
    | .define v (.borrow place _ _) => objProj1Ok structs P b r a v place i
    | _ => none
  | [i1, i2] =>
    match st.kind with
    | .define v (.load place _) => objLoad2Ok structs P b r a v place i1 i2
    | _ => none
  | _ => none

/-! ## Layout, `tyMatchesClass`, `LoadAt`, and `partAt` lemmas -/

section Layout

private theorem foldlM_sizeOf_mono {structs : List (String × List Fe.Sonatina.Ty)} {f1 f2 : Nat}
    (hle : f1 ≤ f2)
    (ih : ∀ t n, Fe.Sonatina.H.sizeOf structs f1 t = some n → Fe.Sonatina.H.sizeOf structs f2 t = some n) :
    ∀ (ts : List Fe.Sonatina.Ty) (acc n : Nat),
      ts.foldlM (fun a t => (a + ·) <$> Fe.Sonatina.H.sizeOf structs f1 t) acc = some n →
      ts.foldlM (fun a t => (a + ·) <$> Fe.Sonatina.H.sizeOf structs f2 t) acc = some n
  | [], _, _, h => h
  | t :: ts, acc, n, h => by
    simp only [List.foldlM_cons] at h ⊢
    cases ht : Fe.Sonatina.H.sizeOf structs f1 t with
    | none => simp [ht] at h
    | some m =>
      rw [ht] at h
      simp only [Option.map_eq_map, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
      rw [ih t m ht]
      simp only [Option.map_eq_map, Option.map_some, Option.bind_eq_bind, Option.bind_some]
      exact foldlM_sizeOf_mono hle ih ts (acc + m) n h

theorem sizeOf_mono_fuel (structs : List (String × List Fe.Sonatina.Ty)) :
    ∀ {f1 f2 : Nat}, f1 ≤ f2 → ∀ ty n,
      Fe.Sonatina.H.sizeOf structs f1 ty = some n → Fe.Sonatina.H.sizeOf structs f2 ty = some n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 _ ty n h
    cases ty <;> cases f2 <;> simp [Fe.Sonatina.H.sizeOf] at h ⊢ <;> exact h
  | succ f1 ih =>
    intro f2 hle ty n h
    cases f2 with
    | zero => omega
    | succ f2 =>
      have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
      cases ty with
      | int _ | ptr _ | objRef _ | unit | constRef _ =>
        simp [Fe.Sonatina.H.sizeOf] at h ⊢; try exact h
      | array elem len =>
        simp only [Fe.Sonatina.H.sizeOf, Option.map_eq_some_iff] at h ⊢
        obtain ⟨m, hm, rfl⟩ := h
        exact ⟨m, ih hle' elem m hm, rfl⟩
      | struct name =>
        simp only [Fe.Sonatina.H.sizeOf] at h ⊢
        cases hlu : structs.lookup name with
        | none => simp [hlu] at h
        | some fields =>
          simp only [hlu, Option.bind_eq_bind, Option.bind_some] at h ⊢
          exact foldlM_sizeOf_mono hle' (fun t m ht => ih hle' t m ht) fields 0 n h
      | enum name =>
        simp only [Fe.Sonatina.H.sizeOf] at h ⊢
        cases he : Fe.Sonatina.H.enumEntry structs name with
        | none => simp [he] at h
        | some p =>
          simp only [he, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h ⊢
          obtain ⟨sizes, hs, rfl⟩ := h
          refine ⟨sizes, ?_, rfl⟩
          have mapMono : ∀ (l : List Fe.Sonatina.Ty) (s : List Nat),
              l.mapM (Fe.Sonatina.H.sizeOf structs f1) = some s →
              l.mapM (Fe.Sonatina.H.sizeOf structs f2) = some s := by
            intro l
            induction l with
            | nil => intro s hs; exact hs
            | cons t ts ihm =>
              intro s hs
              simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs ⊢
              obtain ⟨m, hm, rest, hr, rfl⟩ := hs
              exact ⟨m, ih hle' t m hm, rest, ihm rest hr, rfl⟩
          exact mapMono p.2 sizes hs

theorem tyMatchesClass_hType (structs : List (String × List Fe.Sonatina.Ty)) :
    ∀ fuel ty c, tyMatchesClass structs fuel ty c = true → Fe.Sonatina.H.Ty.hType structs fuel ty = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty c h
    cases ty with
    | int bits =>
      cases c <;> simp [tyMatchesClass, Fe.Sonatina.H.Ty.hType] at h ⊢
      · exact h.2
      all_goals (subst h; decide)
    | ptr _ | objRef _ => cases c <;> simp [tyMatchesClass, Fe.Sonatina.H.Ty.hType] at h ⊢
    | _ => cases c <;> simp [tyMatchesClass] at h
  | succ fuel ih =>
    intro ty c h
    cases ty with
    | int bits =>
      cases c <;> simp [tyMatchesClass, Fe.Sonatina.H.Ty.hType] at h ⊢
      · exact h.2
      all_goals (subst h; decide)
    | ptr _ | objRef _ =>
      cases c <;> simp [tyMatchesClass, Fe.Sonatina.H.Ty.hType] at h ⊢
    | struct name =>
      cases c with
      | agg cs =>
        simp only [tyMatchesClass] at h
        cases hlu : structs.lookup name with
        | none => simp [hlu] at h
        | some tys =>
          rw [hlu] at h
          simp only [Fe.Sonatina.H.Ty.hType, hlu, List.all_eq_true]
          have go : ∀ ts fs, fieldsMatchClass structs fuel ts fs = true →
              ∀ x ∈ ts, Fe.Sonatina.H.Ty.hType structs fuel x = true := by
            intro ts
            induction ts with
            | nil => intro _ _ _ hm; cases hm
            | cons t ts' iht =>
              intro fs hf x hx
              cases fs with
              | nil => simp [fieldsMatchClass, matchFields, matchFields] at hf
              | cons c' cs' =>
                simp only [fieldsMatchClass, matchFields, Bool.and_eq_true] at hf
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ih x c' hf.1
                · exact iht cs' hf.2 x hx'
          exact go tys cs h
      | _ => simp [tyMatchesClass] at h
    | array elem len =>
      cases c with
      | agg cs =>
        simp only [tyMatchesClass, Bool.and_eq_true] at h
        simp only [Fe.Sonatina.H.Ty.hType]
        exact h.1.1
      | _ => simp [tyMatchesClass] at h
    | unit | constRef _ | enum _ =>
      cases c <;> simp [tyMatchesClass] at h

theorem tyMatchesClass_byteSize (structs : List (String × List Fe.Sonatina.Ty)) :
    ∀ fuel ty c, tyMatchesClass structs fuel ty c = true →
      ∃ sz, c.byteSize = some sz ∧ Fe.Sonatina.H.sizeOf structs fuel ty = some sz := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty c h
    cases ty <;> cases c <;> simp [tyMatchesClass, Class.byteSize, Fe.Sonatina.H.sizeOf] at h ⊢
  | succ fuel ih =>
    intro ty c h
    cases ty with
    | int _ | ptr _ | objRef _ =>
      cases c <;> simp [tyMatchesClass, Class.byteSize, Fe.Sonatina.H.sizeOf] at h ⊢
    | unit | constRef _ | enum _ =>
      cases c <;> simp [tyMatchesClass] at h
    | struct name =>
      cases c with
      | agg cs =>
        simp only [tyMatchesClass] at h
        cases hlu : structs.lookup name with
        | none => simp [hlu] at h
        | some tys =>
          rw [hlu] at h
          have go : ∀ ts fs acc, fieldsMatchClass structs fuel ts fs = true →
              ∃ sz, Fields.byteSize fs = some sz ∧
                ts.foldlM (fun a t => (a + ·) <$> Fe.Sonatina.H.sizeOf structs fuel t) acc = some (acc + sz) := by
            intro ts
            induction ts with
            | nil =>
              intro fs acc hf
              cases fs with
              | nil => exact ⟨0, rfl, by simp⟩
              | cons _ _ => simp [fieldsMatchClass, matchFields, matchFields] at hf
            | cons t ts' iht =>
              intro fs acc hf
              cases fs with
              | nil => simp [fieldsMatchClass, matchFields, matchFields] at hf
              | cons c' cs' =>
                simp only [fieldsMatchClass, matchFields, Bool.and_eq_true] at hf
                obtain ⟨s1, hcs1, hsz1⟩ := ih t c' hf.1
                obtain ⟨s2, hcs2, hsz2⟩ := iht cs' (acc + s1) hf.2
                refine ⟨s1 + s2, by simp [Fields.byteSize, hcs1, hcs2], ?_⟩
                simp only [List.foldlM_cons, hsz1, Option.map_eq_map, Option.map_some, Option.bind_eq_bind,
                  Option.bind_some]
                simpa [Nat.add_assoc] using hsz2
          obtain ⟨sz, hcs, hfold⟩ := go tys cs 0 h
          exact ⟨sz, by simpa [Class.byteSize] using hcs,
            by simp only [Fe.Sonatina.H.sizeOf, hlu, Option.bind_eq_bind, Option.bind_some]; simpa using hfold⟩
      | _ => simp [tyMatchesClass] at h
    | array elem len =>
      cases c with
      | agg cs =>
        simp only [tyMatchesClass, Bool.and_eq_true] at h
        obtain ⟨⟨_, hsz⟩, hfm⟩ := h
        obtain ⟨esz, hesz⟩ := Option.isSome_iff_exists.mp hsz
        have go : ∀ n fs, fieldsMatchClass structs fuel (List.replicate n elem) fs = true →
            Fields.byteSize fs = some (n * esz) := by
          intro n
          induction n with
          | zero =>
            intro fs hf
            cases fs with
            | nil => simp [Fields.byteSize]
            | cons _ _ => simp [List.replicate, fieldsMatchClass, matchFields] at hf
          | succ n' ihn =>
            intro fs hf
            cases fs with
            | nil => simp [List.replicate, fieldsMatchClass, matchFields] at hf
            | cons c' cs' =>
              simp only [List.replicate, fieldsMatchClass, matchFields, Bool.and_eq_true] at hf
              obtain ⟨s1, hcs1, hsz1⟩ := ih elem c' hf.1
              rw [hesz] at hsz1; cases hsz1
              simp only [Fields.byteSize, hcs1, ihn cs' hf.2, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.some.injEq]
              rw [Nat.succ_mul, Nat.add_comm]
        exact ⟨len * esz, by simpa [Class.byteSize] using go len cs hfm,
          by simp [Fe.Sonatina.H.sizeOf, hesz]⟩
      | _ => simp [tyMatchesClass] at h

private theorem state_load_ptr {st : Fe.Sonatina.H.State} {b o b' o' : Nat} {ty₁ ty₂ : Fe.Sonatina.Ty}
    (h : st.load b o ty₁ = some (.ptr b' o'))
    (hty₂ : (∃ t, ty₂ = .ptr t) ∨ (∃ t, ty₂ = .objRef t) ∨ ty₂ = .int 256) :
    st.load b o ty₂ = some (.ptr b' o') := by
  unfold Fe.Sonatina.H.State.load at h ⊢
  dsimp only at h ⊢
  cases hm : (st.cellsAt b o 32).mapM (fun c : MByte => c.val? st.addrOf) with
  | none => simp [hm] at h
  | some bs =>
    simp only [hm] at h ⊢
    cases hfr : Fe.Sonatina.H.fragsOf (st.cellsAt b o 32) with
    | none =>
      simp only [hfr] at h
      cases ty₁ <;> simp at h
    | some p =>
      obtain ⟨b1, o1⟩ := p
      simp only [hfr] at h ⊢
      have hres : (b1, o1) = (b', o') ∧ o' < 2 ^ 256 := by
        cases ty₁ with
        | int n =>
          by_cases h256 : n = 256
          · subst h256; simp at h; obtain ⟨hlt, h1, h2⟩ := h; exact ⟨Prod.ext h1 h2, h2 ▸ hlt⟩
          · simp [h256] at h
        | ptr _ | objRef _ =>
          simp at h; obtain ⟨hlt, h1, h2⟩ := h; exact ⟨Prod.ext h1 h2, h2 ▸ hlt⟩
        | _ => simp at h
      obtain ⟨heq, hlt⟩ := hres
      cases heq
      rcases hty₂ with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl <;> simp only [hlt, ↓reduceIte]

private theorem loadTy_foldlM_cons {structs : List (String × List Fe.Sonatina.Ty)}
    {st : Fe.Sonatina.H.State} {b fuel o : Nat} {t : Fe.Sonatina.Ty} {ts : List Fe.Sonatina.Ty}
    {acc : List Fe.Sonatina.H.Val × Nat} {res : List Fe.Sonatina.H.Val × Nat}
    (h : (t :: ts).foldlM (fun (a : List Fe.Sonatina.H.Val × Nat) ty => do
      let (v, m) ← st.loadTy structs b fuel (o + a.2) ty
      return (a.1 ++ [v], a.2 + m)) acc = some res) :
    ∃ v m, st.loadTy structs b fuel (o + acc.2) t = some (v, m) ∧
      ts.foldlM (fun (a : List Fe.Sonatina.H.Val × Nat) ty => do
        let (v, m) ← st.loadTy structs b fuel (o + a.2) ty
        return (a.1 ++ [v], a.2 + m)) (acc.1 ++ [v], acc.2 + m) = some res := by
  simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a', ⟨⟨v, m⟩, hld, rfl⟩, hrest⟩ := h
  exact ⟨v, m, hld, hrest⟩

private theorem loadTy_foldlM_shift {structs : List (String × List Fe.Sonatina.Ty)}
    {st : Fe.Sonatina.H.State} {b fuel : Nat} :
    ∀ (ts : List Fe.Sonatina.Ty) (o : Nat) (vs0 vs1 : List Fe.Sonatina.H.Val) (n0 n1 : Nat),
      ts.foldlM (fun (a : List Fe.Sonatina.H.Val × Nat) ty => do
        let (v, m) ← st.loadTy structs b fuel (o + a.2) ty
        return (a.1 ++ [v], a.2 + m)) (vs0, n0) = some (vs1, n1) →
      ∃ vs' m', vs1 = vs0 ++ vs' ∧ n1 = n0 + m' ∧ vs'.length = ts.length := by
  intro ts
  induction ts with
  | nil =>
    intro o vs0 vs1 n0 n1 h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], 0, by simp, by simp, rfl⟩
  | cons t ts ih =>
    intro o vs0 vs1 n0 n1 h
    obtain ⟨v, m, _, hrest⟩ := loadTy_foldlM_cons h
    obtain ⟨vs', m', hvs, hn, hlen⟩ := ih o (vs0 ++ [v]) vs1 (n0 + m) n1 hrest
    exact ⟨v :: vs', m + m', by rw [hvs]; simp, by omega, by simp [hlen]⟩

/-- Scalar cases shared between `fuel₁ = 0` and `fuel₁ + 1` in `tyMatchesClass_loadTy`. -/
private theorem tyMatchesClass_loadTy_scalar {G : W} {s : InterpState} {st : Fe.Sonatina.H.State} {b : Nat}
    {structs₁ structs₂ : List (String × List Fe.Sonatina.Ty)}
    {fuel₁ fuel₂ o m : Nat} {ty₁ ty₂ : Fe.Sonatina.Ty} {c : Class} {v : Value} {hv : Fe.Sonatina.H.Val}
    (hnotAgg : ∀ cs, c ≠ .agg cs)
    (hm₁ : tyMatchesClass structs₁ fuel₁ ty₁ c = true)
    (hm₂ : tyMatchesClass structs₂ fuel₂ ty₂ c = true)
    (hvr : ValRel G s c v (some hv))
    (hld : st.loadTy structs₁ b fuel₁ o ty₁ = some (hv, m)) :
    c.byteSize = some m ∧ st.loadTy structs₂ b fuel₂ o ty₂ = some (hv, m) := by
  cases fuel₁ <;> cases fuel₂ <;> cases c with
  | agg cs => exact absurd rfl (hnotAgg cs)
  | word bits sg =>
    cases ty₁ <;> simp [tyMatchesClass] at hm₁
    cases ty₂ <;> simp [tyMatchesClass] at hm₂
    obtain ⟨rfl, -⟩ := hm₁; obtain ⟨rfl, -⟩ := hm₂
    simp only [Fe.Sonatina.H.State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at hld
    obtain ⟨hv', hload, rfl, rfl⟩ := hld
    exact ⟨rfl, by simp [Fe.Sonatina.H.State.loadTy, hload]⟩
  | stateRef sp =>
    cases ty₁ <;> simp [tyMatchesClass] at hm₁; subst hm₁
    cases ty₂ <;> simp [tyMatchesClass] at hm₂; subst hm₂
    simp only [Fe.Sonatina.H.State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at hld
    obtain ⟨hv', hload, rfl, rfl⟩ := hld
    exact ⟨rfl, by simp [Fe.Sonatina.H.State.loadTy, hload]⟩
  | str =>
    cases ty₁ <;> simp [tyMatchesClass] at hm₁; subst hm₁
    cases ty₂ <;> simp [tyMatchesClass] at hm₂; subst hm₂
    simp only [Fe.Sonatina.H.State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at hld
    obtain ⟨hv', hload, rfl, rfl⟩ := hld
    exact ⟨rfl, by simp [Fe.Sonatina.H.State.loadTy, hload]⟩
  | statePtr sp =>
    cases ty₁ <;> simp [tyMatchesClass] at hm₁; subst hm₁
    cases ty₂ <;> simp [tyMatchesClass] at hm₂; subst hm₂
    simp only [Fe.Sonatina.H.State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at hld
    obtain ⟨hv', hload, rfl, rfl⟩ := hld
    exact ⟨rfl, by simp [Fe.Sonatina.H.State.loadTy, hload]⟩
  | laneRef sp off wd sh pt =>
    cases ty₁ <;> simp [tyMatchesClass] at hm₁; subst hm₁
    cases ty₂ <;> simp [tyMatchesClass] at hm₂; subst hm₂
    simp only [Fe.Sonatina.H.State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at hld
    obtain ⟨hv', hload, rfl, rfl⟩ := hld
    exact ⟨rfl, by simp [Fe.Sonatina.H.State.loadTy, hload]⟩
  | memWord =>
    have hptr : ∃ b' o', hv = .ptr b' o' := by
      cases v <;> cases hv <;> simp [ValRel] at hvr
      all_goals exact ⟨_, _, rfl⟩
    obtain ⟨b', o', rfl⟩ := hptr
    have hload : m = 32 ∧ st.load b o ty₁ = some (.ptr b' o') := by
      cases ty₁ <;> simp [tyMatchesClass] at hm₁
      all_goals
        simp only [Fe.Sonatina.H.State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at hld
        obtain ⟨_, hl, h1, rfl⟩ := hld; rw [h1] at hl; exact ⟨rfl, hl⟩
    obtain ⟨rfl, hload⟩ := hload
    cases ty₂ <;> simp [tyMatchesClass] at hm₂
    · subst hm₂; exact ⟨rfl, by simp [Fe.Sonatina.H.State.loadTy, state_load_ptr hload (.inr (.inr rfl))]⟩
    · exact ⟨rfl, by simp [Fe.Sonatina.H.State.loadTy, state_load_ptr hload (.inl ⟨_, rfl⟩)]⟩
  | obj oc =>
    have hptr : ∃ b' o', hv = .ptr b' o' := by
      cases v with
      | ref rr => cases rr <;> cases hv <;> simp [ValRel] at hvr; exact ⟨_, _, rfl⟩
      | _ => cases hv <;> simp [ValRel] at hvr
    obtain ⟨b', o', rfl⟩ := hptr
    have hload : m = 32 ∧ st.load b o ty₁ = some (.ptr b' o') := by
      cases ty₁ <;> simp [tyMatchesClass] at hm₁
      all_goals
        simp only [Fe.Sonatina.H.State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at hld
        obtain ⟨_, hl, h1, rfl⟩ := hld; rw [h1] at hl; exact ⟨rfl, hl⟩
    obtain ⟨rfl, hload⟩ := hload
    cases ty₂ <;> simp [tyMatchesClass] at hm₂
    · exact ⟨rfl, by simp [Fe.Sonatina.H.State.loadTy, state_load_ptr hload (.inl ⟨_, rfl⟩)]⟩
    · exact ⟨rfl, by simp [Fe.Sonatina.H.State.loadTy, state_load_ptr hload (.inr (.inl ⟨_, rfl⟩))]⟩
  | zeroRef =>
    have hptr : ∃ b' o', hv = .ptr b' o' := by
      cases v <;> cases hv <;> simp [ValRel] at hvr; exact ⟨_, _, rfl⟩
    obtain ⟨b', o', rfl⟩ := hptr
    have hload : m = 32 ∧ st.load b o ty₁ = some (.ptr b' o') := by
      cases ty₁ <;> simp [tyMatchesClass] at hm₁
      all_goals
        simp only [Fe.Sonatina.H.State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at hld
        obtain ⟨_, hl, h1, rfl⟩ := hld; rw [h1] at hl; exact ⟨rfl, hl⟩
    obtain ⟨rfl, hload⟩ := hload
    cases ty₂ <;> simp [tyMatchesClass] at hm₂
    · exact ⟨rfl, by simp [Fe.Sonatina.H.State.loadTy, state_load_ptr hload (.inl ⟨_, rfl⟩)]⟩
    · exact ⟨rfl, by simp [Fe.Sonatina.H.State.loadTy, state_load_ptr hload (.inr (.inl ⟨_, rfl⟩))]⟩
  | erased | erasedCap | snap _ | dynString | enum _ =>
    cases ty₁ <;> simp [tyMatchesClass] at hm₁

/-- `State.loadTy` on a value satisfying `ValRel` is independent of struct names and fuel as long as `tyMatchesClass`
    holds on both sides. -/
theorem tyMatchesClass_loadTy {G : W} {s : InterpState} {st : Fe.Sonatina.H.State} {b : Nat}
    {structs₁ structs₂ : List (String × List Fe.Sonatina.Ty)} :
    ∀ {fuel₁ fuel₂ o m : Nat} {ty₁ ty₂ : Fe.Sonatina.Ty} {c : Class} {v : Value} {hv : Fe.Sonatina.H.Val},
      tyMatchesClass structs₁ fuel₁ ty₁ c = true →
      tyMatchesClass structs₂ fuel₂ ty₂ c = true →
      ValRel G s c v (some hv) →
      st.loadTy structs₁ b fuel₁ o ty₁ = some (hv, m) →
      c.byteSize = some m ∧ st.loadTy structs₂ b fuel₂ o ty₂ = some (hv, m) := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ o m ty₁ ty₂ c v hv hm₁ hm₂ hvr hld
    cases c with
    | agg _ => cases ty₁ <;> simp [tyMatchesClass] at hm₁
    | _ => exact tyMatchesClass_loadTy_scalar (fun _ h => by cases h) hm₁ hm₂ hvr hld
  | succ fuel₁ ih =>
    intro fuel₂ o m ty₁ ty₂ c v hv hm₁ hm₂ hvr hld
    cases c with
    | agg cs =>
      have hagg : ∃ xs hvs, v = .agg xs ∧ hv = .agg hvs ∧ FieldsRel G s cs xs.toList hvs := by
        cases v <;> cases hv <;> simp [ValRel] at hvr
        exact ⟨_, _, rfl, rfl, hvr⟩
      obtain ⟨xs, hvs, rfl, rfl, hfr⟩ := hagg
      have hft₁ : ∃ tys₁, ty₁.fieldTys structs₁ = some tys₁ ∧ fieldsMatchClass structs₁ fuel₁ tys₁ cs = true := by
        cases ty₁ with
        | struct name =>
          simp only [tyMatchesClass] at hm₁
          cases hlu : structs₁.lookup name with
          | none => simp [hlu] at hm₁
          | some tys₁ => rw [hlu] at hm₁; exact ⟨tys₁, by simp [Fe.Sonatina.Ty.fieldTys, hlu], hm₁⟩
        | array elem len =>
          simp only [tyMatchesClass, Bool.and_eq_true] at hm₁
          exact ⟨List.replicate len elem, by simp [Fe.Sonatina.Ty.fieldTys], hm₁.2⟩
        | _ => simp [tyMatchesClass] at hm₁
      have hft₂ : ∃ fuel₂' tys₂, fuel₂ = fuel₂' + 1 ∧ ty₂.fieldTys structs₂ = some tys₂ ∧
          fieldsMatchClass structs₂ fuel₂' tys₂ cs = true := by
        cases fuel₂ with
        | zero => cases ty₂ <;> simp [tyMatchesClass] at hm₂
        | succ fuel₂' =>
          cases ty₂ with
          | struct name =>
            simp only [tyMatchesClass] at hm₂
            cases hlu : structs₂.lookup name with
            | none => simp [hlu] at hm₂
            | some tys₂ => rw [hlu] at hm₂; exact ⟨fuel₂', tys₂, rfl, by simp [Fe.Sonatina.Ty.fieldTys, hlu], hm₂⟩
          | array elem len =>
            simp only [tyMatchesClass, Bool.and_eq_true] at hm₂
            exact ⟨fuel₂', List.replicate len elem, rfl, by simp [Fe.Sonatina.Ty.fieldTys], hm₂.2⟩
          | _ => simp [tyMatchesClass] at hm₂
      obtain ⟨tys₁, hft₁, hfm₁⟩ := hft₁
      obtain ⟨fuel₂', tys₂, rfl, hft₂, hfm₂⟩ := hft₂
      have hld₁ : tys₁.foldlM (fun (a : List Fe.Sonatina.H.Val × Nat) ty => do
          let (v, m) ← st.loadTy structs₁ b fuel₁ (o + a.2) ty
          return (a.1 ++ [v], a.2 + m)) ([], 0) = some (hvs, m) := by
        cases ty₁ with
        | struct _ | array _ _ =>
          simp only [Fe.Sonatina.H.State.loadTy, hft₁, Option.bind_some, Option.bind_eq_bind,
            Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
            Fe.Sonatina.H.Val.agg.injEq] at hld
          obtain ⟨⟨vs', m'⟩, hfold, rfl, rfl⟩ := hld
          exact hfold
        | _ => simp [Fe.Sonatina.Ty.fieldTys] at hft₁
      have go : ∀ ts₁ ts₂ fs xs' hvs' accVs accN o' m',
          fieldsMatchClass structs₁ fuel₁ ts₁ fs = true →
          fieldsMatchClass structs₂ fuel₂' ts₂ fs = true →
          FieldsRel G s fs xs' hvs' →
          ts₁.foldlM (fun (a : List Fe.Sonatina.H.Val × Nat) ty => do
            let (v, m) ← st.loadTy structs₁ b fuel₁ (o' + a.2) ty
            return (a.1 ++ [v], a.2 + m)) (accVs, accN) = some (accVs ++ hvs', accN + m') →
          Fields.byteSize fs = some m' ∧
          ts₂.foldlM (fun (a : List Fe.Sonatina.H.Val × Nat) ty => do
            let (v, m) ← st.loadTy structs₂ b fuel₂' (o' + a.2) ty
            return (a.1 ++ [v], a.2 + m)) (accVs, accN) = some (accVs ++ hvs', accN + m') := by
        intro ts₁
        induction ts₁ with
        | nil =>
          intro ts₂ fs xs' hvs' accVs accN o' m' h1 h2 hrel hfold
          cases fs with
          | cons _ _ => simp [fieldsMatchClass, matchFields, matchFields] at h1
          | nil =>
            cases ts₂ with
            | cons _ _ => simp [fieldsMatchClass, matchFields, matchFields] at h2
            | nil =>
              cases xs' <;> cases hvs' <;> try (simp [FieldsRel] at hrel)
              simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq, List.append_nil] at hfold
              have hm0 : m' = 0 := by omega
              subst hm0
              exact ⟨rfl, by simp⟩
        | cons t₁ ts₁' iht =>
          intro ts₂ fs xs' hvs' accVs accN o' m' h1 h2 hrel hfold
          cases fs with
          | nil => simp [fieldsMatchClass, matchFields, matchFields] at h1
          | cons c' cs' =>
            cases ts₂ with
            | nil => simp [fieldsMatchClass, matchFields, matchFields] at h2
            | cons t₂ ts₂' =>
              cases xs' with
              | nil => simp [FieldsRel] at hrel
              | cons x' xs'' =>
                cases hvs' with
                | nil => simp [FieldsRel] at hrel
                | cons hv' hvs'' =>
                  simp only [fieldsMatchClass, matchFields, Bool.and_eq_true] at h1 h2
                  obtain ⟨hvr', hfr'⟩ := hrel
                  obtain ⟨v1, m1, hld1, hrest1⟩ := loadTy_foldlM_cons hfold
                  obtain ⟨vsRest, mRest, hvsEq, hnEq, _⟩ := loadTy_foldlM_shift ts₁' o' (accVs ++ [v1])
                    (accVs ++ hv' :: hvs'') (accN + m1) (accN + m') hrest1
                  have hv1eq : v1 = hv' ∧ vsRest = hvs'' := by
                    have hcat : accVs ++ (v1 :: vsRest) = accVs ++ (hv' :: hvs'') := by
                      simpa [List.append_assoc] using hvsEq.symm
                    exact List.cons.inj (List.append_cancel_left hcat)
                  obtain ⟨rfl, rfl⟩ := hv1eq
                  obtain ⟨hc1, hld2⟩ := ih h1.1 h2.1 hvr' hld1
                  have hrest1' : ts₁'.foldlM (fun (a : List Fe.Sonatina.H.Val × Nat) ty => do
                      let (v, m) ← st.loadTy structs₁ b fuel₁ (o' + a.2) ty
                      return (a.1 ++ [v], a.2 + m)) (accVs ++ [v1], accN + m1) =
                      some ((accVs ++ [v1]) ++ vsRest, (accN + m1) + mRest) := by
                    simpa [List.append_assoc, hnEq] using hrest1
                  obtain ⟨hcs, hfold2⟩ := iht ts₂' cs' xs'' vsRest (accVs ++ [v1]) (accN + m1) o' mRest
                    h1.2 h2.2 hfr' hrest1'
                  have hmEq : m' = m1 + mRest := by omega
                  subst hmEq
                  refine ⟨by simp [Fields.byteSize, hc1, hcs], ?_⟩
                  simp only [List.foldlM_cons, hld2, Option.bind_eq_bind, Option.bind_some]
                  simpa [List.append_assoc, Nat.add_assoc] using hfold2
      obtain ⟨hcs, hfold2⟩ := go tys₁ tys₂ cs xs.toList hvs [] 0 o m hfm₁ hfm₂ hfr (by simpa using hld₁)
      refine ⟨by simpa [Class.byteSize] using hcs, ?_⟩
      have hfold2' : tys₂.foldlM (fun (acc : List Fe.Sonatina.H.Val × Nat) t =>
          (st.loadTy structs₂ b fuel₂' (o + acc.2) t).bind fun x =>
            some (acc.1 ++ [x.1], acc.2 + x.2)) ([], 0) = some (hvs, m) := by
        simpa [Option.bind_eq_bind, Option.pure_def] using hfold2
      cases ty₂ with
      | struct _ | array _ _ =>
        unfold Fe.Sonatina.H.State.loadTy
        simp only [hft₂, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [hfold2']; rfl
      | _ => simp [Fe.Sonatina.Ty.fieldTys] at hft₂
    | _ => exact tyMatchesClass_loadTy_scalar (fun _ h => by cases h) hm₁ hm₂ hvr hld

/-- Extracting a single field's type, offset, and size from a `tyMatchesClass` aggregate. -/
theorem tyMatchesClass_field {structs : List (String × List Fe.Sonatina.Ty)} {fuel : Nat}
    {ty : Fe.Sonatina.Ty} {cs : Fields} {k : Nat} {ck : Class}
    (hm : tyMatchesClass structs fuel ty (.agg cs) = true) (hget : cs.get? k = some ck)
    (hfle : fuel ≤ Fe.Sonatina.H.sizeFuel) :
    ∃ fuel' fields fty off csz fsz,
      fuel = fuel' + 1 ∧
      ty.fieldTys structs = some fields ∧
      fieldsMatchClass structs fuel' fields cs = true ∧
      fields[k]? = some fty ∧
      tyMatchesClass structs fuel' fty ck = true ∧
      cs.prefixSize k = some off ∧
      ck.byteSize = some csz ∧
      Fields.byteSize cs = some fsz ∧
      off + csz ≤ fsz ∧
      (fields.take k).foldlM (fun acc t => (acc + ·) <$> Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel t) 0 =
        some off := by
  have hft : ∃ fuel' fields, fuel = fuel' + 1 ∧ ty.fieldTys structs = some fields ∧
      fieldsMatchClass structs fuel' fields cs = true := by
    cases fuel with
    | zero => cases ty <;> simp [tyMatchesClass] at hm
    | succ fuel' =>
      cases ty with
      | struct name =>
        simp only [tyMatchesClass] at hm
        cases hlu : structs.lookup name with
        | none => simp [hlu] at hm
        | some fields => rw [hlu] at hm; exact ⟨fuel', fields, rfl, by simp [Fe.Sonatina.Ty.fieldTys, hlu], hm⟩
      | array elem len =>
        simp only [tyMatchesClass, Bool.and_eq_true] at hm
        exact ⟨fuel', List.replicate len elem, rfl, by simp [Fe.Sonatina.Ty.fieldTys], hm.2⟩
      | _ => simp [tyMatchesClass] at hm
  obtain ⟨fuel', fields, rfl, hft, hfm⟩ := hft
  have hfle' : fuel' ≤ Fe.Sonatina.H.sizeFuel := by omega
  have remSize : ∀ ts fs, fieldsMatchClass structs fuel' ts fs = true → ∃ sr, Fields.byteSize fs = some sr := by
    intro ts
    induction ts with
    | nil =>
      intro fs hf
      cases fs with
      | nil => exact ⟨0, rfl⟩
      | cons _ _ => simp [fieldsMatchClass, matchFields, matchFields] at hf
    | cons t ts' iht =>
      intro fs hf
      cases fs with
      | nil => simp [fieldsMatchClass, matchFields, matchFields] at hf
      | cons c' cs' =>
        simp only [fieldsMatchClass, matchFields, Bool.and_eq_true] at hf
        obtain ⟨sa, hsa, _⟩ := tyMatchesClass_byteSize structs fuel' t c' hf.1
        obtain ⟨sb, hsb⟩ := iht cs' hf.2
        exact ⟨sa + sb, by simp [Fields.byteSize, hsa, hsb]⟩
  have go : ∀ ts fs j acc,
      fieldsMatchClass structs fuel' ts fs = true →
      fs.get? j = some ck →
      ∃ fty off csz fsz,
        ts[j]? = some fty ∧
        tyMatchesClass structs fuel' fty ck = true ∧
        fs.prefixSize j = some off ∧
        ck.byteSize = some csz ∧
        Fields.byteSize fs = some fsz ∧
        off + csz ≤ fsz ∧
        (ts.take j).foldlM (fun a t => (a + ·) <$> Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel t) acc =
          some (acc + off) := by
    intro ts
    induction ts with
    | nil =>
      intro fs j _ hf hg
      cases fs with
      | nil => cases j <;> simp [Fields.get?] at hg
      | cons _ _ => simp [fieldsMatchClass, matchFields, matchFields] at hf
    | cons t ts' ih =>
      intro fs j acc hf hg
      cases fs with
      | nil => simp [fieldsMatchClass, matchFields, matchFields] at hf
      | cons c' cs' =>
        simp only [fieldsMatchClass, matchFields, Bool.and_eq_true] at hf
        obtain ⟨s1, hcs1, hsz1⟩ := tyMatchesClass_byteSize structs fuel' t c' hf.1
        have hsz1' : Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel t = some s1 :=
          sizeOf_mono_fuel structs hfle' t s1 hsz1
        cases j with
        | zero =>
          simp only [Fields.get?, Option.some.injEq] at hg
          subst hg
          obtain ⟨sr, hsr⟩ := remSize ts' cs' hf.2
          refine ⟨t, 0, s1, s1 + sr, rfl, hf.1, rfl, hcs1, by simp [Fields.byteSize, hcs1, hsr], by omega, by simp⟩
        | succ j' =>
          simp only [Fields.get?] at hg
          obtain ⟨fty, off, csz, fsz, htk, hmf, hpre, hck, hfsz, hle, hfold⟩ := ih cs' j' (acc + s1) hf.2 hg
          refine ⟨fty, s1 + off, csz, s1 + fsz, htk, hmf, by simp [Fields.prefixSize, hcs1, hpre], hck,
            by simp [Fields.byteSize, hcs1, hfsz], by omega, ?_⟩
          simp only [List.take_succ_cons, List.foldlM_cons, hsz1', Option.map_eq_map, Option.map_some,
            Option.bind_eq_bind, Option.bind_some]
          simpa [Nat.add_assoc] using hfold
  obtain ⟨fty, off, csz, fsz, hfk, hmf, hpre, hck, hfsz, hle, hfold⟩ := go fields cs k 0 hfm hget
  exact ⟨fuel', fields, fty, off, csz, fsz, rfl, hft, hfm, hfk, hmf, hpre, hck, hfsz, hle, by simpa using hfold⟩

private theorem foldlM_replicate_sizeOf {structs : List (String × List Fe.Sonatina.Ty)}
    {elem : Fe.Sonatina.Ty} {esz : Nat} (hesz : Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel elem = some esz) :
    ∀ n acc, (List.replicate n elem).foldlM
      (fun a t => (a + ·) <$> Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel t) acc =
      some (acc + n * esz)
  | 0, acc => by simp
  | n + 1, acc => by
    rw [List.replicate_succ, List.foldlM_cons]
    have hstep : ((acc + ·) <$> Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel elem) = some (acc + esz) := by
      simp [hesz]
    rw [hstep, Option.bind_eq_bind, Option.bind_some, foldlM_replicate_sizeOf hesz n (acc + esz)]
    congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm esz (n * esz)]

/-- `gepOffset` for `obj.proj` on any `baseTy` matching `.agg cs`. -/
theorem tyMatchesClass_gepOffset {structs : List (String × List Fe.Sonatina.Ty)}
    {word : Fe.Sonatina.H.Val → Nat} (hw0 : word (.int 256 0) = 0) (hwk : word (.int 256 k) = k)
    {baseTy : Fe.Sonatina.Ty} {cs : Fields} {ck : Class} {off : Nat}
    (hm : tyMatchesClass structs Fe.Sonatina.H.sizeFuel baseTy (.agg cs) = true)
    (hget : cs.get? k = some ck) (hpre : cs.prefixSize k = some off) :
    Fe.Sonatina.H.gepOffset structs word (.ptr baseTy) [.int 256 0, .int 256 k] = some off := by
  obtain ⟨bsz, _, hbsz⟩ := tyMatchesClass_byteSize structs Fe.Sonatina.H.sizeFuel baseTy (.agg cs) hm
  obtain ⟨fuel', fields, fty, off', _, _, hfeq, hft, _, hfk, _, hpre', _, _, _, hfold⟩ :=
    tyMatchesClass_field hm hget (Nat.le_refl _)
  rw [hpre] at hpre'; cases hpre'
  cases baseTy with
  | struct name =>
    simp only [Fe.Sonatina.Ty.fieldTys] at hft
    simp only [Fe.Sonatina.H.gepOffset, hbsz, hft, hwk, hfk, hfold, hw0, Nat.zero_mul, Nat.zero_add,
      Nat.add_zero, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | array elem len =>
    have hms : tyMatchesClass structs (fuel' + 1) (.array elem len) (.agg cs) = true := hfeq ▸ hm
    simp only [tyMatchesClass, Bool.and_eq_true] at hms
    obtain ⟨esz, hesz⟩ := Option.isSome_iff_exists.mp hms.1.2
    have hesz' : Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel elem = some esz :=
      sizeOf_mono_fuel structs (by omega) elem esz hesz
    have hoff : off = k * esz := by
      simp only [Fe.Sonatina.Ty.fieldTys, Option.some.injEq] at hft
      subst hft
      have hkl : k < len := by
        have := List.getElem?_eq_some_iff.mp hfk
        simpa [List.length_replicate] using this.1
      rw [List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hkl)] at hfold
      rw [foldlM_replicate_sizeOf hesz' k 0, Nat.zero_add, Option.some.injEq] at hfold
      exact hfold.symm
    simp only [Fe.Sonatina.H.gepOffset, hbsz, hesz', hw0, hwk, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, hoff]
  | _ => simp [Fe.Sonatina.Ty.fieldTys] at hft

/-- Extracting field `k` from a `loadTy` of an aggregate. -/
private theorem loadTy_field {structs : List (String × List Fe.Sonatina.Ty)} {st : Fe.Sonatina.H.State}
    {b fuel fuel' o m k : Nat} {ty fty : Fe.Sonatina.Ty} {cs : Fields} {ck : Class} {xs : Array Value}
    {hvs : List Fe.Sonatina.H.Val} {fields : List Fe.Sonatina.Ty} {off : Nat} {G : W} {s : InterpState}
    (hfeq : fuel = fuel' + 1)
    (hft : ty.fieldTys structs = some fields)
    (hfm : fieldsMatchClass structs fuel' fields cs = true)
    (hget : cs.get? k = some ck)
    (hfk : fields[k]? = some fty)
    (hpre : cs.prefixSize k = some off)
    (hfr : FieldsRel G s cs xs.toList hvs)
    (hld : st.loadTy structs b fuel o ty = some (.agg hvs, m)) :
    ∃ xk hvk csz, xs[k]? = some xk ∧ ValRel G s ck xk (some hvk) ∧
      ck.byteSize = some csz ∧ st.loadTy structs b fuel' (o + off) fty = some (hvk, csz) := by
  subst hfeq
  have hfold : fields.foldlM (fun (a : List Fe.Sonatina.H.Val × Nat) t => do
      let (v, m') ← st.loadTy structs b fuel' (o + a.2) t
      return (a.1 ++ [v], a.2 + m')) ([], 0) = some (hvs, m) := by
    cases ty with
    | struct _ | array _ _ =>
      simp only [Fe.Sonatina.H.State.loadTy, hft, Option.bind_some, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
        Fe.Sonatina.H.Val.agg.injEq] at hld
      obtain ⟨⟨vs', m'⟩, hf, rfl, rfl⟩ := hld
      exact hf
    | _ => simp [Fe.Sonatina.Ty.fieldTys] at hft
  have go : ∀ ts fs xs' hvs' j accVs accN m' off',
      fieldsMatchClass structs fuel' ts fs = true →
      fs.get? j = some ck →
      ts[j]? = some fty →
      fs.prefixSize j = some off' →
      FieldsRel G s fs xs' hvs' →
      ts.foldlM (fun (a : List Fe.Sonatina.H.Val × Nat) t => do
        let (v, m'') ← st.loadTy structs b fuel' (o + a.2) t
        return (a.1 ++ [v], a.2 + m'')) (accVs, accN) = some (accVs ++ hvs', accN + m') →
      ∃ xk hvk csz, xs'[j]? = some xk ∧ ValRel G s ck xk (some hvk) ∧
        ck.byteSize = some csz ∧ st.loadTy structs b fuel' (o + accN + off') fty = some (hvk, csz) := by
    intro ts
    induction ts with
    | nil =>
      intro fs _ _ j _ _ _ _ h1 hg
      cases fs with
      | nil => cases j <;> simp [Fields.get?] at hg
      | cons _ _ => simp [fieldsMatchClass, matchFields, matchFields] at h1
    | cons t ts' ih =>
      intro fs xs' hvs' j accVs accN m' off' h1 hg htk hpr hrel hf
      cases fs with
      | nil => simp [fieldsMatchClass, matchFields, matchFields] at h1
      | cons c' cs' =>
        cases xs' with
        | nil => simp [FieldsRel] at hrel
        | cons x' xs'' =>
          cases hvs' with
          | nil => simp [FieldsRel] at hrel
          | cons hv' hvs'' =>
            simp only [fieldsMatchClass, matchFields, Bool.and_eq_true] at h1
            obtain ⟨hvr', hfr'⟩ := hrel
            obtain ⟨v1, m1, hld1, hrest1⟩ := loadTy_foldlM_cons hf
            obtain ⟨vsRest, mRest, hvsEq, hnEq, _⟩ := loadTy_foldlM_shift ts' o (accVs ++ [v1])
              (accVs ++ hv' :: hvs'') (accN + m1) (accN + m') hrest1
            have hv1eq : v1 = hv' ∧ vsRest = hvs'' := by
              have hcat : accVs ++ (v1 :: vsRest) = accVs ++ (hv' :: hvs'') := by
                simpa [List.append_assoc] using hvsEq.symm
              exact List.cons.inj (List.append_cancel_left hcat)
            obtain ⟨rfl, rfl⟩ := hv1eq
            obtain ⟨hc1, _⟩ := tyMatchesClass_loadTy h1.1 h1.1 hvr' hld1
            cases j with
            | zero =>
              simp only [Fields.get?, Option.some.injEq] at hg; subst hg
              simp only [List.getElem?_cons_zero, Option.some.injEq] at htk; subst htk
              simp only [Fields.prefixSize, Option.some.injEq] at hpr; subst hpr
              exact ⟨x', v1, m1, rfl, hvr', hc1, by simpa using hld1⟩
            | succ j' =>
              simp only [Fields.get?] at hg
              simp only [List.getElem?_cons_succ] at htk
              simp only [Fields.prefixSize, hc1, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hpr
              obtain ⟨off'', hpr', rfl⟩ := hpr
              have hrest1' : ts'.foldlM (fun (a : List Fe.Sonatina.H.Val × Nat) t => do
                  let (v, m'') ← st.loadTy structs b fuel' (o + a.2) t
                  return (a.1 ++ [v], a.2 + m'')) (accVs ++ [v1], accN + m1) =
                  some ((accVs ++ [v1]) ++ vsRest, (accN + m1) + mRest) := by
                simpa [List.append_assoc, hnEq] using hrest1
              obtain ⟨xk, hvk, csz, hxk, hvkRel, hcsz, hldk⟩ :=
                ih cs' xs'' vsRest j' (accVs ++ [v1]) (accN + m1) mRest off'' h1.2 hg htk hpr' hfr' hrest1'
              exact ⟨xk, hvk, csz, hxk, hvkRel, hcsz, by simpa [Nat.add_assoc] using hldk⟩
  obtain ⟨xk, hvk, csz, hxk, hvkRel, hcsz, hldk⟩ :=
    go fields cs xs.toList hvs k [] 0 m off hfm hget hfk hpre hfr (by simpa using hfold)
  exact ⟨xk, hvk, csz, by simpa using hxk, hvkRel, hcsz, by simpa using hldk⟩

/-- Full characterization of `partAt` along any path inside a `tyMatchesClass` object:
    yields the sub-type, byte size, bounds inside the root, `loadTy` projection from any base offset `o0`,
    and appending `.field k`. -/
theorem partAt_info {G : W} {s : InterpState} {st : Fe.Sonatina.H.State} {b : Nat}
    {structs : List (String × List Fe.Sonatina.Ty)} :
    ∀ (path : List CellStep) {fuel : Nat} {c c' : Class} {ty : Fe.Sonatina.Ty} {o : Nat},
      fuel ≤ Fe.Sonatina.H.sizeFuel →
      tyMatchesClass structs fuel ty c = true →
      partAt structs c ty path = some (c', o) →
      ∃ fuel' ty' sz sz',
        fuel' ≤ fuel ∧
        c.byteSize = some sz ∧
        c'.byteSize = some sz' ∧
        tyMatchesClass structs fuel' ty' c' = true ∧
        o + sz' ≤ sz ∧
        (∀ o0 x hv m, ValRel G s c x (some hv) →
          st.loadTy structs b fuel o0 ty = some (hv, m) →
          ∃ x' hv', x.get path = .ok x' ∧ ValRel G s c' x' (some hv') ∧
            st.loadTy structs b fuel' (o0 + o) ty' = some (hv', sz')) ∧
        (∀ cs k ck off, c' = .agg cs → cs.get? k = some ck → cs.prefixSize k = some off →
          partAt structs c ty (path ++ [.field k]) = some (ck, o + off) ∧
          ∃ csz, ck.byteSize = some csz ∧ o + off + csz ≤ sz) := by
  intro path
  induction path with
  | nil =>
    intro fuel c c' ty o hfle hm hp
    simp only [partAt, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨sz, hsz, _⟩ := tyMatchesClass_byteSize structs fuel ty c hm
    refine ⟨fuel, ty, sz, sz, Nat.le_refl _, hsz, hsz, hm, by omega, ?_, ?_⟩
    · intro o0 x hv m hvr hld
      obtain ⟨hcm, _⟩ := tyMatchesClass_loadTy hm hm hvr hld
      rw [hsz] at hcm; cases hcm
      exact ⟨x, hv, rfl, hvr, by simpa using hld⟩
    · intro cs k ck off rfl hget hpre
      obtain ⟨fuel', fields, fty, off', csz, fsz, hfeq, hft, _, hfk, _, hpre', hck, hfsz, hle, hfold⟩ :=
        tyMatchesClass_field hm hget hfle
      rw [hpre] at hpre'; cases hpre'
      simp only [Class.byteSize] at hsz; rw [hfsz] at hsz; cases hsz
      refine ⟨?_, csz, hck, by omega⟩
      simp only [List.nil_append, partAt, hget, hft, hfk, hfold, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Nat.add_zero, Nat.zero_add]
  | cons step rest ih =>
    intro fuel c c' ty o hfle hm hp
    cases step with
    | field k =>
      cases c with
      | agg cs =>
        simp only [partAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at hp
        obtain ⟨c1, hget, fields, hft, fty, hfk, off1, hfold, ⟨c2, off2⟩, hpart, rfl, rfl⟩ := hp
        obtain ⟨fuel1, fields', fty', off1', sz1, fsz, hfeq, hft', hfm1, hfk', hm1, hpre1, hsz1, hfsz, hle1, hfold'⟩ :=
          tyMatchesClass_field hm hget hfle
        rw [hft] at hft'; cases hft'
        rw [hfk] at hfk'; cases hfk'
        rw [hfold] at hfold'; cases hfold'
        obtain ⟨fuel', ty', sz1', sz', hfle', hsz1'', hsz', hm', hle2, hload, happ⟩ :=
          ih (fuel := fuel1) (by omega) hm1 hpart
        rw [hsz1] at hsz1''; cases hsz1''
        refine ⟨fuel', ty', fsz, sz', by omega, by simpa [Class.byteSize] using hfsz, hsz', hm', by omega, ?_, ?_⟩
        · intro o0 x hv m hvr hld
          have hagg : ∃ xs hvs, x = .agg xs ∧ hv = .agg hvs ∧ FieldsRel G s cs xs.toList hvs := by
            cases x <;> cases hv <;> simp [ValRel] at hvr
            exact ⟨_, _, rfl, rfl, hvr⟩
          obtain ⟨xs, hvs, rfl, rfl, hfr⟩ := hagg
          obtain ⟨xk, hvk, csz1, hxk, hvkRel, hcsz1, hldk⟩ :=
            loadTy_field hfeq hft hfm1 hget hfk hpre1 hfr hld
          obtain ⟨x', hv', hget', hvr', hld'⟩ := hload (o0 + off1) xk hvk csz1 hvkRel hldk
          exact ⟨x', hv', by simp [Value.get, hxk, hget'], hvr', by simpa [Nat.add_assoc] using hld'⟩
        · intro cs' k' ck' off' hc' hget' hpre'
          obtain ⟨hpa, csz', hck', hle'⟩ := happ cs' k' ck' off' hc' hget' hpre'
          refine ⟨?_, csz', hck', by omega⟩
          simp only [List.cons_append, partAt, hget, hft, hfk, hfold, hpa, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Nat.add_assoc]
      | _ => simp [partAt] at hp
    | index k =>
      cases c with
      | agg cs =>
        cases ty with
        | array elem len =>
          simp only [partAt] at hp
          split at hp
          · next hkl =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
              Prod.mk.injEq] at hp
            obtain ⟨c1, hget, off1, hgep, ⟨c2, off2⟩, hpart, rfl, rfl⟩ := hp
            obtain ⟨fuel1, fields', fty', off1', sz1, fsz, hfeq, hft', hfm1, hfk', hm1, hpre1, hsz1, hfsz, hle1, hfold'⟩ :=
              tyMatchesClass_field hm hget hfle
            have hftyEq : fty' = elem := by
              simp only [Fe.Sonatina.Ty.fieldTys, Option.some.injEq] at hft'
              subst hft'
              simp only [List.getElem?_replicate, hkl, ↓reduceIte, Option.some.injEq] at hfk'
              exact hfk'.symm
            have hoffEq : off1 = off1' := by
              subst hfeq
              simp only [tyMatchesClass, Bool.and_eq_true] at hm
              obtain ⟨esz, hesz⟩ := Option.isSome_iff_exists.mp hm.1.2
              have hesz' : Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel elem = some esz :=
                sizeOf_mono_fuel structs (by omega) elem esz hesz
              simp only [Fe.Sonatina.H.gepOffset, hesz', Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.some.injEq, Nat.add_zero] at hgep
              simp only [Fe.Sonatina.Ty.fieldTys, Option.some.injEq] at hft'
              subst hft'
              rw [List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hkl)] at hfold'
              rw [foldlM_replicate_sizeOf hesz' k 0, Nat.zero_add, Option.some.injEq] at hfold'
              have hw : (Fe.Sonatina.H.Val.int 256 k).word (fun _ => 0) = k := by
                simp [Fe.Sonatina.H.Val.word]
              rw [hw] at hgep
              exact hgep.symm.trans hfold'
            subst hoffEq
            rw [hftyEq] at hm1 hfk'
            obtain ⟨fuel', ty', sz1', sz', hfle', hsz1'', hsz', hm', hle2, hload, happ⟩ :=
              ih (fuel := fuel1) (by omega) hm1 hpart
            rw [hsz1] at hsz1''; cases hsz1''
            refine ⟨fuel', ty', fsz, sz', by omega, by simpa [Class.byteSize] using hfsz, hsz', hm', by omega, ?_, ?_⟩
            · intro o0 x hv m hvr hld
              have hagg : ∃ xs hvs, x = .agg xs ∧ hv = .agg hvs ∧ FieldsRel G s cs xs.toList hvs := by
                cases x <;> cases hv <;> simp [ValRel] at hvr
                exact ⟨_, _, rfl, rfl, hvr⟩
              obtain ⟨xs, hvs, rfl, rfl, hfr⟩ := hagg
              obtain ⟨xk, hvk, csz1, hxk, hvkRel, hcsz1, hldk⟩ :=
                loadTy_field hfeq hft' hfm1 hget hfk' hpre1 hfr hld
              obtain ⟨x', hv', hget', hvr', hld'⟩ := hload (o0 + off1) xk hvk csz1 hvkRel hldk
              exact ⟨x', hv', by simp [Value.get, hxk, hget'], hvr', by simpa [Nat.add_assoc] using hld'⟩
            · intro cs' k' ck' off' hc' hget' hpre'
              obtain ⟨hpa, csz', hck', hle'⟩ := happ cs' k' ck' off' hc' hget' hpre'
              refine ⟨?_, csz', hck', by omega⟩
              simp only [List.cons_append, partAt, hkl, ↓reduceIte, hget, hgep, hpa, Option.bind_eq_bind,
                Option.bind_some, Option.pure_def, Nat.add_assoc]
          · simp at hp
        | _ => simp [partAt] at hp
      | _ => simp [partAt] at hp
    | variant _ _ => cases c <;> cases ty <;> simp [partAt] at hp

/-- If every byte in `[0, rootSz)` of block `b` satisfies `p`, then every byte in `[o, o + n)` does when
    `o + n ≤ rootSz`. -/
theorem cellsAt_subrange {st : Fe.Sonatina.H.State} {b o n rootSz : Nat} {p : MByte → Bool}
    (hall : (st.cellsAt b 0 rootSz).all p = true) (hle : o + n ≤ rootSz) :
    (st.cellsAt b o n).all p = true := by
  unfold Fe.Sonatina.H.State.cellsAt at hall ⊢
  cases hblk : st.blocks[b]? with
  | none => simp
  | some blk =>
    simp only [hblk] at hall ⊢
    simp only [List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp] at hall ⊢
    intro c k hk hc
    subst hc
    exact hall (blk.bytes.getD (o + k) (.byte 0)) (o + k) (by omega) (by rw [Nat.zero_add])

end Layout

/-! ## Spec step lemmas -/

section SpecSteps

variable (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv)

/-- 1-step spec proof for `define v = pointerCast u to dst`. -/
theorem steps_ptrCast {fr : Frame} {blk : Block} {id' v : Nat} {u : Operand} {dst : TypeId}
    {ux y : Value} {tinfo : TypeInfo} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.pointerCast u dst)⟩)
    (hu : fr.env[u.value]? = some (some ux)) (hti : P.types[dst]? = some tinfo)
    (heval : match ux, tinfo.kind with
      | .ptr p, .ptr .. => y = .ptr p
      | .ptr p, .int bits signed => y = .int ((Sem.IntTy.mk bits signed).wrap p)
      | .int n, .ptr .. => y = .ptr (n % (wordMod : Int)).toNat
      | _, _ => False)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v y).succ :: rest⟩ s w := by
  refine .single ?_
  unfold StepTo
  rw [step_atStmt P host h]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hu, pure_bind, Fold.typeInfo_eq hti]
  cases ux <;> cases htk : tinfo.kind <;> simp [htk] at heval
  all_goals
    subst heval
    simp only [pure_bind, define_eq hv, next_eq (fr := fr.setVal v _) h.flags h.block h.stmt]
    rfl

/-- 3-step spec proof for `define v = load (deref ptr) []` from `CodePtr` (`Ref.host .code addr none`),
    reading a 256-bit integer whose memory layout is 32 bytes. -/
theorem steps_codeLoad {regionLen : Nat} {creations : List (String × ByteArray)} {fr : Frame} {blk : Block}
    {id' v ptr addr : Nat} {pty : TypeId} {mode : ReadMode} {pinfo : ValueInfo} {ptinfo tyinfo : TypeInfo}
    {elem : TypeId} {sg : Bool} {ml : MemLayout} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.load ⟨.deref ptr, #[], pty⟩ mode)⟩)
    (hp : fr.env[ptr]? = some (some (.ptr addr))) (hpty : fr.body.values[ptr]? = some pinfo)
    (hpti : P.types[pinfo.ty]? = some ptinfo) (hpk : ptinfo.kind = .ptr elem .code)
    (htyi : P.types[pty]? = some tyinfo) (htyk : tyinfo.kind = .int 256 sg)
    (hml : tyinfo.memory = some ml) (hmsz : ml.size = 32)
    (hv : v < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int ((Sem.IntTy.mk 256 sg).ofPattern (bytesNat (I.code.readWithPadding addr 32))))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.host .code addr none) elem [] (.load v pty)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_
    (.step (m₁ := ⟨{ fr with work := [.define v (.int ((Sem.IntTy.mk 256 sg).ofPattern (bytesNat (I.code.readWithPadding addr 32))))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P (specHost regionLen creations) h]
    simp only [execStatement, statementWork, placeBase, Frame.value, hp, Frame.valueTy, hpty, expectSome_some,
      map_pure, pure_bind, Fold.typeInfo_eq hpti, hpk]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, loadRef]
    unfold loadBytes
    simp only [Fold.typeInfo_eq htyi, memLayout, hml, hmsz, expectSome_some, pure_bind, bytesRead, htyk,
      specHost_codeRead]
    rfl
  · exact stepTo_define P (specHost regionLen creations) I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- 3-step spec proof for `define v = load (root k) []` of a root in the code (`Ref.host .code addr none`), a 256-bit
    integer whose memory layout is 32 bytes. -/
theorem steps_codeRoot {regionLen : Nat} {creations : List (String × ByteArray)} {fr : Frame} {blk : Block}
    {id' v k addr : Nat} {pty : TypeId} {mode : ReadMode} {info : RootInfo} {tyinfo : TypeInfo}
    {sg : Bool} {ml : MemLayout} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.load ⟨.root k, #[], pty⟩ mode)⟩)
    (hk : fr.body.roots[k]? = some info) (hp : fr.roots[k]? = some (some (.host .code addr none)))
    (htyi : P.types[pty]? = some tyinfo) (htyk : tyinfo.kind = .int 256 sg)
    (hml : tyinfo.memory = some ml) (hmsz : ml.size = 32) (hv : v < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int ((Sem.IntTy.mk 256 sg).ofPattern (bytesNat (I.code.readWithPadding addr 32))))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.host .code addr none) info.ty [] (.load v pty)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_
    (.step (m₁ := ⟨{ fr with work := [.define v (.int ((Sem.IntTy.mk 256 sg).ofPattern (bytesNat (I.code.readWithPadding addr 32))))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P (specHost regionLen creations) h]
    simp only [execStatement, statementWork, placeBase, hk, hp, expectSome_some, pure_bind, pinRef]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, loadRef]
    unfold loadBytes
    simp only [Fold.typeInfo_eq htyi, memLayout, hml, hmsz, expectSome_some, pure_bind, bytesRead, htyk,
      specHost_codeRead]
    rfl
  · exact stepTo_define P (specHost regionLen creations) I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- 3-step spec proof for `define v = borrow (capabilityTarget c) [.field k]` on a cell reference. -/
theorem steps_capBorrow1 {fr : Frame} {blk : Block} {id' v c cid k : Nat} {p : List CellStep} {pty : TypeId}
    {kind : BorrowKind} {prov : Option AddressSpace} {cinfo : ValueInfo} {tinfo Tinfo : TypeInfo}
    {ckind : CapabilityKind} {T part : TypeId} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.borrow ⟨.capabilityTarget c, #[.field k], pty⟩ kind prov)⟩)
    (hc : fr.env[c]? = some (some (.ref (.cell cid p)))) (hty : fr.body.values[c]? = some cinfo)
    (hti : P.types[cinfo.ty]? = some tinfo) (hk : tinfo.kind = .capability ckind T)
    (hT : P.types[T]? = some Tinfo) (hf : (fieldTys Tinfo).bind (·[k]?) = some part)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell cid (p ++ [.field k])))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.cell cid p) T [.field k] (.borrow v pty (kind == .mut))] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_
    (.step (m₁ := ⟨{ fr with work := [.define v (.ref (.cell cid (p ++ [.field k])))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, Frame.value, hc, Frame.valueTy, hty, expectSome_some,
      map_pure, pure_bind, selectAccess, Fold.typeInfo_eq hti, hk, pinRef]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep, stepTy_field hT hf,
      Fold.typeInfo_eq hT, pinRef, afterPlace, packedLane?, Bool.and_false, Bool.false_eq_true, ite_false, wholeRef]
    rfl
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- 3-step spec proof for `define v = makeView (capabilityTarget c) [.field k]` on a cell reference. -/
theorem steps_capView1 {fr : Frame} {blk : Block} {id' v c cid k : Nat} {p : List CellStep} {pty : TypeId}
    {acc : ViewAccess} {cinfo : ValueInfo} {tinfo Tinfo : TypeInfo} {ckind : CapabilityKind} {T part : TypeId}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.makeView ⟨.capabilityTarget c, #[.field k], pty⟩ acc)⟩)
    (hc : fr.env[c]? = some (some (.ref (.cell cid p)))) (hty : fr.body.values[c]? = some cinfo)
    (hti : P.types[cinfo.ty]? = some tinfo) (hk : tinfo.kind = .capability ckind T)
    (hT : P.types[T]? = some Tinfo) (hf : (fieldTys Tinfo).bind (·[k]?) = some part)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell cid (p ++ [.field k])))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.cell cid p) T [.field k] (.borrow v pty false)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_
    (.step (m₁ := ⟨{ fr with work := [.define v (.ref (.cell cid (p ++ [.field k])))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, Frame.value, hc, Frame.valueTy, hty, expectSome_some,
      map_pure, pure_bind, selectAccess, Fold.typeInfo_eq hti, hk, pinRef]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep, stepTy_field hT hf,
      Fold.typeInfo_eq hT, pinRef, afterPlace, packedLane?, Bool.and_false, Bool.false_eq_true, ite_false, wholeRef]
    rfl
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

end SpecSteps

/-! ## Unpacking lemmas & Soundness -/

section Sound

variable {P : Program} {structs : List (String × List Fe.Sonatina.Ty)} {G : W} {s : InterpState} {base : Nat}
  {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement}
  {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}

theorem capTargetTy?_some {P : Program} {b : Body} {c : ValueId} {T : TypeId}
    (h : capTargetTy? P b c = some T) :
    ∃ cinfo tinfo ckind, b.values[c]? = some cinfo ∧ P.types[cinfo.ty]? = some tinfo ∧
      tinfo.kind = .capability ckind T := by
  unfold capTargetTy? at h
  cases hci : b.values[c]? with
  | none => simp [hci] at h
  | some cinfo =>
    simp only [hci] at h
    cases hti : P.types[cinfo.ty]? with
    | none => simp [hti] at h
    | some tinfo =>
      simp only [hti] at h
      cases hk : tinfo.kind <;> simp [hk] at h
      subst h; exact ⟨cinfo, tinfo, _, rfl, hti, hk⟩

theorem capFieldTy?_some {P : Program} {b : Body} {c : ValueId} {k : Nat} {tf : TypeId × TypeId}
    (h : capFieldTy? P b c k = some tf) :
    ∃ cinfo tinfo ckind T Tinfo part,
      b.values[c]? = some cinfo ∧ P.types[cinfo.ty]? = some tinfo ∧ tinfo.kind = .capability ckind T ∧
      P.types[T]? = some Tinfo ∧ (fieldTys Tinfo).bind (·[k]?) = some part ∧ tf = (T, part) := by
  unfold capFieldTy? at h
  cases hci : b.values[c]? with
  | none => simp [hci] at h
  | some cinfo =>
    simp only [hci] at h
    cases hti : P.types[cinfo.ty]? with
    | none => simp [hti] at h
    | some tinfo =>
      simp only [hti] at h
      cases hk : tinfo.kind <;> simp [hk] at h
      case capability ckind T =>
        cases hTi : P.types[T]? with
        | none => simp [hTi] at h
        | some Tinfo =>
          simp only [hTi] at h
          cases hft : (fieldTys Tinfo).bind (·[k]?) with
          | none => simp [hft] at h
          | some part =>
            simp only [hft, Option.some.injEq] at h
            exact ⟨cinfo, tinfo, ckind, T, Tinfo, part, rfl, hti, hk, hTi, hft, h.symm⟩

private theorem int256_mod_pattern {sg : Bool} {n : Int} (hf : (Sem.IntTy.mk 256 sg).fits n = true) :
    (n % (wordMod : Int)).toNat = (Sem.IntTy.mk 256 sg).pattern n := by
  cases sg with
  | false => simp only [Sem.IntTy.fits, Sem.IntTy.pattern, Sem.wordMod, decide_eq_true_eq] at hf ⊢
  | true => simp only [Sem.IntTy.fits, Sem.IntTy.pattern, Sem.wordMod, decide_eq_true_eq] at hf ⊢

private theorem valRel_statePtr_unpack {sp : AddressSpace} {pv : Value} {hvo : Option Fe.Sonatina.H.Val}
    (h : ValRel G s (.statePtr sp) pv hvo) :
    ∃ addr, pv = .ptr addr ∧ hvo = some (.int 256 addr) ∧ addr < 2 ^ 256 := by
  cases pv with
  | ptr addr =>
    cases hvo with
    | none => simp [ValRel] at h
    | some hv =>
      cases hv with
      | int bits x =>
        simp only [ValRel] at h
        obtain ⟨-, rfl, rfl, hlt⟩ := h
        exact ⟨x, rfl, rfl, hlt⟩
      | _ => simp [ValRel] at h
  | _ => cases hvo <;> (try cases ‹Fe.Sonatina.H.Val›) <;> simp [ValRel] at h

theorem valRel_obj_unpack {C : Class} {cv : Value} {hvo : Option Fe.Sonatina.H.Val}
    (h : ValRel G s (.obj C) cv hvo) :
    ∃ cid path blk off, cv = .ref (.cell cid path) ∧ hvo = some (.ptr blk off) := by
  cases cv with
  | ref rr =>
    cases rr with
    | cell cid path =>
      cases hvo with
      | none => simp [ValRel] at h
      | some hv => cases hv <;> simp [ValRel] at h; exact ⟨cid, path, _, _, rfl, rfl⟩
    | _ => cases hvo <;> (try cases ‹Fe.Sonatina.H.Val›) <;> simp [ValRel] at h
  | _ => cases hvo <;> (try cases ‹Fe.Sonatina.H.Val›) <;> simp [ValRel] at h

private theorem objRef0Ok_some {v : ValueId} {place : IR.Place}
    (h : objRef0Ok P b r a v place = some a') :
    ∃ c pty C T, place = ⟨.capabilityTarget c, #[], pty⟩ ∧ a.cls c = some (.obj C) ∧
      capTargetTy? P b c = some T ∧ v < b.values.size ∧ valEq r v c = true ∧
      a' = { a with dN := (v, .obj C) :: a.dN } := by
  obtain ⟨pbase, ppath, pty⟩ := place
  unfold objRef0Ok at h
  cases pbase <;> try (simp at h)
  case capabilityTarget c =>
    cases hpl : ppath.toList with
    | cons _ _ => simp [hpl] at h
    | nil =>
      have hpe : ppath = #[] := by cases ppath; simp_all
      subst hpe
      cases hcc : a.cls c with
      | none => simp [hcc] at h
      | some cc =>
        cases cc <;> try (simp [hcc] at h)
        case obj C =>
          cases hct : capTargetTy? P b c with
          | none => simp [hct] at h
          | some T =>
            simp only [hct] at h
            split at h
            · next hc => cases h; exact ⟨c, pty, C, T, rfl, hcc, hct, hc.1, hc.2.2, rfl⟩
            · cases h

private theorem codeLoad1Ok_some {v : ValueId} {place : IR.Place} {i : HStmt}
    (h : codeLoad1Ok P b r a v place i = some a') :
    ∃ ptr pty x off sg, place = ⟨.deref ptr, #[], pty⟩ ∧
      i = ⟨[(x, .int 256)], .base (.evm .codeLoad [off])⟩ ∧
      a.cls ptr = some (.statePtr .code) ∧
      (b.values[ptr]?).bind (fun info => ptrSpace? P info.ty) = some .code ∧
      int256Mem32? P pty = some sg ∧ v < b.values.size ∧ x ∉ a.dU ∧
      valIs r ptr (some off) = true ∧ valIs r v (some (.var x)) = true ∧
      a' = { a with dN := (v, .word 256 sg) :: a.dN, dU := x :: a.dU } := by
  obtain ⟨pbase, ppath, pty⟩ := place
  obtain ⟨dsts, inst⟩ := i
  unfold codeLoad1Ok at h
  cases pbase <;> try (simp at h)
  case deref ptr =>
    cases hpl : ppath.toList with
    | cons _ _ => simp [hpl] at h
    | nil =>
      have hpe : ppath = #[] := by cases ppath; simp_all
      subst hpe
      cases dsts with
      | nil => simp at h
      | cons d ds =>
        cases ds with
        | cons _ _ => simp at h
        | nil =>
          obtain ⟨x, dty⟩ := d
          cases dty <;> try (simp at h)
          case int bits =>
            by_cases hb : bits = 256
            · subst hb
              cases inst <;> try (simp at h)
              case base bi =>
                cases bi <;> try (simp at h)
                case evm eop eargs =>
                  cases eop <;> try (simp at h)
                  case codeLoad =>
                    cases eargs with
                    | nil => simp at h
                    | cons off erest =>
                      cases erest with
                      | cons _ _ => simp at h
                      | nil =>
                        simp only at h
                        cases hcptr : a.cls ptr with
                        | none => simp [hcptr] at h
                        | some cp =>
                          cases cp <;> try (simp [hcptr] at h)
                          case statePtr sp =>
                            cases sp <;> try (simp at h)
                            case code =>
                              cases hps : (b.values[ptr]?).bind (fun info => ptrSpace? P info.ty) with
                              | none => simp [hps] at h
                              | some sp2 =>
                                cases sp2 <;> try (simp [hps] at h)
                                case code =>
                                  cases him : int256Mem32? P pty with
                                  | none => simp [him] at h
                                  | some sg =>
                                    cases hvc : valClass P b v with
                                    | none => simp [hvc] at h
                                    | some vc =>
                                      cases vc <;> try (simp [hvc] at h)
                                      case word wbits sg' =>
                                        by_cases hw : wbits = 256
                                        · subst hw
                                          simp only [him, Option.ite_none_right_eq_some, Option.some.injEq] at h
                                          obtain ⟨hc, rfl⟩ := h
                                          exact ⟨ptr, pty, x, off, sg, rfl, rfl, hcptr, hps, him, hc.2.1, hc.2.2.1,
                                            hc.2.2.2.1, hc.2.2.2.2, rfl⟩
                                        · cases wbits <;> simp [hw] at h
            · cases bits <;> simp [hb] at h

private theorem codeRoot1Ok_some {v : ValueId} {place : IR.Place} {i : HStmt}
    (h : codeRoot1Ok P b r a v place i = some a') :
    ∃ k info bd pty x p sg, place = ⟨.root k, #[], pty⟩ ∧
      i = ⟨[(x, .int 256)], .base (.evm .codeLoad [.var p])⟩ ∧
      b.roots[k]? = some info ∧ info.kind = .provider bd ∧ info.space = .code ∧ r.root k = some (.param p) ∧
      int256Mem32? P pty = some sg ∧ v < b.values.size ∧ x ∉ a.dU ∧ valIs r v (some (.var x)) = true ∧
      a' = { a with dN := (v, .word 256 sg) :: a.dN, dU := x :: a.dU } := by
  obtain ⟨pbase, ppath, pty⟩ := place
  obtain ⟨dsts, inst⟩ := i
  unfold codeRoot1Ok at h
  split at h
  · next k x p hb hpl hd hi =>
    simp only at hb hpl hd hi
    have hpe : ppath = #[] := by cases ppath; simp_all
    subst hb hpe hd hi
    split at h
    · next sg sg' hsp him hvc =>
      obtain ⟨info, hk, hsp⟩ := Option.bind_eq_some_iff.mp hsp
      split at hsp
      · next bd hkind =>
        split at h
        · next hc =>
          obtain ⟨rfl, hr, hv, hx, hvx⟩ := hc
          cases h
          exact ⟨k, info, bd, pty, x, p, _, rfl, rfl, hk, hkind, by simpa using hsp, hr, him, hv, hx, hvx, rfl⟩
        · cases h
      · cases hsp
    · cases h
  · cases h

private theorem objLoad1Ok_some {v : ValueId} {place : IR.Place} {i : HStmt}
    (h : objLoad1Ok structs P b r a v place i = some a') :
    ∃ c pty x xty ty op C T, place = ⟨.capabilityTarget c, #[], pty⟩ ∧
      i = ⟨[(x, xty)], .objLoad ty op⟩ ∧ a.cls c = some (.obj C) ∧ capTargetTy? P b c = some T ∧
      tyMatchesClass structs Fe.Sonatina.H.sizeFuel ty C = true ∧ C.byteSize.any (· > 0) = true ∧
      v < b.values.size ∧ x ∉ a.dU ∧ valIs r c (some op) = true ∧ valIs r v (some (.var x)) = true ∧
      a' = { a with dN := (v, C) :: a.dN, dU := x :: a.dU } := by
  obtain ⟨pbase, ppath, pty⟩ := place
  obtain ⟨dsts, inst⟩ := i
  unfold objLoad1Ok at h
  cases pbase <;> try (simp at h)
  case capabilityTarget c =>
    cases hpl : ppath.toList with
    | cons _ _ => simp [hpl] at h
    | nil =>
      have hpe : ppath = #[] := by cases ppath; simp_all
      subst hpe
      cases dsts with
      | nil => simp at h
      | cons d ds =>
        cases ds with
        | cons _ _ => simp at h
        | nil =>
          obtain ⟨x, xty⟩ := d
          cases inst <;> try (simp at h)
          case objLoad ty op =>
            cases hcc : a.cls c with
            | none => simp [hcc] at h
            | some cc =>
              cases cc <;> try (simp [hcc] at h)
              case obj C =>
                cases hct : capTargetTy? P b c with
                | none => simp [hct] at h
                | some T =>
                  simp only [hct] at h
                  split at h
                  · next hc =>
                    cases h
                    exact ⟨c, pty, x, xty, ty, op, C, T, rfl, rfl, hcc, hct, hc.1, hc.2.1, hc.2.2.2.1,
                      hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2, rfl⟩
                  · cases h

private theorem objProj1Ok_some {v : ValueId} {place : IR.Place} {i : HStmt}
    (h : objProj1Ok structs P b r a v place i = some a') :
    ∃ c k pty x xty baseTy op cs ck tf, place = ⟨.capabilityTarget c, #[.field k], pty⟩ ∧
      i = ⟨[(x, xty)], .objProj baseTy op [.imm 256 k]⟩ ∧ a.cls c = some (.obj (.agg cs)) ∧
      capFieldTy? P b c k = some tf ∧ cs.get? k = some ck ∧ k < 2 ^ 256 ∧
      tyMatchesClass structs Fe.Sonatina.H.sizeFuel baseTy (.agg cs) = true ∧
      v < b.values.size ∧ x ∉ a.dU ∧ valIs r c (some op) = true ∧ valIs r v (some (.var x)) = true ∧
      a' = { a with dN := (v, .obj ck) :: a.dN, dU := x :: a.dU } := by
  obtain ⟨pbase, ppath, pty⟩ := place
  obtain ⟨dsts, inst⟩ := i
  unfold objProj1Ok at h
  cases pbase <;> try (simp at h)
  case capabilityTarget c =>
    cases hpl : ppath.toList with
    | nil => simp [hpl] at h
    | cons step rest =>
      cases step <;> cases rest <;> try (simp [hpl] at h)
      case field.nil k =>
        have hpe : ppath = #[.field k] := by cases ppath; simp_all
        subst hpe
        cases dsts with
        | nil => simp at h
        | cons d ds =>
          cases ds with
          | cons _ _ => simp at h
          | nil =>
            obtain ⟨x, xty⟩ := d
            cases inst <;> try (simp at h)
            case objProj baseTy op idxs =>
              cases idxs with
              | nil => simp at h
              | cons idx irest =>
                cases irest with
                | cons _ _ => simp at h
                | nil =>
                  cases idx <;> try (simp at h)
                  case imm ibits k' =>
                    by_cases hib : ibits = 256
                    · subst hib
                      simp only at h
                      cases hcc : a.cls c with
                      | none => simp [hcc] at h
                      | some cc =>
                        cases cc <;> try (simp [hcc] at h)
                        case obj oc =>
                          cases oc <;> try (simp at h)
                          case agg cs =>
                            cases hcf : capFieldTy? P b c k with
                            | none => simp [hcf] at h
                            | some tf =>
                              cases hgk : cs.get? k with
                              | none => simp [hcf, hgk] at h
                              | some ck =>
                                simp only [hcf, hgk, Option.ite_none_right_eq_some, Option.some.injEq] at h
                                obtain ⟨⟨hkEq, hklt, hm, hv, -, hxU, hcOp, hvOp⟩, rfl⟩ := h
                                subst hkEq
                                exact ⟨c, k', pty, x, xty, baseTy, op, cs, ck, tf, rfl, rfl, hcc, hcf, hgk, hklt,
                                  hm, hv, hxU, hcOp, hvOp, rfl⟩
                    · cases ibits <;> simp [hib] at h

private theorem objLoad2Ok_some {v : ValueId} {place : IR.Place} {i1 i2 : HStmt}
    (h : objLoad2Ok structs P b r a v place i1 i2 = some a') :
    ∃ c k pty p pty1 x xty baseTy op ty cs ck tf,
      place = ⟨.capabilityTarget c, #[.field k], pty⟩ ∧
      i1 = ⟨[(p, pty1)], .objProj baseTy op [.imm 256 k]⟩ ∧
      i2 = ⟨[(x, xty)], .objLoad ty (.var p)⟩ ∧
      a.cls c = some (.obj (.agg cs)) ∧ capFieldTy? P b c k = some tf ∧ cs.get? k = some ck ∧
      k < 2 ^ 256 ∧
      tyMatchesClass structs Fe.Sonatina.H.sizeFuel baseTy (.agg cs) = true ∧
      tyMatchesClass structs Fe.Sonatina.H.sizeFuel ty ck = true ∧
      ck.byteSize.any (· > 0) = true ∧
      v < b.values.size ∧ p ∉ a.dU ∧ x ∉ a.dU ∧ x ≠ p ∧
      valIs r c (some op) = true ∧ valIs r v (some (.var x)) = true ∧
      a' = { a with dN := (v, ck) :: a.dN, dU := x :: p :: a.dU } := by
  obtain ⟨pbase, ppath, pty⟩ := place
  obtain ⟨d1s, ins1⟩ := i1
  obtain ⟨d2s, ins2⟩ := i2
  unfold objLoad2Ok at h
  cases pbase <;> try (simp at h)
  case capabilityTarget c =>
    cases hpl : ppath.toList with
    | nil => simp [hpl] at h
    | cons step rest =>
      cases step <;> cases rest <;> try (simp [hpl] at h)
      case field.nil k =>
        have hpe : ppath = #[.field k] := by cases ppath; simp_all
        subst hpe
        cases d1s with
        | nil => simp at h
        | cons d1 ds1 =>
          cases ds1 with
          | cons _ _ => simp at h
          | nil =>
            obtain ⟨p, pty1⟩ := d1
            cases ins1 <;> try (simp at h)
            case objProj baseTy op idxs =>
              cases idxs with
              | nil => simp at h
              | cons idx irest =>
                cases irest with
                | cons _ _ => simp at h
                | nil =>
                  cases idx <;> try (simp at h)
                  case imm ibits k' =>
                    by_cases hib : ibits = 256
                    · subst hib
                      cases d2s with
                      | nil => simp at h
                      | cons d2 ds2 =>
                        cases ds2 with
                        | cons _ _ => simp at h
                        | nil =>
                          obtain ⟨x, xty⟩ := d2
                          cases ins2 <;> try (simp at h)
                          case objLoad ty op2 =>
                            cases op2 <;> try (simp at h)
                            case var p' =>
                              cases hcc : a.cls c with
                              | none => simp [hcc] at h
                              | some cc =>
                                cases cc <;> try (simp [hcc] at h)
                                case obj oc =>
                                  cases oc <;> try (simp at h)
                                  case agg cs =>
                                    cases hcf : capFieldTy? P b c k with
                                    | none => simp [hcf] at h
                                    | some tf =>
                                      cases hgk : cs.get? k with
                                      | none => simp [hcf, hgk] at h
                                      | some ck =>
                                        simp only [hcf, hgk, Option.ite_none_right_eq_some, Option.some.injEq] at h
                                        obtain ⟨⟨hkEq, hklt, hpEq, hmB, hmT, hpos, _, hv, hpU, hxU, hxp, hcOp, hvOp⟩, rfl⟩ := h
                                        subst hkEq hpEq
                                        exact ⟨c, k', pty, p', pty1, x, xty, baseTy, op, ty, cs, ck, tf,
                                          rfl, rfl, rfl, hcc, hcf, hgk, hklt, hmB, hmT, hpos, hv, hpU, hxU, hxp,
                                          hcOp, hvOp, rfl⟩
                    · cases ibits <;> simp [hib] at h

/-- 0-instruction `objOk` soundness. -/
theorem obj0_sound {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    (hok : objOk structs P b r a st [] = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st) (hrel : StRel G s w hs) :
    Sim P host I base b r rest G s w fr a' 1 (.cont env hs) := by
  obtain ⟨id', skind⟩ := st
  cases skind with
  | define v e =>
    cases e with
    | pointerCast u dst =>
      simp only [objOk, ptrCast0Ok] at hok
      split at hok
      · next hcond =>
        obtain ⟨hv, hveq⟩ := hcond
        have hv' : v < fr.env.size := hinv.envSize ▸ hv
        have hrveq : r.val v = r.val u.value := valEq_eq hveq
        cases hcu : a.cls u.value with
        | none => rw [hcu] at hok; simp at hok
        | some cu =>
          rw [hcu] at hok
          obtain ⟨ux, hux, hrelU⟩ := hinv.vals u.value cu hcu
          cases cu with
          | word bits sg =>
            by_cases hb : bits = 256
            · subst hb
              simp only at hok
              cases hsp : ptrSpace? P dst with
              | none => simp [hsp] at hok
              | some sp =>
                rw [hsp] at hok
                simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hok
                split at hok
                · next hspCond =>
                  cases hok
                  obtain ⟨hspNe, -⟩ := hspCond
                  obtain ⟨tinfo, hti, elem, htk⟩ : ∃ tinfo, P.types[dst]? = some tinfo ∧ ∃ elem, tinfo.kind = .ptr elem sp := by
                    unfold ptrSpace? at hsp
                    cases h1 : P.types[dst]? with
                    | none => simp [h1] at hsp
                    | some ti =>
                      rw [h1] at hsp
                      cases hk : ti.kind <;> simp [hk] at hsp
                      subst hsp; exact ⟨ti, rfl, _, hk⟩
                  obtain ⟨n, rfl, hho⟩ := valRel_word256 hrelU
                  have hfit : (Sem.IntTy.mk 256 sg).fits n = true := by
                    rw [hho] at hrelU; exact hrelU.2.2.2
                  have hpat := int256_mod_pattern hfit
                  have hsteps := steps_ptrCast P host I (rest := rest) (s := s) (w := w) hat hux hti
                    (y := .ptr (n % (wordMod : Int)).toNat) (by rw [htk]) hv'
                  refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, ?_, hrel⟩
                  refine hinv.setVal (fun _ _ => rfl) (fun _ h => h) hv ?_
                    (fun k hk => hinv.rho u.value _ hcu k (hrveq ▸ hk))
                  have hlt : (n % (wordMod : Int)).toNat < 2 ^ 256 := by
                    rw [hpat]
                    exact IntTy.pattern_lt (Sem.IntTy.mk 256 sg) n
                  rw [hrveq, hho]
                  exact ⟨hspNe, rfl, hpat.symm, hlt⟩
                · cases hok
            · cases bits <;> simp [hb] at hok
          | statePtr sp =>
            simp only at hok
            split at hok
            · next hspNe =>
              obtain ⟨addr, rfl, hho, hlt⟩ := valRel_statePtr_unpack hrelU
              cases hsp2 : ptrSpace? P dst with
              | some sp' =>
                simp only [hsp2] at hok
                split at hok
                · next hcond2 =>
                  cases hok
                  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond2
                  obtain ⟨tinfo, hti, elem, htk⟩ : ∃ tinfo, P.types[dst]? = some tinfo ∧ ∃ elem, tinfo.kind = .ptr elem sp' := by
                    unfold ptrSpace? at hsp2
                    cases h1 : P.types[dst]? with
                    | none => simp [h1] at hsp2
                    | some ti =>
                      rw [h1] at hsp2
                      cases hk : ti.kind <;> simp [hk] at hsp2
                      subst hsp2; exact ⟨ti, rfl, _, hk⟩
                  have hsteps := steps_ptrCast P host I (rest := rest) (s := s) (w := w) hat hux hti
                    (y := .ptr addr) (by rw [htk]) hv'
                  refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, ?_, hrel⟩
                  refine hinv.setVal (fun _ _ => rfl) (fun _ h => h) hv ?_
                    (fun k hk => hinv.rho u.value _ hcu k (hrveq ▸ hk))
                  rw [hrveq, hho]
                  exact ⟨hcond2.1, rfl, rfl, hlt⟩
                · cases hok
              | none => simp [hsp2] at hok
            · cases hok
          | _ => simp at hok
      · cases hok
    | makeView place acc =>
      obtain ⟨c, pty, C, T, rfl, hcc, hct, hv, hveq, rfl⟩ := objRef0Ok_some (by simpa [objOk] using hok)
      have hrveq : r.val v = r.val c := valEq_eq hveq
      obtain ⟨cv, hcv, hrelC⟩ := hinv.vals c (.obj C) hcc
      obtain ⟨cid, path, blk, off, rfl, _⟩ := valRel_obj_unpack hrelC
      obtain ⟨cinfo, tinfo, ckind, hci, hti, hkind⟩ := capTargetTy?_some hct
      have hsteps := steps_capView0 P host I (rest := rest) (s := s) (w := w) hat hcv (hinv.body ▸ hci) hti hkind
        (fun _ _ _ _ _ _ _ h => by cases h) (hinv.envSize ▸ hv)
      simp only [pinRef, wholeRef] at hsteps
      refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, ?_, hrel⟩
      refine hinv.setVal (fun _ _ => rfl) (fun _ h => h) hv ?_
        (fun k hk => hinv.rho c (.obj C) hcc k (hrveq ▸ hk))
      rwa [hrveq]
    | borrow place kind prov =>
      obtain ⟨c, pty, C, T, rfl, hcc, hct, hv, hveq, rfl⟩ := objRef0Ok_some (by simpa [objOk] using hok)
      have hrveq : r.val v = r.val c := valEq_eq hveq
      obtain ⟨cv, hcv, hrelC⟩ := hinv.vals c (.obj C) hcc
      obtain ⟨cid, path, blk, off, rfl, _⟩ := valRel_obj_unpack hrelC
      obtain ⟨cinfo, tinfo, ckind, hci, hti, hkind⟩ := capTargetTy?_some hct
      have hsteps := steps_capBorrow0 P host I (rest := rest) (s := s) (w := w) hat hcv (hinv.body ▸ hci) hti hkind
        (fun _ _ _ _ _ _ _ h => by cases h) (fun _ => rfl) (hinv.envSize ▸ hv)
      simp only [pinRef, wholeRef] at hsteps
      refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, ?_, hrel⟩
      refine hinv.setVal (fun _ _ => rfl) (fun _ h => h) hv ?_
        (fun k hk => hinv.rho c (.obj C) hcc k (hrveq ▸ hk))
      rwa [hrveq]
    | _ => simp [objOk] at hok
  | _ => simp [objOk] at hok

/-- Helper: executing `obj.load ty (.ptr blk off)` on a valid initialized object-held cell yields a related value. -/
theorem objLoad_exec {S : HSection} {I : ExecutionEnv} {o : Fe.Sonatina.Operand} {ty : Fe.Sonatina.Ty}
    {C : Class} {cid blk off : Nat} {path : List CellStep}
    (hrel : StRel G s w hs)
    (ho : evalOp env o = some (.ptr blk off))
    (hvr : ValRel G s (.obj C) (.ref (.cell cid path)) (some (.ptr blk off)))
    (hm : tyMatchesClass S.module.structs Fe.Sonatina.H.sizeFuel ty C = true)
    (hpos : C.byteSize.any (· > 0) = true) :
    ∃ x hv, s.cells[cid]? = some (some x) ∧
      ∃ v, x.get path = .ok v ∧ ValRel G s C v (some hv) ∧
      stepInst S.ctx I env hs (.objLoad ty o) = .ok [hv] hs := by
  obtain ⟨hnf, ⟨x, hx⟩, e, he, hcid, hblk, hpart⟩ := hvr
  subst hcid hblk
  obtain ⟨rootSz, hrootSz, blkObj, hblkAt, hblkKind, hblkSize, _, hblkLt⟩ := hrel.objs.block e he
  obtain ⟨x', hx', hcell⟩ := hrel.objs.cell e he
  rw [hx] at hx'; cases hx'
  obtain ⟨rootSz', rootHv, hrootSz', hallWr, hloadAt, hrootVR⟩ := hcell
  rw [hrootSz] at hrootSz'; cases hrootSz'
  have htmE : tyMatchesClass G.structs Fe.Sonatina.H.sizeFuel e.ty e.cls = true := hrel.objs.tyMatch e he
  have hhtE : Fe.Sonatina.H.Ty.hType G.structs Fe.Sonatina.H.sizeFuel e.ty = true :=
    tyMatchesClass_hType G.structs _ _ _ htmE
  obtain ⟨fuel', ty', esz, csz, hfle', hesz, hcsz, hm', hle, hproj, _⟩ :=
    partAt_info (G := G) (s := s) (st := hs) (b := e.block) path (Nat.le_refl _) htmE hpart
  obtain ⟨esz', hesz', hrootSz''⟩ := tyMatchesClass_byteSize G.structs _ _ _ htmE
  rw [hesz] at hesz'; cases hesz'
  rw [hrootSz] at hrootSz''; cases hrootSz''
  have hcszPos : 0 < csz := by simpa [hcsz] using hpos
  have hrootPos : 0 < rootSz := by omega
  have hloadRoot : ∃ m, hs.loadTy G.structs e.block Fe.Sonatina.H.sizeFuel 0 e.ty = some (rootHv, m) := by
    unfold LoadAt at hloadAt
    simp only [hhtE, ↓reduceIte, hrootSz] at hloadAt
    cases hrz : rootSz with
    | zero => omega
    | succ _ => rw [hrz] at hloadAt; exact hloadAt
  obtain ⟨mRoot, hmRoot⟩ := hloadRoot
  obtain ⟨v, partHv, hgetV, hvrV, hldPart⟩ := hproj 0 x rootHv mRoot hrootVR hmRoot
  rw [Nat.zero_add] at hldPart
  obtain ⟨hcsz2, hldS⟩ := tyMatchesClass_loadTy hm' hm hvrV hldPart
  have hhtS : Fe.Sonatina.H.Ty.hType S.module.structs Fe.Sonatina.H.sizeFuel ty = true :=
    tyMatchesClass_hType S.module.structs _ _ _ hm
  obtain ⟨csz3, hcsz3, hszS⟩ := tyMatchesClass_byteSize S.module.structs _ _ _ hm
  rw [hcsz] at hcsz3; cases hcsz3
  have hrange : hs.range (.ptr e.block off) csz = some (.at e.block off) := by
    unfold Fe.Sonatina.H.State.range
    have hne0 : csz ≠ 0 := by omega
    have hlt256 : off + csz < 2 ^ 256 := by omega
    simp only [hne0, ↓reduceIte, hblkAt, hblkSize, hle, hlt256, and_self]
  have hwrSub : (hs.cellsAt e.block off csz).all MByte.written = true :=
    cellsAt_subrange hallWr hle
  refine ⟨x, partHv, hx, v, hgetV, hvrV, ?_⟩
  simp only [stepInst, Fe.Sonatina.H.HSection.ctx, ho, Fe.Sonatina.H.Val.isScalar, ↓reduceIte, hhtS, hszS, hrange, hwrSub, hldS]

/-- Helper: executing `obj.proj baseTy o [k.i256]` on an aggregate `Class.obj` yields the field `Class.obj`. -/
theorem objProj_exec {S : HSection} {I : ExecutionEnv} {o : Fe.Sonatina.Operand} {baseTy : Fe.Sonatina.Ty}
    {cs : Fields} {ck : Class} {cid blk off k : Nat} {path : List CellStep}
    (hrel : StRel G s w hs)
    (ho : evalOp env o = some (.ptr blk off))
    (hvr : ValRel G s (.obj (.agg cs)) (.ref (.cell cid path)) (some (.ptr blk off)))
    (hget : cs.get? k = some ck) (_hklt : k < 2 ^ 256)
    (hm : tyMatchesClass S.module.structs Fe.Sonatina.H.sizeFuel baseTy (.agg cs) = true) :
    ∃ doff, cs.prefixSize k = some doff ∧
      stepInst S.ctx I env hs (.objProj baseTy o [.imm 256 k]) = .ok [.ptr blk (off + doff)] hs ∧
      ValRel G s (.obj ck) (.ref (.cell cid (path ++ [.field k]))) (some (.ptr blk (off + doff))) := by
  obtain ⟨hnf, hinit, e, he, hcid, hblk, hpart⟩ := hvr
  subst hcid hblk
  obtain ⟨rootSz, hrootSz, blkObj, hblkAt, _, hblkSize, _, hblkLt⟩ := hrel.objs.block e he
  have htmE : tyMatchesClass G.structs Fe.Sonatina.H.sizeFuel e.ty e.cls = true := hrel.objs.tyMatch e he
  obtain ⟨fuel', ty', esz, csz, _, hesz, _, _, _, _, happ⟩ :=
    partAt_info (G := G) (s := s) (st := hs) (b := e.block) path (Nat.le_refl _) htmE hpart
  obtain ⟨esz', hesz', hrootSz''⟩ := tyMatchesClass_byteSize G.structs _ _ _ htmE
  rw [hesz] at hesz'; cases hesz'
  rw [hrootSz] at hrootSz''; cases hrootSz''
  obtain ⟨_, _, _, doff, _, _, _, _, _, _, _, hpre, _, _, _, _⟩ :=
    tyMatchesClass_field hm hget (Nat.le_refl _)
  obtain ⟨hpart', csz', hck, hle'⟩ := happ cs k ck doff rfl hget hpre
  have hmod : (off + doff) % 2 ^ 256 = off + doff := Nat.mod_eq_of_lt (by omega)
  have hgep : Fe.Sonatina.H.gepOffset S.module.structs hs.word (.ptr baseTy) [.int 256 0, .int 256 k] = some doff :=
    tyMatchesClass_gepOffset (word := hs.word) (by simp [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word])
      (by simp [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]) hm hget hpre
  refine ⟨doff, hpre, ?_, hnf, hinit, e, he, rfl, rfl, hpart'⟩
  have hevk : evalOp env (.imm 256 k) = some (.int 256 k) := by
    simp [evalOp]
  simp only [stepInst, Fe.Sonatina.H.HSection.ctx, ho, List.mapM_cons, List.mapM_nil, hevk, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Fe.Sonatina.H.Val.isScalar, List.all_cons, List.all_nil, Bool.and_true, ↓reduceIte, hgep, hmod]

/-- 1-instruction `objOk` soundness. -/
theorem obj1_sound {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection}
    {i : HStmt} {o : BOut} (hok : objOk S.module.structs P b r a st [i] = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 o := by
  obtain ⟨id', skind⟩ := st
  cases skind with
  | define v e =>
    cases e with
    | load place mode =>
      simp only [objOk] at hok
      split at hok
      · next a₁ hcl =>
        cases hok
        obtain ⟨ptr, pty, x, off, sg, rfl, rfl, hcptr, hps, him, hv, hxU, hptrOp, hvOp, rfl⟩ := codeLoad1Ok_some hcl
        have hrvPtr : r.val ptr = some off := valIs_eq hptrOp
        have hrvV : r.val v = some (.var x) := valIs_eq hvOp
        obtain ⟨pv, hpv, hrelPtr⟩ := hinv.vals ptr (.statePtr .code) hcptr
        rw [hrvPtr, Option.bind_some] at hrelPtr
        obtain ⟨addr, rfl, hoff, halt⟩ := valRel_statePtr_unpack hrelPtr
        obtain ⟨pinfo, hpi, ptinfo, hpti, elem, hpk⟩ :
            ∃ pinfo, b.values[ptr]? = some pinfo ∧ ∃ ptinfo, P.types[pinfo.ty]? = some ptinfo ∧
              ∃ elem, ptinfo.kind = .ptr elem .code := by
          simp only [Option.bind_eq_some_iff] at hps
          obtain ⟨pinfo, hpi, hsp⟩ := hps
          unfold ptrSpace? at hsp
          cases h1 : P.types[pinfo.ty]? with
          | none => simp [h1] at hsp
          | some ti =>
            rw [h1] at hsp; cases hk : ti.kind <;> simp [hk] at hsp
            subst hsp; exact ⟨pinfo, hpi, ti, h1, _, hk⟩
        obtain ⟨tyinfo, htyi, htyk, ml, hml, hmsz⟩ :
            ∃ tyinfo, P.types[pty]? = some tyinfo ∧ tyinfo.kind = .int 256 sg ∧
              ∃ ml, tyinfo.memory = some ml ∧ ml.size = 32 := by
          unfold int256Mem32? at him
          cases h1 : P.types[pty]? with
          | none => simp [h1] at him
          | some ti =>
            rw [h1] at him
            cases hk : ti.kind <;> cases hm : ti.memory <;> simp [hk, hm] at him
            case int.some bits' sg0 ml0 =>
              by_cases hb0 : bits' = 256
              · subst hb0
                simp only [Option.ite_none_right_eq_some, Option.some.injEq] at him
                obtain ⟨h32, rfl⟩ := him
                exact ⟨ti, rfl, hk, ml0, hm, h32⟩
              · cases bits' <;> simp [hb0] at him
        have hstep : stepInst S.ctx I env hs (.base (.evm .codeLoad [off])) =
            .ok [.int 256 (uInt256OfByteArray (I.code.readWithPadding (UInt256.ofNat addr).toNat 32)).toNat] hs :=
          stepInst_evm1 (c := S.ctx) (I := I) (env := env) (st := hs)
            (eop := .codeLoad) (o := off) (q := addr) (m := Fe.EVM.cload)
            (u := uInt256OfByteArray (I.code.readWithPadding (UInt256.ofNat addr).toNat 32))
            rfl rfl hoff (fun _ => rfl)
            (by simp [Fe.EVM.cload, Fe.M.exec_read, Fe.M.exec_map])
        rw [UInt256.toNat_ofNat_of_lt halt] at hstep
        have hwval := uInt256OfByteArray_toNat (I.code.readWithPadding addr 32)
        cases hrun with
        | step hst hbv =>
          rw [hstep] at hst; cases hst
          have henv := bindVals_one hbv; subst henv
          have hsteps := steps_codeLoad P I (regionLen := regionLen) (creations := creations) (rest := rest)
            (s := s) (w := w) hat hpv (hinv.body ▸ hpi) hpti hpk htyi htyk hml hmsz (hinv.envSize ▸ hv)
          refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, ?_, hrel⟩
          refine hinv.setVal (fun j hj => insert_ne (fun h => hxU (h ▸ hj)))
            (fun _ hj => List.mem_cons_of_mem _ hj) hv ?_
            (fun j hj => by rw [hrvV] at hj; cases hj; exact List.mem_cons_self)
          rw [hrvV]; simp only [evalOp, Std.TreeMap.getElem?_insert_self, Option.bind_some]
          refine ⟨rfl, ?_, by decide, Sem.IntTy.ofPattern_fits (Sem.IntTy.mk 256 sg) (by simp) _⟩
          rw [hwval, pattern_ofPattern_mod (Sem.IntTy.mk 256 sg)]
        | exit hst => rw [hstep] at hst; cases hst
        | ub hst => rw [hstep] at hst; cases hst
        | alloca hst => cases hst
        | objAlloc hst => cases hst
        | malloc hst => cases hst
        | exhausted hst => cases hst
      · split at hok
        · next a₁ hcl =>
          cases hok
          obtain ⟨k, info, bd, pty, x, p, sg, rfl, rfl, hk, hkind, hspace, hr, him, hv, hxU, hvOp, rfl⟩ :=
            codeRoot1Ok_some hcl
          have hrvV : r.val v = some (.var x) := valIs_eq hvOp
          obtain ⟨ref, hfr, hrelp⟩ := hinv.roots.param hk hr ⟨bd, hkind⟩
          obtain ⟨addr, rfl, henvp⟩ := valRel_stateRef hrelp
          rw [hspace] at hfr
          have halt : addr < 2 ^ 256 := hinv.roots.paramsLt k p addr hr henvp
          obtain ⟨tyinfo, ml, htyi, htyk, hml, hmsz⟩ := int256Mem32?_some him
          have hstep : stepInst S.ctx I env hs (.base (.evm .codeLoad [.var p])) =
              .ok [.int 256 (uInt256OfByteArray (I.code.readWithPadding (UInt256.ofNat addr).toNat 32)).toNat] hs :=
            stepInst_evm1 (c := S.ctx) (I := I) (env := env) (st := hs)
              (eop := .codeLoad) (o := .var p) (q := addr) (m := Fe.EVM.cload)
              (u := uInt256OfByteArray (I.code.readWithPadding (UInt256.ofNat addr).toNat 32))
              rfl rfl henvp (fun _ => rfl)
              (by simp [Fe.EVM.cload, Fe.M.exec_read, Fe.M.exec_map])
          rw [UInt256.toNat_ofNat_of_lt halt] at hstep
          have hwval := uInt256OfByteArray_toNat (I.code.readWithPadding addr 32)
          cases hrun with
          | step hst hbv =>
            rw [hstep] at hst; cases hst
            have henv := bindVals_one hbv; subst henv
            have hsteps := steps_codeRoot P I (regionLen := regionLen) (creations := creations) (rest := rest)
              (s := s) (w := w) hat (hinv.body ▸ hk) hfr htyi htyk hml hmsz (hinv.envSize ▸ hv)
            refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, ?_, hrel⟩
            refine hinv.setVal (fun j hj => insert_ne (fun h => hxU (h ▸ hj)))
              (fun _ hj => List.mem_cons_of_mem _ hj) hv ?_
              (fun j hj => by rw [hrvV] at hj; cases hj; exact List.mem_cons_self)
            rw [hrvV]; simp only [evalOp, Std.TreeMap.getElem?_insert_self, Option.bind_some]
            refine ⟨rfl, ?_, by decide, Sem.IntTy.ofPattern_fits (Sem.IntTy.mk 256 sg) (by simp) _⟩
            rw [hwval, pattern_ofPattern_mod (Sem.IntTy.mk 256 sg)]
          | exit hst => rw [hstep] at hst; cases hst
          | ub hst => rw [hstep] at hst; cases hst
          | alloca hst => cases hst
          | objAlloc hst => cases hst
          | malloc hst => cases hst
          | exhausted hst => cases hst
        · obtain ⟨c, pty, x, xty, ty, op, C, T, rfl, rfl, hcc, hct, hm, hpos, hv, hxU, hcOp, hvOp, rfl⟩ :=
            objLoad1Ok_some hok
          have hrvC : r.val c = some op := valIs_eq hcOp
          have hrvV : r.val v = some (.var x) := valIs_eq hvOp
          obtain ⟨cv, hcv, hrelC⟩ := hinv.vals c (.obj C) hcc
          rw [hrvC, Option.bind_some] at hrelC
          obtain ⟨cid, path, blk, off, rfl, hop⟩ := valRel_obj_unpack hrelC
          rw [hop] at hrelC
          obtain ⟨rootX, partHv, hxCell, partV, hgetV, hvrV, hstep⟩ :=
            objLoad_exec (S := S) (I := I) hrel hop hrelC hm hpos
          obtain ⟨cinfo, tinfo, ckind, hci, hti, hkind⟩ := capTargetTy?_some hct
          cases hrun with
          | step hst hbv =>
            rw [hstep] at hst; cases hst
            have henv := bindVals_one hbv; subst henv
            have hsteps := steps_loadView0 P (specHost regionLen creations) I (rest := rest) (w := w) hat hcv
              (hinv.body ▸ hci) hti hkind hxCell hgetV (hinv.envSize ▸ hv)
            refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, ?_, hrel⟩
            refine hinv.setVal (fun k hk => insert_ne (fun h => hxU (h ▸ hk)))
              (fun _ hk => List.mem_cons_of_mem _ hk) hv ?_
              (fun k hk => by rw [hrvV] at hk; cases hk; exact List.mem_cons_self)
            rw [hrvV]; simp only [evalOp, Std.TreeMap.getElem?_insert_self, Option.bind_some]; exact hvrV
          | exit hst => rw [hstep] at hst; cases hst
          | ub hst => rw [hstep] at hst; cases hst
          | alloca hst => cases hst
          | objAlloc hst => cases hst
          | malloc hst => cases hst
          | exhausted hst => cases hst
    | makeView place acc =>
      obtain ⟨c, k, pty, x, xty, baseTy, op, cs, ck, tf, rfl, rfl, hcc, hcf, hgk, hklt, hm, hv, hxU, hcOp, hvOp, rfl⟩ :=
        objProj1Ok_some (by simpa [objOk] using hok)
      have hrvC : r.val c = some op := valIs_eq hcOp
      have hrvV : r.val v = some (.var x) := valIs_eq hvOp
      obtain ⟨cv, hcv, hrelC⟩ := hinv.vals c (.obj (.agg cs)) hcc
      rw [hrvC, Option.bind_some] at hrelC
      obtain ⟨cid, path, blk, off, rfl, hop⟩ := valRel_obj_unpack hrelC
      rw [hop] at hrelC
      obtain ⟨doff, _, hstep, hvr'⟩ := objProj_exec (S := S) (I := I) hrel hop hrelC hgk hklt hm
      obtain ⟨cinfo, tinfo, ckind, T, Tinfo, part, hci, hti, hkind, hTi, hpart, _⟩ := capFieldTy?_some hcf
      cases hrun with
      | step hst hbv =>
        rw [hstep] at hst; cases hst
        have henv := bindVals_one hbv; subst henv
        have hsteps := steps_capView1 P (specHost regionLen creations) I (rest := rest) (s := s) (w := w) hat hcv
          (hinv.body ▸ hci) hti hkind hTi hpart (hinv.envSize ▸ hv)
        refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, ?_, hrel⟩
        refine hinv.setVal (fun j hj => insert_ne (fun h => hxU (h ▸ hj)))
          (fun _ hj => List.mem_cons_of_mem _ hj) hv ?_
          (fun j hj => by rw [hrvV] at hj; cases hj; exact List.mem_cons_self)
        rw [hrvV]; simp only [evalOp, Std.TreeMap.getElem?_insert_self, Option.bind_some]; exact hvr'
      | exit hst => rw [hstep] at hst; cases hst
      | ub hst => rw [hstep] at hst; cases hst
      | alloca hst => cases hst
      | objAlloc hst => cases hst
      | malloc hst => cases hst
      | exhausted hst => cases hst
    | borrow place kind prov =>
      obtain ⟨c, k, pty, x, xty, baseTy, op, cs, ck, tf, rfl, rfl, hcc, hcf, hgk, hklt, hm, hv, hxU, hcOp, hvOp, rfl⟩ :=
        objProj1Ok_some (by simpa [objOk] using hok)
      have hrvC : r.val c = some op := valIs_eq hcOp
      have hrvV : r.val v = some (.var x) := valIs_eq hvOp
      obtain ⟨cv, hcv, hrelC⟩ := hinv.vals c (.obj (.agg cs)) hcc
      rw [hrvC, Option.bind_some] at hrelC
      obtain ⟨cid, path, blk, off, rfl, hop⟩ := valRel_obj_unpack hrelC
      rw [hop] at hrelC
      obtain ⟨doff, _, hstep, hvr'⟩ := objProj_exec (S := S) (I := I) hrel hop hrelC hgk hklt hm
      obtain ⟨cinfo, tinfo, ckind, T, Tinfo, part, hci, hti, hkind, hTi, hpart, _⟩ := capFieldTy?_some hcf
      cases hrun with
      | step hst hbv =>
        rw [hstep] at hst; cases hst
        have henv := bindVals_one hbv; subst henv
        have hsteps := steps_capBorrow1 P (specHost regionLen creations) I (rest := rest) (s := s) (w := w) hat hcv
          (hinv.body ▸ hci) hti hkind hTi hpart (hinv.envSize ▸ hv)
        refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, ?_, hrel⟩
        refine hinv.setVal (fun j hj => insert_ne (fun h => hxU (h ▸ hj)))
          (fun _ hj => List.mem_cons_of_mem _ hj) hv ?_
          (fun j hj => by rw [hrvV] at hj; cases hj; exact List.mem_cons_self)
        rw [hrvV]; simp only [evalOp, Std.TreeMap.getElem?_insert_self, Option.bind_some]; exact hvr'
      | exit hst => rw [hstep] at hst; cases hst
      | ub hst => rw [hstep] at hst; cases hst
      | alloca hst => cases hst
      | objAlloc hst => cases hst
      | malloc hst => cases hst
      | exhausted hst => cases hst
    | _ => simp [objOk] at hok
  | _ => simp [objOk] at hok

/-- A 1-instruction `objOk` statement is never a call. -/
theorem obj1_noCall {i : HStmt} (hok : objOk structs P b r a st [i] = some a') (g : String)
    (ops : List Fe.Sonatina.Operand) : i.inst ≠ .base (.call g ops) := by
  intro hcall
  obtain ⟨_, skind⟩ := st
  cases skind with
  | define v e =>
    cases e with
    | load place _ =>
      simp only [objOk] at hok
      split at hok
      · next _ hcl =>
        obtain ⟨_, _, _, _, _, _, hi, -⟩ := codeLoad1Ok_some hcl
        rw [hi] at hcall; cases hcall
      · split at hok
        · next _ hcl =>
          obtain ⟨_, _, _, _, _, _, _, _, hi, -⟩ := codeRoot1Ok_some hcl
          rw [hi] at hcall; cases hcall
        · obtain ⟨_, _, _, _, _, _, _, _, _, hi, -⟩ := objLoad1Ok_some hok
          rw [hi] at hcall; cases hcall
    | makeView place _ | borrow place _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hi, -⟩ := objProj1Ok_some (by simpa [objOk] using hok)
      rw [hi] at hcall; cases hcall
    | _ => simp [objOk] at hok
  | _ => simp [objOk] at hok

/-! ## 2-instruction `obj.proj; obj.load` (`HeadObj2`) -/

/-- Intermediate state after `p = obj.proj baseTy o [k.i256]` of a 2-instruction field load from `Class.obj`. -/
structure HeadObj2 where
  st : Statement
  c : ValueId
  k : Nat
  v : ValueId
  pty : TypeId
  mode : ReadMode
  p : Nat
  x : Nat
  xty : Fe.Sonatina.Ty
  ty : Fe.Sonatina.Ty
  cs : Fields
  ck : Class
  blk : Nat
  off : Nat
  preExit : Abs
  postExit : Abs

def HeadObj2.inst (o2 : HeadObj2) : HStmt :=
  ⟨[(o2.x, o2.xty)], .objLoad o2.ty (.var o2.p)⟩

def HeadObj2.midAbs (o2 : HeadObj2) : Abs :=
  { o2.preExit with dU := o2.p :: o2.preExit.dU }

def HeadObj2.Valid (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (r : FnRec)
    (G : W) (s : InterpState) (fr : Frame) (env : HEnv) (o2 : HeadObj2) : Prop :=
  ∃ id' cid path,
    o2.st = ⟨id', .define o2.v (.load ⟨.capabilityTarget o2.c, #[.field o2.k], o2.pty⟩ o2.mode)⟩ ∧
    o2.p ∉ o2.preExit.dU ∧ o2.x ∉ o2.preExit.dU ∧ o2.x ≠ o2.p ∧
    o2.v < b.values.size ∧
    r.val o2.v = some (.var o2.x) ∧
    (capFieldTy? P b o2.c o2.k).isSome ∧
    tyMatchesClass structs Fe.Sonatina.H.sizeFuel o2.ty o2.ck = true ∧
    o2.ck.byteSize.any (· > 0) = true ∧
    fr.env[o2.c]? = some (some (.ref (.cell cid path))) ∧
    env[o2.p]? = some (.ptr o2.blk o2.off) ∧
    ValRel G s (.obj o2.ck) (.ref (.cell cid (path ++ [.field o2.k]))) (some (.ptr o2.blk o2.off)) ∧
    o2.postExit = { o2.preExit with dN := (o2.v, o2.ck) :: o2.preExit.dN, dU := o2.x :: o2.p :: o2.preExit.dU }

/-- The first instruction of a 2-instruction `objOk` statement is `obj.proj`. -/
theorem obj2_i1_proj {i1 i2 : HStmt} (hok : objOk structs P b r a st [i1, i2] = some a') :
    ∃ p pty baseTy op k, i1 = ⟨[(p, pty)], .objProj baseTy op [.imm 256 k]⟩ := by
  obtain ⟨_, skind⟩ := st
  cases skind with
  | define v e =>
    cases e with
    | load place _ =>
      obtain ⟨_, k, _, p, pty1, _, _, baseTy, op, _, _, _, _, _, hi1, -⟩ := objLoad2Ok_some (by simpa [objOk] using hok)
      exact ⟨p, pty1, baseTy, op, k, hi1⟩
    | _ => simp [objOk] at hok
  | _ => simp [objOk] at hok

/-- First instruction of a 2-instruction `objOk` statement (`obj.proj`): `hs` unchanged, `HeadObj2` ready. -/
theorem obj2_step1 {S : HSection} {I : ExecutionEnv} {i1 i2 : HStmt} {hs hs' : Fe.Sonatina.H.State}
    {env env' : HEnv} {vals : List Fe.Sonatina.H.Val}
    (hok : objOk S.module.structs P b r a st [i1, i2] = some a')
    (hinv : Inv G s base P b r fr env a) (hrel : StRel G s w hs)
    (hstep : stepInst S.ctx I env hs i1.inst = .ok vals hs')
    (hbv : bindVals S.module.structs env i1.dsts vals = some env') :
    hs' = hs ∧ ∃ o2 : HeadObj2, o2.inst = i2 ∧ o2.st = st ∧ o2.preExit = a ∧ o2.postExit = a' ∧
      o2.Valid S.module.structs P b r G s fr env' ∧ Inv G s base P b r fr env' o2.midAbs := by
  obtain ⟨id', skind⟩ := st
  cases skind with
  | define v e =>
    cases e with
    | load place mode =>
      obtain ⟨c, k, pty, p, pty1, x, xty, baseTy, op, ty, cs, ck, tf, rfl, rfl, rfl,
          hcc, hcf, hgk, hklt, hmB, hmT, hpos, hv, hpU, hxU, hxp, hcOp, hvOp, rfl⟩ :=
        objLoad2Ok_some (by simpa [objOk] using hok)
      have hrvC : r.val c = some op := valIs_eq hcOp
      have hrvV : r.val v = some (.var x) := valIs_eq hvOp
      obtain ⟨cv, hcv, hrelC⟩ := hinv.vals c (.obj (.agg cs)) hcc
      rw [hrvC, Option.bind_some] at hrelC
      obtain ⟨cid, path, blk, off, rfl, hop⟩ := valRel_obj_unpack hrelC
      rw [hop] at hrelC
      obtain ⟨doff, _, hstP, hvr'⟩ := objProj_exec (S := S) (I := I) hrel hop hrelC hgk hklt hmB
      rw [hstP] at hstep; cases hstep
      have henv := bindVals_one hbv; subst henv
      refine ⟨rfl, ⟨⟨id', .define v (.load ⟨.capabilityTarget c, #[.field k], pty⟩ mode)⟩,
        c, k, v, pty, mode, p, x, xty, ty, cs, ck, blk, off + doff, a,
        { a with dN := (v, ck) :: a.dN, dU := x :: p :: a.dU }⟩,
        rfl, rfl, rfl, rfl,
        ⟨id', cid, path, rfl, hpU, hxU, hxp, hv, hrvV, by simp [hcf], hmT, hpos, hcv,
          Std.TreeMap.getElem?_insert_self, hvr', rfl⟩,
        ?_⟩
      refine ⟨hinv.work, hinv.pending, hinv.borrows, hinv.sessions,
        fun u cu hu => ?_, fun u cu hu j hj => List.mem_cons_of_mem _ (hinv.rho u cu hu j hj),
        hinv.roots.agree (fun j hj => insert_ne (fun h => hpU (h ▸ hinv.varsIn j hj))),
        fun j hj => List.mem_cons_of_mem _ (hinv.varsIn j hj),
        hinv.body, hinv.flags, hinv.envSize, hinv.baseLe,
        fun j jo jl hw => ?_, hinv.spent, hinv.extIn, hinv.extSnaps,
        fun u k ht => let ⟨hu, tb, hs', he⟩ := hinv.tags u k ht
          ⟨List.mem_cons_of_mem _ hu, tb, hs', by rw [insert_ne (fun (h : p = u) => hpU (h ▸ hu))]; exact he⟩⟩
      · obtain ⟨y, hy, hry⟩ := hinv.vals u cu hu
        exact ⟨y, hy, by rwa [bind_evalOp_agree (hinv.rho u cu hu) (fun j hj => insert_ne (fun h => by cases h; exact hpU hj))]⟩
      · obtain ⟨hj, hwr⟩ := hinv.written j jo jl hw
        refine ⟨List.mem_cons_of_mem _ hj, fun b0 o0 he => ?_⟩
        have hne : p ≠ j := fun h => hpU (h ▸ hj)
        rw [insert_ne hne] at he
        exact hwr b0 o0 he
    | _ => simp [objOk] at hok
  | _ => simp [objOk] at hok

/-- First instruction of a 2-instruction `objOk` statement never halts. -/
theorem obj2_noHalt {S : HSection} {I : ExecutionEnv} {i1 i2 : HStmt} {out : Fe.Sonatina.H.Outcome}
    (hok : objOk S.module.structs P b r a st [i1, i2] = some a')
    (hinv : Inv G s base P b r fr env a) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i1 (.halt out)) : False := by
  obtain ⟨id', skind⟩ := st
  cases skind with
  | define v e =>
    cases e with
    | load place _ =>
      obtain ⟨c, k, pty, p, pty1, x, xty, baseTy, op, ty, cs, ck, tf, rfl, rfl, rfl,
          hcc, hcf, hgk, hklt, hmB, _, _, _, _, _, _, hcOp, _⟩ := objLoad2Ok_some (by simpa [objOk] using hok)
      obtain ⟨cv, _, hrelC⟩ := hinv.vals c (.obj (.agg cs)) hcc
      rw [valIs_eq hcOp, Option.bind_some] at hrelC
      obtain ⟨cid, path, blk, off, rfl, hop⟩ := valRel_obj_unpack hrelC
      rw [hop] at hrelC
      obtain ⟨_, _, hstP, _⟩ := objProj_exec (S := S) (I := I) hrel hop hrelC hgk hklt hmB
      cases hrun with
      | exit hst => rw [hstP] at hst; cases hst
      | ub hst => rw [hstP] at hst; cases hst
      | exhausted hst => cases hst
    | _ => simp [objOk] at hok
  | _ => simp [objOk] at hok

/-- Second instruction of a 2-instruction `objOk` statement (`obj.load`): completes the field load. -/
theorem HeadObj2.step {S : HSection} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {o2 : HeadObj2} {o : BOut}
    (hinv : Inv G s base P b r fr env o2.midAbs)
    (hval : o2.Valid S.module.structs P b r G s fr env)
    (hat : AtStmt fr blk o2.st) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs o2.inst o) :
    Sim P host I base b r rest G s w fr o2.postExit 1 o := by
  obtain ⟨id', cid, path, hsteq, hpU, hxU, hxp, hv, hrvV, hcf, hmT, hpos, hcv, hpEnv, hvr', hpost⟩ := hval
  rw [hsteq] at hat
  obtain ⟨tf, hcf'⟩ := Option.isSome_iff_exists.mp hcf
  obtain ⟨cinfo, tinfo, ckind, T, Tinfo, part, hci, hti, hkind, hTi, hpart, _⟩ := capFieldTy?_some hcf'
  have hop : evalOp env (.var o2.p) = some (.ptr o2.blk o2.off) := by simp [evalOp, hpEnv]
  obtain ⟨rootX, partHv, hxCell, partV, hgetV, hvrV, hstep⟩ :=
    objLoad_exec (S := S) (I := I) hrel hop hvr' hmT hpos
  cases hrun with
  | step hst hbv =>
    simp only [HeadObj2.inst] at hst hbv
    rw [hstep] at hst; cases hst
    have henv := bindVals_one hbv; subst henv
    have hsteps := steps_loadView1 P host I (rest := rest) (w := w) hat hcv (hinv.body ▸ hci) hti hkind hTi hpart
      hxCell hgetV (hinv.envSize ▸ hv)
    refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, ?_, hrel⟩
    rw [hpost]
    have hset := hinv.setVal (v := o2.v) (x := partV) (c := o2.ck) (dU' := o2.x :: o2.p :: o2.preExit.dU)
      (fun j hj => insert_ne (fun h => by
        subst h
        rcases List.mem_cons.mp hj with h1 | h2
        · exact hxp h1
        · exact hxU h2))
      (fun j hj => List.mem_cons_of_mem _ hj) hv
      (by rw [hrvV]; simp only [evalOp, Std.TreeMap.getElem?_insert_self, Option.bind_some]; exact hvrV)
      (fun j hj => by rw [hrvV] at hj; cases hj; exact List.mem_cons_self)
    simpa [HeadObj2.midAbs] using hset
  | exit hst => simp only [HeadObj2.inst] at hst; rw [hstep] at hst; cases hst
  | ub hst => simp only [HeadObj2.inst] at hst; rw [hstep] at hst; cases hst
  | alloca hst => simp [HeadObj2.inst] at hst
  | objAlloc hst => simp [HeadObj2.inst] at hst
  | malloc hst => simp [HeadObj2.inst] at hst
  | exhausted hst => simp [HeadObj2.inst] at hst

end Sound

end Fe.Link2
