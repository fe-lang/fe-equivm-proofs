import Fe.Sonatina.Link2.Slots

/-!
# Template A7: a body's entry (`s4/link2/POC-PLAN.md` §3.4, tip T2b)

The frame `enter` makes for a call of a normalized body, against the H environment its U function's parameters bind:
each `param index → value v` input of the body is the U parameter the plan says carries argument `index` (or nothing,
for an erased value), and each root is a provider root held by the U parameter that carries the caller's effect
argument of its provider, as a whole-slot place in the root's space, or a local slot U promotes to SSA values (C8)
(`entryOk`).  `enter_sound`: from arguments related to the U values (`ArgsRel`), `enter` makes, with no host operation,
a fresh empty cell per local slot (`pushSlots`) and a frame at the body's entry block that `Inv` relates to the
parameters' environment, under the checker's state `entryAbs` (the inputs' values defined, of their arguments' classes,
the parameters bound, no slot value known), the frame's own cells those from the call's on.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HEnv bindVals evalOp)

/-! ## The check -/

/-- The effect argument of provider `q`. -/
def effectOf (effects : Array (Nat × Ref)) (q : Nat) : Option Ref := (effects.find? (·.1 == q)).map (·.2)

/-- U holds the value `v` of class `c`, argument `index`, as the U parameter that carries that argument, or nowhere
    if it is erased. -/
def argHeld (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) (index : Nat) (v : ValueId) (c : Class) : Bool :=
  (c == .erased && valIs r v none) || (List.range params.length).any fun j =>
    match params[j]? with
    | some (k, _) => r.params[j]? == some ⟨.param index, c⟩ && valIs r v (some (.var k))
    | none => false

/-- The class of argument `index` as the plan takes it: that of the first plan parameter that carries it, or erased if
    none does. -/
def inputClass (r : FnRec) (index : Nat) : Class :=
  ((r.params.find? (·.input == .param index)).map (·.cls)).getD .erased

/-- The U parameter that carries argument `index`, and its class: the first plan parameter's that carries it. -/
def carrier? (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) (index : Nat) : Option (Nat × Class) :=
  ((r.params.zip params).find? (·.1.input == .param index)).map fun q => (q.2.1, q.1.cls)

/-- `ty` is a type of `P` and no capability: `materialize` keeps a value of it. -/
def plainTy (P : Program) (ty : TypeId) : Bool :=
  match (P.types[ty]?).map (·.kind) with
  | some (TyKind.capability ..) | none => false
  | _ => true

/-- The value `emptyValue` makes for a root object (`item`, `tuple`, `closure`, or `struct` of such), `none` when
    `emptyValue` would fail or exhaust `fuel`. -/
def emptyRootVal? (P : Program) : Nat → TypeId → Option Value
  | fuel, ty => do
    let info ← P.types[ty]?
    match info.kind with
    | .item => pure .item
    | .tuple fields | .closure fields =>
      match fuel with
      | 0 => none
      | fuel + 1 => .agg <$> fields.mapM (emptyRootVal? P fuel)
    | .struct fields =>
      match fuel with
      | 0 => none
      | fuel + 1 => .agg <$> fields.mapM (fun f => emptyRootVal? P fuel f.ty)
    | _ => none

/-- An input of the body, no session copy: argument `index` taken as a value of its class, the plan's (`inputClass`),
    held as the plan says, the class of the value's type unless the plan erases the argument (then it is unread) or the
    plan takes a capability value as a `stateRef` in storage/transient (`materialize` keeps a reference); or written to a
    parameter's place U promotes to SSA values (`ssaSlot`), of a type that is no capability, the U parameter that carries
    the argument of a class that reads no cell. -/
def inputOk (P : Program) (b : Body) (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) (input : Input) : Bool :=
  match input.input, input.target with
  | .param index _ sc, .value v =>
    !sc && decide (v < b.values.size) && decide (index < r.arity) &&
      let ic := inputClass r index
      argHeld r params index v ic &&
      match ic with
      | .stateRef _ | .obj _ => (b.values[v]?).any (fun info => capTy P info.ty)
      | .erased => (valClass P b v).isSome
      | _ => valClass P b v == some ic
  | .param index _ sc, .root k =>
    !sc && decide (index < r.arity) && ssaSlot b r k && (b.roots[k]?).any (fun info => plainTy P info.ty) &&
      (carrier? r params index).any fun q =>
        q.2.cellFree && (match r.root k with | some (.param p) => q.1 == p | _ => true)
  | _, _ => false

/-- Where an input puts its argument: a value, or a root. -/
def targetKey : InputTarget → Nat × Nat
  | .value v => (0, v)
  | .root k => (1, k)

/-- A root of the body: a provider root, of a `uses` parameter or a contract field, held by the U parameter that carries
    the caller's effect argument of its provider, as a whole-slot place in the root's space; a root provider's root
    erased in U whose type has an `emptyValue`; or a local slot U promotes to SSA values (C8), or a parameter's place
    it promotes. -/
def rootOk (P : Program) (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) (k : RootId) (info : RootInfo) : Bool :=
  match info.kind, r.root k with
  | .provider bd, some (.param p) =>
    (match bd.source with
      | .usesParam _ | .contractField _ => true
      | .rootProvider => false) &&
    (List.range params.length).any fun j =>
      params[j]?.map (·.1) == some p && r.params[j]? == some ⟨.effect bd.provider, .stateRef info.space⟩
  | .provider bd, some .erased =>
    (match bd.source with
      | .rootProvider => true
      | _ => false) &&
    (emptyRootVal? P (P.types.size + 1) info.ty).isSome
  | .localSlot _, some .ssa | .paramPlace _, some .ssa => true
  | .localSlot _, some (.param p) | .paramPlace _, some (.param p) => (params.map (·.1)).contains p
  | _, _ => false

/-- A7: the body against its U function's parameters `params`: as many arguments as the plan's origin, one plan
    parameter per U parameter, the U parameters distinct, every root and input as above, no two inputs to one value or
    root, no drop flag updated, and every root the plan names held by a U parameter. -/
def entryOk (P : Program) (b : Body) (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) : Bool :=
  b.paramCount == r.arity && r.params.length == params.length && decide (params.map (·.1)).Nodup &&
    b.drops.all (·.updates.isEmpty) &&
    (List.range b.roots.size).all (fun k => match b.roots[k]? with
      | some info => rootOk P r params k info
      | none => false) &&
    b.inputs.all (inputOk P b r params) && decide (b.inputs.toList.map (targetKey ·.target)).Nodup &&
    r.roots.all fun (_, src) => match src with
      | .param p => (params.map (·.1)).contains p
      | _ => true

/-- The N values the inputs define, each of its argument's class (`inputClass`). -/
def inputVals (r : FnRec) (b : Body) : List (ValueId × Class) :=
  b.inputs.toList.filterMap fun input => match input.input, input.target with
    | .param index _ _, .value v => some (v, inputClass r index)
    | _, _ => none

/-- Like `inputVals`, additionally assigning `.erasedCap` to erased capability parameters when `allowCap = true`. -/
def inputValsB (allowCap : Bool) (P : Program) (r : FnRec) (b : Body) : List (ValueId × Class) :=
  b.inputs.toList.filterMap fun input => match input.input, input.target with
    | .param index _ _, .value v =>
      let c := inputClass r index
      let isCap : Bool :=
        match b.values[v]?.bind (fun info => P.types[info.ty]?) with
        | some ti => match ti.kind with | .capability .. => true | _ => false
        | none => false
      let c' := if allowCap && c == .erased && isCap then .erasedCap else c
      some (v, c')
    | _, _ => none

/-- Entry `.snap` value parameters (uniquely bound in `dN`): each points either to a caller-owned cell `< base` or
    to a fresh cell materialized after `pushRoots`, hence disjoint from every promoted local slot cell of this frame. -/
def inputExtSnaps (dN : List (ValueId × Class)) : List ValueId :=
  dN.filterMap fun (v, c) => match c with
    | .snap _ => if dN.countP (·.1 == v) == 1 then some v else none
    | _ => none

/-- The slot state the root inputs give: each parameter's place holds what the U parameter that carries its argument
    holds, of that parameter's class. -/
def inputSlots (r : FnRec) (b : Body) (params : List (Nat × Fe.Sonatina.Ty)) : SlotAbs :=
  { slots := b.inputs.toList.filterMap fun input => match input.input, input.target with
      | .param index _ _, .root k => (carrier? r params index).map fun q => (k, .var q.1, q.2)
      | _, _ => none }

/-- The checker's state at the body's entry: the inputs' values defined, of their arguments' classes, the U parameters
    `params` bound, the parameters' places U promotes holding their arguments (`inputSlots`). -/
def entryAbs (_P : Program) (b : Body) (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) : Abs :=
  let dN := inputVals r b
  { dN, dU := params.map (·.1), slots := { inputSlots r b params with extSnaps := inputExtSnaps dN } }

/-- Budgeted entry state: identical to `entryAbs` when `allowCap = false`, and promotes erased capability parameters
    to `.erasedCap` when `allowCap = true`. -/
def entryAbsB (allowCap : Bool) (P : Program) (b : Body) (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) : Abs :=
  let dN := inputValsB allowCap P r b
  { dN, dU := params.map (·.1), slots := { inputSlots r b params with extSnaps := inputExtSnaps dN } }

theorem entryAbsB_false (P : Program) (b : Body) (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) :
    entryAbsB false P b r params = entryAbs P b r params := by
  simp [entryAbsB, entryAbs, inputValsB, inputVals]

/-! ## The frame `enter` makes -/

/-- Whether `enter` allocates a fresh cell for root `info` given `effects`: a local slot, a parameter's place, or a
    root provider whose provider is absent from `effects`. -/
def allocRoot (effects : Array (Nat × Ref)) (info : RootInfo) : Bool :=
  match info.kind with
  | .localSlot _ | .paramPlace _ => true
  | .provider bd => match bd.source with
    | .rootProvider => (effectOf effects bd.provider).isNone
    | _ => false
  | _ => false

theorem slotRoot_allocRoot {effects : Array (Nat × Ref)} {info : RootInfo} (h : slotRoot info = true) :
    allocRoot effects info = true := by
  unfold slotRoot at h
  unfold allocRoot
  split at h <;> simp_all

/-- Where a root is at the start of a call, `n` the next fresh cell: a `uses` or contract-field provider's, its
    provider's effect argument; a root provider's, its effect argument or the fresh cell `n`; a local slot or a
    parameter's place, the cell `n`. -/
def rootRefAt (effects : Array (Nat × Ref)) (n : Nat) (info : RootInfo) : Option Ref :=
  match info.kind with
  | .provider bd =>
    match bd.source with
    | .rootProvider => (effectOf effects bd.provider).or (some (.cell n []))
    | _ => effectOf effects bd.provider
  | .localSlot _ | .paramPlace _ => some (.cell n [])
  | _ => none

/-- The roots' locations at the start of a call, `n` the next fresh cell. -/
def rootsFrom (effects : Array (Nat × Ref)) : Nat → List RootInfo → List (Option Ref)
  | _, [] => []
  | n, info :: L => rootRefAt effects n info :: rootsFrom effects (if allocRoot effects info then n + 1 else n) L

/-- One step of `pushRoots`: pushes the fresh cell `enter` allocates for `info` if `allocRoot effects info`. -/
def pushRootStep (P : Program) (effects : Array (Nat × Ref)) (s : InterpState) (info : RootInfo) : InterpState :=
  match info.kind with
  | .localSlot _ | .paramPlace _ => { s with cells := s.cells.push none, tys := s.tys.push info.ty }
  | .provider bd =>
    match bd.source with
    | .rootProvider =>
      match effectOf effects bd.provider with
      | some _ => s
      | none => { s with cells := s.cells.push (emptyRootVal? P (P.types.size + 1) info.ty), tys := s.tys.push info.ty }
    | _ => s
  | _ => s

/-- The cells `s` with a fresh cell per allocated root of `L`, in order: the cells `enter` makes. -/
def pushRoots (P : Program) (effects : Array (Nat × Ref)) (s : InterpState) : List RootInfo → InterpState
  | [] => s
  | info :: L => pushRoots P effects (pushRootStep P effects s info) L

/-- The allocated roots of `L` before its root `k`. -/
def allocsBefore (effects : Array (Nat × Ref)) (L : List RootInfo) (k : Nat) : Nat :=
  ((L.take k).filter (allocRoot effects)).length

/-- The frame of a call of `func`, before its inputs, `n` the first fresh cell. -/
def frame0 (func : FuncId) (b : Body) (effects : Array (Nat × Ref)) (n : Nat) : Frame :=
  { func, body := b, block := b.entry, stmt := 0, env := Array.replicate b.values.size none,
    roots := (rootsFrom effects n b.roots.toList).toArray, borrows := #[], pending := none, sessions := #[],
    flags := (b.drops.map (·.flags)).getD #[] }

/-! ## The fresh cells of the roots -/

theorem effectOf_mem {effects : Array (Nat × Ref)} {q : Nat} {ref : Ref} (h : effectOf effects q = some ref) :
    (q, ref) ∈ effects := by
  simp only [effectOf, Option.map_eq_some_iff] at h
  obtain ⟨⟨q', ref'⟩, hf, rfl⟩ := h
  have hmem := Array.mem_of_find?_eq_some hf
  have hq := Array.find?_some hf
  simp only [beq_iff_eq] at hq
  subst hq
  exact hmem

theorem list_mapM_opt_run {α β : Type} {f : α → Option β} {g : α → InterpM Env World β} :
    ∀ {xs : List α} {ys : List β} (s : InterpState),
      (∀ x ∈ xs, ∀ y, f x = some y → (g x).run s = pure (y, s)) →
      xs.mapM f = some ys → (xs.mapM g).run s = pure (ys, s)
  | [], ys, s, _, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    cases h
    rfl
  | x :: xs, ys, s, hf, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hzs : xs.mapM f with
      | none => simp [hx, hzs] at h
      | some zs =>
        simp only [hx, hzs, bind, Option.bind, pure, Option.some.injEq] at h
        cases h
        simp only [List.mapM_cons, StateT.run_bind, hf x List.mem_cons_self y hx, pure_bind]
        rw [list_mapM_opt_run s (fun a ha => hf a (List.mem_cons_of_mem _ ha)) hzs]
        rfl

theorem array_mapM_opt_run {α β : Type} {f : α → Option β} {g : α → InterpM Env World β} {xs : Array α}
    {ys : Array β} (s : InterpState)
    (hf : ∀ x ∈ xs.toList, ∀ y, f x = some y → (g x).run s = pure (y, s))
    (hm : xs.mapM f = some ys) : (xs.mapM g).run s = pure (ys, s) := by
  rw [Array.mapM_eq_mapM_toList] at hm ⊢
  cases hzs : xs.toList.mapM f with
  | none => simp [hzs] at hm
  | some zs =>
    simp only [hzs, Functor.map, Option.map, Option.some.injEq] at hm
    cases hm
    rw [StateT.run_map, list_mapM_opt_run s hf hzs]
    rfl

theorem emptyValue_root_run {P : Program} : ∀ (fuel : Nat) (ty : TypeId) (v : Value) (s : InterpState),
    emptyRootVal? P fuel ty = some v →
    (emptyValue P fuel ty : InterpM Env World Value).run s = pure (v, s)
  | 0, ty, v, s, h => by
    unfold emptyRootVal? at h
    cases ht : P.types[ty]? with
    | none => simp [ht] at h
    | some info =>
      simp only [ht, bind, Option.bind] at h
      unfold emptyValue
      simp only [typeInfo, ht, expectSome_some, pure_bind]
      cases hk : info.kind <;> simp [hk] at h
      cases h; rfl
  | fuel' + 1, ty, v, s, h => by
    unfold emptyRootVal? at h
    cases ht : P.types[ty]? with
    | none => simp [ht] at h
    | some info =>
      simp only [ht, bind, Option.bind] at h
      unfold emptyValue
      simp only [typeInfo, ht, expectSome_some, pure_bind]
      cases hk : info.kind with
      | item => simp only [hk] at h; cases h; rfl
      | tuple fields =>
        simp only [hk] at h
        cases hm : Array.mapM (emptyRootVal? P fuel') fields with
        | none => simp [hm] at h
        | some elems =>
          simp only [hm] at h
          cases h
          rw [StateT.run_map, array_mapM_opt_run s (fun a _ y hy => emptyValue_root_run fuel' a y s hy) hm]
          rfl
      | closure fields =>
        simp only [hk] at h
        cases hm : Array.mapM (emptyRootVal? P fuel') fields with
        | none => simp [hm] at h
        | some elems =>
          simp only [hm] at h
          cases h
          rw [StateT.run_map, array_mapM_opt_run s (fun a _ y hy => emptyValue_root_run fuel' a y s hy) hm]
          rfl
      | struct fields =>
        simp only [hk] at h
        cases hm : Array.mapM (fun f => emptyRootVal? P fuel' f.ty) fields with
        | none => simp [hm] at h
        | some elems =>
          simp only [hm] at h
          cases h
          rw [StateT.run_map, array_mapM_opt_run s (fun f _ y hy => emptyValue_root_run fuel' f.ty y s hy) hm]
          rfl
      | _ => simp [hk] at h

theorem pushRootStep_size (P : Program) (effects : Array (Nat × Ref)) (s : InterpState) (info : RootInfo) :
    (pushRootStep P effects s info).cells.size = s.cells.size + (if allocRoot effects info then 1 else 0) := by
  unfold pushRootStep allocRoot
  cases info.kind with
  | localSlot _ | paramPlace _ => simp
  | provider bd =>
    cases hsrc : bd.source with
    | rootProvider =>
      cases he : effectOf effects bd.provider <;> simp [hsrc, he]
    | _ => simp [hsrc]
  | _ => simp

theorem pushRootStep_keep (P : Program) (effects : Array (Nat × Ref)) (s : InterpState) (info : RootInfo) :
    CellsKeep s.cells.size s (pushRootStep P effects s info) := by
  unfold pushRootStep
  split
  · refine ⟨by simp, fun id hid _ => by simp [Array.getElem?_push, Nat.ne_of_lt hid], fun _ h _ => by simp at h, fun id hid x hx => ⟨x, by simp [Array.getElem?_push, Nat.ne_of_lt hid, hx]⟩⟩
  · refine ⟨by simp, fun id hid _ => by simp [Array.getElem?_push, Nat.ne_of_lt hid], fun _ h _ => by simp at h, fun id hid x hx => ⟨x, by simp [Array.getElem?_push, Nat.ne_of_lt hid, hx]⟩⟩
  · split
    · split
      · exact CellsKeep.refl _ s
      · refine ⟨by simp, fun id hid _ => by simp [Array.getElem?_push, Nat.ne_of_lt hid], fun _ h _ => by simp at h, fun id hid x hx => ⟨x, by simp [Array.getElem?_push, Nat.ne_of_lt hid, hx]⟩⟩
    · exact CellsKeep.refl _ s
  · exact CellsKeep.refl _ s

theorem rootsFrom_get (effects : Array (Nat × Ref)) :
    ∀ (L : List RootInfo) (n k : Nat) {info : RootInfo}, L[k]? = some info →
      (rootsFrom effects n L)[k]? = some (rootRefAt effects (n + allocsBefore effects L k) info)
  | [], _, _, _, h => by simp at h
  | i :: L, n, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [rootsFrom, allocsBefore]
  | i :: L, n, k + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [rootsFrom, List.getElem?_cons_succ]
    rw [rootsFrom_get effects L _ k h]
    congr 2
    simp only [allocsBefore, List.take_succ_cons, List.filter_cons]
    split <;> simp_all
    omega

theorem allocsBefore_lt (effects : Array (Nat × Ref)) :
    ∀ (L : List RootInfo) (k : Nat) {info : RootInfo}, L[k]? = some info →
      allocRoot effects info = true → allocsBefore effects L k < (L.filter (allocRoot effects)).length
  | [], _, _, h, _ => by simp at h
  | i :: L, 0, _, h, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [allocsBefore, hs]
  | i :: L, k + 1, _, h, hs => by
    have := allocsBefore_lt effects L k h hs
    simp only [allocsBefore, List.take_succ_cons, List.filter_cons] at this ⊢
    split <;> simp_all

theorem allocsBefore_strict (effects : Array (Nat × Ref)) :
    ∀ (L : List RootInfo) (k₁ k₂ : Nat) {info : RootInfo}, k₁ < k₂ →
      L[k₁]? = some info → allocRoot effects info = true → allocsBefore effects L k₁ < allocsBefore effects L k₂
  | [], _, _, _, _, h, _ => by simp at h
  | i :: L, 0, k₂ + 1, _, _, h, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [allocsBefore, hs]
  | i :: L, k₁ + 1, k₂ + 1, _, hlt, h, hs => by
    have := allocsBefore_strict effects L k₁ k₂ (by omega) h hs
    simp only [allocsBefore, List.take_succ_cons, List.filter_cons] at this ⊢
    split <;> simp <;> omega
  | _ :: _, _, 0, _, hlt, _, _ => by omega

/-- Two allocated roots of `L` before which as many lie are the same. -/
theorem allocsBefore_inj {effects : Array (Nat × Ref)} {L : List RootInfo} {k₁ k₂ : Nat} {i₁ i₂ : RootInfo}
    (h₁ : L[k₁]? = some i₁) (hs₁ : allocRoot effects i₁ = true) (h₂ : L[k₂]? = some i₂)
    (hs₂ : allocRoot effects i₂ = true) (he : allocsBefore effects L k₁ = allocsBefore effects L k₂) : k₁ = k₂ := by
  rcases Nat.lt_trichotomy k₁ k₂ with hl | rfl | hl
  · exact absurd he (Nat.ne_of_lt (allocsBefore_strict effects L _ _ hl h₁ hs₁))
  · rfl
  · exact absurd he.symm (Nat.ne_of_lt (allocsBefore_strict effects L _ _ hl h₂ hs₂))

theorem pushRoots_size (P : Program) (effects : Array (Nat × Ref)) :
    ∀ (s : InterpState) (L : List RootInfo),
      (pushRoots P effects s L).cells.size = s.cells.size + (L.filter (allocRoot effects)).length
  | _, [] => rfl
  | s, i :: L => by
    simp only [pushRoots, List.filter_cons]
    rw [pushRoots_size, pushRootStep_size]
    split
    · simp; omega
    · simp

theorem pushRoots_keep (P : Program) (effects : Array (Nat × Ref)) :
    ∀ (s : InterpState) (L : List RootInfo), CellsKeep s.cells.size s (pushRoots P effects s L)
  | s, [] => CellsKeep.refl _ s
  | s, i :: L =>
    CellsKeep.trans (pushRootStep_keep P effects s i)
      ((pushRoots_keep P effects _ L).mono (by rw [pushRootStep_size]; omega)) rfl

/-- A fresh cell. -/
theorem newCell_run {ρ σ : Type} (s : InterpState) (ty : TypeId) (v : Option Value) :
    (newCell ty v : InterpM ρ σ Nat).run s = pure (s.cells.size, { s with cells := s.cells.push v, tys := s.tys.push ty }) :=
  rfl

/-- The roots' locations, each root's from the cells before it. -/
theorem mapM_roots_run {P : Program} {effects : Array (Nat × Ref)} {F : RootInfo → InterpM Env World (Option Ref)} :
    ∀ (L : List RootInfo) (s : InterpState),
      (∀ info ∈ L, ∀ s : InterpState, (F info).run s = pure (rootRefAt effects s.cells.size info, pushRootStep P effects s info)) →
      (L.mapM F).run s = pure (rootsFrom effects s.cells.size L, pushRoots P effects s L)
  | [], _, _ => rfl
  | info :: L, s, h => by
    simp only [List.mapM_cons, StateT.run_bind, h info List.mem_cons_self s, pure_bind]
    rw [mapM_roots_run L _ (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    simp only [pure_bind, StateT.run_pure, rootsFrom, pushRoots, pushRootStep_size]
    split <;> rfl

/-- `materialize` of `x` at the type `ty` of `P`, against the cells `s`: a capability's argument that is no reference
    goes to a fresh cell. -/
def matRun (P : Program) (ty : TypeId) (x : Value) (s : InterpState) : Value × InterpState :=
  match (P.types[ty]?).map (·.kind), x with
  | some (TyKind.capability ..), .ref r => (.ref r, s)
  | some (TyKind.capability _ target), x =>
    (.ref (.cell s.cells.size []), { s with cells := s.cells.push (some x), tys := s.tys.push target })
  | _, x => (x, s)

/-- The frame and the cells after an input, `b` the body: argument `index` defines value `v` as `materialize` makes
    it, or is written to the cell of root `k`. -/
def stepInput (P : Program) (b : Body) (args : Array Value) (q : Frame × InterpState) (input : Input) :
    Frame × InterpState :=
  match input.input, input.target with
  | .param index _ _, .value v =>
    let m := matRun P ((b.values[v]?.map (·.ty)).getD 0) (args[index]?.getD default) q.2
    (q.1.setVal v m.1, m.2)
  | .param index _ _, .root k =>
    match q.1.roots[k]? with
    | some (some (.cell c [])) => (q.1, q.2.setCell c (args[index]?.getD default))
    | _ => q
  | _, _ => q

theorem noFlags_of {b : Body} (h : b.drops.all (·.updates.isEmpty) = true) : NoFlags b := by
  intro d hd
  rw [hd] at h
  simpa using h

/-- `materialize` at a type of `P`. -/
theorem materialize_run {P : Program} {ty : TypeId} {info : TypeInfo} (h : P.types[ty]? = some info) (x : Value)
    (s : InterpState) : (materialize P ty x : InterpM Env World Value).run s = pure (matRun P ty x s) := by
  unfold materialize matRun
  simp only [typeInfo, h, expectSome_some, pure_bind, Option.map_some]
  generalize info.kind = k
  cases k <;> cases x <;> rfl

/-- A reference, or a value of a type that is no capability: `materialize` keeps it, and the cells. -/
theorem matRun_keep {P : Program} {ty : TypeId} {x : Value} (s : InterpState)
    (hx : capTy P ty = true → ∃ r, x = .ref r) : matRun P ty x s = (x, s) := by
  cases hk : (P.types[ty]?).map (·.kind) with
  | none => simp [matRun, hk]
  | some k =>
    cases k with
    | capability ck target =>
      obtain ⟨r, rfl⟩ := hx (by simp [capTy, hk])
      simp [matRun, hk]
    | _ => simp [matRun, hk]

/-- `materialize` keeps the cells it finds. -/
theorem matRun_cells (P : Program) (ty : TypeId) (x : Value) (s : InterpState) :
    CellsKeep s.cells.size s (matRun P ty x s).2 := by
  unfold matRun
  split
  · exact CellsKeep.refl _ s
  · exact ⟨by simp, fun id hid _ => by simp [Array.getElem?_push, Nat.ne_of_lt hid], fun _ h _ => by simp at h, fun id hid x hx => ⟨x, by simp [Array.getElem?_push, Nat.ne_of_lt hid, hx]⟩⟩
  · exact CellsKeep.refl _ s

/-- A `foldlM` in `InterpM` each of whose steps, while `Q` holds, is a function of the value and the cells. -/
theorem foldlM_run {ρ σ α β : Type} {f : β → α → InterpM ρ σ β} {g : β × InterpState → α → β × InterpState}
    {Q : β × InterpState → Prop} :
    ∀ {l : List α} {b : β} {s : InterpState},
      (∀ x ∈ l, ∀ b s, Q (b, s) → (f b x).run s = pure (g (b, s) x) ∧ Q (g (b, s) x)) → Q (b, s) →
      (l.foldlM f b).run s = pure (l.foldl g (b, s))
  | [], _, _, _, _ => rfl
  | x :: l, b, s, h, hq => by
    obtain ⟨he, hq'⟩ := h x List.mem_cons_self b s hq
    rw [List.foldlM_cons, StateT.run_bind, he, pure_bind]
    exact foldlM_run (fun y hy b' s' hb' => h y (List.mem_cons_of_mem _ hy) b' s' hb') hq'

/-- A value of a capability type's class, other than nothing, is a reference. -/
theorem ref_of_capTy {P : Program} {ty : TypeId} {c : Class} {W : W} {s : InterpState} {a : Value}
    {h : Option Fe.Sonatina.H.Val} (hcl : classOf P ty = some c) (hcap : capTy P ty = true) (hc : c ≠ .erased)
    (hr : ValRel W s c a h) : ∃ r, a = .ref r := by
  rcases classOf_capTy hcl hcap with rfl | ⟨t, rfl⟩ | rfl
  · exact absurd rfl hc
  · cases a <;> first | exact ⟨_, rfl⟩ | simp [ValRel] at hr
  · cases a <;> first | exact ⟨_, rfl⟩ | simp [ValRel] at hr

/-- The bound value of the `j`-th of distinct parameters. -/
theorem bindVals_get {structs : List (String × List Fe.Sonatina.Ty)} {params : List (Nat × Fe.Sonatina.Ty)}
    {vs : List Fe.Sonatina.H.Val} {env : HEnv} (hp : bindVals structs {} params vs = some env)
    (hnd : (params.map (·.1)).Nodup) {j k : Nat} {ty : Fe.Sonatina.Ty} {x : Fe.Sonatina.H.Val}
    (hj : params[j]? = some (k, ty)) (hx : vs[j]? = some x) : env[k]? = some x := by
  unfold bindVals at hp
  split at hp
  · next hc =>
    cases hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hlen := hc.1
    -- the pair `((k, ty), x)` of the zip, whose key no later pair has
    suffices ∀ (L : List ((Nat × Fe.Sonatina.Ty) × Fe.Sonatina.H.Val)) (e : HEnv),
        (L.map (·.1.1)).Nodup → ((k, ty), x) ∈ L →
        (L.foldl (fun env (d, v) => env.insert d.1 v) e)[k]? = some x by
      apply this
      · have hz : (params.zip vs).map Prod.fst = params := List.map_fst_zip (by omega)
        rw [show (fun x : (Nat × Fe.Sonatina.Ty) × Fe.Sonatina.H.Val => x.1.1) = Prod.fst ∘ Prod.fst from rfl,
          ← List.map_map, hz]
        exact hnd
      · exact List.mem_iff_getElem?.mpr ⟨j, by simp [List.getElem?_zip_eq_some, hj, hx]⟩
    intro L
    induction L with
    | nil => intro _ _ h; cases h
    | cons p L ih =>
      intro e hnd' hm
      simp only [List.map_cons, List.nodup_cons] at hnd'
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hm
      · -- the key is not in the rest: the rest leaves it
        have keep : ∀ (L' : List ((Nat × Fe.Sonatina.Ty) × Fe.Sonatina.H.Val)) (e' : HEnv),
            k ∉ L'.map (·.1.1) → (L'.foldl (fun env (d, v) => env.insert d.1 v) e')[k]? = e'[k]? := by
          intro L'
          induction L' with
          | nil => intro _ _; rfl
          | cons q L' ih' =>
            intro e' hk
            simp only [List.map_cons, List.mem_cons, not_or] at hk
            simp only [List.foldl_cons]
            rw [ih' _ hk.2, insert_ne (Ne.symm hk.1)]
        rw [keep _ _ hnd'.1]
        exact Std.TreeMap.getElem?_insert_self
      · exact ih _ hnd'.2 hm
  · cases hp

/-- Every 256-bit integer `bindVals` binds from `{}` is below `2 ^ 256`. -/
theorem bindVals_empty_int_lt {structs : List (String × List Fe.Sonatina.Ty)} {params : List (Nat × Fe.Sonatina.Ty)}
    {vs : List Fe.Sonatina.H.Val} {env : HEnv} (hp : bindVals structs {} params vs = some env)
    {p ad : Nat} (he : env[p]? = some (.int 256 ad)) : ad < 2 ^ 256 := by
  unfold bindVals at hp
  split at hp
  · next hc =>
    cases hp
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    suffices ∀ (L : List ((Nat × Fe.Sonatina.Ty) × Fe.Sonatina.H.Val)) (e : HEnv),
        (∀ x ∈ L, x.2.fitsIn structs x.1.2 = true) →
        (∀ ad', e[p]? = some (.int 256 ad') → ad' < 2 ^ 256) →
        ∀ ad', (L.foldl (fun e (d, v) => e.insert d.1 v) e)[p]? = some (.int 256 ad') → ad' < 2 ^ 256 by
      exact this (params.zip vs) {} (fun x hx => by simpa using hc.2 x hx) (fun _ h => by simp at h) ad he
    intro L
    induction L with
    | nil => intro e _ he0 ad' h; exact he0 ad' h
    | cons q L ih =>
      rcases q with ⟨⟨d, ty⟩, v⟩
      intro e hfit he0 ad' h
      simp only [List.foldl_cons] at h
      apply ih _ (fun x hx => hfit x (List.mem_cons_of_mem _ hx)) _ ad' h
      intro ad'' hq
      by_cases hqp : d = p
      · subst hqp
        rw [Std.TreeMap.getElem?_insert_self] at hq
        have hfq := hfit ((d, ty), v) List.mem_cons_self
        rw [Option.some.inj hq] at hfq
        cases ty <;> simp_all [Fe.Sonatina.H.Val.fitsIn]
      · rw [insert_ne hqp] at hq
        exact he0 ad'' hq
  · cases hp

/-- An input `entryOk` accepts: argument `index` taken as value `v`, of its argument's class (the value's type's, or
    erased); or written to a parameter's place `k` U promotes, the U parameter `p` carrying it at a class `c`. -/
theorem inputOk_cases {P : Program} {b : Body} {r : FnRec} {params : List (Nat × Fe.Sonatina.Ty)} {input : Input}
    (h : inputOk P b r params input = true) :
    (∃ index sp v info tinfo, input = ⟨.param index sp false, .value v⟩ ∧ v < b.values.size ∧ index < r.arity ∧
      b.values[v]? = some info ∧ P.types[info.ty]? = some tinfo ∧ argHeld r params index v (inputClass r index) = true ∧
      ((∃ c, valClass P b v = some c ∧ (c = inputClass r index ∨ inputClass r index = .erased)) ∨
        (((∃ sp', inputClass r index = .stateRef sp') ∨ (∃ c', inputClass r index = .obj c')) ∧
          capTy P info.ty = true))) ∨
    (∃ index sp k info p c, input = ⟨.param index sp false, .root k⟩ ∧ index < r.arity ∧ ssaSlot b r k = true ∧
      b.roots[k]? = some info ∧ plainTy P info.ty = true ∧ carrier? r params index = some (p, c) ∧
      c.cellFree = true) := by
  obtain ⟨inp, tgt⟩ := input
  cases inp with
  | effect => cases tgt <;> simp [inputOk] at h
  | param index sp sc =>
    cases tgt with
    | root k =>
      simp only [inputOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Option.any_eq_true] at h
      obtain ⟨⟨⟨⟨hsc, hi⟩, hs⟩, info, hk, hpl⟩, ⟨p, c⟩, hc, hcf, -⟩ := h
      subst hsc
      exact .inr ⟨index, sp, k, info, p, c, rfl, hi, hs, hk, hpl, hc, hcf⟩
    | value v =>
      simp only [inputOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨⟨⟨hsc, hv⟩, hi⟩, hheld, hc⟩ := h
      subst hsc
      obtain ⟨info, hinfo⟩ : ∃ info, b.values[v]? = some info := ⟨_, Array.getElem?_eq_getElem hv⟩
      cases hic : inputClass r index with
      | stateRef sp' =>
        rw [hic] at hc
        simp only [Option.any_eq_true, hinfo, Option.some.injEq, exists_eq_left'] at hc
        obtain ⟨tinfo, _, _, hti, _⟩ := capTy_some hc
        exact .inl ⟨index, sp, v, info, tinfo, rfl, hv, hi, hinfo, hti, hheld, .inr ⟨.inl ⟨sp', hic⟩, hc⟩⟩
      | obj c' =>
        rw [hic] at hc
        simp only [Option.any_eq_true, hinfo, Option.some.injEq, exists_eq_left'] at hc
        obtain ⟨tinfo, _, _, hti, _⟩ := capTy_some hc
        exact .inl ⟨index, sp, v, info, tinfo, rfl, hv, hi, hinfo, hti, hheld, .inr ⟨.inr ⟨c', hic⟩, hc⟩⟩
      | erased =>
        rw [hic] at hc
        obtain ⟨c, hvc⟩ := Option.isSome_iff_exists.mp hc
        obtain ⟨tinfo, hti⟩ : ∃ tinfo, P.types[info.ty]? = some tinfo := by
          cases ht : P.types[info.ty]? with
          | none => simp [valClass, hinfo, classOf_none ht] at hvc
          | some tinfo => exact ⟨tinfo, rfl⟩
        exact .inl ⟨index, sp, v, info, tinfo, rfl, hv, hi, hinfo, hti, hheld, .inl ⟨c, hvc, .inr hic⟩⟩
      | _ =>
        all_goals
          rw [hic] at hc
          simp only [beq_iff_eq] at hc
          obtain ⟨tinfo, hti⟩ : ∃ tinfo, P.types[info.ty]? = some tinfo := by
            cases ht : P.types[info.ty]? with
            | none => simp [valClass, hinfo, classOf_none ht] at hc
            | some tinfo => exact ⟨tinfo, rfl⟩
          exact .inl ⟨index, sp, v, info, tinfo, rfl, hv, hi, hinfo, hti, hheld, .inl ⟨_, hc, .inl hic.symm⟩⟩

/-- The U parameter `carrier?` names, at the plan parameter that carries the argument. -/
theorem carrier?_spec {r : FnRec} {params : List (Nat × Fe.Sonatina.Ty)} {index p : Nat} {c : Class}
    (h : carrier? r params index = some (p, c)) :
    ∃ (j : Nat) (ty : Fe.Sonatina.Ty), params[j]? = some (p, ty) ∧ r.params[j]? = some ⟨.param index, c⟩ := by
  simp only [carrier?, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, p', ty⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hp := List.find?_some hf
  simp only [beq_iff_eq] at hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hf)
  rw [List.getElem?_zip_eq_some] at hj
  refine ⟨j, ty, hj.2, ?_⟩
  rw [hj.1]
  obtain ⟨inp, cls⟩ := pr
  simp only at hp
  subst hp
  rfl

/-- The checks of `entryOk`, as propositions. -/
structure EntryFacts (P : Program) (b : Body) (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) : Prop where
  arity : b.paramCount = r.arity
  plen : r.params.length = params.length
  nodup : (params.map (·.1)).Nodup
  flags : NoFlags b
  roots : ∀ (k : Nat) (info : RootInfo), b.roots[k]? = some info → rootOk P r params k info = true
  inputs : ∀ input ∈ b.inputs.toList, inputOk P b r params input = true
  targets : (b.inputs.toList.map (targetKey ·.target)).Nodup
  rootsIn : ∀ (k p : Nat), (k, RootSrc.param p) ∈ r.roots → p ∈ params.map (·.1)

theorem entryFacts {P : Program} {b : Body} {r : FnRec} {params : List (Nat × Fe.Sonatina.Ty)}
    (h : entryOk P b r params = true) : EntryFacts P b r params := by
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hl⟩, hnd⟩, hf⟩, hroots⟩, hinp⟩, htg⟩, hrin⟩ := h
  refine ⟨ha, hl, hnd, noFlags_of hf, ?_, fun x hx => hinp x (by simpa using hx), htg, ?_⟩
  · intro k info hk
    have hlt : k < b.roots.size := by
      rcases Nat.lt_or_ge k b.roots.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hk
    have := hroots k hlt
    rw [hk] at this
    exact this
  · intro k p hm
    have := hrin _ hm
    simpa using this

/-- A local slot or a parameter's place is at the fresh cell. -/
theorem rootRefAt_slot {effects : Array (Nat × Ref)} {n : Nat} {info : RootInfo} (h : slotRoot info = true) :
    rootRefAt effects n info = some (.cell n []) := by
  unfold slotRoot at h
  unfold rootRefAt
  split at h <;> simp_all

/-- Two members of a list a map of which has no duplicate, mapped alike, are the same. -/
theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l →
    f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, hnd, x, y, hx, hy, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hx with hxa | hxl <;> rcases List.mem_cons.mp hy with hya | hyl
    · exact hxa.trans hya.symm
    · subst hxa
      exact absurd he.symm (hnd.1 y hyl)
    · subst hya
      exact absurd he (hnd.1 x hxl)
    · exact nodup_map_inj hnd.2 hxl hyl he

/-- `enter` of a body `entryOk` accepts, on arguments related to U values: no host operation, a fresh empty cell per
    local slot and parameter's place, the frame `frame0` and those cells with the inputs taken (`stepInput`). -/
theorem enter_run {P : Program} {host : Fe.Host.Host Env World} {fid : FuncId} {func : Func} {owner : Owner}
    {proj dimpl : Bool} {res : TypeId} {b : Body} {r : FnRec} {params : List (Nat × Fe.Sonatina.Ty)} {W : W}
    {s : InterpState} {args : Array Value} {effects : Array (Nat × Ref)} {vs : List Fe.Sonatina.H.Val}
    (hf : P.funcs[fid]? = some func) (hk : func.kind = .body owner proj dimpl res b)
    (he : EntryFacts P b r params) (ha : args.size = r.arity ∧ vs.length = r.params.length ∧
      ∀ (j : Nat) p x, r.params[j]? = some p → vs[j]? = some x → InputRelB W s args effects p x) :
    (enter P host fid args effects : InterpM Env World Frame).run s =
      pure (b.inputs.toList.foldl (stepInput P b args)
        (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList)) := by
  have hpc : b.paramCount = args.size := he.arity.trans ha.1.symm
  -- each root: a provider's (`uses` or contract field, with an effect argument), a root provider's (whose type has an
  -- `emptyValue`), or a local slot or a parameter's place
  have hroots : ∀ info ∈ b.roots, (∃ bd ref, info.kind = .provider bd ∧
      (bd.source matches .usesParam _ | .contractField _) ∧ effectOf effects bd.provider = some ref) ∨
      (∃ bd, info.kind = .provider bd ∧ bd.source = .rootProvider ∧ (emptyRootVal? P (P.types.size + 1) info.ty).isSome) ∨
      slotRoot info = true := by
    intro info hin
    obtain ⟨k, hk', rfl⟩ := Array.getElem_of_mem hin
    have hro := he.roots k _ (Array.getElem?_eq_getElem hk')
    unfold rootOk at hro
    split at hro
    · next bd p hkind hrk =>
      simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hro
      obtain ⟨hsrc, j, hj, hpj, hrj⟩ := hro
      obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := by
        have : j < vs.length := by rw [ha.2.1, he.plen]; exact hj
        exact ⟨_, List.getElem?_eq_getElem this⟩
      have hin := ha.2.2 j _ x hrj hx
      simp only [InputRelB] at hin
      obtain ⟨ref, href, -⟩ := hin
      refine .inl ⟨bd, ref, hkind, ?_, href⟩
      revert hsrc
      cases bd.source <;> simp
    · next bd hkind hrk =>
      simp only [Bool.and_eq_true] at hro
      refine .inr (.inl ⟨bd, hkind, ?_, hro.2⟩)
      revert hro
      cases bd.source <;> simp
    · next name hkind _ => exact .inr (.inr (by simp [slotRoot, hkind]))
    · next name hkind _ => exact .inr (.inr (by simp [slotRoot, hkind]))
    · next name p hkind _ => exact .inr (.inr (by simp [slotRoot, hkind]))
    · next param p hkind _ => exact .inr (.inr (by simp [slotRoot, hkind]))
    · cases hro
  unfold enter
  simp only [hf, expectSome_some, pure_bind, hk, hpc, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [StateT.run_bind, Array.mapM_eq_mapM_toList, StateT.run_map, mapM_roots_run (P := P) (effects := effects)]
  · simp only [map_pure, pure_bind]
    have hfl : ∀ fr : Frame, fr.body = b → (fr.applyFlags (.blockStart b.entry) : InterpM Env World Frame) = pure fr :=
      fun fr hb => applyFlags_eq (hb ▸ he.flags) _
    rw [hfl _ rfl, pure_bind, ← Array.foldlM_toList]
    -- through the inputs: the body, the values, each slot root at its fresh cell, those cells there
    rw [foldlM_run (g := stepInput P b args) (Q := fun q => q.1.body = b ∧ q.1.env.size = b.values.size ∧
      (∀ (k : Nat) (info : RootInfo), b.roots[k]? = some info → slotRoot info = true →
        q.1.roots[k]? = some (some (.cell (s.cells.size + allocsBefore effects b.roots.toList k) []))) ∧
      (pushRoots P effects s b.roots.toList).cells.size ≤ q.2.cells.size) ?_ ⟨rfl, by simp, fun k info hk' hsr => by
        simp [rootsFrom_get effects _ _ _ (by simpa using hk' : b.roots.toList[k]? = some info), rootRefAt_slot hsr],
      Nat.le_refl _⟩]
    · rfl
    intro input hin fr s' hq
    simp only at hq
    rcases inputOk_cases (he.inputs input hin) with ⟨index, sp, v, info, tinfo, rfl, hv, hi, hinfo, hti, -, -⟩ |
      ⟨index, sp, k, info, p, c, rfl, hi, hss, hk', hpl, -, -⟩
    · -- a value: `materialize`d and defined
      obtain ⟨a, harg⟩ : ∃ a, args[index]? = some a :=
        ⟨_, Array.getElem?_eq_getElem (by rw [ha.1]; exact hi)⟩
      have hv' : v < fr.env.size := hq.2.1 ▸ hv
      refine ⟨?_, ?_⟩
      · simp only [Frame.valueTy, hq.1, hinfo, expectSome_some, map_pure, pure_bind, harg]
        split
        all_goals
          first
            | contradiction
            | simp only [StateT.run_bind, materialize_run hti, pure_bind, define_eq hv', StateT.run_pure, stepInput,
                hinfo, harg, Option.map_some, Option.getD_some]
      · simp only [stepInput, hinfo, harg, Option.map_some, Option.getD_some, setVal_body, setVal_env_size]
        refine ⟨hq.1, hq.2.1, fun k' info' hk'' hsr => ?_, Nat.le_trans hq.2.2.2 (matRun_cells P _ _ s').1⟩
        exact setVal_roots_kept (hq.2.2.1 k' info' hk'' hsr) (hq.1 ▸ hk'') (slotRoot_kept hsr)
    · -- a parameter's place: its cell written
      obtain ⟨-, info', hk'', hsr⟩ := ssaSlot_kind hss
      rw [hk'] at hk''
      cases hk''
      obtain ⟨tinfo, hti, hcap⟩ : ∃ tinfo, P.types[info.ty]? = some tinfo ∧ capTy P info.ty = false := by
        cases ht : P.types[info.ty]? with
        | none => simp [plainTy, ht] at hpl
        | some tinfo =>
          refine ⟨tinfo, rfl, ?_⟩
          cases hkd : tinfo.kind <;> simp [plainTy, capTy, ht, hkd] at hpl ⊢
      obtain ⟨a, harg⟩ : ∃ a, args[index]? = some a :=
        ⟨_, Array.getElem?_eq_getElem (by rw [ha.1]; exact hi)⟩
      have hmat : ∀ x s'', matRun P info.ty x s'' = (x, s'') :=
        fun x s'' => matRun_keep s'' fun h => by rw [hcap] at h; cases h
      have hroot := hq.2.2.1 k info hk' hsr
      have hlt : s.cells.size + allocsBefore effects b.roots.toList k < s'.cells.size := by
        have := allocsBefore_lt effects _ _ (by simpa using hk' : b.roots.toList[k]? = some info)
          (slotRoot_allocRoot hsr)
        have := hq.2.2.2
        rw [pushRoots_size] at this
        omega
      refine ⟨?_, ?_⟩
      · simp only [hk', expectSome_some, map_pure, pure_bind, harg]
        split
        all_goals
          first
            | contradiction
            | simp only [hroot, StateT.run_bind, materialize_run hti, hmat,
                pure_bind, writeCell_run hlt, StateT.run_pure, stepInput, harg, Option.getD_some]
      · simp only [stepInput, hroot, harg, Option.getD_some]
        exact ⟨hq.1, hq.2.1, hq.2.2.1, by rw [setCell_size]; exact hq.2.2.2⟩
  · intro info hin s'
    rcases hroots info (by simpa using hin) with ⟨bd, ref, hkind, hsrc, href⟩ | ⟨bd, hkind, hsrc, hev⟩ | hsr
    · simp only [hkind, rootRefAt, pushRootStep]
      split at hsrc
      · next hs => simp only [hs, effectOf] at href ⊢; simp [href]
      · next hs => simp only [hs, effectOf] at href ⊢; simp [href]
      · simp at hsrc
    · simp only [hkind, hsrc, rootRefAt, pushRootStep]
      cases hf : effects.find? (·.1 == bd.provider) with
      | some p =>
        have href : effectOf effects bd.provider = some p.2 := by simp [effectOf, hf]
        simp [href]
      | none =>
        have href : effectOf effects bd.provider = none := by simp [effectOf, hf]
        obtain ⟨ev, hev'⟩ := Option.isSome_iff_exists.mp hev
        simp only [href, hev', Option.or, StateT.run_map, StateT.run_bind, emptyValue_root_run _ _ _ _ hev',
          pure_bind, newCell_run, map_pure]
    · unfold slotRoot at hsr
      split at hsr
      · next name hkind => simp only [hkind, rootRefAt, pushRootStep, StateT.run_map, newCell_run, map_pure]
      · next name hkind => simp only [hkind, rootRefAt, pushRootStep, StateT.run_map, newCell_run, map_pure]
      · cases hsr

/-! ## The inputs' frame and cells -/

section Inputs

variable {P : Program} {b : Body} {args : Array Value}

theorem stepInput_fields (q : Frame × InterpState) (input : Input) :
    (stepInput P b args q input).1.body = q.1.body ∧ (stepInput P b args q input).1.block = q.1.block ∧
      (stepInput P b args q input).1.stmt = q.1.stmt ∧ (stepInput P b args q input).1.work = q.1.work ∧
      (stepInput P b args q input).1.pending = q.1.pending ∧
      (stepInput P b args q input).1.borrows = q.1.borrows ∧
      (stepInput P b args q input).1.sessions = q.1.sessions ∧
      (stepInput P b args q input).1.env.size = q.1.env.size := by
  unfold stepInput
  split
  · simp
  · split <;> simp
  · simp

theorem foldl_fields : ∀ (L : List Input) (q : Frame × InterpState),
    (L.foldl (stepInput P b args) q).1.body = q.1.body ∧ (L.foldl (stepInput P b args) q).1.block = q.1.block ∧
      (L.foldl (stepInput P b args) q).1.stmt = q.1.stmt ∧ (L.foldl (stepInput P b args) q).1.work = q.1.work ∧
      (L.foldl (stepInput P b args) q).1.pending = q.1.pending ∧
      (L.foldl (stepInput P b args) q).1.borrows = q.1.borrows ∧
      (L.foldl (stepInput P b args) q).1.sessions = q.1.sessions ∧
      (L.foldl (stepInput P b args) q).1.env.size = q.1.env.size
  | [], _ => by simp
  | x :: L, q => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := foldl_fields L (stepInput P b args q x)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := stepInput_fields (P := P) (b := b) (args := args) q x
    simp only [List.foldl_cons]
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6, h7.trans g7, h8.trans g8⟩

/-- A root located after an input was located before it. -/
theorem stepInput_roots (q : Frame × InterpState) (input : Input) {k : Nat} {ref : Ref}
    (h : (stepInput P b args q input).1.roots[k]? = some (some ref)) : q.1.roots[k]? = some (some ref) := by
  unfold stepInput at h
  split at h
  · exact setVal_roots h
  · split at h <;> exact h
  · exact h

/-- A root located after the inputs was located before them. -/
theorem foldl_roots : ∀ (L : List Input) (q : Frame × InterpState) {k : Nat} {ref : Ref},
    (L.foldl (stepInput P b args) q).1.roots[k]? = some (some ref) → q.1.roots[k]? = some (some ref)
  | [], _, _, _, h => h
  | x :: L, q, _, _, h => stepInput_roots q x (foldl_roots L _ h)

/-- A root that is no temporary and no capability's representation keeps its location through the inputs. -/
theorem foldl_roots_keep : ∀ (L : List Input) (q : Frame × InterpState) {k : Nat} {ref : Option Ref}
    {info : RootInfo}, q.1.body.roots[k]? = some info →
    (∀ src, info.kind ≠ .temporary src ∧ info.kind ≠ .capabilityRepresentation src) →
    q.1.roots[k]? = some ref → (L.foldl (stepInput P b args) q).1.roots[k]? = some ref
  | [], _, _, _, _, _, _, h => h
  | x :: L, q, _, _, _, hi, hk, h => by
    simp only [List.foldl_cons]
    have hb : (stepInput P b args q x).1.body = q.1.body := (stepInput_fields q x).1
    refine foldl_roots_keep L _ (hb ▸ hi) hk ?_
    unfold stepInput
    split
    · exact setVal_roots_kept h hi hk
    · split <;> exact h
    · exact h

/-- A value the inputs define is what `materialize` makes of the argument an input takes as it, in the cells at that
    input, or was defined before them. -/
theorem foldl_env : ∀ (L : List Input) (q : Frame × InterpState) {v : ValueId} {x : Value},
    (L.foldl (stepInput P b args) q).1.env[v]? = some (some x) →
    (∃ (index : Nat) (sp : AddressSpace) (sc : Bool) (s' : InterpState), (⟨.param index sp sc, .value v⟩ : Input) ∈ L ∧
      x = (matRun P ((b.values[v]?.map (·.ty)).getD 0) (args[index]?.getD default) s').1) ∨
      q.1.env[v]? = some (some x)
  | [], _, _, _, h => .inr h
  | y :: L, q, v, x, h => by
    rcases foldl_env L _ h with ⟨index, sp, sc, s', hm, hx⟩ | h'
    · exact .inl ⟨index, sp, sc, s', List.mem_cons_of_mem _ hm, hx⟩
    · unfold stepInput at h'
      split at h'
      · next index sp sc u hin htg =>
        simp only at h'
        by_cases hvu : v = u
        · subst hvu
          obtain ⟨inp, tgt⟩ := y
          simp only at hin htg
          subst hin htg
          have hlt : v < q.1.env.size := by
            rcases Nat.lt_or_ge v q.1.env.size with hl | hl
            · exact hl
            · simp [Frame.setVal, hl] at h'
          rw [setVal_env_self hlt] at h'
          cases h'
          exact .inl ⟨index, sp, sc, q.2, List.mem_cons_self, rfl⟩
        · rw [setVal_env_ne hvu] at h'
          exact .inr h'
      · split at h' <;> exact .inr h'
      · exact .inr h'

/-- A value defined before the inputs stays defined. -/
theorem foldl_env_keep : ∀ (L : List Input) (q : Frame × InterpState) {v : ValueId} {x : Value},
    q.1.env[v]? = some (some x) → ∃ y, (L.foldl (stepInput P b args) q).1.env[v]? = some (some y)
  | [], _, _, x, h => ⟨x, h⟩
  | y :: L, q, v, x, h => by
    simp only [List.foldl_cons]
    unfold stepInput
    split
    · next index sp sc u _ _ =>
      by_cases hvu : v = u
      · subst hvu
        have hlt : v < q.1.env.size := by
          rcases Nat.lt_or_ge v q.1.env.size with hl | hl
          · exact hl
          · simp [Array.getElem?_eq_none hl] at h
        exact foldl_env_keep L _ (setVal_env_self hlt)
      · exact foldl_env_keep L _ (by rw [setVal_env_ne hvu]; exact h)
    · split <;> exact foldl_env_keep L _ h
    · exact foldl_env_keep L _ h

/-- An input's value is defined after the inputs. -/
theorem foldl_env_input : ∀ (L : List Input) (q : Frame × InterpState) {index : Nat} {sp : AddressSpace} {sc : Bool}
    {v : ValueId}, (⟨.param index sp sc, .value v⟩ : Input) ∈ L → v < q.1.env.size →
    ∃ y, (L.foldl (stepInput P b args) q).1.env[v]? = some (some y)
  | [], _, _, _, _, _, h, _ => by cases h
  | y :: L, q, index, sp, sc, v, hm, hv => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact foldl_env_keep L _ (by simp only [stepInput]; exact setVal_env_self hv)
    · exact foldl_env_input L _ hm (by rw [(stepInput_fields q y).2.2.2.2.2.2.2]; exact hv)

/-- An input keeps the cells it finds, but the cell of the root it writes. -/
theorem stepInput_cells (q : Frame × InterpState) (input : Input) :
    q.2.cells.size ≤ (stepInput P b args q input).2.cells.size ∧
    ∀ c < q.2.cells.size, (∀ index sp sc k, input = ⟨.param index sp sc, .root k⟩ →
      q.1.roots[k]? ≠ some (some (.cell c []))) → (stepInput P b args q input).2.cells[c]? = q.2.cells[c]? := by
  unfold stepInput
  split
  · exact ⟨(matRun_cells P _ _ q.2).1, fun c hc _ => (matRun_cells P _ _ q.2).2.1 c hc (.inr fun ⟨_, hm, _⟩ => nomatch hm)⟩
  · next index sp sc k hin htg =>
    split
    · next c' hr =>
      refine ⟨Nat.le_of_eq (setCell_size _ _ _).symm, fun c _ hne => setCell_ne fun he => ?_⟩
      subst he
      obtain ⟨inp, tgt⟩ := input
      simp only at hin htg
      subst hin htg
      exact hne index sp sc k rfl hr
    · exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
  · exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

/-- The inputs keep the cells they find, and add some. -/
theorem foldl_size : ∀ (L : List Input) (q : Frame × InterpState),
    q.2.cells.size ≤ (L.foldl (stepInput P b args) q).2.cells.size
  | [], _ => Nat.le_refl _
  | y :: L, q => Nat.le_trans (stepInput_cells (P := P) (b := b) (args := args) q y).1 (foldl_size L _)

/-- The inputs keep the cells they find, but the cells of the roots they write. -/
theorem foldl_cell_other : ∀ (L : List Input) (q : Frame × InterpState) {c : Nat}, c < q.2.cells.size →
    (∀ index sp sc k, (⟨.param index sp sc, .root k⟩ : Input) ∈ L → q.1.roots[k]? ≠ some (some (.cell c []))) →
    (L.foldl (stepInput P b args) q).2.cells[c]? = q.2.cells[c]?
  | [], _, _, _, _ => rfl
  | y :: L, q, c, hc, hne => by
    simp only [List.foldl_cons]
    obtain ⟨hsz, hkeep⟩ := stepInput_cells (P := P) (b := b) (args := args) q y
    exact (foldl_cell_other L _ (Nat.lt_of_lt_of_le hc hsz) fun index sp sc k hm hr =>
      hne index sp sc k (List.mem_cons_of_mem _ hm) (stepInput_roots q y hr)).trans
      (hkeep c hc fun index sp sc k he => hne index sp sc k (List.mem_cons.mpr (.inl he.symm)))


/-- Helper: `matRun` on a non-reference value at a `.capability .view target` type pushes the value at `s.cells.size`. -/
private theorem matRun_view_nonRef {P : Program} {ty target : TypeId} {a : Value} {s : InterpState}
    (hk : (P.types[ty]?).map (·.kind) = some (.capability .view target))
    (hnr : ∀ r, a ≠ .ref r) :
    matRun P ty a s = (.ref (.cell s.cells.size []),
      { s with cells := s.cells.push (some a), tys := s.tys.push target }) := by
  unfold matRun
  rw [hk]
  cases a with
  | ref r => exact absurd rfl (hnr r)
  | _ => rfl

/-- Like `foldl_env`, additionally witnessing that when `matRun` materializes a non-reference value for a `view`
    parameter into a fresh cell `id ≥ q.2.cells.size`, that cell still holds `some a` after all remaining inputs
    (provided every `.root k` input writes a cell strictly below `q.2.cells.size`). -/
theorem foldl_env_mat : ∀ (L : List Input) (q : Frame × InterpState) {v : ValueId} {x : Value},
    (L.foldl (stepInput P b args) q).1.env[v]? = some (some x) →
    (∀ index sp sc k, (⟨.param index sp sc, .root k⟩ : Input) ∈ L →
      ∀ c, q.1.roots[k]? = some (some (.cell c [])) → c < q.2.cells.size) →
    (∃ (index : Nat) (sp : AddressSpace) (sc : Bool) (s' : InterpState), (⟨.param index sp sc, .value v⟩ : Input) ∈ L ∧
      q.2.cells.size ≤ s'.cells.size ∧
      x = (matRun P ((b.values[v]?.map (·.ty)).getD 0) (args[index]?.getD default) s').1 ∧
      (∀ target, (P.types[(b.values[v]?.map (·.ty)).getD 0]?).map (·.kind) = some (.capability .view target) →
        (∀ r, args[index]?.getD default ≠ .ref r) →
        (L.foldl (stepInput P b args) q).2.cells[s'.cells.size]? = some (some (args[index]?.getD default)))) ∨
      q.1.env[v]? = some (some x)
  | [], _, _, _, h, _ => .inr h
  | y :: L, q, v, x, h, hrootsLt => by
    have hszStep := (stepInput_cells (P := P) (b := b) (args := args) q y).1
    have hrootsLt' : ∀ index sp sc k, (⟨.param index sp sc, .root k⟩ : Input) ∈ L →
        ∀ c, (stepInput P b args q y).1.roots[k]? = some (some (.cell c [])) → c < (stepInput P b args q y).2.cells.size := by
      intro index sp sc k hm c hc
      have hc0 := stepInput_roots (P := P) (b := b) (args := args) q y hc
      exact Nat.lt_of_lt_of_le (hrootsLt index sp sc k (List.mem_cons_of_mem _ hm) c hc0) hszStep
    rcases foldl_env_mat L _ h hrootsLt' with ⟨index, sp, sc, s', hm, hsz', hx, hcell⟩ | h'
    · exact .inl ⟨index, sp, sc, s', List.mem_cons_of_mem _ hm, Nat.le_trans hszStep hsz', hx, hcell⟩
    · unfold stepInput at h'
      split at h'
      · next index sp sc u hin htg =>
        simp only at h'
        by_cases hvu : v = u
        · subst hvu
          obtain ⟨inp, tgt⟩ := y
          simp only at hin htg
          subst hin htg
          have hlt : v < q.1.env.size := by
            rcases Nat.lt_or_ge v q.1.env.size with hl | hl
            · exact hl
            · simp [Frame.setVal, hl] at h'
          rw [setVal_env_self hlt] at h'
          cases h'
          refine .inl ⟨index, sp, sc, q.2, List.mem_cons_self, Nat.le_refl _, rfl, ?_⟩
          intro target hk hnr
          let q' := stepInput P b args q ⟨.param index sp sc, .value v⟩
          have hmat := matRun_view_nonRef (s := q.2) hk hnr
          have hq'2 : q'.2 = InterpState.mk (q.2.cells.push (some (args[index]?.getD default)))
              (q.2.tys.push target) := by
            simp [q', stepInput, hmat]
          have hltId : q.2.cells.size < q'.2.cells.size := by rw [hq'2]; simp
          have hkeep := foldl_cell_other (P := P) (b := b) (args := args) L q' hltId (fun i' sp' sc' k' hm' hr' => by
            have hltC := hrootsLt i' sp' sc' k' (List.mem_cons_of_mem _ hm') q.2.cells.size
              (stepInput_roots (P := P) (b := b) (args := args) q _ hr')
            omega)
          simp only [List.foldl_cons]
          rw [hkeep, hq'2]
          simp
        · rw [setVal_env_ne hvu] at h'
          exact .inr h'
      · split at h' <;> exact .inr h'
      · exact .inr h'

/-- Helper: `classOf P ty = some (.snap c)` implies `ty` has kind `.capability .view target`. -/
private theorem fieldClass_ne_snap {P : Program} {n : Nat} {t : TypeId} {c : Class} :
    fieldClass P n t ≠ some (.snap c) := by
  cases n with
  | zero => simp [fieldClass]
  | succ n =>
    unfold fieldClass
    cases P.types[t]? with
    | none => simp
    | some ti =>
      by_cases hds : isDynBytesLike P ti = true
      · simp [hds]
      · simp only [hds, Bool.false_eq_true, ↓reduceIte]
        intro h
        split at h
        case h_4 => split at h <;> cases h
        case h_7 => split at h <;> simp at h
        all_goals simp at h

private theorem classOf_snap_view {P : Program} {ty : TypeId} {c : Class} (h : classOf P ty = some (.snap c)) :
    ∃ target, (P.types[ty]?).map (·.kind) = some (.capability .view target) := by
  unfold classOf at h
  dsimp only at h
  by_cases hz : zeroSized P P.types.size ty = true
  · simp [hz] at h
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    cases hti : P.types[ty]? with
    | none => simp [hti] at h
    | some info =>
      rw [hti] at h
      dsimp only at h
      cases hk : info.kind with
      | capability ck tgt =>
        cases ck with
        | view => exact ⟨tgt, by simp [hk]⟩
        | «mut» | «ref» =>
          rw [hk] at h
          by_cases hz2 : zeroSized P P.types.size tgt = true <;> simp [hz2] at h
      | _ =>
        rw [hk] at h
        exact absurd h fieldClass_ne_snap

/-- The cell of the root an input writes holds the argument after the inputs, no other input writing a root at it. -/
theorem foldl_cell_input : ∀ (L : List Input) (q : Frame × InterpState) {index : Nat} {sp : AddressSpace} {sc : Bool}
    {k c : Nat} {info : RootInfo}, (⟨.param index sp sc, .root k⟩ : Input) ∈ L → (L.map (targetKey ·.target)).Nodup →
    q.1.body.roots[k]? = some info → slotRoot info = true → q.1.roots[k]? = some (some (.cell c [])) →
    c < q.2.cells.size →
    (∀ index' sp' sc' k', (⟨.param index' sp' sc', .root k'⟩ : Input) ∈ L → k' ≠ k →
      q.1.roots[k']? ≠ some (some (.cell c []))) →
    (L.foldl (stepInput P b args) q).2.cells[c]? = some (some (args[index]?.getD default))
  | [], _, _, _, _, _, _, _, hm, _, _, _, _, _, _ => by cases hm
  | y :: L, q, index, sp, sc, k, c, info, hm, hnd, hi, hsr, hr, hc, hoth => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · -- this input writes the cell; no later one writes a root at it
      have hstep : stepInput P b args q ⟨.param index sp sc, .root k⟩ =
          (q.1, q.2.setCell c (args[index]?.getD default)) := by
        simp only [stepInput, hr]
      rw [hstep]
      refine (foldl_cell_other L (q.1, q.2.setCell c (args[index]?.getD default))
        (by simpa only [setCell_size] using hc) fun index' sp' sc' k' hm' hr' => ?_).trans (setCell_self hc)
      by_cases hk : k' = k
      · subst hk
        exact hnd.1 (List.mem_map.mpr ⟨_, hm', rfl⟩)
      · exact hoth index' sp' sc' k' (List.mem_cons_of_mem _ hm') hk hr'
    · -- a later input writes it
      have hb : (stepInput P b args q y).1.body = q.1.body := (stepInput_fields q y).1
      refine foldl_cell_input L _ hm hnd.2 (hb ▸ hi) hsr ?_
        (Nat.lt_of_lt_of_le hc (stepInput_cells (P := P) (b := b) (args := args) q y).1)
        fun index' sp' sc' k' hm' hk hr' =>
          hoth index' sp' sc' k' (List.mem_cons_of_mem _ hm') hk (stepInput_roots q y hr')
      unfold stepInput
      split
      · exact setVal_roots_kept hr hi (slotRoot_kept hsr)
      · split <;> exact hr
      · exact hr

end Inputs

/-- A7: `enter` of a body `entryOk` accepts, on arguments `ArgsRel` relates to the U values `vs`, makes, with no host
    operation, a fresh cell per local slot and parameter's place, each parameter's place holding its argument, and a
    frame at the body's entry, its first statement, that `Inv` relates to the environment the U function's parameters
    bind to `vs`, under `entryAbs`, the frame's own cells those from the call's on; `StRel` kept. -/
theorem enter_soundB {allowCap : Bool} {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fid : FuncId} {func : Func}
    {owner : Owner} {proj dimpl : Bool} {res : TypeId} {b : Body} {r : FnRec}
    {params : List (Nat × Fe.Sonatina.Ty)} {W : W} {s : InterpState} {w : World} {args : Array Value}
    {effects : Array (Nat × Ref)} {vs : List Fe.Sonatina.H.Val} {structs : List (String × List Fe.Sonatina.Ty)}
    {env : HEnv} {hs : Fe.Sonatina.H.State}
    (hf : P.funcs[fid]? = some func) (hk : func.kind = .body owner proj dimpl res b)
    (hok : entryOk P b r params = true) (ha : ArgsRelB W s r args effects vs)
    (hec : allowCap = true → r.func? = some fid → ErasedCapsRel P r args)
    (hp : bindVals structs {} params vs = some env) (hrel : StRel W s w hs) (hsp : W.spent = 0)
    (hfid : allowCap = true → r.func? = some fid) :
    ∃ fr G s₀ w₀, EnterOk P host I fid args effects s w fr s₀ w₀ ∧ W ≤ G ∧ CellsKeep s.cells.size s s₀ W G ∧
      fr.block = b.entry ∧ fr.stmt = 0 ∧ Inv G s₀ s.cells.size P b r fr env (entryAbsB allowCap P b r params) ∧
      StRel G s₀ w₀ hs := by
  have he := entryFacts hok
  -- the frame and the cells after the inputs
  obtain ⟨fr, s₀, hfold⟩ : ∃ fr s₀, b.inputs.toList.foldl (stepInput P b args)
      (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList) = (fr, s₀) := ⟨_, _, rfl⟩
  -- each local slot and parameter's place, at its fresh cell, before the inputs and after them
  have hslot0 : ∀ (k : Nat) (info : RootInfo), b.roots[k]? = some info → slotRoot info = true →
      (frame0 fid b effects s.cells.size).roots[k]? =
        some (some (.cell (s.cells.size + allocsBefore effects b.roots.toList k) [])) := fun k info hk hsr => by
    simp [frame0, rootsFrom_get effects _ _ _ (by simpa using hk : b.roots.toList[k]? = some info),
      rootRefAt_slot hsr]
  have hslot : ∀ (k : Nat) (info : RootInfo), b.roots[k]? = some info → slotRoot info = true →
      fr.roots[k]? = some (some (.cell (s.cells.size + allocsBefore effects b.roots.toList k) [])) := fun k info hk hsr => by
    have h := foldl_roots_keep (P := P) (b := b) (args := args) b.inputs.toList
      (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList) (by simpa [frame0] using hk)
      (slotRoot_kept hsr) (hslot0 k info hk hsr)
    rw [hfold] at h
    exact h
  -- the root an input writes: a local slot or a parameter's place
  have hinRoot : ∀ index sp sc k, (⟨.param index sp sc, .root k⟩ : Input) ∈ b.inputs.toList →
      ∃ info, b.roots[k]? = some info ∧ slotRoot info = true := by
    intro index sp sc k hm
    rcases inputOk_cases (he.inputs _ hm) with ⟨_, _, _, _, _, heq, -⟩ | ⟨_, _, k', _, _, _, heq, -, hss, -⟩
    · simp at heq
    · simp only [Input.mk.injEq, InputKind.param.injEq, InputTarget.root.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      exact (ssaSlot_kind hss).2
  -- the cells: those of the call kept, the fresh ones there
  have hsize : (pushRoots P effects s b.roots.toList).cells.size ≤ s₀.cells.size := by
    have h := foldl_size (P := P) (b := b) (args := args) b.inputs.toList
      (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList)
    rw [hfold] at h
    exact h
  have hkeep₀ : CellsKeep s.cells.size s s₀ := by
    have hpk := pushRoots_keep P effects s b.roots.toList
    have hcellEq : ∀ id, id < s.cells.size → s₀.cells[id]? = s.cells[id]? := by
      intro id hid
      have hne : ∀ index sp sc k, (⟨.param index sp sc, .root k⟩ : Input) ∈ b.inputs.toList →
          (frame0 fid b effects s.cells.size).roots[k]? ≠ some (some (.cell id [])) := by
        intro index sp sc k hm hr
        obtain ⟨info, hk, hsr⟩ := hinRoot index sp sc k hm
        rw [hslot0 k info hk hsr] at hr
        simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hr
        omega
      have h := foldl_cell_other (P := P) (b := b) (args := args) b.inputs.toList
        (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList) (Nat.lt_of_lt_of_le hid hpk.1) hne
      rw [hfold] at h
      exact h.trans (hpk.2.1 id hid (.inr fun ⟨_, hm, _⟩ => nomatch hm))
    exact ⟨Nat.le_trans hpk.1 hsize, fun id hid _ => hcellEq id hid, fun _ h _ => by simp at h,
      fun id hid x hx => ⟨x, by rw [hcellEq id hid, hx]⟩⟩
  -- the cell of a root an input writes holds its argument
  have hcell : ∀ index sp sc k info, (⟨.param index sp sc, .root k⟩ : Input) ∈ b.inputs.toList →
      b.roots[k]? = some info → slotRoot info = true →
      s₀.cells[s.cells.size + allocsBefore effects b.roots.toList k]? = some (some (args[index]?.getD default)) := by
    intro index sp sc k info hm hk hsr
    have hlt := allocsBefore_lt effects _ _ (by simpa using hk : b.roots.toList[k]? = some info)
      (slotRoot_allocRoot hsr)
    have hoth : ∀ index' sp' sc' k', (⟨.param index' sp' sc', .root k'⟩ : Input) ∈ b.inputs.toList → k' ≠ k →
        (frame0 fid b effects s.cells.size).roots[k']? ≠
          some (some (.cell (s.cells.size + allocsBefore effects b.roots.toList k) [])) := by
      intro index' sp' sc' k' hm' hne hr
      obtain ⟨info', hk', hsr'⟩ := hinRoot index' sp' sc' k' hm'
      rw [hslot0 k' info' hk' hsr'] at hr
      simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hr
      exact hne (allocsBefore_inj (effects := effects) (L := b.roots.toList) (by simpa using hk') (slotRoot_allocRoot hsr') (by simpa using hk)
        (slotRoot_allocRoot hsr) (by omega))
    have h := foldl_cell_input (P := P) (b := b) (args := args) b.inputs.toList
      (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList) hm he.targets
      (by simpa [frame0] using hk) hsr (hslot0 k info hk hsr) (by simp only [pushRoots_size]; omega) hoth
    rw [hfold] at h
    exact h
  refine ⟨fr, W, s₀, w, by unfold EnterOk; rw [enter_run hf hk he ⟨ha.1, ha.2.1, ha.2.2.1⟩, hfold]; rfl, W.le_refl,
    hkeep₀.weakenG W, ?_⟩
  have hfields := foldl_fields (P := P) (b := b) (args := args) b.inputs.toList
    (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList)
  rw [hfold] at hfields
  simp only at hfields
  obtain ⟨hb, hbl, hst, hw, hpe, hbr, hss, hsz⟩ := hfields
  -- each argument U holds, related (or owned non-ref value for `.snap c`)
  have harg : ∀ {index : Nat} {v : ValueId} {c : Class}, argHeld r params index v c = true →
      ∀ a, args[index]? = some a →
      ValRel W s c a ((r.val v).bind (evalOp env)) ∨
        (∃ c0, c = .snap c0 ∧ (∀ ref, a ≠ .ref ref) ∧ ValRel W s c0 a ((r.val v).bind (evalOp env))) := by
    intro index v c hh a ha'
    simp only [argHeld, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at hh
    rcases hh with ⟨rfl, hvi⟩ | ⟨j, hj, hjj⟩
    · exact .inl (by rw [valIs_eq hvi]; trivial)
    · split at hjj
      · next k ty hpj =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hjj
        obtain ⟨hrj, hvi⟩ := hjj
        obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x :=
          ⟨_, List.getElem?_eq_getElem (by rw [ha.2.1, he.plen]; exact hj)⟩
        have hin := ha.2.2.1 j _ x hrj hx
        simp only [InputRelB] at hin
        obtain ⟨a', ha'', hrel'⟩ := hin
        rw [ha'] at ha''
        cases ha''
        rw [valIs_eq hvi]
        simp only [Option.bind_some, evalOp, bindVals_get hp he.nodup hpj hx]
        cases hc' : c with
        | snap c0 =>
          rw [hc'] at hrel'
          rcases hrel' with h1 | ⟨hnr, h2⟩
          · exact .inl h1
          · exact .inr ⟨c0, rfl, hnr, h2⟩
        | _ => rw [hc'] at hrel'; exact .inl hrel'
      · cases hjj
  -- each root the plan holds in a U parameter: a provider's, located where the parameter holds it
  have hroot : ∀ (k : Nat) (info : RootInfo) (p : Nat), b.roots[k]? = some info → r.root k = some (.param p) →
      (∃ bd ref, info.kind = .provider bd ∧ effectOf effects bd.provider = some ref ∧
        ValRel W s (.stateRef info.space) (.ref ref) env[p]?) ∨ slotRoot info = true := by
    intro k info p hk hrp
    have hro := he.roots k info hk
    unfold rootOk at hro
    split at hro
    · next bd p' hkind hrk =>
      rw [hrp] at hrk
      cases hrk
      simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hro
      obtain ⟨-, j, hj, hpj, hrj⟩ := hro
      obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by rw [ha.2.1, he.plen]; exact hj)⟩
      have hin := ha.2.2.1 j _ x hrj hx
      simp only [InputRelB] at hin
      obtain ⟨ref, href, hrel⟩ := hin
      obtain ⟨⟨p'', ty⟩, hpj'⟩ : ∃ q, params[j]? = some q :=
        ⟨_, List.getElem?_eq_getElem hj⟩
      rw [hpj'] at hpj
      simp only [Option.map_some, Option.some.injEq] at hpj
      subst hpj
      refine .inl ⟨bd, ref, hkind, href, ?_⟩
      rw [bindVals_get hp he.nodup hpj' hx]
      exact hrel
    · next bd hkind hrk => rw [hrp] at hrk; cases hrk
    · next name hkind hrk => rw [hrp] at hrk; cases hrk
    · next name hkind hrk => rw [hrp] at hrk; cases hrk
    · next name p' hkind _ => exact .inr (by simp [slotRoot, hkind])
    · next param p' hkind _ => exact .inr (by simp [slotRoot, hkind])
    · cases hro
  refine ⟨hbl, hst, ⟨hw, hpe, hbr, hss, ?_, ?_, ?_, ?_, hb, he.flags, by rw [hsz]; simp [frame0],
    by rw [pushRoots_size] at hsize; omega, (fun _ _ _ h => nomatch h), by simp [entryAbsB, hsp], ?_, ?_, (fun _ _ h => nomatch h)⟩, hrel.keepCells hkeep₀⟩
  · -- the inputs' values: defined and related, of their arguments' classes
    intro v c hv
    have hv := Abs.mem_of_cls hv
    simp only [entryAbsB, inputValsB, List.mem_filterMap] at hv
    obtain ⟨input, hm, htg⟩ := hv
    rcases inputOk_cases (he.inputs _ hm) with ⟨index, sp, v', info, tinfo, rfl, hvlt, hilt, hinfo, hti, hh, hcls_or⟩ |
      ⟨index, sp, k, -, -, -, rfl, -⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at htg
      obtain ⟨hvv, hcc⟩ := htg
      subst v c
      obtain ⟨y, hy⟩ := foldl_env_input (P := P) (b := b) (args := args) _
        (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList) hm (by simp [frame0, hvlt])
      have hrootsLt0 : ∀ i' sp' sc' k', (⟨.param i' sp' sc', .root k'⟩ : Input) ∈ b.inputs.toList →
          ∀ c', (frame0 fid b effects s.cells.size).roots[k']? = some (some (.cell c' [])) →
          c' < (pushRoots P effects s b.roots.toList).cells.size := by
        intro i' sp' sc' k' hm' c' hc'
        obtain ⟨info', hk', hsr'⟩ := hinRoot i' sp' sc' k' hm'
        rw [hslot0 k' info' hk' hsr'] at hc'
        simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hc'
        subst hc'
        have hltA := allocsBefore_lt effects _ _ (by simpa using hk' : b.roots.toList[k']? = some info')
          (slotRoot_allocRoot hsr')
        rw [pushRoots_size]; omega
      rcases foldl_env_mat _ _ hy hrootsLt0 with ⟨index', sp', sc', s', hm', hszS', hx, hmatCell⟩ | h0
      · have hi := nodup_map_inj he.targets hm' hm rfl
        simp only [Input.mk.injEq, InputKind.param.injEq, and_true] at hi
        obtain ⟨hii, -, -⟩ := hi
        subst index'
        rw [hfold] at hy
        refine ⟨y, hy, ?_⟩
        obtain ⟨a, ha'⟩ : ∃ a, args[index]? = some a :=
          ⟨_, Array.getElem?_eq_getElem (by rw [ha.1]; exact hilt)⟩
        rw [hinfo, ha'] at hx
        simp only [Option.map_some, Option.getD_some] at hx
        rcases harg hh a ha' with hrelA | ⟨c0, hsnapEq, hnr, hval0⟩
        · by_cases hce : inputClass r index = .erased
          · rw [hce] at hrelA ⊢
            have hvn : (r.val v').bind (evalOp env) = none := by
              cases hrv : (r.val v').bind (evalOp env) with
              | none => rfl
              | some _ => rw [hrv] at hrelA; cases a <;> simp [ValRel] at hrelA
            rw [hvn]
            simp only [hinfo, Option.bind_some, hti]
            cases hallow : allowCap with
            | false => simp [ValRel]
            | true =>
              cases hck : tinfo.kind with
              | capability ck tgt =>
                simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
                have hecp : isErasedCapParam P b r index = true := by
                  unfold isErasedCapParam
                  have hceEq : (((r.params.find? (·.input == .param index)).map (·.cls)).getD .erased == .erased) = true := by
                    unfold inputClass at hce; rw [hce]; rfl
                  simp only [hceEq, Bool.true_and, Array.any_eq_true]
                  obtain ⟨j, hj, hji⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hm)
                  exact ⟨j, hj, by simp [hji, hinfo, hti, hck]⟩
                have hrf := hfid hallow
                have hecpP : isErasedCapParamP P r index = true := by
                  simp [isErasedCapParamP, hrf, hf, hk, hecp]
                have hplain : PlainErasedArg a := hec hallow hrf index a hecpP ha'
                rw [hx]
                unfold matRun
                simp only [hti, Option.map_some, hck]
                cases a with
                | ref ref => exact hplain ref rfl
                | _ => rfl
              | _ => simp [ValRel]
          · have hneB : (inputClass r index == .erased) = false := beq_false_of_ne hce
            simp only [hneB, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rcases hcls_or with ⟨c', hcl, hor⟩ | ⟨hcapCls, _⟩
            · have hcls : classOf P info.ty = some (inputClass r index) := by
                simp only [valClass, hinfo, Option.bind_some] at hcl
                rw [hcl, hor.resolve_right hce]
              rw [hx, matRun_keep s' fun hcap => ref_of_capTy hcls hcap hce hrelA]
              exact ValRel.mono W.le_refl (hkeep₀.weakenG W) _ hrelA
            · have href : ∃ ref, a = .ref ref := by
                rcases hcapCls with ⟨sp', hsr⟩ | ⟨oc, hoc⟩
                · rw [hsr] at hrelA
                  cases a with
                  | ref ref => exact ⟨ref, rfl⟩
                  | _ => cases (r.val v').bind (evalOp env) <;> simp [ValRel] at hrelA
                · rw [hoc] at hrelA
                  cases a with
                  | ref ref => exact ⟨ref, rfl⟩
                  | _ => cases (r.val v').bind (evalOp env) <;> simp [ValRel] at hrelA
              rw [hx, matRun_keep s' (fun _ => href)]
              exact ValRel.mono W.le_refl (hkeep₀.weakenG W) _ hrelA
        · -- Owned non-ref value materialized into a fresh cell for a `.snap c0` (`view`) parameter!
          have hce : inputClass r index ≠ .erased := by rw [hsnapEq]; simp
          have hneB : (inputClass r index == .erased) = false := beq_false_of_ne hce
          simp only [hneB, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rcases hcls_or with ⟨c', hcl, hor⟩ | ⟨hcapCls, _⟩
          · have hcls : classOf P info.ty = some (.snap c0) := by
              simp only [valClass, hinfo, Option.bind_some] at hcl
              rw [hcl, hor.resolve_right hce, hsnapEq]
            obtain ⟨target, hview⟩ := classOf_snap_view hcls
            have hmat := matRun_view_nonRef (s := s') hview hnr
            rw [hmat] at hx
            simp only at hx
            rw [hx, hsnapEq]
            have hcellEq' : s₀.cells[s'.cells.size]? = some (some a) := by
              have hc := hmatCell target (by simpa [hinfo] using hview) (by simpa [ha'] using hnr)
              rw [hfold, ha', Option.getD_some] at hc
              exact hc
            have hnoObj : ¬ ∃ e ∈ W.objs, e.cell = s'.cells.size := by
              rintro ⟨e, he', hce'⟩
              obtain ⟨_, hxc, -⟩ := hrel.objs.cell e he'
              obtain ⟨hltE, -⟩ := Array.getElem?_eq_some_iff.mp hxc
              have hpr := (pushRoots_keep P effects s b.roots.toList).1
              simp only at hszS'
              omega
            exact ⟨.inr hnoObj, a, a, hcellEq', rfl, ValRel.mono W.le_refl (hkeep₀.weakenG W) c0 hval0⟩
          · exfalso
            rcases hcapCls with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [hsnapEq] at h1 <;> cases h1
      · simp [frame0, Array.getElem?_replicate] at h0
    · simp at htg
  · -- each value held in a parameter
    intro v c hv k hk
    have hv := Abs.mem_of_cls hv
    simp only [entryAbsB, inputValsB, List.mem_filterMap] at hv
    obtain ⟨input, hm, htg⟩ := hv
    rcases inputOk_cases (he.inputs _ hm) with ⟨index, sp, v', _, _, rfl, -, -, -, -, hh, -⟩ |
      ⟨index, sp, k', -, -, -, rfl, -⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at htg
      obtain ⟨hvv, -⟩ := htg
      subst v
      simp only [argHeld, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at hh
      rcases hh with ⟨-, hvi⟩ | ⟨j, hj, hjj⟩
      · rw [valIs_eq hvi] at hk; cases hk
      · split at hjj
        · next k' ty hpj =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hjj
          rw [valIs_eq hjj.2] at hk
          cases hk
          exact List.mem_map.mpr ⟨_, List.mem_of_getElem? hpj, rfl⟩
        · cases hjj
    · simp at htg
  · -- the roots: providers held by the U parameters, slots at their fresh cells, the parameters' places holding the
    -- arguments, root providers at plain references
    refine ⟨fun k info p hk hrp => ?_, fun k hsl => ?_, fun k₁ k₂ id h₁ h₂ hr₁ hr₂ => ?_,
      fun k info bd hk hkind hsrc => ?_, fun _ _ _ _ h => bindVals_empty_int_lt hp h, fun k z u c _ hl => ?_⟩
    · rcases hroot k info p hk hrp with ⟨bd, ref, hkind, href, hrr⟩ | hsr
      · have hsrc : bd.source matches .usesParam _ | .contractField _ := by
          have hro := he.roots k info hk
          unfold rootOk at hro
          rw [hkind, hrp] at hro
          simp only [Bool.and_eq_true] at hro
          revert hro
          cases bd.source <;> simp
        have h := foldl_roots_keep (P := P) (b := b) (args := args) (ref := some ref) b.inputs.toList
          (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList) (by simpa [frame0] using hk)
          (fun src => by rw [hkind]; exact ⟨nofun, nofun⟩)
          (by
            simp [frame0, rootsFrom_get effects _ _ _ (by simpa using hk : b.roots.toList[k]? = some info)]
            cases hs : bd.source <;> simp_all [rootRefAt])
        rw [hfold] at h
        exact ⟨some bd, ref, .inl ⟨bd, rfl, hkind⟩, fun _ => h, fun _ => ValRel.mono W.le_refl (hkeep₀.weakenG W) _ hrr⟩
      · exact ⟨none, .cell 0 [], .inr ⟨rfl, hsr⟩,
          fun ⟨bd, hk'⟩ => by simp [slotRoot, hk'] at hsr,
          fun ⟨bd, hk'⟩ => by simp [slotRoot, hk'] at hsr⟩
    · obtain ⟨-, info, hk, hsr⟩ := ssaSlot_kind hsl
      have hlt := allocsBefore_lt effects _ _ (by simpa using hk : b.roots.toList[k]? = some info)
        (slotRoot_allocRoot hsr)
      refine ⟨_, hslot k info hk hsr, Nat.le_add_right _ _, by rw [pushRoots_size] at hsize; omega,
        fun e he hc => by obtain ⟨_, hx, -⟩ := hrel.objs.cell e he; obtain ⟨hlt', -⟩ := Array.getElem?_eq_some_iff.mp hx; omega,
        fun o c ho => ?_⟩
      -- the input that writes the root, and the U parameter that carries its argument
      have hm := mem_of_lookup ho
      simp only [entryAbsB, inputSlots, List.mem_filterMap] at hm
      obtain ⟨input, hm, hin⟩ := hm
      rcases inputOk_cases (he.inputs _ hm) with ⟨_, _, _, _, _, rfl, -⟩ |
        ⟨index, sp, k', -, p, c', rfl, -, -, -, -, hcar, hcf⟩
      · simp at hin
      · simp only [hcar, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hin
        obtain ⟨hkk, rfl, hcc⟩ := hin
        subst k' c
        obtain ⟨j, ty, hpj, hrj⟩ := carrier?_spec hcar
        obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hpj
        obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x :=
          ⟨_, List.getElem?_eq_getElem (by rw [ha.2.1, he.plen]; exact hj)⟩
        have hir := ha.2.2.1 j _ x hrj hx
        simp only [InputRelB] at hir
        obtain ⟨a, ha', hra⟩ := hir
        have hra : ValRel W s c' a (some x) := by
          cases hc' : c' with
          | snap _ => simp [hc', Class.cellFree] at hcf
          | _ => rw [hc'] at hra; exact hra
        refine ⟨hcf, a, ?_, ?_⟩
        · rw [hcell index sp false k info hm hk hsr, ha', Option.getD_some]
        · simp only [evalOp, bindVals_get hp he.nodup hpj hx]
          exact ValRel.mono W.le_refl (hkeep₀.weakenG W) _ hra
    · obtain ⟨-, i₁, hk₁, hs₁⟩ := ssaSlot_kind h₁
      obtain ⟨-, i₂, hk₂, hs₂⟩ := ssaSlot_kind h₂
      rw [hslot k₁ i₁ hk₁ hs₁] at hr₁
      rw [hslot k₂ i₂ hk₂ hs₂] at hr₂
      simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hr₁ hr₂
      exact allocsBefore_inj (effects := effects) (L := b.roots.toList) (by simpa using hk₁) (slotRoot_allocRoot hs₁) (by simpa using hk₂)
        (slotRoot_allocRoot hs₂) (by omega)
    · -- a root of a root provider: its effect argument (`EffectsOk` gives `plainRef`), or a fresh cell (`plainRef`)
      have h0 : (frame0 fid b effects s.cells.size).roots[k]? =
          some (rootRefAt effects (s.cells.size + allocsBefore effects b.roots.toList k) info) := by
        simp [frame0, rootsFrom_get effects _ _ _ (by simpa using hk : b.roots.toList[k]? = some info)]
      have h := foldl_roots_keep (P := P) (b := b) (args := args) b.inputs.toList
        (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList) (by simpa [frame0] using hk)
        (fun src => by rw [hkind]; exact ⟨nofun, nofun⟩) h0
      rw [hfold] at h
      simp only [rootRefAt, hkind, hsrc] at h
      cases heff : effectOf effects bd.provider with
      | some ref =>
        rw [heff] at h
        exact ⟨ref, h, ha.2.2.2 _ _ (effectOf_mem heff)⟩
      | none =>
        rw [heff] at h
        exact ⟨_, h, rfl⟩
    · -- an input writes no entry of class `.obj`
      have hm := mem_of_lookup hl
      simp only [entryAbsB, inputSlots, List.mem_filterMap] at hm
      obtain ⟨input, hm, hin⟩ := hm
      rcases inputOk_cases (he.inputs _ hm) with ⟨_, _, _, _, _, rfl, -⟩ |
        ⟨index, sp, k', -, p, c', rfl, -, -, -, -, hcar, hcf⟩
      · simp at hin
      · simp only [hcar, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hin
        obtain ⟨-, -, rfl⟩ := hin
        simp [Class.cellFree] at hcf
  · -- the U values the roots read: the parameters, those that carry the parameters' places' arguments
    intro j hj
    simp only [entryAbsB, rootVars, List.mem_append, List.mem_filterMap] at hj
    rcases hj with ⟨⟨k, src⟩, hm, hsrc⟩ | ⟨⟨k, o, c⟩, hm, hj⟩
    · cases src with
      | param p =>
        simp only [Option.some.injEq] at hsrc
        subst hsrc
        exact he.rootsIn k _ hm
      | _ => simp at hsrc
    · simp only [inputSlots, List.mem_filterMap] at hm
      obtain ⟨input, hm, hin⟩ := hm
      rcases inputOk_cases (he.inputs _ hm) with ⟨_, _, _, _, _, rfl, -⟩ |
        ⟨index, sp, k', -, p, c', rfl, -, -, -, -, hcar, -⟩
      · simp at hin
      · simp only [hcar, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hin
        obtain ⟨-, rfl, -⟩ := hin
        simp at hj
        subst hj
        obtain ⟨j', ty, hpj, -⟩ := carrier?_spec hcar
        exact List.mem_map.mpr ⟨_, List.mem_of_getElem? hpj, rfl⟩
  · -- extIn: every entry in inputExtSnaps is in inputValsB
    intro v hv
    simp only [entryAbsB, inputExtSnaps, List.mem_filterMap] at hv
    obtain ⟨⟨v', c'⟩, hmem, hsome⟩ := hv
    cases c' with
    | snap c0 =>
      dsimp only at hsome
      by_cases h1 : (inputValsB allowCap P r b).countP (·.1 == v') == 1
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hsome
        subst hsome
        exact List.lookup_isSome_iff.mpr ⟨(v', c0.snap), hmem, by simp⟩
      · simp [h1] at hsome
    | _ => cases hsome
  · -- extSnaps: each entry `.snap` value points to a caller cell `< base` or a materialized cell `≥ after pushRoots`
    intro v _ _ c hv
    have hvMem := Abs.mem_of_cls hv
    simp only [entryAbsB, inputValsB, List.mem_filterMap] at hvMem
    obtain ⟨input, hm, htg⟩ := hvMem
    rcases inputOk_cases (he.inputs _ hm) with ⟨index, sp, v', info, tinfo, rfl, hvlt, hilt, hinfo, hti, hh, hcls_or⟩ |
      ⟨index, sp, k, -, -, -, rfl, -⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at htg
      obtain ⟨hvv, hcc⟩ := htg
      subst v
      have hsnapCls : inputClass r index = .snap c := by
        by_cases hce : inputClass r index = .erased
        · simp only [hce, beq_self_eq_true, Bool.and_true] at hcc
          cases hcond : (allowCap && match (b.values[v']?.bind fun info => P.types[info.ty]?) with
            | some ti => match ti.kind with | .capability .. => true | _ => false
            | none => false) <;> simp [hcond] at hcc
        · have hneB : (inputClass r index == .erased) = false := beq_false_of_ne hce
          simp only [hneB, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcc
          exact hcc
      obtain ⟨y, hy⟩ := foldl_env_input (P := P) (b := b) (args := args) _
        (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList) hm (by simp [frame0, hvlt])
      have hrootsLt0 : ∀ i' sp' sc' k', (⟨.param i' sp' sc', .root k'⟩ : Input) ∈ b.inputs.toList →
          ∀ c', (frame0 fid b effects s.cells.size).roots[k']? = some (some (.cell c' [])) →
          c' < (pushRoots P effects s b.roots.toList).cells.size := by
        intro i' sp' sc' k' hm' c' hc'
        obtain ⟨info', hk', hsr'⟩ := hinRoot i' sp' sc' k' hm'
        rw [hslot0 k' info' hk' hsr'] at hc'
        simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hc'
        subst hc'
        have hltA := allocsBefore_lt effects _ _ (by simpa using hk' : b.roots.toList[k']? = some info')
          (slotRoot_allocRoot hsr')
        rw [pushRoots_size]; omega
      rcases foldl_env_mat _ _ hy hrootsLt0 with ⟨index', sp', sc', s', hm', hszS', hx, _⟩ | h0
      · have hi := nodup_map_inj he.targets hm' hm rfl
        simp only [Input.mk.injEq, InputKind.param.injEq, and_true] at hi
        obtain ⟨hii, -, -⟩ := hi
        subst index'
        rw [hfold] at hy
        obtain ⟨a, ha'⟩ : ∃ a, args[index]? = some a :=
          ⟨_, Array.getElem?_eq_getElem (by rw [ha.1]; exact hilt)⟩
        rw [hinfo, ha'] at hx
        simp only [Option.map_some, Option.getD_some] at hx
        rcases harg hh a ha' with hrelA | ⟨c0, hsnapEq, hnr, _⟩
        · rw [hsnapCls] at hrelA
          cases a with
          | ref ref =>
            cases ref with
            | cell cid path =>
              obtain ⟨-, x0, v0, hx0, -, -⟩ := hrelA
              have hcidLt : cid < s.cells.size := (Array.getElem?_eq_some_iff.mp hx0).1
              rw [matRun_keep s' (fun _ => ⟨_, rfl⟩)] at hx
              simp only at hx
              refine ⟨cid, path, by rw [← hx]; exact hy, fun k hsl id hid => ?_⟩
              obtain ⟨-, infoK, hkK, hsrK⟩ := ssaSlot_kind hsl
              rw [hslot k infoK hkK hsrK] at hid
              simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hid
              omega
            | _ => simp [ValRel] at hrelA
          | _ => simp [ValRel] at hrelA
        · rcases hcls_or with ⟨c', hcl, hor⟩ | ⟨hcapCls, _⟩
          · have hce : inputClass r index ≠ .erased := by rw [hsnapEq]; simp
            have hcls : classOf P info.ty = some (.snap c0) := by
              simp only [valClass, hinfo, Option.bind_some] at hcl
              rw [hcl, hor.resolve_right hce, hsnapEq]
            obtain ⟨target, hview⟩ := classOf_snap_view hcls
            rw [matRun_view_nonRef (s := s') hview hnr] at hx
            simp only at hx
            refine ⟨s'.cells.size, [], by rw [← hx]; exact hy, fun k hsl id hid => ?_⟩
            obtain ⟨-, infoK, hkK, hsrK⟩ := ssaSlot_kind hsl
            rw [hslot k infoK hkK hsrK] at hid
            simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hid
            have hltA := allocsBefore_lt effects _ _ (by simpa using hkK : b.roots.toList[k]? = some infoK)
              (slotRoot_allocRoot hsrK)
            rw [pushRoots_size] at hszS'
            omega
          · exfalso
            rcases hcapCls with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [hsnapEq] at h1 <;> cases h1
      · simp [frame0, Array.getElem?_replicate] at h0
    · simp at htg

/-- **`enter_sound`**: A7's soundness (`enter` makes a frame `Inv` relates to the parameters' environment). -/
theorem enter_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {fid : FuncId} {func : Func}
    {owner : Owner} {proj dimpl : Bool} {res : TypeId} {b : Body} {r : FnRec}
    {params : List (Nat × Fe.Sonatina.Ty)} {W : W} {s : InterpState} {w : World} {args : Array Value}
    {effects : Array (Nat × Ref)} {vs : List Fe.Sonatina.H.Val} {structs : List (String × List Fe.Sonatina.Ty)}
    {env : HEnv} {hs : Fe.Sonatina.H.State}
    (hf : P.funcs[fid]? = some func) (hk : func.kind = .body owner proj dimpl res b)
    (hok : entryOk P b r params = true) (ha : ArgsRel W s r args effects vs)
    (hp : bindVals structs {} params vs = some env) (hrel : StRel W s w hs) (hsp : W.spent = 0) :
    ∃ fr G s₀ w₀, EnterOk P host I fid args effects s w fr s₀ w₀ ∧ W ≤ G ∧ CellsKeep s.cells.size s s₀ W G ∧
      fr.block = b.entry ∧ fr.stmt = 0 ∧ Inv G s₀ s.cells.size P b r fr env (entryAbs P b r params) ∧
      StRel G s₀ w₀ hs :=
  by
    rw [← entryAbsB_false]
    exact enter_soundB (allowCap := false) hf hk hok ha.toB (fun h => by cases h) hp hrel hsp (fun h => by cases h)

end Fe.Link2
