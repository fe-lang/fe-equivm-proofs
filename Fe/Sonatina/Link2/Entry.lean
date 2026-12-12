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
  | some (.capability ..) | none => false
  | _ => true

/-- An input of the body, no session copy: argument `index` taken as a value of its class, the plan's (`inputClass`),
    held as the plan says, the class of the value's type unless the plan erases the argument (then it is unread); or
    written to a parameter's place U promotes to SSA values (`ssaSlot`), of a type that is no capability, the U parameter
    that carries the argument of a class that reads no cell. -/
def inputOk (P : Program) (b : Body) (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) (input : Input) : Bool :=
  match input.input, input.target with
  | .param index _ sc, .value v =>
    !sc && decide (v < b.values.size) && decide (index < r.arity) &&
      match valClass P b v with
      | some c => (c == inputClass r index || inputClass r index == .erased) &&
          argHeld r params index v (inputClass r index)
      | none => false
  | .param index _ sc, .root k =>
    !sc && decide (index < r.arity) && ssaSlot b r k && (b.roots[k]?).any (fun info => plainTy P info.ty) &&
      (carrier? r params index).any (·.2.cellFree)
  | _, _ => false

/-- Where an input puts its argument: a value, or a root. -/
def targetKey : InputTarget → Nat × Nat
  | .value v => (0, v)
  | .root k => (1, k)

/-- A root of the body: a provider root, of a `uses` parameter or a contract field, held by the U parameter that carries
    the caller's effect argument of its provider, as a whole-slot place in the root's space; or a local slot U promotes
    to SSA values (C8), or a parameter's place it promotes. -/
def rootOk (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) (k : RootId) (info : RootInfo) : Bool :=
  match info.kind, r.root k with
  | .provider bd, some (.param p) =>
    (match bd.source with
      | .usesParam _ | .contractField _ => true
      | .rootProvider => false) &&
    (List.range params.length).any fun j =>
      params[j]?.map (·.1) == some p && r.params[j]? == some ⟨.effect bd.provider, .stateRef info.space⟩
  | .localSlot _, some .ssa | .paramPlace _, some .ssa => true
  | _, _ => false

/-- A7: the body against its U function's parameters `params`: as many arguments as the plan's origin, one plan
    parameter per U parameter, the U parameters distinct, every root and input as above, no two inputs to one value or
    root, no drop flag updated, and every root the plan names held by a U parameter. -/
def entryOk (P : Program) (b : Body) (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) : Bool :=
  b.paramCount == r.arity && r.params.length == params.length && decide (params.map (·.1)).Nodup &&
    b.drops.all (·.updates.isEmpty) &&
    (List.range b.roots.size).all (fun k => match b.roots[k]? with
      | some info => rootOk r params k info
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

/-- The slot state the root inputs give: each parameter's place holds what the U parameter that carries its argument
    holds, of that parameter's class. -/
def inputSlots (r : FnRec) (b : Body) (params : List (Nat × Fe.Sonatina.Ty)) : SlotAbs :=
  ⟨b.inputs.toList.filterMap fun input => match input.input, input.target with
    | .param index _ _, .root k => (carrier? r params index).map fun q => (k, .var q.1, q.2)
    | _, _ => none⟩

/-- The checker's state at the body's entry: the inputs' values defined, of their arguments' classes, the U parameters
    `params` bound, the parameters' places U promotes holding their arguments (`inputSlots`). -/
def entryAbs (_P : Program) (b : Body) (r : FnRec) (params : List (Nat × Fe.Sonatina.Ty)) : Abs :=
  ⟨inputVals r b, params.map (·.1), inputSlots r b params⟩

/-! ## The frame `enter` makes -/

/-- Where a root is at the start of a call, `n` the next fresh cell: a provider's, its provider's effect argument; a
    local slot or a parameter's place, the cell `n`. -/
def rootRefAt (effects : Array (Nat × Ref)) (n : Nat) (info : RootInfo) : Option Ref :=
  match info.kind with
  | .provider bd => effectOf effects bd.provider
  | .localSlot _ | .paramPlace _ => some (.cell n [])
  | _ => none

/-- The roots' locations at the start of a call, `n` the next fresh cell. -/
def rootsFrom (effects : Array (Nat × Ref)) : Nat → List RootInfo → List (Option Ref)
  | _, [] => []
  | n, info :: L => rootRefAt effects n info :: rootsFrom effects (if slotRoot info then n + 1 else n) L

/-- The cells `s` with a fresh empty cell per local slot and parameter's place of `L`, in order: the cells `enter`
    makes. -/
def pushSlots (s : InterpState) : List RootInfo → InterpState
  | [] => s
  | info :: L =>
    pushSlots (if slotRoot info then { s with cells := s.cells.push none, tys := s.tys.push info.ty } else s) L

/-- The local slots of `L` before its root `k`. -/
def slotsBefore (L : List RootInfo) (k : Nat) : Nat := ((L.take k).filter slotRoot).length

/-- The frame of a call of `func`, before its inputs, `n` the first fresh cell. -/
def frame0 (func : FuncId) (b : Body) (effects : Array (Nat × Ref)) (n : Nat) : Frame :=
  { func, body := b, block := b.entry, stmt := 0, env := Array.replicate b.values.size none,
    roots := (rootsFrom effects n b.roots.toList).toArray, borrows := #[], pending := none, sessions := #[],
    flags := (b.drops.map (·.flags)).getD #[] }

/-! ## The fresh cells of the local slots -/

theorem rootsFrom_get (effects : Array (Nat × Ref)) :
    ∀ (L : List RootInfo) (n k : Nat) {info : RootInfo}, L[k]? = some info →
      (rootsFrom effects n L)[k]? = some (rootRefAt effects (n + slotsBefore L k) info)
  | [], _, _, _, h => by simp at h
  | i :: L, n, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [rootsFrom, slotsBefore]
  | i :: L, n, k + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [rootsFrom, List.getElem?_cons_succ]
    rw [rootsFrom_get effects L _ k h]
    congr 2
    simp only [slotsBefore, List.take_succ_cons, List.filter_cons]
    split <;> simp_all
    omega

theorem slotsBefore_lt : ∀ (L : List RootInfo) (k : Nat) {info : RootInfo}, L[k]? = some info →
    slotRoot info = true → slotsBefore L k < (L.filter slotRoot).length
  | [], _, _, h, _ => by simp at h
  | i :: L, 0, _, h, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [slotsBefore, hs]
  | i :: L, k + 1, _, h, hs => by
    have := slotsBefore_lt L k h hs
    simp only [slotsBefore, List.take_succ_cons, List.filter_cons] at this ⊢
    split <;> simp <;> omega

theorem slotsBefore_strict : ∀ (L : List RootInfo) (k₁ k₂ : Nat) {info : RootInfo}, k₁ < k₂ →
    L[k₁]? = some info → slotRoot info = true → slotsBefore L k₁ < slotsBefore L k₂
  | [], _, _, _, _, h, _ => by simp at h
  | i :: L, 0, k₂ + 1, _, _, h, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [slotsBefore, hs]
  | i :: L, k₁ + 1, k₂ + 1, _, hlt, h, hs => by
    have := slotsBefore_strict L k₁ k₂ (by omega) h hs
    simp only [slotsBefore, List.take_succ_cons, List.filter_cons] at this ⊢
    split <;> simp <;> omega
  | _ :: _, _, 0, _, hlt, _, _ => by omega

/-- Two local slots of `L` before which as many lie are the same. -/
theorem slotsBefore_inj {L : List RootInfo} {k₁ k₂ : Nat} {i₁ i₂ : RootInfo} (h₁ : L[k₁]? = some i₁)
    (hs₁ : slotRoot i₁ = true) (h₂ : L[k₂]? = some i₂) (hs₂ : slotRoot i₂ = true)
    (he : slotsBefore L k₁ = slotsBefore L k₂) : k₁ = k₂ := by
  rcases Nat.lt_trichotomy k₁ k₂ with hl | rfl | hl
  · exact absurd he (Nat.ne_of_lt (slotsBefore_strict L _ _ hl h₁ hs₁))
  · rfl
  · exact absurd he.symm (Nat.ne_of_lt (slotsBefore_strict L _ _ hl h₂ hs₂))

theorem pushSlots_size : ∀ (s : InterpState) (L : List RootInfo),
    (pushSlots s L).cells.size = s.cells.size + (L.filter slotRoot).length
  | _, [] => rfl
  | s, i :: L => by
    simp only [pushSlots, List.filter_cons]
    rw [pushSlots_size]
    split <;> simp
    omega

theorem pushSlots_keep : ∀ (s : InterpState) (L : List RootInfo), CellsKeep s.cells.size s (pushSlots s L)
  | s, [] => CellsKeep.refl _ s
  | s, i :: L => by
    simp only [pushSlots]
    split
    · have h := pushSlots_keep { s with cells := s.cells.push none, tys := s.tys.push i.ty } L
      refine ⟨by have := h.1; simp at this; omega, fun id hid => ?_⟩
      rw [h.2 id (by simp; omega)]
      simp [Array.getElem?_push, Nat.ne_of_lt hid]
    · exact pushSlots_keep s L

/-- A fresh cell. -/
theorem newCell_run {ρ σ : Type} (s : InterpState) (ty : TypeId) (v : Option Value) :
    (newCell ty v : InterpM ρ σ Nat).run s = pure (s.cells.size, { s with cells := s.cells.push v, tys := s.tys.push ty }) :=
  rfl

/-- The roots' locations, each root's from the cells before it. -/
theorem mapM_roots_run {ρ σ : Type} {effects : Array (Nat × Ref)} {F : RootInfo → InterpM ρ σ (Option Ref)} :
    ∀ (L : List RootInfo) (s : InterpState),
      (∀ info ∈ L, ∀ s : InterpState, (F info).run s = pure (rootRefAt effects s.cells.size info,
        if slotRoot info then { s with cells := s.cells.push none, tys := s.tys.push info.ty } else s)) →
      (L.mapM F).run s = pure (rootsFrom effects s.cells.size L, pushSlots s L)
  | [], _, _ => rfl
  | info :: L, s, h => by
    simp only [List.mapM_cons, StateT.run_bind, h info List.mem_cons_self s, pure_bind]
    rw [mapM_roots_run L _ (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    simp only [pure_bind, StateT.run_pure, rootsFrom, pushSlots]
    split <;> simp_all

/-- `materialize` of `x` at the type `ty` of `P`, against the cells `s`: a capability's argument that is no reference
    goes to a fresh cell. -/
def matRun (P : Program) (ty : TypeId) (x : Value) (s : InterpState) : Value × InterpState :=
  match (P.types[ty]?).map (·.kind), x with
  | some (.capability ..), .ref r => (.ref r, s)
  | some (.capability _ target), x =>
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
  cases k <;> cases x <;> first | rfl | simp [StateT.run_bind, newCell_run]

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
  · exact ⟨by simp, fun id hid => by simp [Array.getElem?_push, Nat.ne_of_lt hid]⟩
  · exact CellsKeep.refl _ s

/-- A whole write of a cell. -/
theorem writeCell_run {ρ σ : Type} {s : InterpState} {c : Nat} (x : Value) (h : c < s.cells.size) :
    (writeCell c [] x : InterpM ρ σ Unit).run s = pure ((), s.setCell c x) := by
  unfold writeCell
  simp only [getThe, MonadStateOf.get, StateT.run_bind, stateT_get_run, pure_bind, h, dite_true]
  split <;> simp [Value.set, InterpState.setCell, Array.setIfInBounds, h] <;> rfl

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

/-- The argument of an input U holds, of a class that is not erased, is related to what U passes. -/
theorem argHeld_rel {r : FnRec} {params : List (Nat × Fe.Sonatina.Ty)} {W : W}
    {s : InterpState} {args : Array Value} {effects : Array (Nat × Ref)} {vs : List Fe.Sonatina.H.Val}
    {index : Nat} {v : ValueId} {c : Class} {a : Value} (hpl : r.params.length = params.length)
    (ha : args.size = r.arity ∧ vs.length = r.params.length ∧
      ∀ (j : Nat) p x, r.params[j]? = some p → vs[j]? = some x → InputRel W s args effects p x)
    (hh : argHeld r params index v c = true) (hc : c ≠ .erased)
    (ha' : args[index]? = some a) : ∃ x, ValRel W s c a (some x) := by
  simp only [argHeld, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at hh
  rcases hh with ⟨rfl, -⟩ | ⟨j, hj, hjj⟩
  · exact absurd rfl hc
  · split at hjj
    · next k ty hpj =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hjj
      obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by rw [ha.2.1, hpl]; exact hj)⟩
      have hin := ha.2.2 j _ x hjj.1 hx
      simp only [InputRel] at hin
      obtain ⟨a', ha'', hrel⟩ := hin
      rw [ha'] at ha''
      cases ha''
      exact ⟨x, hrel⟩
    · cases hjj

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

/-- An input `entryOk` accepts: argument `index` taken as value `v`, of its argument's class (the value's type's, or
    erased); or written to a parameter's place `k` U promotes, the U parameter `p` carrying it at a class `c`. -/
theorem inputOk_cases {P : Program} {b : Body} {r : FnRec} {params : List (Nat × Fe.Sonatina.Ty)} {input : Input}
    (h : inputOk P b r params input = true) :
    (∃ index sp v c, input = ⟨.param index sp false, .value v⟩ ∧ v < b.values.size ∧ index < r.arity ∧
      valClass P b v = some c ∧ (c = inputClass r index ∨ inputClass r index = .erased) ∧
      argHeld r params index v (inputClass r index) = true) ∨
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
      obtain ⟨⟨⟨⟨hsc, hi⟩, hs⟩, info, hk, hpl⟩, ⟨p, c⟩, hc, hcf⟩ := h
      subst hsc
      exact .inr ⟨index, sp, k, info, p, c, rfl, hi, hs, hk, hpl, hc, hcf⟩
    | value v =>
      simp only [inputOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨⟨⟨hsc, hv⟩, hi⟩, hc⟩ := h
      subst hsc
      split at hc
      · next c hcl =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        exact .inl ⟨index, sp, v, c, rfl, hv, hi, hcl, hc.1, hc.2⟩
      · cases hc

/-- The U parameter `carrier?` names, at the plan parameter that carries the argument. -/
theorem carrier?_spec {r : FnRec} {params : List (Nat × Fe.Sonatina.Ty)} {index p : Nat} {c : Class}
    (h : carrier? r params index = some (p, c)) :
    ∃ j ty, params[j]? = some (p, ty) ∧ r.params[j]? = some ⟨.param index, c⟩ := by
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
  roots : ∀ (k : Nat) (info : RootInfo), b.roots[k]? = some info → rootOk r params k info = true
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

/-- `enter` of a body `entryOk` accepts, on arguments `ArgsRel` relates to U values: no host operation, a fresh empty
    cell per local slot, the frame `frame0` with its inputs defined. -/
theorem enter_run {P : Program} {host : Fe.Host.Host Env World} {fid : FuncId} {func : Func} {owner : Owner}
    {proj dimpl : Bool} {res : TypeId} {b : Body} {r : FnRec} {params : List (Nat × Fe.Sonatina.Ty)} {W : W}
    {s : InterpState} {args : Array Value} {effects : Array (Nat × Ref)} {vs : List Fe.Sonatina.H.Val}
    (hf : P.funcs[fid]? = some func) (hk : func.kind = .body owner proj dimpl res b)
    (he : EntryFacts P b r params) (ha : args.size = r.arity ∧ vs.length = r.params.length ∧
      ∀ (j : Nat) p x, r.params[j]? = some p → vs[j]? = some x → InputRel W s args effects p x) :
    (enter P host fid args effects : InterpM Env World Frame).run s =
      pure (b.inputs.toList.foldl (stepInput args) (frame0 fid b effects s.cells.size), pushSlots s b.roots.toList) := by
  have hpc : b.paramCount = args.size := he.arity.trans ha.1.symm
  -- each root: a provider's, of a `uses` parameter or a contract field, whose effect argument the caller gives; or a
  -- local slot
  have hroots : ∀ info ∈ b.roots, (∃ bd ref, info.kind = .provider bd ∧
      (bd.source matches .usesParam _ | .contractField _) ∧ effectOf effects bd.provider = some ref) ∨
      ∃ name, info.kind = .localSlot name := by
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
      simp only [InputRel] at hin
      obtain ⟨ref, href, -⟩ := hin
      refine .inl ⟨bd, ref, hkind, ?_, href⟩
      revert hsrc
      cases bd.source <;> simp
    · next name hkind hrk => exact .inr ⟨name, hkind⟩
    · cases hro
  unfold enter
  simp only [hf, expectSome_some, pure_bind, hk, hpc, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [StateT.run_bind, Array.mapM_eq_mapM_toList, StateT.run_map, mapM_roots_run (effects := effects)]
  · simp only [map_pure, pure_bind]
    have hfl : ∀ fr : Frame, fr.body = b → (fr.applyFlags (.blockStart b.entry) : InterpM Env World Frame) = pure fr :=
      fun fr hb => applyFlags_eq (hb ▸ he.flags) _
    rw [hfl _ rfl, pure_bind, ← Array.foldlM_toList]
    rw [list_foldlM_of (Q := fun fr => fr.body = b ∧ fr.env.size = b.values.size) ?_ ⟨rfl, by simp⟩]
    · rfl
    intro input hin fr hq
    obtain ⟨index, sp, v, c, rfl, hv, hi, hcl, hh, hkeep⟩ := inputOk_cases (he.inputs input hin)
    obtain ⟨info, hinfo⟩ : ∃ info, b.values[v]? = some info := ⟨_, Array.getElem?_eq_getElem hv⟩
    have hcls : classOf P info.ty = some c := by
      simp only [valClass, hinfo, Option.bind_some] at hcl
      exact hcl
    obtain ⟨a, harg⟩ : ∃ a, args[index]? = some a :=
      ⟨_, Array.getElem?_eq_getElem (by rw [ha.1]; exact hi)⟩
    have hx : capTy P info.ty = true → ∃ r, a = .ref r := by
      intro hcap
      have hc : c ≠ .erased := by
        intro hc
        subst hc
        simp [keepsArg, hinfo, hcap] at hkeep
      obtain ⟨x, hrel⟩ := argHeld_rel he.plen ha hh hc harg
      exact ref_of_capTy hcls hcap hc hrel
    have hv' : v < fr.env.size := hq.2 ▸ hv
    refine ⟨?_, ?_⟩
    · simp only [Frame.valueTy, hq.1, hinfo, expectSome_some, map_pure, pure_bind, harg]
      split
      all_goals
        first
          | contradiction
          | simp only [pure_bind, materialize_of hcls hx, define_eq hv', stepInput, harg, Option.getD_some]
    · simp only [stepInput, harg, Option.getD_some, setVal_body, setVal_env_size]
      exact hq
  · intro info hin s'
    rcases hroots info (by simpa using hin) with ⟨bd, ref, hkind, hsrc, href⟩ | ⟨name, hkind⟩
    · simp only [hkind, rootRefAt, href, slotRoot]
      split at hsrc
      · next hs => simp only [hs, effectOf] at href ⊢; simp [href]
      · next hs => simp only [hs, effectOf] at href ⊢; simp [href]
      · simp at hsrc
    · simp only [hkind, rootRefAt, slotRoot, ite_true, StateT.run_map, newCell_run, map_pure]

/-! ## The inputs' frame -/

section Inputs

variable {args : Array Value}

theorem stepInput_fields (fr : Frame) (input : Input) :
    (stepInput args fr input).body = fr.body ∧ (stepInput args fr input).block = fr.block ∧
      (stepInput args fr input).stmt = fr.stmt ∧ (stepInput args fr input).work = fr.work ∧
      (stepInput args fr input).pending = fr.pending ∧ (stepInput args fr input).borrows = fr.borrows ∧
      (stepInput args fr input).sessions = fr.sessions ∧ (stepInput args fr input).env.size = fr.env.size := by
  unfold stepInput
  split <;> simp

theorem foldl_fields : ∀ (L : List Input) (fr : Frame),
    (L.foldl (stepInput args) fr).body = fr.body ∧ (L.foldl (stepInput args) fr).block = fr.block ∧
      (L.foldl (stepInput args) fr).stmt = fr.stmt ∧ (L.foldl (stepInput args) fr).work = fr.work ∧
      (L.foldl (stepInput args) fr).pending = fr.pending ∧ (L.foldl (stepInput args) fr).borrows = fr.borrows ∧
      (L.foldl (stepInput args) fr).sessions = fr.sessions ∧
      (L.foldl (stepInput args) fr).env.size = fr.env.size
  | [], _ => by simp
  | x :: L, fr => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := foldl_fields L (stepInput args fr x)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := stepInput_fields (args := args) fr x
    simp only [List.foldl_cons]
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6, h7.trans g7, h8.trans g8⟩

/-- A root located after the inputs was located before them. -/
theorem foldl_roots : ∀ (L : List Input) (fr : Frame) {k : Nat} {ref : Ref},
    (L.foldl (stepInput args) fr).roots[k]? = some (some ref) → fr.roots[k]? = some (some ref)
  | [], _, _, _, h => h
  | x :: L, fr, _, _, h => by
    have := foldl_roots L _ h
    unfold stepInput at this
    split at this
    · exact setVal_roots this
    · exact this

/-- A root that is no temporary and no capability's representation keeps its location through the inputs. -/
theorem foldl_roots_keep : ∀ (L : List Input) (fr : Frame) {k : Nat} {ref : Option Ref} {info : RootInfo},
    fr.body.roots[k]? = some info → (∀ src, info.kind ≠ .temporary src ∧ info.kind ≠ .capabilityRepresentation src) →
    fr.roots[k]? = some ref → (L.foldl (stepInput args) fr).roots[k]? = some ref
  | [], _, _, _, _, _, _, h => h
  | x :: L, fr, _, _, _, hi, hk, h => by
    simp only [List.foldl_cons]
    have hb : (stepInput args fr x).body = fr.body := (stepInput_fields fr x).1
    refine foldl_roots_keep L _ (hb ▸ hi) hk ?_
    unfold stepInput
    split
    · exact setVal_roots_kept h hi hk
    · exact h

/-- A value the inputs define is an argument an input takes as it, or was defined before them. -/
theorem foldl_env : ∀ (L : List Input) (fr : Frame) {v : ValueId} {x : Value},
    (L.foldl (stepInput args) fr).env[v]? = some (some x) →
    (∃ index sp sc, (⟨.param index sp sc, .value v⟩ : Input) ∈ L ∧ args[index]?.getD default = x) ∨
      fr.env[v]? = some (some x)
  | [], _, _, _, h => .inr h
  | y :: L, fr, v, x, h => by
    rcases foldl_env L _ h with ⟨index, sp, sc, hm, hx⟩ | h'
    · exact .inl ⟨index, sp, sc, List.mem_cons_of_mem _ hm, hx⟩
    · unfold stepInput at h'
      split at h'
      · next index sp sc u hin htg =>
        by_cases hvu : v = u
        · subst hvu
          obtain ⟨inp, tgt⟩ := y
          simp only at hin htg
          subst hin htg
          left
          refine ⟨index, sp, sc, List.mem_cons_self, ?_⟩
          have hlt : v < fr.env.size := by
            rcases Nat.lt_or_ge v fr.env.size with hl | hl
            · exact hl
            · simp [Frame.setVal, hl] at h'
          rw [setVal_env_self hlt] at h'
          cases h'
          rfl
        · rw [setVal_env_ne hvu] at h'
          exact .inr h'
      · exact .inr h'

/-- A value defined before the inputs stays defined. -/
theorem foldl_env_keep : ∀ (L : List Input) (fr : Frame) {v : ValueId} {x : Value},
    fr.env[v]? = some (some x) → ∃ y, (L.foldl (stepInput args) fr).env[v]? = some (some y)
  | [], _, _, x, h => ⟨x, h⟩
  | y :: L, fr, v, x, h => by
    simp only [List.foldl_cons]
    unfold stepInput
    split
    · next index sp sc u _ _ =>
      by_cases hvu : v = u
      · subst hvu
        have hlt : v < fr.env.size := by
          rcases Nat.lt_or_ge v fr.env.size with hl | hl
          · exact hl
          · simp [Array.getElem?_eq_none hl] at h
        exact foldl_env_keep L _ (setVal_env_self hlt)
      · exact foldl_env_keep L _ (by rw [setVal_env_ne hvu]; exact h)
    · exact foldl_env_keep L _ h

/-- An input's value is defined after the inputs. -/
theorem foldl_env_input : ∀ (L : List Input) (fr : Frame) {index : Nat} {sp : AddressSpace} {sc : Bool}
    {v : ValueId}, (⟨.param index sp sc, .value v⟩ : Input) ∈ L → v < fr.env.size →
    ∃ y, (L.foldl (stepInput args) fr).env[v]? = some (some y)
  | [], _, _, _, _, _, h, _ => by cases h
  | y :: L, fr, index, sp, sc, v, hm, hv => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact foldl_env_keep L _ (by simp only [stepInput]; exact setVal_env_self hv)
    · exact foldl_env_input L _ hm (by rw [(stepInput_fields fr y).2.2.2.2.2.2.2]; exact hv)

end Inputs

/-- A7: `enter` of a body `entryOk` accepts, on arguments `ArgsRel` relates to the U values `vs`, makes, with no host
    operation, a fresh empty cell per local slot and a frame at the body's entry, its first statement, that `Inv`
    relates to the environment the U function's parameters bind to `vs`, under `entryAbs`, the frame's own cells those
    from the call's on; `StRel` kept. -/
theorem enter_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {fid : FuncId} {func : Func}
    {owner : Owner} {proj dimpl : Bool} {res : TypeId} {b : Body} {r : FnRec}
    {params : List (Nat × Fe.Sonatina.Ty)} {W : W} {s : InterpState} {w : World} {args : Array Value}
    {effects : Array (Nat × Ref)} {vs : List Fe.Sonatina.H.Val} {structs : List (String × List Fe.Sonatina.Ty)}
    {env : HEnv} {hs : Fe.Sonatina.H.State}
    (hf : P.funcs[fid]? = some func) (hk : func.kind = .body owner proj dimpl res b)
    (hok : entryOk P b r params = true) (ha : ArgsRel W s r args effects vs)
    (hp : bindVals structs {} params vs = some env) (hrel : StRel W s w hs) :
    ∃ fr G s₀ w₀, EnterOk P host I fid args effects s w fr s₀ w₀ ∧ W ≤ G ∧ CellsKeep s.cells.size s s₀ ∧
      fr.block = b.entry ∧ fr.stmt = 0 ∧ Inv G s₀ s.cells.size P b r fr env (entryAbs P b r params) ∧
      StRel G s₀ w₀ hs := by
  have he := entryFacts hok
  have hkeep := pushSlots_keep s b.roots.toList
  refine ⟨_, W, pushSlots s b.roots.toList, w,
    by unfold EnterOk; rw [enter_run hf hk he ⟨ha.1, ha.2.1, ha.2.2.1⟩]; rfl, W.le_refl, hkeep, ?_⟩
  obtain ⟨hb, hbl, hst, hw, hpe, hbr, hss, hsz⟩ :=
    foldl_fields (args := args) b.inputs.toList (frame0 fid b effects s.cells.size)
  -- each argument U holds, related
  have harg : ∀ {index : Nat} {v : ValueId} {c : Class}, argHeld r params index v c = true →
      ∀ a, args[index]? = some a → ValRel W s c a ((r.val v).bind (evalOp env)) := by
    intro index v c hh a ha'
    simp only [argHeld, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at hh
    rcases hh with ⟨rfl, hvi⟩ | ⟨j, hj, hjj⟩
    · rw [valIs_eq hvi]; trivial
    · split at hjj
      · next k ty hpj =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hjj
        obtain ⟨hrj, hvi⟩ := hjj
        obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x :=
          ⟨_, List.getElem?_eq_getElem (by rw [ha.2.1, he.plen]; exact hj)⟩
        have hin := ha.2.2.1 j _ x hrj hx
        simp only [InputRel] at hin
        obtain ⟨a', ha'', hrel⟩ := hin
        rw [ha'] at ha''
        cases ha''
        rw [valIs_eq hvi]
        simp only [Option.bind_some, evalOp, bindVals_get hp he.nodup hpj hx]
        exact hrel
      · cases hjj
  -- each root the plan holds in a U parameter: a provider's, located where the parameter holds it
  have hroot : ∀ (k : Nat) (info : RootInfo) (p : Nat), b.roots[k]? = some info → r.root k = some (.param p) →
      ∃ bd ref, info.kind = .provider bd ∧ effectOf effects bd.provider = some ref ∧
        ValRel W s (.stateRef info.space) (.ref ref) env[p]? := by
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
      simp only [InputRel] at hin
      obtain ⟨ref, href, hrel⟩ := hin
      obtain ⟨⟨p'', ty⟩, hpj'⟩ : ∃ q, params[j]? = some q :=
        ⟨_, List.getElem?_eq_getElem hj⟩
      rw [hpj'] at hpj
      simp only [Option.map_some, Option.some.injEq] at hpj
      subst hpj
      refine ⟨bd, ref, hkind, href, ?_⟩
      rw [bindVals_get hp he.nodup hpj' hx]
      exact hrel
    · next name hkind hrk => rw [hrp] at hrk; cases hrk
    · cases hro
  -- each local slot, at its fresh cell after the inputs
  have hslot : ∀ (k : Nat) (info : RootInfo) (name : Option String), b.roots[k]? = some info →
      info.kind = .localSlot name →
      (b.inputs.toList.foldl (stepInput args) (frame0 fid b effects s.cells.size)).roots[k]? =
        some (some (.cell (s.cells.size + slotsBefore b.roots.toList k) [])) := by
    intro k info name hk hkind
    refine foldl_roots_keep _ _ (by simpa [frame0] using hk) (fun src => by rw [hkind]; exact ⟨nofun, nofun⟩) ?_
    simp [frame0, rootsFrom_get effects _ _ _ (by simpa using hk : b.roots.toList[k]? = some info), rootRefAt,
      hkind]
  -- the inputs' values, related
  have hvals : ∀ v x, (b.inputs.toList.foldl (stepInput args) (frame0 fid b effects s.cells.size)).env[v]? =
      some (some x) → ∃ c, valClass P b v = some c ∧ ValRel W s c x ((r.val v).bind (evalOp env)) := by
    intro v x hv
    rcases foldl_env _ _ hv with ⟨index, sp, sc, hm, hx⟩ | h0
    · obtain ⟨index', sp', v', c, heq, hvlt, hilt, hcl, hh, -⟩ := inputOk_cases (he.inputs _ hm)
      simp only [Input.mk.injEq, InputKind.param.injEq, InputTarget.value.injEq] at heq
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := heq
      obtain ⟨a, ha'⟩ : ∃ a, args[index]? = some a := ⟨_, Array.getElem?_eq_getElem (by rw [ha.1]; exact hilt)⟩
      rw [ha'] at hx
      simp only [Option.getD_some] at hx
      subst hx
      exact ⟨c, hcl, harg hh a ha'⟩
    · simp [frame0, Array.getElem?_replicate] at h0
  refine ⟨hbl, hst, ⟨hw.trans rfl, hpe.trans rfl, hbr.trans rfl, hss.trans rfl, ?_, ?_, ?_, ?_, hb.trans rfl,
    he.flags, by rw [hsz]; simp [frame0], by rw [pushSlots_size]; omega⟩, hrel⟩
  · -- the inputs' values: defined and related, of their arguments' classes
    intro v c hv
    have hv := Abs.mem_of_cls hv
    simp only [entryAbs, inputVals, List.mem_filterMap] at hv
    obtain ⟨input, hm, htg⟩ := hv
    have hok := he.inputs _ hm
    obtain ⟨index, sp, v', c', rfl, hvlt, -, -, -, -⟩ := inputOk_cases hok
    simp only [Option.some.injEq, Prod.mk.injEq] at htg
    obtain ⟨rfl, rfl⟩ := htg
    obtain ⟨y, hy⟩ := foldl_env_input (args := args) _ (frame0 fid b effects s.cells.size) hm (by simp [frame0, hvlt])
    obtain ⟨c'', hc'', hr'⟩ := hvals _ _ hy
    rw [inputOk_class hok, Option.some.injEq] at hc''
    subst hc''
    exact ⟨y, hy, ValRel.mono W.le_refl hkeep _ hr'⟩
  · -- each value held in a parameter
    intro v c hv k hk
    have hv := Abs.mem_of_cls hv
    simp only [entryAbs, inputVals, List.mem_filterMap] at hv
    obtain ⟨input, hm, htg⟩ := hv
    obtain ⟨index, sp, v', c', rfl, -, -, -, hh, -⟩ := inputOk_cases (he.inputs _ hm)
    simp only [Option.some.injEq, Prod.mk.injEq] at htg
    obtain ⟨rfl, -⟩ := htg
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
  · -- the roots: providers held by the U parameters, local slots at their fresh cells
    refine ⟨fun k info p hk hrp => ?_, fun k hsl => ?_, fun k₁ k₂ id h₁ h₂ hr₁ hr₂ => ?_,
      fun k info bd hk hkind hsrc => ?_⟩
    · obtain ⟨bd, ref, hkind, href, hrr⟩ := hroot k info p hk hrp
      refine ⟨bd, ref, hkind, foldl_roots_keep _ _ (by simpa [frame0] using hk)
        (fun src => by rw [hkind]; exact ⟨nofun, nofun⟩) ?_, ValRel.mono W.le_refl hkeep _ hrr⟩
      simp [frame0, rootsFrom_get effects _ _ _ (by simpa using hk : b.roots.toList[k]? = some info), rootRefAt,
        hkind, href]
    · obtain ⟨-, info, name, hk, hkind⟩ := ssaSlot_kind hsl
      refine ⟨_, hslot k info name hk hkind, Nat.le_add_right _ _, ?_, fun o c ho => by simp [entryAbs] at ho⟩
      rw [pushSlots_size]
      have := slotsBefore_lt _ _ (by simpa using hk : b.roots.toList[k]? = some info) (by simp [slotRoot, hkind])
      omega
    · obtain ⟨-, i₁, n₁, hk₁, hkind₁⟩ := ssaSlot_kind h₁
      obtain ⟨-, i₂, n₂, hk₂, hkind₂⟩ := ssaSlot_kind h₂
      rw [hslot k₁ i₁ n₁ hk₁ hkind₁] at hr₁
      rw [hslot k₂ i₂ n₂ hk₂ hkind₂] at hr₂
      simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hr₁ hr₂
      exact slotsBefore_inj (L := b.roots.toList) (by simpa using hk₁) (by simp [slotRoot, hkind₁])
        (by simpa using hk₂) (by simp [slotRoot, hkind₂]) (by omega)
    · -- no root of a root provider: `rootOk` refuses one
      have hr := he.roots k info hk
      unfold rootOk at hr
      split at hr
      · next bd' _ hkind' _ =>
        rw [hkind] at hkind'
        cases hkind'
        simp [hsrc] at hr
      · next _ hkind' _ =>
        rw [hkind] at hkind'
        cases hkind'
      · cases hr
  · -- the U values the roots read: parameters
    intro j hj
    simp only [entryAbs, rootVars, List.mem_append, List.mem_filterMap] at hj
    rcases hj with ⟨⟨k, src⟩, hm, hsrc⟩ | ⟨⟨k, o⟩, hm, -⟩
    · cases src with
      | param p =>
        simp only [Option.some.injEq] at hsrc
        subst hsrc
        exact he.rootsIn k _ hm
      | _ => simp at hsrc
    · simp at hm

end Fe.Link2
