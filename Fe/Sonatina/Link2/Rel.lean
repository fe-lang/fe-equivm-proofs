import Fe.Sonatina.Link2.Plan
import Fe.Sonatina.Link2.Statement
import Fe.Sem.Lemmas.Tactic
import Fe.Sem.Theory.Codec

/-!
# Link 2's simulation relation (`s4/link2/POC-PLAN.md` §3.1, tip T2)

The relation between a state of fe-spec's interpreter and a state of H, restricted to what slice S1 (the arm and init
bodies of FeScalarStore and FeConstant, as functions) needs, and the spec-side vocabulary `funcSim` is stated in.

- `ValRel W s c x h`: the spec value `x` against what U holds for it (`h`, `none` when U holds nothing), under the
  class `c`.  The ghost world `W` and the cells `s` are read by the memory classes only (T5).
- `WorldRel w st`: the spec's world against H's state, the same but for memory, which H keeps in its blocks.
- `CellsKeep n s s'`: the cells below `n` the same in `s'`, none removed; `ValRel.mono`: a related value stays related
  in a larger ghost world and in cells that keep the old ones.  (A frame against an H environment, `Inv`, is
  `Link2/Inv.lean`'s.)
- `StRel W s w st`: the worlds related, and H's heap requests within the ghost world's allocations.

The spec side of a simulation is a finite sequence of machine steps (`Steps`), from the frame `enter` makes: to a frame
at its `return` (`ReturnsTo`), or to a step that ends the run with an exit (`ExitsWith`).  `run` (a
`partial_fixpoint`) is unfolded one step at a time by fe-spec's `go_run`: `run_steps`, `run_exits`, `run_atReturn`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem

/-! ## The ghost world -/

/-- The ghost world (§3.1): spec cells held in H objects (cell ↦ block), spec allocations held in H blocks (address,
    length ↦ block), and the caller's objects a callee may not touch.  Empty in slice S1; the memory relations of T5
    read it. -/
structure W where
  objs : List (Nat × Nat) := []
  heap : List (Nat × Nat × Nat) := []
  frozen : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- `W'` extends `W`: it holds every object and allocation `W` holds, and freezes the same objects. -/
instance : LE W := ⟨fun a b => (∀ x ∈ a.objs, x ∈ b.objs) ∧ (∀ x ∈ a.heap, x ∈ b.heap) ∧ b.frozen = a.frozen⟩

theorem W.le_refl (a : W) : a ≤ a := ⟨fun _ h => h, fun _ h => h, rfl⟩

theorem W.le_trans {a b c : W} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  ⟨fun x h => h₂.1 x (h₁.1 x h), fun x h => h₂.2.1 x (h₁.2.1 x h), h₂.2.2.trans h₁.2.2⟩

/-- The heap requests the ghost world's allocations account for: each length rounded up to whole words. -/
def W.alignedSum (a : W) : Nat := (a.heap.map fun (_, len, _) => Fe.Sonatina.H.align32 len).sum

/-! ## Values, worlds, frames -/

/-- The reference is to a part of a packed storage-map entry, which the spec reaches through the collection's codec:
    `afterPlace` and `effectLocated` call its `get` for it, and copy it into a cell before a value or an effect argument
    holds it. -/
def entryLane? : Ref → Bool
  | .entryLane .. => true
  | _ => false

/-- A reference the spec reaches with no codec and no lane copy: at no entry lane, in no partial lane (`packedLane?`
    of it is false under any `pinRef`, and `wholeRef` keeps it). -/
def plainRef : Ref → Bool
  | .entryLane .. => false
  | .host _ _ (some l) => !l.partial
  | _ => true

mutual

/-- A spec value `x` against what U holds for it, under class `c` (`h` is `none` when U holds nothing), in the cells
    `s`:
    - an integer of `bits` bits, a value of its type (it fits; no integer type of one bit), is held as its bit pattern
      at `i{bits}`, a `bool` as `0` or `1` at `i1`;
    - an erased value is held as nothing;
    - a whole-slot place in state space `sp` (a reference to slot `a`, in no lane) is held as the word `a` at `i256`;
    - a struct or tuple is held as an aggregate of as many fields, each field related under its class;
    - a view of a part of a cell is held as what U holds for the value that part has in `s`;
    - a fixed string, the word of its bytes, is held as that word at `i256`;
    - a reference to a zero-sized place, at no entry lane, is held as an object reference. -/
def ValRel (W : W) (s : InterpState) : Class → Value → Option Fe.Sonatina.H.Val → Prop
  | .word bits signed, .int n, some (.int b x) =>
    b = bits ∧ x = (IntTy.mk bits signed).pattern n ∧ bits ≠ 1 ∧ (IntTy.mk bits signed).fits n = true
  | .word bits _, .bool c, some (.int b x) => bits = 1 ∧ b = 1 ∧ x = if c then 1 else 0
  | .erased, _, none => True
  | .stateRef sp, .ref (.host sp' a lane), some (.int b a') => sp' = sp ∧ lane = none ∧ b = 256 ∧ a' = a
  | .agg cs, .agg xs, some (.agg hs) => FieldsRel W s cs xs.toList hs
  | .snap c, .ref (.cell id path), h =>
    ∃ x v, s.cells[id]? = some (some x) ∧ x.get path = .ok v ∧ ValRel W s c v h
  | .str, .word w, some (.int b x) => b = 256 ∧ x = w
  | .zeroRef, .ref r, some (.ptr _ _) => entryLane? r = false
  | _, _, _ => False

/-- The fields of a struct or tuple against an aggregate's, each under its class. -/
def FieldsRel (W : W) (s : InterpState) : Fields → List Value → List Fe.Sonatina.H.Val → Prop
  | .nil, [], [] => True
  | .cons c cs, x :: xs, h :: hs => ValRel W s c x (some h) ∧ FieldsRel W s cs xs hs
  | _, _, _ => False

end

/-- The cells below `n` are the same in `s'` as in `s`, and `s'` has at least as many: what a run that writes only the
    cells from `n` on keeps (`newCell` only adds cells; nothing frees one). -/
def CellsKeep (n : Nat) (s s' : InterpState) : Prop :=
  s.cells.size ≤ s'.cells.size ∧ ∀ id, id < n → s'.cells[id]? = s.cells[id]?

theorem CellsKeep.refl (n : Nat) (s : InterpState) : CellsKeep n s s := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem CellsKeep.trans {n : Nat} {s s₁ s₂ : InterpState} (h₁ : CellsKeep n s s₁) (h₂ : CellsKeep n s₁ s₂) :
    CellsKeep n s s₂ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun id h => (h₂.2 id h).trans (h₁.2 id h)⟩

theorem CellsKeep.mono {n m : Nat} {s s' : InterpState} (h : CellsKeep n s s') (hm : m ≤ n) : CellsKeep m s s' :=
  ⟨h.1, fun id hid => h.2 id (Nat.lt_of_lt_of_le hid hm)⟩

/-- A related value stays related in a larger ghost world and in cells that keep the old ones. -/
theorem ValRel.mono {G G' : W} {s s' : InterpState} (_hW : G ≤ G') (hk : CellsKeep s.cells.size s s')
    (c : Class) : ∀ {x : Value} {h : Option Fe.Sonatina.H.Val}, ValRel G s c x h → ValRel G' s' c x h := by
  intro x h
  refine Class.rec
    (motive_1 := fun c => ∀ (x : Value) (h : Option Fe.Sonatina.H.Val), ValRel G s c x h → ValRel G' s' c x h)
    (motive_2 := fun cs => ∀ (xs : List Value) (hs : List Fe.Sonatina.H.Val), FieldsRel G s cs xs hs →
      FieldsRel G' s' cs xs hs)
    ?word ?erased ?stateRef ?agg ?snap ?str ?zeroRef ?nil ?cons c x h
  case agg =>
    intro cs ih x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | agg xs => cases v with
        | agg hs => exact ih _ _ hr
        | _ => exact hr
      | _ => cases v <;> exact hr
  case snap =>
    intro c ih x h hr
    cases x with
    | ref r => cases r with
      | cell id path =>
        obtain ⟨y, v, hy, hv, hr'⟩ := hr
        obtain ⟨hid, -⟩ := Array.getElem?_eq_some_iff.mp hy
        exact ⟨y, v, by rw [hk.2 id hid]; exact hy, hv, ih _ _ hr'⟩
      | _ => cases h with
        | none => exact hr
        | some v => cases v <;> exact hr
    | _ => cases h with
      | none => exact hr
      | some v => cases v <;> exact hr
  case nil =>
    intro xs hs hr
    cases xs <;> cases hs <;> exact hr
  case cons =>
    intro c cs ih₁ ih₂ xs hs hr
    cases xs <;> cases hs
    case cons.cons => exact ⟨ih₁ _ _ hr.1, ih₂ _ _ hr.2⟩
    all_goals exact hr
  all_goals
    intros
    rename_i x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr

/-- The spec value of class `.word bits sg` that U holds as the word `x` at `i{bits}`: a `bool` at one bit, else the
    integer of the type whose bit pattern `x` is. -/
def wordValue (bits : Nat) (sg : Bool) (x : Nat) : Value :=
  if bits = 1 then .bool (x == 1) else .int ((IntTy.mk bits sg).ofPattern x)

/-- A word U holds is the one spec value of its class with that bit pattern (`wordValue`). -/
theorem valRel_word_eq {W : W} {s : InterpState} {bits : Nat} {sg : Bool} {y : Value} {b x : Nat} (hb : 0 < bits)
    (h : ValRel W s (.word bits sg) y (some (.int b x))) : b = bits ∧ y = wordValue bits sg x := by
  cases y with
  | int n =>
    obtain ⟨rfl, rfl, h1, hf⟩ := h
    exact ⟨rfl, by simp [wordValue, h1, IntTy.ofPattern_pattern _ hb _ hf]⟩
  | bool c =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, by cases c <;> simp [wordValue]⟩
  | _ => simp [ValRel] at h

/-- Two worlds agree but for memory. -/
def WorldEq (w h : World) : Prop :=
  w.accounts = h.accounts ∧ w.logs = h.logs ∧ w.returnData = h.returnData ∧ w.feed = h.feed ∧ w.calls = h.calls

/-- The spec's world against H's state: the same but for memory, which H keeps in its blocks. -/
def WorldRel (w : World) (st : Fe.Sonatina.H.State) : Prop := WorldEq w st.world

/-- Whether values of `ty` take no space, as the compiler's `runtime_zero_sized_ty` says: `never`, an enum of no
    variant, an item; an array of no element or of elements that take none; a tuple, or a struct that is not pinned,
    whose fields all take none (`fuel` bounds the depth; out of fuel, no). -/
def zeroSized (P : Program) : Nat → TypeId → Bool
  | 0, _ => false
  | n + 1, ty =>
    match P.types[ty]? with
    | some info =>
      match info.kind with
      | .never | .item => true
      | .enum variants => variants.isEmpty
      | .array elem len => len == 0 || zeroSized P n elem
      | .tuple fields => fields.all (zeroSized P n)
      | .struct fields => info.pinned.isNone && fields.all fun f => zeroSized P n f.ty
      | _ => false
    | none => false

/-- How a value of `ty` is carried as a field of an aggregate: an integer type's word, `bool`'s bit, a fixed string's
    word, a tuple or struct as the aggregate of its fields' (`fuel` bounds the depth). -/
def fieldClass (P : Program) : Nat → TypeId → Option Class
  | 0, _ => none
  | n + 1, ty =>
    match P.types[ty]? with
    | some info =>
      match info.kind with
      | .int bits signed => some (.word bits signed)
      | .bool => some (.word 1 false)
      | .string _ => some .str
      | .tuple fields => (fields.toList.mapM (fieldClass P n)).map (.agg ∘ .ofList)
      | .struct fields => (fields.toList.mapM fun f => fieldClass P n f.ty).map (.agg ∘ .ofList)
      | _ => none
    | none => none

/-- The class of values of type `ty` (with the program's number of types as the depth bound): nothing for a zero-sized
    type; a view of a type that takes space, a snapshot of that type's value; a `mut` or `ref` capability of a
    zero-sized type, an unread reference; else as a field of an aggregate. -/
def classOf (P : Program) (ty : TypeId) : Option Class :=
  let fuel := P.types.size
  if zeroSized P fuel ty then some .erased
  else
    match P.types[ty]? with
    | some info =>
      match info.kind with
      | .capability .view target =>
        if zeroSized P fuel target then some .erased else (fieldClass P fuel target).map .snap
      | .capability _ target => if zeroSized P fuel target then some .zeroRef else none
      | _ => fieldClass P fuel ty
    | none => none

/-- A capability type (`mut`, `ref` or `view`): `materialize` puts a value of it that is no reference in a fresh
    cell. -/
def capTy (P : Program) (ty : TypeId) : Bool :=
  match (P.types[ty]?).map (·.kind) with
  | some (TyKind.capability ..) => true
  | _ => false

theorem capTy_some {P : Program} {ty : TypeId} (h : capTy P ty = true) :
    ∃ info k t, P.types[ty]? = some info ∧ info.kind = .capability k t := by
  unfold capTy at h
  cases hi : P.types[ty]? with
  | none => simp [hi] at h
  | some info =>
    cases hk : info.kind <;> simp [hi, hk] at h
    case capability k t => exact ⟨info, k, t, rfl, hk⟩

theorem zeroSized_none {P : Program} {ty : TypeId} (h : P.types[ty]? = none) (n : Nat) : zeroSized P n ty = false := by
  cases n <;> simp [zeroSized, h]

theorem classOf_none {P : Program} {ty : TypeId} (h : P.types[ty]? = none) : classOf P ty = none := by
  simp [classOf, zeroSized_none h, h]

/-- The class of a capability type: nothing, a snapshot, or an unread reference. -/
theorem classOf_capTy {P : Program} {ty : TypeId} {c : Class} (h : classOf P ty = some c) (hc : capTy P ty = true) :
    c = .erased ∨ (∃ t, c = .snap t) ∨ c = .zeroRef := by
  obtain ⟨info, k, t, hi, hk⟩ := capTy_some hc
  have hz : ∀ n, zeroSized P n ty = false := fun n => by cases n <;> simp [zeroSized, hi, hk]
  cases k with
  | view =>
    simp only [classOf, hz, hi, hk, Bool.false_eq_true, ite_false] at h
    split at h
    · cases h; exact .inl rfl
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨a, -, rfl⟩ := h
      exact .inr (.inl ⟨a, rfl⟩)
  | «mut» | «ref» =>
    simp only [classOf, hz, hi, hk, Bool.false_eq_true, ite_false] at h
    split at h
    · cases h; exact .inr (.inr rfl)
    · cases h

/-- The class of the value `v` of the body `b`, from its N type. -/
def valClass (P : Program) (b : Body) (v : ValueId) : Option Class :=
  b.values[v]?.bind fun info => classOf P info.ty

/-- The spec state against H's: the worlds related; H's heap requests within the ghost world's allocations.  The cell and
    memory relations are T5's. -/
def StRel (W : W) (_s : InterpState) (w : World) (st : Fe.Sonatina.H.State) : Prop :=
  WorldRel w st ∧ st.heapReq ≤ W.alignedSum

/-- What a U parameter carries against the spec call's arguments and effect arguments. -/
def InputRel (W : W) (s : InterpState) (args : Array Value) (effects : Array (Nat × Ref)) (p : ParamRec)
    (x : Fe.Sonatina.H.Val) : Prop :=
  match p.input with
  | .param i => ∃ a, args[i]? = some a ∧ ValRel W s p.cls a (some x)
  | .effect q => ∃ ref, (effects.find? (·.1 == q)).map (·.2) = some ref ∧ ValRel W s p.cls (.ref ref) (some x)

/-- The effect arguments of a call the relation admits: each at a plain reference (`plainRef`), at no entry lane and
    in no partial lane.  The entry code passes contract fields at whole slots (`fieldSlot?`) and fresh root objects, and
    a body call `callOk` accepts passes none, so the two top statements discharge it at their entries.
    It is no invariant of every spec call: the spec copies an entry lane, and a lane a `mut` argument takes, into a
    cell, but passes a non-`mut` effect at a packed field at its partial lane (`wholeRef` keeps one; `effectLocated`,
    `Machine.lean:1114-1118`).  A template for calls that pass effects must refuse such an effect, or this conjunct is
    relaxed then (to effects a U parameter takes as a lane).  What it gives: a root provider's root, which the callee
    borrows, takes no codec call and no lane copy (`RootsInv.rootProvs`). -/
def EffectsOk (effects : Array (Nat × Ref)) : Prop :=
  ∀ q ref, (q, ref) ∈ effects → plainRef ref = true

/-- A spec call's arguments and effect arguments against the U call's argument values, through the plan's parameters:
    as many arguments as the body takes, one U value per U parameter, each related to what it carries; the effect
    arguments as `EffectsOk` admits. -/
def ArgsRel (W : W) (s : InterpState) (r : FnRec) (args : Array Value) (effects : Array (Nat × Ref))
    (vs : List Fe.Sonatina.H.Val) : Prop :=
  args.size = r.arity ∧ vs.length = r.params.length ∧
  (∀ (j : Nat) p x, r.params[j]? = some p → vs[j]? = some x → InputRel W s args effects p x) ∧ EffectsOk effects

/-- How H's exit (left) ends against the spec's (right): the same exit; a successful halt with the same data, the
    worlds the same but for memory; a revert with `Panic(code)`'s payload against the panic. -/
inductive ExitRel : Exit World → Exit World → Prop
  | revert (data : ByteArray) : ExitRel (.revert data) (.revert data)
  | panic (code : Nat) : ExitRel (.revert (panicData code)) (.panic code)
  | static : ExitRel .static .static
  | trap : ExitRel .trap .trap
  | oob : ExitRel .oob .oob
  | stop {data : ByteArray} {h w : World} (hw : WorldEq w h) : ExitRel (.stop data h) (.stop data w)

/-- An H halt `o` matches the spec's exit `e`: it is no `ub` and no `exhausted`, but an exit related to `e`. -/
def OutMatches (o : Fe.Sonatina.H.Outcome) (e : Exit World) : Prop :=
  ∃ x, o = .ends (.error x) ∧ ExitRel x e

/-! ## Runs of the specification, step by step -/

section Run

variable (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv)

/-- One machine step from cells `s` and world `w`, under the call `I`, that goes on, to `m'`, `s'`, `w'`. -/
def StepTo (m : Machine) (s : InterpState) (w : World) (m' : Machine) (s' : InterpState) (w' : World) : Prop :=
  (((step P host m).run s).run).exec I w = some (.ok (.ok (.inl m', s'), w'))

/-- Finitely many machine steps that go on. -/
inductive Steps : Machine → InterpState → World → Machine → InterpState → World → Prop
  | refl (m : Machine) (s : InterpState) (w : World) : Steps m s w m s w
  | step {m : Machine} {s : InterpState} {w : World} {m₁ : Machine} {s₁ : InterpState} {w₁ : World}
      {m' : Machine} {s' : InterpState} {w' : World} :
      StepTo P host I m s w m₁ s₁ w₁ → Steps m₁ s₁ w₁ m' s' w' → Steps m s w m' s' w'

/-- The step from `m` ends the run with the exit `e`. -/
def StepExits (m : Machine) (s : InterpState) (w : World) (e : Exit World) : Prop :=
  (((step P host m).run s).run).exec I w = some (.error e)

/-- `enter` makes the frame `fr` of a call of `f`. -/
def EnterOk (f : FuncId) (args : Array Value) (effects : Array (Nat × Ref)) (s : InterpState) (w : World)
    (fr : Frame) (s' : InterpState) (w' : World) : Prop :=
  (((enter P host f args effects).run s).run).exec I w = some (.ok (.ok (fr, s'), w'))

/-- The value a `return` of `ret` returns from the frame: unit for no value, else the operand's. -/
def RetVal (fr : Frame) : Option Operand → Value → Prop
  | none, v => v = unitValue
  | some op, v => fr.env[op.value]? = some (some v)

/-- The frame is at a `return` of `v`: no work, nothing open, the block's statements done, its drop flags unchanged
    there, and the terminator returns `v` (unit for `return` with no value). -/
def AtReturn (fr : Frame) (v : Value) : Prop :=
  fr.work = [] ∧ fr.sessions = #[] ∧ fr.borrows = #[] ∧
  (∀ s : InterpState,
    ((fr.applyFlags (.beforeTerminator fr.block) : InterpM Env World Frame).run s).run = pure (.ok (fr, s))) ∧
  ∃ blk ret, fr.body.blocks[fr.block]? = some blk ∧ blk.statements[fr.stmt]? = none ∧
    blk.terminator = .return ret ∧ RetVal fr ret v

/-- A call of `f` on `args` and `effects`, under the frames `rest`, returns `v`: `enter` makes its frame, which steps
    to its `return` of `v`, with the cells `s'` and the world `w'`. -/
def ReturnsTo (f : FuncId) (args : Array Value) (effects : Array (Nat × Ref)) (rest : List Frame)
    (s : InterpState) (w : World) (v : Value) (s' : InterpState) (w' : World) : Prop :=
  ∃ fr₀ s₀ w₀ frR, EnterOk P host I f args effects s w fr₀ s₀ w₀ ∧
    Steps P host I ⟨fr₀ :: rest⟩ s₀ w₀ ⟨frR :: rest⟩ s' w' ∧ AtReturn frR v

/-- A call of `f` on `args` and `effects`, under the frames `rest`, ends the run with the exit `e`: in `enter`, or at a
    step after it. -/
def ExitsWith (f : FuncId) (args : Array Value) (effects : Array (Nat × Ref)) (rest : List Frame)
    (s : InterpState) (w : World) (e : Exit World) : Prop :=
  (((enter P host f args effects).run s).run).exec I w = some (.error e) ∨
  ∃ fr₀ s₀ w₀ m s' w', EnterOk P host I f args effects s w fr₀ s₀ w₀ ∧
    Steps P host I ⟨fr₀ :: rest⟩ s₀ w₀ m s' w' ∧ StepExits P host I m s' w' e

variable {P host I}

theorem Steps.trans {m s w m₁ s₁ w₁ m₂ s₂ w₂} (h₁ : Steps P host I m s w m₁ s₁ w₁)
    (h₂ : Steps P host I m₁ s₁ w₁ m₂ s₂ w₂) : Steps P host I m s w m₂ s₂ w₂ := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

theorem Steps.single {m s w m' s' w'} (h : StepTo P host I m s w m' s' w') : Steps P host I m s w m' s' w' :=
  .step h (.refl _ _ _)

/-- A run is the run from where its steps lead. -/
theorem run_steps {m s w m' s' w'} (h : Steps P host I m s w m' s' w') :
    (((run P host m).run s).run).exec I w = (((run P host m').run s').run).exec I w' := by
  induction h with
  | refl => rfl
  | step hs _ ih =>
    rw [go_run, Fe.M.exec_bind]
    unfold StepTo at hs
    rw [hs]
    exact ih

/-- A run whose step exits ends with that exit. -/
theorem run_exits {m s w e} (h : StepExits P host I m s w e) :
    (((run P host m).run s).run).exec I w = some (.error e) := by
  rw [go_run, Fe.M.exec_bind]
  unfold StepExits at h
  rw [h]

/-- The return of the outermost frame: no flags change, nothing is open, the value is the run's. -/
theorem step_atReturn {fr : Frame} {v : Value} (h : AtReturn fr v) (s : InterpState) (w : World) :
    (((step P host ⟨[fr]⟩).run s).run).exec I w = some (.ok (.ok (.inr v, s), w)) := by
  obtain ⟨hw, hs, hb, hf, blk, ret, hblk, hst, ht, hv⟩ := h
  simp only [Sem.step, hblk, expectSome_some, pure_bind, hw, hst, go_bind, hf, ht, execTerminator, hs, hb,
    Array.isEmpty_empty, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
  cases ret with
  | none =>
    simp only [RetVal] at hv
    subst hv
    simp
  | some op =>
    simp only [RetVal] at hv
    simp [Frame.value, hv]

/-- A run from a frame at its `return` of `v`, with no caller, returns `v`. -/
theorem run_atReturn {fr : Frame} {v : Value} (h : AtReturn fr v) (s : InterpState) (w : World) :
    (((run P host ⟨[fr]⟩).run s).run).exec I w = some (.ok (.ok (v, s), w)) := by
  rw [go_run, Fe.M.exec_bind, step_atReturn h]
  rfl

/-- A call that returns, as `callFunc` runs it with no caller. -/
theorem callFunc_returnsTo {f args effects s w v s' w'} (h : ReturnsTo P host I f args effects [] s w v s' w') :
    (((callFunc P host f args effects).run s).run).exec I w = some (.ok (.ok (v, s'), w')) := by
  obtain ⟨fr₀, s₀, w₀, frR, he, hs, hr⟩ := h
  simp only [callFunc, go_bind, Fe.M.exec_bind]
  unfold EnterOk at he
  rw [he]
  simp only
  rw [run_steps hs, run_atReturn hr]

/-- A call that exits, as `callFunc` runs it with no caller. -/
theorem callFunc_exitsWith {f args effects s w e} (h : ExitsWith P host I f args effects [] s w e) :
    (((callFunc P host f args effects).run s).run).exec I w = some (.error e) := by
  simp only [callFunc, go_bind, Fe.M.exec_bind]
  rcases h with he | ⟨fr₀, s₀, w₀, m, s', w', he, hs, hx⟩
  · rw [he]
  · unfold EnterOk at he
    rw [he]
    simp only
    rw [run_steps hs, run_exits hx]

end Run

end Fe.Link2
