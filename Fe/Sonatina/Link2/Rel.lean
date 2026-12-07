import Fe.Sonatina.Link2.Plan
import Fe.Sonatina.Link2.Statement
import Fe.Sem.Lemmas.Tactic

/-!
# Link 2's simulation relation (`s4/link2/POC-PLAN.md` §3.1, tip T2)

The relation between a state of fe-spec's interpreter and a state of H, restricted to what slice S1 (the arm and init
bodies of FeScalarStore and FeConstant, as functions) needs, and the spec-side vocabulary `funcSim` is stated in.

- `ValRel W s c x h`: the spec value `x` against what U holds for it (`h`, `none` when U holds nothing), under the
  class `c`.  The ghost world `W` and the cells `s` are read by the memory classes only (T5).
- `WorldRel w st`: the spec's world against H's state, the same but for memory, which H keeps in its blocks.
- `FrameRel W s P r fr env`: a spec frame at a statement boundary against the H environment there: no work, no call
  pending, nothing borrowed or open; each value the frame has defined related, under its N type's class, to where the
  plan `r` says U holds it; each root the frame has located related to where U holds it.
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

/-- The heap requests the ghost world's allocations account for: each length rounded up to whole words. -/
def W.alignedSum (a : W) : Nat := (a.heap.map fun (_, len, _) => Fe.Sonatina.H.align32 len).sum

/-! ## Values, worlds, frames -/

/-- A spec value `x` against what U holds for it, under class `c` (`h` is `none` when U holds nothing):
    - an integer of `bits` bits is held as its bit pattern at `i{bits}`, a `bool` as `0` or `1` at `i1`;
    - an erased value is held as nothing;
    - a whole-slot place in state space `sp` (a reference to slot `a`, in no lane) is held as the word `a` at `i256`. -/
def ValRel (_W : W) (_s : InterpState) : Class → Value → Option Fe.Sonatina.H.Val → Prop
  | .word bits signed, .int n, some (.int b x) => b = bits ∧ x = (IntTy.mk bits signed).pattern n
  | .word bits _, .bool c, some (.int b x) => bits = 1 ∧ b = 1 ∧ x = if c then 1 else 0
  | .erased, _, none => True
  | .stateRef sp, .ref (.host sp' a lane), some (.int b a') => sp' = sp ∧ lane = none ∧ b = 256 ∧ a' = a
  | _, _, _ => False

/-- Two worlds agree but for memory. -/
def WorldEq (w h : World) : Prop :=
  w.accounts = h.accounts ∧ w.logs = h.logs ∧ w.returnData = h.returnData ∧ w.feed = h.feed ∧ w.calls = h.calls

/-- The spec's world against H's state: the same but for memory, which H keeps in its blocks. -/
def WorldRel (w : World) (st : Fe.Sonatina.H.State) : Prop := WorldEq w st.world

/-- The class of values of type `ty`: an integer type's word, `bool`'s bit, nothing for an empty tuple or struct. -/
def classOf (P : Program) (ty : TypeId) : Option Class :=
  match P.types[ty]? with
  | some info =>
    match info.kind with
    | .int bits signed => some (.word bits signed)
    | .bool => some (.word 1 false)
    | .tuple fields => if fields.isEmpty then some .erased else none
    | .struct fields => if fields.isEmpty then some .erased else none
    | _ => none
  | none => none

/-- The class of the value `v` of the body `b`, from its N type. -/
def valClass (P : Program) (b : Body) (v : ValueId) : Option Class :=
  b.values[v]?.bind fun info => classOf P info.ty

/-- A root's location against U: a `param k` root, of state space `sp`, is a whole-slot place there held by the U
    parameter value `vk` as its slot word. -/
def RootRel (W : W) (s : InterpState) (sp : AddressSpace) : RootSrc → Ref → Fe.Sonatina.H.HEnv → Prop
  | .param k, ref, env => ValRel W s (.stateRef sp) (.ref ref) env[k]?
  | _, _, _ => False

/-- A spec frame at a statement boundary against the H environment at the start of that statement's U range. -/
def FrameRel (W : W) (s : InterpState) (P : Program) (r : FnRec) (fr : Frame) (env : Fe.Sonatina.H.HEnv) : Prop :=
  fr.work = [] ∧ fr.pending = none ∧ fr.borrows = #[] ∧ fr.sessions = #[] ∧
  (∀ v x, fr.env[v]? = some (some x) →
    ∃ c, valClass P fr.body v = some c ∧ ValRel W s c x ((r.val v).bind (Fe.Sonatina.H.evalOp env))) ∧
  (∀ k ref, fr.roots[k]? = some (some ref) →
    ∃ info src, fr.body.roots[k]? = some info ∧ r.root k = some src ∧ RootRel W s info.space src ref env)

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

/-- A spec call's arguments and effect arguments against the U call's argument values, through the plan's parameters:
    as many arguments as the body takes, one U value per U parameter, each related to what it carries. -/
def ArgsRel (W : W) (s : InterpState) (r : FnRec) (args : Array Value) (effects : Array (Nat × Ref))
    (vs : List Fe.Sonatina.H.Val) : Prop :=
  args.size = r.arity ∧ vs.length = r.params.length ∧
  ∀ (j : Nat) p x, r.params[j]? = some p → vs[j]? = some x → InputRel W s args effects p x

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
