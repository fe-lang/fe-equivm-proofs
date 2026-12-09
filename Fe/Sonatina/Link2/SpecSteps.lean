import Fe.Sonatina.Link2.Rel

/-!
# The specification's steps, one lemma per statement kind (tip T2a)

What fe-spec's machine does at each statement kind of slice S1, from a frame at that statement with no work, symbolic in
the values (POC-PLAN §3.5: no body is evaluated by `simp`; nothing raises `maxHeartbeats`):

- `define v = forward src`, `define v = const c` (a constant the compiler evaluated): one step, `v` defined;
- `define v = load (root k) []` of an integer in storage: three steps (the place, the walk with the host's `sload`, the
  definition);
- `store (root k) [] ← src` of an integer in storage: three steps (the place, the walk with the host's `sstore`, the
  finish), or, in a static call, an exit `static` at the walk;
- a frame at its `return` (`atReturn_of`).

Each lemma assumes the body changes no drop flag (`NoFlags`), as S1's bodies do; drop elaboration is T6's.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem

/-! ## Monadic folds that do nothing but compute -/

theorem list_mapM_of {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f : α → m β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = pure (g x)) → l.mapM f = pure (l.map g)
  | [], _ => by simp
  | x :: l, h => by
    rw [List.mapM_cons, h x List.mem_cons_self, list_mapM_of (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp

theorem array_mapM_of {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f : α → m β} {g : α → β}
    {xs : Array α} (h : ∀ x ∈ xs, f x = pure (g x)) : xs.mapM f = pure (xs.map g) := by
  obtain ⟨l⟩ := xs
  rw [Array.mapM_eq_mapM_toList, list_mapM_of (fun x hx => h x (by simpa using hx))]
  simp

theorem list_foldlM_of {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f : β → α → m β}
    {g : β → α → β} {Q : β → Prop} :
    ∀ {l : List α} {b : β}, (∀ x ∈ l, ∀ b, Q b → f b x = pure (g b x) ∧ Q (g b x)) → Q b →
      l.foldlM f b = pure (l.foldl g b)
  | [], _, _, _ => rfl
  | x :: l, b, h, hq => by
    obtain ⟨he, hq'⟩ := h x List.mem_cons_self b hq
    rw [List.foldlM_cons, he, pure_bind,
      list_foldlM_of (fun y hy b' hb' => h y (List.mem_cons_of_mem _ hy) b' hb') hq']
    rfl

/-! ## Frames -/

/-- The frame with `v` defined as `x`: what `Frame.define` makes. -/
def _root_.Fe.Sem.Frame.setVal (fr : Frame) (v : ValueId) (x : Value) : Frame :=
  { fr with
    env := fr.env.setIfInBounds v (some x),
    roots := (fr.roots.zip fr.body.roots).map fun (r, info) =>
      match info.kind with
      | .temporary source | .capabilityRepresentation source => if source == v then none else r
      | _ => r }

/-- The frame at its next statement, with no work. -/
def _root_.Fe.Sem.Frame.succ (fr : Frame) : Frame := { fr with stmt := fr.stmt + 1, work := [] }

/-- The body changes no drop flag. -/
def NoFlags (b : Body) : Prop := ∀ d, b.drops = some d → d.updates = #[]

variable {ρ σ : Type}

theorem define_eq {fr : Frame} {v : ValueId} {x : Value} (h : v < fr.env.size) :
    (fr.define v x : InterpM ρ σ Frame) = pure (fr.setVal v x) := by
  unfold Frame.define Frame.setVal
  simp only [h, ↓reduceDIte, array_set_eq]
  rfl

theorem applyFlags_eq {fr : Frame} (h : NoFlags fr.body) (p : DropPoint) :
    (fr.applyFlags p : InterpM ρ σ Frame) = pure fr := by
  unfold Frame.applyFlags
  cases hd : fr.body.drops with
  | none => rfl
  | some d =>
    simp only [h d hd, Array.foldlM_empty, pure_bind]
    cases fr
    rfl

theorem next_eq {fr : Frame} {blk : Block} {st : Statement} (hf : NoFlags fr.body)
    (hb : fr.body.blocks[fr.block]? = some blk) (hs : blk.statements[fr.stmt]? = some st) :
    (fr.next : InterpM ρ σ Frame) = pure fr.succ := by
  unfold Frame.next
  simp only [hb, Option.bind_eq_bind, Option.bind_some, hs, expectSome_some, pure_bind, applyFlags_eq hf]
  rfl

@[simp] theorem setVal_body (fr : Frame) (v : ValueId) (x : Value) : (fr.setVal v x).body = fr.body := rfl
@[simp] theorem setVal_block (fr : Frame) (v : ValueId) (x : Value) : (fr.setVal v x).block = fr.block := rfl
@[simp] theorem setVal_stmt (fr : Frame) (v : ValueId) (x : Value) : (fr.setVal v x).stmt = fr.stmt := rfl
@[simp] theorem setVal_work (fr : Frame) (v : ValueId) (x : Value) : (fr.setVal v x).work = fr.work := rfl
@[simp] theorem setVal_pending (fr : Frame) (v : ValueId) (x : Value) :
    (fr.setVal v x).pending = fr.pending := rfl
@[simp] theorem setVal_borrows (fr : Frame) (v : ValueId) (x : Value) :
    (fr.setVal v x).borrows = fr.borrows := rfl
@[simp] theorem setVal_sessions (fr : Frame) (v : ValueId) (x : Value) :
    (fr.setVal v x).sessions = fr.sessions := rfl
@[simp] theorem setVal_env_size (fr : Frame) (v : ValueId) (x : Value) :
    (fr.setVal v x).env.size = fr.env.size := by simp [Frame.setVal]
@[simp] theorem succ_body (fr : Frame) : fr.succ.body = fr.body := rfl
@[simp] theorem succ_block (fr : Frame) : fr.succ.block = fr.block := rfl
@[simp] theorem succ_stmt (fr : Frame) : fr.succ.stmt = fr.stmt + 1 := rfl
@[simp] theorem succ_work (fr : Frame) : fr.succ.work = [] := rfl
@[simp] theorem succ_env (fr : Frame) : fr.succ.env = fr.env := rfl
@[simp] theorem succ_roots (fr : Frame) : fr.succ.roots = fr.roots := rfl
@[simp] theorem succ_pending (fr : Frame) : fr.succ.pending = fr.pending := rfl
@[simp] theorem succ_borrows (fr : Frame) : fr.succ.borrows = fr.borrows := rfl
@[simp] theorem succ_sessions (fr : Frame) : fr.succ.sessions = fr.sessions := rfl

/-- The value `v` is defined as `x` in the frame that defines it. -/
theorem setVal_env_self {fr : Frame} {v : ValueId} {x : Value} (h : v < fr.env.size) :
    (fr.setVal v x).env[v]? = some (some x) := by
  simp [Frame.setVal, h]

/-- Defining `v` changes no other value. -/
theorem setVal_env_ne {fr : Frame} {v u : ValueId} {x : Value} (h : u ≠ v) :
    (fr.setVal v x).env[u]? = fr.env[u]? := by
  simp [Frame.setVal, Ne.symm h]

/-- A root located after a definition was located, at the same place, before it. -/
theorem setVal_roots {fr : Frame} {v : ValueId} {x : Value} {k : RootId} {ref : Ref}
    (h : (fr.setVal v x).roots[k]? = some (some ref)) : fr.roots[k]? = some (some ref) := by
  simp only [Frame.setVal, Array.getElem?_map] at h
  cases hz : (fr.roots.zip fr.body.roots)[k]? with
  | none => simp [hz] at h
  | some z =>
    obtain ⟨r, info⟩ := z
    have hz' := Array.getElem?_zip_eq_some.mp hz
    rw [hz'.1]
    simp only [hz, Option.map_some, Option.some.injEq] at h
    split at h <;> (try split at h) <;> simp_all

/-- A definition kept by a provider root. -/
theorem setVal_roots_keep {fr : Frame} {v : ValueId} {x : Value} {k : RootId} {ref : Ref} {info : RootInfo}
    {bd : ProviderBinding} (hr : fr.roots[k]? = some (some ref)) (hi : fr.body.roots[k]? = some info)
    (hk : info.kind = .provider bd) : (fr.setVal v x).roots[k]? = some (some ref) := by
  have hz : (fr.roots.zip fr.body.roots)[k]? = some (some ref, info) :=
    Array.getElem?_zip_eq_some.mpr ⟨hr, hi⟩
  simp only [Frame.setVal, Array.getElem?_map, hz, Option.map_some, hk]

/-! ## Steps of one statement -/

/-- What a constant evaluates from, if the compiler evaluated it. -/
def constOf? : SConst → Option ConstValue
  | .value v | .description v | .evidence v => some v
  | .ref _ _ (some v) => some v
  | _ => none

variable (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv)

/-- The statement the frame is at, with no work. -/
structure AtStmt (fr : Frame) (blk : Block) (st : Statement) : Prop where
  flags : NoFlags fr.body
  block : fr.body.blocks[fr.block]? = some blk
  stmt : blk.statements[fr.stmt]? = some st
  work : fr.work = []

theorem step_atStmt {fr : Frame} {blk : Block} {st : Statement} {rest : List Frame} (h : AtStmt fr blk st) :
    (Sem.step P host ⟨fr :: rest⟩ : InterpM Env World (Machine ⊕ Value)) =
      .inl <$> execStatement P host ⟨fr :: rest⟩ fr rest st := by
  simp only [Sem.step, h.block, expectSome_some, pure_bind, h.work, h.stmt]

/-- `define v = forward src`: one step, `v` defined as `src`'s value. -/
theorem stepTo_forward {fr : Frame} {blk : Block} {id v : Nat} {op : Operand} {x : Value} {rest : List Frame}
    {s : InterpState} {w : World} (h : AtStmt fr blk ⟨id, .define v (.forward op)⟩)
    (hx : fr.env[op.value]? = some (some x)) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v x).succ :: rest⟩ s w := by
  unfold StepTo
  rw [step_atStmt P host h]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hx, pure_bind, define_eq hv,
    next_eq (fr := fr.setVal v x) h.flags h.block h.stmt]
  rfl

/-- `define v = const c` of a constant the compiler evaluated to `cv`, whose value is `x`: one step, `v` defined. -/
theorem stepTo_const {fr : Frame} {blk : Block} {id v : Nat} {c : SConst} {cv : ConstValue} {x : Value}
    {rest : List Frame} {s : InterpState} {w : World} (h : AtStmt fr blk ⟨id, .define v (.const c)⟩)
    (hc : constOf? c = some cv) (hx : (constValue P host cv : InterpM Env World Value) = pure x)
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v x).succ :: rest⟩ s w := by
  unfold StepTo
  rw [step_atStmt P host h]
  have he : (evalExpr P host fr (.const c) : InterpM Env World (Value × Frame)) = pure (x, fr) := by
    cases c with
    | value cv' | description cv' | evidence cv' =>
      simp only [constOf?, Option.some.injEq] at hc
      subst hc
      simp only [evalExpr, hx, pure_bind]
    | ref f ty o =>
      cases o with
      | none => simp [constOf?] at hc
      | some cv' =>
        simp only [constOf?, Option.some.injEq] at hc
        subst hc
        simp only [evalExpr, hx, pure_bind]
    | invalid => simp [constOf?] at hc
  simp only [execStatement, statementWork, he, pure_bind, define_eq hv,
    next_eq (fr := fr.setVal v x) h.flags h.block h.stmt]
  rfl

theorem constValue_unit : (constValue P host .unit : InterpM Env World Value) = pure unitValue := rfl

/-- An integer constant of an integer type it fits. -/
theorem constValue_int {ty : TypeId} {n : IntLit} {t : Sem.IntTy} (ht : intTy? P ty = some t) (hf : t.fits n.val = true) :
    (constValue P host (.int ty n) : InterpM Env World Value) = pure (.int n.val) := by
  simp only [constValue, ht, hf, ite_true]

theorem constValue_bool (ty : TypeId) (b : Bool) :
    (constValue P host (.bool ty b) : InterpM Env World Value) = pure (.bool b) := rfl

/-- The work item `define v x`, the statement's last: `v` defined, the frame at the next statement. -/
theorem stepTo_define {fr : Frame} {blk : Block} {st : Statement} {v : ValueId} {x : Value} {rest : List Frame}
    {s : InterpState} {w : World} (hf : NoFlags fr.body) (hb : fr.body.blocks[fr.block]? = some blk)
    (hs : blk.statements[fr.stmt]? = some st) (hw : fr.work = [.define v x]) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v x).succ :: rest⟩ s w := by
  unfold StepTo
  simp only [Sem.step, hb, expectSome_some, pure_bind, hw, stepWork, define_eq hv,
    next_eq (fr := fr.setVal v x) hf hb hs]
  rfl

/-- The work item `finish`, the statement's last: the frame at the next statement. -/
theorem stepTo_finish {fr : Frame} {blk : Block} {st : Statement} {rest : List Frame}
    {s : InterpState} {w : World} (hf : NoFlags fr.body) (hb : fr.body.blocks[fr.block]? = some blk)
    (hs : blk.statements[fr.stmt]? = some st) (hw : fr.work = [.finish]) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  unfold StepTo
  simp only [Sem.step, hb, expectSome_some, pure_bind, hw, stepWork, next_eq hf hb hs]
  rfl

/-- `define v = load (root k) []` of an integer of 256 bits, the root a whole slot `a` of storage: the place, the
    walk, which reads the slot through the host, and the definition of `v` as the integer whose bit pattern the word
    read is. -/
theorem steps_loadRoot {regionLen : Nat} {creations : List (String × ByteArray)} {fr : Frame} {blk : Block}
    {id v k : Nat} {pty : TypeId} {mode : ReadMode} {info : RootInfo} {tinfo : TypeInfo} {sg : Bool} {a : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id, .define v (.load ⟨.root k, #[], pty⟩ mode)⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some (.host .storage a none)))
    (hpin : pinnedSpace P info.ty .storage = .storage) (ht : P.types[pty]? = some tinfo)
    (hint : tinfo.kind = .int 256 sg) (hv : v < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int ((Sem.IntTy.mk 256 sg).ofPattern
        ((slotWord I w.accounts (UInt256.ofNat a)).toNat % 2 ^ 256)))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.host .storage a none) info.ty [] (.load v pty)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.define v (.int ((Sem.IntTy.mk 256 sg).ofPattern
        ((slotWord I w.accounts (UInt256.ofNat a)).toNat % 2 ^ 256)))] } :: rest⟩) (s₁ := s) (w₁ := w) ?_
      (.single ?_))
  · unfold StepTo
    rw [step_atStmt P _ h]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr, pinRef, hpin]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, loadRef]
    rw [loadState]
    simp only [typeInfo, ht, expectSome_some, pure_bind, hint, stateRead, specHost_sload]
    rfl
  · exact stepTo_define P _ I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- The world after the current contract stores `val` at `slot`. -/
def stored (I : ExecutionEnv) (w : World) (slot val : Nat) : World :=
  { w with accounts := storeWord I.codeOwner w.accounts (UInt256.ofNat slot) (UInt256.ofNat val) }

/-- `store (root k) [] ← src` of an integer of 256 bits, the root a whole slot `a` of storage: the place, the walk,
    which writes the integer's bit pattern to the slot through the host, and the finish; under a static call the walk
    ends the run with `static`. -/
theorem steps_storeRoot {regionLen : Nat} {creations : List (String × ByteArray)} {fr : Frame} {blk : Block}
    {id k : Nat} {pty : TypeId} {op : Operand} {info : RootInfo} {tinfo : TypeInfo} {sg : Bool} {a : Nat} {n : Int}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id, .store ⟨.root k, #[], pty⟩ op⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some (.host .storage a none)))
    (hpin : pinnedSpace P info.ty .storage = .storage) (ht : P.types[pty]? = some tinfo)
    (hint : tinfo.kind = .int 256 sg) (hx : fr.env[op.value]? = some (some (.int n))) :
    (I.perm = true → Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s
        (stored I w a ((Sem.IntTy.mk 256 sg).pattern n))) ∧
      (I.perm = false → ∃ m, Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s w ∧
        StepExits P (specHost regionLen creations) I m s w .static) := by
  have h₁ : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.host .storage a none) info.ty [] (.store pty (.int n))] } :: rest⟩ s w := by
    unfold StepTo
    rw [step_atStmt P _ h]
    simp only [execStatement, statementWork, Frame.value, hx, placeBase, hk, expectSome_some, pure_bind, hr,
      pinRef, hpin]
    rfl
  refine ⟨fun hp => .step h₁ (.step (m₁ := ⟨{ fr with work := [.finish] } :: rest⟩) (s₁ := s)
    (w₁ := stored I w a ((Sem.IntTy.mk 256 sg).pattern n)) ?_ (.single ?_)), fun hp => ⟨_, .single h₁, ?_⟩⟩
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, storeRef]
    rw [storeState]
    simp only [typeInfo, ht, expectSome_some, pure_bind, hint, stateWrite, specHost_sstore, Fe.EVM.sstore]
    simp [hp, stored]
    rfl
  · exact stepTo_finish P _ I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl
  · unfold StepExits
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, storeRef]
    rw [storeState]
    simp only [typeInfo, ht, expectSome_some, pure_bind, hint, stateWrite, specHost_sstore, Fe.EVM.sstore]
    simp [hp]

/-- A frame past its block's statements, whose terminator returns, is at that `return`. -/
theorem atReturn_of {fr : Frame} {blk : Block} {ret : Option Operand} {v : Value} (hf : NoFlags fr.body)
    (hb : fr.body.blocks[fr.block]? = some blk) (hs : blk.statements[fr.stmt]? = none)
    (ht : blk.terminator = .return ret) (hw : fr.work = []) (hss : fr.sessions = #[]) (hbr : fr.borrows = #[])
    (hv : RetVal fr ret v) :
    AtReturn fr v :=
  ⟨hw, hss, hbr, fun s => by rw [applyFlags_eq hf]; rfl, blk, ret, hb, hs, ht, hv⟩

end Fe.Link2
