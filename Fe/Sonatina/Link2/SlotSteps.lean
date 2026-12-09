import Fe.Sonatina.Link2.SpecSteps

/-!
# The spec's steps of the slot statements (tip T4c, the slot templates)

The steps of the statements the slot templates take (`Link2/Slots.lean`), each on a root located at a whole cell
(`Ref.cell id []`): `store (root k) [] ← src` writes the cell, `define v = load (root k) []` reads it,
`define v = makeView (root k) []` defines `v` as the reference to it.  Each takes three steps: the place, the walk, and
the definition or the finish.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem

/-- The cells `s` with cell `id` holding `x`. -/
def _root_.Fe.Sem.InterpState.setCell (s : InterpState) (id : Nat) (x : Value) : InterpState :=
  { s with cells := s.cells.setIfInBounds id (some x) }

theorem setCell_size (s : InterpState) (id : Nat) (x : Value) : (s.setCell id x).cells.size = s.cells.size := by
  simp [InterpState.setCell]

theorem setCell_self {s : InterpState} {id : Nat} {x : Value} (h : id < s.cells.size) :
    (s.setCell id x).cells[id]? = some (some x) := by
  simp [InterpState.setCell, h]

theorem setCell_ne {s : InterpState} {id j : Nat} {x : Value} (h : j ≠ id) :
    (s.setCell id x).cells[j]? = s.cells[j]? := by
  simp [InterpState.setCell, Ne.symm h]

theorem stateT_get_run {σ : Type} {m : Type → Type} [Monad m] (s : σ) :
    (StateT.get : StateT σ m σ).run s = pure (s, s) := rfl

/-- Reading a whole cell that holds `x`. -/
theorem readCell_run {ρ σ : Type} {s : InterpState} {id : Nat} {x : Value} (h : s.cells[id]? = some (some x)) :
    (readCell id [] : InterpM ρ σ Value).run s = pure (x, s) := by
  simp only [readCell, getThe, MonadStateOf.get, StateT.run_bind, stateT_get_run, pure_bind, h, Value.get]
  rfl

/-- Writing a whole cell that exists: the cells with it holding `x`. -/
theorem writeCell_run {ρ σ : Type} {s : InterpState} {id : Nat} {x : Value} (h : id < s.cells.size) :
    (writeCell id [] x : InterpM ρ σ Unit).run s = pure ((), s.setCell id x) := by
  unfold writeCell
  cases hc : s.cells[id] with
  | none => simp [getThe, MonadStateOf.get, StateT.run_bind, stateT_get_run, h, hc, InterpState.setCell,
      Array.setIfInBounds]
  | some v => simp [getThe, MonadStateOf.get, StateT.run_bind, stateT_get_run, h, hc, InterpState.setCell,
      Array.setIfInBounds, Value.set]

variable (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv)

/-- `store (root k) [] ← src`, the root at the whole cell `id`: the place, the walk, which writes the cell, and the
    finish. -/
theorem steps_storeCell {fr : Frame} {blk : Block} {id' k cid : Nat} {pty : TypeId} {op : Operand}
    {info : RootInfo} {x : Value} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .store ⟨.root k, #[], pty⟩ op⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some (.cell cid [])))
    (hx : fr.env[op.value]? = some (some x)) (hc : cid < s.cells.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ (s.setCell cid x) w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.cell cid []) info.ty [] (.store pty x)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.finish] } :: rest⟩) (s₁ := s.setCell cid x)
      (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, Frame.value, hx, placeBase, hk, expectSome_some, pure_bind, hr,
      pinRef]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, storeRef,
      StateT.run_map, StateT.run_bind, writeCell_run hc, StateT.run_pure]
    rfl
  · exact stepTo_finish P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl

/-- `define v = load (root k) []`, the root at the whole cell `id`, which holds `x`: the place, the walk, which reads
    the cell, and the definition of `v` as `x`. -/
theorem steps_loadCell {fr : Frame} {blk : Block} {id' v k cid : Nat} {pty : TypeId} {mode : ReadMode}
    {info : RootInfo} {x : Value} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.load ⟨.root k, #[], pty⟩ mode)⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some (.cell cid [])))
    (hc : s.cells[cid]? = some (some x)) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v x).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.cell cid []) info.ty [] (.load v pty)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.define v x] } :: rest⟩) (s₁ := s) (w₁ := w) ?_
      (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr, pinRef]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, loadRef,
      StateT.run_map, StateT.run_bind, readCell_run hc, StateT.run_pure]
    rfl
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- `define v = makeView (root k) []`, the root at the whole cell `id`: the place, the walk, and the definition of `v`
    as the reference to the cell. -/
theorem steps_viewCell {fr : Frame} {blk : Block} {id' v k cid : Nat} {pty : TypeId} {acc : ViewAccess}
    {info : RootInfo} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.makeView ⟨.root k, #[], pty⟩ acc)⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some (.cell cid [])))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell cid []))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.cell cid []) info.ty [] (.borrow v pty false)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.define v (.ref (.cell cid []))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr, pinRef]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, wholeRef,
      packedLane?]
    rfl
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

end Fe.Link2
