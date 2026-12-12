import Fe.Sonatina.Link2.FoldSound

/-!
# The spec's steps of the slot statements (tip T4c, the slot templates)

The steps of the statements the slot templates take (`Link2/Slots.lean`), each on a root located at a whole cell
(`Ref.cell id []`): `store (root k) [] ← src` writes the cell, `define v = load (root k) []` reads it,
`define v = makeView (root k) []` defines `v` as the reference to it; and C6's loads through a view `c`, a reference
to the part `p` of a cell: `define v = load (capabilityTarget c) []` reads that part, `define v = load
(capabilityTarget c) [.field k]` its field `k`.  Each takes three steps: the place, the walk, and the definition or the
finish.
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

/-- The part of a value along a path: along its first steps, then the rest. -/
theorem _root_.Fe.Sem.Value.get_append (x : Value) (p q : List CellStep) :
    x.get (p ++ q) = (x.get p).bind (·.get q) := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    cases x <;> cases s <;> simp only [List.cons_append, Value.get]
    all_goals first
      | rfl
      | (split <;> simp_all <;> rfl)
      | (split <;> (try split) <;> simp_all <;> rfl)

/-- Reading the part `path` of a cell that holds `x`, where `x` has the part `y`. -/
theorem readCell_run {ρ σ : Type} {s : InterpState} {id : Nat} {path : List CellStep} {x y : Value}
    (h : s.cells[id]? = some (some x)) (hg : x.get path = .ok y) :
    (readCell id path : InterpM ρ σ Value).run s = pure (y, s) := by
  simp only [readCell, getThe, MonadStateOf.get, StateT.run_bind, stateT_get_run, pure_bind, h, hg]
  rfl

/-- The type of field `k` of the product type `T`. -/
theorem stepTy_field {ρ σ : Type} {P : Program} {T part : TypeId} {info : TypeInfo} {k : Nat}
    (h : P.types[T]? = some info) (hf : (fieldTys info).bind (·[k]?) = some part) :
    (stepTy P T (.field k) : InterpM ρ σ TypeId) = pure part := by
  rw [stepTy, Fold.typeInfo_eq h, pure_bind]
  rcases info with ⟨name, kind⟩
  cases kind
  case struct fields =>
    simp only [fieldTys, Option.bind_some, Array.getElem?_map, Option.map_eq_some_iff] at hf
    obtain ⟨a, ha, rfl⟩ := hf
    simp [ha, expectSome_some]
  all_goals simp_all [fieldTys, expectSome_some]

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
      StateT.run_map, StateT.run_bind, readCell_run (path := []) (y := x) hc rfl, StateT.run_pure]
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

/-- `define v = load (capabilityTarget c) []`, `c` a reference to the part `p` of the cell `cid`, of a capability type
    of target `T`, the cell holding `x`, whose part `p` is `y`: the place, the walk, which reads the part, and the
    definition of `v` as `y`. -/
theorem steps_loadView0 {fr : Frame} {blk : Block} {id' v c cid : Nat} {p : List CellStep} {pty : TypeId}
    {mode : ReadMode} {cinfo : ValueInfo} {tinfo : TypeInfo} {kind : CapabilityKind} {T : TypeId} {x y : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.load ⟨.capabilityTarget c, #[], pty⟩ mode)⟩)
    (hc : fr.env[c]? = some (some (.ref (.cell cid p)))) (hty : fr.body.values[c]? = some cinfo)
    (hti : P.types[cinfo.ty]? = some tinfo) (hk : tinfo.kind = .capability kind T)
    (hx : s.cells[cid]? = some (some x)) (hg : x.get p = .ok y) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v y).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.cell cid p) T [] (.load v pty)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.define v y] } :: rest⟩) (s₁ := s) (w₁ := w) ?_
      (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, Frame.value, hc, Frame.valueTy, hty, expectSome_some,
      map_pure, pure_bind, selectAccess, Fold.typeInfo_eq hti, hk, pinRef]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, loadRef,
      StateT.run_map, StateT.run_bind, readCell_run hx hg, StateT.run_pure]
    rfl
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- `define v = load (capabilityTarget c) [.field k]`, `c` as for `steps_loadView0`, `T` a product type with a field
    `k`, the cell's part `p ++ [.field k]` being `y`: the place, the walk, which steps to the field and reads it, and
    the definition of `v` as `y`. -/
theorem steps_loadView1 {fr : Frame} {blk : Block} {id' v c cid k : Nat} {p : List CellStep} {pty : TypeId}
    {mode : ReadMode} {cinfo : ValueInfo} {tinfo Tinfo : TypeInfo} {kind : CapabilityKind} {T part : TypeId}
    {x y : Value} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.load ⟨.capabilityTarget c, #[.field k], pty⟩ mode)⟩)
    (hc : fr.env[c]? = some (some (.ref (.cell cid p)))) (hty : fr.body.values[c]? = some cinfo)
    (hti : P.types[cinfo.ty]? = some tinfo) (hk : tinfo.kind = .capability kind T)
    (hT : P.types[T]? = some Tinfo) (hf : (fieldTys Tinfo).bind (·[k]?) = some part)
    (hx : s.cells[cid]? = some (some x)) (hg : x.get (p ++ [.field k]) = .ok y) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v y).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.cell cid p) T [.field k] (.load v pty)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.define v y] } :: rest⟩) (s₁ := s) (w₁ := w) ?_
      (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, Frame.value, hc, Frame.valueTy, hty, expectSome_some,
      map_pure, pure_bind, selectAccess, Fold.typeInfo_eq hti, hk, pinRef]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep, stepTy_field hT hf,
      Fold.typeInfo_eq hT, pinRef, afterPlace, loadRef, StateT.run_map, StateT.run_bind, readCell_run hx hg,
      StateT.run_pure]
    rfl
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- `end access` with no session and no lane copy held: one step, to the next statement. -/
theorem stepTo_end {fr : Frame} {blk : Block} {id acc : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id, .end acc⟩) (hs : fr.sessions = #[]) (hb : fr.borrows = #[]) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  unfold StepTo
  rw [step_atStmt P host h]
  simp only [execStatement, statementWork, hs, hb, Array.find?_empty, next_eq h.flags h.block h.stmt, pure_bind]
  rfl

/-- `define v = borrow (root k) []` of a storage root `k` at slot `ad` in no lane: the place, the walk, and the
    definition of `v` as the reference to the slot. -/
theorem steps_provBorrow0 {fr : Frame} {blk : Block} {id' v k ad : Nat} {pty : TypeId} {kind : BorrowKind}
    {prov : Option AddressSpace} {info : RootInfo} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.borrow ⟨.root k, #[], pty⟩ kind prov)⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some (.host .storage ad none)))
    (hpin : pinnedSpace P info.ty .storage = .storage) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.host .storage ad none))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.host .storage ad none) info.ty [] (.borrow v pty (kind == .mut))] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.define v (.ref (.host .storage ad none))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr, pinRef, hpin]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, packedLane?,
      wholeRef, Bool.and_false, Bool.false_eq_true, ite_false]
    rfl
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- `define v = borrow (root k) [.field i]` of a storage root `k` at slot `ad` in no lane, field `i` at slot offset
    `p.slot` in no partial lane and pinned to no other space: the place, the walk, and the definition of `v` as the
    whole-slot reference at `(ad + p.slot) % wordMod`. -/
theorem steps_provBorrow1 {fr : Frame} {blk : Block} {id' v k ad i : Nat} {pty part : TypeId} {kind : BorrowKind}
    {prov : Option AddressSpace} {info : RootInfo} {tinfo : TypeInfo} {p : Placement} {rest : List Frame}
    {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.borrow ⟨.root k, #[.field i], pty⟩ kind prov)⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some (.host .storage ad none)))
    (hpin : pinnedSpace P info.ty .storage = .storage) (hT : P.types[info.ty]? = some tinfo)
    (hf : (fieldTys tinfo).bind (·[i]?) = some part) (hnt : newtype? tinfo = none)
    (hpl : (tinfo.storage.bind (·.fields)).bind (·[i]?) = some p)
    (hlane : (placementLane p).all (!·.partial) = true) (hpp : pinnedSpace P part .storage = .storage)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.ref (.host .storage ((ad + p.slot) % wordMod) none))).succ :: rest⟩ s w := by
  obtain ⟨pls, hpls, hpi⟩ := Option.bind_eq_some_iff.mp hpl
  refine .step (m₁ := ⟨{ fr with work := [.walk (.host .storage ad none) info.ty [.field i]
      (.borrow v pty (kind == .mut))] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work :=
      [.define v (.ref (.host .storage ((ad + p.slot) % wordMod) none))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr, pinRef, hpin]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep, stepTy_field hT hf,
      Fold.typeInfo_eq hT, hnt, hpls, hpi, pinRef, hpp, afterPlace]
    cases hl : placementLane p with
    | none => simp [packedLane?, wholeRef]
    | some l =>
      rw [hl] at hlane
      simp only [Option.all_some, Bool.not_eq_true'] at hlane
      simp [packedLane?, wholeRef, hlane]
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- `define v = makeView (capabilityTarget c) []`, `c` a reference `r` at no entry lane, of a capability type of target
    `T`: the place, the walk, and the definition of `v` as `.ref (wholeRef (pinRef P T r))`. -/
theorem steps_capView0 {fr : Frame} {blk : Block} {id' v c : Nat} {pty : TypeId} {acc : ViewAccess}
    {cinfo : ValueInfo} {tinfo : TypeInfo} {kind : CapabilityKind} {T : TypeId} {r : Ref}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.makeView ⟨.capabilityTarget c, #[], pty⟩ acc)⟩)
    (hc : fr.env[c]? = some (some (.ref r))) (hty : fr.body.values[c]? = some cinfo)
    (hti : P.types[cinfo.ty]? = some tinfo) (hk : tinfo.kind = .capability kind T)
    (hlane : ∀ sp slot off get set ty p, r ≠ .entryLane sp slot off get set ty p) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (wholeRef (pinRef P T r)))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (pinRef P T r) T [] (.borrow v pty false)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.define v (.ref (wholeRef (pinRef P T r)))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, Frame.value, hc, Frame.valueTy, hty, expectSome_some,
      map_pure, pure_bind, selectAccess, Fold.typeInfo_eq hti, hk]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace]
    cases r with
    | cell id path => simp [pinRef]
    | host sp addr lane => simp [pinRef]
    | entryLane sp slot off get set ty p => exact False.elim (hlane sp slot off get set ty p rfl)
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

end Fe.Link2
