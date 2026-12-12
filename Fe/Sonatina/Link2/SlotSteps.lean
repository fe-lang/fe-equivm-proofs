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

/-- The element type of array type `T` at `.index idx`. -/
theorem stepTy_index {ρ σ : Type} {P : Program} {T elem : TypeId} {len : Nat} {info : TypeInfo} {idx : Index}
    (h : P.types[T]? = some info) (hk : info.kind = .array elem len) :
    (stepTy P T (.index idx) : InterpM ρ σ TypeId) = pure elem := by
  rw [stepTy, Fold.typeInfo_eq h, pure_bind]
  simp [hk]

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


/-- `define v = load (root k) [.field i]`, the root at the whole cell `cid`, which holds `x` whose field `i` is `y`:
    the place, the walk, which steps to the field and reads it, and the definition of `v` as `y`. -/
theorem steps_loadCell1 {fr : Frame} {blk : Block} {id' v k cid i : Nat} {pty part : TypeId} {mode : ReadMode}
    {info : RootInfo} {Tinfo : TypeInfo} {x y : Value} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.load ⟨.root k, #[.field i], pty⟩ mode)⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some (.cell cid [])))
    (hT : P.types[info.ty]? = some Tinfo) (hf : (fieldTys Tinfo).bind (·[i]?) = some part)
    (hc : s.cells[cid]? = some (some x)) (hg : x.get [.field i] = .ok y) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v y).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.cell cid []) info.ty [.field i] (.load v pty)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.define v y] } :: rest⟩) (s₁ := s) (w₁ := w) ?_
      (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr, pinRef]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep, stepTy_field hT hf,
      Fold.typeInfo_eq hT, pinRef, afterPlace, loadRef, StateT.run_map, StateT.run_bind, List.nil_append,
      readCell_run (path := [.field i]) hc hg, StateT.run_pure]
    rfl
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- `define v = borrow (capabilityTarget c) []`, `c` a reference `r` at no entry lane and pinned to no partial lane,
    of a capability type of target `T`: the place, the walk, and the definition of `v`. -/
theorem steps_capBorrow0 {fr : Frame} {blk : Block} {id' v c : Nat} {pty : TypeId} {kind : BorrowKind}
    {prov : Option AddressSpace} {cinfo : ValueInfo} {tinfo : TypeInfo} {ckind : CapabilityKind} {T : TypeId} {r : Ref}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.borrow ⟨.capabilityTarget c, #[], pty⟩ kind prov)⟩)
    (hc : fr.env[c]? = some (some (.ref r))) (hty : fr.body.values[c]? = some cinfo)
    (hti : P.types[cinfo.ty]? = some tinfo) (hk : tinfo.kind = .capability ckind T)
    (hlane : ∀ sp slot off get set ty p, r ≠ .entryLane sp slot off get set ty p)
    (hpack : kind = .mut → packedLane? (pinRef P T r) = false) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (wholeRef (pinRef P T r)))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (pinRef P T r) T [] (.borrow v pty (kind == .mut))] } :: rest⟩)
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
    | cell id path => simp [pinRef, packedLane?, wholeRef]
    | host sp addr lane =>
      cases kind with
      | «ref» =>
        have hbeq : (BorrowKind.ref == BorrowKind.mut) = false := rfl
        simp only [pinRef, hbeq, Bool.false_and, Bool.false_eq_true, ite_false]
        rfl
      | «mut» =>
        have hp := hpack rfl
        have hbeq : (BorrowKind.mut == BorrowKind.mut) = true := rfl
        simp only [pinRef] at hp ⊢
        simp only [hbeq, hp, Bool.true_and, Bool.false_eq_true, ite_false]
        rfl
    | entryLane sp slot off get set ty p => exact False.elim (hlane sp slot off get set ty p rfl)
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- A contract state address space (storage or transient). -/
def stateSpace : AddressSpace → Bool
  | .storage | .transient => true
  | _ => false

theorem stateSpace_pinned (ty : TypeId) {sp : AddressSpace} (h : stateSpace sp = true) :
    stateSpace (pinnedSpace P ty sp) = true := by
  cases sp <;> simp only [stateSpace, Bool.false_eq_true] at h
  all_goals
    unfold pinnedSpace
    cases P.types[ty]? with
    | none => simp [stateSpace]
    | some info =>
      rcases info with ⟨_, _, _, _, pin, _, _, _, _⟩
      cases pin with
      | none => simp [stateSpace]
      | some p => cases p <;> simp [stateSpace]

/-- Walk a field path from `ty` in state space `sp` (`.storage` or `.transient`) where every step is a field of a
    non-newtype product with no lane, returning the leaf space, leaf type, and cumulative slot offset. -/
def walkStateOff? (P : Program) : AddressSpace → TypeId → List Step → Option (AddressSpace × TypeId × Nat)
  | sp, ty, [] => if stateSpace sp then some (sp, ty, 0) else none
  | sp, ty, .field i :: rest =>
    if stateSpace sp then
      match P.types[ty]? with
      | some info =>
        if (newtype? info).isNone then
          match (fieldTys info).bind (·[i]?), (info.storage.bind (·.fields)).bind (·[i]?) with
          | some part, some p =>
            if (placementLane p).isNone then
              (walkStateOff? P (pinnedSpace P part sp) part rest).map fun (sp', leaf, off) =>
                (sp', leaf, p.slot + off)
            else none
          | _, _ => none
        else none
      | none => none
    else none
  | _, _, _ :: _ => none

/-- Walk a field path from `ty` in state space `sp` (`.storage` or `.transient`) where every step is a field of a
    non-newtype product at slot offset `0` with no lane, returning the leaf space and type. -/
def walkState0? (P : Program) : AddressSpace → TypeId → List Step → Option (AddressSpace × TypeId)
  | sp, ty, [] => if stateSpace sp then some (sp, ty) else none
  | sp, ty, .field i :: rest =>
    if stateSpace sp then
      match P.types[ty]? with
      | some info =>
        if (newtype? info).isNone then
          match (fieldTys info).bind (·[i]?), (info.storage.bind (·.fields)).bind (·[i]?) with
          | some part, some p =>
            if p.slot == 0 ∧ (placementLane p).isNone then
              walkState0? P (pinnedSpace P part sp) part rest
            else none
          | _, _ => none
        else none
      | none => none
    else none
  | _, _, _ :: _ => none

theorem walkStateOff?_space {P : Program} {sp sp' : AddressSpace} {ty leaf : TypeId} {path : List Step} {off : Nat}
    (h : walkStateOff? P sp ty path = some (sp', leaf, off)) :
    stateSpace sp = true ∧ stateSpace sp' = true := by
  induction path generalizing sp ty off with
  | nil =>
    unfold walkStateOff? at h
    split at h
    · next hs => cases h; exact ⟨hs, hs⟩
    · cases h
  | cons step rest ih =>
    cases step with
    | field i =>
      unfold walkStateOff? at h
      split at h
      · next hs =>
        cases hi : P.types[ty]? <;> simp only [hi] at h
        · cases h
        · next info =>
          split at h
          · split at h
            · split at h
              · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
                obtain ⟨⟨sp₂, l₂, o₂⟩, hw, rfl, rfl, -⟩ := h
                exact ⟨hs, (ih hw).2⟩
              · cases h
            · cases h
          · cases h
      · cases h
    | _ => simp [walkStateOff?] at h

theorem walkState0?_to_off {P : Program} {sp sp' : AddressSpace} {ty leaf : TypeId} {path : List Step}
    (h : walkState0? P sp ty path = some (sp', leaf)) :
    walkStateOff? P sp ty path = some (sp', leaf, 0) := by
  induction path generalizing sp ty with
  | nil =>
    unfold walkState0? at h
    unfold walkStateOff?
    split at h <;> simp_all
  | cons step rest ih =>
    cases step with
    | field i =>
      unfold walkState0? at h
      unfold walkStateOff?
      split at h
      · next hs =>
        simp only [hs, ↓reduceIte]
        cases hi : P.types[ty]? <;> simp only [hi] at h ⊢
        · cases h
        · next info =>
          cases hnt : (newtype? info).isNone <;> simp only [hnt] at h ⊢
          · cases h
          · cases hft : (fieldTys info).bind (·[i]?) <;> simp only [hft] at h ⊢
            · cases h
            · cases hpl : (info.storage.bind (·.fields)).bind (·[i]?) <;> simp only [hpl] at h ⊢
              · cases h
              · split at h
                · simp_all
                · cases h
      · cases h
    | _ => simp [walkState0?] at h

theorem walkState0?_space {P : Program} {sp sp' : AddressSpace} {ty leaf : TypeId} {path : List Step}
    (h : walkState0? P sp ty path = some (sp', leaf)) :
    stateSpace sp = true ∧ stateSpace sp' = true :=
  walkStateOff?_space (walkState0?_to_off h)

/-- Walk a path in state space `sp` (`.storage` or `.transient`) from `ty` where zero-offset non-newtype field
    steps surround a single `.index idx` step of single-slot element stride (`slots = 1`), returning the leaf space,
    leaf type, and index. -/
def walkStateArr? (P : Program) : AddressSpace → TypeId → List Step → Option (AddressSpace × TypeId × Index)
  | sp, ty, .index idx :: rest =>
    if stateSpace sp then
      match P.types[ty]? with
      | some info =>
        match info.kind with
        | .array elem _ =>
          match (P.types[elem]?.bind (·.storage)).map (·.slots) with
          | some 1 =>
            match walkState0? P (pinnedSpace P elem sp) elem rest with
            | some (sp', leaf) => some (sp', leaf, idx)
            | none => none
          | _ => none
        | _ => none
      | none => none
    else none
  | sp, ty, .field i :: rest =>
    if stateSpace sp then
      match P.types[ty]? with
      | some info =>
        if (newtype? info).isNone then
          match (fieldTys info).bind (·[i]?), (info.storage.bind (·.fields)).bind (·[i]?) with
          | some part, some p =>
            if p.slot == 0 ∧ (placementLane p).isNone then
              walkStateArr? P (pinnedSpace P part sp) part rest
            else none
          | _, _ => none
        else none
      | none => none
    else none
  | _, _, _ => none

theorem walkStateArr?_space {P : Program} {sp sp' : AddressSpace} {ty leaf : TypeId} {path : List Step} {idx : Index}
    (h : walkStateArr? P sp ty path = some (sp', leaf, idx)) :
    stateSpace sp = true ∧ stateSpace sp' = true := by
  induction path generalizing sp ty with
  | nil => simp [walkStateArr?] at h
  | cons step rest ih =>
    cases step with
    | index idx' =>
      unfold walkStateArr? at h
      split at h
      · next hs =>
        cases hi : P.types[ty]? <;> simp only [hi] at h
        · cases h
        · next info =>
          cases hk : info.kind with
          | array elem len =>
            simp only [hk] at h
            cases hs1 : (P.types[elem]?.bind (·.storage)).map (·.slots) <;> simp only [hs1] at h
            · cases h
            · next slots =>
              cases slots with
              | zero => cases h
              | succ s' =>
                cases s' with
                | zero =>
                  cases hw : walkState0? P (pinnedSpace P elem sp) elem rest <;> simp only [hw] at h
                  · cases h
                  · cases h; exact ⟨hs, (walkState0?_space hw).2⟩
                | succ _ => cases h
          | _ => simp [hk] at h
      · cases h
    | field i =>
      unfold walkStateArr? at h
      split at h
      · next hs =>
        cases hi : P.types[ty]? <;> simp only [hi] at h
        · cases h
        · next info =>
          split at h
          · split at h
            · split at h
              · exact ⟨hs, (ih h).2⟩
              · cases h
            · cases h
          · cases h
      · cases h
    | _ => simp [walkStateArr?] at h

theorem walkStateArr?_nonempty {P : Program} {sp sp' : AddressSpace} {ty leaf : TypeId} {path : List Step}
    {idx : Index} (h : walkStateArr? P sp ty path = some (sp', leaf, idx)) : path.isEmpty = false := by
  cases path with
  | nil => simp [walkStateArr?] at h
  | cons _ _ => rfl

/-- Modulo `wordMod` when `ne` is true (a non-empty path went through `refStep`). -/
def modIf (ne : Bool) (n : Nat) : Nat := if ne then n % wordMod else n

theorem uInt256_ofNat_modIf (ne : Bool) (n : Nat) :
    UInt256.ofNat (modIf ne n) = UInt256.ofNat n := by
  cases ne
  · rfl
  · unfold modIf wordMod UInt256.ofNat
    simp [Fin.ofNat, UInt256.size]

theorem walkPlain_stateOff {ρ σ : Type} {fr : Frame} {sp sp' : AddressSpace} {addr : Nat} {ty leaf : TypeId}
    {path : List Step} {off : Nat} (h : walkStateOff? P sp ty path = some (sp', leaf, off)) :
    (walkPlain P fr (.host sp addr none) ty path : InterpM ρ σ _) =
      pure (.host sp' (modIf (!path.isEmpty) (addr + off)) none, leaf, []) := by
  induction path generalizing sp addr ty off with
  | nil =>
    unfold walkStateOff? at h
    split at h
    · cases h; simp [walkPlain, modIf]
    · cases h
  | cons step rest ih =>
    cases step with
    | field i =>
      unfold walkStateOff? at h
      split at h
      · next hs =>
        cases hi : P.types[ty]? <;> simp only [hi] at h
        · cases h
        · next info =>
          split at h
          · next hnt =>
            simp only [Option.isNone_iff_eq_none] at hnt
            split at h
            · next part p hf hp =>
              split at h
              · next hlane =>
                simp only [Option.isNone_iff_eq_none] at hlane
                simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
                obtain ⟨⟨sp₂, l₂, o₂⟩, hw, rfl, rfl, rfl⟩ := h
                obtain ⟨pls, hpls, hpi⟩ := Option.bind_eq_some_iff.mp hp
                have hsp : sp = .storage ∨ sp = .transient := by cases sp <;> simp [stateSpace] at hs ⊢
                have hstep : (refStep P fr (.host sp addr none) ty (.field i) : InterpM ρ σ _) =
                    pure (.host (pinnedSpace P part sp) ((addr + p.slot) % wordMod) none, part) := by
                  rcases hsp with rfl | rfl <;>
                    simp [refStep, stepTy_field hi hf, Fold.typeInfo_eq hi, hnt, hpls, hpi, hlane, pinRef]
                simp only [walkPlain, hstep, pure_bind, ih hw, List.isEmpty_cons, Bool.not_false, modIf, ite_true]
                cases rest with
                | nil =>
                  unfold walkStateOff? at hw
                  split at hw
                  · cases hw; simp
                  · cases hw
                | cons _ _ =>
                  simp only [List.isEmpty_cons, Bool.not_false, ite_true, wordMod]
                  rw [Nat.mod_add_mod, Nat.add_assoc]
              · cases h
            · cases h
          · cases h
      · cases h
    | _ => simp [walkStateOff?] at h

theorem walkPlain_state0 {ρ σ : Type} {fr : Frame} {sp sp' : AddressSpace} {addr : Nat} {ty leaf : TypeId}
    {path : List Step} (h : walkState0? P sp ty path = some (sp', leaf)) :
    (walkPlain P fr (.host sp addr none) ty path : InterpM ρ σ _) =
      pure (.host sp' (modIf (!path.isEmpty) addr) none, leaf, []) := by
  simpa using walkPlain_stateOff P (walkState0?_to_off h)

theorem walkPlain_stateArr {ρ σ : Type} {fr : Frame} {sp sp' : AddressSpace} {addr n : Nat} {ty leaf : TypeId}
    {path : List Step} {idx : Index} (h : walkStateArr? P sp ty path = some (sp', leaf, idx))
    (hn : (indexNat fr idx : InterpM ρ σ Nat) = pure n) :
    (walkPlain P fr (.host sp addr none) ty path : InterpM ρ σ _) =
      pure (.host sp' ((addr + n) % wordMod) none, leaf, []) := by
  induction path generalizing sp addr ty with
  | nil => simp [walkStateArr?] at h
  | cons step rest ih =>
    cases step with
    | index idx' =>
      unfold walkStateArr? at h
      split at h
      · next hs =>
        have hsp : sp = .storage ∨ sp = .transient := by cases sp <;> simp [stateSpace] at hs ⊢
        cases hi : P.types[ty]? <;> simp only [hi] at h
        · cases h
        · next info =>
          cases hk : info.kind with
          | array elem len =>
            simp only [hk] at h
            cases hs1 : (P.types[elem]?.bind (·.storage)).map (·.slots) <;> simp only [hs1] at h
            · cases h
            · next slots =>
              cases slots with
              | zero => cases h
              | succ s' =>
                cases s' with
                | zero =>
                  cases hw : walkState0? P (pinnedSpace P elem sp) elem rest <;> simp only [hw] at h
                  · cases h
                  · cases h
                    obtain ⟨st, hst, hsl⟩ := Option.map_eq_some_iff.mp hs1
                    obtain ⟨einfo, heinfo, hest⟩ := Option.bind_eq_some_iff.mp hst
                    have hstep : (refStep P fr (.host sp addr none) ty (.index idx) : InterpM ρ σ (Ref × TypeId)) =
                        pure (.host (pinnedSpace P elem sp) ((addr + n) % wordMod) none, elem) := by
                      rcases hsp with rfl | rfl
                      all_goals
                        simp [refStep, stepTy_index hi hk, Fold.typeInfo_eq hi, Fold.typeInfo_eq heinfo, hest,
                          hn, hsl, pinRef]
                    simp only [walkPlain, hstep, pure_bind, walkPlain_state0 P hw]
                    cases rest <;> simp [modIf, wordMod]
                | succ _ => cases h
          | _ => simp [hk] at h
      · cases h
    | field i =>
      unfold walkStateArr? at h
      split at h
      · next hs =>
        have hsp : sp = .storage ∨ sp = .transient := by cases sp <;> simp [stateSpace] at hs ⊢
        cases hi : P.types[ty]? <;> simp only [hi] at h
        · cases h
        · next info =>
          split at h
          · next hnt =>
            simp only [Option.isNone_iff_eq_none] at hnt
            split at h
            · next part p hf hp =>
              split at h
              · next hlane =>
                simp only [Option.isNone_iff_eq_none, beq_iff_eq] at hlane
                obtain ⟨hp0, hln⟩ := hlane
                obtain ⟨pls, hpls, hpi⟩ := Option.bind_eq_some_iff.mp hp
                have hstep : (refStep P fr (.host sp addr none) ty (.field i) : InterpM ρ σ (Ref × TypeId)) =
                    pure (.host (pinnedSpace P part sp) (addr % wordMod) none, part) := by
                  rcases hsp with rfl | rfl
                  all_goals
                    simp [refStep, stepTy_field hi hf, Fold.typeInfo_eq hi, hnt, hpls, hpi, hln, hp0, pinRef]
                simp only [walkPlain, hstep, pure_bind, ih h]
                simp [wordMod, Nat.mod_add_mod]
              · cases h
            · cases h
          · cases h
      · cases h
    | _ => simp [walkStateArr?] at h

private theorem specHost_tload (r : Nat) (c : List (String × ByteArray)) (k : Nat) :
    (specHost r c).tload k = (do return (← Fe.EVM.tload (.ofNat k)).toNat) := rfl

private theorem specHost_tstore (r : Nat) (c : List (String × ByteArray)) (k v : Nat) :
    (specHost r c).tstore k v = Fe.EVM.tstore (.ofNat k) (.ofNat v) := rfl

/-- What a state read of `sp` (`.storage` or `.transient`) at `slot` returns. -/
def stateVal (I : ExecutionEnv) (sp : AddressSpace) (w : World) (slot : Nat) : Nat :=
  if sp == .storage then (slotWord I w.accounts (UInt256.ofNat slot)).toNat
  else ((w.accounts.get? I.codeOwner).option (UInt256.ofNat 0) fun acc =>
    acc.tstorage.getD (UInt256.ofNat slot) (UInt256.ofNat 0)).toNat

/-- The world after a state write to `sp` (`.storage` or `.transient`) at `slot` of `val`. -/
def stateStored (I : ExecutionEnv) (sp : AddressSpace) (w : World) (slot val : Nat) : World :=
  if sp == .storage then stored I w slot val
  else
    let accounts' := (w.accounts.get? I.codeOwner).option w.accounts fun acc =>
      w.accounts.insert I.codeOwner
        (acc.updateTransientStorage (UInt256.ofNat slot) (UInt256.ofNat val))
    { w with accounts := accounts' }

/-- `define v = load place` of a 256-bit integer in `.storage` or `.transient` from any `walkPlain` into `sp'`. -/
theorem steps_stateLoadWalk {regionLen : Nat} {creations : List (String × ByteArray)} {fr : Frame} {blk : Block}
    {id' v : Nat} {place : IR.Place} {mode : ReadMode} {sp sp' : AddressSpace} {addr off : Nat}
    {baseTy leaf : TypeId} {tinfo : TypeInfo} {sg : Bool} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.load place mode)⟩)
    (hbase : (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host sp addr none, baseTy, place.path.toList, fr))
    (hwalk : ∀ fr' : Frame, fr'.env = fr.env →
      (walkPlain P fr' (.host sp addr none) baseTy place.path.toList : InterpM Env World _) =
        pure (.host sp' (modIf (!place.path.toList.isEmpty) (addr + off)) none, leaf, []))
    (hsp : stateSpace sp' = true) (ht : P.types[place.ty]? = some tinfo) (hint : tinfo.kind = .int 256 sg)
    (hv : v < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int ((Sem.IntTy.mk 256 sg).ofPattern (stateVal I sp' w (addr + off) % 2 ^ 256)))).succ :: rest⟩
      s w := by
  have hsp' : sp' = .storage ∨ sp' = .transient := by cases sp' <;> simp [stateSpace] at hsp ⊢
  refine .step (m₁ := ⟨{ fr with work := [.walk (.host sp addr none) baseTy place.path.toList
      (.load v place.ty)] } :: rest⟩) (s₁ := s) (w₁ := w) ?_
    (.step (m₁ := ⟨{ fr with work := [.define v (.int ((Sem.IntTy.mk 256 sg).ofPattern
      (stateVal I sp' w (addr + off) % 2 ^ 256)))] } :: rest⟩) (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P _ h]
    simp only [execStatement, statementWork, hbase, pure_bind]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, hwalk { fr with work := _ } rfl, afterPlace, loadRef]
    rcases hsp' with rfl | rfl
    · rw [loadState]
      simp only [typeInfo, ht, expectSome_some, pure_bind, hint, stateRead, specHost_sload,
        uInt256_ofNat_modIf, stateVal]
      rfl
    · rw [loadState]
      simp only [typeInfo, ht, expectSome_some, pure_bind, hint, stateRead, specHost_tload]
      simp [Fe.EVM.tload, uInt256_ofNat_modIf, stateVal]
      rfl
  · exact stepTo_define P _ I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- `define v = load place` of a 256-bit integer in `.storage` or `.transient` along a field path with cumulative
    slot offset `off`. -/
theorem steps_stateLoadOff {regionLen : Nat} {creations : List (String × ByteArray)} {fr : Frame} {blk : Block}
    {id' v : Nat} {place : IR.Place} {mode : ReadMode} {sp sp' : AddressSpace} {addr off : Nat}
    {baseTy leaf : TypeId} {tinfo : TypeInfo} {sg : Bool} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.load place mode)⟩)
    (hbase : (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host sp addr none, baseTy, place.path.toList, fr))
    (hwalk : walkStateOff? P sp baseTy place.path.toList = some (sp', leaf, off))
    (ht : P.types[place.ty]? = some tinfo) (hint : tinfo.kind = .int 256 sg) (hv : v < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int ((Sem.IntTy.mk 256 sg).ofPattern (stateVal I sp' w (addr + off) % 2 ^ 256)))).succ :: rest⟩
      s w :=
  steps_stateLoadWalk P I h hbase (fun _ _ => walkPlain_stateOff P hwalk) (walkStateOff?_space hwalk).2 ht hint hv

/-- `store place ← op` of a 256-bit integer in `.storage` or `.transient` from any `walkPlain` into `sp'`;
    under a static call the walk ends the run with `static`. -/
theorem steps_stateStoreWalk {regionLen : Nat} {creations : List (String × ByteArray)} {fr : Frame} {blk : Block}
    {id' : Nat} {place : IR.Place} {op : Operand} {sp sp' : AddressSpace} {addr off : Nat} {baseTy leaf : TypeId}
    {tinfo : TypeInfo} {sg : Bool} {n : Int} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .store place op⟩)
    (hbase : (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host sp addr none, baseTy, place.path.toList, fr))
    (hwalk : ∀ fr' : Frame, fr'.env = fr.env →
      (walkPlain P fr' (.host sp addr none) baseTy place.path.toList : InterpM Env World _) =
        pure (.host sp' (modIf (!place.path.toList.isEmpty) (addr + off)) none, leaf, []))
    (hsp : stateSpace sp' = true) (ht : P.types[place.ty]? = some tinfo) (hint : tinfo.kind = .int 256 sg)
    (hx : fr.env[op.value]? = some (some (.int n))) :
    (I.perm = true → Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s
        (stateStored I sp' w (addr + off) ((Sem.IntTy.mk 256 sg).pattern n))) ∧
      (I.perm = false → ∃ m, Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s w ∧
        StepExits P (specHost regionLen creations) I m s w .static) := by
  have hsp' : sp' = .storage ∨ sp' = .transient := by cases sp' <;> simp [stateSpace] at hsp ⊢
  have h₁ : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.host sp addr none) baseTy place.path.toList (.store place.ty (.int n))] } :: rest⟩
      s w := by
    unfold StepTo
    rw [step_atStmt P _ h]
    simp only [execStatement, statementWork, Frame.value, hx, hbase, pure_bind]
    rfl
  refine ⟨fun hp => .step h₁ (.step (m₁ := ⟨{ fr with work := [.finish] } :: rest⟩) (s₁ := s)
    (w₁ := stateStored I sp' w (addr + off) ((Sem.IntTy.mk 256 sg).pattern n)) ?_ (.single ?_)), fun hp => ⟨_, .single h₁, ?_⟩⟩
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, hwalk { fr with work := _ } rfl, afterPlace, storeRef]
    rcases hsp' with rfl | rfl
    · rw [storeState]
      simp only [typeInfo, ht, expectSome_some, pure_bind, hint, stateWrite, specHost_sstore, Fe.EVM.sstore]
      simp [hp, uInt256_ofNat_modIf, stateStored, stored]
      rfl
    · rw [storeState]
      simp only [typeInfo, ht, expectSome_some, pure_bind, hint, stateWrite, specHost_tstore, Fe.EVM.tstore]
      simp [hp, uInt256_ofNat_modIf, stateStored]
      rfl
  · exact stepTo_finish P _ I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl
  · unfold StepExits
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, hwalk { fr with work := _ } rfl, afterPlace, storeRef]
    rcases hsp' with rfl | rfl
    · rw [storeState]
      simp only [typeInfo, ht, expectSome_some, pure_bind, hint, stateWrite, specHost_sstore, Fe.EVM.sstore]
      simp [hp]
    · rw [storeState]
      simp only [typeInfo, ht, expectSome_some, pure_bind, hint, stateWrite, specHost_tstore, Fe.EVM.tstore]
      simp [hp]

/-- `store place ← op` of a 256-bit integer in `.storage` or `.transient` along a field path with cumulative slot
    offset `off`; under a static call the walk ends the run with `static`. -/
theorem steps_stateStoreOff {regionLen : Nat} {creations : List (String × ByteArray)} {fr : Frame} {blk : Block}
    {id' : Nat} {place : IR.Place} {op : Operand} {sp sp' : AddressSpace} {addr off : Nat} {baseTy leaf : TypeId}
    {tinfo : TypeInfo} {sg : Bool} {n : Int} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .store place op⟩)
    (hbase : (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host sp addr none, baseTy, place.path.toList, fr))
    (hwalk : walkStateOff? P sp baseTy place.path.toList = some (sp', leaf, off))
    (ht : P.types[place.ty]? = some tinfo) (hint : tinfo.kind = .int 256 sg) (hx : fr.env[op.value]? = some (some (.int n))) :
    (I.perm = true → Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s
        (stateStored I sp' w (addr + off) ((Sem.IntTy.mk 256 sg).pattern n))) ∧
      (I.perm = false → ∃ m, Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s w ∧
        StepExits P (specHost regionLen creations) I m s w .static) :=
  steps_stateStoreWalk P I h hbase (fun _ _ => walkPlain_stateOff P hwalk) (walkStateOff?_space hwalk).2 ht hint hx

/-- `borrow` or `makeView` of a state slot `ad` along any `walkPlain` into whole-slot `sp'` (in no partial lane)
    at `(ad + off) % wordMod`. -/
theorem steps_stateAccessWalk {fr : Frame} {blk : Block} {st : Statement} {v ad off : Nat}
    {pty : TypeId} {isMut : Bool} {sp sp' : AddressSpace} {baseTy leaf : TypeId} {path : List Step}
    {lane : Option Sem.Lane} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk st)
    (hwalk0 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.host sp ad none) baseTy path (.borrow v pty isMut)] } :: rest⟩ s w)
    (hwalk : ∀ fr' : Frame, fr'.env = fr.env →
      (walkPlain P fr' (.host sp ad none) baseTy path : InterpM Env World _) =
        pure (.host sp' ((ad + off) % wordMod) lane, leaf, []))
    (hsp : stateSpace sp' = true) (hlane : lane.all (!·.partial) = true) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.ref (.host sp' ((ad + off) % wordMod) none))).succ :: rest⟩ s w := by
  have hsp' : sp' = .storage ∨ sp' = .transient := by cases sp' <;> simp [stateSpace] at hsp ⊢
  refine .step (m₁ := ⟨{ fr with work := [.walk (.host sp ad none) baseTy path (.borrow v pty isMut)] } :: rest⟩)
    (s₁ := s) (w₁ := w) hwalk0
    (.step (m₁ := ⟨{ fr with work :=
      [.define v (.ref (.host sp' ((ad + off) % wordMod) none))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, hwalk { fr with work := _ } rfl, afterPlace]
    cases hl : lane with
    | none => rcases hsp' with rfl | rfl <;> cases isMut <;> simp [packedLane?, wholeRef]
    | some l =>
      rw [hl] at hlane
      simp only [Option.all_some, Bool.not_eq_true'] at hlane
      rcases hsp' with rfl | rfl <;> cases isMut <;> simp [packedLane?, wholeRef, hlane]
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- `define v = load place` of a 256-bit integer in `.storage` or `.transient` along a zero-offset field path. -/
theorem steps_stateLoad {regionLen : Nat} {creations : List (String × ByteArray)} {fr : Frame} {blk : Block}
    {id' v : Nat} {place : IR.Place} {mode : ReadMode} {sp sp' : AddressSpace} {addr : Nat} {baseTy leaf : TypeId}
    {tinfo : TypeInfo} {sg : Bool} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.load place mode)⟩)
    (hbase : (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host sp addr none, baseTy, place.path.toList, fr))
    (hwalk : walkState0? P sp baseTy place.path.toList = some (sp', leaf))
    (ht : P.types[place.ty]? = some tinfo) (hint : tinfo.kind = .int 256 sg) (hv : v < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int ((Sem.IntTy.mk 256 sg).ofPattern (stateVal I sp' w addr % 2 ^ 256)))).succ :: rest⟩ s w := by
  simpa using steps_stateLoadOff P I h hbase (walkState0?_to_off hwalk) ht hint hv

/-- `store place ← op` of a 256-bit integer in `.storage` or `.transient` along a zero-offset field path;
    under a static call the walk ends the run with `static`. -/
theorem steps_stateStore {regionLen : Nat} {creations : List (String × ByteArray)} {fr : Frame} {blk : Block}
    {id' : Nat} {place : IR.Place} {op : Operand} {sp sp' : AddressSpace} {addr : Nat} {baseTy leaf : TypeId}
    {tinfo : TypeInfo} {sg : Bool} {n : Int} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .store place op⟩)
    (hbase : (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host sp addr none, baseTy, place.path.toList, fr))
    (hwalk : walkState0? P sp baseTy place.path.toList = some (sp', leaf))
    (ht : P.types[place.ty]? = some tinfo) (hint : tinfo.kind = .int 256 sg) (hx : fr.env[op.value]? = some (some (.int n))) :
    (I.perm = true → Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s
        (stateStored I sp' w addr ((Sem.IntTy.mk 256 sg).pattern n))) ∧
      (I.perm = false → ∃ m, Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s w ∧
        StepExits P (specHost regionLen creations) I m s w .static) := by
  simpa using steps_stateStoreOff P I h hbase (walkState0?_to_off hwalk) ht hint hx

private theorem steps_stateAccess1_walk {fr : Frame} {blk : Block} {st : Statement} {v ad i : Nat}
    {pty : TypeId} {isMut : Bool} {sp : AddressSpace} {baseTy part : TypeId} {tinfo : TypeInfo} {p : Placement}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk st)
    (hwalk0 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.host sp ad none) baseTy [.field i] (.borrow v pty isMut)] } :: rest⟩ s w)
    (hsp : stateSpace sp = true) (hT : P.types[baseTy]? = some tinfo)
    (hf : (fieldTys tinfo).bind (·[i]?) = some part) (hnt : newtype? tinfo = none)
    (hpl : (tinfo.storage.bind (·.fields)).bind (·[i]?) = some p)
    (hlane : (placementLane p).all (!·.partial) = true) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.ref (.host (pinnedSpace P part sp) ((ad + p.slot) % wordMod) none))).succ :: rest⟩ s w := by
  obtain ⟨pls, hpls, hpi⟩ := Option.bind_eq_some_iff.mp hpl
  have hsp' : sp = .storage ∨ sp = .transient := by cases sp <;> simp [stateSpace] at hsp ⊢
  refine .step (m₁ := ⟨{ fr with work := [.walk (.host sp ad none) baseTy [.field i] (.borrow v pty isMut)] } :: rest⟩)
    (s₁ := s) (w₁ := w) hwalk0
    (.step (m₁ := ⟨{ fr with work :=
      [.define v (.ref (.host (pinnedSpace P part sp) ((ad + p.slot) % wordMod) none))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rcases hsp' with rfl | rfl
    all_goals
      simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep, stepTy_field hT hf,
        Fold.typeInfo_eq hT, hnt, hpls, hpi, pinRef, afterPlace]
      cases hl : placementLane p with
      | none => cases pinnedSpace P part _ <;> simp [packedLane?, wholeRef]
      | some l =>
        rw [hl] at hlane
        simp only [Option.all_some, Bool.not_eq_true'] at hlane
        cases pinnedSpace P part _ <;> simp [packedLane?, wholeRef, hlane]
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- `define v = borrow place [.field i]` from a state slot `ad` in space `sp` (`.storage` or `.transient`),
    field `i` at slot offset `p.slot` in no partial lane: the place, the walk, and the definition of `v` as
    `.ref (.host (pinnedSpace P part sp) ((ad + p.slot) % wordMod) none)`. -/
theorem steps_stateBorrow1 {fr : Frame} {blk : Block} {id' v ad i : Nat} {place : IR.Place} {kind : BorrowKind}
    {prov : Option AddressSpace} {sp : AddressSpace} {baseTy part : TypeId} {tinfo : TypeInfo} {p : Placement}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.borrow place kind prov)⟩)
    (hbase : (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host sp ad none, baseTy, [.field i], fr))
    (hsp : stateSpace sp = true) (hT : P.types[baseTy]? = some tinfo)
    (hf : (fieldTys tinfo).bind (·[i]?) = some part) (hnt : newtype? tinfo = none)
    (hpl : (tinfo.storage.bind (·.fields)).bind (·[i]?) = some p)
    (hlane : (placementLane p).all (!·.partial) = true) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.ref (.host (pinnedSpace P part sp) ((ad + p.slot) % wordMod) none))).succ :: rest⟩ s w :=
  steps_stateAccess1_walk P host I h (by
    unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, hbase, pure_bind]
    rfl) hsp hT hf hnt hpl hlane hv

/-- `define v = makeView place [.field i]` from a state slot `ad` in space `sp` (`.storage` or `.transient`),
    field `i` at slot offset `p.slot` in no partial lane. -/
theorem steps_stateView1 {fr : Frame} {blk : Block} {id' v ad i : Nat} {place : IR.Place} {acc : ViewAccess}
    {sp : AddressSpace} {baseTy part : TypeId} {tinfo : TypeInfo} {p : Placement}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.makeView place acc)⟩)
    (hbase : (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host sp ad none, baseTy, [.field i], fr))
    (hsp : stateSpace sp = true) (hT : P.types[baseTy]? = some tinfo)
    (hf : (fieldTys tinfo).bind (·[i]?) = some part) (hnt : newtype? tinfo = none)
    (hpl : (tinfo.storage.bind (·.fields)).bind (·[i]?) = some p)
    (hlane : (placementLane p).all (!·.partial) = true) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.ref (.host (pinnedSpace P part sp) ((ad + p.slot) % wordMod) none))).succ :: rest⟩ s w :=
  steps_stateAccess1_walk P host I h (by
    unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, hbase, pure_bind]
    rfl) hsp hT hf hnt hpl hlane hv

private theorem steps_stateAccess0_walk {fr : Frame} {blk : Block} {st : Statement} {v ad : Nat}
    {pty : TypeId} {isMut : Bool} {info : RootInfo} {sp : AddressSpace} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk st)
    (hwalk0 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.host (pinnedSpace P info.ty sp) ad none) info.ty [] (.borrow v pty isMut)] } :: rest⟩ s w)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.host (pinnedSpace P info.ty sp) ad none))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.host (pinnedSpace P info.ty sp) ad none) info.ty []
      (.borrow v pty isMut)] } :: rest⟩) (s₁ := s) (w₁ := w) hwalk0
    (.step (m₁ := ⟨{ fr with work := [.define v (.ref (.host (pinnedSpace P info.ty sp) ad none))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace]
    cases pinnedSpace P info.ty sp <;> simp [packedLane?, wholeRef]
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- `define v = borrow (root k) []` of a state root `k` in space `sp` (`.storage` or `.transient`) at slot `ad` in no
    lane: the place, the walk, and the definition of `v` as the reference to the slot. -/
theorem steps_stateBorrow0 {fr : Frame} {blk : Block} {id' v k ad : Nat} {pty : TypeId} {kind : BorrowKind}
    {prov : Option AddressSpace} {info : RootInfo} {sp : AddressSpace} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.borrow ⟨.root k, #[], pty⟩ kind prov)⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some (.host sp ad none)))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.host (pinnedSpace P info.ty sp) ad none))).succ :: rest⟩ s w :=
  steps_stateAccess0_walk P host I h (by
    unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr, pinRef]
    rfl) hv

/-- `define v = makeView (root k) []` of a state root `k` in space `sp` (`.storage` or `.transient`) at slot `ad` in
    no lane. -/
theorem steps_stateView0 {fr : Frame} {blk : Block} {id' v k ad : Nat} {pty : TypeId} {acc : ViewAccess}
    {info : RootInfo} {sp : AddressSpace} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.makeView ⟨.root k, #[], pty⟩ acc)⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some (.host sp ad none)))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.host (pinnedSpace P info.ty sp) ad none))).succ :: rest⟩ s w :=
  steps_stateAccess0_walk P host I h (by
    unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr, pinRef]
    rfl) hv

private theorem steps_plainRoot0_walk {fr : Frame} {blk : Block} {st : Statement} {v : ValueId}
    {pty ty : TypeId} {ref : Ref} {isMut : Bool} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk st)
    (hwalk0 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (pinRef P ty ref) ty [] (.borrow v pty isMut)] } :: rest⟩ s w)
    (hpl : plainRef ref = true) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (wholeRef (pinRef P ty ref)))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (pinRef P ty ref) ty [] (.borrow v pty isMut)] } :: rest⟩)
    (s₁ := s) (w₁ := w) hwalk0
    (.step (m₁ := ⟨{ fr with work := [.define v (.ref (wholeRef (pinRef P ty ref)))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace]
    cases ref with
    | entryLane _ _ _ _ _ _ _ => simp [plainRef] at hpl
    | cell _ _ => simp [pinRef, packedLane?, wholeRef]
    | host sp addr lane =>
      cases lane with
      | none => cases pinnedSpace P ty sp <;> cases isMut <;> simp [pinRef, packedLane?, wholeRef]
      | some l =>
        have hpf : l.partial = false := by simpa [plainRef] using hpl
        cases hps : pinnedSpace P ty sp <;> cases isMut <;> simp [pinRef, packedLane?, wholeRef, hpf, hps]
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- `define v = borrow (root k) []` of a plain root `k` (`plainRef ref = true`): no codec call, no lane copy. -/
theorem steps_plainRootBorrow0 {fr : Frame} {blk : Block} {id' v k : Nat} {pty : TypeId} {kind : BorrowKind}
    {prov : Option AddressSpace} {info : RootInfo} {ref : Ref} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.borrow ⟨.root k, #[], pty⟩ kind prov)⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some ref))
    (hpl : plainRef ref = true) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (wholeRef (pinRef P info.ty ref)))).succ :: rest⟩ s w :=
  steps_plainRoot0_walk P host I h (by
    unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr]
    rfl) hpl hv

/-- `define v = makeView (root k) []` of a plain root `k` (`plainRef ref = true`): no codec call, no lane copy. -/
theorem steps_plainRootView0 {fr : Frame} {blk : Block} {id' v k : Nat} {pty : TypeId} {acc : ViewAccess}
    {info : RootInfo} {ref : Ref} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id', .define v (.makeView ⟨.root k, #[], pty⟩ acc)⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some ref))
    (hpl : plainRef ref = true) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (wholeRef (pinRef P info.ty ref)))).succ :: rest⟩ s w :=
  steps_plainRoot0_walk P host I h (by
    unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr]
    rfl) hpl hv

end Fe.Link2
