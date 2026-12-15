import Fe.Sonatina.Link2.HeapSim

/-!
# The spec's steps of the statements the heap tier adds

A borrow of a whole cell, a store to a field of what a reference reaches, a store through a memory address, and a drop
that destroys nothing: the statements `HeapObj.lean` checks and no template takes.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem

variable (P : Program) {regionLen : Nat} {creations : List (String × ByteArray)} (host : Fe.Host.Host Env World)
  (I : ExecutionEnv) {fr : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World}

/-- `define v = borrow (root k) []`, the root at the whole cell `cid`: `v` is the reference to it. -/
theorem steps_borrowCell {id' v k cid : Nat} {pty : TypeId} {kind : BorrowKind} {prov : Option AddressSpace}
    {info : RootInfo} (h : AtStmt fr blk ⟨id', .define v (.borrow ⟨.root k, #[], pty⟩ kind prov)⟩)
    (hk : fr.body.roots[k]? = some info) (hr : fr.roots[k]? = some (some (.cell cid []))) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell cid []))).succ :: rest⟩ s w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.cell cid []) info.ty [] (.borrow v pty (kind == .mut))] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.define v (.ref (.cell cid []))] } :: rest⟩)
      (s₁ := s) (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr, pinRef]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, wholeRef,
      packedLane?, Bool.and_false, Bool.false_eq_true, ite_false]
    rfl
  · exact stepTo_define P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl hv

/-- Writing a part of a cell. -/
theorem writeCell_path_run {ρ σ : Type} {s : InterpState} {id : Nat} {path : List CellStep} {x y z : Value}
    (hy : s.cells[id]? = some (some y)) (hz : y.set path x = .ok z) :
    (writeCell id path x : InterpM ρ σ Unit).run s = pure ((), s.setCell id z) := by
  obtain ⟨h, hc⟩ := Array.getElem?_eq_some_iff.mp hy
  unfold writeCell
  simp [getThe, MonadStateOf.get, StateT.run_bind, stateT_get_run, h, hc, hz, InterpState.setCell,
    Array.setIfInBounds]

/-- `store (capabilityTarget c) [.field i] ← src`, `c` a reference to the whole cell `cid`, of a capability type of
    target `T`: the cell's value with the field set. -/
theorem steps_storeCapField {id' c cid i : Nat} {pty T part : TypeId} {op : Operand} {cinfo : ValueInfo}
    {tinfo Tinfo : TypeInfo} {ckind : CapabilityKind} {x y z : Value}
    (h : AtStmt fr blk ⟨id', .store ⟨.capabilityTarget c, #[.field i], pty⟩ op⟩)
    (hc : fr.env[c]? = some (some (.ref (.cell cid [])))) (hty : fr.body.values[c]? = some cinfo)
    (hti : P.types[cinfo.ty]? = some tinfo) (hk : tinfo.kind = .capability ckind T)
    (hT : P.types[T]? = some Tinfo) (hf : (fieldTys Tinfo).bind (·[i]?) = some part)
    (hx : fr.env[op.value]? = some (some x)) (hy : s.cells[cid]? = some (some y)) (hz : y.set [.field i] x = .ok z) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ (s.setCell cid z) w := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.cell cid []) T [.field i] (.store pty x)] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.finish] } :: rest⟩) (s₁ := s.setCell cid z)
      (w₁ := w) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, placeBase, Frame.value, hx, hc, Frame.valueTy, hty, expectSome_some,
      map_pure, pure_bind, selectAccess, Fold.typeInfo_eq hti, hk, pinRef]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep, stepTy_field hT hf,
      Fold.typeInfo_eq hT, pinRef, afterPlace, storeRef, List.nil_append,
      StateT.run_map, StateT.run_bind, writeCell_path_run hy hz, StateT.run_pure]
    rfl
  · exact stepTo_finish P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl

/-- `store (deref p) [] ← src` of a 256-bit integer at the memory address `p`: the word's bytes there. -/
theorem steps_storeDeref {id' p addr : Nat} {pty elem : TypeId} {op : Operand} {pinfo : ValueInfo}
    {ptinfo tinfo : TypeInfo} {ml : MemLayout} {sg : Bool} {n : Int}
    (h : AtStmt fr blk ⟨id', .store ⟨.deref p, #[], pty⟩ op⟩)
    (hp : fr.env[p]? = some (some (.ptr addr))) (hpi : fr.body.values[p]? = some pinfo)
    (hpt : P.types[pinfo.ty]? = some ptinfo) (hpk : ptinfo.kind = .ptr elem .memory)
    (hty : P.types[pty]? = some tinfo) (hk : tinfo.kind = .int 256 sg) (hml : tinfo.memory = some ml)
    (hms : ml.size = 32) (hx : fr.env[op.value]? = some (some (.int n))) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s
      (memPut w addr (natBytes ((Sem.IntTy.mk 256 sg).pattern n) 32)) := by
  refine .step (m₁ := ⟨{ fr with work := [.walk (.host .memory addr none) elem [] (.store pty (.int n))] } :: rest⟩)
    (s₁ := s) (w₁ := w) ?_ (.step (m₁ := ⟨{ fr with work := [.finish] } :: rest⟩) (s₁ := s)
      (w₁ := memPut w addr (natBytes ((Sem.IntTy.mk 256 sg).pattern n) 32)) ?_ (.single ?_))
  · unfold StepTo
    rw [step_atStmt P _ h]
    simp only [execStatement, statementWork, placeBase, Frame.value, hx, hp, Frame.valueTy, hpi, expectSome_some,
      map_pure, pure_bind, Fold.typeInfo_eq hpt, hpk]
    rfl
  · unfold StepTo
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, storeRef]
    rw [storeBytes]
    simp only [Fold.typeInfo_eq hty, pure_bind, memLayout, hml, expectSome_some, hk, hms]
    rfl
  · exact stepTo_finish P _ I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl

/-- Whether a drop of `t` in `fr` destroys its fields one by one: of `self` whole, inside `Drop::drop`. -/
def dropOwn (fr : Frame) (t : DropTarget) : Bool :=
  (match t with
    | .value v => fr.body.values[v]?.map (·.definition) == some (.entryParam 0)
    | .place place => place.path.isEmpty && match place.base with
      | .root root => fr.body.roots[root]?.map (·.kind) == some (.paramPlace 0)
      | _ => false) &&
  match P.funcs[fr.func]? with
  | some { kind := .body _ _ dropImpl _ _, .. } => dropImpl
  | _ => false

/-- A drop elaborated to no part destroys nothing. -/
theorem steps_dropNone {id' : Nat} {t : DropTarget} {ds : Drops} {d : StatementDrops}
    (h : AtStmt fr blk ⟨id', .drop t⟩) (hds : fr.body.drops = some ds)
    (hd : ds.drops.find? (·.statement == id') = some d) (hp : d.parts = #[])
    (ht : ∀ v, t = .value v → (∃ x, fr.env[v]? = some (some x)) ∧ ∃ i, fr.body.values[v]? = some i) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  have go : ∀ src ty fw, StepTo P host I ⟨fr :: rest⟩ s w
        ⟨{ fr with work := [.dropParts src ty [] fw, .finish] } :: rest⟩ s w →
      Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := fun src ty fw h1 =>
    .step (m₁ := ⟨{ fr with work := [.dropParts src ty [] fw, .finish] } :: rest⟩) (s₁ := s) (w₁ := w) h1
      (.step (m₁ := ⟨{ fr with work := [.finish] } :: rest⟩) (s₁ := s) (w₁ := w) (by
        unfold StepTo
        simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork]
        rfl)
        (.single (stepTo_finish P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl)))
  cases t with
  | value v =>
    obtain ⟨⟨x, hx⟩, i, hi⟩ := ht v rfl
    refine go (.value x) i.ty (dropOwn P fr (.value v)) ?_
    unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, hds, hd, hp, expectSome_some, map_pure, pure_bind, Frame.value, hx,
      Frame.valueTy, hi, Array.toList_empty, dropOwn]
    rfl
  | place p =>
    refine go (.place p) p.ty (dropOwn P fr (.place p)) ?_
    unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, hds, hd, hp, expectSome_some, map_pure, pure_bind]
    rfl

end Fe.Link2
