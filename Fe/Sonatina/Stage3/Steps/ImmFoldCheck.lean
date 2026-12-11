import Fe.Sonatina.H.Layout

/-!
# Lightweight `ImmFold` substitution helpers

Pure executable definitions for `ImmFold.aliasOp`, `ImmFold.mapBlock`, and `ImmFold.mapFunc`,
with no dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.ImmFold

open Fe.Sonatina Fe.Sonatina.H

/-- The operand through the aliases `L`: a value `v ↦ t` of `L` is `t`, a value or an immediate. -/
def aliasOp (L : List (Nat × Operand)) : Operand → Operand
  | .var v => (L.lookup v).getD (.var v)
  | .imm w n => .imm w n

def mapBlock (L : List (Nat × Operand)) (b : HBlock) : HBlock :=
  { b with phis := b.phis.map (mapPhi (aliasOp L)), body := b.body.map (HStmt.mapOps (aliasOp L)),
           term := b.term.mapOps (aliasOp L) }

/-- `f` with each use of a value `v ↦ t` of `L` replaced by `t`. -/
def mapFunc (L : List (Nat × Operand)) (f : HFunc) : HFunc := { f with blocks := f.blocks.map (mapBlock L) }

/-- `aliasOp` looking up in a `NatMap` (`aliasOpM_eq`). -/
def aliasOpM (LM : Steps.NatMap Operand) : Operand → Operand
  | .var v => (LM.find? v).getD (.var v)
  | .imm w n => .imm w n

theorem aliasOpM_eq (L : List (Nat × Operand)) : aliasOpM (Steps.NatMap.ofList L) = aliasOp L := by
  funext o
  cases o <;> simp [aliasOpM, aliasOp, Steps.NatMap.find?_ofList]

/-- `mapBlock` looking up aliases in a precomputed `NatMap` (`mapBlockM_eq`). -/
def mapBlockM (LM : Steps.NatMap Operand) (b : HBlock) : HBlock :=
  { b with phis := b.phis.map (mapPhi (aliasOpM LM)), body := b.body.map (HStmt.mapOps (aliasOpM LM)),
           term := b.term.mapOps (aliasOpM LM) }

theorem mapBlockM_eq (L : List (Nat × Operand)) : mapBlockM (Steps.NatMap.ofList L) = mapBlock L := by
  funext b
  simp only [mapBlockM, mapBlock, aliasOpM_eq]

/-- `mapFunc` building `NatMap.ofList L` once when `L` has multiple entries (`mapFuncM_eq`). -/
def mapFuncM (L : List (Nat × Operand)) (f : HFunc) : HFunc :=
  match L with
  | [] => f
  | [_] => mapFunc L f
  | _ =>
    let LM := Steps.NatMap.ofList L
    { f with blocks := f.blocks.map (mapBlockM LM) }

theorem aliasOp_nil : aliasOp [] = id := by
  funext o; cases o <;> rfl

theorem mapPhi_id : mapPhi id = id := by
  funext φ; cases φ; simp [mapPhi]

theorem mapOp_aggArg_id : AggArg.mapOp id = id := by
  funext a; cases a <;> rfl

theorem mapOps_inst_id : HInst.mapOps id = id := by
  funext i
  cases i with
  | base bi => cases bi <;> simp [HInst.mapOps, Inst.mapOps]
  | _ => simp [HInst.mapOps, mapOp_aggArg_id]

theorem mapOps_stmt_id : HStmt.mapOps id = id := by
  funext s; cases s; simp [HStmt.mapOps, mapOps_inst_id]

theorem mapOps_term_id : HTerm.mapOps id = id := by
  funext t
  cases t with
  | base bt => cases bt <;> simp [HTerm.mapOps, Term.mapOps]
  | _ => rfl

theorem mapBlock_nil : mapBlock [] = id := by
  funext b; cases b; simp [mapBlock, aliasOp_nil, mapPhi_id, mapOps_stmt_id, mapOps_term_id]

theorem mapFunc_nil (f : HFunc) : mapFunc [] f = f := by
  cases f
  simp only [mapFunc, mapBlock_nil, List.map_id]

theorem mapFuncM_eq (L : List (Nat × Operand)) (f : HFunc) : mapFuncM L f = mapFunc L f := by
  cases L with
  | nil => exact (mapFunc_nil f).symm
  | cons p ps =>
    cases ps with
    | nil => rfl
    | cons q qs => simp only [mapFuncM, mapBlockM_eq, mapFunc]

/-- `mapFunc` preserves the dominator tree of `f`. -/
theorem dom_mapFunc (L : List (Nat × Operand)) (f : HFunc) : (mapFunc L f).dom = f.dom := by
  apply HFunc.dom_eq_of_blocks
  simp only [mapFunc, List.map_map, Function.comp_def]
  congr 1; funext b
  simp [mapBlock, HTerm.skel_succs_mapOps]

end Fe.Sonatina.Stage3.Place.ImmFold
