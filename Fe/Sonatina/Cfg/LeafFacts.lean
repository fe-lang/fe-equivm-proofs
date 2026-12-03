import Fe.Sonatina.Cfg.AggFacts

/-!
# The runtime leaves of an aggregate value

The memory legalization stores an aggregate as its *runtime leaves*, the scalar values at its leaves
in left-to-right order, one word each (`s3/memleg2a`): `Val.leaves`.  An aggregate's cells are its
leaves' cells (`Val.cells_eq_cellsAll_leaves`), related aggregates have related leaves
(`ValRel.leaves`), and the leaves of a field are a contiguous run of the aggregate's
(`Val.leavesAll_split`).
-/

namespace Fe.Sonatina.H

open Ethereum Fe Fe.Sonatina

mutual
/-- The scalar leaves of a value, left to right: a scalar is its own leaf, an aggregate has those of
    its fields, so an empty aggregate has none, and a constant reference, which has no cells, has
    none. -/
def Val.leaves : Val → List Val
  | .agg fs => Val.leavesAll fs
  | .cref .. => []
  | v => [v]

/-- The leaves of values, one after the other. -/
def Val.leavesAll : List Val → List Val
  | [] => []
  | v :: vs => v.leaves ++ Val.leavesAll vs
end

theorem Val.leaves_scalar {v : Val} (h : v.isScalar = true) : v.leaves = [v] := by
  cases v <;> simp_all [Val.isScalar, Val.leaves]

theorem Val.leaves_agg (fs : List Val) : (Val.agg fs).leaves = Val.leavesAll fs := rfl

theorem Val.leavesAll_append : ∀ (vs ws : List Val),
    Val.leavesAll (vs ++ ws) = Val.leavesAll vs ++ Val.leavesAll ws
  | [], ws => by simp [Val.leavesAll]
  | v :: vs, ws => by
    simp only [List.cons_append, Val.leavesAll, Val.leavesAll_append vs ws, List.append_assoc]

theorem Val.cellsAll_append : ∀ (vs ws : List Val),
    Val.cellsAll (vs ++ ws) = Val.cellsAll vs ++ Val.cellsAll ws
  | [], ws => by simp [Val.cellsAll]
  | v :: vs, ws => by
    simp only [List.cons_append, Val.cellsAll, Val.cellsAll_append vs ws, List.append_assoc]

mutual
/-- The cells of a value are those of its leaves. -/
theorem Val.cells_eq_cellsAll_leaves : ∀ v : Val, v.cells = Val.cellsAll v.leaves
  | .int b x => by simp [Val.leaves, Val.cellsAll, Val.cells]
  | .ptr b o => by simp [Val.leaves, Val.cellsAll, Val.cells]
  | .cref _ g p => by simp [Val.leaves, Val.cellsAll, Val.cells]
  | .agg fs => by
    simp only [Val.cells, Val.leaves]
    exact Val.cellsAll_eq_leavesAll fs

theorem Val.cellsAll_eq_leavesAll : ∀ vs : List Val,
    Val.cellsAll vs = Val.cellsAll (Val.leavesAll vs)
  | [] => rfl
  | v :: vs => by
    simp only [Val.cellsAll, Val.leavesAll, Val.cellsAll_append]
    rw [← Val.cells_eq_cellsAll_leaves v, ← Val.cellsAll_eq_leavesAll vs]
end

/-- The leaves of the fields of an aggregate are, field by field, a run of its leaves: those of the
    fields before field `j`, those of field `j`, those after. -/
theorem Val.leavesAll_split {fs : List Val} {j : Nat} {vj : Val} (h : fs[j]? = some vj) :
    Val.leavesAll fs = Val.leavesAll (fs.take j) ++ vj.leaves ++ Val.leavesAll (fs.drop (j + 1)) := by
  have hj : j < fs.length := (List.getElem?_eq_some_iff.mp h).1
  have hget : fs[j] = vj := (List.getElem?_eq_some_iff.mp h).2
  have hsplit : fs = fs.take j ++ vj :: fs.drop (j + 1) := by
    conv => lhs; rw [← List.take_append_drop j fs]
    rw [List.drop_eq_getElem_cons hj, hget]
  conv => lhs; rw [hsplit]
  simp [Val.leavesAll_append, Val.leavesAll]

/-- The `i`-th leaf of field `j` is leaf `off + i` of the aggregate, `off` the number of leaves of the
    fields before it. -/
theorem Val.leavesAll_getElem? {fs : List Val} {j : Nat} {vj : Val} (h : fs[j]? = some vj) {i : Nat}
    (hi : i < vj.leaves.length) :
    (Val.leavesAll fs)[(Val.leavesAll (fs.take j)).length + i]? = vj.leaves[i]? := by
  rw [Val.leavesAll_split h, List.append_assoc, List.getElem?_append_right (by omega)]
  have : (Val.leavesAll (fs.take j)).length + i - (Val.leavesAll (fs.take j)).length = i := by omega
  rw [this, List.getElem?_append_left hi]

end Fe.Sonatina.H

namespace Fe.Sonatina.Cfg

open Fe.Sonatina.H

mutual
/-- Related values have related leaves. -/
theorem ValRel.leaves {ρ : Inj} : ∀ {v' v : H.Val}, ValRel ρ v' v → ValsRel ρ v'.leaves v.leaves
  | _, _, .int => by simpa [Val.leaves] using ValsRel.cons ValRel.int ValsRel.nil
  | _, _, .ptr h => by simpa [Val.leaves] using ValsRel.cons (ValRel.ptr h) ValsRel.nil
  | _, _, .agg h => ValsRel.leavesAll h
  | _, _, .cref => by simpa [Val.leaves] using ValsRel.nil

theorem ValsRel.leavesAll {ρ : Inj} :
    ∀ {vs' vs : List H.Val}, ValsRel ρ vs' vs → ValsRel ρ (H.Val.leavesAll vs') (H.Val.leavesAll vs)
  | _, _, .nil => ValsRel.nil
  | _, _, .cons hv hs => ValsRel.append (ValRel.leaves hv) (ValsRel.leavesAll hs)
end

end Fe.Sonatina.Cfg

