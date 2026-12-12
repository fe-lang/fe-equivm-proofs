import Fe.Sonatina.Stage3.Steps.PureSpecCheck
import Fe.Sonatina.Stage3.Steps.ImmFoldCheck
import Fe.Sonatina.H.Skel

/-!
# Lightweight `LicmHoist` checker definitions

Pure executable predicates `isImm`, `classOk*`, `entryOkBy*`, `entryOk*`, `entryOkW*` for
`LicmHoist` and `Gvn` (zero dependency on `H.Sem`, `EVMLean`, or `Mathlib`).
-/

namespace Fe.Sonatina.Stage3.Place.LicmHoist

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp)
open Fe.Sonatina.Stage3.Place.Gvn (pureOne)

/-! ## The instructions -/

/-- An immediate operand. -/
def isImm : Operand → Bool
  | .imm .. => true
  | .var _ => false

/-- The instructions a hoist moves, given the declarations `D` of the function. -/
def classOk (D : List (Nat × Ty)) : HInst → Bool
  | .gep (.ptr _) (.var _) idxs => idxs.all isImm
  | .base (.symAddr _) => true
  | .base (.isZero (.var x)) => match D.lookup x with
    | some (.int n) => decide (n < 256)
    | _ => false
  | _ => false

/-- The instructions a hoist moves, given the declarations `tys` in a map. -/
def classOkM (tys : Steps.NatMap Ty) : HInst → Bool
  | .gep (.ptr _) (.var _) idxs => idxs.all isImm
  | .base (.symAddr _) => true
  | .base (.isZero (.var x)) => match tys.find? x with
    | some (.int n) => decide (n < 256)
    | _ => false
  | _ => false

/-! ## The check -/

/-- The entry `w ↦ var v` of the aliases `L` is well formed in `g` for the instructions `cls` accepts: a statement `sw` defines `w`
    alone, is of `cls`, and has `v` in scope (`v` is defined before it, in the same block or in a dominating one); a statement `sv`
    defines `v` alone, at the type of `w`, is `sw` with its operands read through `L`, and is of `cls`. -/
def entryOkBy (cls : HInst → Bool) (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (L : List (Nat × Operand)) (w v : Nat) : Bool :=
  match dm.find? w, dm.find? v with
  | some (bw, kw, sw), some (_, _, sv) =>
    match sw.dsts with
    | [(w', ty)] =>
      w' == w && cls sw.inst && Steps.useOkE D T bw kw (.var v) &&
        decide (sv.dsts = [(v, ty)]) && decide (sv.inst = sw.inst.mapOps (aliasOp L)) && cls sv.inst
    | _ => false
  | _, _ => false

/-- `entryOkBy` using a precomputed `NatMap` for `L` (`entryOkByM_eq`). -/
def entryOkByM (cls : HInst → Bool) (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (LM : Steps.NatMap Operand) (w v : Nat) : Bool :=
  match dm.find? w, dm.find? v with
  | some (bw, kw, sw), some (_, _, sv) =>
    match sw.dsts with
    | [(w', ty)] =>
      w' == w && cls sw.inst && Steps.useOkE D T bw kw (.var v) &&
        decide (sv.dsts = [(v, ty)]) && decide (sv.inst = sw.inst.mapOps (ImmFold.aliasOpM LM)) && cls sv.inst
    | _ => false
  | _, _ => false

theorem entryOkByM_eq (cls : HInst → Bool) (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def)
    (T : Steps.DomTree) (L : List (Nat × Operand)) (w v : Nat) :
    entryOkByM cls dm D T (.ofList L) w v = entryOkBy cls dm D T L w v := by
  simp only [entryOkByM, entryOkBy, ImmFold.aliasOpM_eq]

/-- `entryOkBy` for the three classes. -/
def entryOk (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (tys : Steps.NatMap Ty)
    (L : List (Nat × Operand)) (w v : Nat) : Bool := entryOkBy (classOkM tys) dm D T L w v

/-- `entryOk` using a precomputed `NatMap` for `L` (`entryOkM_eq`). -/
def entryOkM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (tys : Steps.NatMap Ty)
    (LM : Steps.NatMap Operand) (w v : Nat) : Bool := entryOkByM (classOkM tys) dm D T LM w v

theorem entryOkM_eq (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (tys : Steps.NatMap Ty) (L : List (Nat × Operand)) (w v : Nat) :
    entryOkM dm D T tys (.ofList L) w v = entryOk dm D T tys L w v :=
  entryOkByM_eq (classOkM tys) dm D T L w v

/-- `entryOkBy` for the `pureOne` statements, whose value may read the state (an operand that holds a pointer: `pureVal`). -/
def entryOkW (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (L : List (Nat × Operand)) (w v : Nat) : Bool := entryOkBy pureOne dm D T L w v

/-- `entryOkW` using a precomputed `NatMap` for `L` (`entryOkWM_eq`). -/
def entryOkWM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (LM : Steps.NatMap Operand) (w v : Nat) : Bool := entryOkByM pureOne dm D T LM w v

theorem entryOkWM_eq (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (L : List (Nat × Operand)) (w v : Nat) :
    entryOkWM dm D T (.ofList L) w v = entryOkW dm D T L w v :=
  entryOkByM_eq pureOne dm D T L w v

end Fe.Sonatina.Stage3.Place.LicmHoist
