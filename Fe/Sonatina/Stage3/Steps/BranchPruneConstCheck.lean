import Fe.Sonatina.Stage3.Steps.ImmFoldCheck

/-!
# Pure constant-folding definitions for `BranchPrune` and `HopDecide`

Split from `Fe/Sonatina/Stage3/Steps/BranchPruneConst.lean` with pure arithmetic evaluators
so `HopDecideCheck.lean` and kernel leaf modules can run constant folding without importing
`Interp`, `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.ImmFold

/-! ## The constants -/

/-- The constants of a function: `(v, w, n)`, the value `v` is the integer `n` of `w` bits. -/
abbrev Konst := List (Nat × Nat × Nat)

/-- The aliases of the constants: each value to its immediate. -/
def Konst.alias (K : Konst) : List (Nat × Operand) := K.map fun (v, w, n) => (v, .imm w n)

/-- Whether a comparison of a value with itself is true. -/
def selfCmp : CmpOp → Bool
  | .eq | .le | .ge | .sle | .sge => true
  | .lt | .gt | .slt | .sgt | .ne => false

/-- `v = cmp op x x`: the `i1` the operator gives a value against itself. -/
def selfOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cmp op (.var x) (.var y)) => if x == y then some (v, 1, if selfCmp op then 1 else 0) else none
  | _, _ => none

/-- Pure binary-op evaluator for non-EVM-word ops (agrees with `BinOp.eval`). -/
def evalBinPure (op : BinOp) (bits x y : Nat) : Option Nat :=
  let sx := signed bits x
  let sy := signed bits y
  match op with
  | .add => some (wrap bits (x + y))
  | .sub => some (wrap bits (x - y : Int))
  | .mul => some (wrap bits (x * y))
  | .udiv | .evmUdiv => some (if y = 0 then 0 else x / y)
  | .sdiv | .evmSdiv => some (if y = 0 then 0 else wrap bits (sx.tdiv sy))
  | .umod | .evmUmod => some (if y = 0 then 0 else x % y)
  | .smod | .evmSmod => some (if y = 0 then 0 else wrap bits (sx.tmod sy))
  | .shl => some (if x ≥ bits then 0 else wrap bits (y <<< x))
  | .shr => some (if x ≥ bits then 0 else y >>> x)
  | .sar => some (if x ≥ bits then (if sy < 0 then 2 ^ bits - 1 else 0) else wrap bits (sy / 2 ^ x))
  | .and => some (x &&& y)
  | .or => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .evmExp | .evmByte | .evmSignExtend => none

/-- Pure comparison evaluator (identical to `CmpOp.eval`). -/
def evalCmpPure (op : CmpOp) (bits x y : Nat) : Bool :=
  match op with
  | .lt => x < y
  | .gt => x > y
  | .le => x ≤ y
  | .ge => x ≥ y
  | .slt => signed bits x < signed bits y
  | .sgt => signed bits x > signed bits y
  | .sle => signed bits x ≤ signed bits y
  | .sge => signed bits x ≥ signed bits y
  | .eq => x == y
  | .ne => x != y

/-- Pure cast evaluator (identical to `CastOp.eval`). -/
def evalCastPure (op : CastOp) (bits x bits' : Nat) : Nat :=
  match op with
  | .sext => wrap bits' (signed bits x)
  | .zext | .trunc | .ptrToInt | .intToPtr | .bitcast => wrap bits' x

/-- Pure integer-cast predicate (identical to `ImmFold.intCast`). -/
def intCastPure : CastOp → Bool
  | .zext | .sext | .trunc | .bitcast => true
  | _ => false

/-- Pure pointer-cast predicate (identical to `ImmFold.ptrCast`). -/
def ptrCastPure : CastOp → Bool
  | .intToPtr | .bitcast => true
  | _ => false

/-- Pure immediate-folding subset of `ImmFold.foldOf` (zero dependency on `Interp`/`EVMLean`/`Mathlib`). -/
def foldOfPure (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin op (.imm w a) (.imm w' b)) =>
    if w == w' && !op.generic then (evalBinPure op w a b).map fun r => (v, w, r) else none
  | [(v, _)], .base (.cmp op (.imm w a) (.imm w' b)) =>
    if w == w' then some (v, 1, if evalCmpPure op w a b then 1 else 0) else none
  | [(v, _)], .base (.isZero (.imm _ a)) => some (v, 1, if a == 0 then 1 else 0)
  | [(v, _)], .base (.cast op (.imm w a) (.int tb)) =>
    if Ty.value (.int tb) && intCastPure op then some (v, tb, evalCastPure op w a tb) else none
  | [(v, _)], .base (.cast op (.imm _ a) (.ptr _)) => if ptrCastPure op then some (v, 256, a) else none
  | _, _ => none

/-- Pure subset of `foldK`, using `foldOfPure` and `selfOf`. -/
def foldKPure (K : Konst) (s : HStmt) : Option (Nat × Nat × Nat) :=
  (foldOfPure (s.mapOps (aliasOp K.alias))).or (selfOf s)

end Fe.Sonatina.Stage3.Place.BranchPrune
