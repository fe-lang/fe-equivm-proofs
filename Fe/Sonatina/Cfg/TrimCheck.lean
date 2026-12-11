import Fe.Sonatina.Cfg.Syntax

/-!
# Trim checker definitions

Pure syntactic checker for cutting blocks after calls to functions that never return,
split from `Fe/Sonatina/Cfg/Trim.lean` so `EarlyCheck` can run in the kernel without
importing `Cfg.MiniAdce` / `Cfg.Tunnel` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

/-- A terminator that is not a `return`. -/
def noRet : H.HTerm → Bool
  | .base (.ret _) => false
  | _ => true

/-- The functions of `M` with no `return` terminator: they never return. -/
def neverReturns (M : H.HModule) (g : String) : Bool :=
  match M.func? g with
  | some f => f.blocks.all fun b => noRet b.term
  | none => false

/-- The callee of a call statement. -/
def calleeOf (s : H.HStmt) : Option String :=
  match s.inst with
  | .base (.call g _) => some g
  | _ => none

/-- The output block is the input's cut after a call to a function that never returns, and ended with
    `unreachable`, or the input's. -/
def trimBlock (nr : String → Bool) (b b' : H.HBlock) : Bool :=
  decide (b' = b) ||
    (b'.id == b.id && decide (b'.phis = b.phis) && decide (b'.term = .base .unreachable) &&
      (match b'.body.getLast?.bind calleeOf with
        | some g => nr g
        | none => false) &&
      decide (b.body.take b'.body.length = b'.body))

/-- Pairwise block trim check. -/
def trimBlocks (nr : String → Bool) : List H.HBlock → List H.HBlock → Bool
  | [], [] => true
  | b :: bs, b' :: bs' => b'.id == b.id && trimBlock nr b b' && trimBlocks nr bs bs'
  | _, _ => false

/-- The check of cutting blocks after calls to functions that never return, from `f` to `f'`. -/
def checkTrimH (nr : String → Bool) (f f' : H.HFunc) : Bool :=
  f'.name == f.name && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
    trimBlocks nr f.blocks f'.blocks

end Fe.Sonatina.Cfg
