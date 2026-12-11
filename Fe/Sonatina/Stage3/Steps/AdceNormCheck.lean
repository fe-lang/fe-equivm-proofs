import Fe.Sonatina.Cfg.AdceNormCheck
import Fe.Sonatina.Stage3.Steps.PipeData
import Fe.Sonatina.Stage3.Steps.TunnelCheck

/-!
# AdceNorm step checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/AdceNorm.lean` so `EarlyCheck`
runs without importing `Cfg.AdceNorm` / `AdceVia` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.AdceNorm

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pass's output for it. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || Cfg.AdceNorm.checkFunc S'.module.structs S'.module.globals f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

/-- Why `finish` fails at `g`: the removal of the dead `alloca`s, or of the empty blocks. -/
def whyFinish (structs : List (String × List Ty)) (f' g : HFunc) : Option String :=
  if Cfg.AdceNorm.hasDeadAlloc g f' then
    let t := Cfg.AdceNorm.plus g f'
    ((Cfg.AdceAlloc.whyFunc structs t f').map fun w => s!"allocas: {w}") <|>
      ((Tunnel.whyFunc g t).map fun (c, d) => s!"blocks: {c} ({d})")
  else (Tunnel.whyFunc g f').map fun (c, d) => s!"blocks: {c} ({d})"

/-- Why `Cfg.AdceNorm.go` fails: the first hop that is refused, or why the rounds end where they do. -/
def whyGo (structs : List (String × List Ty)) (globals : List HGlobal) (f' : HFunc) :
    Nat → HFunc → Option String
  | 0, _ => some "rounds: the pass needs more rounds than the function has blocks"
  | n + 1, g =>
    match Cfg.AdceNorm.collapseStep? g f' with
    | some c => ((Cfg.Collapse.whyFunc g c).map fun w => s!"collapse: {w}") <|> whyGo structs globals f' n c
    | none =>
      match Cfg.AdceNorm.deadStep? g f' with
      | some d => ((Cfg.AdceH.whyFunc structs globals g d).map fun w => s!"statements: {w}") <|>
          whyGo structs globals f' n d
      | none =>
        (g.blocks.findSome? fun b =>
          if Cfg.AdceNorm.isBranchTerm b.term && Cfg.AdceNorm.collapseHint f' b &&
              (Cfg.AdceNorm.collapseTo g f' b).isNone then
            some s!"block {b.id}: a branch the pass collapsed has targets that do not end at one block"
          else none) <|> whyFinish structs f' g

/-- Why `Cfg.AdceNorm.checkFunc` fails on `(f, f')`. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  whyGo structs globals f' (2 * f.blocks.length + 3) f

end Fe.Sonatina.Stage3.Place.AdceNorm
