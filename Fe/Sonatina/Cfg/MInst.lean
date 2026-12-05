import Fe.Sonatina.Cfg.Sem
import Fe.Sonatina.Steps.Oracle

/-!
# The machine IR as an instance (`s3/slice2/SHARED.md` §1.6)

`mSyn` reads the machine IR's syntax; `MLang c I` is its semantics at the context `c` and the
execution environment `I`: a statement that is not a call runs `runInst`, a terminator `runTerm`,
each as the relation "its run from this world ends so" (a run that does not end, `stuck`
included, relates to nothing).  No outcome excuses (`Excuse := False`).
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.Steps

/-- The machine IR's control-flow syntax. -/
def mSyn : Syn Func Block Stmt Term where
  name := Func.name
  params := Func.params
  blocks := Func.blocks
  bid := Block.id
  phis := Block.phis
  body := Block.body
  term := Block.term
  dsts := Stmt.dsts
  call? := fun s => match s.inst with
    | .call g as => some (g, as)
    | _ => none
  succs := Term.succs
  jumpTo := fun t k => match t with
    | .jump d => k d
    | _ => false
  termRel := termRel

theorem mSyn_block? (f : Func) (id : Nat) : mSyn.block? f id = f.block? id := rfl

/-- The machine IR's binding, as an option: `bind` (`Interp.lean`) is it, lifted. -/
def mBind (env : Env) (dsts : List (Nat × Ty)) (vals : List Val) : Option Env :=
  if dsts.length == vals.length then some ((dsts.zip vals).foldl bindStep env) else none

/-- A statement's run, as the relation's result. -/
def mSRes : Except (Exit World) (List Val × World) → SRes Val World (Exit World)
  | .ok (vs, w) => .ok vs w
  | .error e => .halt e

/-- A terminator's run, as the relation's result. -/
def mTRes : Except (Exit World) (Steps.Next × World) → TRes Val World (Exit World)
  | .ok (.goto _ d, w) => .goto d w
  | .ok (.done vs, w) => .ret vs w
  | .error e => .halt e

/-- The machine IR's semantics at context `c` and execution environment `I`. -/
abbrev MLang (c : Ctx) (I : ExecutionEnv) : Lang mSyn where
  V := Val
  St := World
  H := Exit World
  evalOp := opVal
  bindV := mBind
  stmt := fun env w s r => ∃ x, (runInst c env s.inst).exec I w = some x ∧ mSRes x = r
  term := fun env w t r => ∃ x, (runTerm env t).exec I w = some x ∧ mTRes x = r
  Excuse := fun _ => False

theorem MLang_enter (c : Ctx) (I : ExecutionEnv) (env : Env) (prev : Option Nat) (b : Block) :
    (MLang c I).enter env prev b = enterOpt env prev b := rfl

end Fe.Sonatina.Cfg
