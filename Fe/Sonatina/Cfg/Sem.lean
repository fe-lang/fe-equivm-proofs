import Fe.Sonatina.Cfg.Syntax
import Fe.Sonatina.Steps.Run

/-!
# The shared relational semantics of control flow (`s3/slice2/SHARED.md` §1.4)

A `Lang Y` gives a syntax `Y` its meaning: values `V`, states `St`, halting outcomes `H`, how an
operand evaluates and values bind, a relation for a statement that is not a call and one for a
terminator (relations, so that a statement may choose, as H's allocations do), and the halting
outcomes that excuse anything (`Excuse`: H's `ub` and `exhausted`; none for the machine IR).

The oracle form runs one function with its calls answered by a relation `C` (`ExecBodyO`,
`OneBlock`, `ExecBlocksO`, `ExecFuncO`): the per-function statements of every step kind fix `C`,
as link 4's do with an oracle.  None of these is mutual, so each is proved about by plain
induction.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

/-- How a statement ends. -/
inductive SRes (V St H : Type) where
  | ok (vals : List V) (st : St)
  | halt (h : H)

/-- How a terminator ends a block. -/
inductive TRes (V St H : Type) where
  | goto (d : Nat) (st : St)
  | ret (vals : List V) (st : St)
  | halt (h : H)

/-- How a run of statements ends. -/
inductive BOut (V St H : Type) where
  | cont (env : Std.TreeMap Nat V) (st : St)
  | halt (h : H)

/-- How a run of a function ends. -/
inductive FOut (V St H : Type) where
  | ret (vals : List V) (st : St)
  | halt (h : H)

variable {F B S T : Type} {Y : Syn F B S T}

/-- The meaning of a syntax. -/
structure Lang (Y : Syn F B S T) where
  V : Type
  St : Type
  H : Type
  evalOp : Std.TreeMap Nat V → Operand → Option V
  bindV : Std.TreeMap Nat V → List (Nat × Ty) → List V → Option (Std.TreeMap Nat V)
  /-- A statement other than a call. -/
  stmt : Std.TreeMap Nat V → St → S → SRes V St H → Prop
  term : Std.TreeMap Nat V → St → T → TRes V St H → Prop
  /-- The halting outcomes that excuse any behaviour of a refining program. -/
  Excuse : H → Prop

namespace Lang

variable (L : Lang Y)

abbrev Env := Std.TreeMap Nat L.V
abbrev FO := FOut L.V L.St L.H
abbrev BO := BOut L.V L.St L.H
/-- A block state: environment, the block entered from, the block, the state. -/
abbrev BState := L.Env × Option Nat × Nat × L.St

/-- Enter block `b` from `prev`: each phi takes its operand for `prev`, all bound at once. -/
def enter (env : L.Env) (prev : Option Nat) (b : B) : Option L.Env :=
  ((Y.phis b).mapM fun φ => prev >>= Steps.inc φ >>= L.evalOp env) >>= fun vals =>
    L.bindV env ((Y.phis b).map fun φ => (φ.dst, φ.ty)) vals

end Lang

/-- Calls as a relation: callee, arguments, state, how the call ends. -/
abbrev CallRel (L : Lang Y) := String → List L.V → L.St → L.FO → Prop

/-- Statements of one function, calls answered by `C`. -/
inductive ExecBodyO (L : Lang Y) (C : CallRel L) : L.Env → List S → L.St → L.BO → Prop
  | nil {env st} : ExecBodyO L C env [] st (.cont env st)
  | step {env env' s rest st st' vs o} (h : L.stmt env st s (.ok vs st'))
      (hb : L.bindV env (Y.dsts s) vs = some env') (hr : ExecBodyO L C env' rest st' o) :
      ExecBodyO L C env (s :: rest) st o
  | halt {env s rest st x} (h : L.stmt env st s (.halt x)) : ExecBodyO L C env (s :: rest) st (.halt x)
  | call {env env' s rest st st' g as vs rs o} (hs : Y.call? s = some (g, as))
      (ha : as.mapM (L.evalOp env) = some vs) (hc : C g vs st (.ret rs st'))
      (hb : L.bindV env (Y.dsts s) rs = some env') (hr : ExecBodyO L C env' rest st' o) :
      ExecBodyO L C env (s :: rest) st o
  | callHalt {env s rest st g as vs x} (hs : Y.call? s = some (g, as))
      (ha : as.mapM (L.evalOp env) = some vs) (hc : C g vs st (.halt x)) :
      ExecBodyO L C env (s :: rest) st (.halt x)

/-- Where one block goes: on to a block state, or out of the function. -/
inductive Next (L : Lang Y) where
  | next (s : L.BState)
  | done (o : L.FO)

/-- One block of `f`, calls answered by `C`. -/
inductive OneBlock (L : Lang Y) (C : CallRel L) (f : F) : L.BState → Next L → Prop
  | goto {env env₁ env₂ prev id st st₂ st₃ b d} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBodyO L C env₁ (Y.body b) st (.cont env₂ st₂))
      (ht : L.term env₂ st₂ (Y.term b) (.goto d st₃)) :
      OneBlock L C f (env, prev, id, st) (.next (env₂, some id, d, st₃))
  | ret {env env₁ env₂ prev id st st₂ st₃ b vs} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBodyO L C env₁ (Y.body b) st (.cont env₂ st₂))
      (ht : L.term env₂ st₂ (Y.term b) (.ret vs st₃)) :
      OneBlock L C f (env, prev, id, st) (.done (.ret vs st₃))
  | halt {env env₁ env₂ prev id st st₂ b x} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBodyO L C env₁ (Y.body b) st (.cont env₂ st₂))
      (ht : L.term env₂ st₂ (Y.term b) (.halt x)) :
      OneBlock L C f (env, prev, id, st) (.done (.halt x))
  | bodyHalt {env env₁ prev id st b x} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBodyO L C env₁ (Y.body b) st (.halt x)) :
      OneBlock L C f (env, prev, id, st) (.done (.halt x))

/-- `f` from a block state, block by block, calls answered by `C`. -/
inductive ExecBlocksO (L : Lang Y) (C : CallRel L) (f : F) : L.BState → L.FO → Prop
  | next {s t o} (h : OneBlock L C f s (.next t)) (hr : ExecBlocksO L C f t o) : ExecBlocksO L C f s o
  | done {s o} (h : OneBlock L C f s (.done o)) : ExecBlocksO L C f s o

/-- `f` on `args` from state `st`, from its first block, calls answered by `C`. -/
def ExecFuncO (L : Lang Y) (C : CallRel L) (f : F) (args : List L.V) (st : L.St) (o : L.FO) :
    Prop :=
  ∃ e env, (Y.blocks f).head? = some e ∧ L.bindV {} (Y.params f) args = some env ∧
    ExecBlocksO L C f (env, none, Y.bid e, st) o

end Fe.Sonatina.Cfg
