import Fe.Sonatina.Link2.Templates

/-!
# The slot templates (`s4/link2/POC-PLAN.md` §3.4: C6, C8, C9; tip T4c)

The statements of a body that read or write its roots beyond A1 and A2: a local slot promoted to SSA (C8), a load
through a view passed by value (C6), a view of the `Evm` root (C9).  `slotOk` checks one statement against the U
instructions that carry it (at most one), from the checker's state `Abs` before it to the one after it, like the other
templates (`tmplOk`, `Link2/Templates.lean`); the dispatcher `stmtOk` (`Link2/FuncSim.lean`) tries it after them.

What `funcSim` uses of it (the interface; the statements are fixed, the proofs are this file's):

- `slot0_sound`: a statement no U instruction carries, `Sim` of it;
- `slot1_sound`: a statement one U instruction carries, `Sim` of the instruction's run (`InstRun`: every instruction
  but a call);
- `slot1_noCall`: that instruction is no call.

Today `slotOk` accepts nothing.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HEnv HSection BOut)

/-- The slot templates: the statement `st` against the U instructions `seg` that carry it, from the checker's state `a`
    before it: the state after it, if a slot template accepts the pair. -/
def slotOk (_P : Program) (_b : Body) (_r : FnRec) (_a : Abs) (_st : Statement) (_seg : List HStmt) : Option Abs :=
  none

/-- A slot statement no U instruction carries: `Sim`. -/
theorem slot0_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement}
    {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}
    (hok : slotOk P b r a st [] = some a') (_hinv : Inv G s base P b r fr env a) (_hat : AtStmt fr blk st)
    (_hrel : StRel G s w hs) : Sim P host I base b r rest G s w fr a' 1 (.cont env hs) := by
  cases hok

/-- A slot statement one U instruction carries: `Sim` of the instruction's run. -/
theorem slot1_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {S : HSection} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {a a' : Abs} {blk : Block} {st : Statement} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : slotOk P b r a st [i] = some a') (_hinv : Inv G s base P b r fr env a) (_hat : AtStmt fr blk st)
    (_hrel : StRel G s w hs) (_hrun : InstRun S I env hs i o) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 o := by
  cases hok

/-- A slot statement one U instruction carries: no call. -/
theorem slot1_noCall {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement} {i : HStmt}
    (hok : slotOk P b r a st [i] = some a') (_g : String) (_ops : List Fe.Sonatina.Operand) :
    i.inst ≠ .base (.call _g _ops) := by
  cases hok

end Fe.Link2
