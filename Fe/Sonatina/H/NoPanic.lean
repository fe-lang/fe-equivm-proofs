import Fe.Sonatina.H.Sem
import Fe.Sonatina.Spill

/-!
# H never ends a run in a panic

The exits of a run of H come from `stepInst`'s model library operations and its static
violations, and from `stepTerm`'s terminals.  The model library's operations the interpreter
runs never panic (`NoPanic`, `Spill.lean`); the static violations are `static`, `oob` and `trap`.
So no run of the runtime or of the constructor ends in `.ends (.error (.panic c))`
(`Object.runtime_noPanic`, `Object.deploy_noPanic`).  The spill route needs it: the spilled
machine IR can panic (`spillClobbered`) where H cannot, so a machine panic must be excused by `ub`.

An instruction or terminator H gains costs one line here at most: `np_ires` proves
`(stepInst c I env st i).NP` and `(stepTerm I env st t).NP` by splitting the match and closing
each leaf with `trivial`, `liftFe_np` and the library lemmas it lists; a model library operation
it does not list takes one more alternative there.  A new rule of `ExecBody`, `ExecBlocks` or
`ExecFunc` takes one arm in the three mutual theorems.
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina

/-- An instruction's result is not an exit by a panic. -/
def IRes.NP : IRes → Prop
  | .exit e => ∀ c, e ≠ .panic c
  | _ => True

/-- A terminator's result is not a halt by a panic. -/
def Outcome.NP : Outcome → Prop
  | .ends (.error (.panic _)) => False
  | _ => True

def TRes.NP : TRes → Prop
  | .halt o => o.NP
  | _ => True

def BOut.NP : BOut → Prop
  | .halt o => o.NP
  | _ => True

def FOut.NP : FOut → Prop
  | .halt o => o.NP
  | _ => True

theorem liftFe_np {α : Type} (I : ExecutionEnv) (st : State) (m : FeM α) (k : α → State → IRes)
    (hm : NoPanic m) (hk : ∀ a st', (k a st').NP) : (liftFe I st m k).NP := by
  unfold liftFe
  split
  · trivial
  · next e h => exact fun c he => hm I st.world c (by rw [h, he])
  · next a w h => exact hk a _

theorem Outcome.np_exit {e : Exit World} (h : ∀ c, e ≠ .panic c) : (Outcome.ends (.error e)).NP := by
  cases e <;> first | exact trivial | exact (h _ rfl).elim

theorem np_halt_of_exec {α : Type} {m : FeM α} (hm : NoPanic m) {I : ExecutionEnv} {w : World}
    {e : Exit World} (h : m.exec I w = some (.error e)) : (TRes.halt (.ends (.error e))).NP :=
  Outcome.np_exit fun c he => hm I w c (by rw [h, he])

theorem noPanic_messageCore (g : UInt256) (s r t : AccountAddress) (v v' : UInt256)
    (inp : ByteArray) (p : Bool) : NoPanic (messageCore g s r t v v' inp p) := by
  unfold messageCore; no_panic; exact noPanic_next

theorem noPanic_createCore (salt : Option ByteArray) (v : UInt256) (init : ByteArray) :
    NoPanic (createCore salt v init) := by
  unfold createCore; no_panic; exact noPanic_next

/-- The leaves of `np_ires`: what closes a goal without splitting it. -/
macro "np_leaf" : tactic => `(tactic| first
  | (simp only [IRes.NP, TRes.NP, Outcome.NP, reduceCtorEq, ne_eq, not_false_eq_true,
      implies_true]; done)
  | exact trivial
  | exact noPanic_evmRun _ _
  | exact noPanic_emit _ _
  | exact noPanic_createCore _ _ _
  | exact noPanic_selfdestruct _
  | exact np_halt_of_exec (noPanic_selfdestruct _) ‹_›
  | exact NoPanic.bind NoPanic.read fun _ => noPanic_messageCore _ _ _ _ _ _ _ _)

theorem evmH_np (I : ExecutionEnv) (st : State) (op : EvmOp) (args : List Val) :
    (evmH I st op args).NP := by
  unfold evmH
  dsimp only
  repeat' first
    | np_leaf
    | refine liftFe_np _ _ _ _ ?_ (fun _ _ => ?_)
    | split

/-- Prove `(stepInst ..).NP` or `(stepTerm ..).NP`: split the matches and close each leaf. -/
macro "np_ires" : tactic => `(tactic| repeat' first
  | exact evmH_np _ _ _ _
  | np_leaf
  | refine liftFe_np _ _ _ _ ?_ (fun _ _ => ?_)
  | split)

set_option maxHeartbeats 1000000 in
theorem stepInst_np (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (i : HInst) :
    (stepInst c I env st i).NP := by
  unfold stepInst
  dsimp only
  np_ires

theorem stepTerm_np (I : ExecutionEnv) (env : HEnv) (st : State) (t : HTerm) :
    (stepTerm I env st t).NP := by
  unfold stepTerm
  dsimp only
  np_ires

mutual

theorem ExecBody.np {P : HSection} {I : ExecutionEnv} {env : HEnv} {ss : List HStmt} {st : State}
    {o : BOut} (h : ExecBody P I env ss st o) : o.NP :=
  match h with
  | .nil => trivial
  | .step _ _ hr => ExecBody.np hr
  | .exit (s := s) hi => by
    have := stepInst_np P.ctx I env st s.inst
    rw [hi] at this
    exact Outcome.np_exit this
  | .ub _ => trivial
  | .alloca _ _ _ _ _ hr => ExecBody.np hr
  | .objAlloc _ _ _ _ _ hr => ExecBody.np hr
  | .malloc _ _ _ _ _ _ _ hr => ExecBody.np hr
  | .exhausted .. => trivial
  | .call _ _ _ _ hr => ExecBody.np hr
  | .callHalt _ _ hc => ExecFunc.np hc

theorem ExecBlocks.np {P : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {prev : Option Nat} {id : Nat} {st : State} {o : FOut} (h : ExecBlocks P I f env prev id st o) :
    o.NP :=
  match h with
  | .goto _ _ _ _ hr => ExecBlocks.np hr
  | .ret .. => trivial
  | .halt (b := b) (env₂ := env₂) (st₂ := st₂) _ _ _ ht => by
    have := stepTerm_np I env₂ st₂ b.term
    rw [ht] at this
    exact this
  | .bodyHalt _ _ hbody => ExecBody.np hbody

theorem ExecFunc.np {P : HSection} {I : ExecutionEnv} {name : String} {args : List Val}
    {st : State} {o : FOut} (h : ExecFunc P I name args st o) : o.NP :=
  match h with
  | .mk _ _ _ hr => ExecBlocks.np hr

end

/-- No run of the runtime ends in a panic. -/
theorem Object.runtime_noPanic (h : Object) (I : ExecutionEnv) (w : World) (c : Nat) :
    ¬ h.Runtime I w (.ends (.error (.panic c))) := fun hr => ExecFunc.np hr

/-- No run of the constructor ends in a panic. -/
theorem Object.deploy_noPanic (h : Object) (args : ByteArray) (I : ExecutionEnv) (w : World)
    (c : Nat) : ¬ h.Deploy args I w (.ends (.error (.panic c))) := fun hr => ExecFunc.np hr

end Fe.Sonatina.H
