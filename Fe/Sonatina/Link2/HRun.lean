import Fe.Sonatina.Link2.FuncSim
import Fe.Sonatina.H.Run
import Fe.Sonatina.H.OfModule

/-!
# Runs of H by cases, and runs of the specification by binds (`s4/link2/POC-PLAN.md` §3.4 B, tip T3)

What the entry templates (`Link2/EntryInit.lean`, `Link2/EntryRuntime.lean`) take apart and put together:

- H: a block with no phi, a block with no phi and no instruction, a first instruction that is not one the relation runs
  itself, a first instruction that is a call (tip T0's lemmas, moved here from its hand proof); a function from its
  first block.
- The specification: a bind whose first part returns or exits, as `Fe.M.exec` of the run from interpreter state `s`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM

/-! ## H -/

section H

open Fe.Sonatina Fe.Sonatina.H

variable {P : HSection} {I : ExecutionEnv}

/-- The runs of a block with no phis. -/
theorem blocks_noPhis {f : HFunc} {env : HEnv} {prev : Option Nat} {id : Nat} {st : H.State} {o : FOut}
    {b : HBlock} (hb : f.block? id = some b) (hp : b.phis = []) (h : ExecBlocks P I f env prev id st o) :
    (∃ env₂ st₂ d, ExecBody P I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .goto d ∧ ExecBlocks P I f env₂ (some id) d st₂ o) ∨
      (∃ env₂ st₂ vals, ExecBody P I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .ret vals ∧ o = .ret vals st₂) ∨
      (∃ env₂ st₂ out, ExecBody P I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .halt out ∧ o = .halt out) ∨
      (∃ out, ExecBody P I env b.body st (.halt out) ∧ o = .halt out) := by
  cases h with
  | goto hb' he hbody ht hr =>
    rw [hb] at hb'; cases hb'; rw [enter_noPhis hp] at he; cases he
    exact .inl ⟨_, _, _, hbody, ht, hr⟩
  | ret hb' he hbody ht =>
    rw [hb] at hb'; cases hb'; rw [enter_noPhis hp] at he; cases he
    exact .inr (.inl ⟨_, _, _, hbody, ht, rfl⟩)
  | halt hb' he hbody ht =>
    rw [hb] at hb'; cases hb'; rw [enter_noPhis hp] at he; cases he
    exact .inr (.inr (.inl ⟨_, _, _, hbody, ht, rfl⟩))
  | bodyHalt hb' he hbody =>
    rw [hb] at hb'; cases hb'; rw [enter_noPhis hp] at he; cases he
    exact .inr (.inr (.inr ⟨_, hbody, rfl⟩))

/-- The runs of a block with no phis and no statements. -/
theorem blocks_empty {f : HFunc} {env : HEnv} {prev : Option Nat} {id : Nat} {st : H.State} {o : FOut}
    {b : HBlock} (hb : f.block? id = some b) (hp : b.phis = []) (hbd : b.body = [])
    (h : ExecBlocks P I f env prev id st o) :
    (∃ d, stepTerm I env st b.term = .goto d ∧ ExecBlocks P I f env (some id) d st o) ∨
      (∃ vals, stepTerm I env st b.term = .ret vals ∧ o = .ret vals st) ∨
      (∃ out, stepTerm I env st b.term = .halt out ∧ o = .halt out) := by
  rcases blocks_noPhis hb hp h with ⟨_, _, d, hbody, ht, hr⟩ | ⟨_, _, vals, hbody, ht, ho⟩ |
      ⟨_, _, out, hbody, ht, ho⟩ | ⟨out, hbody, ho⟩ <;> rw [hbd] at hbody <;> cases hbody
  · exact .inl ⟨d, ht, hr⟩
  · exact .inr (.inl ⟨vals, ht, ho⟩)
  · exact .inr (.inr ⟨out, ht, ho⟩)

/-- A run of statements whose first the relation does not run itself (no allocation, no call). -/
theorem body_cons {env : HEnv} {s : HStmt} {rest : List HStmt} {st : H.State} {o : BOut}
    (hs : s.inst.special = Special.none) (h : ExecBody P I env (s :: rest) st o) :
    (∃ vals st' env', stepInst P.ctx I env st s.inst = .ok vals st' ∧
        bindVals P.module.structs env s.dsts vals = some env' ∧ ExecBody P I env' rest st' o) ∨
      (∃ e, stepInst P.ctx I env st s.inst = .exit e ∧ o = .halt (.ends (.error e))) ∨
      (stepInst P.ctx I env st s.inst = .ub ∧ o = .halt .ub) := by
  cases h with
  | step hi hb hr => exact .inl ⟨_, _, _, hi, hb, hr⟩
  | exit hi => exact .inr (.inl ⟨_, hi, rfl⟩)
  | ub hi => exact .inr (.inr ⟨hi, rfl⟩)
  | alloca hs' => rw [hs'] at hs; cases hs
  | objAlloc hs' => rw [hs'] at hs; cases hs
  | malloc hs' => rw [hs'] at hs; cases hs
  | exhausted hs' => rw [hs'] at hs; cases hs
  | call hs' => rw [hs'] at hs; cases hs
  | callHalt hs' => rw [hs'] at hs; cases hs

/-- A run of statements whose first is a call. -/
theorem body_call {env : HEnv} {dsts : List (Nat × Ty)} {callee : String} {args : List Operand}
    {rest : List HStmt} {st : H.State} {o : BOut}
    (h : ExecBody P I env (⟨dsts, .base (.call callee args)⟩ :: rest) st o) :
    (∃ vs vals st' env', args.mapM (evalOp env) = some vs ∧ ExecFunc P I callee vs st (.ret vals st') ∧
        bindVals P.module.structs env dsts vals = some env' ∧ ExecBody P I env' rest st' o) ∨
      (∃ vs out, args.mapM (evalOp env) = some vs ∧ ExecFunc P I callee vs st (.halt out) ∧
        o = .halt out) := by
  cases h with
  | step hi => simp [stepInst] at hi
  | exit hi => simp [stepInst] at hi
  | ub hi => simp [stepInst] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs
  | call hs ha hc hb hr => cases hs; exact .inl ⟨_, _, _, _, ha, hc, hb, hr⟩
  | callHalt hs ha hc => cases hs; exact .inr ⟨_, _, ha, hc, rfl⟩

/-- A run of a function from its first block. -/
theorem func_mk {name : String} {vs : List H.Val} {st : H.State} {o : FOut} {f : HFunc}
    (hf : P.module.func? name = some f) (h : ExecFunc P I name vs st o) :
    ∃ e env, f.blocks.head? = some e ∧ ExecBlocks P I f env none e.id st o := by
  cases h with
  | mk hf' he _ hr => rw [hf] at hf'; cases hf'; exact ⟨_, _, he, hr⟩

/-- Binding no values to no ids. -/
theorem bindVals_nil_iff {structs : List (String × List Ty)} {env env' : HEnv} {vals : List H.Val}
    (h : bindVals structs env [] vals = some env') : vals = [] ∧ env' = env := by
  unfold bindVals at h
  split at h
  · next hc =>
    cases h
    cases vals with
    | nil => exact ⟨rfl, rfl⟩
    | cons => simp at hc
  · cases h

end H

/-! ## The specification: binds of runs from interpreter state `s` -/

section Spec

open Fe.IR Fe.Sem

variable {α β : Type} {I : ExecutionEnv}

/-- A bind whose first part goes on: the rest from where it left. -/
theorem exec_bind_ok {m : InterpM Env World α} {k : α → InterpM Env World β} {s : InterpState} {w : World}
    {a : α} {s' : InterpState} {w' : World} (h : ((m.run s).run).exec I w = some (.ok (.ok (a, s'), w'))) :
    (((m >>= k).run s).run).exec I w = (((k a).run s').run).exec I w' := by
  rw [go_bind, Fe.M.exec_bind, h]

/-- A bind whose first part ends the run with an exit. -/
theorem exec_bind_exit {m : InterpM Env World α} {k : α → InterpM Env World β} {s : InterpState} {w : World}
    {e : Exit World} (h : ((m.run s).run).exec I w = some (.error e)) :
    (((m >>= k).run s).run).exec I w = some (.error e) := by
  rw [go_bind, Fe.M.exec_bind, h]

/-- A host operation, as an interpreter computation. -/
theorem exec_liftHost {m : FeM α} {s : InterpState} {w : World} :
    (((liftHost m : InterpM Env World α).run s).run).exec I w =
      match m.exec I w with
      | some (.ok (a, w')) => some (.ok (.ok (a, s), w'))
      | some (.error e) => some (.error e)
      | none => none := by
  rw [go_liftHost, Fe.M.exec_bind]
  rcases m.exec I w with _ | e | ⟨a, w'⟩ <;> rfl

end Spec

end Fe.Link2
