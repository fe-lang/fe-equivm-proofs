import Fe.Sonatina.Link2.HeapSim

/-!
# A run of blocks, from inside a block

`RestRun` is the run of what is left of a U block and of what follows, which the walk of the heap tier takes apart
instruction by instruction: `RestRun.seg`, `RestRun.call` and `RestRun.nil`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection BOut FOut stepTerm bindVals evalOp ExecBody
  ExecBlocks ExecFunc)

/-- An instruction that calls no function. -/
def noCall (i : HStmt) : Bool := match i.inst with
  | .base (.call ..) => false
  | _ => true

/-! ## The run from inside a block -/

/-- The run of the instructions `is` and the terminator `tm` left of block `u`, and of what follows. -/
inductive RestRun (S : HSection) (I : ExecutionEnv) (f : HFunc) (u : Nat) (tm : HTerm) (env : HEnv)
    (is : List HStmt) (hs : Fe.Sonatina.H.State) : FOut → Prop
  | goto {env₂ : HEnv} {hs₂ : Fe.Sonatina.H.State} {dest : Nat} {o : FOut}
      (hbody : ExecBody S I env is hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ tm = .goto dest)
      (hr : ExecBlocks S I f env₂ (some u) dest hs₂ o) : RestRun S I f u tm env is hs o
  | ret {env₂ : HEnv} {hs₂ : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val}
      (hbody : ExecBody S I env is hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ tm = .ret vals) :
      RestRun S I f u tm env is hs (.ret vals hs₂)
  | halt {env₂ : HEnv} {hs₂ : Fe.Sonatina.H.State} {o : Fe.Sonatina.H.Outcome}
      (hbody : ExecBody S I env is hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ tm = .halt o) :
      RestRun S I f u tm env is hs (.halt o)
  | bodyHalt {o : Fe.Sonatina.H.Outcome} (hbody : ExecBody S I env is hs (.halt o)) :
      RestRun S I f u tm env is hs (.halt o)

section Run

variable {S : HSection} {I : ExecutionEnv} {f : HFunc} {u : Nat} {tm : HTerm} {env : HEnv} {is : List HStmt}
  {hs : Fe.Sonatina.H.State} {o : FOut}

/-- A run of blocks, from inside its first. -/
theorem RestRun.of_blocks {prev : Option Nat} {id : Nat} (h : ExecBlocks S I f env prev id hs o) :
    ∃ b env₁, f.block? id = some b ∧ Fe.Sonatina.H.enter S.module.structs env prev b = some env₁ ∧
      RestRun S I f id b.term env₁ b.body hs o := by
  cases h with
  | goto hb he hbody ht hr => exact ⟨_, _, hb, he, .goto hbody ht hr⟩
  | ret hb he hbody ht => exact ⟨_, _, hb, he, .ret hbody ht⟩
  | halt hb he hbody ht => exact ⟨_, _, hb, he, .halt hbody ht⟩
  | bodyHalt hb he hbody => exact ⟨_, _, hb, he, .bodyHalt hbody⟩

/-- At the terminator. -/
theorem RestRun.nil (h : RestRun S I f u tm env [] hs o) :
    (∃ dest, stepTerm I env hs tm = .goto dest ∧ ExecBlocks S I f env (some u) dest hs o) ∨
      (∃ vals, stepTerm I env hs tm = .ret vals ∧ o = .ret vals hs) ∨
      ∃ out, stepTerm I env hs tm = .halt out ∧ o = .halt out := by
  cases h with
  | goto hbody ht hr => cases hbody; exact .inl ⟨_, ht, hr⟩
  | ret hbody ht => cases hbody; exact .inr (.inl ⟨_, ht, rfl⟩)
  | halt hbody ht => cases hbody; exact .inr (.inr ⟨_, ht, rfl⟩)
  | bodyHalt hbody => cases hbody

/-- Instructions with no call taken off a run. -/
theorem RestRun.seg {seg : List HStmt} (hc : seg.all noCall = true) (h : RestRun S I f u tm env (seg ++ is) hs o) :
    (∃ env₁ hs₁, SegRun S I env seg hs (.cont env₁ hs₁) ∧ RestRun S I f u tm env₁ is hs₁ o) ∨
      ∃ out, o = .halt out ∧ SegRun S I env seg hs (.halt out) := by
  have hc' : ∀ i ∈ seg, ∀ g ops, i.inst ≠ .base (.call g ops) := fun i hi g ops he => by
    have := List.all_eq_true.mp hc i hi
    simp [noCall, he] at this
  cases h with
  | goto hbody ht hr =>
    rcases SegRun.of_execBody hc' hbody with ⟨env₁, hs₁, h1, h2⟩ | ⟨out, h1, -⟩
    · exact .inl ⟨env₁, hs₁, h1, .goto h2 ht hr⟩
    · cases h1
  | ret hbody ht =>
    rcases SegRun.of_execBody hc' hbody with ⟨env₁, hs₁, h1, h2⟩ | ⟨out, h1, -⟩
    · exact .inl ⟨env₁, hs₁, h1, .ret h2 ht⟩
    · cases h1
  | halt hbody ht =>
    rcases SegRun.of_execBody hc' hbody with ⟨env₁, hs₁, h1, h2⟩ | ⟨out, h1, -⟩
    · exact .inl ⟨env₁, hs₁, h1, .halt h2 ht⟩
    · cases h1
  | bodyHalt hbody =>
    rcases SegRun.of_execBody hc' hbody with ⟨env₁, hs₁, h1, h2⟩ | ⟨out, h1, h2⟩
    · exact .inl ⟨env₁, hs₁, h1, .bodyHalt h2⟩
    · cases h1
      exact .inr ⟨_, rfl, h2⟩

/-- A call taken off a body's run. -/
theorem execBody_call {i : HStmt} {g : String} {ops : List Fe.Sonatina.Operand} {o : BOut}
    (hi : i.inst = .base (.call g ops)) (h : ExecBody S I env (i :: is) hs o) :
    ∃ vs, ops.mapM (evalOp env) = some vs ∧
      ((∃ vals hs₁ env₁, ExecFunc S I g vs hs (.ret vals hs₁) ∧
          bindVals S.module.structs env i.dsts vals = some env₁ ∧ ExecBody S I env₁ is hs₁ o) ∨
        ∃ out, o = .halt out ∧ ExecFunc S I g vs hs (.halt out)) := by
  cases h with
  | step hi' hb hr => rw [hi] at hi'; simp [Fe.Sonatina.H.stepInst] at hi'
  | exit hi' => rw [hi] at hi'; simp [Fe.Sonatina.H.stepInst] at hi'
  | ub hi' => rw [hi] at hi'; simp [Fe.Sonatina.H.stepInst] at hi'
  | alloca h1 => rw [hi] at h1; cases h1
  | objAlloc h1 => rw [hi] at h1; cases h1
  | malloc h1 => rw [hi] at h1; cases h1
  | exhausted h1 => rw [hi] at h1; cases h1
  | call h1 h2 h3 h4 hr =>
    rw [hi] at h1
    cases h1
    exact ⟨_, h2, .inl ⟨_, _, _, h3, h4, hr⟩⟩
  | callHalt h1 h2 h3 =>
    rw [hi] at h1
    cases h1
    exact ⟨_, h2, .inr ⟨_, rfl, h3⟩⟩

/-- A call taken off a run. -/
theorem RestRun.call {i : HStmt} (hc : noCall i = false) (h : RestRun S I f u tm env (i :: is) hs o) :
    ∃ g ops vs, i.inst = .base (.call g ops) ∧ ops.mapM (evalOp env) = some vs ∧
      ((∃ vals hs₁ env₁, ExecFunc S I g vs hs (.ret vals hs₁) ∧
          bindVals S.module.structs env i.dsts vals = some env₁ ∧ RestRun S I f u tm env₁ is hs₁ o) ∨
        ∃ out, o = .halt out ∧ ExecFunc S I g vs hs (.halt out)) := by
  obtain ⟨g, ops, hi⟩ : ∃ g ops, i.inst = .base (.call g ops) := by
    unfold noCall at hc
    split at hc
    · next g ops h => exact ⟨g, ops, h⟩
    · cases hc
  cases h with
  | goto hbody ht hr =>
    obtain ⟨vs, h1, ⟨vals, hs₁, env₁, h2, h3, h4⟩ | ⟨out, h2, -⟩⟩ := execBody_call hi hbody
    · exact ⟨g, ops, vs, hi, h1, .inl ⟨vals, hs₁, env₁, h2, h3, .goto h4 ht hr⟩⟩
    · cases h2
  | ret hbody ht =>
    obtain ⟨vs, h1, ⟨vals, hs₁, env₁, h2, h3, h4⟩ | ⟨out, h2, -⟩⟩ := execBody_call hi hbody
    · exact ⟨g, ops, vs, hi, h1, .inl ⟨vals, hs₁, env₁, h2, h3, .ret h4 ht⟩⟩
    · cases h2
  | halt hbody ht =>
    obtain ⟨vs, h1, ⟨vals, hs₁, env₁, h2, h3, h4⟩ | ⟨out, h2, -⟩⟩ := execBody_call hi hbody
    · exact ⟨g, ops, vs, hi, h1, .inl ⟨vals, hs₁, env₁, h2, h3, .halt h4 ht⟩⟩
    · cases h2
  | bodyHalt hbody =>
    obtain ⟨vs, h1, ⟨vals, hs₁, env₁, h2, h3, h4⟩ | ⟨out, h2, h3⟩⟩ := execBody_call hi hbody
    · exact ⟨g, ops, vs, hi, h1, .inl ⟨vals, hs₁, env₁, h2, h3, .bodyHalt h4⟩⟩
    · cases h2
      exact ⟨g, ops, vs, hi, h1, .inr ⟨_, rfl, h3⟩⟩

theorem enter_noPhi {structs : List (String × List Fe.Sonatina.Ty)} {prev : Option Nat} {b : HBlock} {env₁ : HEnv}
    (hp : b.phis.isEmpty = true) (h : Fe.Sonatina.H.enter structs env prev b = some env₁) : env₁ = env := by
  rw [List.isEmpty_iff] at hp
  simp only [Fe.Sonatina.H.enter, hp, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    List.map_nil, bindVals, List.length_nil, BEq.rfl, List.zip_nil_left, List.all_nil, Bool.and_self, if_true,
    List.foldl_nil, Option.some.injEq] at h
  exact h.symm

end Run

end Fe.Link2
