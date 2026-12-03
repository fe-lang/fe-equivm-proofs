import Fe.Sonatina.Stage3.Place.SpillComm
import Fe.Sonatina.Stage3.Place.InstCall
import Fe.Sonatina.Stage3.Place.SpillProt

/-!
# Slice 1 against `ExecSp`: definitions (S-3)

`ExecSp` (`SpillExec.lean`) relates a function's runs to its calls' runs by a relation, where
`Sim.lean` runs the blocks by a fixpoint under an oracle.  The simulation (`SpillSim.lean`) is by
induction on the run's blocks and, for calls, on `ExecSp`.  This file fixes its vocabulary:

- `SzB`: the block run `ExecSpBlocks` with the number of blocks it goes on for, so that the
  induction on blocks can use the runs a diamond's template skips over;
- `BTail`: the rest of a machine block from some statement on, and the blocks after it;
- `FRelSp`, `ArgRelSp`, `CallPSp`: the call contract against `ExecSp` runs.  A callee gets the
  live blocks that miss its footprint, and gives back those the caller had that are still live
  (and the heap blocks), so that no live block meets the reserve of the function that runs.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-! ## Block runs with their lengths -/

/-- A run of function `f`'s blocks from block `id`, as `ExecSpBlocks`, that goes on through `n`
    further blocks. -/
inductive SzB (E : SpEnv) (Cl : CallRel) (f : Func) (inh : List Nat) :
    Env → Option Nat → Nat → World → Except (Exit World) (List Val × World) → Nat → Prop
  | goto {env env₁ env₂ : Env} {prev : Option Nat} {id dest : Nat} {w w₂ : World} {b : Block}
      {out : Except (Exit World) (List Val × World)} {n : Nat}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hbody : ExecSpBody E Cl f.name inh env₁ b.body w (.ok (env₂, w₂)))
      (ht : (runTerm env₂ b.term).exec E.I w₂ = some (.ok (.goto env₂ dest, w₂)))
      (h : SzB E Cl f inh env₂ (some id) dest w₂ out n) : SzB E Cl f inh env prev id w out (n + 1)
  | done {env env₁ env₂ : Env} {prev : Option Nat} {id : Nat} {w w₂ : World} {b : Block}
      {vals : List Val}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hbody : ExecSpBody E Cl f.name inh env₁ b.body w (.ok (env₂, w₂)))
      (ht : (runTerm env₂ b.term).exec E.I w₂ = some (.ok (.done vals, w₂))) :
      SzB E Cl f inh env prev id w (.ok (vals, w₂)) 0
  | termExit {env env₁ env₂ : Env} {prev : Option Nat} {id : Nat} {w w₂ : World} {b : Block}
      {e : Exit World}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hbody : ExecSpBody E Cl f.name inh env₁ b.body w (.ok (env₂, w₂)))
      (ht : (runTerm env₂ b.term).exec E.I w₂ = some (.error e)) :
      SzB E Cl f inh env prev id w (.error e) 0
  | bodyExit {env env₁ : Env} {prev : Option Nat} {id : Nat} {w : World} {b : Block}
      {e : Exit World}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hbody : ExecSpBody E Cl f.name inh env₁ b.body w (.error e)) :
      SzB E Cl f inh env prev id w (.error e) 0

/-- Every run of the blocks has a length. -/
theorem ExecSpBlocks.toSz {E : SpEnv} {Cl : CallRel} {f : Func} {inh : List Nat} {env : Env}
    {prev : Option Nat} {id : Nat} {w : World} {out : Except (Exit World) (List Val × World)} :
    ExecSpBlocks E Cl f inh env prev id w out → ∃ n, SzB E Cl f inh env prev id w out n
  | .goto hb he hbody ht h =>
    let ⟨n, hn⟩ := ExecSpBlocks.toSz h
    ⟨n + 1, .goto hb he hbody ht hn⟩
  | .done hb he hbody ht => ⟨0, .done hb he hbody ht⟩
  | .termExit hb he hbody ht => ⟨0, .termExit hb he hbody ht⟩
  | .bodyExit hb he hbody => ⟨0, .bodyExit hb he hbody⟩

/-- The rest of machine block `mb` (block `mblk`) from its statements `ms`, run from `env` in
    world `w`: the statements end in an exit, or end, and the terminator ends the function or
    goes on to blocks with at most `n - 1` more blocks. -/
def BTail (E : SpEnv) (Cl : CallRel) (f : Func) (inh : List Nat) (mb : Nat) (mblk : Block)
    (ms : List Stmt) (env : Env) (w : World) (out : Except (Exit World) (List Val × World))
    (n : Nat) : Prop :=
  (∃ e, ExecSpBody E Cl f.name inh env ms w (.error e) ∧ out = .error e) ∨
  ∃ env₂ w₂, ExecSpBody E Cl f.name inh env ms w (.ok (env₂, w₂)) ∧
    ((∃ vals, (runTerm env₂ mblk.term).exec E.I w₂ = some (.ok (.done vals, w₂)) ∧
        out = .ok (vals, w₂)) ∨
      (∃ e, (runTerm env₂ mblk.term).exec E.I w₂ = some (.error e) ∧ out = .error e) ∨
      (∃ dest m, (runTerm env₂ mblk.term).exec E.I w₂ = some (.ok (.goto env₂ dest, w₂)) ∧
        SzB E Cl f inh env₂ (some mb) dest w₂ out m ∧ m < n))

/-- A run from the start of a block is a run of its statements. -/
theorem SzB.btail {E : SpEnv} {Cl : CallRel} {f : Func} {inh : List Nat} {env : Env}
    {prev : Option Nat} {id : Nat} {w : World} {out : Except (Exit World) (List Val × World)}
    {n : Nat} (h : SzB E Cl f inh env prev id w out n) :
    ∃ b env₁, f.block? id = some b ∧ (enter env prev b).exec E.I w = some (.ok (env₁, w)) ∧
      BTail E Cl f inh id b b.body env₁ w out (n + 1) := by
  cases h with
  | goto hb he hbody ht h =>
    exact ⟨_, _, hb, he, Or.inr ⟨_, _, hbody, Or.inr (Or.inr ⟨_, _, ht, h, by omega⟩)⟩⟩
  | done hb he hbody ht => exact ⟨_, _, hb, he, Or.inr ⟨_, _, hbody, Or.inl ⟨_, ht, rfl⟩⟩⟩
  | termExit hb he hbody ht =>
    exact ⟨_, _, hb, he, Or.inr ⟨_, _, hbody, Or.inr (Or.inl ⟨_, ht, rfl⟩)⟩⟩
  | bodyExit hb he hbody => exact ⟨_, _, hb, he, Or.inl ⟨_, hbody, rfl⟩⟩

/-! ## The call contract -/

section contract

variable (P : HSection) (I : Fe.EVM.Env) (S : SecFacts) (Dr : Derived)

/-- `FRel`, and the blocks of the ghost it returns are the heap blocks and those the caller had:
    the callee's own blocks are dropped. -/
def FRelSp (fn : Fn) (g : Ghost) (hst : H.State) (fo : FOut)
    (r : Except (Exit World) (List Val × World)) : Prop :=
  (∃ o, fo = .halt o ∧ Excuses o r) ∨
  ∃ vals w' valsH hst' g', r = .ok (vals, w') ∧ fo = .ret valsH hst' ∧ Inv S hst' w' g' ∧
    GhostLe fn.F.fpf g g' hst hst' ∧ RetRel S g' hst' (fn.dret Dr) fn.f.rets valsH vals ∧
    ∀ b, g'.live b → g'.heap b ∨ (b < hst.blocks.size ∧ g.live b)

/-- `Tail`, against `FRelSp`. -/
def TailSp (fn : Fn) (g₀ : Ghost) (hst₀ : H.State) (b : HBlock) (rest : List HStmt) (envH : HEnv)
    (hst : H.State) (r : Except (Exit World) (List Val × World)) : Prop :=
  ∃ ob, ExecBody P I envH rest hst ob ∧ match ob with
    | .halt o => Excuses o r
    | .cont env₂ st₂ => ∃ fo, TermRun P I fn.f b env₂ st₂ fo ∧ FRelSp S Dr fn g₀ hst₀ fo r

/-- `ArgRel`, and the pointers among the arguments are into heap blocks or blocks that miss the
    callee's footprint (rule S7). -/
def ArgRelSp (fn : Fn) (g : Ghost) (hst : H.State) (vs : List H.Val) (args : List Val) : Prop :=
  ArgRel S fn g hst vs args ∧ ∀ v ∈ vs, ∀ b o, v = .ptr b o →
    g.heap b ∨ (g.live b ∧ ∀ r ∈ fn.F.fpf, Disj r (g.rg hst b))

/-- The call contract against `ExecSp` runs: from related arguments and states, the callee's run
    that ends, with the words `inh` its callers protect, is matched by a run of H's. -/
def CallPSp (fns : Nat → Option Fn) : CallRel :=
  fun inh name args w r => ∀ kg fg, fns kg = some fg → fg.f.name = name →
    ∀ vs g hst, Inv S hst w g → InhOk S fg.F.fpf inh g hst → ArgRelSp S fg g hst vs args →
      ∃ fo, ExecFunc P I name vs hst fo ∧ FRelSp S Dr fg g hst fo r

end contract

theorem tail_blocks_sp {P : HSection} {I : Fe.EVM.Env} {S : SecFacts} {Dr : Derived} {fn : Fn}
    {g₀ : Ghost} {hst₀ : H.State} {b : HBlock} {envH envH₁ : HEnv} {pH : Option Nat}
    {hst : H.State} {r : Except (Exit World) (List Val × World)}
    (hb : fn.f.block? b.id = some b) (he : H.enter P.module.structs envH pH b = some envH₁)
    (ht : TailSp P I S Dr fn g₀ hst₀ b b.body envH₁ hst r) :
    ∃ fo, ExecBlocks P I fn.f envH pH b.id hst fo ∧ FRelSp S Dr fn g₀ hst₀ fo r := by
  obtain ⟨ob, hbody, hk⟩ := ht
  cases ob with
  | halt o => exact ⟨.halt o, .bodyHalt hb he hbody, Or.inl ⟨o, rfl, hk⟩⟩
  | cont env₂ st₂ =>
    obtain ⟨fo, hrun, hfr⟩ := hk
    rcases hrun with ⟨d, hd, hr⟩ | ⟨vals, hv, rfl⟩ | ⟨o, ho, rfl⟩
    · exact ⟨fo, .goto hb he hbody hd hr, hfr⟩
    · exact ⟨_, .ret hb he hbody hv, hfr⟩
    · exact ⟨_, .halt hb he hbody ho, hfr⟩

theorem tail_halt_sp {P : HSection} {I : Fe.EVM.Env} {S : SecFacts} {Dr : Derived} {fn : Fn}
    {g₀ : Ghost} {hst₀ : H.State} {b : HBlock} {envH : HEnv} {hst : H.State} {s : HStmt}
    {rest : List HStmt} {o : Outcome} {r : Except (Exit World) (List Val × World)}
    (hall : ∀ rest, ExecBody P I envH (s :: rest) hst (.halt o)) (hx : Excuses o r) :
    TailSp P I S Dr fn g₀ hst₀ b (s :: rest) envH hst r := ⟨.halt o, hall rest, hx⟩

theorem tail_step_sp {P : HSection} {I : Fe.EVM.Env} {S : SecFacts} {Dr : Derived} {fn : Fn}
    {g₀ : Ghost} {hst₀ : H.State} {b : HBlock} {envH envH' : HEnv} {hst hst' : H.State}
    {s : HStmt} {rest : List HStmt} {r : Except (Exit World) (List Val × World)}
    (hc : ∀ rest o, ExecBody P I envH' rest hst' o → ExecBody P I envH (s :: rest) hst o)
    (ht : TailSp P I S Dr fn g₀ hst₀ b rest envH' hst' r) :
    TailSp P I S Dr fn g₀ hst₀ b (s :: rest) envH hst r := by
  obtain ⟨ob, hbody, hk⟩ := ht
  exact ⟨ob, hc rest ob hbody, hk⟩

end Fe.Sonatina.Stage3.Place
