import Fe.Sonatina.Stage3.Place.SpillComm
import Fe.Sonatina.Stage3.Place.InstCall
import Fe.Sonatina.Stage3.Place.SpillProt

/-!
# Slice 1 against `ExecSp`: definitions (S-3)

`ExecSp` (`SpillExec.lean`) relates a function's runs to its calls' runs by a relation.  The
simulation (`SpillSim.lean`), the only one of the lowered module (a plain run is an `ExecSp` run
with no reserve, `Sound.lean`), is by induction on the run's blocks and, for calls, on `ExecSp`.
This file fixes its vocabulary:

- `SzB`: the block run `ExecSpBlocks` with the number of blocks it goes on for, so that the
  induction on blocks can use the runs a diamond's template skips over;
- `BTail`: the rest of a machine block from some statement on, and the blocks after it;
- `FRelSp`, `ArgRelSp`, `CallPSp`: the call contract against `ExecSp` runs.  A callee gets the
  live blocks that miss its footprint, and gives back those the caller had that are still live
  (and the heap blocks), so that no live block meets the reserve of the function that runs.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-- The oracle with no run: a template without a call runs the same under every oracle. -/
def Ostuck : Oracle := fun _ _ => stuck

/-! ## Block runs with their lengths -/

/-- A run of function `f`'s blocks from block `id`, as `ExecSpBlocks`, that goes on through `n`
    further blocks. -/
inductive SzB (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) :
    Env → Option Nat → Nat → World → Except (Exit World) (List Val × World) → Nat → Prop
  | goto {env env₁ env₂ : Env} {prev : Option Nat} {id dest : Nat} {w w₀ w₂ w₃ : World} {b : Block}
      {out : Except (Exit World) (List Val × World)} {n : Nat}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hs₀ : SlotHavoc E f.name inh w w₀)
      (hbody : ExecSpBody E Cl f.name inh true env₁ b.body w₀ (.ok (env₂, w₂)))
      (hs₂ : SlotHavoc E f.name inh w₂ w₃) (hsf : b.slotFree = false → w₃ = w₂)
      (ht : (runTerm env₂ b.term).exec E.I w₃ = some (.ok (.goto env₂ dest, w₃)))
      (h : SzB E Cl f inh env₂ (some id) dest w₃ out n) : SzB E Cl f inh env prev id w out (n + 1)
  | done {env env₁ env₂ : Env} {prev : Option Nat} {id : Nat} {w w₀ w₂ w₃ : World} {b : Block}
      {vals : List Val}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hs₀ : SlotHavoc E f.name inh w w₀)
      (hbody : ExecSpBody E Cl f.name inh true env₁ b.body w₀ (.ok (env₂, w₂)))
      (hs₂ : SlotHavoc E f.name inh w₂ w₃) (hsf : b.slotFree = false → w₃ = w₂)
      (ht : (runTerm env₂ b.term).exec E.I w₃ = some (.ok (.done vals, w₃))) :
      SzB E Cl f inh env prev id w (.ok (vals, w₃)) 0
  | termExit {env env₁ env₂ : Env} {prev : Option Nat} {id : Nat} {w w₀ w₂ w₃ : World} {b : Block}
      {e : Exit World}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hs₀ : SlotHavoc E f.name inh w w₀)
      (hbody : ExecSpBody E Cl f.name inh true env₁ b.body w₀ (.ok (env₂, w₂)))
      (hs₂ : SlotHavoc E f.name inh w₂ w₃) (hsf : b.slotFree = false → w₃ = w₂)
      (ht : (runTerm env₂ b.term).exec E.I w₃ = some (.error e)) :
      SzB E Cl f inh env prev id w (.error e) 0
  | bodyExit {env env₁ : Env} {prev : Option Nat} {id : Nat} {w w₀ : World} {b : Block}
      {e : Exit World}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hs₀ : SlotHavoc E f.name inh w w₀)
      (hbody : ExecSpBody E Cl f.name inh true env₁ b.body w₀ (.error e)) :
      SzB E Cl f inh env prev id w (.error e) 0

/-- Every run of the blocks has a length. -/
theorem ExecSpBlocks.toSz {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} {env : Env}
    {prev : Option Nat} {id : Nat} {w : World} {out : Except (Exit World) (List Val × World)} :
    ExecSpBlocks E Cl f inh env prev id w out → ∃ n, SzB E Cl f inh env prev id w out n
  | .goto hb he hs₀ hbody hs₂ hsf ht h =>
    let ⟨n, hn⟩ := ExecSpBlocks.toSz h
    ⟨n + 1, .goto hb he hs₀ hbody hs₂ hsf ht hn⟩
  | .done hb he hs₀ hbody hs₂ hsf ht => ⟨0, .done hb he hs₀ hbody hs₂ hsf ht⟩
  | .termExit hb he hs₀ hbody hs₂ hsf ht => ⟨0, .termExit hb he hs₀ hbody hs₂ hsf ht⟩
  | .bodyExit hb he hs₀ hbody => ⟨0, .bodyExit hb he hs₀ hbody⟩

/-- The rest of machine block `mb` (block `mblk`) from its statements `ms`, run from `env` in
    world `w` (`sl`: no statement of the block before `ms` writes below `64`): the statements end
    in an exit, or end, and the terminator, after a slot havoc where the block is `slotFree`, ends
    the function or goes on to blocks with at most `n - 1` more blocks. -/
def BTail (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) (sl : Bool) (mb : Nat)
    (mblk : Block) (ms : List Stmt) (env : Env) (w : World)
    (out : Except (Exit World) (List Val × World)) (n : Nat) : Prop :=
  (∃ e, ExecSpBody E Cl f.name inh sl env ms w (.error e) ∧ out = .error e) ∨
  ∃ env₂ w₂ w₃, ExecSpBody E Cl f.name inh sl env ms w (.ok (env₂, w₂)) ∧
    SlotHavoc E f.name inh w₂ w₃ ∧ (mblk.slotFree = false → w₃ = w₂) ∧
    ((∃ vals, (runTerm env₂ mblk.term).exec E.I w₃ = some (.ok (.done vals, w₃)) ∧
        out = .ok (vals, w₃)) ∨
      (∃ e, (runTerm env₂ mblk.term).exec E.I w₃ = some (.error e) ∧ out = .error e) ∨
      (∃ dest m, (runTerm env₂ mblk.term).exec E.I w₃ = some (.ok (.goto env₂ dest, w₃)) ∧
        SzB E Cl f inh env₂ (some mb) dest w₃ out m ∧ m < n))

/-- A run from the start of a block is a slot havoc and a run of its statements. -/
theorem SzB.btail {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} {env : Env}
    {prev : Option Nat} {id : Nat} {w : World} {out : Except (Exit World) (List Val × World)}
    {n : Nat} (h : SzB E Cl f inh env prev id w out n) :
    ∃ b env₁ w₀, f.block? id = some b ∧ (enter env prev b).exec E.I w = some (.ok (env₁, w)) ∧
      SlotHavoc E f.name inh w w₀ ∧ BTail E Cl f inh true id b b.body env₁ w₀ out n := by
  cases h with
  | goto hb he hs₀ hbody hs₂ hsf ht h =>
    exact ⟨_, _, _, hb, he, hs₀,
      Or.inr ⟨_, _, _, hbody, hs₂, hsf, Or.inr (Or.inr ⟨_, _, ht, h, by omega⟩)⟩⟩
  | done hb he hs₀ hbody hs₂ hsf ht =>
    exact ⟨_, _, _, hb, he, hs₀, Or.inr ⟨_, _, _, hbody, hs₂, hsf, Or.inl ⟨_, ht, rfl⟩⟩⟩
  | termExit hb he hs₀ hbody hs₂ hsf ht =>
    exact ⟨_, _, _, hb, he, hs₀, Or.inr ⟨_, _, _, hbody, hs₂, hsf, Or.inr (Or.inl ⟨_, ht, rfl⟩)⟩⟩
  | bodyExit hb he hs₀ hbody => exact ⟨_, _, _, hb, he, hs₀, Or.inl ⟨_, hbody, rfl⟩⟩

/-! ## The call contract -/

section contract

variable (P : HSection) (E : SpEnv) (S : SecFacts) (Dr : Derived)

/-- `FRel`, and the blocks of the ghost it returns are the heap blocks and those the caller had:
    the callee's own blocks are dropped. -/
def FRelSp (fn : Fn) (g : Ghost) (hst : H.State) (fe : Nat) (fo : FOut)
    (r : Except (Exit World) (List Val × World)) : Prop :=
  (∃ o, fo = .halt o ∧ Excuses o r) ∨
  ∃ vals w' valsH hst' g', r = .ok (vals, w') ∧ fo = .ret valsH hst' ∧ Inv S hst' w' g' ∧
    GhostLe fn.F.fpf g g' hst hst' ∧ RetRel S g' hst' (fn.dret Dr) fn.f.rets valsH vals ∧
    (∀ b, g'.live b → g'.heap b ∨ (b < hst.blocks.size ∧ g.live b)) ∧
    (fn.retsFresh → fpWord w'.memory = fe)

/-- `ArgRel`, and the pointers among the arguments are into heap blocks or blocks that miss the
    callee's footprint (rule S7). -/
def ArgRelSp (fn : Fn) (g : Ghost) (hst : H.State) (vs : List H.Val) (args : List Val) : Prop :=
  ArgRel S fn g hst vs args ∧ ∀ v ∈ vs, ∀ b o, v = .ptr b o →
    g.heap b ∨ (g.live b ∧ ∀ r ∈ fn.F.fpf, Disj r (g.rg hst b))

/-- The call contract against `ExecSp` runs: from related arguments and states (and the free
    pointer at the heap floor if the callee has an exact-base malloc), the callee's run that ends,
    with the words `inh` its callers protect, is matched by a run of H's, and a callee whose returns
    end fresh returns the free pointer where the call found it. -/
def CallPSp (fns : Nat → Option Fn) : SpCallRel :=
  fun inh name args w r => ∀ kg fg, fns kg = some fg → fg.f.name = name →
    ∀ vs g hst, Inv S hst w g → InhOk S E fg.F.fpf inh g hst → ArgRelSp S fg g hst vs args →
      (fg.exactFn → fpWord w.memory = S.e) →
      ∃ fo, ExecFunc P E.I name vs hst fo ∧ FRelSp S Dr fg g hst (fpWord w.memory) fo r

end contract

end Fe.Sonatina.Stage3.Place
