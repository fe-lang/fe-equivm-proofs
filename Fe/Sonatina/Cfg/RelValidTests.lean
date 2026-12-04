import Fe.Sonatina.Cfg.RelValid
import Fe.Sonatina.Cfg.AdceHSim

/-!
# Tests of the validity-carrying simulation (`Cfg/RelValid.lean`)

A function that allocates a block, stores to it and loads from it (so its run holds a pointer) with two dead statements
(an `add` and a `mload`), and the same with one and with none.  `AdceH.checkFunc` accepts each step and the kernel decides it;
its soundness is a simulation at `Rel.eqSub`, which `FuncSim.ofEqSub` converts to `eqSubV` (`FuncSimV`), the two hops compose
(`FuncSimV.trans`) and the section lemma `secRefinesIfH_of_funcSimV` concludes `H.SecRefinesIf` for the sections of the first and
the last.  A near miss: a pointer into a block that does not exist is not related to itself at a world of that many blocks.
-/

namespace Fe.Sonatina.Cfg.RelValidTests

open Ethereum Fe.Sonatina Fe.Sonatina.H

/-- `v1 = alloca i256; mstore v1 9; v2 = mload v1`, then the dead statements `deads`, and `ret v2`. -/
def fn (deads : List HStmt) : HFunc :=
  { name := "f", params := [], rets := [.int 256],
    blocks := [{ id := 0, phis := [],
                 body := [{ dsts := [(1, .ptr (.int 256))], inst := .base (.alloca (.int 256)) },
                          { dsts := [], inst := .base (.mstore (.var 1) (.imm 256 9) (.int 256)) },
                          { dsts := [(2, .int 256)], inst := .base (.mload (.var 1) (.int 256)) }] ++ deads,
                 term := .base (.ret [.var 2]) }] }

/-- `v3 = add v2 1`, dead. -/
def deadAdd : HStmt := { dsts := [(3, .int 256)], inst := .base (.bin .add (.var 2) (.imm 256 1)) }

/-- `v4 = mload v1`, dead. -/
def deadLoad : HStmt := { dsts := [(4, .int 256)], inst := .base (.mload (.var 1) (.int 256)) }

def f₁ : HFunc := fn [deadAdd, deadLoad]
def f₂ : HFunc := fn [deadAdd]
def f₃ : HFunc := fn []

def sec (f : HFunc) : HSection := ⟨⟨[], [f], some 0, []⟩, "f", []⟩

theorem check₂₁ : AdceH.checkFunc [] [] f₁ f₂ = true := by decide +kernel
theorem check₃₂ : AdceH.checkFunc [] [] f₂ f₃ = true := by decide +kernel

/-- The dead-code check's simulation at `eqSub`, converted to `eqSubV`. -/
theorem step₂₁ (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) : FuncSimV c I f₂ f₁ :=
  FuncSim.ofEqSub (AdceH.checkFunc_sound check₂₁ c I hc hg)

theorem step₃₂ (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) : FuncSimV c I f₃ f₂ :=
  FuncSim.ofEqSub (AdceH.checkFunc_sound check₃₂ c I hc hg)

/-- The two hops compose at `eqSubV`. -/
theorem step₃₁ (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) : FuncSimV c I f₃ f₁ :=
  (step₃₂ c I hc hg).trans (step₂₁ c I hc hg)

/-- End to end: the section with both dead statements removed refines the one that has them, through the section lemma at `eqSubV`. -/
theorem sec_refines (Q : ExecutionEnv → Prop) : H.SecRefinesIf Q (sec f₁) (sec f₃) := by
  refine secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g f' hg => ?_
  have hg' : g = "f" ∧ f' = f₃ := by
    simp [sec, HModule.func?, f₃, fn] at hg
    exact ⟨hg.1.symm, hg.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hg'
  exact ⟨f₁, by simp [sec, HModule.func?, f₁, fn], fun I _ => step₃₁ _ I rfl rfl⟩

/-- A function simulates itself at `eqSubV` (the fundamental law, replayed through `ofEqSub`). -/
theorem refl_funcSimV (c : H.Ctx) (I : ExecutionEnv) (f : HFunc) : FuncSimV c I f f :=
  FuncSim.ofEqSub (FuncSim.refl (fundH c I) f)

/-- A near miss: a pointer to a block that does not exist is related to nothing at a world of that many blocks. -/
example (c : H.Ctx) (I : ExecutionEnv) : ¬ (Rel.eqSubV c I).val (1 : Nat) (.ptr 1 0) (.ptr 1 0) :=
  fun ⟨_, h⟩ => Nat.lt_irrefl 1 h

example (c : H.Ctx) (I : ExecutionEnv) : (Rel.eqSubV c I).val (2 : Nat) (.ptr 1 0) (.ptr 1 0) :=
  ⟨rfl, show 1 < 2 by decide⟩

end Fe.Sonatina.Cfg.RelValidTests
