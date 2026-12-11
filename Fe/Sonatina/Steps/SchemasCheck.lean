import Fe.Sonatina.Steps.SchemasCheckPure
import Fe.Sonatina.Steps.SchemasS2
import Fe.Sonatina.Steps.EvalConst

/-!
# The checker's entry points

What a checker calls, with hypotheses it can discharge (review 9):

- `Term.norm`: commutative normalization (operands of `add`, `mul`, `and`, `or`, `xor`, `eq`
  sorted, literals reduced modulo `2 ^ 256`), `Term.norm_eval`; `Term.commEq t u` is equality of
  normal forms, `Term.commEq_eval`.  GVN canonicalizes commutative operands by rank and replaces
  `add y x` by a dominating `add x y` (finding 3).  The entry points run each schema on the terms
  as given and on their folded normal forms, so every term comparison inside a schema is up to
  commutativity.
- `FactsOn kb ρ ts`: the facts hold for the atoms of the terms `ts` only (finding 5).  The
  schemas' internal lemmas assume facts for every value (`FactsHold`); the entry points run the
  schemas on the facts restricted to the atoms (`restrict`), for which `FactsOn` gives
  `FactsHold` (`factsHold_restrict`).  `factsOn_env` derives `FactsOn` from the invariant "every
  bound value satisfies its fact" and "every atom is bound to an `i256` word".
- `checkExact`, `checkDemand`, `checkBranchOn`, with `checkExact_sound`, `checkDemand_sound`,
  `checkBranchOn_sound`, `checkBranchOn_target`.
-/

namespace Fe.Sonatina.Steps.Schemas

open KB

/-! ## Environment bridge -/

/-- The word an environment binds a value to (0 if it binds none). -/
def envWord (env : Env) (v : Nat) : Nat :=
  match env[v]? with
  | some (.int _ x) => x
  | _ => 0

/-- From the known-bits invariant (every value bound to an `i256` word satisfies its fact) and
    every atom of `ts` bound to an `i256` word: the facts of the atoms hold in `envWord env`. -/
theorem factsOn_env {env : Env} {kb : Nat → KB} {ts : List Term}
    (hinv : ∀ v x, env[v]? = some (.int 256 x) → (kb v).Sat x)
    (hbound : ∀ v, ts.any (·.hasAtom v) = true → ∃ x, env[v]? = some (.int 256 x) ∧ x < W) :
    FactsOn kb (envWord env) ts := by
  intro v hv
  obtain ⟨x, hx, hlt⟩ := hbound v hv
  have : envWord env v = x := by simp [envWord, hx]
  rw [this, Nat.mod_eq_of_lt hlt]
  exact hinv v x hx

/-- An atom bound to an `i256` word evaluates to it. -/
theorem eval_atom_env {env : Env} {v x : Nat} (hx : env[v]? = some (.int 256 x)) (hlt : x < W) :
    (Term.atom v).eval (envWord env) = x := by
  simp [Term.eval, envWord, hx, Nat.mod_eq_of_lt hlt]

/-! ## Soundness of the entry points -/

theorem exact_any {k : Nat → KB} {ρ : Nat → Nat} (hf : FactsHold k ρ) {l r : Term}
    (h : (checkI k l r || checkS k l r || checkS2 k l r || checkG k l r) = true) :
    l.eval ρ = r.eval ρ := by
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact checkI_sound hf h
  · exact checkS_sound hf h
  · exact checkS2_sound hf h
  · exact checkG_sound hf h

theorem checkExact_sound {kb : Nat → KB} {ρ : Nat → Nat} {l r : Term}
    (h : checkExact kb l r = true) (hf : FactsOn kb ρ [l, r]) : l.eval ρ = r.eval ρ := by
  have hk := factsHold_restrict hf
  unfold checkExact at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · rw [← Term.nf_eval ρ l, h, Term.nf_eval]
  · exact checkI_sound hk h
  · exact checkS_sound hk h
  · exact checkS2_sound hk h
  · exact checkG_sound hk h
  · rw [← Term.nf_eval ρ l, ← Term.nf_eval ρ r]; exact checkI_sound hk h
  · rw [← Term.nf_eval ρ l, ← Term.nf_eval ρ r]; exact checkS_sound hk h
  · rw [← Term.nf_eval ρ l, ← Term.nf_eval ρ r]; exact checkS2_sound hk h
  · rw [← Term.nf_eval ρ l, ← Term.nf_eval ρ r]; exact checkG_sound hk h

theorem checkDemand_sound {kb : Nat → KB} {ρ : Nat → Nat} {d : Nat} {l r : Term}
    (h : checkDemand kb d l r = true) (hf : FactsOn kb ρ [l, r]) :
    Agree d (l.eval ρ) (r.eval ρ) := by
  have hk := factsHold_restrict hf
  unfold checkDemand at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact checkD_sound hk h
  · have := checkD_sound hk h
    rwa [Term.nf_eval, Term.nf_eval] at this

theorem checkBranchOn_sound {kb : Nat → KB} {ρ : Nat → Nat} {c c' : Term} {swap : Bool}
    (h : checkBranchOn kb c c' swap = true) (hf : FactsOn kb ρ [c, c']) :
    truthy (c'.eval ρ) = (truthy (c.eval ρ) ^^ swap) := by
  have hk := factsHold_restrict hf
  unfold checkBranchOn at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact checkBranch_sound hk h
  · have := checkBranch_sound hk h
    rwa [Term.nf_eval, Term.nf_eval] at this

theorem checkBranchOn_target {kb : Nat → KB} {ρ : Nat → Nat} {c c' : Term} {swap : Bool}
    (h : checkBranchOn kb c c' swap = true) (hf : FactsOn kb ρ [c, c']) (nz z : Nat) :
    branchTarget (c.eval ρ) nz z =
      if swap then branchTarget (c'.eval ρ) z nz else branchTarget (c'.eval ρ) nz z := by
  have := checkBranchOn_sound h hf
  unfold branchTarget
  simp only [truthy] at this
  cases swap <;> cases h1 : (c.eval ρ != 0) <;> cases h2 : (c'.eval ρ != 0) <;>
    simp_all

end Fe.Sonatina.Steps.Schemas
