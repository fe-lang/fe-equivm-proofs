import Fe.Sonatina.Stage3.Steps.ObjByvalConv
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Stage3.Steps.ExpandAbiBind

/-!
# The environments of the by-value object ABI (`s3/s4b`)

`EnvB f gone ren w env' env` relates the output's environment `env'` to the input's `env` at the world `w`:

* `Env1`: a value the input has bound to a declared id the pass keeps (`x ∉ gone`) is bound in the output to
  the same id, to a related value;
* `Env2`: an alias `(x, y)` (the input's value `x`, the output's `y`): if the input has bound `x`, the
  output has bound `y` to a related value.

The output's other ids (the hidden outputs, the by-value parameters, the new ids of the windows) are no
declared id, so `Env1` says nothing of them, and an alias's image is written by its own window only.
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- The id the renaming gives `x`. -/
def rnId (ren : List (Nat × Nat)) (x : Nat) : Nat := S11a.renId ren x

theorem rnId_none {ren : List (Nat × Nat)} {x : Nat} (h : ∀ p ∈ ren, p.1 ≠ x) : rnId ren x = x := by
  apply S11a.renId_none
  induction ren with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.lookup]
    have h1 : (x == p.1) = false :=
      beq_eq_false_iff_ne.mpr fun e => h p (List.mem_cons_self ..) e.symm
    rw [h1]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem rnId_some {ren : List (Nat × Nat)} {x : Nat} (hnd : (ren.map (·.1)).Nodup) {p : Nat × Nat}
    (hp : p ∈ ren) (hx : p.1 = x) : rnId ren x = p.2 := by
  apply S11a.renId_some
  induction ren with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [List.lookup]
    by_cases hq : q.1 = x
    · have : (x == q.1) = true := beq_iff_eq.mpr hq.symm
      rw [this]
      have : q = p := by
        rcases List.mem_cons.mp hp with rfl | hm
        · rfl
        · exfalso
          simp only [List.map_cons, List.nodup_cons] at hnd
          exact hnd.1 (List.mem_map.mpr ⟨p, hm, by rw [hx, ← hq]⟩)
      subst this
      rfl
    · have : (x == q.1) = false := beq_eq_false_iff_ne.mpr fun e => hq e.symm
      rw [this]
      rcases List.mem_cons.mp hp with rfl | hm
      · exact absurd hx hq
      · simp only [List.map_cons, List.nodup_cons] at hnd
        exact ih hnd.2 hm

section env

variable (f : HFunc) (gone : List Nat) (ren : List (Nat × Nat))

def Env1 (w : InjW) (env' env : HEnv) : Prop :=
  ∀ x v, (∃ T, f.Decl x T) → x ∉ gone → env[x]? = some v → ∃ v', env'[x]? = some v' ∧ ValRel w.inj v' v

def Env2 (w : InjW) (env' env : HEnv) : Prop :=
  ∀ p ∈ ren, ∀ v, env[p.1]? = some v → ∃ v', env'[p.2]? = some v' ∧ ValRel w.inj v' v

structure EnvB (w : InjW) (env' env : HEnv) : Prop where
  e1 : Env1 f gone w env' env
  e2 : Env2 ren w env' env

variable {f gone ren}

theorem Env1.mono {w w₁ : InjW} (hle : InjW.le w w₁) {env' env : HEnv} (h : Env1 f gone w env' env) :
    Env1 f gone w₁ env' env := fun x v hd hx hv => by
  obtain ⟨v', h1, h2⟩ := h x v hd hx hv
  exact ⟨v', h1, hle.val h2⟩

theorem Env2.mono {w w₁ : InjW} (hle : InjW.le w w₁) {env' env : HEnv}
    (h : Env2 ren w env' env) : Env2 ren w₁ env' env := fun p hp v hv => by
  obtain ⟨v', h1, h2⟩ := h p hp v hv
  exact ⟨v', h1, hle.val h2⟩

theorem EnvB.mono {w w₁ : InjW} (hle : InjW.le w w₁) {env' env : HEnv}
    (h : EnvB f gone ren w env' env) : EnvB f gone ren w₁ env' env :=
  ⟨h.e1.mono hle, h.e2.mono hle⟩

/-- Both runs bind the same id to related values, an id no alias names. -/
theorem EnvB.insert {w : InjW} {env' env : HEnv} (hE : EnvB f gone ren w env' env)
    {d : Nat} {v' v : H.Val} (hv : ValRel w.inj v' v) (hd : ∀ p ∈ ren, d ≠ p.1 ∧ d ≠ p.2) :
    EnvB f gone ren w (env'.insert d v') (env.insert d v) where
  e1 := fun x u hdx hx hu => by
    rw [insert_get] at hu ⊢
    by_cases hdx' : d = x
    · rw [if_pos hdx'] at hu ⊢
      obtain rfl := Option.some.inj hu
      exact ⟨v', rfl, hv⟩
    · rw [if_neg hdx'] at hu ⊢
      exact hE.e1 x u hdx hx hu
  e2 := fun p hp u hu => by
    obtain ⟨h1, h2⟩ := hd p hp
    rw [insert_get, if_neg h1] at hu
    rw [insert_get, if_neg h2]
    exact hE.e2 p hp u hu

/-- The output binds an id the input does not declare and no alias names. -/
theorem EnvB.insertOut {w : InjW} {env' env : HEnv} (hE : EnvB f gone ren w env' env)
    {z : Nat} (hz : ∀ T, ¬ f.Decl z T) (hz2 : ∀ p ∈ ren, z ≠ p.2) (v' : H.Val) :
    EnvB f gone ren w (env'.insert z v') env where
  e1 := fun x u hdx hx hu => by
    obtain ⟨v'', h1, h2⟩ := hE.e1 x u hdx hx hu
    refine ⟨v'', ?_, h2⟩
    rw [insert_get, if_neg]
    · exact h1
    · rintro rfl
      obtain ⟨T, hT⟩ := hdx
      exact hz T hT
  e2 := fun p hp u hu => by
    obtain ⟨v'', h1, h2⟩ := hE.e2 p hp u hu
    refine ⟨v'', ?_, h2⟩
    rw [insert_get, if_neg (hz2 p hp)]
    exact h1

end env

end Fe.Sonatina.Stage3.Place.ObjByval
