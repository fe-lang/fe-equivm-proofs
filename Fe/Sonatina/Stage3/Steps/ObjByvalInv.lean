import Fe.Sonatina.Stage3.Steps.ObjByvalConv
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Stage3.Steps.ExpandAbiBind

/-!
# The environments of the by-value object ABI (`s3/s4b`)

`EnvB f gone ren act entry w b k env' env` relates the output's environment `env'` to the input's `env` at the world `w`,
at the point `k` of block `b` of the input:

* `Env1`: a value the input has bound to a declared id the pass keeps (`x ∉ gone`) is bound in the output to
  the same id, to a related value;
* `Env2`: an alias `(x, y)` (the input's value `x`, the output's `y`): if the input has bound `x`, the
  output has bound `y` to a related value.  The alias of an entry fold's root holds from the statement
  after the store (`act x`), every other from the start: in the entry block (`b = entry`) an alias holds at
  the point `k` when `act x ≤ k`, in another block always.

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

variable (f : HFunc) (gone : List Nat) (ren : List (Nat × Nat)) (act : Nat → Nat) (entry : Nat)

def Env1 (w : InjW) (env' env : HEnv) : Prop :=
  ∀ x v, (∃ T, f.Decl x T) → x ∉ gone → env[x]? = some v → ∃ v', env'[x]? = some v' ∧ ValRel w.inj v' v

/-- The aliases hold from the point `act x` of the entry block (an entry fold's root, from the statement after
    its store) and everywhere in another block. -/
def Env2 (w : InjW) (b k : Nat) (env' env : HEnv) : Prop :=
  ∀ p ∈ ren, (b = entry → act p.1 ≤ k) → ∀ v, env[p.1]? = some v →
    ∃ v', env'[p.2]? = some v' ∧ ValRel w.inj v' v

structure EnvB (w : InjW) (b k : Nat) (env' env : HEnv) : Prop where
  e1 : Env1 f gone w env' env
  e2 : Env2 ren act entry w b k env' env

variable {f gone ren act entry}

theorem Env1.mono {w w₁ : InjW} (hle : InjW.le w w₁) {env' env : HEnv} (h : Env1 f gone w env' env) :
    Env1 f gone w₁ env' env := fun x v hd hx hv => by
  obtain ⟨v', h1, h2⟩ := h x v hd hx hv
  exact ⟨v', h1, hle.val h2⟩

theorem Env2.mono {w w₁ : InjW} (hle : InjW.le w w₁) {b k : Nat} {env' env : HEnv}
    (h : Env2 ren act entry w b k env' env) : Env2 ren act entry w₁ b k env' env := fun p hp hg v hv => by
  obtain ⟨v', h1, h2⟩ := h p hp hg v hv
  exact ⟨v', h1, hle.val h2⟩

theorem EnvB.mono {w w₁ : InjW} (hle : InjW.le w w₁) {b k : Nat} {env' env : HEnv}
    (h : EnvB f gone ren act entry w b k env' env) : EnvB f gone ren act entry w₁ b k env' env :=
  ⟨h.e1.mono hle, h.e2.mono hle⟩

/-- The next point of a block: no alias becomes active there. -/
theorem Env2.succ {w : InjW} {b k : Nat} {env' env : HEnv} (h : Env2 ren act entry w b k env' env)
    (hna : ∀ p ∈ ren, b = entry → act p.1 ≠ k + 1) : Env2 ren act entry w b (k + 1) env' env :=
  fun p hp hg v hv => h p hp (fun he => by have := hg he; have := hna p hp he; omega) v hv

theorem EnvB.succ {w : InjW} {b k : Nat} {env' env : HEnv} (h : EnvB f gone ren act entry w b k env' env)
    (hna : ∀ p ∈ ren, b = entry → act p.1 ≠ k + 1) : EnvB f gone ren act entry w b (k + 1) env' env :=
  ⟨h.e1, h.e2.succ hna⟩

/-- The start of a block other than the entry, after the end of `b`: all aliases that hold there are active. -/
theorem Env2.to_block {w : InjW} {b k : Nat} {env' env : HEnv} (h : Env2 ren act entry w b k env' env)
    (hend : b = entry → ∀ p ∈ ren, act p.1 ≤ k) (b₁ : Nat) :
    Env2 ren act entry w b₁ 0 env' env :=
  fun p hp hg v hv => h p hp (fun hb => hend hb p hp) v hv

/-- An alias becomes active at the point `k + 1`, with the values it relates: the only one that does. -/
theorem Env2.activate {w : InjW} {b k : Nat} {env' env : HEnv} (h : Env2 ren act entry w b k env' env)
    {p₀ : Nat × Nat} (hp₀ : p₀ ∈ ren) (hact : act p₀.1 = k + 1)
    (honly : ∀ p ∈ ren, act p.1 = k + 1 → p = p₀)
    (hnew : ∀ v, env[p₀.1]? = some v → ∃ v', env'[p₀.2]? = some v' ∧ ValRel w.inj v' v) :
    Env2 ren act entry w b (k + 1) env' env := fun p hp hg v hv => by
  by_cases hb : b = entry
  · by_cases hk : act p.1 = k + 1
    · obtain rfl := honly p hp hk
      exact hnew v hv
    · exact h p hp (fun _ => by have := hg hb; omega) v hv
  · exact h p hp (fun hb' => absurd hb' hb) v hv

theorem EnvB.to_block {w : InjW} {b k : Nat} {env' env : HEnv} (h : EnvB f gone ren act entry w b k env' env)
    (hend : b = entry → ∀ p ∈ ren, act p.1 ≤ k) (b₁ : Nat) : EnvB f gone ren act entry w b₁ 0 env' env :=
  ⟨h.e1, h.e2.to_block hend b₁⟩

theorem EnvB.activate {w : InjW} {b k : Nat} {env' env : HEnv} (h : EnvB f gone ren act entry w b k env' env)
    {p₀ : Nat × Nat} (hp₀ : p₀ ∈ ren) (hact : act p₀.1 = k + 1)
    (honly : ∀ p ∈ ren, act p.1 = k + 1 → p = p₀)
    (hnew : ∀ v, env[p₀.1]? = some v → ∃ v', env'[p₀.2]? = some v' ∧ ValRel w.inj v' v) :
    EnvB f gone ren act entry w b (k + 1) env' env :=
  ⟨h.e1, h.e2.activate hp₀ hact honly hnew⟩

/-- The input binds an id the pass removes and no alias is active yet at: the environments stay related. -/
theorem EnvB.insertIn {w : InjW} {b k : Nat} {env' env : HEnv} (h : EnvB f gone ren act entry w b k env' env)
    {d : Nat} (v : H.Val) (hd : d ∈ gone)
    (hinact : ∀ p ∈ ren, p.1 = d → b = entry ∧ k < act p.1) :
    EnvB f gone ren act entry w b k env' (env.insert d v) where
  e1 := fun x u hdx hx hu => by
    rw [insert_get] at hu
    by_cases hdx' : d = x
    · exact absurd (hdx' ▸ hd) hx
    · rw [if_neg hdx'] at hu
      exact h.e1 x u hdx hx hu
  e2 := fun p hp hg u hu => by
    rw [insert_get] at hu
    by_cases hdx' : d = p.1
    · obtain ⟨hb, hlt⟩ := hinact p hp hdx'.symm
      have := hg hb
      omega
    · rw [if_neg hdx'] at hu
      exact h.e2 p hp hg u hu

/-- The input binds an alias's input to a value the output's alias already has, related. -/
theorem EnvB.bindAlias {w : InjW} {b k : Nat} {env' env : HEnv} (h : EnvB f gone ren act entry w b k env' env)
    (hnd : (ren.map (·.1)).Nodup) {p : Nat × Nat} (hp : p ∈ ren) (hpg : p.1 ∈ gone) {v' v : H.Val}
    (hv : ValRel w.inj v' v) (henv' : env'[p.2]? = some v') :
    EnvB f gone ren act entry w b k env' (env.insert p.1 v) where
  e1 := fun x u hdx hx hu => by
    rw [insert_get] at hu
    by_cases hdx' : p.1 = x
    · exact absurd (hdx' ▸ hpg) hx
    · rw [if_neg hdx'] at hu
      exact h.e1 x u hdx hx hu
  e2 := fun q hq hg u hu => by
    rw [insert_get] at hu
    by_cases hdx' : p.1 = q.1
    · rw [if_pos hdx'] at hu
      obtain rfl := Option.some.inj hu
      obtain rfl : p = q := List.inj_on_of_nodup_map hnd hp hq hdx'
      exact ⟨v', henv', hv⟩
    · rw [if_neg hdx'] at hu
      exact h.e2 q hq hg u hu

/-- Both runs bind the same id to related values, an id no alias names. -/
theorem EnvB.insert {w : InjW} {b k : Nat} {env' env : HEnv} (hE : EnvB f gone ren act entry w b k env' env)
    {d : Nat} {v' v : H.Val} (hv : ValRel w.inj v' v) (hd : ∀ p ∈ ren, d ≠ p.1 ∧ d ≠ p.2) :
    EnvB f gone ren act entry w b k (env'.insert d v') (env.insert d v) where
  e1 := fun x u hdx hx hu => by
    rw [insert_get] at hu ⊢
    by_cases hdx' : d = x
    · rw [if_pos hdx'] at hu ⊢
      obtain rfl := Option.some.inj hu
      exact ⟨v', rfl, hv⟩
    · rw [if_neg hdx'] at hu ⊢
      exact hE.e1 x u hdx hx hu
  e2 := fun p hp hg u hu => by
    obtain ⟨h1, h2⟩ := hd p hp
    rw [insert_get, if_neg h1] at hu
    rw [insert_get, if_neg h2]
    exact hE.e2 p hp hg u hu

/-- The output binds an id the input does not declare and no alias names. -/
theorem EnvB.insertOut {w : InjW} {b k : Nat} {env' env : HEnv} (hE : EnvB f gone ren act entry w b k env' env)
    {z : Nat} (hz : ∀ T, ¬ f.Decl z T) (hz2 : ∀ p ∈ ren, z ≠ p.2) (v' : H.Val) :
    EnvB f gone ren act entry w b k (env'.insert z v') env where
  e1 := fun x u hdx hx hu => by
    obtain ⟨v'', h1, h2⟩ := hE.e1 x u hdx hx hu
    refine ⟨v'', ?_, h2⟩
    rw [insert_get, if_neg]
    · exact h1
    · rintro rfl
      obtain ⟨T, hT⟩ := hdx
      exact hz T hT
  e2 := fun p hp hg u hu => by
    obtain ⟨v'', h1, h2⟩ := hE.e2 p hp hg u hu
    refine ⟨v'', ?_, h2⟩
    rw [insert_get, if_neg (hz2 p hp)]
    exact h1

end env

end Fe.Sonatina.Stage3.Place.ObjByval
