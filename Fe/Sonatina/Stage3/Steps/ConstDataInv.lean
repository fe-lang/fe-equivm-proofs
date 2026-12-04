import Fe.Sonatina.Stage3.Steps.ConstDataAgg
import Fe.Sonatina.Cfg.InjW

/-!
# What the walk's tables say of the two runs (`s3/constdata`, stage 3)

`St.Good`: what the walk keeps true of its tables (each id taken once, the output's ids fresh).  `Inv`: the relation of the simulation
between the output's environment and state and the input's, at a point of the walk: the tables of the final state `S` (the walk's
state after the whole function) say what the two environments hold, the partial state `st` the forms of the address statements
run so far.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## Tables -/

theorem lookup_append_of_not_mem {α β : Type} [BEq α] [LawfulBEq α] {k : α} :
    ∀ {pre l : List (α × β)}, k ∉ pre.map (·.1) → (pre ++ l).lookup k = l.lookup k
  | [], _, _ => rfl
  | (a, b) :: pre, l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (k == a) = false := by simp [h.1]
    simp [List.lookup, this, lookup_append_of_not_mem h.2]

/-- A key that a table finds is among its keys. -/
theorem mem_keys_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {l : List (α × β)}, l.lookup k = some v → k ∈ l.map (·.1)
  | [], h => by simp [List.lookup] at h
  | (a, b) :: l, h => by
    by_cases hk : k = a
    · subst hk; simp
    · have : (k == a) = false := by simp [hk]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (mem_keys_of_lookup h)

theorem lookup_isSome_of_key {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α}, k ∈ l.map (·.1) → (l.lookup k).isSome = true
  | [], k, h => by simp at h
  | (a, b) :: l, k, h => by
    by_cases hk : k = a
    · subst hk
      simp [List.lookup]
    · have hne : (k == a) = false := by simp [hk]
      simp only [List.map_cons, List.mem_cons] at h
      simp only [List.lookup, hne]
      exact lookup_isSome_of_key (h.resolve_left hk)

/-- A table is a suffix of a later one whose keys are distinct: it finds there what it found. -/
theorem lookup_suffix {α β : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List (α × β)} (hs : l₁ <:+ l₂)
    (hnd : (l₂.map (·.1)).Nodup) {k : α} {v : β} (h : l₁.lookup k = some v) : l₂.lookup k = some v := by
  obtain ⟨pre, rfl⟩ := hs
  have hk := mem_keys_of_lookup h
  have hnk : k ∉ pre.map (·.1) := by
    rw [List.map_append, List.nodup_append] at hnd
    exact fun hp => hnd.2.2 k hp k hk rfl
  rw [lookup_append_of_not_mem hnk]
  exact h


/-! ## The relation of the simulation -/

/-- What `S` (the walk's state after the whole function) says of the output's environment `e'` and state `σ'` against the input's `e`
    and `σ` at the world `ρ`, with `st` the walk's state at this point (its forms).

    `kept`: a value the output holds of an id of the input is the input's; `hide`: the output holds none of the references,
    renamed loads and deferred aggregates the pass removed (but the parameters); `sub`: the output's value of a renamed load is the
    input's; `org`: a reference of the input is the reference its origin says, whose address the output's form of it holds;
    `agg`: a deferred aggregate is the constant at its reference; `lin`: the forms of the address statements run. -/
structure Inv (fx : Fx) (c' c : H.Ctx) (S st : St) (ρ : InjW) (e' e : HEnv) (σ' σ : H.State) : Prop where
  rel : StRelW ρ σ' σ
  kept : ∀ x v', e'[x]? = some v' → fx.fresh x = false → x ∉ fx.refParams →
    ∃ v, e[x]? = some v ∧ ValRel ρ.inj v' v
  hide : ∀ x, ((S.org.lookup x).isSome = true ∨ (S.sub.lookup x).isSome = true ∨ (S.agg.lookup x).isSome = true) →
    x ∉ fx.refParams → e'[x]? = none
  sub : ∀ x op, S.sub.lookup x = some op → ∀ v', H.evalOp e' op = some v' →
    ∃ v, e[x]? = some v ∧ ValRel ρ.inj v' v
  org : ∀ x o, S.org.lookup x = some o → ∀ v, e[x]? = some v →
    ∃ g P, v = .cref o.ty g P ∧ (∀ g0, o.root = .global g0 → o.dyn = [] → g = g0 ∧ P = o.path) ∧
      ∀ l, o.exp = .ok l → ConstRel c' c o.ty g P (l.val c' e')
  agg : ∀ x ty o, S.agg.lookup x = some (ty, o) → ∀ v, e[x]? = some v →
    ∃ g P init, (∀ g0, o.root = .global g0 → o.dyn = [] → g = g0 ∧ P = o.path) ∧
      (∀ l, o.exp = .ok l → ConstRel c' c ty g P (l.val c' e')) ∧
      (∃ gl, c.global? g = some gl ∧ evalConstPath c.structs gl.ty gl.init P = .ok ty init) ∧
      ginitToVal c.structs sizeFuel ty init = some v
  lin : LinInv c' fx.refParams e' st.lin

theorem Inv.world {fx : Fx} {c' c : H.Ctx} {S st : St} {ρ ρ' : InjW} {e' e : HEnv} {σ' σ σ'₁ σ₁ : H.State}
    (h : Inv fx c' c S st ρ e' e σ' σ) (hle : InjW.le ρ ρ') (hs : StRelW ρ' σ'₁ σ₁) :
    Inv fx c' c S st ρ' e' e σ'₁ σ₁ where
  rel := hs
  kept x v' hx hf hp := by
    obtain ⟨v, hv, hr⟩ := h.kept x v' hx hf hp
    exact ⟨v, hv, hr.mono hle.inj⟩
  hide := h.hide
  sub x op hop v' hv' := by
    obtain ⟨v, hv, hr⟩ := h.sub x op hop v' hv'
    exact ⟨v, hv, hr.mono hle.inj⟩
  org := h.org
  agg := h.agg
  lin := h.lin

end Fe.Sonatina.Stage3.Place.ConstData
