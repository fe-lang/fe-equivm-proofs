import Fe.Sonatina.Stage3.Steps.ConstDataAgg
import Fe.Sonatina.Cfg.InjW
import Fe.Sonatina.Cfg.IntVars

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


/-- The walk's final state takes an input id once, for what the pass removed, and the ids it takes for the output are fresh. -/
def St.erased (S : St) (x : Nat) : Prop :=
  (S.org.lookup x).isSome = true ∨ (S.sub.lookup x).isSome = true ∨ (S.agg.lookup x).isSome = true

/-! ## Related pointers are into existing blocks, at the same address -/

/-- A pointer of the output related to one of the input is into a block of the output's state. -/
theorem valRel_inBlocks {w : InjW} {σ' σ : H.State} (hs : StRelW w σ' σ) {v' v : H.Val} (h : ValRel w.inj v' v) :
    v'.inBlocks σ'.blocks.size := by
  cases h with
  | ptr hm =>
    obtain ⟨blk', blk, hb', -, -⟩ := hs.base.blocks hm
    exact (Array.getElem?_eq_some_iff.mp hb').1
  | int => trivial
  | agg => trivial
  | cref => trivial

/-- Related values have the same word: related pointers are into blocks at the same address. -/
theorem valRel_word_eq {w : InjW} {σ' σ : H.State} (hs : StRelW w σ' σ) {v' v : H.Val} (h : ValRel w.inj v' v) :
    σ'.word v' = σ.word v := by
  cases h with
  | ptr hm =>
    obtain ⟨blk', blk, hb', hb, hr⟩ := hs.base.blocks hm
    simp [H.State.word, H.Val.word, H.State.addrOf, hb', hb, hr.addr]
  | int => rfl
  | agg => rfl
  | cref => rfl

/-! ## The relation of the simulation -/

/-- A reference pinned to a global's path (`COrigin.pin`) is the global at that path, then the word of its one dynamic index, which the
    output holds in a word of 256 bits, then the fields a projection followed. -/
def PinOk (o : COrigin) (g : String) (P : List Nat) (σ' : H.State) (e' : HEnv) : Prop :=
  ∀ p tl, o.pin = some (p, tl) → (∀ g0, o.root = .global g0 → g = g0) ∧
    ∃ x w v', o.dyn = [(x, w)] ∧ e'[x]? = some v' ∧ IsW256 v' ∧ P = p ++ [σ'.word v'] ++ tl

/-- The pin holds of another environment that holds the indices' values. -/
theorem PinOk.env {o : COrigin} {g : String} {P : List Nat} {σ' : H.State} {e' e'₁ : HEnv} (h : PinOk o g P σ' e')
    (hp : ∀ y ∈ o.dyn, e'₁[y.1]? = e'[y.1]?) : PinOk o g P σ' e'₁ := by
  intro p tl hpin
  obtain ⟨hg, x, w, v', hd, hx, hs, hP⟩ := h p tl hpin
  refine ⟨hg, x, w, v', hd, ?_, hs, hP⟩
  have h1 : e'₁[x]? = e'[x]? := hp (x, w) (by simp [hd])
  rw [h1]
  exact hx

/-- The pin holds of a later state in which the indices' words are the same. -/
theorem PinOk.state {o : COrigin} {g : String} {P : List Nat} {σ' σ'₁ : H.State} {e' : HEnv} (h : PinOk o g P σ' e')
    (hw : ∀ y ∈ o.dyn, ∀ v, e'[y.1]? = some v → σ'₁.word v = σ'.word v) : PinOk o g P σ'₁ e' := by
  intro p tl hpin
  obtain ⟨hg, x, w, v', hd, hx, hs, hP⟩ := h p tl hpin
  refine ⟨hg, x, w, v', hd, hx, hs, ?_⟩
  have h1 : σ'₁.word v' = σ'.word v' := hw (x, w) (by simp [hd]) v' hx
  rw [hP, h1]

open Fe.Sonatina.Cfg.IntVars (IntVars) in
/-- The ids the walk recorded as integers (`St.ints`) are frozen, and the input's environment holds integers for them. -/
def IntsHold (st : St) (e : HEnv) : Prop := (∀ x ∈ st.ints, x ∈ st.fz) ∧ IntVars st.ints e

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
  org : ∀ x o, S.org.lookup x = some o → (o.dyn = [] ∨ x ∈ st.loc) → ∀ v, e[x]? = some v →
    ∃ g P, v = .cref o.ty g P ∧ (∀ g0, o.root = .global g0 → o.dyn = [] → g = g0 ∧ P = o.path) ∧ PinOk o g P σ' e' ∧
      ∀ l, o.exp = .ok l → ConstRel c' c o.ty g P (l.val c' σ' e')
  agg : ∀ x ty o, S.agg.lookup x = some (ty, o) → (o.dyn = [] ∨ x ∈ st.loc) → ∀ v, e[x]? = some v →
    ∃ g P init, (∀ g0, o.root = .global g0 → o.dyn = [] → g = g0 ∧ P = o.path) ∧
      (∀ l, o.exp = .ok l → ConstRel c' c ty g P (l.val c' σ' e')) ∧
      (∃ gl, c.global? g = some gl ∧ evalConstPath c.structs gl.ty gl.init P = .ok ty init) ∧
      ginitToVal c.structs sizeFuel ty init = some v
  lin : LinInv c' fx.refParams st.fz σ' e' st.lin
  keptRev : ∀ x v, e[x]? = some v → fx.fresh x = false → x ∉ fx.refParams → ¬ S.erased x →
    ∃ v', e'[x]? = some v' ∧ ValRel ρ.inj v' v
  locFz : ∀ x ∈ st.loc, (∀ o, S.org.lookup x = some o → ∀ y ∈ o.dyn, y.1 ∈ st.fz) ∧
    (∀ ty o, S.agg.lookup x = some (ty, o) → ∀ y ∈ o.dyn, y.1 ∈ st.fz)

/-- The relation at a walk state with the same forms, frozen ids and usable references. -/
theorem Inv.lin_eq {fx : Fx} {c' c : H.Ctx} {S st st₂ : St} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    (h : Inv fx c' c S st ρ e' e σ' σ) (hl : st₂.lin = st.lin) (hfz : st₂.fz = st.fz) (hloc : st₂.loc = st.loc) :
    Inv fx c' c S st₂ ρ e' e σ' σ where
  rel := h.rel
  kept := h.kept
  keptRev := h.keptRev
  hide := h.hide
  sub := h.sub
  org x o ho hg v hv := h.org x o ho (hg.imp id fun hx => hloc ▸ hx) v hv
  agg x ty o ho hg v hv := h.agg x ty o ho (hg.imp id fun hx => hloc ▸ hx) v hv
  lin := by rw [hl, hfz]; exact h.lin
  locFz x hx := by rw [hfz]; exact h.locFz x (hloc ▸ hx)

/-- The relation after more ids are frozen (ids of the input, so no key of the forms). -/
theorem Inv.fz_extend {fx : Fx} {c' c : H.Ctx} {S st : St} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    (h : Inv fx c' c S st ρ e' e σ' σ) {N : List Nat} (hN : ∀ q ∈ N, fx.fresh q = false)
    (hk : ∀ k, (st.lin.lookup k).isSome = true → fx.fresh k = true) :
    Inv fx c' c S { st with fz := N ++ st.fz } ρ e' e σ' σ where
  rel := h.rel
  kept := h.kept
  keptRev := h.keptRev
  hide := h.hide
  sub := h.sub
  org := h.org
  agg := h.agg
  lin := h.lin.fz_extend fun k hkl hkN => by
    have := hk k hkl
    rw [hN k hkN] at this
    cases this
  locFz x hx :=
    ⟨fun o ho y hy => List.mem_append_right _ ((h.locFz x hx).1 o ho y hy),
      fun ty o ho y hy => List.mem_append_right _ ((h.locFz x hx).2 ty o ho y hy)⟩

end Fe.Sonatina.Stage3.Place.ConstData
