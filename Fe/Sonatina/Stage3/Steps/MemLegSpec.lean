import Fe.Sonatina.Stage3.Steps.MemLegWin
import Fe.Sonatina.Cfg.DomFacts

/-!
# What an accepted pair gives (`s3/memleg2a`)

`whyWith structs f f' m = none` unfolded: the shapes of the statements `classify` finds, the
inversions of `bodyOk` for each of them (as `S11a.bodyOk_cons`), the blocks one by one
(`BlksSpec`), and the global facts about the ids (`Spec`), which are what the simulation proof
uses.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-! ## The shapes of the statements -/

theorem classify_make {s : HStmt} {a : Nat} {T : Ty} {args : List AggArg}
    (h : classify s = .make a T args) : s = ⟨[(a, T)], .aggMake T args⟩ := by
  obtain ⟨dsts, inst⟩ := s
  simp only [classify] at h
  split at h <;> (try split at h) <;> simp_all

theorem classify_extract {s : HStmt} {v : Nat} {τ : Ty} {a j : Nat}
    (h : classify s = .extract v τ a j) : s = ⟨[(v, τ)], .extractConst (.var a) j⟩ := by
  obtain ⟨dsts, inst⟩ := s
  simp only [classify] at h
  split at h <;> (try split at h) <;> simp_all

theorem classify_store {s : HStmt} {dst : Operand} {a : Nat} {T : Ty}
    (h : classify s = .store dst a T) :
    s = ⟨[], .base (.mstore dst (.var a) T)⟩ ∧ Ty.value T = false := by
  obtain ⟨dsts, inst⟩ := s
  simp only [classify] at h
  split at h <;> (try split at h) <;> simp_all

theorem classify_load {s : HStmt} {r : Nat} {T : Ty} {addr : Operand}
    (h : classify s = .load r T addr) :
    s = ⟨[(r, T)], .base (.mload addr T)⟩ ∧ Ty.value T = false := by
  obtain ⟨dsts, inst⟩ := s
  simp only [classify] at h
  split at h <;> (try split at h) <;> simp_all

theorem plainOk_spec {ren : Nat → Nat} {s s' : HStmt} (h : plainOk ren s s' = true) :
    s' = s.mapOps (renOp ren) ∧ isAggStmt s = false ∧ ∀ d ∈ s.dsts, Ty.value d.2 = true := by
  simp only [plainOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## The aggregates the input defines -/

/-- An entry of the table is the statement of a block that defines it. -/
theorem aggDefs_mem {f : HFunc} {a : Nat} {d : AggDef} (h : (a, d) ∈ aggDefs f) :
    ∃ blk : HBlock, blk ∈ f.blocks ∧ ∃ (k : Nat) (s : HStmt), blk.body[k]? = some s ∧
      ((∃ (T : Ty) (args : List AggArg), d = .make T args ∧ s = ⟨[(a, T)], .aggMake T args⟩) ∨
        (∃ (τ : Ty) (src j : Nat), d = .ext τ src j ∧
          s = ⟨[(a, τ)], .extractConst (.var src) j⟩ ∧ Ty.value τ = false) ∨
        ∃ (T : Ty) (addr : Operand), d = .load T addr ∧
          s = ⟨[(a, T)], .base (.mload addr T)⟩ ∧ Ty.value T = false) := by
  unfold aggDefs at h
  simp only [List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨blk, hblk, s, hs, hf⟩ := h
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hs
  refine ⟨blk, hblk, k, s, hk, ?_⟩
  obtain ⟨dsts, inst⟩ := s
  rcases hd : dsts with _ | ⟨⟨a₀, T₀⟩, _ | ⟨_, _⟩⟩ <;>
    rcases hi : inst with i | ⟨bt, b, is⟩ | ⟨x, l⟩ | ⟨x, ty⟩ | ⟨T₁, args⟩ | ⟨ag, kk⟩ <;>
    simp only [hd, hi] at hf <;> (try (simp at hf; done))
  · cases i <;> try (simp at hf; done)
    rename_i addr T₁
    simp only at hf
    by_cases hT : (decide (T₀ = T₁) && !Ty.value T₀) = true
    · rw [ite_eq_left hT] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hT
      exact .inr (.inr ⟨T₀, addr, rfl, by rw [hT.1], hT.2⟩)
    · rw [ite_eq_right hT] at hf; cases hf
  · by_cases hT : T₀ = T₁
    · rw [ite_eq_left hT] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact .inl ⟨T₀, args, rfl, by rw [hT]⟩
    · rw [ite_eq_right hT] at hf; cases hf
  · cases ag with
    | var src =>
      try simp only at hf
      by_cases hv : Ty.value T₀ = true
      · rw [ite_eq_left hv] at hf; cases hf
      · rw [ite_eq_right hv] at hf
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact .inr (.inl ⟨T₀, src, kk, rfl, rfl, by simpa using hv⟩)
    | imm _ _ => simp at hf

theorem aggDefs_ids {f : HFunc} {a : Nat} (ha : a ∈ (aggDefs f).map (·.1)) : a ∈ f.ids := by
  obtain ⟨⟨a', d⟩, hm, rfl⟩ := List.mem_map.mp ha
  obtain ⟨blk, hblk, k, s, hk, hd⟩ := aggDefs_mem hm
  refine (Cfg.HFunc.blockIn hblk).dsts _ (List.mem_of_getElem? hk) (a', d.ty) ?_
  rcases hd with ⟨T, args, rfl, rfl⟩ | ⟨τ, src, j, rfl, rfl, -⟩ | ⟨T, addr, rfl, rfl, -⟩ <;>
    simp [AggDef.ty]

/-- The operands an `agg.make` of the input uses are ids of the function. -/
theorem aggDefs_keys {f : HFunc} {a : Nat} {T : Ty} {args : List AggArg}
    (h : (aggDefs f).lookup a = some (.make T args)) :
    ∀ o ∈ args.filterMap AggArg.operand?, ∀ y ∈ o.ids, y ∈ f.ids := by
  obtain ⟨blk, hblk, k, s, hk, hd⟩ := aggDefs_mem (Steps.mem_of_lookup h)
  have := (Cfg.HFunc.blockIn hblk).ops _ (List.mem_of_getElem? hk)
  rcases hd with ⟨T', args', hd', rfl⟩ | ⟨τ, src, j, hd', -⟩ | ⟨T', addr, hd', -⟩
  · cases hd'
    have h2 : KeysOps f.ids (args.filterMap AggArg.operand?) := by
      simpa only [HInst.ops] using this
    exact h2
  · cases hd'
  · cases hd'

/-! ## `bodyOk` -/

section bodyOk

variable {structs : List (String × List Ty)} {decls : List (Nat × Ty)}
  {D : List (Nat × AggDef)} {m : LegMap}

theorem bodyOk_nil {body' : List HStmt} {r : Found} (h : bodyOk structs decls D m [] body' = .ok r) :
    body' = [] ∧ r = Found.empty := by
  cases body' with
  | nil => simp only [bodyOk, Except.ok.injEq] at h; exact ⟨rfl, h.symm⟩
  | cons _ _ => simp [bodyOk] at h

theorem bodyOk_make {s : HStmt} {rest body' : List HStmt} {r : Found} {a : Nat} {T : Ty}
    {args : List AggArg} (h : bodyOk structs decls D m (s :: rest) body' = .ok r)
    (hcl : classify s = .make a T args) :
    ∃ srcs, D.lookup a = some (.make T args) ∧
      aggSrcs structs decls D m sizeFuel a T = .ok srcs ∧
      ((m.slotOf.lookup a = none ∧ bodyOk structs decls D m rest body' = .ok r) ∨
        ∃ sl ls gs lds body'' r', m.slotOf.lookup a = some sl ∧ m.slots.lookup sl = some T ∧
          aggLayout structs T = some ls ∧
          copyWin T (.var sl) (m.rn) ls srcs body' = some (gs, lds, body'') ∧
          bodyOk structs decls D m rest body'' = .ok r' ∧
          r = Found.cons gs lds [(a, sl)] [] r') := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup a = x := ⟨_, rfl⟩
  rw [hD] at h
  rcases x with _ | ⟨T₀, args₀⟩ | ⟨τ₀, s₀, j₀⟩ | ⟨T₀, addr₀⟩
  · simp at h
  · simp only at h
    by_cases hne : T₀ ≠ T ∨ args₀ ≠ args
    · rw [ite_eq_left hne] at h; simp at h
    rw [ite_eq_right hne] at h
    have hT : T₀ = T := by
      by_contra h1
      exact hne (.inl h1)
    have hargs : args₀ = args := by
      by_contra h2
      exact hne (.inr h2)
    rw [hT, hargs] at hD
    obtain ⟨y, hy⟩ : ∃ y, aggSrcs structs decls D m sizeFuel a T = y := ⟨_, rfl⟩
    rw [hy] at h
    rcases y with e | srcs
    · simp at h
    simp only at h
    obtain ⟨z, hso⟩ : ∃ z, m.slotOf.lookup a = z := ⟨_, rfl⟩
    rw [hso] at h
    rcases z with _ | sl
    · simp only at h
      exact ⟨srcs, hD, hy, .inl ⟨hso, h⟩⟩
    · simp only at h
      by_cases hsl : m.slots.lookup sl ≠ some T
      · rw [ite_eq_left hsl] at h; simp at h
      rw [ite_eq_right hsl] at h
      have hsl' : m.slots.lookup sl = some T := by simpa using hsl
      obtain ⟨l, hl⟩ : ∃ l, aggLayout structs T = l := ⟨_, rfl⟩
      rw [hl] at h
      rcases l with _ | ls
      · simp at h
      simp only at h
      obtain ⟨w, hw⟩ : ∃ w, copyWin T (.var sl) (m.rn) ls srcs body' = w := ⟨_, rfl⟩
      rw [hw] at h
      rcases w with _ | ⟨gs, lds, body''⟩
      · simp at h
      simp only at h
      obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m rest body'' = q := ⟨_, rfl⟩
      rw [hrest] at h
      rcases q with e | r'
      · simp [Except.map] at h
      simp only [Except.map, Except.ok.injEq] at h
      exact ⟨srcs, hD, hy, .inr ⟨sl, ls, gs, lds, body'', r', hso, hsl', hl, hw, hrest, h.symm⟩⟩
  · simp at h
  · simp at h

theorem bodyOk_extract_scalar {s : HStmt} {rest body' : List HStmt} {r : Found} {v : Nat} {τ : Ty}
    {a j : Nat} (h : bodyOk structs decls D m (s :: rest) body' = .ok r)
    (hcl : classify s = .extract v τ a j) (hτ : Ty.value τ = true)
    (hpv : projView structs D sizeFuel a = none) :
    ∃ d sl ls off g l rest', D.lookup a = some d ∧ m.slotOf.lookup a = some sl ∧
      aggLayout structs d.ty = some ls ∧ fieldOffset structs d.ty j = some off ∧
      (d.ty.fieldTys structs).bind (·[j]?) = some τ ∧ ls[off]? = some ⟨[j], τ⟩ ∧
      m.slots.lookup sl = some d.ty ∧ m.ren.lookup v = some l ∧
      body' = loadStmts d.ty sl ⟨[j], τ⟩ g l ++ rest' ∧
      ∃ r', bodyOk structs decls D m rest rest' = .ok r' ∧
        r = Found.cons [g] [] [] [(v, l)] r' := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup a = x := ⟨_, rfl⟩
  obtain ⟨z, hso⟩ : ∃ z, m.slotOf.lookup a = z := ⟨_, rfl⟩
  rw [hD, hpv, hso] at h
  rcases x with _ | d
  · simp at h
  rcases z with _ | sl
  · simp at h
  simp only [hτ, ↓reduceIte] at h
  cases body' with
  | nil => simp at h
  | cons s₁ body₁ =>
    cases body₁ with
    | nil => simp at h
    | cons s₂ rest' =>
      simp only at h
      obtain ⟨d₁, hd₁⟩ : ∃ d₁, s₁.dsts = d₁ := ⟨_, rfl⟩
      obtain ⟨d₂, hd₂⟩ : ∃ d₂, s₂.dsts = d₂ := ⟨_, rfl⟩
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, aggLayout structs d.ty = y₁ := ⟨_, rfl⟩
      obtain ⟨y₂, hy₂⟩ : ∃ y₂, fieldOffset structs d.ty j = y₂ := ⟨_, rfl⟩
      rw [hd₁, hd₂, hy₁, hy₂] at h
      rcases d₁ with _ | ⟨⟨g, ty₁⟩, _ | ⟨_, _⟩⟩ <;>
        rcases d₂ with _ | ⟨⟨l, ty₂⟩, _ | ⟨_, _⟩⟩ <;> rcases y₁ with _ | ls <;>
        rcases y₂ with _ | off <;> simp only at h <;> try simp at h
      by_cases hc : (d.ty.fieldTys structs).bind (·[j]?) = some τ ∧ ls[off]? = some ⟨[j], τ⟩ ∧
          m.slots.lookup sl = some d.ty ∧ m.ren.lookup v = some l ∧
          [s₁, s₂] = loadStmts d.ty sl ⟨[j], τ⟩ g l
      · rw [ite_eq_left hc] at h
        obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m rest rest' = q := ⟨_, rfl⟩
        rw [hrest] at h
        rcases q with e | r'
        · simp [Except.map] at h
        · simp only [Except.map, Except.ok.injEq] at h
          obtain ⟨hf, hl, hsl, hrn, hw⟩ := hc
          refine ⟨d, sl, ls, off, g, l, rest', hD, hso, hy₁, hy₂, hf, hl, hsl, hrn, ?_, r', hrest,
            h.symm⟩
          rw [← hw]
          rfl
      · rw [ite_eq_right hc] at h; simp at h

theorem bodyOk_extract_agg {s : HStmt} {rest body' : List HStmt} {r : Found} {v : Nat} {τ : Ty}
    {a j : Nat} (h : bodyOk structs decls D m (s :: rest) body' = .ok r)
    (hcl : classify s = .extract v τ a j) (hτ : Ty.value τ = false)
    (hpv : projView structs D sizeFuel a = none) :
    ∃ d sl dsl ls srcs gs lds body'' r', D.lookup a = some d ∧ m.slotOf.lookup a = some sl ∧
      D.lookup v = some (.ext τ a j) ∧ m.slotOf.lookup v = some dsl ∧
      m.slots.lookup sl = some d.ty ∧ m.slots.lookup dsl = some τ ∧
      extSrcs structs sl d.ty τ j = .ok (ls, srcs) ∧
      copyWin τ (.var dsl) (m.rn) ls srcs body' = some (gs, lds, body'') ∧
      bodyOk structs decls D m rest body'' = .ok r' ∧
      r = Found.cons gs lds [(v, dsl)] [] r' := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup a = x := ⟨_, rfl⟩
  obtain ⟨z, hso⟩ : ∃ z, m.slotOf.lookup a = z := ⟨_, rfl⟩
  rw [hD, hpv, hso] at h
  rcases x with _ | d
  · simp at h
  rcases z with _ | sl
  · simp at h
  simp only [hτ, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨x₂, hD₂⟩ : ∃ x, D.lookup v = x := ⟨_, rfl⟩
  obtain ⟨z₂, hso₂⟩ : ∃ z, m.slotOf.lookup v = z := ⟨_, rfl⟩
  rw [hD₂, hso₂] at h
  rcases x₂ with _ | ⟨T₀, args₀⟩ | ⟨τ₀, a₀, j₀⟩ | ⟨T₀, addr₀⟩
  · simp at h
  · simp at h
  rotate_left
  · simp at h
  rcases z₂ with _ | dsl
  · simp at h
  simp only at h
  by_cases hne : τ₀ ≠ τ ∨ a₀ ≠ a ∨ j₀ ≠ j
  · rw [ite_eq_left hne] at h; simp at h
  rw [ite_eq_right hne] at h
  have h1 : τ₀ = τ := by
    by_contra hh
    exact hne (.inl hh)
  have h2 : a₀ = a := by
    by_contra hh
    exact hne (.inr (.inl hh))
  have h3 : j₀ = j := by
    by_contra hh
    exact hne (.inr (.inr hh))
  rw [h1, h2, h3] at hD₂
  by_cases hsl : m.slots.lookup sl ≠ some d.ty ∨ m.slots.lookup dsl ≠ some τ
  · rw [ite_eq_left hsl] at h; simp at h
  rw [ite_eq_right hsl] at h
  have hsl₁ : m.slots.lookup sl = some d.ty := by
    by_contra hh
    exact hsl (.inl hh)
  have hsl₂ : m.slots.lookup dsl = some τ := by
    by_contra hh
    exact hsl (.inr hh)
  obtain ⟨y, hy⟩ : ∃ y, extSrcs structs sl d.ty τ j = y := ⟨_, rfl⟩
  rw [hy] at h
  rcases y with e | ⟨ls, srcs⟩
  · simp at h
  simp only at h
  obtain ⟨w, hw⟩ : ∃ w, copyWin τ (.var dsl) (m.rn) ls srcs body' = w := ⟨_, rfl⟩
  rw [hw] at h
  rcases w with _ | ⟨gs, lds, body''⟩
  · simp at h
  simp only at h
  obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m rest body'' = q := ⟨_, rfl⟩
  rw [hrest] at h
  rcases q with e | r'
  · simp [Except.map] at h
  simp only [Except.map, Except.ok.injEq] at h
  exact ⟨d, sl, dsl, ls, srcs, gs, lds, body'', r', hD, hso, hD₂, hso₂, hsl₁, hsl₂, hy, hw, hrest,
    h.symm⟩

theorem bodyOk_extract_vscalar {s : HStmt} {rest body' : List HStmt} {r : Found} {v : Nat}
    {τ : Ty} {a j rt fl cnt : Nat} (h : bodyOk structs decls D m (s :: rest) body' = .ok r)
    (hcl : classify s = .extract v τ a j) (hτ : Ty.value τ = true)
    (hpv : projView structs D sizeFuel a = some (rt, fl, cnt)) :
    ∃ d ls off pairs l rT ad r', D.lookup a = some d ∧
      (d.ty.fieldTys structs).bind (·[j]?) = some τ ∧ aggLayout structs d.ty = some ls ∧
      fieldOffset structs d.ty j = some off ∧ ls[off]? = some ⟨[j], τ⟩ ∧
      m.snaps.lookup rt = some pairs ∧ D.lookup rt = some (.load rT ad) ∧
      pairs.lookup (fl + off) = some l ∧ m.views.lookup v = some l ∧
      bodyOk structs decls D m rest body' = .ok r' ∧ r = Found.consView v l r' := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup a = x := ⟨_, rfl⟩
  rw [hD, hpv] at h
  rcases x with _ | d
  · simp at h
  simp only at h
  by_cases hfj : (d.ty.fieldTys structs).bind (·[j]?) ≠ some τ
  · rw [ite_eq_left hfj] at h; simp at h
  rw [ite_eq_right hfj] at h
  have hfj' : (d.ty.fieldTys structs).bind (·[j]?) = some τ := by simpa using hfj
  simp only [hτ, ↓reduceIte] at h
  obtain ⟨y₁, hy₁⟩ : ∃ y, aggLayout structs d.ty = y := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y, fieldOffset structs d.ty j = y := ⟨_, rfl⟩
  obtain ⟨y₃, hy₃⟩ : ∃ y, m.snaps.lookup rt = y := ⟨_, rfl⟩
  obtain ⟨y₄, hy₄⟩ : ∃ y, D.lookup rt = y := ⟨_, rfl⟩
  rw [hy₁, hy₂, hy₃, hy₄] at h
  rcases y₁ with _ | ls
  · simp at h
  rcases y₂ with _ | off
  · simp at h
  rcases y₃ with _ | pairs
  · simp at h
  rcases y₄ with _ | ⟨T₀, args₀⟩ | ⟨τ₀, a₀, j₀⟩ | ⟨rT, ad⟩
  · simp at h
  · simp at h
  · simp at h
  simp only at h
  obtain ⟨y₅, hy₅⟩ : ∃ y, pairs.lookup (fl + off) = y := ⟨_, rfl⟩
  rw [hy₅] at h
  rcases y₅ with _ | l
  · simp at h
  simp only at h
  by_cases hc : ls[off]? = some ⟨[j], τ⟩ ∧
      ((aggLayout structs rT).bind (·[fl + off]?)).map (·.ty) = some τ ∧ m.views.lookup v = some l
  · rw [ite_eq_left hc] at h
    obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m rest body' = q := ⟨_, rfl⟩
    rw [hrest] at h
    rcases q with e | r'
    · simp [Except.map] at h
    · simp only [Except.map, Except.ok.injEq] at h
      exact ⟨d, ls, off, pairs, l, rT, ad, r', hD, hfj', hy₁, hy₂, hc.1, hy₃, hy₄, hy₅, hc.2.2,
        hrest, h.symm⟩
  · rw [ite_eq_right hc] at h; simp at h

theorem bodyOk_extract_vagg {s : HStmt} {rest body' : List HStmt} {r : Found} {v : Nat}
    {τ : Ty} {a j rt fl cnt : Nat} (h : bodyOk structs decls D m (s :: rest) body' = .ok r)
    (hcl : classify s = .extract v τ a j) (hτ : Ty.value τ = false)
    (hpv : projView structs D sizeFuel a = some (rt, fl, cnt)) :
    ∃ d, D.lookup a = some d ∧ (d.ty.fieldTys structs).bind (·[j]?) = some τ ∧
      D.lookup v = some (.ext τ a j) ∧ m.slotOf.lookup v = none ∧
      (projView structs D sizeFuel v).isSome = true ∧
      bodyOk structs decls D m rest body' = .ok r := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup a = x := ⟨_, rfl⟩
  rw [hD, hpv] at h
  rcases x with _ | d
  · simp at h
  simp only at h
  by_cases hfj : (d.ty.fieldTys structs).bind (·[j]?) ≠ some τ
  · rw [ite_eq_left hfj] at h; simp at h
  rw [ite_eq_right hfj] at h
  have hfj' : (d.ty.fieldTys structs).bind (·[j]?) = some τ := by simpa using hfj
  simp only [hτ, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨x₂, hD₂⟩ : ∃ x, D.lookup v = x := ⟨_, rfl⟩
  rw [hD₂] at h
  rcases x₂ with _ | ⟨T₀, args₀⟩ | ⟨τ₀, a₀, j₀⟩ | ⟨T₀, addr₀⟩
  · simp at h
  · simp at h
  rotate_left
  · simp at h
  simp only at h
  by_cases hne : τ₀ ≠ τ ∨ a₀ ≠ a ∨ j₀ ≠ j
  · rw [ite_eq_left hne] at h; simp at h
  rw [ite_eq_right hne] at h
  have h1 : τ₀ = τ := by
    by_contra hh
    exact hne (.inl hh)
  have h2 : a₀ = a := by
    by_contra hh
    exact hne (.inr (.inl hh))
  have h3 : j₀ = j := by
    by_contra hh
    exact hne (.inr (.inr hh))
  rw [h1, h2, h3] at hD₂
  by_cases hs : m.slotOf.lookup v ≠ none
  · rw [ite_eq_left hs] at h; simp at h
  rw [ite_eq_right hs] at h
  have hs' : m.slotOf.lookup v = none := by
    by_contra hh
    exact hs hh
  by_cases hp : (projView structs D sizeFuel v).isNone = true
  · rw [ite_eq_left hp] at h; simp at h
  rw [ite_eq_right hp] at h
  have hp' : (projView structs D sizeFuel v).isSome = true := by
    cases hq : projView structs D sizeFuel v with
    | none => exact absurd (by simp [hq]) hp
    | some _ => rfl
  exact ⟨d, hD, hfj', hD₂, hs', hp', h⟩

theorem bodyOk_load {s : HStmt} {rest body' : List HStmt} {r : Found} {rr : Nat} {T : Ty}
    {addr : Operand} (h : bodyOk structs decls D m (s :: rest) body' = .ok r)
    (hcl : classify s = .load rr T addr) :
    ∃ ls pairs gs ids body'' r', D.lookup rr = some (.load T addr) ∧
      valueOp decls addr = true ∧ m.slotOf.lookup rr = none ∧ aggLayout structs T = some ls ∧
      m.snaps.lookup rr = some pairs ∧ snapsOk ls.length 0 pairs = true ∧
      loadWin T (renOp m.rn addr) ls pairs body' = some (gs, ids, body'') ∧
      bodyOk structs decls D m rest body'' = .ok r' ∧
      r = Found.consLoad rr pairs gs ids r' := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup rr = x := ⟨_, rfl⟩
  rw [hD] at h
  rcases x with _ | ⟨T₀, args₀⟩ | ⟨τ₀, s₀, j₀⟩ | ⟨T₀, addr₀⟩
  · simp at h
  · simp at h
  · simp at h
  simp only at h
  by_cases hne : T₀ ≠ T ∨ addr₀ ≠ addr
  · rw [ite_eq_left hne] at h; simp at h
  rw [ite_eq_right hne] at h
  have hT : T₀ = T := by
    by_contra hh
    exact hne (.inl hh)
  have ha : addr₀ = addr := by
    by_contra hh
    exact hne (.inr hh)
  rw [hT, ha] at hD
  by_cases hv : (!valueOp decls addr) = true
  · rw [ite_eq_left hv] at h; simp at h
  rw [ite_eq_right hv] at h
  have hv' : valueOp decls addr = true := by simpa using hv
  by_cases hs : m.slotOf.lookup rr ≠ none
  · rw [ite_eq_left hs] at h; simp at h
  rw [ite_eq_right hs] at h
  have hs' : m.slotOf.lookup rr = none := by
    by_contra hh
    exact hs hh
  obtain ⟨y₁, hy₁⟩ : ∃ y, aggLayout structs T = y := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y, m.snaps.lookup rr = y := ⟨_, rfl⟩
  rw [hy₁, hy₂] at h
  rcases y₁ with _ | ls
  · simp at h
  rcases y₂ with _ | pairs
  · simp at h
  simp only at h
  by_cases hso : (!snapsOk ls.length 0 pairs) = true
  · rw [ite_eq_left hso] at h; simp at h
  rw [ite_eq_right hso] at h
  have hso' : snapsOk ls.length 0 pairs = true := by simpa using hso
  obtain ⟨w, hw⟩ : ∃ w, loadWin T (renOp m.rn addr) ls pairs body' = w := ⟨_, rfl⟩
  rw [hw] at h
  rcases w with _ | ⟨gs, ids, body''⟩
  · simp at h
  simp only at h
  obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m rest body'' = q := ⟨_, rfl⟩
  rw [hrest] at h
  rcases q with e | r'
  · simp [Except.map] at h
  simp only [Except.map, Except.ok.injEq] at h
  exact ⟨ls, pairs, gs, ids, body'', r', hD, hv', hs', hy₁, hy₂, hso', hw, hrest, h.symm⟩

theorem bodyOk_store {s : HStmt} {rest body' : List HStmt} {r : Found} {dst : Operand} {a : Nat}
    {T : Ty} (h : bodyOk structs decls D m (s :: rest) body' = .ok r)
    (hcl : classify s = .store dst a T) :
    ∃ d ls srcs gs lds body'' r', D.lookup a = some d ∧ d.ty = T ∧ valueOp decls dst = true ∧
      aggLayout structs T = some ls ∧ aggSrcs structs decls D m sizeFuel a T = .ok srcs ∧
      copyWin T (renOp (m.rn) dst) (m.rn) ls srcs body' =
        some (gs, lds, body'') ∧
      bodyOk structs decls D m rest body'' = .ok r' ∧ r = Found.cons gs lds [] [] r' := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup a = x := ⟨_, rfl⟩
  rw [hD] at h
  rcases x with _ | d
  · simp at h
  simp only at h
  by_cases hT : d.ty ≠ T
  · rw [ite_eq_left hT] at h; simp at h
  rw [ite_eq_right hT] at h
  have hT' : d.ty = T := by simpa using hT
  by_cases hv : (!valueOp decls dst) = true
  · rw [ite_eq_left hv] at h; simp at h
  rw [ite_eq_right hv] at h
  have hv' : valueOp decls dst = true := by simpa using hv
  obtain ⟨l, hl⟩ : ∃ l, aggLayout structs T = l := ⟨_, rfl⟩
  rw [hl] at h
  rcases l with _ | ls
  · simp at h
  simp only at h
  obtain ⟨y, hy⟩ : ∃ y, aggSrcs structs decls D m sizeFuel a T = y := ⟨_, rfl⟩
  rw [hy] at h
  rcases y with e | srcs
  · simp at h
  simp only at h
  obtain ⟨w, hw⟩ : ∃ w, copyWin T (renOp (m.rn) dst) (m.rn) ls srcs body' =
      w := ⟨_, rfl⟩
  rw [hw] at h
  rcases w with _ | ⟨gs, lds, body''⟩
  · simp at h
  simp only at h
  obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m rest body'' = q := ⟨_, rfl⟩
  rw [hrest] at h
  rcases q with e | r'
  · simp [Except.map] at h
  simp only [Except.map, Except.ok.injEq] at h
  exact ⟨d, ls, srcs, gs, lds, body'', r', hD, hT', hv', hl, hy, hw, hrest, h.symm⟩

theorem bodyOk_plain {s : HStmt} {rest body' : List HStmt} {r : Found}
    (h : bodyOk structs decls D m (s :: rest) body' = .ok r) (hcl : classify s = .plain) :
    ∃ s' rest', body' = s' :: rest' ∧ plainOk (m.rn) s s' = true ∧
      bodyOk structs decls D m rest rest' = .ok r := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  cases body' with
  | nil => simp at h
  | cons s' rest' =>
    simp only at h
    by_cases hp : plainOk (m.rn) s s' = true
    · rw [ite_eq_left hp] at h
      exact ⟨s', rest', rfl, hp, h⟩
    · rw [ite_eq_right hp] at h; simp at h

theorem loadWin_ids {T : Ty} {base : Operand} {ls : List Leaf} :
    ∀ (pairs : List (Nat × Nat)) (body gs ids : List _) (rest : List HStmt),
      loadWin T base ls pairs body = some (gs, ids, rest) → ids = pairs.map (·.2)
  | [], body, gs, ids, rest, h => by
    obtain ⟨-, rfl, -⟩ := loadWin_nil_inv h
    rfl
  | (i, l) :: ps, body, gs, ids, rest, h => by
    obtain ⟨leaf, g, gs', ids', body₂, -, -, -, rfl, hw⟩ := loadWin_cons_inv h
    simp only [List.map_cons]
    rw [loadWin_ids ps body₂ gs' ids' rest hw]

/-- What `bodyOk` finds of the statements `ss` that the proof reads: the pairs of an aggregate and its
    slot are slots of the right type, the loads are those of the snapshots, each renamed scalar
    `extract_value` of a loaded aggregate is a statement of `ss` that reads the leaf of a snapshot. -/
def FoundOk (structs : List (String × List Ty)) (D : List (Nat × AggDef)) (m : LegMap)
    (ss : List HStmt) (r : Found) : Prop :=
  (∀ p ∈ r.slotOf, ∃ d, D.lookup p.1 = some d ∧ m.slots.lookup p.2 = some d.ty) ∧
  r.mloads = r.snaps.flatMap (fun p => p.2.map (·.2)) ∧
  ∀ p ∈ r.views, ∃ s ∈ ss, ∃ (τ : Ty) (a j rt fl cnt : Nat) (pairs : List (Nat × Nat)) (idx : Nat),
    classify s = .extract p.1 τ a j ∧ Ty.value τ = true ∧
    projView structs D sizeFuel a = some (rt, fl, cnt) ∧ m.snaps.lookup rt = some pairs ∧
    (idx, p.2) ∈ pairs

theorem FoundOk.empty {structs D m ss} : FoundOk structs D m ss Found.empty :=
  ⟨fun p hp => by simp [Found.empty] at hp, rfl, fun p hp => by simp [Found.empty] at hp⟩

theorem FoundOk.mono {structs D m ss ss' r} (h : FoundOk structs D m ss r) (hs : ∀ s ∈ ss, s ∈ ss') :
    FoundOk structs D m ss' r :=
  ⟨h.1, h.2.1, fun p hp => by
    obtain ⟨s, hs₁, rest⟩ := h.2.2 p hp
    exact ⟨s, hs s hs₁, rest⟩⟩

theorem bodyOk_found : ∀ (body body' : List HStmt) (r : Found),
    bodyOk structs decls D m body body' = .ok r → FoundOk structs D m body r
  | [], body', r, h => by
    obtain ⟨-, rfl⟩ := bodyOk_nil h
    exact FoundOk.empty
  | s :: rest, body', r, h => by
    have hmono : ∀ {r' : Found}, FoundOk structs D m rest r' → FoundOk structs D m (s :: rest) r' :=
      fun hf => hf.mono fun x hx => List.mem_cons_of_mem _ hx
    cases hcl : classify s with
    | make a T args =>
      obtain ⟨srcs, hD, -, hcase⟩ := bodyOk_make h hcl
      rcases hcase with ⟨-, hr⟩ | ⟨sl, ls, gs, lds, body'', r', hso, hsl, -, -, hr', rfl⟩
      · exact hmono (bodyOk_found rest body' r hr)
      · obtain ⟨h1, h2, h3⟩ := hmono (bodyOk_found rest body'' r' hr')
        refine ⟨fun p hp => ?_, h2, h3⟩
        simp only [Found.cons, List.mem_append, List.mem_singleton] at hp
        rcases hp with rfl | hp
        · exact ⟨.make T args, hD, hsl⟩
        · exact h1 p hp
    | extract v τ a j =>
      by_cases hτ : Ty.value τ = true
      · rcases hpv : projView structs D sizeFuel a with _ | ⟨rt, fl, cnt⟩
        · obtain ⟨d, sl, ls, off, g, l, rest', -, -, -, -, -, -, -, -, -, r', hr', rfl⟩ :=
            bodyOk_extract_scalar h hcl hτ hpv
          exact hmono (bodyOk_found rest rest' r' hr')
        · obtain ⟨d, ls, off, pairs, l, rT, ad, r', -, -, -, -, -, hsn, -, hlk, -, hr', rfl⟩ :=
            bodyOk_extract_vscalar h hcl hτ hpv
          obtain ⟨h1, h2, h3⟩ := hmono (bodyOk_found rest body' r' hr')
          refine ⟨h1, h2, fun p hp => ?_⟩
          simp only [Found.consView, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨s, List.mem_cons_self .., τ, a, j, rt, fl, cnt, pairs, fl + off, hcl, hτ, hpv,
              hsn, Steps.mem_of_lookup hlk⟩
          · exact h3 p hp
      · have hτ' : Ty.value τ = false := by simpa using hτ
        rcases hpv : projView structs D sizeFuel a with _ | ⟨rt, fl, cnt⟩
        · obtain ⟨d, sl, dsl, ls, srcs, gs, lds, body'', r', -, -, hD₂, -, -, hsl₂, -, -, hr', rfl⟩ :=
            bodyOk_extract_agg h hcl hτ' hpv
          obtain ⟨h1, h2, h3⟩ := hmono (bodyOk_found rest body'' r' hr')
          refine ⟨fun p hp => ?_, h2, h3⟩
          simp only [Found.cons, List.mem_append, List.mem_singleton] at hp
          rcases hp with rfl | hp
          · exact ⟨.ext τ a j, hD₂, hsl₂⟩
          · exact h1 p hp
        · obtain ⟨d, -, -, -, -, -, hr'⟩ := bodyOk_extract_vagg h hcl hτ' hpv
          exact hmono (bodyOk_found rest body' r hr')
    | store dst a T =>
      obtain ⟨d, ls, srcs, gs, lds, body'', r', -, -, -, -, -, -, hr', rfl⟩ := bodyOk_store h hcl
      exact hmono (bodyOk_found rest body'' r' hr')
    | load rr T addr =>
      obtain ⟨ls, pairs, gs, ids, body'', r', -, -, -, -, -, -, hw, hr', rfl⟩ := bodyOk_load h hcl
      obtain ⟨h1, h2, h3⟩ := hmono (bodyOk_found rest body'' r' hr')
      refine ⟨h1, ?_, h3⟩
      simp only [Found.consLoad, List.flatMap_cons]
      rw [h2, loadWin_ids pairs _ gs ids body'' hw]
    | plain =>
      obtain ⟨s', rest', -, -, hr'⟩ := bodyOk_plain h hcl
      exact hmono (bodyOk_found rest rest' r hr')

end bodyOk

/-! ## The blocks -/

/-- One block of the output against the input's: what `blocksOk` checks of it, the new pointers
    and temporaries of its windows among `geps` and `lds`. -/
structure BlkSpec (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) (geps lds : List Nat) (first : Bool)
    (b' b : HBlock) : Prop where
  id : b'.id = b.id
  phis : b'.phis = b.phis.map (mapPhi (renOp (m.rn)))
  phiV : ∀ φ ∈ b.phis, Ty.value φ.ty = true
  term : b'.term = b.term.mapOps (renOp (m.rn))
  pre : first = true → b'.body.take m.slots.length = slotStmts m.slots
  body : ∃ r, bodyOk structs decls D m b.body
      (if first then b'.body.drop m.slots.length else b'.body) = .ok r ∧
      (∀ g ∈ r.geps, g ∈ geps) ∧ (∀ x ∈ r.lds, x ∈ lds)

/-- The blocks, one by one. -/
def BlksSpec (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) (geps lds : List Nat) :
    Bool → List HBlock → List HBlock → Prop
  | first, b' :: bs', b :: bs =>
    BlkSpec structs decls D m geps lds first b' b ∧ BlksSpec structs decls D m geps lds false bs' bs
  | _, [], [] => True
  | _, _, _ => False

theorem BlksSpec.mono {structs decls D m} {geps geps' lds lds' : List Nat}
    (hs : ∀ g ∈ geps, g ∈ geps') (hl : ∀ x ∈ lds, x ∈ lds') :
    ∀ {first : Bool} {bs' bs : List HBlock}, BlksSpec structs decls D m geps lds first bs' bs →
      BlksSpec structs decls D m geps' lds' first bs' bs
  | first, [], [], _ => trivial
  | first, b' :: bs', b :: bs, ⟨hb, hr⟩ =>
    ⟨⟨hb.id, hb.phis, hb.phiV, hb.term, hb.pre, by
      obtain ⟨r, hr₁, hr₂, hr₃⟩ := hb.body
      exact ⟨r, hr₁, fun g hg => hs g (hr₂ g hg), fun x hx => hl x (hr₃ x hx)⟩⟩,
      BlksSpec.mono hs hl hr⟩
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem blocksOk_spec {structs decls D m} :
    ∀ (bs bs' : List HBlock) (first : Bool) (r : Found),
      blocksOk structs decls D m first bs bs' = .ok r →
      BlksSpec structs decls D m r.geps r.lds first bs' bs ∧
        FoundOk structs D m (bs.flatMap (·.body)) r
  | [], [], first, r, h => by
    simp only [blocksOk, Except.ok.injEq] at h
    subst h
    exact ⟨trivial, FoundOk.empty⟩
  | [], _ :: _, first, r, h => by simp [blocksOk] at h
  | _ :: _, [], first, r, h => by simp [blocksOk] at h
  | b :: bs, b' :: bs', first, r, h => by
    simp only [blocksOk] at h
    by_cases h1 : b'.id ≠ b.id
    · rw [ite_eq_left h1] at h; simp at h
    rw [ite_eq_right h1] at h
    by_cases h2 : b'.phis ≠ b.phis.map (mapPhi (renOp (m.rn)))
    · rw [ite_eq_left h2] at h; simp at h
    rw [ite_eq_right h2] at h
    by_cases h3 : (!b.phis.all (fun φ => Ty.value φ.ty)) = true
    · rw [ite_eq_left h3] at h; simp at h
    rw [ite_eq_right h3] at h
    by_cases h4 : b'.term ≠ b.term.mapOps (renOp (m.rn))
    · rw [ite_eq_left h4] at h; simp at h
    rw [ite_eq_right h4] at h
    by_cases h5 : (first && decide (b'.body.take m.slots.length ≠ slotStmts m.slots)) = true
    · rw [ite_eq_left h5] at h; simp at h
    rw [ite_eq_right h5] at h
    obtain ⟨y, hy⟩ : ∃ y, bodyOk structs decls D m b.body
        (if first then b'.body.drop m.slots.length else b'.body) = y := ⟨_, rfl⟩
    rw [hy] at h
    rcases y with e | rb
    · simp at h
    simp only at h
    obtain ⟨q, hq⟩ : ∃ q, blocksOk structs decls D m false bs bs' = q := ⟨_, rfl⟩
    rw [hq] at h
    rcases q with e | rr
    · simp at h
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨hrest, hrest'⟩ := blocksOk_spec bs bs' false rr hq
    have hfb := bodyOk_found _ _ rb hy
    obtain ⟨f1, f2, f3⟩ := hfb.mono (ss' := (b :: bs).flatMap (·.body)) (fun x hx => by
      simp only [List.flatMap_cons, List.mem_append]; exact .inl hx)
    obtain ⟨g1, g2, g3⟩ := hrest'.mono (ss' := (b :: bs).flatMap (·.body)) (fun x hx => by
      simp only [List.flatMap_cons, List.mem_append]; exact .inr hx)
    refine ⟨⟨⟨by simpa using h1, by simpa using h2, ?_, by simpa using h4, ?_, ?_⟩,
      hrest.mono (fun g hg => List.mem_append_right _ hg)
        (fun x hx => List.mem_append_right _ hx)⟩, ?_, ?_, ?_⟩
    · intro φ hφ
      simpa using (List.all_eq_true.mp (by simpa using h3) φ hφ)
    · intro hf
      simp only [hf, Bool.true_and, decide_eq_true_eq, ne_eq, not_not] at h5
      exact h5
    · exact ⟨rb, hy, fun g hg => List.mem_append_left _ hg, fun x hx => List.mem_append_left _ hx⟩
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · exact f1 p hp
      · exact g1 p hp
    · simp only [List.flatMap_append, f2, g2]
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · exact f3 p hp
      · exact g3 p hp

/-! ## What an accepted pair gives -/

theorem idSet_find (f : HFunc) (x : Nat) :
    (idSet f).find? x = if x ∈ f.ids then some () else none := S11a.idSet_find f x

/-- The ids of the loads of the snapshots. -/
def LegMap.snapIds (m : LegMap) : List Nat := m.snaps.flatMap fun p => p.2.map (·.2)

/-- What `whyWith` checks, unfolded: `geps` are the new pointers of the windows and `lds` the
    temporaries of the copies. -/
structure Spec (structs : List (String × List Ty)) (f f' : HFunc) (m : LegMap)
    (geps lds : List Nat) : Prop where
  hP : hPre f = true
  name : f'.name = f.name
  params : f'.params = f.params
  blocks : BlksSpec structs f.decls (aggDefs f) m geps lds true f'.blocks f.blocks
  slots_agg : ∀ p ∈ m.slots, (aggLayout structs p.2).isSome = true
  D_nodup : ((aggDefs f).map (·.1) ++ m.ren.map (·.1)).Nodup
  views_nodup : ((aggDefs f).map (·.1) ++ m.ren.map (·.1) ++ m.views.map (·.1)).Nodup
  new_nodup : (m.slots.map (·.1) ++ geps ++ lds ++ m.ren.map (·.2)).Nodup
  snap_new_nodup : (m.slots.map (·.1) ++ geps ++ lds ++ m.ren.map (·.2) ++ m.snapIds).Nodup
  newK : ∀ x ∈ m.slots.map (·.1) ++ geps ++ lds ++ m.ren.map (·.2), x ∉ f.ids
  snapK : ∀ x ∈ m.snapIds, x ∉ f.ids
  repK : ∀ x ∈ (aggDefs f).map (·.1) ++ m.ren.map (·.1), x ∉ f'.ids
  viewsK : ∀ x ∈ m.views.map (·.1), x ∉ f'.ids
  slotOf_nodup : (m.slotOf.map (·.2)).Nodup
  slotOf_slots : ∀ p ∈ m.slotOf, ∃ d, (aggDefs f).lookup p.1 = some d ∧
    m.slots.lookup p.2 = some d.ty
  views_snap : ∀ p ∈ m.views, p.2 ∈ m.snapIds
  views_spec : ∀ p ∈ m.views, ∃ blk ∈ f.blocks, ∃ s ∈ blk.body,
    ∃ (τ : Ty) (a j rt fl cnt : Nat) (pairs : List (Nat × Nat)) (idx : Nat),
      classify s = .extract p.1 τ a j ∧ Ty.value τ = true ∧
      projView structs (aggDefs f) sizeFuel a = some (rt, fl, cnt) ∧
      m.snaps.lookup rt = some pairs ∧ (idx, p.2) ∈ pairs

theorem chain_step {α : Type} {b : Bool} {x y : Option α} (hx : x ≠ none)
    (h : (if (!b) = true then x else y) = none) : b = true ∧ y = none := by
  cases b <;> simp_all

theorem chain_ne {α : Type} {p : Prop} [Decidable p] {x y : Option α} (hx : x ≠ none)
    (h : (if p then x else y) = none) : ¬ p ∧ y = none := by
  by_cases hp : p <;> simp_all

theorem whyWith_spec {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
    (h : whyWith structs f f' m = none) : ∃ geps lds, Spec structs f f' m geps lds := by
  unfold whyWith at h
  obtain ⟨h1, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨h2, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨h3, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨h4, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨h5, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨h6, h⟩ := chain_step (Option.some_ne_none _) h
  dsimp only at h
  obtain ⟨y, hy⟩ : ∃ y, blocksOk structs f.decls (aggDefs f) m true f.blocks f'.blocks = y :=
    ⟨_, rfl⟩
  rw [hy] at h
  rcases y with e | r
  · simp at h
  simp only at h
  obtain ⟨c7, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨c7b, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨c8, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨c8b, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨c9, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨c10, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨c11, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨c12, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨c12b, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨c13, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨c14, -⟩ := chain_step (Option.some_ne_none _) h
  have hr7 : r.ren = m.ren := not_not.mp c7
  have hr7b : r.views = m.views := not_not.mp c7b
  have hr8 : r.slotOf = m.slotOf := not_not.mp c8
  have hr8b : r.snaps = m.snaps := not_not.mp c8b
  obtain ⟨hbl, hfo⟩ := blocksOk_spec f.blocks f'.blocks true r hy
  obtain ⟨fo1, fo2, fo3⟩ := hfo
  have hmloads : r.mloads = m.snapIds := by rw [fo2, hr8b]; rfl
  have hn11 := Steps.distinct_nodup c11
  rw [hmloads] at hn11
  have hn10 := Steps.distinct_nodup c10
  have hK13 : ∀ x ∈ m.slots.map (·.1) ++ r.geps ++ r.lds ++ m.ren.map (·.2) ++ m.snapIds,
      x ∉ f.ids := by
    intro x hx hxf
    rw [← hmloads] at hx
    have := List.all_eq_true.mp c13 x hx
    simp [idSet_find, hxf] at this
  have hK14 : ∀ x ∈ (aggDefs f).map (·.1) ++ m.ren.map (·.1) ++ m.views.map (·.1), x ∉ f'.ids := by
    intro x hx hxf
    have := List.all_eq_true.mp c14 x hx
    simp [idSet_find, hxf] at this
  refine ⟨r.geps, r.lds, ⟨h1, not_not.mp h2, not_not.mp h3, hbl, ?_, (List.nodup_append.mp hn10).1,
    hn10, (List.nodup_append.mp hn11).1, hn11, fun x hx => hK13 x (List.mem_append_left _ hx),
    fun x hx => hK13 x (List.mem_append_right _ hx),
    fun x hx => hK14 x (List.mem_append_left _ hx), fun x hx => hK14 x (List.mem_append_right _ hx),
    Steps.distinct_nodup c12, ?_, ?_, ?_⟩⟩
  · intro p hp
    exact List.all_eq_true.mp c9 p hp
  · intro p hp
    exact fo1 p (hr8 ▸ hp)
  · intro p hp
    have := List.all_eq_true.mp c12b p hp
    rw [← hmloads]
    simpa using this
  · intro p hp
    rw [← hr7b] at hp
    obtain ⟨s, hs, rest⟩ := fo3 p hp
    obtain ⟨blk, hblk, hsb⟩ := List.mem_flatMap.mp hs
    exact ⟨blk, hblk, s, hsb, rest⟩

end Fe.Sonatina.Stage3.Place.MemLeg
