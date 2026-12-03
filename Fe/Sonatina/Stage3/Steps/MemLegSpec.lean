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

/-- An entry of the table is an aggregate phi of a block, or the statement of a block that defines
    it. -/
theorem aggDefs_mem_cases {f : HFunc} {a : Nat} {d : AggDef} (h : (a, d) ∈ aggDefs f) :
    (∃ blk ∈ f.blocks, ∃ φ ∈ blk.phis, φ.dst = a ∧ Ty.value φ.ty = false ∧ d = .phi φ.ty) ∨
    ∃ blk : HBlock, blk ∈ f.blocks ∧ ∃ (k : Nat) (s : HStmt), blk.body[k]? = some s ∧
      ((∃ (T : Ty) (args : List AggArg), d = .make T args ∧ s = ⟨[(a, T)], .aggMake T args⟩) ∨
        (∃ (τ : Ty) (src j : Nat), d = .ext τ src j ∧
          s = ⟨[(a, τ)], .extractConst (.var src) j⟩ ∧ Ty.value τ = false) ∨
        ∃ (T : Ty) (addr : Operand), d = .load T addr ∧
          s = ⟨[(a, T)], .base (.mload addr T)⟩ ∧ Ty.value T = false) := by
  unfold aggDefs at h
  simp only [List.mem_flatMap, List.mem_append, List.mem_filterMap] at h
  obtain ⟨blk, hblk, hp | ⟨s, hs, hf⟩⟩ := h
  · left
    obtain ⟨φ, hφ, hf⟩ := hp
    refine ⟨blk, hblk, φ, hφ, ?_⟩
    by_cases hv : Ty.value φ.ty = true
    · rw [ite_eq_left hv] at hf; cases hf
    · rw [ite_eq_right hv] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨rfl, by simpa using hv, rfl⟩
  right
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

/-- An entry of the table that is not a phi is the statement of a block that defines it. -/
theorem aggDefs_mem {f : HFunc} {a : Nat} {d : AggDef} (h : (a, d) ∈ aggDefs f)
    (hnp : ∀ T, d ≠ .phi T) :
    ∃ blk : HBlock, blk ∈ f.blocks ∧ ∃ (k : Nat) (s : HStmt), blk.body[k]? = some s ∧
      ((∃ (T : Ty) (args : List AggArg), d = .make T args ∧ s = ⟨[(a, T)], .aggMake T args⟩) ∨
        (∃ (τ : Ty) (src j : Nat), d = .ext τ src j ∧
          s = ⟨[(a, τ)], .extractConst (.var src) j⟩ ∧ Ty.value τ = false) ∨
        ∃ (T : Ty) (addr : Operand), d = .load T addr ∧
          s = ⟨[(a, T)], .base (.mload addr T)⟩ ∧ Ty.value T = false) := by
  rcases aggDefs_mem_cases h with ⟨_, _, φ, _, _, _, hd⟩ | h'
  · exact absurd hd (hnp _)
  · exact h'

/-- An entry of the table that is a phi is a phi of a block of the function. -/
theorem aggDefs_phi {f : HFunc} {a : Nat} {T : Ty} (h : (a, .phi T) ∈ aggDefs f) :
    ∃ blk ∈ f.blocks, ∃ φ ∈ blk.phis, φ.dst = a ∧ φ.ty = T ∧ Ty.value T = false := by
  rcases aggDefs_mem_cases h with ⟨blk, hblk, φ, hφ, hd, hv, hT⟩ | ⟨blk, hblk, k, s, hk, hd⟩
  · cases hT
    exact ⟨blk, hblk, φ, hφ, hd, rfl, hv⟩
  · rcases hd with ⟨T', args, hd, -⟩ | ⟨τ, src, j, hd, -⟩ | ⟨T', addr, hd, -⟩ <;> cases hd

theorem aggDefs_ids {f : HFunc} {a : Nat} (ha : a ∈ (aggDefs f).map (·.1)) : a ∈ f.ids := by
  obtain ⟨⟨a', d⟩, hm, rfl⟩ := List.mem_map.mp ha
  rcases aggDefs_mem_cases hm with ⟨blk, hblk, φ, hφ, rfl, -, -⟩ | ⟨blk, hblk, k, s, hk, hd⟩
  · exact (Cfg.HFunc.blockIn hblk).phiDst φ hφ
  refine (Cfg.HFunc.blockIn hblk).dsts _ (List.mem_of_getElem? hk) (a', d.ty) ?_
  rcases hd with ⟨T, args, rfl, rfl⟩ | ⟨τ, src, j, rfl, rfl, -⟩ | ⟨T, addr, rfl, rfl, -⟩ <;>
    simp [AggDef.ty]

/-- The operands an `agg.make` of the input uses are ids of the function. -/
theorem aggDefs_keys {f : HFunc} {a : Nat} {T : Ty} {args : List AggArg}
    (h : (aggDefs f).lookup a = some (.make T args)) :
    ∀ o ∈ args.filterMap AggArg.operand?, ∀ y ∈ o.ids, y ∈ f.ids := by
  obtain ⟨blk, hblk, k, s, hk, hd⟩ := aggDefs_mem (Steps.mem_of_lookup h) (fun T hT => by cases hT)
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
  {D : List (Nat × AggDef)} {m : LegMap} {cp : List (Nat × Ty × Operand)}

theorem bodyOk_nil {body' : List HStmt} {r : Found} (h : bodyOk structs decls D m cp [] body' = .ok r) :
    copiesOk structs decls D m [] cp body' = .ok r := h

theorem bodyOk_make {s : HStmt} {rest body' : List HStmt} {r : Found} {a : Nat} {T : Ty}
    {args : List AggArg} (h : bodyOk structs decls D m cp (s :: rest) body' = .ok r)
    (hcl : classify s = .make a T args) :
    ∃ srcs, D.lookup a = some (.make T args) ∧
      aggSrcs structs decls D m false sizeFuel a T = .ok srcs ∧
      ((m.slotOf.lookup a = none ∧ bodyOk structs decls D m cp rest body' = .ok r) ∨
        ∃ sl ls gs lds body'' r', m.slotOf.lookup a = some sl ∧ m.slots.lookup sl = some T ∧
          aggLayout structs T = some ls ∧
          copyWin T (.var sl) (m.rn) ls srcs body' = some (gs, lds, body'') ∧
          bodyOk structs decls D m cp rest body'' = .ok r' ∧
          r = Found.cons gs lds [(a, sl)] [] r') := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup a = x := ⟨_, rfl⟩
  rw [hD] at h
  rcases x with _ | ⟨T₀, args₀⟩ | ⟨τ₀, s₀, j₀⟩ | ⟨T₀, addr₀⟩ | T₀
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
    obtain ⟨y, hy⟩ : ∃ y, aggSrcs structs decls D m false sizeFuel a T = y := ⟨_, rfl⟩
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
      obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m cp rest body'' = q := ⟨_, rfl⟩
      rw [hrest] at h
      rcases q with e | r'
      · simp [Except.map] at h
      simp only [Except.map, Except.ok.injEq] at h
      exact ⟨srcs, hD, hy, .inr ⟨sl, ls, gs, lds, body'', r', hso, hsl', hl, hw, hrest, h.symm⟩⟩
  · simp at h
  · simp at h
  · simp at h

theorem bodyOk_extract_scalar {s : HStmt} {rest body' : List HStmt} {r : Found} {v : Nat} {τ : Ty}
    {a j : Nat} (h : bodyOk structs decls D m cp (s :: rest) body' = .ok r)
    (hcl : classify s = .extract v τ a j) (hτ : Ty.value τ = true)
    (hpv : projView structs D sizeFuel a = none) :
    ∃ d sl ls off g l rest', D.lookup a = some d ∧ m.slotOf.lookup a = some sl ∧
      aggLayout structs d.ty = some ls ∧ fieldOffset structs d.ty j = some off ∧
      (d.ty.fieldTys structs).bind (·[j]?) = some τ ∧ ls[off]? = some ⟨[j], τ⟩ ∧
      m.slots.lookup sl = some d.ty ∧ m.ren.lookup v = some l ∧
      body' = loadStmts d.ty sl ⟨[j], τ⟩ g l ++ rest' ∧
      ∃ r', bodyOk structs decls D m cp rest rest' = .ok r' ∧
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
        obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m cp rest rest' = q := ⟨_, rfl⟩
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
    {a j : Nat} (h : bodyOk structs decls D m cp (s :: rest) body' = .ok r)
    (hcl : classify s = .extract v τ a j) (hτ : Ty.value τ = false)
    (hpv : projView structs D sizeFuel a = none) :
    ∃ d sl dsl ls srcs gs lds body'' r', D.lookup a = some d ∧ m.slotOf.lookup a = some sl ∧
      D.lookup v = some (.ext τ a j) ∧ m.slotOf.lookup v = some dsl ∧
      m.slots.lookup sl = some d.ty ∧ m.slots.lookup dsl = some τ ∧
      extSrcs structs sl d.ty τ j = .ok (ls, srcs) ∧
      copyWin τ (.var dsl) (m.rn) ls srcs body' = some (gs, lds, body'') ∧
      bodyOk structs decls D m cp rest body'' = .ok r' ∧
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
  rcases x₂ with _ | ⟨T₀, args₀⟩ | ⟨τ₀, a₀, j₀⟩ | ⟨T₀, addr₀⟩ | T₀
  · simp at h
  · simp at h
  rotate_left
  · simp at h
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
  obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m cp rest body'' = q := ⟨_, rfl⟩
  rw [hrest] at h
  rcases q with e | r'
  · simp [Except.map] at h
  simp only [Except.map, Except.ok.injEq] at h
  exact ⟨d, sl, dsl, ls, srcs, gs, lds, body'', r', hD, hso, hD₂, hso₂, hsl₁, hsl₂, hy, hw, hrest,
    h.symm⟩

theorem bodyOk_extract_vscalar {s : HStmt} {rest body' : List HStmt} {r : Found} {v : Nat}
    {τ : Ty} {a j rt fl cnt : Nat} (h : bodyOk structs decls D m cp (s :: rest) body' = .ok r)
    (hcl : classify s = .extract v τ a j) (hτ : Ty.value τ = true)
    (hpv : projView structs D sizeFuel a = some (rt, fl, cnt)) :
    ∃ d ls off pairs l rT ad r', D.lookup a = some d ∧
      (d.ty.fieldTys structs).bind (·[j]?) = some τ ∧ aggLayout structs d.ty = some ls ∧
      fieldOffset structs d.ty j = some off ∧ ls[off]? = some ⟨[j], τ⟩ ∧
      m.snaps.lookup rt = some pairs ∧ D.lookup rt = some (.load rT ad) ∧
      pairs.lookup (fl + off) = some l ∧ m.views.lookup v = some l ∧
      bodyOk structs decls D m cp rest body' = .ok r' ∧ r = Found.consView v l r' := by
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
  rcases y₄ with _ | ⟨T₀, args₀⟩ | ⟨τ₀, a₀, j₀⟩ | ⟨rT, ad⟩ | rT
  · simp at h
  · simp at h
  · simp at h
  rotate_left
  · simp at h
  rotate_right
  simp only at h
  obtain ⟨y₅, hy₅⟩ : ∃ y, pairs.lookup (fl + off) = y := ⟨_, rfl⟩
  rw [hy₅] at h
  rcases y₅ with _ | l
  · simp at h
  simp only at h
  by_cases hc : ls[off]? = some ⟨[j], τ⟩ ∧
      ((aggLayout structs rT).bind (·[fl + off]?)).map (·.ty) = some τ ∧ m.views.lookup v = some l
  · rw [ite_eq_left hc] at h
    obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m cp rest body' = q := ⟨_, rfl⟩
    rw [hrest] at h
    rcases q with e | r'
    · simp [Except.map] at h
    · simp only [Except.map, Except.ok.injEq] at h
      exact ⟨d, ls, off, pairs, l, rT, ad, r', hD, hfj', hy₁, hy₂, hc.1, hy₃, hy₄, hy₅, hc.2.2,
        hrest, h.symm⟩
  · rw [ite_eq_right hc] at h; simp at h

theorem bodyOk_extract_vagg {s : HStmt} {rest body' : List HStmt} {r : Found} {v : Nat}
    {τ : Ty} {a j rt fl cnt : Nat} (h : bodyOk structs decls D m cp (s :: rest) body' = .ok r)
    (hcl : classify s = .extract v τ a j) (hτ : Ty.value τ = false)
    (hpv : projView structs D sizeFuel a = some (rt, fl, cnt)) :
    ∃ d rt' fl' cnt' ls, D.lookup a = some d ∧ (d.ty.fieldTys structs).bind (·[j]?) = some τ ∧
      D.lookup v = some (.ext τ a j) ∧ projView structs D sizeFuel v = some (rt', fl', cnt') ∧
      aggLayout structs τ = some ls ∧
      ((m.slotOf.lookup v = none ∧ bodyOk structs decls D m cp rest body' = .ok r) ∨
        ∃ sl srcs gs lds body'' r', m.slotOf.lookup v = some sl ∧ m.slots.lookup sl = some τ ∧
          snapSrcs (m.snaps.lookup rt') fl' ls.length = .ok srcs ∧
          copyWin τ (.var sl) (m.rn) ls srcs body' = some (gs, lds, body'') ∧
          bodyOk structs decls D m cp rest body'' = .ok r' ∧
          r = Found.cons gs lds [(v, sl)] [] r') := by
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
  rcases x₂ with _ | ⟨T₀, args₀⟩ | ⟨τ₀, a₀, j₀⟩ | ⟨T₀, addr₀⟩ | T₀
  · simp at h
  · simp at h
  rotate_left
  · simp at h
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
  obtain ⟨y, hy⟩ : ∃ y, projView structs D sizeFuel v = y := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y, aggLayout structs τ = y := ⟨_, rfl⟩
  rw [hy, hy₂] at h
  rcases y with _ | ⟨rt', fl', cnt'⟩
  · simp at h
  rcases y₂ with _ | ls
  · simp at h
  simp only at h
  obtain ⟨z, hz⟩ : ∃ z, m.slotOf.lookup v = z := ⟨_, rfl⟩
  rw [hz] at h
  rcases z with _ | sl
  · simp only at h
    exact ⟨d, rt', fl', cnt', ls, hD, hfj', hD₂, hy, hy₂, .inl ⟨hz, h⟩⟩
  · simp only at h
    by_cases hsl : m.slots.lookup sl ≠ some τ
    · rw [ite_eq_left hsl] at h; simp at h
    rw [ite_eq_right hsl] at h
    have hsl' : m.slots.lookup sl = some τ := by simpa using hsl
    obtain ⟨e₀, he₀⟩ : ∃ e₀, snapSrcs (m.snaps.lookup rt') fl' ls.length = e₀ := ⟨_, rfl⟩
    rw [he₀] at h
    rcases e₀ with e₀ | srcs
    · simp at h
    simp only at h
    obtain ⟨w, hw⟩ : ∃ w, copyWin τ (.var sl) (m.rn) ls srcs body' = w := ⟨_, rfl⟩
    rw [hw] at h
    rcases w with _ | ⟨gs, lds, body''⟩
    · simp at h
    simp only at h
    obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m cp rest body'' = q := ⟨_, rfl⟩
    rw [hrest] at h
    rcases q with e₁ | r'
    · simp [Except.map] at h
    simp only [Except.map, Except.ok.injEq] at h
    exact ⟨d, rt', fl', cnt', ls, hD, hfj', hD₂, hy, hy₂,
      .inr ⟨sl, srcs, gs, lds, body'', r', hz, hsl', he₀, hw, hrest, h.symm⟩⟩

theorem bodyOk_load {s : HStmt} {rest body' : List HStmt} {r : Found} {rr : Nat} {T : Ty}
    {addr : Operand} (h : bodyOk structs decls D m cp (s :: rest) body' = .ok r)
    (hcl : classify s = .load rr T addr) :
    ∃ ls pairs gs ids body'', D.lookup rr = some (.load T addr) ∧
      valueOp decls addr = true ∧ aggLayout structs T = some ls ∧
      m.snaps.lookup rr = some pairs ∧ snapsOk ls.length 0 pairs = true ∧
      loadWin T (renOp m.rn addr) ls pairs body' = some (gs, ids, body'') ∧
      ((m.slotOf.lookup rr = none ∧ ∃ r', bodyOk structs decls D m cp rest body'' = .ok r' ∧
          r = Found.consLoad rr pairs gs ids r') ∨
        ∃ sl srcs gs₂ lds₂ body₃ r', m.slotOf.lookup rr = some sl ∧ m.slots.lookup sl = some T ∧
          pairs.map (·.1) = List.range ls.length ∧ snapSrcs (some pairs) 0 ls.length = .ok srcs ∧
          copyWin T (.var sl) (m.rn) ls srcs body'' = some (gs₂, lds₂, body₃) ∧
          bodyOk structs decls D m cp rest body₃ = .ok r' ∧
          r = Found.consLoad rr pairs gs ids (Found.cons gs₂ lds₂ [(rr, sl)] [] r')) := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup rr = x := ⟨_, rfl⟩
  rw [hD] at h
  rcases x with _ | ⟨T₀, args₀⟩ | ⟨τ₀, s₀, j₀⟩ | ⟨T₀, addr₀⟩ | T₀
  · simp at h
  · simp at h
  · simp at h
  rotate_left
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
  obtain ⟨z, hz⟩ : ∃ z, m.slotOf.lookup rr = z := ⟨_, rfl⟩
  rw [hz] at h
  rcases z with _ | sl
  · simp only at h
    obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m cp rest body'' = q := ⟨_, rfl⟩
    rw [hrest] at h
    rcases q with e | r'
    · simp [Except.map] at h
    simp only [Except.map, Except.ok.injEq] at h
    exact ⟨ls, pairs, gs, ids, body'', hD, hv', hy₁, hy₂, hso', hw,
      .inl ⟨hz, r', hrest, h.symm⟩⟩
  · simp only at h
    by_cases hc : (m.slots.lookup sl ≠ some T || decide (pairs.map (·.1) ≠ List.range ls.length)) = true
    · rw [ite_eq_left hc] at h; simp at h
    rw [ite_eq_right hc] at h
    have hc' : m.slots.lookup sl = some T ∧ pairs.map (·.1) = List.range ls.length := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq, not_or, not_not] at hc
      exact hc
    obtain ⟨e₀, he₀⟩ : ∃ e₀, snapSrcs (some pairs) 0 ls.length = e₀ := ⟨_, rfl⟩
    rw [he₀] at h
    rcases e₀ with e₀ | srcs
    · simp at h
    simp only at h
    obtain ⟨w₂, hw₂⟩ : ∃ w, copyWin T (.var sl) (m.rn) ls srcs body'' = w := ⟨_, rfl⟩
    rw [hw₂] at h
    rcases w₂ with _ | ⟨gs₂, lds₂, body₃⟩
    · simp at h
    simp only at h
    obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m cp rest body₃ = q := ⟨_, rfl⟩
    rw [hrest] at h
    rcases q with e | r'
    · simp [Except.map] at h
    simp only [Except.map, Except.ok.injEq] at h
    exact ⟨ls, pairs, gs, ids, body'', hD, hv', hy₁, hy₂, hso', hw,
      .inr ⟨sl, srcs, gs₂, lds₂, body₃, r', hz, hc'.1, hc'.2, he₀, hw₂, hrest, h.symm⟩⟩

theorem storeWin_spec {x : Nat} {T : Ty} {dst : Operand} {ls : List Leaf} {body' : List HStmt}
    {snap : Bool} {srcs : List LeafSrc} {gs lds : List Nat} {body'' : List HStmt}
    (h : storeWin structs decls D m x T dst ls body' = .ok (snap, srcs, gs, lds, body'')) :
    aggSrcs structs decls D m snap sizeFuel x T = .ok srcs ∧
      copyWin T dst m.rn ls srcs body' = some (gs, lds, body'') := by
  simp only [storeWin] at h
  obtain ⟨y, hy⟩ : ∃ y, aggSrcs structs decls D m false sizeFuel x T = y := ⟨_, rfl⟩
  rw [hy] at h
  rcases y with e | srcs₁
  · simp at h
  simp only at h
  obtain ⟨w, hw⟩ : ∃ w, copyWin T dst m.rn ls srcs₁ body' = w := ⟨_, rfl⟩
  rw [hw] at h
  rcases w with _ | ⟨gs₁, lds₁, b₁⟩
  · simp only at h
    obtain ⟨y₂, hy₂⟩ : ∃ y, aggSrcs structs decls D m true sizeFuel x T = y := ⟨_, rfl⟩
    rw [hy₂] at h
    rcases y₂ with e | srcs₂
    · simp at h
    simp only at h
    obtain ⟨w₂, hw₂⟩ : ∃ w, copyWin T dst m.rn ls srcs₂ body' = w := ⟨_, rfl⟩
    rw [hw₂] at h
    rcases w₂ with _ | ⟨gs₂, lds₂, b₂⟩
    · simp at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hy₂, hw₂⟩
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hy, hw⟩

theorem bodyOk_store {s : HStmt} {rest body' : List HStmt} {r : Found} {dst : Operand} {a : Nat}
    {T : Ty} (h : bodyOk structs decls D m cp (s :: rest) body' = .ok r)
    (hcl : classify s = .store dst a T) :
    ∃ d ls snap srcs gs lds body'' r', D.lookup a = some d ∧ d.ty = T ∧ valueOp decls dst = true ∧
      aggLayout structs T = some ls ∧ aggSrcs structs decls D m snap sizeFuel a T = .ok srcs ∧
      copyWin T (renOp (m.rn) dst) (m.rn) ls srcs body' =
        some (gs, lds, body'') ∧
      bodyOk structs decls D m cp rest body'' = .ok r' ∧ r = Found.cons gs lds [] [] r' := by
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
  obtain ⟨y, hy⟩ : ∃ y, storeWin structs decls D m a T (renOp (m.rn) dst) ls body' = y :=
    ⟨_, rfl⟩
  rw [hy] at h
  rcases y with e | ⟨snap, srcs, gs, lds, body''⟩
  · simp at h
  simp only at h
  obtain ⟨hsrc, hw⟩ := storeWin_spec hy
  obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m cp rest body'' = q := ⟨_, rfl⟩
  rw [hrest] at h
  rcases q with e | r'
  · simp [Except.map] at h
  simp only [Except.map, Except.ok.injEq] at h
  exact ⟨d, ls, snap, srcs, gs, lds, body'', r', hD, hT', hv', hl, hsrc, hw, hrest, h.symm⟩

theorem bodyOk_plain {s : HStmt} {rest body' : List HStmt} {r : Found}
    (h : bodyOk structs decls D m cp (s :: rest) body' = .ok r) (hcl : classify s = .plain) :
    ∃ s' rest', body' = s' :: rest' ∧ plainOk (m.rn) s s' = true ∧
      bodyOk structs decls D m cp rest rest' = .ok r := by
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

theorem copiesOk_nil {written : List Nat} {body' : List HStmt} {r : Found}
    (h : copiesOk structs decls D m written [] body' = .ok r) : body' = [] ∧ r = Found.empty := by
  cases body' with
  | nil => simp only [copiesOk, Except.ok.injEq] at h; exact ⟨rfl, h.symm⟩
  | cons _ _ => simp [copiesOk] at h

/-- What one copy of an aggregate phi's window is, and the copies that follow. -/
theorem copiesOk_cons {written : List Nat} {φ : Nat} {T : Ty} {o : Operand}
    {cs : List (Nat × Ty × Operand)} {body' : List HStmt} {r : Found}
    (h : copiesOk structs decls D m written ((φ, T, o) :: cs) body' = .ok r) :
    ∃ x sl ls srcs gs lds body'' r', o = .var x ∧ m.slotOf.lookup φ = some sl ∧
      aggLayout structs T = some ls ∧ m.slots.lookup sl = some T ∧
      aggSrcs structs decls D m false sizeFuel x T = .ok srcs ∧
      copySrcsOk written sl srcs = true ∧
      copyWin T (.var sl) (m.rn) ls srcs body' = some (gs, lds, body'') ∧
      copiesOk structs decls D m (sl :: written) cs body'' = .ok r' ∧
      r = Found.cons gs lds [] [] r' := by
  simp only [copiesOk] at h
  cases o with
  | imm b n => simp at h
  | var x =>
    obtain ⟨z, hz⟩ : ∃ z, m.slotOf.lookup φ = z := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, aggLayout structs T = l := ⟨_, rfl⟩
    rw [hz, hl] at h
    rcases z with _ | sl
    · simp at h
    rcases l with _ | ls
    · simp at h
    simp only at h
    by_cases hsl : m.slots.lookup sl ≠ some T
    · rw [ite_eq_left hsl] at h; simp at h
    rw [ite_eq_right hsl] at h
    have hsl' : m.slots.lookup sl = some T := by simpa using hsl
    obtain ⟨y, hy⟩ : ∃ y, aggSrcs structs decls D m false sizeFuel x T = y := ⟨_, rfl⟩
    rw [hy] at h
    rcases y with e | srcs
    · simp at h
    simp only at h
    by_cases hc : (!copySrcsOk written sl srcs) = true
    · rw [ite_eq_left hc] at h; simp at h
    rw [ite_eq_right hc] at h
    have hc' : copySrcsOk written sl srcs = true := by simpa using hc
    obtain ⟨w, hw⟩ : ∃ w, copyWin T (.var sl) (m.rn) ls srcs body' = w := ⟨_, rfl⟩
    rw [hw] at h
    rcases w with _ | ⟨gs, lds, body''⟩
    · simp at h
    simp only at h
    obtain ⟨q, hrest⟩ : ∃ q, copiesOk structs decls D m (sl :: written) cs body'' = q := ⟨_, rfl⟩
    rw [hrest] at h
    rcases q with e | r'
    · simp [Except.map] at h
    simp only [Except.map, Except.ok.injEq] at h
    exact ⟨x, sl, ls, srcs, gs, lds, body'', r', rfl, hz, hl, hsl', hy, hc', hw, hrest, h.symm⟩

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

theorem copiesOk_found : ∀ (cs : List (Nat × Ty × Operand)) (written : List Nat)
    (body' : List HStmt) (r : Found), copiesOk structs decls D m written cs body' = .ok r →
    ∀ ss, FoundOk structs D m ss r
  | [], written, body', r, h, ss => by
    obtain ⟨-, rfl⟩ := copiesOk_nil h
    exact FoundOk.empty
  | (φ, T, o) :: cs, written, body', r, h, ss => by
    obtain ⟨x, sl, ls, srcs, gs, lds, body'', r', -, -, -, -, -, -, -, hr', rfl⟩ := copiesOk_cons h
    obtain ⟨h1, h2, h3⟩ := copiesOk_found cs (sl :: written) body'' r' hr' ss
    exact ⟨h1, h2, h3⟩

theorem bodyOk_found : ∀ (body body' : List HStmt) (r : Found),
    bodyOk structs decls D m cp body body' = .ok r → FoundOk structs D m body r
  | [], body', r, h => copiesOk_found _ _ _ _ (bodyOk_nil h) _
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
        · obtain ⟨d, rt', fl', cnt', ls, -, -, hD₂, -, -, hcase⟩ :=
            bodyOk_extract_vagg h hcl hτ' hpv
          rcases hcase with ⟨-, hr'⟩ | ⟨sl, srcs, gs, lds, body'', r', -, hsl, -, -, hr', rfl⟩
          · exact hmono (bodyOk_found rest body' r hr')
          · obtain ⟨h1, h2, h3⟩ := hmono (bodyOk_found rest body'' r' hr')
            refine ⟨fun p hp => ?_, h2, h3⟩
            simp only [Found.cons, List.mem_append, List.mem_singleton] at hp
            rcases hp with rfl | hp
            · exact ⟨.ext τ a j, hD₂, hsl⟩
            · exact h1 p hp
    | store dst a T =>
      obtain ⟨d, ls, snap, srcs, gs, lds, body'', r', -, -, -, -, -, -, hr', rfl⟩ := bodyOk_store h hcl
      exact hmono (bodyOk_found rest body'' r' hr')
    | load rr T addr =>
      obtain ⟨ls, pairs, gs, ids, body'', hD, -, -, -, -, hw, hcase⟩ := bodyOk_load h hcl
      rcases hcase with ⟨-, r', hr', rfl⟩ |
        ⟨sl, srcs, gs₂, lds₂, body₃, r', -, hsl, -, -, -, hr', rfl⟩
      · obtain ⟨h1, h2, h3⟩ := hmono (bodyOk_found rest body'' r' hr')
        refine ⟨h1, ?_, h3⟩
        simp only [Found.consLoad, List.flatMap_cons]
        rw [h2, loadWin_ids pairs _ gs ids body'' hw]
      · obtain ⟨h1, h2, h3⟩ := hmono (bodyOk_found rest body₃ r' hr')
        refine ⟨fun p hp => ?_, ?_, h3⟩
        · simp only [Found.consLoad, Found.cons, List.mem_append, List.mem_singleton] at hp
          rcases hp with rfl | hp
          · exact ⟨.load T addr, hD, hsl⟩
          · exact h1 p hp
        · simp only [Found.consLoad, Found.cons, List.flatMap_cons]
          rw [h2, loadWin_ids pairs _ gs ids body'' hw]
    | plain =>
      obtain ⟨s', rest', -, -, hr'⟩ := bodyOk_plain h hcl
      exact hmono (bodyOk_found rest rest' r hr')

end bodyOk

/-! ## The blocks -/

/-- What the aggregate phis of a block, as `phiSlots` found them, are: each is in the table, has a
    slot of its type and a layout, and takes only variables of its type; the pairs are theirs. -/
theorem phiSlots_spec {structs decls D m} :
    ∀ (φs : List Phi) (sp : List (Nat × Nat)), phiSlots structs decls D m φs = .ok sp →
      (∀ p ∈ sp, ∃ φ ∈ φs, p.1 = φ.dst ∧ m.slotOf.lookup φ.dst = some p.2 ∧
        m.slots.lookup p.2 = some φ.ty ∧ D.lookup φ.dst = some (.phi φ.ty)) ∧
      ∀ φ ∈ φs, ∃ sl ls, m.slotOf.lookup φ.dst = some sl ∧ aggLayout structs φ.ty = some ls ∧
        m.slots.lookup sl = some φ.ty ∧ D.lookup φ.dst = some (.phi φ.ty) ∧
        ∀ q ∈ φ.incoming, ∃ x, q.1 = .var x ∧ decls.lookup x = some φ.ty
  | [], sp, h => by
    simp only [phiSlots, Except.ok.injEq] at h
    subst h
    exact ⟨fun p hp => by simp at hp, fun φ hφ => by simp at hφ⟩
  | φ :: φs, sp, h => by
    simp only [phiSlots] at h
    obtain ⟨z, hz⟩ : ∃ z, m.slotOf.lookup φ.dst = z := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, aggLayout structs φ.ty = l := ⟨_, rfl⟩
    rw [hz, hl] at h
    rcases z with _ | sl
    · simp at h
    rcases l with _ | ls
    · simp at h
    simp only at h
    by_cases hc : phiOk structs decls D m φ sl = true
    · rw [ite_eq_left hc] at h
      simp only [phiOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hD, hsl⟩, hin⟩ := hc
      obtain ⟨q, hq⟩ : ∃ q, phiSlots structs decls D m φs = q := ⟨_, rfl⟩
      rw [hq] at h
      rcases q with e | r'
      · simp [Except.map] at h
      simp only [Except.map, Except.ok.injEq] at h
      subst h
      obtain ⟨ih1, ih2⟩ := phiSlots_spec φs r' hq
      refine ⟨fun p hp => ?_, fun φ' hφ' => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨φ, List.mem_cons_self .., rfl, hz, hsl, hD⟩
        · obtain ⟨φ', hφ', rest⟩ := ih1 p hp
          exact ⟨φ', List.mem_cons_of_mem _ hφ', rest⟩
      · rcases List.mem_cons.mp hφ' with rfl | hφ'
        · refine ⟨sl, ls, hz, hl, hsl, hD, fun q hq => ?_⟩
          have := hin q hq
          obtain ⟨o, n⟩ := q
          cases o with
          | var x =>
            simp only [argOk, decide_eq_true_eq] at this
            exact ⟨x, rfl, this⟩
          | imm b v => simp at this
        · exact ih2 φ' hφ'
    · rw [ite_eq_right hc] at h; simp at h

theorem mapM_except_ok {ε α β : Type} (f : α → Except ε β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys → List.Forall₂ (fun x y => f x = .ok y) xs ys
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    cases hfx : f x with
    | error e =>
      rw [hfx] at h
      exfalso
      simp [Bind.bind, Except.bind] at h
    | ok y =>
      rw [hfx] at h
      cases hr : xs.mapM f with
      | error e =>
        rw [hr] at h
        exfalso
        simp [Bind.bind, Except.bind] at h
      | ok ys' =>
        rw [hr] at h
        have hy : y :: ys' = ys := by
          simpa [Bind.bind, Except.bind, Pure.pure, Except.pure] using h
        subst hy
        exact .cons hfx (mapM_except_ok f xs ys' hr)

/-- The copies at the end of a block `pb` that jumps to a block `tb` of the function: those of the
    aggregate phis of `tb`, in order, with the operand each takes from `pb`. -/
theorem copiesOf_jump {all : List HBlock} {pb tb : HBlock} {cp : List (Nat × Ty × Operand)} {t : Nat}
    (h : copiesOf all pb = .ok cp) (ht : pb.term = .base (.jump t))
    (htb : all.find? (·.id == t) = some tb) :
    cp.map (·.1) = (tb.phis.filter fun φ => !Ty.value φ.ty).map (·.dst) ∧
    ∀ c ∈ cp, ∃ φ ∈ tb.phis, Ty.value φ.ty = false ∧ c.1 = φ.dst ∧ c.2.1 = φ.ty ∧
      φ.incoming.find? (·.2 == pb.id) = some (c.2.2, pb.id) := by
  simp only [copiesOf, ht, htb] at h
  have hf := mapM_except_ok _ _ _ h
  have key : ∀ (ps : List Phi) (cp' : List (Nat × Ty × Operand)),
      List.Forall₂ (fun φ c => (match φ.incoming.find? (·.2 == pb.id) with
        | some (o, _) => (Except.ok (φ.dst, φ.ty, o) : Except String (Nat × Ty × Operand))
        | none => .error "an aggregate phi takes nothing from a predecessor") = .ok c) ps cp' →
      cp'.map (·.1) = ps.map (·.dst) ∧ ∀ c ∈ cp', ∃ φ ∈ ps, c.1 = φ.dst ∧ c.2.1 = φ.ty ∧
        φ.incoming.find? (·.2 == pb.id) = some (c.2.2, pb.id) := by
    intro ps cp' hf
    induction hf with
    | nil => exact ⟨rfl, fun c hc => by simp at hc⟩
    | @cons φ c ps' cs' hfx _ ih =>
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨y, hy⟩ : ∃ y, φ.incoming.find? (·.2 == pb.id) = y := ⟨_, rfl⟩
      rw [hy] at hfx
      rcases y with _ | ⟨o, n⟩
      · simp at hfx
      simp only [Except.ok.injEq] at hfx
      subst hfx
      have hn : n = pb.id := by simpa using List.find?_some hy
      refine ⟨by simp [ih1], fun c' hc' => ?_⟩
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact ⟨φ, List.mem_cons_self .., rfl, rfl, by rw [hy, hn]⟩
      · obtain ⟨φ', hφ', rest⟩ := ih2 c' hc'
        exact ⟨φ', List.mem_cons_of_mem _ hφ', rest⟩
  obtain ⟨k1, k2⟩ := key _ cp hf
  refine ⟨k1, fun c hc => ?_⟩
  obtain ⟨φ, hφ, rest⟩ := k2 c hc
  obtain ⟨hφ', hv⟩ := List.mem_filter.mp hφ
  exact ⟨φ, hφ', by simpa using hv, rest⟩

/-- One block of the output against the input's: what `blocksOk` checks of it, the new pointers
    and temporaries of its windows among `geps` and `lds`.  `all` are the input's blocks. -/
structure BlkSpec (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) (geps lds : List Nat) (all : List HBlock)
    (first : Bool) (b' b : HBlock) : Prop where
  id : b'.id = b.id
  phis : b'.phis = (b.phis.filter fun φ => Ty.value φ.ty).map (mapPhi (renOp (m.rn)))
  term : b'.term = b.term.mapOps (renOp (m.rn))
  edge : edgeOk all b = true
  pre : first = true → b'.body.take m.slots.length = slotStmts m.slots
  aggPhis : ∃ sp, phiSlots structs decls D m (b.phis.filter fun φ => !Ty.value φ.ty) = .ok sp
  body : ∃ cp r, copiesOf all b = .ok cp ∧ bodyOk structs decls D m cp b.body
      (if first then b'.body.drop m.slots.length else b'.body) = .ok r ∧
      (∀ g ∈ r.geps, g ∈ geps) ∧ (∀ x ∈ r.lds, x ∈ lds)

/-- The blocks, one by one. -/
def BlksSpec (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) (geps lds : List Nat) (all : List HBlock) :
    Bool → List HBlock → List HBlock → Prop
  | first, b' :: bs', b :: bs =>
    BlkSpec structs decls D m geps lds all first b' b ∧
      BlksSpec structs decls D m geps lds all false bs' bs
  | _, [], [] => True
  | _, _, _ => False

theorem BlksSpec.mono {structs decls D m all} {geps geps' lds lds' : List Nat}
    (hs : ∀ g ∈ geps, g ∈ geps') (hl : ∀ x ∈ lds, x ∈ lds') :
    ∀ {first : Bool} {bs' bs : List HBlock}, BlksSpec structs decls D m geps lds all first bs' bs →
      BlksSpec structs decls D m geps' lds' all first bs' bs
  | first, [], [], _ => trivial
  | first, b' :: bs', b :: bs, ⟨hb, hr⟩ =>
    ⟨⟨hb.id, hb.phis, hb.term, hb.edge, hb.pre, hb.aggPhis, by
      obtain ⟨cp, r, hcp, hr₁, hr₂, hr₃⟩ := hb.body
      exact ⟨cp, r, hcp, hr₁, fun g hg => hs g (hr₂ g hg), fun x hx => hl x (hr₃ x hx)⟩⟩,
      BlksSpec.mono hs hl hr⟩
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

/-- Every block of the input has the block of the output that is its image. -/
theorem BlksSpec.of_mem {structs decls D m geps lds all} :
    ∀ {first : Bool} {bs' bs : List HBlock}, BlksSpec structs decls D m geps lds all first bs' bs →
      ∀ b ∈ bs, ∃ b' fl, BlkSpec structs decls D m geps lds all fl b' b
  | first, [], [], _, b, hb => by simp at hb
  | first, b' :: bs', b₀ :: bs, ⟨hb, hr⟩, b, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨b', first, hb⟩
    · exact BlksSpec.of_mem hr b hmem
  | _, [], _ :: _, h, _, _ => h.elim
  | _, _ :: _, [], h, _, _ => h.elim

theorem blocksOk_spec {structs decls D m all} :
    ∀ (bs bs' : List HBlock) (first : Bool) (r : Found),
      blocksOk structs decls D m all first bs bs' = .ok r →
      BlksSpec structs decls D m r.geps r.lds all first bs' bs ∧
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
    by_cases h2 : b'.phis ≠ (b.phis.filter fun φ => Ty.value φ.ty).map (mapPhi (renOp (m.rn)))
    · rw [ite_eq_left h2] at h; simp at h
    rw [ite_eq_right h2] at h
    by_cases h4 : b'.term ≠ b.term.mapOps (renOp (m.rn))
    · rw [ite_eq_left h4] at h; simp at h
    rw [ite_eq_right h4] at h
    by_cases h3 : (!edgeOk all b) = true
    · rw [ite_eq_left h3] at h; simp at h
    rw [ite_eq_right h3] at h
    by_cases h5 : (first && decide (b'.body.take m.slots.length ≠ slotStmts m.slots)) = true
    · rw [ite_eq_left h5] at h; simp at h
    rw [ite_eq_right h5] at h
    obtain ⟨y₁, hy₁⟩ : ∃ y, phiSlots structs decls D m (b.phis.filter fun φ => !Ty.value φ.ty) = y :=
      ⟨_, rfl⟩
    obtain ⟨y₂, hy₂⟩ : ∃ y, copiesOf all b = y := ⟨_, rfl⟩
    rw [hy₁, hy₂] at h
    rcases y₁ with e₁ | sp
    · simp at h
    rcases y₂ with e₂ | cp
    · simp at h
    simp only at h
    obtain ⟨y, hy⟩ : ∃ y, bodyOk structs decls D m cp b.body
        (if first then b'.body.drop m.slots.length else b'.body) = y := ⟨_, rfl⟩
    rw [hy] at h
    rcases y with e | rb
    · simp at h
    simp only at h
    obtain ⟨q, hq⟩ : ∃ q, blocksOk structs decls D m all false bs bs' = q := ⟨_, rfl⟩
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
    obtain ⟨sp1, -⟩ := phiSlots_spec _ sp hy₁
    refine ⟨⟨⟨by simpa using h1, by simpa using h2, by simpa using h4, by simpa using h3, ?_,
      ⟨sp, hy₁⟩, ?_⟩,
      hrest.mono (fun g hg => List.mem_append_right _ hg)
        (fun x hx => List.mem_append_right _ hx)⟩, ?_, ?_, ?_⟩
    · intro hf
      simp only [hf, Bool.true_and, decide_eq_true_eq, ne_eq, not_not] at h5
      exact h5
    · exact ⟨cp, rb, hy₂, hy, fun g hg => List.mem_append_left _ hg,
        fun x hx => List.mem_append_left _ hx⟩
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · obtain ⟨φ, hφ, hp1, hso, hsl, hD⟩ := sp1 p hp
        exact ⟨.phi φ.ty, by rw [hp1]; exact hD, hsl⟩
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
  blocks : BlksSpec structs f.decls (aggDefs f) m geps lds f.blocks true f'.blocks f.blocks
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
  obtain ⟨y, hy⟩ : ∃ y, blocksOk structs f.decls (aggDefs f) m f.blocks true f.blocks f'.blocks = y :=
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
