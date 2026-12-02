import Fe.Sonatina.Stage3.Steps.MemLegWin
import Fe.Sonatina.Cfg.DomFacts

/-!
# What an accepted pair gives (`s3/memleg`)

`whyWith structs f f' m = none` unfolded: the shapes of the statements `classify` finds, the
inversions of `bodyOk` for each of them (as `S11a.bodyOk_cons`), the blocks one by one
(`BlksSpec`), and the global facts about the ids (`Glob`), which are what the simulation proof
(`MemLegSim.lean`) uses.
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

theorem plainOk_spec {ren : Nat → Nat} {s s' : HStmt} (h : plainOk ren s s' = true) :
    s' = s.mapOps (renOp ren) ∧ isAggStmt s = false ∧ ∀ d ∈ s.dsts, Ty.value d.2 = true := by
  simp only [plainOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## The aggregates of the tier -/

theorem aggFields_spec {structs : List (String × List Ty)} {T : Ty} {fs : List Ty}
    (h : aggFields structs T = some fs) :
    T.fieldTys structs = some fs ∧ Ty.value T = false ∧ fs ≠ [] ∧ (∀ τ ∈ fs, Ty.value τ = true) ∧
      Ty.hType structs sizeFuel T = true ∧ H.sizeOf structs sizeFuel T = some (32 * fs.length) ∧
      ∀ j, j < fs.length →
        gepOffset structs (H.Val.word fun _ => 0) (.ptr T) [.int 64 0, .int 64 j] =
          some (32 * j) := by
  unfold aggFields at h
  obtain ⟨x, hx⟩ : ∃ x, T.fieldTys structs = x := ⟨_, rfl⟩
  rw [hx] at h
  rcases x with _ | fs₀
  · simp at h
  simp only at h
  by_cases hc : (!Ty.value T && !fs₀.isEmpty && fs₀.all Ty.value && Ty.hType structs sizeFuel T &&
        H.sizeOf structs sizeFuel T == some (32 * fs₀.length) &&
        (List.range fs₀.length).all (fun j =>
          gepOffset structs (H.Val.word fun _ => 0) (.ptr T) [.int 64 0, .int 64 j] ==
            some (32 * j))) = true
  · rw [ite_eq_left hc] at h
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq,
      List.mem_range] at hc
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
    exact ⟨hx, h1, fun hnil => by simp [hnil] at h2, h3, h4, h5, fun j hj => h6 j hj⟩
  · rw [ite_eq_right hc] at h; cases h

theorem makeOk_spec {structs : List (String × List Ty)} {decls : List (Nat × Ty)} {T : Ty}
    {os : List Operand} {fs : List Ty} (h : makeOk structs decls T os = some fs) :
    aggFields structs T = some fs ∧ os.length = fs.length ∧
      ∀ p ∈ os.zip fs, argOk structs decls p.2 p.1 = true := by
  unfold makeOk at h
  obtain ⟨x, hx⟩ : ∃ x, aggFields structs T = x := ⟨_, rfl⟩
  rw [hx] at h
  rcases x with _ | fs₀
  · simp at h
  simp only at h
  by_cases hc : (os.length == fs₀.length &&
      (os.zip fs₀).all fun p => argOk structs decls p.2 p.1) = true
  · rw [ite_eq_left hc] at h
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    exact ⟨hx, hc.1, hc.2⟩
  · rw [ite_eq_right hc] at h; cases h

theorem mapM_operand_op : ∀ {args : List AggArg} {os : List Operand},
    args.mapM AggArg.operand? = some os → args = os.map AggArg.op
  | [], os, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | a :: args, os, h => by
    rw [List.mapM_cons] at h
    cases a with
    | op o =>
      rcases hr : args.mapM AggArg.operand? with _ | os'
      · rw [hr] at h; simp [AggArg.operand?] at h
      · rw [hr] at h
        simp [AggArg.operand?] at h
        subst h
        simp [mapM_operand_op hr]
    | zero ty => simp [AggArg.operand?] at h

/-- An entry of the table is the `agg.make` statement of a block. -/
theorem aggTable_mem {f : HFunc} {a : Nat} {T : Ty} {os : List Operand}
    (h : (a, T, os) ∈ aggTable f) :
    ∃ blk : HBlock, blk ∈ f.blocks ∧ ∃ k : Nat, blk.body[k]? = some ⟨[(a, T)], .aggMake T (os.map AggArg.op)⟩ := by
  unfold aggTable at h
  simp only [List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨blk, hblk, s, hs, hf⟩ := h
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hs
  refine ⟨blk, hblk, k, ?_⟩
  rcases hd : s.dsts with _ | ⟨⟨a₀, T₀⟩, _ | ⟨_, _⟩⟩ <;>
    rcases hi : s.inst with i | ⟨bt, b, is⟩ | ⟨x, l⟩ | ⟨x, ty⟩ | ⟨T₁, args⟩ | ⟨ag, kk⟩ <;>
    simp only [hd, hi] at hf <;> (try (simp at hf; done))
  by_cases hT : T₀ = T₁
  · rw [ite_eq_left hT] at hf
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hf
    obtain ⟨os₀, hm, rfl, rfl, rfl⟩ := hf
    have hs' : s = ⟨[(a₀, T₀)], .aggMake T₀ (os₀.map AggArg.op)⟩ := by
      obtain ⟨d, i⟩ := s
      simp only at hd hi
      rw [hd, hi, ← hT, mapM_operand_op hm]
    rw [hk, hs']
  · rw [ite_eq_right hT] at hf; cases hf

/-! ## The output's windows -/

theorem storeWin_spec (T : Ty) (base : Operand) :
    ∀ (j : Nat) (τs : List Ty) (os : List Operand) (ss : List HStmt) (gs : List Nat)
      (rest : List HStmt), storeWin T base j τs os ss = some (gs, rest) →
      gs.length = τs.length ∧ os.length = τs.length ∧ ss = storeAll T base j gs τs os ++ rest
  | j, [], os, ss, gs, rest, h => by
    cases os with
    | cons o os => simp [storeWin] at h
    | nil =>
      simp only [storeWin, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [storeAll]
  | j, τ :: τs, os, ss, gs, rest, h => by
    cases os with
    | nil => simp [storeWin] at h
    | cons o os =>
      cases ss with
      | nil => simp [storeWin] at h
      | cons s₁ ss' =>
        cases ss' with
        | nil => simp [storeWin] at h
        | cons s₂ rest' =>
          simp only [storeWin] at h
          rcases hd : s₁.dsts with _ | ⟨⟨g, ty⟩, _ | ⟨_, _⟩⟩
          · rw [hd] at h; simp at h
          · rw [hd] at h
            simp only at h
            by_cases hs : [s₁, s₂] = storeStmts T base j g τ o
            · rw [ite_eq_left hs] at h
              rcases hr : storeWin T base (j + 1) τs os rest' with _ | ⟨gs', rest''⟩
              · rw [hr] at h; simp at h
              · rw [hr] at h
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨h1, h2, h3⟩ := storeWin_spec T base (j + 1) τs os rest' gs' rest'' hr
                refine ⟨by simp [h1], by simp [h2], ?_⟩
                have hl : storeAll T base j (g :: gs') (τ :: τs) (o :: os) ++ rest'' =
                    storeStmts T base j g τ o ++ (storeAll T base (j + 1) gs' τs os ++ rest'') := by
                  simp [storeAll]
                rw [hl, ← h3, ← hs]
                rfl
            · rw [ite_eq_right hs] at h; simp at h
          · rw [hd] at h; simp at h

/-! ## `bodyOk` -/

section bodyOk

variable {structs : List (String × List Ty)} {decls : List (Nat × Ty)}
  {D : List (Nat × Ty × List Operand)} {m : LegMap}

theorem bodyOk_nil {body' : List HStmt} {r : Found} (h : bodyOk structs decls D m [] body' = .ok r) :
    body' = [] ∧ r = Found.empty := by
  cases body' with
  | nil => simp only [bodyOk, Except.ok.injEq] at h; exact ⟨rfl, h.symm⟩
  | cons _ _ => simp [bodyOk] at h

theorem bodyOk_make {s : HStmt} {rest body' : List HStmt} {r : Found} {a : Nat} {T : Ty}
    {args : List AggArg} (h : bodyOk structs decls D m (s :: rest) body' = .ok r)
    (hcl : classify s = .make a T args) :
    ∃ os fs, D.lookup a = some (T, os) ∧ args = os.map AggArg.op ∧
      makeOk structs decls T os = some fs ∧
      ((m.slotOf.lookup a = none ∧ bodyOk structs decls D m rest body' = .ok r) ∨
        ∃ sl gs body'' r', m.slotOf.lookup a = some sl ∧ m.slots.lookup sl = some T ∧
          storeWin T (.var sl) 0 fs (os.map (renOp (S11a.renId m.ren))) body' = some (gs, body'') ∧
          bodyOk structs decls D m rest body'' = .ok r' ∧
          r = ⟨gs ++ r'.geps, (a, sl) :: r'.slotOf, r'.ren⟩) := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup a = x := ⟨_, rfl⟩
  rw [hD] at h
  rcases x with _ | ⟨T₀, os⟩
  · simp at h
  simp only at h
  by_cases hne : T₀ ≠ T ∨ args ≠ os.map AggArg.op
  · rw [ite_eq_left hne] at h; simp at h
  rw [ite_eq_right hne] at h
  obtain ⟨hT, hargs⟩ : T₀ = T ∧ args = os.map AggArg.op := by
    by_contra hc
    exact hne (by
      by_cases h1 : T₀ = T
      · exact .inr (fun h2 => hc ⟨h1, h2⟩)
      · exact .inl h1)
  rw [hT] at hD
  obtain ⟨y, hmk⟩ : ∃ y, makeOk structs decls T os = y := ⟨_, rfl⟩
  rw [hmk] at h
  rcases y with _ | fs
  · simp at h
  simp only at h
  obtain ⟨z, hso⟩ : ∃ z, m.slotOf.lookup a = z := ⟨_, rfl⟩
  rw [hso] at h
  rcases z with _ | sl
  · simp only at h
    exact ⟨os, fs, hD, hargs, hmk, .inl ⟨hso, h⟩⟩
  · simp only at h
    by_cases hsl : m.slots.lookup sl ≠ some T
    · rw [ite_eq_left hsl] at h; simp at h
    rw [ite_eq_right hsl] at h
    have hsl' : m.slots.lookup sl = some T := by simpa using hsl
    obtain ⟨w, hsw⟩ : ∃ w, storeWin T (.var sl) 0 fs (os.map (renOp (S11a.renId m.ren))) body' = w :=
      ⟨_, rfl⟩
    rw [hsw] at h
    rcases w with _ | ⟨gs, body''⟩
    · simp at h
    simp only at h
    obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m rest body'' = q := ⟨_, rfl⟩
    rw [hrest] at h
    rcases q with e | r'
    · simp [Except.map] at h
    simp only [Except.map, Except.ok.injEq] at h
    exact ⟨os, fs, hD, hargs, hmk, .inr ⟨sl, gs, body'', r', hso, hsl', hsw, hrest, h.symm⟩⟩

theorem bodyOk_extract {s : HStmt} {rest body' : List HStmt} {r : Found} {v : Nat} {τ : Ty}
    {a j : Nat} (h : bodyOk structs decls D m (s :: rest) body' = .ok r)
    (hcl : classify s = .extract v τ a j) :
    ∃ T os fs sl g l rest', D.lookup a = some (T, os) ∧ m.slotOf.lookup a = some sl ∧
      body' = loadStmts T sl j g l τ ++ rest' ∧ makeOk structs decls T os = some fs ∧
      fs[j]? = some τ ∧ m.slots.lookup sl = some T ∧ m.ren.lookup v = some l ∧
      ∃ r', bodyOk structs decls D m rest rest' = .ok r' ∧
        r = ⟨g :: r'.geps, r'.slotOf, (v, l) :: r'.ren⟩ := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup a = x := ⟨_, rfl⟩
  obtain ⟨z, hso⟩ : ∃ z, m.slotOf.lookup a = z := ⟨_, rfl⟩
  rw [hD, hso] at h
  rcases x with _ | ⟨T, os⟩
  · simp at h
  rcases z with _ | sl
  · simp at h
  cases body' with
  | nil => simp at h
  | cons s₁ body₁ =>
    cases body₁ with
    | nil => simp at h
    | cons s₂ rest' =>
      simp only at h
      obtain ⟨d₁, hd₁⟩ : ∃ d₁, s₁.dsts = d₁ := ⟨_, rfl⟩
      obtain ⟨d₂, hd₂⟩ : ∃ d₂, s₂.dsts = d₂ := ⟨_, rfl⟩
      obtain ⟨y, hmk⟩ : ∃ y, makeOk structs decls T os = y := ⟨_, rfl⟩
      rw [hd₁, hd₂, hmk] at h
      rcases d₁ with _ | ⟨⟨g, ty₁⟩, _ | ⟨_, _⟩⟩ <;>
        rcases d₂ with _ | ⟨⟨l, ty₂⟩, _ | ⟨_, _⟩⟩ <;> rcases y with _ | fs <;>
        simp only at h <;> try (simp at h)
      by_cases hc : fs[j]? = some τ ∧ m.slots.lookup sl = some T ∧ m.ren.lookup v = some l ∧
          [s₁, s₂] = loadStmts T sl j g l τ
      · rw [ite_eq_left hc] at h
        obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m rest rest' = q := ⟨_, rfl⟩
        rw [hrest] at h
        rcases q with e | r'
        · simp [Except.map] at h
        · simp only [Except.map, Except.ok.injEq] at h
          obtain ⟨hf, hsl, hrn, hw⟩ := hc
          refine ⟨T, os, fs, sl, g, l, rest', hD, hso, ?_, hmk, hf, hsl, hrn, r', hrest, h.symm⟩
          rw [← hw]
          rfl
      · rw [ite_eq_right hc] at h; simp at h

theorem bodyOk_store {s : HStmt} {rest body' : List HStmt} {r : Found} {dst : Operand} {a : Nat}
    {T : Ty} (h : bodyOk structs decls D m (s :: rest) body' = .ok r)
    (hcl : classify s = .store dst a T) :
    ∃ os fs gs body'' r', D.lookup a = some (T, os) ∧ valueOp decls dst = true ∧
      makeOk structs decls T os = some fs ∧
      storeWin T (renOp (S11a.renId m.ren) dst) 0 fs (os.map (renOp (S11a.renId m.ren))) body' =
        some (gs, body'') ∧
      bodyOk structs decls D m rest body'' = .ok r' ∧ r = ⟨gs ++ r'.geps, r'.slotOf, r'.ren⟩ := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  obtain ⟨x, hD⟩ : ∃ x, D.lookup a = x := ⟨_, rfl⟩
  rw [hD] at h
  rcases x with _ | ⟨T₀, os⟩
  · simp at h
  simp only at h
  by_cases hT : T₀ ≠ T
  · rw [ite_eq_left hT] at h; simp at h
  rw [ite_eq_right hT] at h
  have hT' : T₀ = T := by simpa using hT
  rw [hT'] at hD
  by_cases hv : (!valueOp decls dst) = true
  · rw [ite_eq_left hv] at h; simp at h
  rw [ite_eq_right hv] at h
  have hv' : valueOp decls dst = true := by simpa using hv
  obtain ⟨y, hmk⟩ : ∃ y, makeOk structs decls T os = y := ⟨_, rfl⟩
  rw [hmk] at h
  rcases y with _ | fs
  · simp at h
  simp only at h
  obtain ⟨w, hsw⟩ : ∃ w, storeWin T (renOp (S11a.renId m.ren) dst) 0 fs
      (os.map (renOp (S11a.renId m.ren))) body' = w := ⟨_, rfl⟩
  rw [hsw] at h
  rcases w with _ | ⟨gs, body''⟩
  · simp at h
  simp only at h
  obtain ⟨q, hrest⟩ : ∃ q, bodyOk structs decls D m rest body'' = q := ⟨_, rfl⟩
  rw [hrest] at h
  rcases q with e | r'
  · simp [Except.map] at h
  simp only [Except.map, Except.ok.injEq] at h
  exact ⟨os, fs, gs, body'', r', hD, hv', hmk, hsw, hrest, h.symm⟩

theorem bodyOk_plain {s : HStmt} {rest body' : List HStmt} {r : Found}
    (h : bodyOk structs decls D m (s :: rest) body' = .ok r) (hcl : classify s = .plain) :
    ∃ s' rest', body' = s' :: rest' ∧ plainOk (S11a.renId m.ren) s s' = true ∧
      bodyOk structs decls D m rest rest' = .ok r := by
  simp only [bodyOk] at h
  rw [hcl] at h
  simp only at h
  cases body' with
  | nil => simp at h
  | cons s' rest' =>
    simp only at h
    by_cases hp : plainOk (S11a.renId m.ren) s s' = true
    · rw [ite_eq_left hp] at h
      exact ⟨s', rest', rfl, hp, h⟩
    · rw [ite_eq_right hp] at h; simp at h


/-- The pairs of an `agg.make` and its slot that `bodyOk` finds are slots of the right type. -/
theorem bodyOk_slotOf : ∀ (body body' : List HStmt) (r : Found),
    bodyOk structs decls D m body body' = .ok r →
    ∀ p ∈ r.slotOf, ∃ T os, D.lookup p.1 = some (T, os) ∧ m.slots.lookup p.2 = some T
  | [], body', r, h, p, hp => by
    obtain ⟨-, rfl⟩ := bodyOk_nil h
    simp [Found.empty] at hp
  | s :: rest, body', r, h, p, hp => by
    cases hcl : classify s with
    | make a T args =>
      obtain ⟨os, fs, hD, -, -, hcase⟩ := bodyOk_make h hcl
      rcases hcase with ⟨-, hr⟩ | ⟨sl, gs, body'', r', hso, hsl, -, hr', rfl⟩
      · exact bodyOk_slotOf rest body' r hr p hp
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨T, os, hD, hsl⟩
        · exact bodyOk_slotOf rest body'' r' hr' p hp
    | extract v τ a j =>
      obtain ⟨T, os, fs, sl, g, l, rest', -, -, -, -, -, -, -, r', hr', rfl⟩ := bodyOk_extract h hcl
      exact bodyOk_slotOf rest rest' r' hr' p hp
    | store dst a T =>
      obtain ⟨os, fs, gs, body'', r', -, -, -, -, hr', rfl⟩ := bodyOk_store h hcl
      exact bodyOk_slotOf rest body'' r' hr' p hp
    | plain =>
      obtain ⟨s', rest', -, -, hr'⟩ := bodyOk_plain h hcl
      exact bodyOk_slotOf rest rest' r hr' p hp

end bodyOk

/-! ## The blocks -/

/-- One block of the output against the input's: what `blocksOk` checks of it, the new pointers of
    its windows among `geps`. -/
structure BlkSpec (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × Ty × List Operand)) (m : LegMap) (geps : List Nat) (first : Bool)
    (b' b : HBlock) : Prop where
  id : b'.id = b.id
  phis : b'.phis = b.phis.map (mapPhi (renOp (S11a.renId m.ren)))
  phiV : ∀ φ ∈ b.phis, Ty.value φ.ty = true
  term : b'.term = b.term.mapOps (renOp (S11a.renId m.ren))
  pre : first = true → b'.body.take m.slots.length = slotStmts m.slots
  body : ∃ r, bodyOk structs decls D m b.body
      (if first then b'.body.drop m.slots.length else b'.body) = .ok r ∧ ∀ g ∈ r.geps, g ∈ geps

/-- The blocks, one by one. -/
def BlksSpec (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × Ty × List Operand)) (m : LegMap) (geps : List Nat) :
    Bool → List HBlock → List HBlock → Prop
  | first, b' :: bs', b :: bs =>
    BlkSpec structs decls D m geps first b' b ∧ BlksSpec structs decls D m geps false bs' bs
  | _, [], [] => True
  | _, _, _ => False

theorem BlksSpec.mono {structs decls D m} {geps geps' : List Nat} (hs : ∀ g ∈ geps, g ∈ geps') :
    ∀ {first : Bool} {bs' bs : List HBlock}, BlksSpec structs decls D m geps first bs' bs →
      BlksSpec structs decls D m geps' first bs' bs
  | first, [], [], _ => trivial
  | first, b' :: bs', b :: bs, ⟨hb, hr⟩ =>
    ⟨⟨hb.id, hb.phis, hb.phiV, hb.term, hb.pre, by
      obtain ⟨r, hr₁, hr₂⟩ := hb.body
      exact ⟨r, hr₁, fun g hg => hs g (hr₂ g hg)⟩⟩, BlksSpec.mono hs hr⟩
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem blocksOk_spec {structs decls D m} :
    ∀ (bs bs' : List HBlock) (first : Bool) (r : Found),
      blocksOk structs decls D m first bs bs' = .ok r →
      BlksSpec structs decls D m r.geps first bs' bs ∧
        ∀ p ∈ r.slotOf, ∃ T os, D.lookup p.1 = some (T, os) ∧ m.slots.lookup p.2 = some T
  | [], [], first, r, h => by
    simp only [blocksOk, Except.ok.injEq] at h
    subst h
    exact ⟨trivial, fun p hp => by simp [Found.empty] at hp⟩
  | [], _ :: _, first, r, h => by simp [blocksOk] at h
  | _ :: _, [], first, r, h => by simp [blocksOk] at h
  | b :: bs, b' :: bs', first, r, h => by
    simp only [blocksOk] at h
    by_cases h1 : b'.id ≠ b.id
    · rw [ite_eq_left h1] at h; simp at h
    rw [ite_eq_right h1] at h
    by_cases h2 : b'.phis ≠ b.phis.map (mapPhi (renOp (S11a.renId m.ren)))
    · rw [ite_eq_left h2] at h; simp at h
    rw [ite_eq_right h2] at h
    by_cases h3 : (!b.phis.all (fun φ => Ty.value φ.ty)) = true
    · rw [ite_eq_left h3] at h; simp at h
    rw [ite_eq_right h3] at h
    by_cases h4 : b'.term ≠ b.term.mapOps (renOp (S11a.renId m.ren))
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
    refine ⟨⟨⟨by simpa using h1, by simpa using h2, ?_, by simpa using h4, ?_, ?_⟩,
      hrest.mono (fun g hg => List.mem_append_right _ hg)⟩, ?_⟩
    · intro φ hφ
      simpa using (List.all_eq_true.mp (by simpa using h3) φ hφ)
    · intro hf
      simp only [hf, Bool.true_and, decide_eq_true_eq, ne_eq, not_not] at h5
      exact h5
    · exact ⟨rb, hy, fun g hg => List.mem_append_left _ hg⟩
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · exact bodyOk_slotOf _ _ rb hy p hp
      · exact hrest' p hp

/-! ## What an accepted pair gives -/

theorem idSet_find (f : HFunc) (x : Nat) :
    (idSet f).find? x = if x ∈ f.ids then some () else none := S11a.idSet_find f x

/-- What `whyWith` checks, unfolded: `geps` are the new pointers of the windows. -/
structure Spec (structs : List (String × List Ty)) (f f' : HFunc) (m : LegMap)
    (geps : List Nat) : Prop where
  hP : hPre f = true
  name : f'.name = f.name
  params : f'.params = f.params
  blocks : BlksSpec structs f.decls (aggTable f) m geps true f'.blocks f.blocks
  slots_agg : ∀ p ∈ m.slots, (aggFields structs p.2).isSome = true
  D_nodup : ((aggTable f).map (·.1) ++ m.ren.map (·.1)).Nodup
  new_nodup : (m.slots.map (·.1) ++ geps ++ m.ren.map (·.2)).Nodup
  newK : ∀ x ∈ m.slots.map (·.1) ++ geps ++ m.ren.map (·.2), x ∉ f.ids
  repK : ∀ x ∈ (aggTable f).map (·.1) ++ m.ren.map (·.1), x ∉ f'.ids
  slotOf_nodup : (m.slotOf.map (·.2)).Nodup
  slotOf_slots : ∀ p ∈ m.slotOf, ∃ T os, (aggTable f).lookup p.1 = some (T, os) ∧
    m.slots.lookup p.2 = some T

theorem chain_step {α : Type} {b : Bool} {x y : Option α} (hx : x ≠ none)
    (h : (if (!b) = true then x else y) = none) : b = true ∧ y = none := by
  cases b <;> simp_all

theorem chain_ne {α : Type} {p : Prop} [Decidable p] {x y : Option α} (hx : x ≠ none)
    (h : (if p then x else y) = none) : ¬ p ∧ y = none := by
  by_cases hp : p <;> simp_all

theorem whyWith_spec {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
    (h : whyWith structs f f' m = none) : ∃ geps, Spec structs f f' m geps := by
  unfold whyWith at h
  obtain ⟨h1, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨h2, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨h3, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨h4, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨h5, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨h6, h⟩ := chain_step (Option.some_ne_none _) h
  dsimp only at h
  obtain ⟨y, hy⟩ : ∃ y, blocksOk structs f.decls (aggTable f) m true f.blocks f'.blocks = y :=
    ⟨_, rfl⟩
  rw [hy] at h
  rcases y with e | r
  · simp at h
  simp only at h
  obtain ⟨c7, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨c8, h⟩ := chain_ne (Option.some_ne_none _) h
  obtain ⟨c9, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨c10, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨c11, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨c12, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨c13, h⟩ := chain_step (Option.some_ne_none _) h
  obtain ⟨c14, -⟩ := chain_step (Option.some_ne_none _) h
  have hr8 : r.slotOf = m.slotOf := not_not.mp c8
  obtain ⟨hbl, hsl⟩ := blocksOk_spec f.blocks f'.blocks true r hy
  refine ⟨r.geps, ⟨h1, not_not.mp h2, not_not.mp h3, hbl, ?_, Steps.distinct_nodup c10,
    Steps.distinct_nodup c11, ?_, ?_, Steps.distinct_nodup c12, ?_⟩⟩
  · intro p hp
    exact List.all_eq_true.mp c9 p hp
  · intro x hx hxf
    have := List.all_eq_true.mp c13 x hx
    simp [idSet_find, hxf] at this
  · intro x hx hxf
    have := List.all_eq_true.mp c14 x hx
    simp [idSet_find, hxf] at this
  · intro p hp
    exact hsl p (hr8 ▸ hp)

end Fe.Sonatina.Stage3.Place.MemLeg
