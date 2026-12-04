import Fe.Sonatina.Stage3.Steps.ObjLowerLoad

/-!
# Positions in a lowered enum (`s3/enumtier`, step 2)

Sizes are multiples of a word (`sizeOf_mod32`), so `wordsOf` is the size over 32 (`wordsOf_eq`); `LoweredEnum.path.go.pick` finds
the child that holds a word, at the position the words of the children before it add up to (`pick_pos`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

theorem sizeOf_mod32 (structs : List (String × List Ty)) :
    ∀ (f : Nat) (ty : Ty) (n : Nat), H.sizeOf structs f ty = some n → n % 32 = 0 := by
  intro f
  induction f with
  | zero =>
    intro ty n h
    cases ty <;> simp_all [H.sizeOf] <;> omega
  | succ f ih =>
    intro ty n h
    cases hF : ty.fieldTys structs with
    | some tys =>
      obtain ⟨ss, hss, rfl⟩ := sizeOf_agg_inv hF h
      have : ∀ (tys : List Ty) (ss : List Nat), tys.mapM (H.sizeOf structs f) = some ss → ss.sum % 32 = 0 := by
        intro tys
        induction tys with
        | nil => intro ss h; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
        | cons t tys ihl =>
          intro ss h
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨s, hs, ss', hss', rfl⟩ := h
          have := ih t s hs
          have := ihl ss' hss'
          simp only [List.sum_cons]
          omega
      exact this tys ss hss
    | none =>
      cases ty with
      | int k => simp [H.sizeOf] at h; omega
      | ptr U => simp [H.sizeOf] at h; omega
      | objRef U => simp [H.sizeOf] at h; omega
      | unit => simp [H.sizeOf] at h; omega
      | constRef U => simp [H.sizeOf] at h
      | struct name =>
        have hl : structs.lookup name = none := hF
        simp [H.sizeOf, hl] at h
      | array e k => simp [Ty.fieldTys] at hF
      | enum name =>
        simp only [H.sizeOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨⟨tb, vs⟩, -, sizes, hm, rfl⟩ := h
        have key : ∀ (vs : List Ty) (sizes : List Nat), vs.mapM (H.sizeOf structs f) = some sizes →
            ∀ (a : Nat), a % 32 = 0 → (sizes.foldl max a) % 32 = 0 := by
          intro vs
          induction vs with
          | nil => intro sizes h a ha; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; exact ha
          | cons t vs ihl =>
            intro sizes h a ha
            simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at h
            obtain ⟨s, hs, ss', hss', rfl⟩ := h
            have h1 := ih t s hs
            simp only [List.foldl_cons]
            refine ihl ss' hss' _ ?_
            rcases Nat.le_total a s with hle | hle
            · rw [Nat.max_eq_right hle]; exact h1
            · rw [Nat.max_eq_left hle]; exact ha
        have := key vs sizes hm 0 rfl
        omega

/-- The words of a type are its size over a word. -/
theorem wordsOf_eq {structs : List (String × List Ty)} {f n : Nat} {ty : Ty} (hf : f ≤ sizeFuel)
    (h : H.sizeOf structs f ty = some n) : wordsOf structs ty = some (n / 32) := by
  unfold wordsOf
  rw [sizeOf_mono structs f ty n sizeFuel hf h]
  rfl

theorem wordsOf_mul {structs : List (String × List Ty)} {f n w : Nat} {ty : Ty} (hf : f ≤ sizeFuel)
    (h : H.sizeOf structs f ty = some n) (hw : wordsOf structs ty = some w) : n = 32 * w := by
  have := wordsOf_eq hf h
  rw [hw] at this
  obtain rfl := Option.some.inj this
  have := sizeOf_mod32 structs f ty n h
  omega

/-- `pick` returns the child that holds the word, at the position the words before it add up to. -/
theorem pick_pos {structs' : List (String × List Ty)} {word : Nat} :
    ∀ (cs : List Ty) (i pos : Nat) {j pos' : Nat} {c : Ty}, pos ≤ word →
      LoweredEnum.path.go.pick structs' word i pos cs = some (j, pos', c) →
      ∃ k ws w, j = i + k ∧ cs[k]? = some c ∧ (cs.take k).mapM (wordsOf structs') = some ws ∧
        pos' = pos + ws.sum ∧ wordsOf structs' c = some w ∧ pos' ≤ word ∧ word < pos' + w
  | [], i, pos, _, _, _, _, h => by simp [LoweredEnum.path.go.pick] at h
  | d :: cs, i, pos, j, pos', c, hp, h => by
    unfold LoweredEnum.path.go.pick at h
    cases hw : wordsOf structs' d with
    | none => simp [hw] at h
    | some w =>
      simp only [hw] at h
      split at h
      · rename_i hlt
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨0, [], w, rfl, rfl, rfl, by simp, hw, hp, hlt⟩
      · rename_i hge
        obtain ⟨k, ws, w', rfl, hk, hws, rfl, hw', h1, h2⟩ := pick_pos cs (i + 1) (pos + w) (by omega) h
        refine ⟨k + 1, w :: ws, w', by omega, by simpa using hk, ?_, by simp; omega, hw', h1, h2⟩
        simp [List.mapM_cons, hw, hws]

theorem mapM_sizes_words {structs : List (String × List Ty)} {f : Nat} (hf : f ≤ sizeFuel) :
    ∀ (ts : List Ty) (ss ws : List Nat), ts.mapM (H.sizeOf structs f) = some ss → ts.mapM (wordsOf structs) = some ws →
      ss.sum = 32 * ws.sum
  | [], ss, ws, h1, h2 => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h1 h2
    subst h1; subst h2; rfl
  | t :: ts, ss, ws, h1, h2 => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1 h2
    obtain ⟨s, hs, ss', hss, rfl⟩ := h1
    obtain ⟨w, hw, ws', hws, rfl⟩ := h2
    have := mapM_sizes_words hf ts ss' ws' hss hws
    have h3 := wordsOf_mul hf hs hw
    simp only [List.sum_cons]
    omega

/-- The load of field `k` of an aggregate, at the offset the words of the fields before it make. -/
theorem LoadSeq.elem {structs : List (String × List Ty)} {st : H.State} {b f : Nat} (hf : f ≤ sizeFuel)
    (ih : ∀ (o : Nat) (ty : Ty) (v : H.Val) (m n : Nat), st.loadTy structs b f o ty = some (v, m) →
      H.sizeOf structs f ty = some n → m = n) :
    ∀ {o : Nat} {tys : List Ty} {vs : List H.Val} {ms : List Nat}, H.LoadSeq structs st b f o tys vs ms →
      ∀ {ss : List Nat}, tys.mapM (H.sizeOf structs f) = some ss →
      ∀ (k : Nat) {ws : List Nat} {c : Ty}, (tys.take k).mapM (wordsOf structs) = some ws → tys[k]? = some c →
        ∃ x m, vs[k]? = some x ∧ st.loadTy structs b f (o + 32 * ws.sum) c = some (x, m)
  | _, _, _, _, .nil, _, _, k, _, _, _, hk => by simp at hk
  | o, _, _, _, .cons (t := t) (ts := ts) (v := v) (m := m) h1 h2, ss, hs, k, ws, c, hw, hk => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
    obtain ⟨s, hst, ss', hss, rfl⟩ := hs
    cases k with
    | zero =>
      simp only [List.take_zero, List.mapM_nil, Option.pure_def, Option.some.injEq] at hw
      subst hw
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨v, m, rfl, by simpa using h1⟩
    | succ k =>
      simp only [List.take_succ_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hw
      obtain ⟨w, hwt, ws', hws', rfl⟩ := hw
      obtain ⟨x, mk, hx, hl⟩ := LoadSeq.elem hf ih h2 hss k hws' (by simpa using hk)
      have hm : m = s := ih _ _ _ _ _ h1 hst
      have hmw := wordsOf_mul hf hst hwt
      refine ⟨x, mk, by simpa using hx, ?_⟩
      have : o + 32 * (w :: ws').sum = o + m + 32 * ws'.sum := by
        simp only [List.sum_cons]; omega
      rw [this]
      exact hl

theorem mapM_getElem?_some {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM g = some r → ∀ {k : Nat} {c : α}, l[k]? = some c →
      ∃ s, g c = some s ∧ r[k]? = some s
  | [], r, _, k, c, hk => by simp at hk
  | a :: l, r, h, k, c, hk => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, hs, r', hr', rfl⟩ := h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨s, hs, rfl⟩
    | succ k =>
      obtain ⟨s', hs', hk'⟩ := mapM_getElem?_some hr' (k := k) (by simpa using hk)
      exact ⟨s', hs', by simpa using hk'⟩

end Fe.Sonatina.Stage3.Place.ObjLower
