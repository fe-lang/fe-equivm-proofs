import Fe.Sonatina.Stage3.Steps.ObjLowerPos
import Fe.Sonatina.Stage3.Steps.ObjLowerWord

/-!
# Following a path through a loaded tree (`s3/enumtier`, step 2)

`go_load`: the node `LoweredEnum.path` reaches for a payload word is, in the tree the output loads from the lowered struct, the
value `State.loadTy` gives at that word's memory offset.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- A leaf of a word type spans one word. -/
theorem WordTy.leaf_size {structs' : List (String × List Ty)} {T : Ty} (h : WordTy structs' T)
    (hf : T.fieldTys structs' = none) {f n : Nat} (hs : H.sizeOf structs' f T = some n) : n = 32 := by
  rcases WordTy.leaf h hf with rfl | ⟨U, rfl⟩ <;> simp [H.sizeOf] at hs <;> omega

theorem go_load {structs' : List (String × List Ty)} {st' : H.State} {b word base : Nat} {ty : Ty} :
    ∀ (fuel pos : Nat) (node : Ty) (path p : List (Nat × Ty)),
      LoweredEnum.path.go structs' word ty fuel pos node path = some p →
      ∀ (f : Nat), f ≤ sizeFuel → ∀ (X : H.Val) (n : Nat), WordTy structs' node →
        H.sizeOf structs' f node = some n →
        st'.loadTy structs' b f (base + 32 * pos) node = some (X, n) →
        pos ≤ word → word < pos + n / 32 →
        ∃ suf U x f' m', p = path ++ suf ∧ PathTy structs' node suf U ∧ (U = ty ∨ U.fieldTys structs' = none) ∧
          Val.extractPath X suf = some x ∧ f' ≤ f ∧ st'.loadTy structs' b f' (base + 32 * word) U = some (x, m')
  | 0, pos, node, path, p, h, f, hf, X, n, hW, hs, hl, hpos, hword => by simp [LoweredEnum.path.go] at h
  | fuel + 1, pos, node, path, p, h, f, hf, X, n, hW, hs, hl, hpos, hword => by
    rw [LoweredEnum.path.go] at h
    split at h
    · rename_i he
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨rfl, hnt⟩ := he
      exact ⟨[], node, X, f, n, by simp, .nil, Or.inl hnt, by simp [Val.extractPath], le_refl _, hl⟩
    · cases hF : node.fieldTys structs' with
      | none =>
        simp only [hF] at h
        obtain rfl := Option.some.inj h
        have h32 := WordTy.leaf_size hW hF hs
        have : pos = word := by omega
        subst this
        exact ⟨[], node, X, f, n, by simp, .nil, Or.inr hF, by simp [Val.extractPath], le_refl _, hl⟩
      | some cs =>
        simp only [hF] at h
        cases hp : LoweredEnum.path.go.pick structs' word 0 pos cs with
        | none => simp [hp] at h
        | some r =>
          obtain ⟨i, pos', c⟩ := r
          simp only [hp] at h
          obtain ⟨k, ws, w, hik, hk, hws, hpos', hwc, hle, hlt⟩ := pick_pos cs 0 pos hpos hp
          have hik' : k = i := by omega
          subst hik'
          -- the node is loaded, field by field
          cases f with
          | zero =>
            rcases Ty.fieldTys_cases hF with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [H.sizeOf] at hs
          | succ f0 =>
            obtain ⟨vs, ms, rfl, rfl, hseq⟩ := State.loadTy_agg_inv hF hl
            obtain ⟨ss, hss, hsum⟩ := sizeOf_agg_inv hF hs
            have hms := LoadSeq.sizes (fun o ty v m n => State.loadTy_size structs' st' b f0 o ty v m n) hseq hss
            subst hms
            obtain ⟨x, mk, hx, hlk⟩ := LoadSeq.elem (by omega) (fun o ty v m n hh hs' =>
              State.loadTy_size structs' st' b f0 o ty v m n hh hs') hseq hss k hws hk
            have hcW : WordTy structs' c := by
              cases hW with
              | int => simp [Ty.fieldTys] at hF
              | ptr U => simp [Ty.fieldTys] at hF
              | node h1 h2 =>
                rw [hF] at h1
                obtain rfl := Option.some.inj h1
                exact h2 c (List.mem_of_getElem? hk)
            obtain ⟨sk, hsk, -⟩ := mapM_getElem?_some hss hk
            have hmk : mk = sk := State.loadTy_size structs' st' b f0 _ c x mk sk hlk hsk
            have hskw : sk = 32 * w := wordsOf_mul (by omega) hsk hwc
            have hoff : base + 32 * pos' = base + 32 * pos + 32 * ws.sum := by rw [hpos']; ring
            rw [← hoff] at hlk
            have hlk' : st'.loadTy structs' b f0 (base + 32 * pos') c = some (x, sk) := by rw [hmk] at hlk; exact hlk
            obtain ⟨suf, U, x', f', m', hp', hPT, hU, hex, hf', hl'⟩ :=
              go_load fuel pos' c (path ++ [(k, c)]) p h f0 (by omega) x sk hcW hsk hlk' hle
                (by rw [hskw]; omega)
            refine ⟨(k, c) :: suf, U, x', f', m', by simpa using hp', .cons hF hk hPT, hU, ?_, by omega, hl'⟩
            simp only [Val.extractPath, hx, Option.bind_some]
            exact hex

/-- The parts of a cumulative layout start no sooner than where it begins. -/
theorem parts_start_ge {structs : List (String × List Ty)} :
    ∀ (parts : List (Nat × Ty)) (pos : Nat), partsCumulative structs pos parts = true → ∀ q ∈ parts, pos ≤ q.1
  | [], _, _, q, hq => by simp at hq
  | (s, t) :: rest, pos, h, q, hq => by
    simp only [partsCumulative, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hs, h2⟩ := h
    cases hw : wordsOf structs t with
    | none => simp [hw] at h2
    | some n =>
      simp only [hw, Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases List.mem_cons.mp hq with rfl | hq
      · simp [hs]
      · have := parts_start_ge rest (pos + n) h2.2 q hq
        omega

/-- In a cumulative layout, the last part that starts at or before a word holds it, if the layout reaches it. -/
theorem parts_cover {structs : List (String × List Ty)} :
    ∀ (parts : List (Nat × Ty)) (pos : Nat), partsCumulative structs pos parts = true →
      ∃ ws, (parts.map (·.2)).mapM (wordsOf structs) = some ws ∧
        ∀ word, pos ≤ word → word < pos + ws.sum →
          ∃ k start node w, (parts.filter fun p => decide (p.1 ≤ word)).length = k + 1 ∧
            parts[k]? = some (start, node) ∧ wordsOf structs node = some w ∧ start ≤ word ∧ word < start + w ∧
            start = pos + (ws.take k).sum
  | [], pos, _ => ⟨[], rfl, fun word h1 h2 => by simp at h2; omega⟩
  | (s, t) :: rest, pos, h => by
    simp only [partsCumulative, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hs, h2⟩ := h
    cases hw : wordsOf structs t with
    | none => simp [hw] at h2
    | some n =>
      simp only [hw, Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hn, hrest⟩ := h2
      obtain ⟨ws', hws', hcov⟩ := parts_cover rest (pos + n) hrest
      refine ⟨n :: ws', by simp [List.mapM_cons, hw, hws'], fun word hword hlt => ?_⟩
      by_cases hin : word < pos + n
      · refine ⟨0, s, t, n, ?_, rfl, hw, by omega, by omega, by simp [hs]⟩
        have hnone : (rest.filter fun p => decide (p.1 ≤ word)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq
          have := parts_start_ge rest (pos + n) hrest q hq
          simp; omega
        have hs' : decide (s ≤ word) = true := by simp; omega
        simp [List.filter_cons, hs', hnone]
      · obtain ⟨k, start, node, w, hk, hget, hwn, h1, h2, h3⟩ := hcov word (by omega) (by rw [List.sum_cons] at hlt; omega)
        refine ⟨k + 1, start, node, w, ?_, by simpa using hget, hwn, h1, h2, ?_⟩
        · simp only [List.filter_cons]
          have : decide (s ≤ word) = true := by simp; omega
          simp [this, hk]
        · simp [h3]; omega

theorem mapM_take {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM g = some r → ∀ k, (l.take k).mapM g = some (r.take k)
  | [], r, h, k => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | a :: l, r, h, k => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, hs, r', hr', rfl⟩ := h
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.mapM_cons, hs, mapM_take hr' k]
      rfl

/-- The node `LoweredEnum.path` reaches for a payload word of the lowered struct the output loads is what it loads at
    the word's offset. -/
theorem path_load {structs' : List (String × List Ty)} {st' : H.State} {b o word : Nat} {ty : Ty} {le : LoweredEnum}
    (hL : structs'.lookup le.loweredName = some (.int le.tagBits :: le.parts.map (·.2)))
    (hwt : ∀ p ∈ le.parts, WordTy structs' p.2) (hcum : partsCumulative structs' 0 le.parts = true)
    {f : Nat} (hf : f + 1 ≤ sizeFuel) {X : H.Val} {n : Nat}
    (hsz : H.sizeOf structs' (f + 1) (.struct le.loweredName) = some n)
    (hl : st'.loadTy structs' b (f + 1) o (.struct le.loweredName) = some (X, n))
    {p : List (Nat × Ty)} (hp : le.path structs' word ty = some p) (hw : word < (n - 32) / 32) :
    ∃ U x f' m', Val.extractPath X p = some x ∧ PathTy structs' (.struct le.loweredName) p U ∧
      (U = ty ∨ U.fieldTys structs' = none) ∧ f' ≤ f ∧ st'.loadTy structs' b f' (o + 32 + 32 * word) U = some (x, m') := by
  have hLf : (Ty.struct le.loweredName).fieldTys structs' = some (.int le.tagBits :: le.parts.map (·.2)) := hL
  obtain ⟨vs, ms, rfl, rfl, hseq⟩ := State.loadTy_agg_inv hLf hl
  obtain ⟨ss, hss, hsum⟩ := sizeOf_agg_inv hLf hsz
  have hss0 := hss
  have hms := LoadSeq.sizes (fun o ty v m n => State.loadTy_size structs' st' b f o ty v m n) hseq hss
  subst hms
  obtain ⟨ws, hws, hcov⟩ := parts_cover le.parts 0 hcum
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hss
  obtain ⟨s0, hs0, sss, hsss, rfl⟩ := hss
  have hs0' : s0 = 32 := by simp [H.sizeOf] at hs0; omega
  subst hs0'
  have hsumw : sss.sum = 32 * ws.sum := mapM_sizes_words (by omega) _ _ _ hsss hws
  have hwtot : word < 0 + ws.sum := by
    simp only [List.sum_cons] at hw
    have : (32 + sss.sum - 32) / 32 = ws.sum := by omega
    omega
  unfold LoweredEnum.path at hp
  simp only at hp
  split at hp
  · cases hp
  · cases hp
  · rename_i part start node hpart hget
    obtain ⟨k, start', node', w, hk, hgetk, hwn, h1, h2, h3⟩ := hcov word (by omega) hwtot
    rw [hk] at hpart hp
    simp only [Nat.add_sub_cancel] at hpart
    rw [hgetk] at hpart
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj hpart)
    subst e1 e2
    have hpk : (Ty.int le.tagBits :: le.parts.map (·.2))[k + 1]? = some node' := by simp [hgetk]
    have hwords : ((Ty.int le.tagBits :: le.parts.map (·.2)).take (k + 1)).mapM (wordsOf structs') =
        some (1 :: ws.take k) := by
      have h1 : wordsOf structs' (.int le.tagBits) = some 1 := by simp [wordsOf, H.sizeOf]
      rw [List.take_succ_cons, List.mapM_cons, h1, mapM_take hws k]
      rfl
    have hpath' : LoweredEnum.path.go structs' word ty (sizeFuel + 2) start' node' [(k + 1, node')] = some p := hp
    obtain ⟨x, mx, hxk, hxl⟩ := LoadSeq.elem (by omega) (fun o ty v m n hh hs' =>
      State.loadTy_size structs' st' b f o ty v m n hh hs') hseq hss0 (k + 1) hwords hpk
    obtain ⟨sk, hsk, -⟩ := mapM_getElem?_some hsss (k := k) (c := node') (by simp [hgetk])
    have hmk : mx = sk := State.loadTy_size structs' st' b f _ node' x mx sk hxl hsk
    have hskw : sk = 32 * w := wordsOf_mul (by omega) hsk hwn
    have hoff : o + 32 * (1 :: ws.take k).sum = (o + 32) + 32 * start' := by simp [h3]; ring
    rw [hoff, hmk] at hxl
    obtain ⟨suf, U, x', f', m', hp', hPT, hU, hex, hf', hl'⟩ :=
      go_load (base := o + 32) (st' := st') (b := b) _ start' node' [(k + 1, node')] p hpath' f (by omega) x sk
        (hwt _ (List.mem_of_getElem? hgetk)) hsk hxl h1 (by rw [hskw]; omega)
    refine ⟨U, x', f', m', ?_, ?_, hU, hf', ?_⟩
    · rw [hp']; simp [Val.extractPath, hxk, hex]
    · rw [hp']; exact .cons hLf hpk hPT
    · convert hl' using 2

theorem mapM_wordsOf_of_sizeOf {structs : List (String × List Ty)} {f : Nat} (hf : f ≤ sizeFuel) :
    ∀ (ts : List Ty) (ss : List Nat), ts.mapM (H.sizeOf structs f) = some ss →
      ∃ ws, ts.mapM (wordsOf structs) = some ws ∧ ss.sum = 32 * ws.sum
  | [], ss, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨[], rfl, rfl⟩
  | t :: ts, ss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    obtain ⟨ws, hws, hsum⟩ := mapM_wordsOf_of_sizeOf hf ts ss' hss
    have hw := wordsOf_eq hf hs
    have hm := sizeOf_mod32 structs f t s hs
    refine ⟨s / 32 :: ws, ?_, ?_⟩
    · simp [List.mapM_cons, hw, hws]
    · simp only [List.sum_cons]; omega

/-- `pick` finds a child if the children's words reach the word. -/
theorem pick_exists {structs' : List (String × List Ty)} {word : Nat} :
    ∀ (cs : List Ty) (i pos : Nat) (ws : List Nat), cs.mapM (wordsOf structs') = some ws → pos ≤ word →
      word < pos + ws.sum → ∃ r, LoweredEnum.path.go.pick structs' word i pos cs = some r
  | [], i, pos, ws, h, h1, h2 => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at h2; omega
  | c :: cs, i, pos, ws, h, h1, h2 => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    unfold LoweredEnum.path.go.pick
    simp only [hw]
    split
    · exact ⟨_, rfl⟩
    · rename_i hge
      exact pick_exists cs (i + 1) (pos + w) ws' hws' (by omega) (by simp at h2; omega)

/-- `LoweredEnum.path.go` finds the node if the word is within it and the fuel covers its depth. -/
theorem go_exists {structs' : List (String × List Ty)} {word : Nat} {ty : Ty} :
    ∀ (F fuel pos : Nat) (node : Ty) (path : List (Nat × Ty)), wordType structs' F node = true → F + 1 ≤ fuel →
      ∀ (g : Nat), g ≤ sizeFuel → ∀ (n : Nat), H.sizeOf structs' g node = some n → pos ≤ word →
        word < pos + n / 32 → ∃ p, LoweredEnum.path.go structs' word ty fuel pos node path = some p
  | F, 0, pos, node, path, hW, hF, g, hg, n, hs, hpos, hword => by omega
  | F, fuel + 1, pos, node, path, hW, hF, g, hg, n, hs, hpos, hword => by
    rw [LoweredEnum.path.go]
    split
    · exact ⟨_, rfl⟩
    · cases hfT : node.fieldTys structs' with
      | none => exact ⟨_, rfl⟩
      | some cs =>
        simp only [hfT]
        cases F with
        | zero =>
          rcases Ty.fieldTys_cases hfT with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [wordType] at hW
        | succ F' =>
          rw [wordType_of_fieldTys hfT] at hW
          cases g with
          | zero =>
            rcases Ty.fieldTys_cases hfT with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [H.sizeOf] at hs
          | succ g' =>
            obtain ⟨ss, hss, hsum⟩ := sizeOf_agg_inv hfT hs
            obtain ⟨ws, hws, hws'⟩ := mapM_wordsOf_of_sizeOf (by omega) cs ss hss
            obtain ⟨r, hr⟩ := pick_exists cs 0 pos ws hws hpos (by
              have : n / 32 = ws.sum := by omega
              omega)
            obtain ⟨i, pos', c⟩ := r
            simp only [hr]
            obtain ⟨k, ws2, w, hik, hk, hws2, hpos', hwc, hle, hlt⟩ := pick_pos cs 0 pos hpos hr
            obtain ⟨sk, hsk, -⟩ := mapM_getElem?_some hss hk
            have hskw : sk = 32 * w := wordsOf_mul (by omega) hsk hwc
            exact go_exists F' fuel pos' c _ (List.all_eq_true.mp hW c (List.mem_of_getElem? hk)) (by omega)
              g' (by omega) sk hsk hle (by rw [hskw]; omega)

/-- The path to a payload word of the lowered struct exists. -/
theorem path_exists {structs' : List (String × List Ty)} {word : Nat} {ty : Ty} {le : LoweredEnum}
    (hL : structs'.lookup le.loweredName = some (.int le.tagBits :: le.parts.map (·.2)))
    (hwt : ∀ p ∈ le.parts, wordType structs' sizeFuel p.2 = true) (hcum : partsCumulative structs' 0 le.parts = true)
    {f : Nat} (hf : f + 1 ≤ sizeFuel) {n : Nat}
    (hsz : H.sizeOf structs' (f + 1) (.struct le.loweredName) = some n) (hw : word < (n - 32) / 32) :
    ∃ p, le.path structs' word ty = some p := by
  have hLf : (Ty.struct le.loweredName).fieldTys structs' = some (.int le.tagBits :: le.parts.map (·.2)) := hL
  obtain ⟨ss, hss, rfl⟩ := sizeOf_agg_inv hLf hsz
  obtain ⟨ws, hws, hcov⟩ := parts_cover le.parts 0 hcum
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hss
  obtain ⟨s0, hs0, sss, hsss, rfl⟩ := hss
  have hs0' : s0 = 32 := by simp [H.sizeOf] at hs0; omega
  subst hs0'
  have hsumw : sss.sum = 32 * ws.sum := mapM_sizes_words (by omega) _ _ _ hsss hws
  have hwtot : word < 0 + ws.sum := by
    simp only [List.sum_cons] at hw
    have : (32 + sss.sum - 32) / 32 = ws.sum := by omega
    omega
  obtain ⟨k, start', node', w, hk, hgetk, hwn, h1, h2, h3⟩ := hcov word (by omega) hwtot
  obtain ⟨sk, hsk, -⟩ := mapM_getElem?_some hsss (k := k) (c := node') (by simp [hgetk])
  have hskw : sk = 32 * w := wordsOf_mul (by omega) hsk hwn
  obtain ⟨p, hp⟩ := go_exists (word := word) (ty := ty) sizeFuel (sizeFuel + 2) start' node' [(k + 1, node')]
    (hwt _ (List.mem_of_getElem? hgetk)) (by omega) f (by omega) sk hsk h1 (by rw [hskw]; omega)
  refine ⟨p, ?_⟩
  unfold LoweredEnum.path
  rw [hk]
  simp [hgetk]
  exact hp

end Fe.Sonatina.Stage3.Place.ObjLower
