import Fe.Sonatina.Stage3.Steps.ObjLowerCast
import Fe.Sonatina.Stage3.Steps.ObjLowerGoLoad

/-!
# A field of a lowered enum, read from the loaded struct, is its own load (`s3/enumtier`, step 2)

`readWordVal_load`: if the output loads a field of the active variant directly, at the field's type and the offset of its
payload word, then `readWordVal` of the struct the output loaded gives that value.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- The scalar leaves of a type are integers of a width of the IR and pointers. -/
inductive Leaves (structs' : List (String × List Ty)) : Ty → Prop
  | int (k : Nat) : widths.contains k = true → Leaves structs' (.int k)
  | ptr (U : Ty) : Leaves structs' (.ptr U)
  | node {T : Ty} {cs : List Ty} : T.fieldTys structs' = some cs → (∀ c ∈ cs, Leaves structs' c) → Leaves structs' T

theorem Leaves.scalar {structs' : List (String × List Ty)} {T : Ty} (h : Leaves structs' T)
    (hf : T.fieldTys structs' = none) : (∃ k, T = .int k ∧ widths.contains k = true) ∨ ∃ V, T = .ptr V := by
  cases h with
  | int k hk => exact Or.inl ⟨k, rfl, hk⟩
  | ptr U => exact Or.inr ⟨U, rfl⟩
  | node h1 => rw [hf] at h1; cases h1

theorem allWords_pos {structs : List (String × List Ty)} {R : Nat} {ty : Ty} (h : allWords structs R ty = true) :
    ∃ w, wordsOf structs ty = some w ∧ 0 < w := by
  cases R <;> simp only [allWords] at h <;> cases hw : wordsOf structs ty <;> simp [hw] at h <;>
    exact ⟨_, rfl, h.1⟩

theorem foldlM_read_eq {structs' : List (String × List Ty)} {F : Nat → Ty → Option H.Val} :
    ∀ (cs : List Ty) (pos : Nat) (vals0 ys : List H.Val) (ws : List Nat), cs.mapM (wordsOf structs') = some ws →
      ys.length = cs.length →
      (∀ (j : Nat) (c : Ty) (y : H.Val), cs[j]? = some c → ys[j]? = some y → F (pos + (ws.take j).sum) c = some y) →
      cs.foldlM (fun (acc : Nat × List H.Val) c => do
        let x ← F acc.1 c
        let cw ← wordsOf structs' c
        return (acc.1 + cw, acc.2 ++ [x])) (pos, vals0) = some (pos + ws.sum, vals0 ++ ys)
  | [], pos, vals0, ys, ws, h, hl, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp hl
    simp
  | c :: cs, pos, vals0, ys, ws, h, hl, hF => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    cases ys with
    | nil => simp at hl
    | cons y ys' =>
      simp only [List.foldlM_cons]
      have h0 := hF 0 c y rfl rfl
      simp only [List.take_zero, List.sum_nil, Nat.add_zero] at h0
      simp only [h0, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      have := foldlM_read_eq cs (pos + w) (vals0 ++ [y]) ys' ws' hws' (by simpa using hl) (fun j c' y' hc hy => by
        have := hF (j + 1) c' y' (by simpa using hc) (by simpa using hy)
        simpa [Nat.add_assoc] using this)
      simp only [Option.bind_eq_bind, Option.pure_def] at this
      rw [this]
      simp [Nat.add_assoc]

theorem LoadSeq.length {structs : List (String × List Ty)} {st : H.State} {b f : Nat} :
    ∀ {o : Nat} {tys : List Ty} {vs : List H.Val} {ms : List Nat}, H.LoadSeq structs st b f o tys vs ms →
      vs.length = tys.length
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ h => by simp [LoadSeq.length h]

theorem PathTy.det {structs' : List (String × List Ty)} :
    ∀ {T : Ty} {p : List (Nat × Ty)} {U U' : Ty}, PathTy structs' T p U → PathTy structs' T p U' → U = U'
  | _, _, _, _, .nil, .nil => rfl
  | _, _, _, _, .cons h1 h2 h3, .cons h1' h2' h3' => PathTy.det h3 h3'

theorem take_sum_le (ws : List Nat) (j w : Nat) (h : ws[j]? = some w) : (ws.take j).sum + w ≤ ws.sum := by
  induction ws generalizing j with
  | nil => simp at h
  | cons a ws ih =>
    cases j with
    | zero => simp at h; subst h; simp
    | succ j =>
      have := ih j (by simpa using h)
      simp only [List.take_succ_cons, List.sum_cons]
      omega

theorem readWordVal_load {structs' : List (String × List Ty)} {st' : H.State} {b o : Nat} {le : LoweredEnum}
    (hL : structs'.lookup le.loweredName = some (.int le.tagBits :: le.parts.map (·.2)))
    (hwt : ∀ p ∈ le.parts, wordType structs' sizeFuel p.2 = true) (hcum : partsCumulative structs' 0 le.parts = true)
    {f : Nat} (hf : f + 1 ≤ sizeFuel) {X : H.Val} {n : Nat}
    (hsz : H.sizeOf structs' (f + 1) (.struct le.loweredName) = some n)
    (hl : st'.loadTy structs' b (f + 1) o (.struct le.loweredName) = some (X, n)) :
    ∀ (R word : Nat) (ty : Ty) (g : Nat) (y : H.Val) (m : Nat), g ≤ sizeFuel → Leaves structs' ty →
      allWords structs' R ty = true → H.sizeOf structs' g ty = some m → word + m / 32 ≤ (n - 32) / 32 →
      st'.loadTy structs' b g (o + 32 + 32 * word) ty = some (y, m) →
      readWordVal structs' le (R + 1) word ty X = some y := by
  have hwt' : ∀ p ∈ le.parts, WordTy structs' p.2 := fun p hp => WordTy.of_wordType _ _ (hwt p hp)
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
  intro word ty g y m hg hLv hAW hs hword hld
  obtain ⟨w, hwo, hwpos⟩ := allWords_pos hAW
  have hwe : wordsOf structs' ty = some (m / 32) := wordsOf_eq hg hs
  rw [hwe] at hwo
  obtain rfl := Option.some.inj hwo
  have hw_lt : word < (n - 32) / 32 := by omega
  obtain ⟨p, hp⟩ := path_exists (ty := ty) hL hwt hcum hf hsz hw_lt
  obtain ⟨U, x, f', m', hex, hPT, hU, hf', hlx⟩ := path_load hL hwt' hcum hf hsz hl hp hw_lt
  obtain ⟨U0, hPT0, hne, -, part, hpart, suf, hsuf⟩ := path_ty hL hp
  have hUU : U0 = U := PathTy.det hPT0 hPT
  subst hUU
  obtain ⟨i, hlast⟩ := hPT.last hne
  have hWU : WordTy structs' U0 := PathTy.wordTy hsuf (hwt' part hpart)
  unfold readWordVal
  have hm0 : ¬ (m / 32 == 0) = true := by simp; omega
  simp only [hwe, Option.bind_eq_bind, Option.bind_some, hm0, Bool.false_eq_true, ↓reduceIte, hp, hlast]
  by_cases hUt : (U0 == ty) = true
  · simp only [hUt, ↓reduceIte, hex]
    have hUt' : U0 = ty := beq_iff_eq.mp hUt
    subst hUt'
    have h1 := State.loadTy_mono structs' st' b f' (max f' g) _ U0 _ hlx (le_max_left _ _)
    have h2 := State.loadTy_mono structs' st' b g (max f' g) _ U0 _ hld (le_max_right _ _)
    rw [h1] at h2
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h2)
    rfl
  · simp only [hUt, Bool.false_eq_true, ↓reduceIte]
    have hUne : U0 ≠ ty := fun h => hUt (by simp [h])
    cases hF : ty.fieldTys structs' with
    | none =>
      simp only [hex, Option.bind_some]
      have hU' : U0.fieldTys structs' = none := by
        rcases hU with h | h
        · exact absurd h hUne
        · exact h
      have hUw := WordTy.leaf hWU hU'
      obtain ⟨hcast, hcells⟩ := cast_load hUw (Leaves.scalar hLv hF) hUne hlx hld
      simp [Option.filter, hcast, hcells]
    | some children =>
      simp only [hF]
      cases R with
      | zero => simp [allWords, hwe, hF] at hAW
      | succ R' =>
        simp only [allWords, hwe, hF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hAW
        obtain ⟨-, hAWc⟩ := hAW
        cases g with
        | zero =>
          rcases Ty.fieldTys_cases hF with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [H.sizeOf] at hs
        | succ g0 =>
          obtain ⟨ys, ms, rfl, hmsum, hseq⟩ := State.loadTy_agg_inv hF hld
          obtain ⟨ss, hss, hsum⟩ := sizeOf_agg_inv hF hs
          have hms := LoadSeq.sizes (fun o ty v m n => State.loadTy_size structs' st' b g0 o ty v m n) hseq hss
          subst hms
          obtain ⟨ws, hws, hws'⟩ := mapM_wordsOf_of_sizeOf (by omega : g0 ≤ sizeFuel) children ms hss
          have hLc : ∀ c ∈ children, Leaves structs' c := by
            cases hLv with
            | int => simp [Ty.fieldTys] at hF
            | ptr U => simp [Ty.fieldTys] at hF
            | node h1 h2 => rw [hF] at h1; obtain rfl := Option.some.inj h1; exact h2
          have hfold := foldlM_read_eq (structs' := structs') (F := fun pos c => readWordVal structs' le (R' + 1) pos c X)
            children word [] ys ws hws (LoadSeq.length hseq) (fun j c y' hj hy' => by
              obtain ⟨sk, hsk, -⟩ := mapM_getElem?_some hss hj
              obtain ⟨wj, hwj, hwj'⟩ := mapM_getElem?_some hws hj
              obtain ⟨x, mj, hx, hlj⟩ := LoadSeq.elem (by omega : g0 ≤ sizeFuel) (fun o ty v m n hh hs' =>
                State.loadTy_size structs' st' b g0 o ty v m n hh hs') hseq hss j (mapM_take hws j) hj
              rw [hy'] at hx
              obtain rfl := Option.some.inj hx
              have hmk : mj = sk := State.loadTy_size structs' st' b g0 _ c y' mj sk hlj hsk
              have hskw : sk = 32 * wj := wordsOf_mul (by omega) hsk hwj
              have hb := take_sum_le ws j wj hwj'
              have hoff : o + 32 + 32 * word + 32 * (ws.take j).sum = o + 32 + 32 * (word + (ws.take j).sum) := by ring
              rw [hoff, hmk] at hlj
              exact ih R' (by omega) (word + (ws.take j).sum) c g0 y' sk (by omega) (hLc c (List.mem_of_getElem? hj))
                (hAWc c (List.mem_of_getElem? hj)) hsk (by omega) hlj)
          simp only [Option.bind_eq_bind, Option.pure_def] at hfold
          simp only [Option.pure_def]
          rw [hfold]
          try simp

end Fe.Sonatina.Stage3.Place.ObjLower
