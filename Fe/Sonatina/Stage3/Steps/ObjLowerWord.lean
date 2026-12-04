import Fe.Sonatina.Stage3.Steps.ObjLowerTable
import Fe.Sonatina.Stage3.Steps.ObjLowerVTFacts

/-!
# Reading a field of a lowered enum: types (`s3/enumtier`, step 2)

* `PathTy`: a path of (index, type) steps goes from a type through its children; `LoweredEnum.path` makes one from the
  lowered struct.
* `readWordVal` of a value that fits the lowered struct fits the type read (`readWordVal_fitsIn`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-! ## Paths -/

/-- The path goes from the type `T` through the children it names, to the type `U`. -/
inductive PathTy (structs' : List (String × List Ty)) : Ty → List (Nat × Ty) → Ty → Prop
  | nil {T : Ty} : PathTy structs' T [] T
  | cons {T : Ty} {cs : List Ty} {i : Nat} {c : Ty} {rest : List (Nat × Ty)} {U : Ty} :
      T.fieldTys structs' = some cs → cs[i]? = some c → PathTy structs' c rest U →
      PathTy structs' T ((i, c) :: rest) U

theorem PathTy.append {structs' : List (String × List Ty)} :
    ∀ {T : Ty} {p q : List (Nat × Ty)} {U V : Ty}, PathTy structs' T p U → PathTy structs' U q V →
      PathTy structs' T (p ++ q) V
  | _, _, _, _, _, .nil, h => h
  | _, _, _, _, _, .cons h1 h2 h3, h => .cons h1 h2 (PathTy.append h3 h)

theorem PathTy.last {structs' : List (String × List Ty)} :
    ∀ {T : Ty} {p : List (Nat × Ty)} {U : Ty}, PathTy structs' T p U → p ≠ [] →
      ∃ i, p.getLast? = some (i, U)
  | _, _, _, .nil, h => absurd rfl h
  | _, _, U, .cons (c := c) (rest := rest) h1 h2 h3, _ => by
    cases rest with
    | nil => cases h3; exact ⟨_, rfl⟩
    | cons r rs =>
      obtain ⟨i, hi⟩ := PathTy.last h3 (by simp)
      exact ⟨i, by simpa [List.getLast?_cons_cons] using hi⟩

theorem pick_spec {structs' : List (String × List Ty)} {word : Nat} :
    ∀ (cs : List Ty) (i pos : Nat) {j pos' : Nat} {c : Ty},
      LoweredEnum.path.go.pick structs' word i pos cs = some (j, pos', c) → ∃ k, j = i + k ∧ cs[k]? = some c
  | [], i, pos, _, _, _, h => by simp [LoweredEnum.path.go.pick] at h
  | d :: cs, i, pos, j, pos', c, h => by
    unfold LoweredEnum.path.go.pick at h
    cases hw : wordsOf structs' d with
    | none => simp [hw] at h
    | some w =>
      simp only [hw] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨0, rfl, rfl⟩
      · obtain ⟨k, hk, hk'⟩ := pick_spec cs (i + 1) (pos + w) h
        exact ⟨k + 1, by omega, by simpa using hk'⟩

theorem go_ty {structs' : List (String × List Ty)} {word : Nat} {ty : Ty} :
    ∀ (fuel pos : Nat) (node : Ty) (path p : List (Nat × Ty)),
      LoweredEnum.path.go structs' word ty fuel pos node path = some p →
      ∃ suf U, p = path ++ suf ∧ PathTy structs' node suf U ∧ (U = ty ∨ U.fieldTys structs' = none)
  | 0, pos, node, path, p, h => by simp [LoweredEnum.path.go] at h
  | fuel + 1, pos, node, path, p, h => by
    rw [LoweredEnum.path.go] at h
    split at h
    · rename_i he
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      exact ⟨[], node, by simp, .nil, Or.inl he.2⟩
    · cases hf : node.fieldTys structs' with
      | none =>
        simp only [hf] at h
        obtain rfl := Option.some.inj h
        exact ⟨[], node, by simp, .nil, Or.inr hf⟩
      | some cs =>
        simp only [hf] at h
        cases hp : LoweredEnum.path.go.pick structs' word 0 pos cs with
        | none => simp [hp] at h
        | some r =>
          obtain ⟨i, pos', c⟩ := r
          simp only [hp] at h
          obtain ⟨suf, U, rfl, hsuf, hU⟩ := go_ty fuel pos' c (path ++ [(i, c)]) p h
          obtain ⟨k, hk, hk'⟩ := pick_spec cs 0 pos hp
          refine ⟨(i, c) :: suf, U, by simp, .cons hf (by rw [hk]; simpa using hk') hsuf, hU⟩

/-- The path to a word of a lowered enum goes from its lowered struct through the types of its parts, to the type it
    ends at: the type asked for, or a leaf. -/
theorem path_ty {structs' : List (String × List Ty)} {le : LoweredEnum} {word : Nat} {ty : Ty}
    (hL : structs'.lookup le.loweredName = some (.int le.tagBits :: le.parts.map (·.2)))
    {p : List (Nat × Ty)} (h : le.path structs' word ty = some p) :
    ∃ U, PathTy structs' (.struct le.loweredName) p U ∧ p ≠ [] ∧ (U = ty ∨ U.fieldTys structs' = none) ∧
      ∃ part ∈ le.parts, ∃ suf, PathTy structs' part.2 suf U := by
  unfold LoweredEnum.path at h
  simp only at h
  split at h
  · cases h
  · cases h
  · rename_i part start node hpart hget
    obtain ⟨suf, U, rfl, hsuf, hU⟩ := go_ty _ _ _ _ _ h
    have hk : ∃ k, (List.filter (fun p => decide (p.1 ≤ word)) le.parts).length = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero hget
    obtain ⟨k, hk⟩ := hk
    rw [hk] at hpart
    have hpart' : le.parts[k]? = some (start, node) := by simpa using hpart
    refine ⟨U, PathTy.append (.cons (cs := .int le.tagBits :: le.parts.map (·.2)) (c := node) ?_ ?_ .nil) hsuf,
      by simp, hU, (start, node), List.mem_of_getElem? hpart', suf, hsuf⟩
    · simpa [Ty.fieldTys] using hL
    · rw [hk]; simp [hpart']

/-! ## Types that are words -/

/-- A type all of whose leaves are `i256` or pointers, without fuel. -/
inductive WordTy (structs' : List (String × List Ty)) : Ty → Prop
  | int : WordTy structs' (.int 256)
  | ptr (U : Ty) : WordTy structs' (.ptr U)
  | node {T : Ty} {cs : List Ty} : T.fieldTys structs' = some cs → (∀ c ∈ cs, WordTy structs' c) →
      WordTy structs' T

theorem wordType_of_fieldTys {structs' : List (String × List Ty)} {f : Nat} {T : Ty} {cs : List Ty}
    (hT : T.fieldTys structs' = some cs) : wordType structs' (f + 1) T = cs.all (wordType structs' f) := by
  cases T <;> simp_all [Ty.fieldTys, wordType]

theorem WordTy.of_wordType {structs' : List (String × List Ty)} :
    ∀ (fuel : Nat) (T : Ty), wordType structs' fuel T = true → WordTy structs' T := by
  intro fuel
  induction fuel with
  | zero =>
    intro T h
    cases T with
    | int n =>
      by_cases hn : n = 256
      · subst hn; exact .int
      · simp [wordType, hn] at h
    | ptr U => exact .ptr U
    | _ => simp [wordType] at h
  | succ f ih =>
    intro T h
    have node : ∀ cs, T.fieldTys structs' = some cs → WordTy structs' T := fun cs hf => by
      rw [wordType_of_fieldTys hf] at h
      exact .node hf fun c hc => ih c (List.all_eq_true.mp h c hc)
    cases T with
    | int n =>
      by_cases hn : n = 256
      · subst hn; exact .int
      · simp [wordType, hn, Ty.fieldTys] at h
    | ptr U => exact .ptr U
    | struct n =>
      cases hl : structs'.lookup n with
      | none => simp [wordType, Ty.fieldTys, hl] at h
      | some cs => exact node cs hl
    | array e k => exact node _ rfl
    | _ => simp [wordType, Ty.fieldTys] at h

theorem WordTy.leaf {structs' : List (String × List Ty)} {T : Ty} (h : WordTy structs' T)
    (hf : T.fieldTys structs' = none) : T = .int 256 ∨ ∃ U, T = .ptr U := by
  cases h with
  | int => exact Or.inl rfl
  | ptr U => exact Or.inr ⟨U, rfl⟩
  | node h1 => rw [hf] at h1; cases h1

theorem PathTy.wordTy {structs' : List (String × List Ty)} :
    ∀ {T : Ty} {p : List (Nat × Ty)} {U : Ty}, PathTy structs' T p U → WordTy structs' T → WordTy structs' U
  | _, _, _, .nil, h => h
  | _, _, _, .cons hT hc hr, h => by
    cases h with
    | int => simp [Ty.fieldTys] at hT
    | ptr U => simp [Ty.fieldTys] at hT
    | node h1 h2 =>
      rw [hT] at h1
      obtain rfl := Option.some.inj h1
      exact PathTy.wordTy hr (h2 _ (List.mem_of_getElem? hc))

theorem extractPath_fitsIn {structs' : List (String × List Ty)} :
    ∀ {T : Ty} {p : List (Nat × Ty)} {U : Ty}, PathTy structs' T p U → ∀ {v x : H.Val},
      v.fitsIn structs' T = true → Val.extractPath v p = some x → x.fitsIn structs' U = true
  | _, _, _, .nil, v, x, hv, h => by
    simp only [Val.extractPath, Option.some.injEq] at h
    subst h; exact hv
  | T, _, U, .cons (cs := cs) (i := i) (c := c) hT hc hrest, v, x, hv, h => by
    cases v with
    | agg fs =>
      rw [Val.fitsIn_agg_of_fieldTys hT] at hv
      obtain ⟨hl, hz⟩ := fitsEach_spec hv
      simp only [Val.extractPath] at h
      cases hfi : fs[i]? with
      | none => simp [hfi] at h
      | some y =>
        simp only [hfi, Option.bind_some] at h
        have hy : y.fitsIn structs' c = true := by
          refine hz (c, y) ?_
          rw [List.mem_iff_getElem?]
          exact ⟨i, by simp [List.getElem?_zip_eq_some, hc, hfi]⟩
        exact extractPath_fitsIn hrest hy h
    | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.extractPath] at h

theorem wrap_lt' (bits : Nat) (n : Int) : wrap bits n < 2 ^ bits := by
  unfold wrap
  have hpos : (0 : Int) < 2 ^ bits := by positivity
  have h1 := Int.emod_nonneg n hpos.ne'
  have h2 := Int.emod_lt_of_pos n hpos
  have h3 : ((n % (2 ^ bits : Int)).toNat : Int) = n % (2 ^ bits : Int) := Int.toNat_of_nonneg h1
  have h4 : ((n % (2 ^ bits : Int)).toNat : Int) < ((2 ^ bits : Nat) : Int) := by
    rw [h3]; push_cast; exact h2
  exact_mod_cast h4

theorem castOpVal_fits {structs' : List (String × List Ty)} {op : CastOp} {x y : H.Val} {fromTy toTy : Ty}
    (hfrom : fromTy = .int 256 ∨ ∃ U, fromTy = .ptr U) (hx : x.fitsIn structs' fromTy = true)
    (h : castOpVal op x toTy = some y) : y.fitsIn structs' toTy = true := by
  by_cases h256 : toTy = .int 256
  · subst h256
    rcases hfrom with rfl | ⟨U, rfl⟩ <;> cases op <;> cases x <;>
      simp_all [castOpVal, Val.fitsIn, Ty.value, widths, Ty.bits, wrap_lt', CastOp.eval] <;>
      (try (obtain ⟨-, rfl⟩ := h; simp [Val.fitsIn, wrap_lt'])) <;>
      (try (simpa using wrap_lt' 256 _)) <;> (try assumption) <;> (try exact hx.2)
  · rcases hfrom with rfl | ⟨U, rfl⟩ <;> cases op <;> cases x <;> cases toTy <;>
      simp_all [castOpVal, Val.fitsIn, Ty.value, widths, Ty.bits, wrap_lt', CastOp.eval] <;>
      (try (obtain ⟨-, rfl⟩ := h; simp [Val.fitsIn, wrap_lt'])) <;>
      (try (simpa using wrap_lt' 256 _)) <;> (try assumption) <;> (try exact hx.2)

theorem truncNuwVal_fits {structs' : List (String × List Ty)} {x y : H.Val} {toTy : Ty}
    (h : truncNuwVal x toTy = some y) : y.fitsIn structs' toTy = true := by
  cases x with
  | int bits v =>
    simp only [truncNuwVal] at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      cases toTy <;> simp_all [Val.fitsIn, Ty.bits]
    all_goals cases h
  | ptr _ _ => cases h
  | agg _ => cases h
  | cref _ _ _ => cases h

/-- A cast of a word that fits `i256` or a pointer fits the type it is cast to. -/
theorem castWordVal_fits {structs' : List (String × List Ty)} {x y : H.Val} {fromTy toTy : Ty}
    (hfrom : fromTy = .int 256 ∨ ∃ U, fromTy = .ptr U) (hx : x.fitsIn structs' fromTy = true)
    (h : castWordVal x fromTy toTy = some y) : y.fitsIn structs' toTy = true := by
  unfold castWordVal at h
  split at h
  · rename_i he
    obtain rfl := Option.some.inj h
    simp only [beq_iff_eq] at he
    rw [← he]; exact hx
  · split at h
    · exact castOpVal_fits hfrom hx h
    · exact castOpVal_fits hfrom hx h
    · exact castOpVal_fits hfrom hx h
    · split at h
      · exact castOpVal_fits hfrom hx h
      · exact truncNuwVal_fits h
    · cases h

/-! ## What `readWordVal` reads fits the type read -/

theorem fitsEach_append {structs' : List (String × List Ty)} :
    ∀ {a b : List H.Val} {ta tb : List Ty}, a.length = ta.length → H.Val.fitsEach structs' a ta = true →
      H.Val.fitsEach structs' b tb = true → H.Val.fitsEach structs' (a ++ b) (ta ++ tb) = true
  | [], b, [], tb, _, _, h => by simpa using h
  | x :: a, b, t :: ta, tb, hl, h1, h2 => by
    simp only [List.cons_append, H.Val.fitsEach, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, fitsEach_append (by simpa using hl) h1.2 h2⟩
  | [], _, _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, _, [], _, hl, _, _ => by simp at hl

theorem foldlM_read_fits {structs' : List (String × List Ty)} {F : Nat → Ty → Option H.Val}
    (hF : ∀ n c x, F n c = some x → x.fitsIn structs' c = true) :
    ∀ (children : List Ty) (acc : Nat × List H.Val) (pre : List Ty) (r : Nat × List H.Val),
      acc.2.length = pre.length → H.Val.fitsEach structs' acc.2 pre = true →
      children.foldlM (fun (acc : Nat × List H.Val) child => do
        let x ← F acc.1 child
        let cw ← wordsOf structs' child
        return (acc.1 + cw, acc.2 ++ [x])) acc = some r →
      H.Val.fitsEach structs' r.2 (pre ++ children) = true
  | [], acc, pre, r, hl, hf, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simpa using hf
  | c :: cs, acc, pre, r, hl, hf, h => by
    simp only [List.foldlM_cons] at h
    cases hx : F acc.1 c with
    | none => simp [hx] at h
    | some x =>
      cases hw : wordsOf structs' c with
      | none => simp [hx, hw] at h
      | some cw =>
        simp only [hx, hw, Option.bind_some, Option.pure_def] at h
        have h1 := fitsEach_append (b := [x]) (tb := [c]) hl hf (by simp [H.Val.fitsEach, hF _ _ _ hx])
        have := foldlM_read_fits hF cs (acc.1 + cw, acc.2 ++ [x]) (pre ++ [c]) r (by simp [hl]) h1 h
        simpa using this

/-- What `readWordVal` reads from a value that fits the lowered struct fits the type it reads. -/
theorem readWordVal_fitsIn {structs' : List (String × List Ty)} {le : LoweredEnum} {v' : H.Val}
    (hL : structs'.lookup le.loweredName = some (.int le.tagBits :: le.parts.map (·.2)))
    (hwt : ∀ p ∈ le.parts, wordType structs' sizeFuel p.2 = true)
    (hv : v'.fitsIn structs' (.struct le.loweredName) = true) :
    ∀ (fuel word : Nat) (ty : Ty) (x : H.Val), readWordVal structs' le fuel word ty v' = some x →
      x.fitsIn structs' ty = true
  | 0, _, _, _, h => by simp [readWordVal] at h
  | fuel + 1, word, ty, x, h => by
    unfold readWordVal at h
    cases hw : wordsOf structs' ty with
    | none => simp [hw] at h
    | some w =>
      simp only [hw, Option.bind_eq_bind, Option.bind_some] at h
      by_cases h0 : (w == 0) = true
      · simp only [h0, ↓reduceIte] at h
        split at h
        · cases h
        · exact H.Val.zeroOf_fitsIn _ _ _ _ h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        cases hp : le.path structs' word ty with
        | none => simp [hp] at h
        | some path =>
          simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
          obtain ⟨U, hPT, hne, hU, part, hpart, suf, hsuf⟩ := path_ty hL hp
          obtain ⟨i, hlast⟩ := hPT.last hne
          simp only [hlast, Option.bind_eq_bind, Option.bind_some] at h
          by_cases hb : (U == ty) = true
          · simp only [hb, ↓reduceIte] at h
            have := extractPath_fitsIn hPT hv h
            rwa [beq_iff_eq.mp hb] at this
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
            cases hf : ty.fieldTys structs' with
            | none =>
              simp only [hf] at h
              cases he : Val.extractPath v' path with
              | none => simp [he] at h
              | some leaf =>
                simp only [he, Option.bind_eq_bind, Option.bind_some] at h
                have hleaf := extractPath_fitsIn hPT hv he
                have hU' : U.fieldTys structs' = none := by
                  rcases hU with hU | hU
                  · exact absurd (by simp [hU]) hb
                  · exact hU
                have hW := PathTy.wordTy hsuf (WordTy.of_wordType _ _ (hwt part hpart))
                cases hc : castWordVal leaf U ty with
                | none => simp [hc] at h
                | some y =>
                  simp only [hc, Option.filter] at h
                  split at h
                  · obtain rfl := Option.some.inj h
                    exact castWordVal_fits (WordTy.leaf hW hU') hleaf hc
                  · cases h
            | some children =>
              simp only [hf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
              obtain ⟨r, hr, rfl⟩ := h
              rw [H.Val.fitsIn_agg_of_fieldTys hf]
              have := foldlM_read_fits (structs' := structs') (F := fun n c => readWordVal structs' le fuel n c v')
                (fun n c x hx => readWordVal_fitsIn hL hwt hv fuel n c x hx) children (word, []) [] r rfl rfl hr
              simpa using this

end Fe.Sonatina.Stage3.Place.ObjLower
