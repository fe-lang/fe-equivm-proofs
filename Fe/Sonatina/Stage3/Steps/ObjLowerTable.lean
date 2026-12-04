import Fe.Sonatina.Stage3.Steps.ObjLowerLayout
import Fe.Sonatina.Cfg.AggFactsV

/-!
# What `tableOk` establishes (`s3/enumtier`, step 2)

`TableOk structs structs' em dead les` is what a successful `tableOk structs structs'` says of the two struct tables
(`tableOk_spec`): the enum entries are verbatim, every other struct that is not dead is lowered by `lowerTyE em`, and for
each lowered enum its layout (`EnumSpec`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- What the table says of the lowered enum `E` with the layout `le`. -/
structure EnumSpec (structs structs' : List (String × List Ty)) (em : EnumMap) (E : String) (le : LoweredEnum) :
    Prop where
  name : em.lookup E = some le.loweredName
  entry : ∃ vs, enumEntry structs E = some (le.tagBits, vs)
  variants : ∃ vss, enumVariants structs E = some vss ∧ vss ≠ [] ∧
    (∀ vs ∈ vss, ∀ F ∈ vs, Ty.vType structs sizeFuel F = true) ∧
    (∀ vs ∈ vss, ∀ F ∈ vs, wordsOf structs' (lowerTyE em F) = some 0 ∨ allWords structs' (sizeFuel - 1) (lowerTyE em F) = true) ∧
    payloadParts structs' (vss.map (·.map (lowerTyE em))) = some le.parts ∧
    (vss.map (·.map (lowerTyE em))).mapM (fieldWords structs') = some le.fields ∧
    le.tagBits = tagBits vss.length
  table : structs'.lookup le.loweredName = some (.int le.tagBits :: le.parts.map (·.2))
  size : ∃ n, H.sizeOf structs sizeFuel (.enum E) = some n ∧
    H.sizeOf structs' sizeFuel (.struct le.loweredName) = some n
  wordType : ∀ p ∈ le.parts, wordType structs' sizeFuel p.2 = true
  cumulative : partsCumulative structs' 0 le.parts = true
  sizeAtEveryFuel : ∀ f ≤ sizeFuel, ∀ a, H.sizeOf structs f (.enum E) = some a →
    H.sizeOf structs' f (.struct le.loweredName) = some a
  /-- The fields of a variant that have words are at nodes that are no ancestor of one another. -/
  paths : fieldPathsOk structs' le = true

/-- What a successful `tableOk` says of the tables before and after the pass. -/
structure TableOk (structs structs' : List (String × List Ty)) (em : EnumMap) (dead : List String)
    (les : List LoweredEnum) : Prop where
  lower : ∀ n fs, structs.lookup n = some fs → isEnumTableEntry structs n = false → n ∉ dead →
    structs'.lookup n = some (fs.map (lowerTyE em))
  entries : ∀ n fs, structs.lookup n = some fs → isEnumTableEntry structs n = true → structs'.lookup n = some fs
  enums : ∀ le ∈ les, EnumSpec structs structs' em le.enumName le
  layouts : ∀ E L, em.lookup E = some L → ∃ le ∈ les, le.enumName = E ∧ le.loweredName = L

theorem Except.mapM_forall₂ {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → List.Forall₂ (fun a b => f a = .ok b) l r
  | [], r, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact .nil
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h
    cases hf : f a with
    | error e => simp [hf, Bind.bind, Except.bind] at h
    | ok b =>
      cases hl : l.mapM f with
      | error e => simp [hf, hl, Bind.bind, Except.bind] at h
      | ok bs =>
        simp only [hf, hl, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact .cons hf (Except.mapM_forall₂ f l bs hl)

theorem deadHead_spec {structs structs' : List (String × List Ty)} {em : EnumMap} {n : String} {fs : List Ty}
    {h : List String} (hh : deadHead structs structs' em n fs = .ok h) (hn : isEnumTableEntry structs n = false) :
    structs'.lookup n = some (fs.map (lowerTyE em)) ∨ h = [n] := by
  unfold deadHead at hh
  simp only [hn, Bool.false_eq_true, ↓reduceIte] at hh
  cases hl : structs'.lookup n with
  | none => simp [hl] at hh
  | some fs' =>
    simp only [hl] at hh
    by_cases h1 : (fs' == fs.map (lowerTyE em)) = true
    · left; simp only [beq_iff_eq] at h1; rw [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hh
      by_cases h2 : (fs' == fs) = true
      · simp only [h2, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hh
        exact Or.inr hh.symm
      · simp [h2] at hh

theorem deadOf_spec (structs structs' : List (String × List Ty)) (em : EnumMap) :
    ∀ (l : List (String × List Ty)) (d : List String), deadOf structs structs' em l = .ok d →
      ∀ n fs, (n, fs) ∈ l → isEnumTableEntry structs n = false →
        structs'.lookup n = some (fs.map (lowerTyE em)) ∨ n ∈ d
  | [], d, h, n, fs, hm, _ => by simp at hm
  | (m, gs) :: rest, d, h, n, fs, hm, hn => by
    simp only [deadOf] at h
    cases hh : deadHead structs structs' em m gs with
    | error e => simp [hh, Bind.bind, Except.bind] at h
    | ok here =>
      cases hr : deadOf structs structs' em rest with
      | error e => simp [hh, hr, Bind.bind, Except.bind] at h
      | ok dr =>
        simp only [hh, hr, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp hm with hm | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
          rcases deadHead_spec hh hn with h1 | h1
          · exact Or.inl h1
          · right; rw [h1]; simp
        · rcases deadOf_spec structs structs' em rest dr hr n fs hm hn with h1 | h1
          · exact Or.inl h1
          · right; exact List.mem_append_right _ h1

theorem leOf_spec {structs structs' : List (String × List Ty)} {em : EnumMap} {E L : String} {le : LoweredEnum}
    (h : leOf structs structs' em (E, L) = .ok le) :
    le.enumName = E ∧ le.loweredName = L ∧ ∃ vss, enumVariants structs E = some vss ∧ vss ≠ [] ∧
      (∀ vs ∈ vss, ∀ F ∈ vs, Ty.vType structs sizeFuel F = true) ∧
      (∀ vs ∈ vss, ∀ F ∈ vs, wordsOf structs' (lowerTyE em F) = some 0 ∨ allWords structs' (sizeFuel - 1) (lowerTyE em F) = true) ∧
      payloadParts structs' (vss.map (·.map (lowerTyE em))) = some le.parts ∧
      (vss.map (·.map (lowerTyE em))).mapM (fieldWords structs') = some le.fields ∧
      le.tagBits = tagBits vss.length ∧
      structs'.lookup L = some (.int le.tagBits :: le.parts.map (·.2)) ∧
      (∀ p ∈ le.parts, wordType structs' sizeFuel p.2 = true) ∧
      ∃ n, H.sizeOf structs sizeFuel (.enum E) = some n ∧ H.sizeOf structs' sizeFuel (.struct L) = some n ∧
        partsCumulative structs' 0 le.parts = true ∧ sizeAtEveryFuel structs structs' E L = true ∧
        fieldPathsOk structs' le = true := by
  unfold leOf at h
  simp only at h
  split at h
  · cases h
  · rename_i vss hvss
    split at h
    · cases h
    · rename_i hne
      split at h
      · cases h
      · rename_i hvt
        split at h
        · cases h
        · rename_i parts hparts
          split at h
          · cases h
          · rename_i hlook
            split at h
            · cases h
            · rename_i hwt
              split at h
              · cases h
              · rename_i hallw
                split at h
                · cases h
                · rename_i hcum
                  split at h
                  · cases h
                  · rename_i hszf
                    split at h
                    · rename_i a b hsa hsb
                      split at h
                      · cases h
                      · rename_i hab
                        split at h
                        · cases h
                        · rename_i fields hf
                          split at h
                          · cases h
                          · rename_i hpaths
                            obtain rfl := Except.ok.inj h
                            refine ⟨rfl, rfl, vss, hvss, ?_, ?_, ?_, hparts, hf, rfl, ?_, ?_, a, hsa, ?_, ?_, ?_, ?_⟩
                            · simpa using hne
                            · simpa [List.all_eq_true] using hvt
                            · have hall' : ∀ x ∈ vss, ∀ y ∈ x, ¬wordsOf structs' (lowerTyE em y) = some 0 →
                                  allWords structs' (sizeFuel - 1) (lowerTyE em y) = true := by
                                simpa [List.all_eq_true, List.mem_map] using hallw
                              intro vs0 hvs0 F hF
                              by_cases hz : wordsOf structs' (lowerTyE em F) = some 0
                              · exact Or.inl hz
                              · exact Or.inr (hall' vs0 hvs0 F hF hz)
                            · simpa using hlook
                            · simpa [List.all_eq_true] using hwt
                            · simp only [bne_iff_ne, ne_eq, not_not] at hab
                              rw [hsb, hab]
                            · simpa using hcum
                            · simpa using hszf
                            · simpa using hpaths
                    · cases h

theorem mem_of_lookup' {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp [List.lookup] at h
  | (k, v) :: l, h => by
    unfold List.lookup at h
    split at h
    · next he => cases h; rw [eq_of_beq he]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup' h)

theorem lookup_of_mem_nodup {l : List (String × String)} (hn : (l.map (·.1)).Nodup) {a b : String}
    (h : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [List.lookup]
    · have hne : x ≠ a := fun hx => hn.1 ⟨(a, b), h, hx.symm⟩
      have hb : (a == x) = false := by simpa using Ne.symm hne
      simp only [List.lookup, hb]
      exact ih hn.2 h

/-- The variants of an enum: its entry, and each variant's fields as the table lists them. -/
theorem enumVariants_spec {structs : List (String × List Ty)} {name : String} {vss : List (List Ty)}
    (h : enumVariants structs name = some vss) :
    ∃ tb vs, enumEntry structs name = some (tb, vs) ∧ tb = tagBits vs.length ∧ vss.length = vs.length ∧
      ∀ t tys, vss[t]? = some tys → t < vs.length ∧ structs.lookup (variantName name t) = some tys := by
  unfold enumVariants at h
  cases he : enumEntry structs name with
  | none => simp [he] at h
  | some p =>
    obtain ⟨tb, vs⟩ := p
    simp only [he, Option.bind_some] at h
    obtain ⟨hl, hg⟩ := getElem_of_mapM_some _ h
    refine ⟨tb, vs, rfl, (enumEntry_spec he).2.2.1, hl, fun t tys ht => ?_⟩
    have hlt : t < vs.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at ht
      cases ht
    refine ⟨hlt, ?_⟩
    have h1 := hg t hlt
    rw [enumEntry_getElem he hlt] at h1
    have h2 : vss[t]'(by omega) = tys := by
      rw [List.getElem?_eq_getElem (by omega)] at ht
      exact Option.some.inj ht
    simpa [h2] using h1

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, List.Forall₂ R l r → ∀ {a : α}, a ∈ l → ∃ b ∈ r, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab hrest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_mem_left hrest h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, List.Forall₂ R l r → ∀ {b : β}, b ∈ r → ∃ a ∈ l, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab hrest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_right hrest h
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem tableOk_spec {structs structs' : List (String × List Ty)} {em : EnumMap} {dead : List String}
    {les : List LoweredEnum} (h : tableOk structs structs' = .ok (em, dead, les)) :
    TableOk structs structs' em dead les := by
  unfold tableOk at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i em0 hem
      split at h
      · cases h
      · rename_i hnd
        split at h
        · cases h
        · rename_i hfind
          split at h
          · cases h
          · rename_i hadd
            split at h
            · cases h
            · rename_i dead0 hdead
              split at h
              · cases h
              · rename_i les0 hles
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                have hnd' : (em0.map (·.1)).Nodup := by
                  rw [← nodupN_iff]; simpa using hnd
                have hff := Except.mapM_forall₂ _ _ _ hles
                refine ⟨fun n fs hl he hd => ?_, fun n fs hl he => ?_, fun le hle => ?_, fun E L hl => ?_⟩
                · have hm : (n, fs) ∈ structs := mem_of_lookup' hl
                  rcases deadOf_spec structs structs' em0 structs dead0 hdead n fs hm he with h1 | h1
                  · exact h1
                  · exact absurd h1 hd
                · have hm : (n, fs) ∈ structs := mem_of_lookup' hl
                  have := List.find?_eq_none.mp hfind (n, fs) hm
                  by_contra hc
                  exact this (by simp [he, hc])
                · obtain ⟨p, hp, hl'⟩ := forall₂_mem_right hff hle
                  obtain ⟨E, L⟩ := p
                  obtain ⟨h1, h2, vss, hv, hne, hvt, hallw, hp', hf, htb, hlk, hwt, n, hn1, hn2, hcum, hszf, hpaths⟩ := leOf_spec hl'
                  have hlook : em0.lookup E = some L := lookup_of_mem_nodup hnd' hp
                  rw [h1]
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · rw [h2]; exact hlook
                  · obtain ⟨tb, vs, he, htb', hl2, -⟩ := enumVariants_spec hv
                    exact ⟨vs, by rw [he, htb, hl2, ← htb']⟩
                  · exact ⟨vss, hv, hne, hvt, hallw, hp', hf, htb⟩
                  · rw [h2]; exact hlk
                  · exact ⟨n, h1 ▸ hn1, h2 ▸ hn2⟩
                  · exact hwt
                  · exact hcum
                  · intro f hf a ha
                    have := List.all_eq_true.mp (show sizeAtEveryFuel structs structs' E L = true from hszf) f
                      (List.mem_range.mpr (by omega))
                    rw [h2]
                    simp only [ha] at this
                    simpa using this
                  · exact hpaths
                · have hm : (E, L) ∈ em0 := mem_of_lookup' hl
                  obtain ⟨le, hle, hl'⟩ := forall₂_mem_left hff hm
                  obtain ⟨h1, h2, -⟩ := leOf_spec hl'
                  exact ⟨le, hle, h1, h2⟩

end Fe.Sonatina.Stage3.Place.ObjLower
