import Fe.Sonatina.Stage3.Steps.EvmLegRun

/-!
# EVM legalization, core tier: what an accepted function says (`s3/s7a`)

`whyWith M f f' m = none` unfolded: the blocks are paired, with their bodies, phis and terminators
accepted; the renaming `m` and the temporaries are fresh and one-to-one against the input's ids.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

theorem lookup_unit : ∀ (l : List Nat) (x : Nat),
    (l.map fun y => (y, ())).lookup x = if x ∈ l then some () else none
  | [], x => by simp [List.lookup]
  | y :: l, x => by
    by_cases h : x = y
    · subst h; simp [List.lookup]
    · have h' : (x == y) = false := by simpa using h
      simp [List.lookup, h', lookup_unit l x, h]

theorem idSet_isNone {f : HFunc} {x : Nat} : ((idSet f).find? x).isNone = true ↔ x ∉ f.ids := by
  unfold idSet
  rw [Steps.NatMap.find?_ofList, lookup_unit]
  by_cases h : x ∈ f.ids <;> simp [h]

theorem lookup_of_mem_nodup {α : Type} : ∀ {l : List (Nat × α)} {k : Nat} {v : α},
    (k, v) ∈ l → (l.map (·.1)).Nodup → l.lookup k = some v
  | [], _, _, h, _ => by simp at h
  | (k', v') :: l, k, v, h, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [List.lookup]
    · have hk : k ≠ k' := fun hk => hn.1 (hk ▸ List.mem_map_of_mem (f := (·.1)) h)
      have h' : (k == k') = false := by simpa using hk
      simp only [List.lookup, h']
      exact lookup_of_mem_nodup h hn.2

theorem lookup_exists {α : Type} : ∀ {l : List (Nat × α)} {k : Nat} {v : α},
    (k, v) ∈ l → ∃ v', l.lookup k = some v'
  | [], _, _, h => by simp at h
  | (k', v') :: l, k, v, h => by
    by_cases hk : k = k'
    · subst hk; exact ⟨v', by simp [List.lookup]⟩
    · have h' : (k == k') = false := by simpa using hk
      rcases List.mem_cons.mp h with h | h
      · exact absurd (Prod.mk.inj h).1 hk
      · simp only [List.lookup, h']
        exact lookup_exists h

/-- The declaration table finds the type a value is declared at (declarations are unique). -/
theorem lookup_decl {f : HFunc} (hU : DeclUnique f) {v : Nat} {t : Ty} (h : f.Decl v t) :
    f.decls.lookup v = some t := by
  obtain ⟨t', ht'⟩ := lookup_exists (show (v, t) ∈ f.decls from h)
  rw [ht', hU v t' t (decl_of_lookup ht') h]

theorem decls_ids {f : HFunc} {x : Nat} (h : x ∈ f.decls.map (·.1)) : x ∈ f.ids := by
  simp only [HFunc.decls, H.Parse.declTypes, HFunc.ids, List.map_append, List.mem_append,
    List.mem_map, List.mem_flatMap] at h ⊢
  rcases h with ⟨p, hp, rfl⟩ | ⟨d, ⟨b, hb, hd⟩, rfl⟩
  · exact Or.inl ⟨p, hp, rfl⟩
  · refine Or.inr ⟨b, hb, ?_⟩
    rcases hd with ⟨φ, hφ, rfl⟩ | ⟨s, hs, hds⟩
    · exact Or.inl (Or.inl ⟨φ, hφ, List.mem_cons_self ..⟩)
    · exact Or.inl (Or.inr ⟨s, hs, Or.inl ⟨d, hds, rfl⟩⟩)

theorem ids_param {f : HFunc} {p : Nat × Ty} (hp : p ∈ f.params) : p.1 ∈ f.ids := by
  simp only [HFunc.ids, List.mem_append, List.mem_map]
  exact Or.inl ⟨p, hp, rfl⟩

theorem ids_phi {f : HFunc} {b : HBlock} (hb : b ∈ f.blocks) {φ : Phi} (hφ : φ ∈ b.phis) :
    φ.dst ∈ f.ids := by
  simp only [HFunc.ids, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨b, hb, Or.inl (Or.inl ⟨φ, hφ, List.mem_cons_self ..⟩)⟩

theorem ids_dst {f : HFunc} {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body)
    {d : Nat × Ty} (hd : d ∈ s.dsts) : d.1 ∈ f.ids := by
  simp only [HFunc.ids, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨b, hb, Or.inl (Or.inr ⟨s, hs, Or.inl ⟨d, hd, rfl⟩⟩)⟩

/-- One pair of blocks, the output's against the input's: the same id, and the body, phis and
    terminator accepted. -/
def BlockPair (structs : List (String × List Ty)) (M : HModule) (D : List (Nat × Ty)) (f : HFunc)
    (ρ : Nat → Nat) (R : List (Nat × Nat)) (T : List Nat) (b' b : HBlock) : Prop :=
  b'.id = b.id ∧
  (∃ r, bodyOk structs M D ρ [] b.body b'.body = .ok r ∧ (∀ p ∈ r.ren, p ∈ R) ∧
    (∀ t ∈ r.tmp, t ∈ T) ∧ r.tmp.Nodup) ∧
  phisWhy structs D ρ b.phis b'.phis = none ∧ termWhy structs D f ρ b.term b'.term = none

theorem blocksOk_forall₂ {structs : List (String × List Ty)} {M : HModule} {D : List (Nat × Ty)}
    {f : HFunc} {ρ : Nat → Nat} :
    ∀ (bs bs' : List HBlock) (r : Found), blocksOk structs M D f ρ bs bs' = .ok r → r.tmp.Nodup →
      List.Forall₂ (BlockPair structs M D f ρ r.ren r.tmp) bs' bs
  | [], [], r, h, _ => by
    simp only [blocksOk, Except.ok.injEq] at h
    subst h
    exact .nil
  | [], _ :: _, r, h, _ => by simp [blocksOk] at h
  | _ :: _, [], r, h, _ => by simp [blocksOk] at h
  | b :: bs, b' :: bs', r, h, hn => by
    unfold blocksOk at h
    split_ifs at h with hid
    split at h
    · simp at h
    · next rb hb =>
      split at h
      · simp at h
      · next hph =>
        split at h
        · simp at h
        · next htm =>
          split at h
          · simp at h
          · next r' hr' =>
            simp only [Except.ok.injEq] at h
            subst h
            refine .cons ⟨not_not.mp hid, ⟨rb, hb, fun p hp => ?_, fun t ht => ?_, (List.nodup_append.mp hn).1⟩, hph, htm⟩ ?_
            · exact List.mem_append_left _ hp
            · exact List.mem_append_left _ ht
            · exact (blocksOk_forall₂ bs bs' r' hr' (List.nodup_append.mp hn).2.1).imp fun a b hab =>
                ⟨hab.1, by
                  obtain ⟨rr, hrr, h1, h2, h3⟩ := hab.2.1
                  exact ⟨rr, hrr, fun p hp => List.mem_append_right _ (h1 p hp),
                    fun t ht => List.mem_append_right _ (h2 t ht), h3⟩, hab.2.2⟩

/-- What an accepted function says. -/
structure LegSpec (M : HModule) (f f' : HFunc) (m : List (Nat × Nat)) (T : List Nat) : Prop where
  pre : hPre f = true
  params : f'.params = f.params.map fun p => (p.1, legalTy p.2)
  pval : ∀ p ∈ f.params, Ty.value p.2 = true
  rval : ∀ r ∈ f.rets, Ty.value r = true
  blocks : List.Forall₂ (BlockPair M.structs M f.decls f (renId m) m T) f'.blocks f.blocks
  ren : RenOk f.decls m T
  fix : ∀ x ∈ f'.ids, x ∉ m.map (·.1)

theorem spec_of_whyWith {M : HModule} {f f' : HFunc} {m : List (Nat × Nat)}
    (h : whyWith M f f' m = none) : ∃ T, LegSpec M f f' m T := by
  unfold whyWith at h
  split_ifs at h with hp
  have hP : hPre f = true := by simpa using hp
  have h : whyRest M f f' m = none := by
    rw [← whyRestM_eq]
    cases hty : typesWhy M.structs f <;> simp_all
  unfold whyRest at h
  split_ifs at h with h1 h2 h3 h4 h5
  dsimp only at h
  split at h
  · simp at h
  · next r hr =>
    split_ifs at h with h6 h7 h8 h9 h10
    have hren : r.ren = m := not_not.mp h6
    have hd1 : (m.map (·.1)).Nodup := by
      have := Steps.distinct_nodup (show Steps.distinct (r.ren.map (·.1)) = true by simpa using h7)
      rwa [hren] at this
    have hd2 : (m.map (·.2) ++ r.tmp).Nodup := by
      have := Steps.distinct_nodup
        (show Steps.distinct (r.ren.map (·.2) ++ r.tmp) = true by simpa using h8)
      rwa [hren] at this
    have hnew : ∀ x ∈ m.map (·.2) ++ r.tmp, x ∉ f.ids := by
      have h9' : (r.ren.map (·.2) ++ r.tmp).all (fun x => ((idSet f).find? x).isNone) = true := by
        simpa using h9
      rw [hren] at h9'
      intro x hx
      exact idSet_isNone.mp (List.all_eq_true.mp h9' x hx)
    have hrepl : ∀ p ∈ m, p.1 ∉ f'.ids := by
      have h10' : r.ren.all (fun p => ((idSet f').find? p.1).isNone) = true := by simpa using h10
      rw [hren] at h10'
      intro p hp
      exact idSet_isNone.mp (List.all_eq_true.mp h10' p hp)
    have hrenId : ∀ p ∈ m, renId m p.1 = p.2 := fun p hp => by
      simp [renId, lookup_of_mem_nodup (show (p.1, p.2) ∈ m from hp) hd1]
    refine ⟨r.tmp, ⟨hP, not_not.mp h2, ?_, ?_, ?_, ⟨?_, hrenId, ?_⟩, ?_⟩⟩
    · simpa using h4
    · simpa using h5
    · have hf₂ := blocksOk_forall₂ _ _ r hr (List.nodup_append.mp hd2).2.1
      rw [hren] at hf₂
      exact hf₂
    · intro x hx y hy hxy
      by_cases hxk : x ∈ m.map (·.1) <;> by_cases hyk : y ∈ m.map (·.1)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hxk
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hyk
        rw [hrenId p hp, hrenId q hq] at hxy
        have : p = q := List.inj_on_of_nodup_map (List.nodup_append.mp hd2).1 hp hq hxy
        rw [this]
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hxk
        rw [hrenId p hp, renId_fix hyk] at hxy
        exact absurd (decls_ids hy) (hxy ▸ hnew p.2 (List.mem_append_left _ (List.mem_map_of_mem hp)))
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hyk
        rw [hrenId q hq, renId_fix hxk] at hxy
        exact absurd (decls_ids hx) (hxy ▸ hnew q.2 (List.mem_append_left _ (List.mem_map_of_mem hq)))
      · rwa [renId_fix hxk, renId_fix hyk] at hxy
    · intro t ht x hx
      by_cases hxk : x ∈ m.map (·.1)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hxk
        rw [hrenId p hp]
        exact (List.nodup_append.mp hd2).2.2 p.2 (List.mem_map_of_mem hp) t ht
      · rw [renId_fix hxk]
        intro hxt
        exact hnew t (List.mem_append_right _ ht) (hxt ▸ decls_ids hx)
    · intro x hx hk
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
      exact hrepl p hp hx

/-- The struct types a function declares and names are touched (`secWhy` checks it). -/
def FnTyIn (T' T : List (String × List Ty)) (f : HFunc) : Prop :=
  (∀ p ∈ f.decls, tyIn T' T sizeFuel p.2 = true) ∧
    ∀ b ∈ f.blocks, ∀ s ∈ b.body, (∀ t ∈ s.inst.namedTys, tyIn T' T sizeFuel t = true) ∧
      ∀ ty bb idxs, s.inst = .gep ty bb idxs → gepIn T' T ty idxs = true

theorem fnTyIn_of_check {T' T : List (String × List Ty)} {f : HFunc}
    (h : (fnTypes f).all (tyIn T' T sizeFuel) = true) (hg : gepsIn T' T f = true) :
    FnTyIn T' T f := by
  refine ⟨fun p hp => ?_, fun b hb s hs => ⟨fun t ht => ?_, fun ty bb idxs hi => ?_⟩⟩
  · exact List.all_eq_true.mp h p.2 (List.mem_append_left _ (List.mem_map_of_mem hp))
  · exact List.all_eq_true.mp h t (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨s, hs, ht⟩⟩))
  · have := List.all_eq_true.mp (List.all_eq_true.mp hg b hb) s hs
    rw [hi] at this
    exact this

end Fe.Sonatina.Stage3.Place.EvmLeg
