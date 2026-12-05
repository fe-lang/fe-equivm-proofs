import Fe.Sonatina.Stage3.Steps.ConstDataCall

/-!
# What the walk keeps true (`s3/constdata`, stage 3)

`St.Ext`: the tables of a later state extend an earlier one's.  `Good fx st`: `Final fx st` and the forms' keys are owned.
Every step of the walk keeps it: `Final.owned_ext`, `Final.addSub`, `Final.addOrg`, `Final.addAgg`.  The state lemmas
`skipFresh_state`, `matchAgg_state` say what the walk's steps do to the tables without any run.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## Lookups and lists -/

theorem lookup_cons_self {α β : Type} [BEq α] [LawfulBEq α] (k : α) (v : β) (l : List (α × β)) :
    ((k, v) :: l).lookup k = some v := by simp [List.lookup]

theorem lookup_cons_ne {α β : Type} [BEq α] [LawfulBEq α] {k x : α} (h : x ≠ k) (v : β) (l : List (α × β)) :
    ((k, v) :: l).lookup x = l.lookup x := by
  have : (x == k) = false := by simp [h]
  simp [List.lookup, this]

/-! ## Tables grow -/

/-- The tables of `st'` extend those of `st`, and a key `st'` has in `sub` (or `agg`) that `st` does not was new to `st` (in no table). -/
structure St.Ext (st st' : St) : Prop where
  org : ∀ k o, st.org.lookup k = some o → st'.org.lookup k = some o
  sub : ∀ k op, st.sub.lookup k = some op → st'.sub.lookup k = some op
  agg : ∀ k a, st.agg.lookup k = some a → st'.agg.lookup k = some a
  owned : ∀ q ∈ st.owned, q ∈ st'.owned
  subNew : ∀ k op, st'.sub.lookup k = some op → st.sub.lookup k = some op ∨ st.newKey k = true
  aggNew : ∀ k a, st'.agg.lookup k = some a → st.agg.lookup k = some a ∨ st.newKey k = true

theorem St.Ext.newKey {st st' : St} (h : st.Ext st') {k : Nat} (hk : st'.newKey k = true) : st.newKey k = true := by
  rw [St.newKey_iff] at hk ⊢
  refine ⟨?_, ?_, ?_⟩
  · cases ho : st.org.lookup k with
    | none => rfl
    | some o => rw [h.org k o ho] at hk; cases hk.1
  · cases ho : st.sub.lookup k with
    | none => rfl
    | some o => rw [h.sub k o ho] at hk; cases hk.2.1
  · cases ho : st.agg.lookup k with
    | none => rfl
    | some o => rw [h.agg k o ho] at hk; cases hk.2.2

theorem St.Ext.refl (st : St) : st.Ext st :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ h => .inl h, fun _ _ h => .inl h⟩

theorem St.Ext.trans {st₁ st₂ st₃ : St} (h : st₁.Ext st₂) (h' : st₂.Ext st₃) : st₁.Ext st₃ :=
  ⟨fun k o ho => h'.org k o (h.org k o ho), fun k o ho => h'.sub k o (h.sub k o ho),
    fun k o ho => h'.agg k o (h.agg k o ho), fun q hq => h'.owned q (h.owned q hq),
    fun k op hk => (h'.subNew k op hk).elim (fun h2 => (h.subNew k op h2)) (fun h2 => .inr (h.newKey h2)),
    fun k a hk => (h'.aggNew k a hk).elim (fun h2 => (h.aggNew k a h2)) (fun h2 => .inr (h.newKey h2))⟩

theorem St.Ext.of_eq {st st' : St} (horg : st'.org = st.org) (hsub : st'.sub = st.sub) (hagg : st'.agg = st.agg)
    (howned : ∀ q ∈ st.owned, q ∈ st'.owned) : st.Ext st' :=
  ⟨fun k o h => by rw [horg]; exact h, fun k o h => by rw [hsub]; exact h, fun k o h => by rw [hagg]; exact h, howned,
    fun k op h => .inl (by rwa [hsub] at h), fun k a h => .inl (by rwa [hagg] at h)⟩

/-- The walk takes a new key `d` into `sub`. -/
theorem St.Ext.addSub {st st' : St} {d : Nat} {r : Operand} (hnk : st.newKey d = true) (horg : st'.org = st.org)
    (hsub : st'.sub = (d, r) :: st.sub) (hagg : st'.agg = st.agg) (howned : ∀ q ∈ st.owned, q ∈ st'.owned) : st.Ext st' := by
  have hd : st.sub.lookup d = none := (St.newKey_iff.mp hnk).2.1
  refine ⟨fun k o h => by rw [horg]; exact h, fun k o h => ?_, fun k o h => by rw [hagg]; exact h, howned, fun k op h => ?_,
    fun k a h => .inl (by rwa [hagg] at h)⟩
  · rw [hsub]
    by_cases hkd : k = d
    · subst hkd; rw [hd] at h; cases h
    · rw [lookup_cons_ne hkd]; exact h
  · rw [hsub] at h
    by_cases hkd : k = d
    · subst hkd; exact .inr hnk
    · rw [lookup_cons_ne hkd] at h; exact .inl h

/-- The walk takes a new key `d` into `agg`. -/
theorem St.Ext.addAgg {st st' : St} {d : Nat} {a : Ty × COrigin} (hnk : st.newKey d = true) (horg : st'.org = st.org)
    (hsub : st'.sub = st.sub) (hagg : st'.agg = (d, a) :: st.agg) (howned : ∀ q ∈ st.owned, q ∈ st'.owned) : st.Ext st' := by
  have hd : st.agg.lookup d = none := (St.newKey_iff.mp hnk).2.2
  refine ⟨fun k o h => by rw [horg]; exact h, fun k o h => by rw [hsub]; exact h, fun k o h => ?_, howned,
    fun k op h => .inl (by rwa [hsub] at h), fun k b h => ?_⟩
  · rw [hagg]
    by_cases hkd : k = d
    · subst hkd; rw [hd] at h; cases h
    · rw [lookup_cons_ne hkd]; exact h
  · rw [hagg] at h
    by_cases hkd : k = d
    · subst hkd; exact .inr hnk
    · rw [lookup_cons_ne hkd] at h; exact .inl h

/-- The walk takes a new key `d` into `sub` and `agg` together (a rebuilt aggregate). -/
theorem St.Ext.addBoth {st st' : St} {d : Nat} {r : Operand} {a : Ty × COrigin} (hnk : st.newKey d = true) (horg : st'.org = st.org)
    (hsub : st'.sub = (d, r) :: st.sub) (hagg : st'.agg = (d, a) :: st.agg) (howned : ∀ q ∈ st.owned, q ∈ st'.owned) : st.Ext st' := by
  have hd := St.newKey_iff.mp hnk
  refine ⟨fun k o h => by rw [horg]; exact h, fun k o h => ?_, fun k o h => ?_, howned, fun k op h => ?_, fun k b h => ?_⟩
  · rw [hsub]
    by_cases hkd : k = d
    · subst hkd; rw [hd.2.1] at h; cases h
    · rw [lookup_cons_ne hkd]; exact h
  · rw [hagg]
    by_cases hkd : k = d
    · subst hkd; rw [hd.2.2] at h; cases h
    · rw [lookup_cons_ne hkd]; exact h
  · rw [hsub] at h
    by_cases hkd : k = d
    · subst hkd; exact .inr hnk
    · rw [lookup_cons_ne hkd] at h; exact .inl h
  · rw [hagg] at h
    by_cases hkd : k = d
    · subst hkd; exact .inr hnk
    · rw [lookup_cons_ne hkd] at h; exact .inl h

/-- What the walk keeps true at every stage: the final state's facts, and the forms' keys are owned. -/
structure Good (fx : Fx) (st : St) : Prop where
  final : Final fx st
  linOwned : ∀ k, (st.lin.lookup k).isSome = true → k ∈ st.ids
  linND : (st.lin.map (·.1)).Nodup
  fzFresh : ∀ q ∈ st.fz, fx.fresh q = false

theorem Good.walkOk {fx : Fx} {S st : St} (hS : Final fx S) (hD : FinalDyn fx S) (hext : st.Ext S) (hg : Good fx st) :
    WalkOk fx S st where
  final := hS
  dyn := hD
  fzFresh := hg.fzFresh
  orgExt := hext.org
  subExt := hext.sub
  aggExt := hext.agg
  subNew := hext.subNew
  aggNew := hext.aggNew
  linOwned := hg.linOwned
  paramsOrg := hg.final.paramsOrg
  ownedExt := hext.owned

/-! ## `Final` after a step -/

theorem Final.owned_ext {fx : Fx} {st st' : St} (h : Final fx st) (horg : st'.org = st.org) (hsub : st'.sub = st.sub)
    (hagg : st'.agg = st.agg) {xs : List Nat} {tag : Nat → Nat} (hown : st'.owned = xs.map (fun x => (x, tag x)) ++ st.owned)
    (hfr : ∀ x ∈ xs, fx.fresh x = true) (hnew : ∀ x ∈ xs, x ∉ st.ids) (hnd : xs.Nodup) : Final fx st' where
  ownedFresh x hx := by
    have hids : st'.ids = xs ++ st.ids := by simp [St.ids, hown, List.map_map, Function.comp_def]
    have : x ∈ xs ++ st.ids := by rw [← hids]; exact hx
    rcases List.mem_append.mp this with h1 | h1
    · exact hfr x h1
    · exact h.ownedFresh x h1
  keysFresh x hx := h.keysFresh x (by simpa [St.erased, horg, hsub, hagg] using hx)
  paramsOrg p hp := by rw [horg]; exact h.paramsOrg p hp
  paramsStatic p hp o ho := h.paramsStatic p hp o (by rwa [horg] at ho)
  expWithin x o l ho hl := h.expWithin x o l (by rwa [horg] at ho) hl
  aggWithin x ty o l ho hl := h.aggWithin x ty o l (by rwa [hagg] at ho) hl
  dynOk x o ho := h.dynOk x o (by rwa [horg] at ho)
  aggDynOk x ty o ho := h.aggDynOk x ty o (by rwa [hagg] at ho)
  expOf x o ho := h.expOf x o (by rwa [horg] at ho)
  aggExpOf x ty o ho := h.aggExpOf x ty o (by rwa [hagg] at ho)
  disjOrg x hx := by
    rw [horg] at hx
    simpa [hsub, hagg] using h.disjOrg x hx
  subTagged k y hk := by
    rw [hsub] at hk
    rw [hown]
    exact List.mem_append_right _ (h.subTagged k y hk)
  ownedND := by
    have : st'.owned.map (·.1) = xs ++ st.owned.map (·.1) := by
      simp [hown, List.map_map, Function.comp_def]
    rw [this, List.nodup_append]
    exact ⟨hnd, h.ownedND, fun x hx y hy hxy => hnew x hx (hxy ▸ hy)⟩
  paramsFresh := h.paramsFresh
  orgData x o ho := h.orgData x o (by rwa [horg] at ho)
  aggData x ty o ho := h.aggData x ty o (by rwa [hagg] at ho)
  subVar k op hk := h.subVar k op (by rwa [hsub] at hk)
  rootOk x o ho := h.rootOk x o (by rwa [horg] at ho)
  keysStmt x hx hnp := h.keysStmt x (by simpa [St.erased, horg, hsub, hagg] using hx) hnp

theorem Final.addSub {fx : Fx} {st : St} (h : Final fx st) {d : Nat} {op : Operand} (hnk : st.newKey d = true)
    (hfd : DstOk fx d) (hop : ∀ y, op = .var y → (y, d) ∈ st.owned) (hvar : ∃ y, op = .var y) :
    Final fx { st with sub := (d, op) :: st.sub } := by
  simp only [St.newKey, Bool.and_eq_true, Option.isNone_iff_eq_none] at hnk
  obtain ⟨⟨hno, hns⟩, hna⟩ := hnk
  refine
    { ownedFresh := h.ownedFresh
      keysFresh := fun x hx => ?_
      paramsOrg := h.paramsOrg
      paramsStatic := h.paramsStatic
      expWithin := h.expWithin
      aggWithin := h.aggWithin
      dynOk := h.dynOk
      aggDynOk := h.aggDynOk
      expOf := h.expOf
      aggExpOf := h.aggExpOf
      disjOrg := fun x hx => ?_
      subTagged := fun k y hk => ?_
      ownedND := h.ownedND
      paramsFresh := h.paramsFresh
      orgData := h.orgData
      aggData := h.aggData
      rootOk := h.rootOk
      keysStmt := fun x hx hnp => ?_
      subVar := fun k op' hk => ?_ }
  · by_cases hxd : x = d
    · subst hxd; exact hfd.1
    · apply h.keysFresh x
      simpa [St.erased, lookup_cons_ne hxd] using hx
  · have hxd : x ≠ d := fun hxd => by subst hxd; simp [hno] at hx
    simpa [lookup_cons_ne hxd] using h.disjOrg x hx
  · by_cases hkd : k = d
    · subst hkd
      rw [lookup_cons_self] at hk
      cases hk
      exact hop y rfl
    · rw [lookup_cons_ne hkd] at hk
      exact h.subTagged k y hk
  · by_cases hxd : x = d
    · subst hxd; exact hfd.2
    · exact h.keysStmt x (by simpa [St.erased, lookup_cons_ne hxd] using hx) hnp
  · by_cases hkd : k = d
    · subst hkd
      rw [lookup_cons_self] at hk
      cases hk
      exact hvar
    · rw [lookup_cons_ne hkd] at hk
      exact h.subVar k op' hk

theorem Final.addOrg {fx : Fx} {st : St} (h : Final fx st) {d : Nat} {o : COrigin} {L : List Nat} (hnk : st.newKey d = true)
    (hfd : DstOk fx d) (hwithin : ∀ l, o.exp = .ok l → ∀ t ∈ l.terms, t.1 ∈ fx.refParams ∨ ∃ w, (t.1, w) ∈ o.dyn)
    (hdynf : ∀ y ∈ o.dyn, fx.fresh y.1 = false)
    (hex : ∃ st₀, o.exp = expLin fx.cx st₀ o.root o.off o.dyn) (hroot : ∀ p, o.root = .param p → p ∈ fx.refParams)
    (hdata : Ty.constData fx.cx.structs sizeFuel o.ty = true) :
    Final fx { st with org := (d, o) :: st.org, loc := L } := by
  simp only [St.newKey, Bool.and_eq_true, Option.isNone_iff_eq_none] at hnk
  obtain ⟨⟨hno, hns⟩, hna⟩ := hnk
  refine
    { ownedFresh := h.ownedFresh
      keysFresh := fun x hx => ?_
      paramsOrg := fun p hp => ?_
      paramsStatic := fun p hp o' ho => ?_
      expWithin := fun x o' l ho hl => ?_
      aggWithin := h.aggWithin
      dynOk := fun x o' ho => ?_
      aggDynOk := h.aggDynOk
      expOf := fun x o' ho => ?_
      aggExpOf := h.aggExpOf
      disjOrg := fun x hx => ?_
      subTagged := h.subTagged
      ownedND := h.ownedND
      paramsFresh := h.paramsFresh
      orgData := fun x o' ho => ?_
      aggData := h.aggData
      rootOk := fun x o' ho p hp => ?_
      keysStmt := fun x hx hnp => ?_
      subVar := h.subVar }
  · by_cases hxd : x = d
    · subst hxd; exact hfd.1
    · apply h.keysFresh x
      simpa [St.erased, lookup_cons_ne hxd] using hx
  · by_cases hpd : p = d
    · subst hpd; simp
    · simpa [lookup_cons_ne hpd] using h.paramsOrg p hp
  · have hpd : p ≠ d := fun hpd => by
      have := h.paramsOrg p hp
      subst hpd
      simp [hno] at this
    rw [lookup_cons_ne hpd] at ho
    exact h.paramsStatic p hp o' ho
  · by_cases hxd : x = d
    · subst hxd
      rw [lookup_cons_self] at ho
      cases ho
      exact hwithin l hl
    · rw [lookup_cons_ne hxd] at ho
      exact h.expWithin x o' l ho hl
  · by_cases hxd : x = d
    · subst hxd
      rw [lookup_cons_self] at ho
      cases ho
      exact hdynf
    · rw [lookup_cons_ne hxd] at ho
      exact h.dynOk x o' ho
  · by_cases hxd : x = d
    · subst hxd
      rw [lookup_cons_self] at ho
      cases ho
      exact hex
    · rw [lookup_cons_ne hxd] at ho
      exact h.expOf x o' ho
  · by_cases hxd : x = d
    · subst hxd; exact ⟨by simp [hns], by simp [hna]⟩
    · rw [lookup_cons_ne hxd] at hx
      exact h.disjOrg x hx
  · by_cases hxd : x = d
    · subst hxd
      rw [lookup_cons_self] at ho
      cases ho
      exact hdata
    · rw [lookup_cons_ne hxd] at ho
      exact h.orgData x o' ho
  · by_cases hxd : x = d
    · subst hxd
      rw [lookup_cons_self] at ho
      cases ho
      exact hroot p hp
    · rw [lookup_cons_ne hxd] at ho
      exact h.rootOk x o' ho p hp
  · by_cases hxd : x = d
    · subst hxd; exact hfd.2
    · exact h.keysStmt x (by simpa [St.erased, lookup_cons_ne hxd] using hx) hnp

theorem Final.addAgg {fx : Fx} {st : St} (h : Final fx st) {d : Nat} {ty : Ty} {o : COrigin} {L : List Nat}
    (hno : st.org.lookup d = none) (hfd : DstOk fx d)
    (hwithin : ∀ l, o.exp = .ok l → ∀ t ∈ l.terms, t.1 ∈ fx.refParams ∨ ∃ w, (t.1, w) ∈ o.dyn)
    (hdynf : ∀ y ∈ o.dyn, fx.fresh y.1 = false)
    (hex : ∃ st₀, o.exp = expLin fx.cx st₀ o.root o.off o.dyn) (hdata : Ty.constData fx.cx.structs sizeFuel ty = true) :
    Final fx { st with agg := (d, (ty, o)) :: st.agg, loc := L } := by
  refine
    { ownedFresh := h.ownedFresh
      keysFresh := fun x hx => ?_
      paramsOrg := h.paramsOrg
      paramsStatic := h.paramsStatic
      expWithin := h.expWithin
      aggWithin := fun x ty' o' l ho hl => ?_
      dynOk := h.dynOk
      aggDynOk := fun x ty' o' ho => ?_
      expOf := h.expOf
      aggExpOf := fun x ty' o' ho => ?_
      disjOrg := fun x hx => ?_
      subTagged := h.subTagged
      ownedND := h.ownedND
      paramsFresh := h.paramsFresh
      orgData := h.orgData
      aggData := fun x ty' o' ho => ?_
      rootOk := h.rootOk
      keysStmt := fun x hx hnp => ?_
      subVar := h.subVar }
  · by_cases hxd : x = d
    · subst hxd; exact hfd.1
    · apply h.keysFresh x
      simpa [St.erased, lookup_cons_ne hxd] using hx
  · by_cases hxd : x = d
    · subst hxd
      rw [lookup_cons_self] at ho
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨-, rfl⟩ := ho
      exact hwithin l hl
    · rw [lookup_cons_ne hxd] at ho
      exact h.aggWithin x ty' o' l ho hl
  · by_cases hxd : x = d
    · subst hxd
      rw [lookup_cons_self] at ho
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨-, rfl⟩ := ho
      exact hdynf
    · rw [lookup_cons_ne hxd] at ho
      exact h.aggDynOk x ty' o' ho
  · by_cases hxd : x = d
    · subst hxd
      rw [lookup_cons_self] at ho
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨-, rfl⟩ := ho
      exact hex
    · rw [lookup_cons_ne hxd] at ho
      exact h.aggExpOf x ty' o' ho
  · have hxd : x ≠ d := fun hxd => by subst hxd; simp [hno] at hx
    simpa [lookup_cons_ne hxd] using h.disjOrg x hx
  · by_cases hxd : x = d
    · subst hxd; exact hfd.2
    · exact h.keysStmt x (by simpa [St.erased, lookup_cons_ne hxd] using hx) hnp
  · by_cases hxd : x = d
    · subst hxd
      rw [lookup_cons_self] at ho
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, -⟩ := ho
      exact hdata
    · rw [lookup_cons_ne hxd] at ho
      exact h.aggData x ty' o' ho


/-! ## What the steps do to the tables -/

theorem skipFresh_state {fx : Fx} : ∀ (bo : List HStmt) (st : St),
    ∃ (L : List (Nat × Lin)) (new : List Nat),
      (skipFresh fx st bo).1 = { st with lin := L, owned := new.map (fun d => (d, d)) ++ st.owned } ∧
      (∀ d ∈ new, fx.fresh d = true ∧ d ∉ st.ids) ∧ new.Nodup ∧
      (∀ k, (L.lookup k).isSome = true → (st.lin.lookup k).isSome = true ∨ k ∈ new) ∧ st.lin <:+ L ∧
      ((st.lin.map (·.1)).Nodup → (∀ k, (st.lin.lookup k).isSome = true → k ∈ st.ids) → (L.map (·.1)).Nodup)
  | [], st => ⟨st.lin, [], rfl, fun _ h => by simp at h, List.nodup_nil, fun _ hk => .inl hk, List.suffix_refl _, fun h _ => h⟩
  | s :: rest, st => by
    unfold skipFresh
    cases hs : addrStmt fx.cx.blobs fx.refParams st.lin s with
    | none => exact ⟨st.lin, [], rfl, fun _ h => by simp at h, List.nodup_nil, fun _ hk => .inl hk, List.suffix_refl _, fun h _ => h⟩
    | some dl =>
      obtain ⟨d, l⟩ := dl
      by_cases hc : (l.stable st.fz && fx.fresh d && !(st.isOwned d) && noClobber d l rest) = true
      · simp only [hc, ite_true]
        have hfd : fx.fresh d = true := by
          simp only [Bool.and_eq_true] at hc
          exact hc.1.1.2
        have hno : d ∉ st.ids := by
          have : st.isOwned d = false := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            exact hc.1.2
          simpa [St.isOwned, List.contains_iff_mem] using this
        obtain ⟨L, new, hL, hnew, hnd, hlk, hsuf, hND⟩ := skipFresh_state (fx := fx) rest
          { st with lin := (d, l) :: st.lin, owned := (d, d) :: st.owned }
        refine ⟨L, new ++ [d], ?_, ?_, ?_, ?_, (List.suffix_cons _ _).trans hsuf, fun hnd0 hlo0 => hND ?_ ?_⟩
        · simpa using hL
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · obtain ⟨h1, h2⟩ := hnew x hx
            exact ⟨h1, fun hm => h2 (by simp only [St.ids, List.map_cons, List.mem_cons]; exact Or.inr hm)⟩
          · exact ⟨hfd, hno⟩
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton d, fun x hx y hy hxy => ?_⟩
          simp only [List.mem_singleton] at hy
          subst hy
          subst hxy
          exact (hnew x hx).2 (by simp [St.ids])
        · intro k hk
          rcases hlk k hk with hk' | hk'
          · by_cases hkd : k = d
            · exact .inr (by simp [hkd])
            · have hkd' : (k == d) = false := by simp [hkd]
              exact .inl (by simpa only [List.lookup, hkd'] using hk')
          · exact .inr (by simp [hk'])
        · simp only [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => hno (hlo0 d (lookup_isSome_of_key hm)), hnd0⟩
        · intro k hk
          by_cases hkd : k = d
          · subst hkd
            simp [St.ids]
          · have hkd' : (k == d) = false := by simp [hkd]
            have hk' : (st.lin.lookup k).isSome = true := by simpa only [List.lookup, hkd'] using hk
            simp only [St.ids, List.map_cons, List.mem_cons]
            exact Or.inr (hlo0 k hk')
      · simp only [hc, ite_false]
        exact ⟨st.lin, [], rfl, fun _ h => by simp at h, List.nodup_nil, fun _ hk => .inl hk, List.suffix_refl _, fun h _ => h⟩

theorem matchMake_state {fx : Fx} {key : Nat} {ty : Ty} {args : List AggArg} {st st' : St} {bo bo' : List HStmt} {r : Operand}
    (hm : matchMake fx key ty args st bo = .ok (r, st', bo')) :
    ∃ d, r = .var d ∧ st' = { st with owned := [d].map (·, key) ++ st.owned } ∧ fx.fresh d = true ∧ d ∉ st.ids := by
  unfold matchMake at hm
  split at hm
  · next d ty' ty'' args' rest =>
    split at hm
    · next hc =>
      split at hm
      · next st1 hcl =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hty', hty''⟩, hargs'⟩, hfresh⟩ := hc
        obtain ⟨hst1, -, hnew⟩ := St.claim_eq hcl
        subst hst1
        exact ⟨d, rfl, rfl, hfresh, hnew d (by simp)⟩
      · cases hm
    · cases hm
  · cases hm

/-- What a part of the walk that only claims ids does to the state. -/
def ClaimsOnly (fx : Fx) (key : Nat) (st st' : St) : Prop :=
  ∃ O : List Nat, st' = { st with owned := O.map (·, key) ++ st.owned } ∧ (∀ x ∈ O, fx.fresh x = true ∧ x ∉ st.ids) ∧ O.Nodup

theorem ClaimsOnly.refl (fx : Fx) (key : Nat) (st : St) : ClaimsOnly fx key st st :=
  ⟨[], rfl, fun _ h => by simp at h, List.nodup_nil⟩

theorem ClaimsOnly.trans {fx : Fx} {key : Nat} {st₁ st₂ st₃ : St} (h₁ : ClaimsOnly fx key st₁ st₂)
    (h₂ : ClaimsOnly fx key st₂ st₃) : ClaimsOnly fx key st₁ st₃ := by
  obtain ⟨O₁, rfl, hf₁, hn₁⟩ := h₁
  obtain ⟨O₂, rfl, hf₂, hn₂⟩ := h₂
  refine ⟨O₂ ++ O₁, by simp [List.map_append, List.append_assoc], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h1, h2⟩ := hf₂ x hx
      exact ⟨h1, fun hm => h2 (by simp only [St.ids, List.map_append] at hm ⊢; exact List.mem_append_right _ hm)⟩
    · exact hf₁ x hx
  · rw [List.nodup_append]
    refine ⟨hn₂, hn₁, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact (hf₂ x hx).2 (by simp [St.ids, hy])


theorem matchKids_state {fx : Fx} {key : Nat}
    (m : Ty → GInit → St → List HStmt → Except String (Operand × St × List HStmt))
    (hm : ∀ t g st bo r st' bo', m t g st bo = .ok (r, st', bo') → ClaimsOnly fx key st st') :
    ∀ (kids : List (Ty × GInit)) (args : List AggArg) (st : St) (bo : List HStmt) (args' : List AggArg) (st' : St)
      (bo' : List HStmt), matchKids m kids args st bo = .ok (args', st', bo') → ClaimsOnly fx key st st'
  | [], args, st, bo, args', st', bo', hk => by
    simp only [matchKids, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hk
    obtain ⟨-, rfl, -⟩ := hk
    exact ClaimsOnly.refl fx key st
  | (t, g) :: kids, args, st, bo, args', st', bo', hk => by
    unfold matchKids at hk
    cases hm1 : m t g st bo with
    | error err => rw [hm1] at hk; cases hk
    | ok res =>
      obtain ⟨r, st1, bo1⟩ := res
      rw [hm1] at hk
      exact (hm t g st bo r st1 bo1 hm1).trans
        (matchKids_state m hm kids (args ++ [AggArg.op r]) st1 bo1 args' st' bo' hk)

theorem matchAgg_state {fx : Fx} {key : Nat} : ∀ (f : Nat) (ty : Ty) (init : GInit) (st : St) (bo : List HStmt) (r : Operand)
    (st' : St) (bo' : List HStmt), matchAgg fx key f ty init st bo = .ok (r, st', bo') →
    ∃ O : List Nat, st' = { st with owned := O.map (·, key) ++ st.owned } ∧ (∀ x ∈ O, fx.fresh x = true ∧ x ∉ st.ids) ∧
      O.Nodup ∧ ∀ x, r = .var x → x ∈ O
  | f, ty, init, st, bo, r, st', bo', hm => by
    have mk : ∀ (args : List AggArg) (st1 : St) (bo1 : List HStmt) (tyM : Ty), ClaimsOnly fx key st st1 →
        matchMake fx key tyM args st1 bo1 = .ok (r, st', bo') →
        ∃ O : List Nat, st' = { st with owned := O.map (·, key) ++ st.owned } ∧
          (∀ x ∈ O, fx.fresh x = true ∧ x ∉ st.ids) ∧ O.Nodup ∧ ∀ x, r = .var x → x ∈ O := by
      intro args st1 bo1 tyM hcl hmk
      obtain ⟨O₁, rfl, hf₁, hn₁⟩ := hcl
      obtain ⟨d, rfl, rfl, hfd, hnd⟩ := matchMake_state hmk
      refine ⟨[d] ++ O₁, by simp [List.map_append, List.append_assoc], ?_, ?_, fun x hx => ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact ⟨hfd, fun hm => hnd (by simp only [St.ids, List.map_append, List.mem_append, List.mem_map] at hm ⊢; simpa using Or.inr hm)⟩
        · exact hf₁ x hx
      · rw [List.nodup_append]
        refine ⟨List.nodup_singleton d, hn₁, fun x hx y hy hxy => ?_⟩
        simp only [List.mem_singleton] at hx
        subst hx
        subst hxy
        exact hnd (by simp [St.ids, hy])
      · simp only [Operand.var.injEq] at hx
        subst hx
        simp
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        simp only [matchAgg] at hm
        split at hm
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl, rfl⟩ := hm
          exact ⟨[], rfl, fun x hx => by simp at hx, List.nodup_nil, fun x hx => by cases hx⟩
        · cases hm
      | array _ => cases f <;> simp [matchAgg] at hm
      | struct _ => cases f <;> simp [matchAgg] at hm
    | array el len =>
      cases init with
      | array items =>
        cases f with
        | zero => simp [matchAgg] at hm
        | succ f =>
          simp only [matchAgg] at hm
          split at hm
          · cases hm
          · cases hk : matchKids (fun t g st bo => matchAgg fx key f t g st bo) (items.map (el, ·)) [] st bo with
            | error err => rw [hk] at hm; cases hm
            | ok res =>
              obtain ⟨args, st1, bo1⟩ := res
              rw [hk] at hm
              exact mk args st1 bo1 _
                (matchKids_state _ (fun t g st bo r st' bo' h => by
                  obtain ⟨O, h1, h2, h3, -⟩ := matchAgg_state f t g st bo r st' bo' h
                  exact ⟨O, h1, h2, h3⟩) _ [] st bo args st1 bo1 hk) hm
      | int _ => cases f <;> simp [matchAgg] at hm
      | struct _ => cases f <;> simp [matchAgg] at hm
    | struct name =>
      cases init with
      | struct fields =>
        cases f with
        | zero => simp [matchAgg] at hm
        | succ f =>
          simp only [matchAgg] at hm
          cases hl : fx.cx.structs.lookup name with
          | none => simp [hl] at hm
          | some tys =>
            simp only [hl] at hm
            split at hm
            · cases hm
            · cases hk : matchKids (fun t g st bo => matchAgg fx key f t g st bo) (tys.zip fields) [] st bo with
              | error err => rw [hk] at hm; cases hm
              | ok res =>
                obtain ⟨args, st1, bo1⟩ := res
                rw [hk] at hm
                exact mk args st1 bo1 _
                  (matchKids_state _ (fun t g st bo r st' bo' h => by
                    obtain ⟨O, h1, h2, h3, -⟩ := matchAgg_state f t g st bo r st' bo' h
                    exact ⟨O, h1, h2, h3⟩) _ [] st bo args st1 bo1 hk) hm
      | int _ => cases f <;> simp [matchAgg] at hm
      | array _ => cases f <;> simp [matchAgg] at hm
    | _ => cases init <;> cases f <;> simp [matchAgg] at hm


/-! ## What the walk leaves of the output is a suffix -/

theorem skipFresh_suffix {fx : Fx} : ∀ (bo : List HStmt) (st : St), (skipFresh fx st bo).2 <:+ bo
  | [], st => List.suffix_refl _
  | s :: rest, st => by
    unfold skipFresh
    cases hs : addrStmt fx.cx.blobs fx.refParams st.lin s with
    | none => exact List.suffix_refl _
    | some dl =>
      obtain ⟨d, l⟩ := dl
      by_cases hc : (l.stable st.fz && fx.fresh d && !(st.isOwned d) && noClobber d l rest) = true
      · simp only [hc, ite_true]
        exact (skipFresh_suffix rest _).trans (List.suffix_cons _ _)
      · simp only [hc, ite_false]
        exact List.suffix_refl _

theorem matchMake_suffix {fx : Fx} {key : Nat} {ty : Ty} {args : List AggArg} {st st' : St} {bo bo' : List HStmt} {r : Operand}
    (hm : matchMake fx key ty args st bo = .ok (r, st', bo')) : bo' <:+ bo := by
  unfold matchMake at hm
  split at hm
  · next d ty' ty'' args' rest =>
    split at hm
    · split at hm
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        exact List.suffix_cons _ _
      · cases hm
    · cases hm
  · cases hm

theorem matchKids_suffix
    (m : Ty → GInit → St → List HStmt → Except String (Operand × St × List HStmt))
    (hm : ∀ t g st bo r st' bo', m t g st bo = .ok (r, st', bo') → bo' <:+ bo) :
    ∀ (kids : List (Ty × GInit)) (args : List AggArg) (st : St) (bo : List HStmt) (args' : List AggArg) (st' : St)
      (bo' : List HStmt), matchKids m kids args st bo = .ok (args', st', bo') → bo' <:+ bo
  | [], args, st, bo, args', st', bo', hk => by
    simp only [matchKids, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hk
    obtain ⟨-, -, rfl⟩ := hk
    exact List.suffix_refl _
  | (t, g) :: kids, args, st, bo, args', st', bo', hk => by
    unfold matchKids at hk
    cases hm1 : m t g st bo with
    | error err => rw [hm1] at hk; cases hk
    | ok res =>
      obtain ⟨r, st1, bo1⟩ := res
      rw [hm1] at hk
      exact (matchKids_suffix m hm kids (args ++ [AggArg.op r]) st1 bo1 args' st' bo' hk).trans (hm t g st bo r st1 bo1 hm1)

theorem matchAgg_suffix {fx : Fx} {key : Nat} : ∀ (f : Nat) (ty : Ty) (init : GInit) (st : St) (bo : List HStmt) (r : Operand)
    (st' : St) (bo' : List HStmt), matchAgg fx key f ty init st bo = .ok (r, st', bo') → bo' <:+ bo
  | f, ty, init, st, bo, r, st', bo', hm => by
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        simp only [matchAgg] at hm
        split at hm
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, -, rfl⟩ := hm
          exact List.suffix_refl _
        · cases hm
      | array _ => cases f <;> simp [matchAgg] at hm
      | struct _ => cases f <;> simp [matchAgg] at hm
    | array el len =>
      cases init with
      | array items =>
        cases f with
        | zero => simp [matchAgg] at hm
        | succ f =>
          simp only [matchAgg] at hm
          split at hm
          · cases hm
          · cases hk : matchKids (fun t g st bo => matchAgg fx key f t g st bo) (items.map (el, ·)) [] st bo with
            | error err => rw [hk] at hm; cases hm
            | ok res =>
              obtain ⟨args, st1, bo1⟩ := res
              rw [hk] at hm
              exact (matchMake_suffix hm).trans (matchKids_suffix _ (fun t g st bo r st' bo' h => matchAgg_suffix f t g st bo r st' bo' h) _ [] st bo args st1 bo1 hk)
      | int _ => cases f <;> simp [matchAgg] at hm
      | struct _ => cases f <;> simp [matchAgg] at hm
    | struct name =>
      cases init with
      | struct fields =>
        cases f with
        | zero => simp [matchAgg] at hm
        | succ f =>
          simp only [matchAgg] at hm
          cases hl : fx.cx.structs.lookup name with
          | none => simp [hl] at hm
          | some tys =>
            simp only [hl] at hm
            split at hm
            · cases hm
            · cases hk : matchKids (fun t g st bo => matchAgg fx key f t g st bo) (tys.zip fields) [] st bo with
              | error err => rw [hk] at hm; cases hm
              | ok res =>
                obtain ⟨args, st1, bo1⟩ := res
                rw [hk] at hm
                exact (matchMake_suffix hm).trans (matchKids_suffix _ (fun t g st bo r st' bo' h => matchAgg_suffix f t g st bo r st' bo' h) _ [] st bo args st1 bo1 hk)
      | int _ => cases f <;> simp [matchAgg] at hm
      | array _ => cases f <;> simp [matchAgg] at hm
    | _ => cases init <;> cases f <;> simp [matchAgg] at hm

/-! ## The accepted statements -/

theorem keep_spec {st st' : St} {s : HStmt} {bo rest : List HStmt}
    (h : stepStmt.keep st s bo = .ok (st', rest)) :
    readsRef st s = none ∧ s.inst.isConst = false ∧ ∃ rest0, bo = s.mapOps st.subOp :: rest0 ∧ rest = rest0 ∧ st' = st := by
  unfold stepStmt.keep at h
  cases hr : readsRef st s with
  | some x => simp [hr] at h
  | none =>
    simp only [hr] at h
    by_cases hc : s.inst.isConst = true
    · simp [hc] at h
    · simp only [hc, Bool.false_eq_true, if_false] at h
      have hc' : s.inst.isConst = false := by simpa using hc
      rcases bo with _ | ⟨s', rest0⟩
      · simp at h
      · by_cases hd : s' = s.mapOps st.subOp
        · simp only [hd, decide_true, if_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, hc', rest0, by rw [hd], rfl, rfl⟩
        · simp [hd] at h

/-- An accepted statement of the input and the output's window for it. -/
inductive StmtSpec (fx : Fx) (st : St) (s : HStmt) (bo : List HStmt) : St → List HStmt → Prop
  | scalar {d : Nat} {ty : Ty} {r : Operand} {o : COrigin} {st' : St} {rest : List HStmt} :
      s = ⟨[(d, ty)], .constLoad ty r⟩ → originOf st r = some o → Ty.value ty = true →
      stepLoadScalar fx st d ty o bo = .ok (st', rest) → StmtSpec fx st s bo st' rest
  | affine {d : Nat} {ty : Ty} {r : Operand} {o : COrigin} {st' : St} {rest : List HStmt} :
      s = ⟨[(d, ty)], .constLoad ty r⟩ → originOf st r = some o → Ty.value ty = true →
      stepLoadAffine fx st d ty o bo = .ok (st', rest) → StmtSpec fx st s bo st' rest
  | affine1 {d : Nat} {ty : Ty} {r : Operand} {o : COrigin} {st' : St} {rest : List HStmt} :
      s = ⟨[(d, ty)], .constLoad ty r⟩ → originOf st r = some o → Ty.value ty = true →
      stepLoadAffine1 fx st d ty o bo = .ok (st', rest) → StmtSpec fx st s bo st' rest
  | table {d : Nat} {ty : Ty} {r : Operand} {o : COrigin} {st' : St} {rest : List HStmt} :
      s = ⟨[(d, ty)], .constLoad ty r⟩ → originOf st r = some o → Ty.value ty = true →
      stepLoadTable fx st d ty o bo = .ok (st', rest) → StmtSpec fx st s bo st' rest
  | agg {d : Nat} {ty : Ty} {r : Operand} {o : COrigin} {st' : St} {rest : List HStmt} :
      s = ⟨[(d, ty)], .constLoad ty r⟩ → originOf st r = some o → Ty.value ty = false →
      stepLoadAgg fx st d ty o bo = .ok (st', rest) → StmtSpec fx st s bo st' rest
  | store {ty aty : Ty} {dst : Operand} {v : Nat} {o : COrigin} {st' : St} {rest : List HStmt} :
      s = ⟨[], .objStore ty dst (.var v)⟩ → st.agg.lookup v = some (aty, o) → (o.dyn.isEmpty || st.loc.contains v) = true →
      originOf st dst = none → stepStore fx st ty dst aty o bo = .ok (st', rest) → StmtSpec fx st s bo st' rest
  | call {g : String} {args : List Operand} {ps : List Ty} {st' : St} {rest : List HStmt} :
      s.inst = .base (.call g args) → fx.cx.calleeParams g = some ps → stepCall fx st s g args ps bo = .ok (st', rest) →
      StmtSpec fx st s bo st' rest
  | keep {st' : St} {rest : List HStmt} : (∀ g args, s.inst = .base (.call g args) → fx.cx.calleeParams g = none) →
      stepStmt.keep st s bo = .ok (st', rest) → StmtSpec fx st s bo st' rest

theorem Final.congr {fx : Fx} {S S' : St} (h : Final fx S) (horg : S'.org = S.org) (hsub : S'.sub = S.sub)
    (hagg : S'.agg = S.agg) (howned : S'.owned = S.owned) : Final fx S' :=
  h.owned_ext horg hsub hagg (xs := []) (tag := fun x => x) (by simpa using howned) (fun _ h => by simp at h) (fun _ h => by simp at h)
    List.nodup_nil

theorem Good.of_final {fx : Fx} {st st' : St} (hg : Good fx st) (hf : Final fx st') (hlin : st'.lin = st.lin)
    (hown : ∀ q ∈ st.owned, q ∈ st'.owned) (hfz : st'.fz = st.fz := by rfl) : Good fx st' where
  final := hf
  fzFresh q hq := hg.fzFresh q (by rw [← hfz]; exact hq)
  linOwned k hk := by
    rw [hlin] at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hg.linOwned k hk)
    exact List.mem_map.mpr ⟨q, hown q hq, rfl⟩
  linND := by rw [hlin]; exact hg.linND

theorem originOf_var {st : St} {base : Operand} {o : COrigin} (h : originOf st base = some o) :
    ∃ x, base = .var x ∧ st.org.lookup x = some o := by
  cases base with
  | imm b n => simp [originOf] at h
  | var x => exact ⟨x, rfl, originOf_lookup h⟩

/-- A reference of the input a statement of the walk makes: its origin is well formed when the root is. -/
theorem Final.addMk {fx : Fx} {st : St} (h : Final fx st) {d : Nat} {ro : CRoot} {ty : Ty} {path : List Nat} {off : Nat}
    {dyn : List (Nat × Nat)} {pin : Option (List Nat × List Nat)} {L : List Nat} (hnk : st.newKey d = true) (hfd : DstOk fx d)
    (hdynf : ∀ y ∈ dyn, fx.fresh y.1 = false)
    (hroot : ∀ p, ro = .param p → p ∈ fx.refParams) (hdata : Ty.constData fx.cx.structs sizeFuel ty = true) :
    Final fx { st with org := (d, mkOrigin fx.cx st ro ty path off dyn pin) :: st.org, loc := L } :=
  h.addOrg hnk hfd (fun l hl => expLin_within hroot (show expLin fx.cx st ro off dyn = .ok l from hl)) hdynf ⟨st, rfl⟩ hroot hdata

theorem good_ref {fx : Fx} {st st' : St} {rest : List HStmt} {s : HStmt} (hg : Good fx st)
    (hds : ∀ d ∈ s.dsts, DstOk fx d.1) (hspec : RefSpec fx st rest s st') : Good fx st' ∧ st.Ext st' := by
  have hext : ∀ {d o}, st.newKey d = true → st.Ext (st.addOrg d o) := fun {d o} hnk =>
    ⟨fun k o' ho => by
      have : k ≠ d := fun hkd => by
        subst hkd; simp [St.newKey, ho] at hnk
      simpa [St.addOrg, lookup_cons_ne this] using ho, fun _ _ h => h, fun _ _ h => h, fun _ h => h,
      fun _ _ h => .inl h, fun _ _ h => .inl h⟩
  cases hspec with
  | @ref d g ty gl hfind hgty hcd hnk =>
    have hfd := hds (d, .constRef ty) (by simp)
    exact ⟨hg.of_final (hg.final.addMk hnk hfd (fun y hy => by simp at hy) (fun p hp => by cases hp) hcd) rfl (fun q hq => hq),
      hext hnk⟩
  | @proj d T baseTy base idxs o ty off path hbo hty hne hs hT hnk =>
    obtain ⟨x, rfl, hx⟩ := originOf_var hbo
    have hfd := hds (d, T) (by simp)
    have hdata : Ty.constData fx.cx.structs sizeFuel ty = true := by
      have := hg.final.orgData x o hx
      rw [hty] at this
      exact hs.constData this
    exact ⟨hg.of_final (hg.final.addMk hnk hfd (hg.final.dynOk x o hx) (fun p hp => hg.final.rootOk x o hx p hp) hdata) rfl
      (fun q hq => hq), hext hnk⟩
  | @index d T e len base b k o w hbo hty hw hT hnk =>
    obtain ⟨x, rfl, hx⟩ := originOf_var hbo
    have hfd := hds (d, T) (by simp)
    have hdata : Ty.constData fx.cx.structs sizeFuel e = true := by
      have := hg.final.orgData x o hx
      rw [hty] at this
      exact constData_elem this
    exact ⟨hg.of_final (hg.final.addMk hnk hfd (hg.final.dynOk x o hx) (fun p hp => hg.final.rootOk x o hx p hp) hdata) rfl
      (fun q hq => hq), hext hnk⟩
  | @indexVar d T e len base x o w hbo hty hw hT hnk hdecl hxo hxa hxs hfz =>
    obtain ⟨b, rfl, hb⟩ := originOf_var hbo
    have hfd := hds (d, T) (by simp)
    have hdata : Ty.constData fx.cx.structs sizeFuel e = true := by
      have := hg.final.orgData b o hb
      rw [hty] at this
      exact constData_elem this
    refine ⟨hg.of_final (hg.final.addMk hnk hfd (fun y hy => ?_) (fun p hp => hg.final.rootOk b o hb p hp) hdata) rfl
      (fun q hq => hq), hext hnk⟩
    rcases List.mem_append.mp hy with h1 | h1
    · exact hg.final.dynOk b o hb y h1
    · rw [List.mem_singleton] at h1
      subst h1
      exact hg.fzFresh _ (List.contains_iff_mem.mp hfz)


theorem good_skipFresh {fx : Fx} (st : St) (bo : List HStmt) (hg : Good fx st) :
    Good fx (skipFresh fx st bo).1 ∧ st.Ext (skipFresh fx st bo).1 := by
  obtain ⟨L, new, hL, hnew, hnd, hlk, -, hND⟩ := skipFresh_state (fx := fx) bo st
  rw [hL]
  refine ⟨⟨hg.final.owned_ext rfl rfl rfl (xs := new) (tag := fun x => x) rfl (fun x hx => (hnew x hx).1)
    (fun x hx => (hnew x hx).2) hnd, fun k hk => ?_, hND hg.linND hg.linOwned, hg.fzFresh⟩, ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun q hq => ?_, fun _ _ h => .inl h, fun _ _ h => .inl h⟩⟩
  · rcases hlk k hk with hk' | hk'
    · have := hg.linOwned k hk'
      simp only [St.ids, List.map_append, List.mem_append] at this ⊢
      exact Or.inr this
    · have : k ∈ (new.map (fun d => (d, d))).map (·.1) := by simpa using hk'
      simp only [St.ids, List.map_append, List.mem_append]
      exact Or.inl this
  · exact List.mem_append_right _ hq


theorem good_scalar {fx : Fx} {st st' : St} {d : Nat} {ty : Ty} {o : COrigin} {bo rest : List HStmt} (hg : Good fx st)
    (hfd : DstOk fx d) (h : stepLoadScalar fx st d ty o bo = .ok (st', rest)) : Good fx st' ∧ st.Ext st' := by
  obtain ⟨bits, p, d', a, st1, exp, hty, hw, hoty, hexp, hbo, hcl, hfp, hfd', hlin, hao, hnk, hst'⟩ := stepLoadScalar_spec h
  obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
  subst hst1 hst'
  have h1 : Final fx { st with owned := [p, d'].map (·, d) ++ st.owned } :=
    hg.final.owned_ext rfl rfl rfl (xs := [p, d']) (tag := fun _ => d) rfl
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption) hnew
      (distinct_nodup hdist)
  have h2 := h1.addSub (d := d) (op := .var d') hnk hfd (fun y hy => by cases hy; simp) ⟨d', rfl⟩
  refine ⟨hg.of_final (h2.congr rfl rfl rfl rfl) rfl (fun q hq => List.mem_append_right _ hq), ?_⟩
  exact St.Ext.addSub hnk rfl rfl rfl (fun q hq => List.mem_append_right _ hq)

theorem good_affine {fx : Fx} {st st' : St} {d : Nat} {ty : Ty} {o : COrigin} {bo rest : List HStmt} (hg : Good fx st)
    (hfd : DstOk fx d) (h : stepLoadAffine fx st d ty o bo = .ok (st', rest)) : Good fx st' ∧ st.Ext st' := by
  obtain ⟨g, p, x, gl, items, c₀, k, d1, d2, st1, hty, hoty, hroot, hpin, hdyn, hform, hfind, hpath, hprog, hbnd, hbo, hf2, hnk, hcl, hst'⟩ :=
    stepLoadAffine_spec h
  obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
  subst hst1 hst'
  have h1 : Final fx { st with owned := [d2].map (·, d) ++ st.owned } :=
    hg.final.owned_ext rfl rfl rfl (xs := [d2]) (tag := fun _ => d) rfl
      (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl; assumption) hnew
      (distinct_nodup hdist)
  have h2 := h1.addSub (d := d) (op := .var d2) hnk hfd (fun y hy => by cases hy; simp) ⟨d2, rfl⟩
  refine ⟨hg.of_final (h2.congr rfl rfl rfl rfl) rfl (fun q hq => List.mem_append_right _ hq), ?_⟩
  exact St.Ext.addSub hnk rfl rfl rfl (fun q hq => List.mem_append_right _ hq)

theorem good_affine1 {fx : Fx} {st st' : St} {d : Nat} {ty : Ty} {o : COrigin} {bo rest : List HStmt} (hg : Good fx st)
    (hfd : DstOk fx d) (h : stepLoadAffine1 fx st d ty o bo = .ok (st', rest)) : Good fx st' ∧ st.Ext st' := by
  obtain ⟨g, p, tl, x, gl, ety, items, c₀, d2, st1, hty, hoty, hroot, hpin, hdyn, hxint, hfind, hpath, hprog, hbnd, hbo, hf2, hnk, hcl, hst'⟩ :=
    stepLoadAffine1_spec h
  obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
  subst hst1 hst'
  have h1 : Final fx { st with owned := [d2].map (·, d) ++ st.owned } :=
    hg.final.owned_ext rfl rfl rfl (xs := [d2]) (tag := fun _ => d) rfl
      (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl; assumption) hnew
      (distinct_nodup hdist)
  have h2 := h1.addSub (d := d) (op := .var d2) hnk hfd (fun y hy => by cases hy; simp) ⟨d2, rfl⟩
  refine ⟨hg.of_final (h2.congr rfl rfl rfl rfl) rfl (fun q hq => List.mem_append_right _ hq), ?_⟩
  exact St.Ext.addSub hnk rfl rfl rfl (fun q hq => List.mem_append_right _ hq)

theorem good_table {fx : Fx} {st st' : St} {d : Nat} {ty : Ty} {o : COrigin} {bo rest : List HStmt} (hg : Good fx st)
    (hfd : DstOk fx d) (h : stepLoadTable fx st d ty o bo = .ok (st', rest)) : Good fx st' ∧ st.Ext st' := by
  obtain ⟨g, p, x, gl, n₀, item, items, r, st1, hty, hoty, hroot, hpin, hdyn, hgl, hpath, hfit, hnk, hm, hst'⟩ := stepLoadTable_spec h
  obtain ⟨⟨O, hst1, hf, hnd, hr⟩, -, -⟩ := matchTable_state _ _ _ _ _ _ _ _ hm
  subst hst1 hst'
  have h1 : Final fx { st with owned := O.map (·, d) ++ st.owned } :=
    hg.final.owned_ext rfl rfl rfl (xs := O) (tag := fun _ => d) rfl (fun y hy => (hf y hy).1) (fun y hy => (hf y hy).2) hnd
  have hrO : r ∈ O := (hr r rfl).resolve_right (by simp)
  have h2 := h1.addSub (d := d) (op := .var r) hnk hfd (fun y hy => by
    cases hy
    exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hrO, rfl⟩)) ⟨r, rfl⟩
  exact ⟨hg.of_final (h2.congr rfl rfl rfl rfl) rfl (fun q hq => List.mem_append_right _ hq),
    St.Ext.addSub hnk rfl rfl rfl (fun q hq => List.mem_append_right _ hq)⟩

theorem matchMake_var {fx : Fx} {key : Nat} {ty : Ty} {args : List AggArg} {st st' : St} {r : Operand} {rest rest' : List HStmt}
    (h : matchMake fx key ty args st rest = .ok (r, st', rest')) : ∃ d, r = .var d := by
  unfold matchMake at h
  split at h
  · split at h
    · split at h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨_, h.1.symm⟩
      · cases h
    · cases h
  · cases h

/-- The tree that builds an aggregate constant ends in the `agg.make` of the aggregate: its root is a variable. -/
theorem matchAgg_var {fx : Fx} {key : Nat} (f : Nat) (ty : Ty) (init : GInit) (st : St) (bo : List HStmt) (r : Operand)
    (st' : St) (bo' : List HStmt) (h : matchAgg fx key f ty init st bo = .ok (r, st', bo')) (hv : Ty.value ty = false) :
    ∃ d, r = .var d := by
  cases ty with
  | int bits =>
    simp only [Ty.value] at hv
    have hnm : ¬ bits ∈ widths := by simpa using hv
    cases init with
    | int n =>
      cases f <;> simp [matchAgg, hnm] at h
    | array _ => cases f <;> simp [matchAgg] at h
    | struct _ => cases f <;> simp [matchAgg] at h
  | array e len =>
    cases f with
    | zero => cases init <;> simp [matchAgg] at h
    | succ f =>
      cases init with
      | array items =>
        simp only [matchAgg] at h
        split at h
        · cases h
        · cases hk : matchKids (fun t g st bo => matchAgg fx key f t g st bo) (items.map (e, ·)) [] st bo with
          | error err => rw [hk] at h; cases h
          | ok res =>
            obtain ⟨args, st1, bo1⟩ := res
            rw [hk] at h
            exact matchMake_var h
      | _ => simp [matchAgg] at h
  | struct name =>
    cases f with
    | zero => cases init <;> simp [matchAgg] at h
    | succ f =>
      cases init with
      | struct fields =>
        simp only [matchAgg] at h
        split at h
        · next tys hs =>
          split at h
          · cases h
          · cases hk : matchKids (fun t g st bo => matchAgg fx key f t g st bo) (tys.zip fields) [] st bo with
            | error err => rw [hk] at h; cases h
            | ok res =>
              obtain ⟨args, st1, bo1⟩ := res
              rw [hk] at h
              exact matchMake_var h
        · cases h
      | _ => simp [matchAgg] at h
  | _ => cases f <;> cases init <;> simp [matchAgg] at h

/-- A window that takes the output's ids `xs` for the load `d` and renames `d` to the one of them `d'`. -/
theorem good_claimSub {fx : Fx} {st st1 : St} {d d' : Nat} {xs : List Nat} {sc : List (Nat × Nat)} (hg : Good fx st)
    (hfd : DstOk fx d) (hnk : st.newKey d = true) (hcl : st.claim d xs = some st1) (hfx : ∀ x ∈ xs, fx.fresh x = true)
    (hd' : d' ∈ xs) :
    Good fx { st1 with sub := (d, .var d') :: st1.sub, scratch := sc } ∧
      st.Ext { st1 with sub := (d, .var d') :: st1.sub, scratch := sc } := by
  obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
  subst hst1
  have h1 : Final fx { st with owned := xs.map (·, d) ++ st.owned } :=
    hg.final.owned_ext rfl rfl rfl (xs := xs) (tag := fun _ => d) rfl hfx hnew (distinct_nodup hdist)
  have h2 := h1.addSub (d := d) (op := .var d') hnk hfd (fun y hy => by cases hy; simp [hd']) ⟨d', rfl⟩
  refine ⟨hg.of_final (h2.congr rfl rfl rfl rfl) rfl (fun q hq => List.mem_append_right _ hq), ?_⟩
  exact St.Ext.addSub hnk rfl rfl rfl (fun q hq => List.mem_append_right _ hq)

theorem good_agg {fx : Fx} {st st' : St} {d : Nat} {ty : Ty} {x : Nat} {o : COrigin} {bo rest : List HStmt} (hg : Good fx st)
    (hfd : DstOk fx d) (hx : st.org.lookup x = some o) (hv : Ty.value ty = false)
    (h : stepLoadAgg fx st d ty o bo = .ok (st', rest)) : Good fx st' ∧ st.Ext st' := by
  have hext : ∀ {k}, st.newKey k = true → ∀ {a : Ty × COrigin} {L : List Nat}, st.Ext { st with agg := (k, a) :: st.agg, loc := L } :=
    fun {k} hnk {a} {L} => St.Ext.addAgg hnk rfl rfl rfl (fun q hq => hq)
  cases stepLoadAgg_spec h with
  | defer hty hnk hso hroot hleaf =>
    have hdata : Ty.constData fx.cx.structs sizeFuel ty = true := by
      have := hg.final.orgData x o hx
      rwa [hty] at this
    exact ⟨hg.of_final (hg.final.addAgg (St.newKey_iff.mp hnk).1 hfd (fun l hl => hg.final.expWithin x o l hx hl) (hg.final.dynOk x o hx)
      (hg.final.expOf x o hx) hdata) rfl (fun q hq => hq), hext hnk⟩
  | @build linit r st1 bo1 hty hnk hso hleaf hm =>
    obtain ⟨O, hst1, hf, hnd, hroot⟩ := matchAgg_state _ _ _ _ _ _ _ _ hm
    subst hst1
    have h1 : Final fx { st with owned := O.map (·, d) ++ st.owned } :=
      hg.final.owned_ext rfl rfl rfl (xs := O) (tag := fun _ => d) rfl (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2) hnd
    have h2 := h1.addSub (d := d) (op := r) hnk hfd (fun y hy => by
      have := hroot y hy
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y, this, rfl⟩)) (matchAgg_var _ _ _ _ _ _ _ _ hm hv)
    have hdata : Ty.constData fx.cx.structs sizeFuel ty = true := by
      have := hg.final.orgData x o hx
      rwa [hty] at this
    have h3 := h2.addAgg (d := d) (ty := ty) (o := o) (L := st.loc) (St.newKey_iff.mp hnk).1 hfd
      (fun l hl => hg.final.expWithin x o l hx hl) (hg.final.dynOk x o hx) (hg.final.expOf x o hx) hdata
    exact ⟨hg.of_final (h3.congr rfl rfl rfl rfl) rfl (fun q hq => List.mem_append_right _ hq),
      St.Ext.addBoth hnk rfl rfl rfl (fun q hq => List.mem_append_right _ hq)⟩
  | alloc hty hnk hso hal =>
    cases hal with
    | @zero w a p z d' linit rest1 st1 hw hw0 hbo hfa hfp hfz hfd' hcl hzf hleaf hzero =>
      refine good_claimSub hg hfd hnk hcl (fun y hy => ?_) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [hfa, hfp, hfz, hfd']
    | @bulk w a p d' addr exp rest1 st1 hw hw0 hbo hfa hfp hfd' hexp hlin hao hcl =>
      refine good_claimSub hg hfd hnk hcl (fun y hy => ?_) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      exacts [hfa, hfp, hfd']


theorem good_store {fx : Fx} {st st' : St} {ty aty : Ty} {dst : Operand} {o : COrigin} {bo rest : List HStmt}
    (hg : Good fx st) (h : stepStore fx st ty dst aty o bo = .ok (st', rest)) : Good fx st' ∧ st.Ext st' := by
  have hclaim : ∀ {p : Nat} {st0 : St}, fx.fresh p = true → st.claim p [p] = some st0 → Good fx st0 ∧ st.Ext st0 := by
    intro p st0 hfp hcl
    obtain ⟨hst0, hdist, hnew⟩ := St.claim_eq hcl
    subst hst0
    have : Final fx { st with owned := [p].map (·, p) ++ st.owned } :=
      hg.final.owned_ext rfl rfl rfl (xs := [p]) (tag := fun _ => p) rfl
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hfp) hnew (distinct_nodup hdist)
    exact ⟨hg.of_final this rfl (fun q hq => List.mem_append_right _ hq),
      St.Ext.of_eq rfl rfl rfl (fun q hq => List.mem_append_right _ hq)⟩
  cases stepStore_spec h with
  | @zero w p z rest1 rest2 st0 st1 stA hty hw hw0 hbo hfp hcl hsk hclz hzf hzl hfz =>
    obtain ⟨hg0, he0⟩ := hclaim hfp hcl
    obtain ⟨hg1, he1⟩ := good_skipFresh st0 rest1 hg0
    rw [hsk] at hg1 he1
    dsimp only at hg1 he1
    obtain ⟨hstA, hdist, hnew⟩ := St.claim_eq hclz
    subst hstA
    have hfin : Final fx { st1 with owned := [z].map (·, p) ++ st1.owned } :=
      hg1.final.owned_ext rfl rfl rfl (xs := [z]) (tag := fun _ => p) rfl
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hfz) hnew (distinct_nodup hdist)
    exact ⟨hg1.of_final (hfin.congr rfl rfl rfl rfl) rfl (fun q hq => List.mem_append_right _ hq),
      he0.trans (he1.trans (St.Ext.of_eq rfl rfl rfl (fun q hq => List.mem_append_right _ hq)))⟩
  | @bulk w p a exp rest1 rest2 st0 st1 hty hw hw0 hbo hfp hcl hsk hexp hlin =>
    obtain ⟨hg0, he0⟩ := hclaim hfp hcl
    obtain ⟨hg1, he1⟩ := good_skipFresh st0 rest1 hg0
    rw [hsk] at hg1 he1
    dsimp only at hg1 he1
    exact ⟨hg1.of_final (hg1.final.congr rfl rfl rfl rfl) rfl (fun q hq => hq),
      he0.trans (he1.trans (St.Ext.of_eq rfl rfl rfl (fun q hq => hq)))⟩
  | @leaves w linit st'' rest' hty hw hw0 hsl hbase hleaf hm =>
    obtain ⟨⟨O, rfl, hf, hnd⟩, -⟩ := matchLeaves_state _ _ _ _ _ _ _ _ hm
    have h1 : Final fx { st with owned := O.map (fun x => (x, x)) ++ st.owned } :=
      hg.final.owned_ext rfl rfl rfl (xs := O) (tag := fun x => x) rfl (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2) hnd
    exact ⟨hg.of_final h1 rfl (fun q hq => List.mem_append_right _ hq),
      St.Ext.of_eq rfl rfl rfl (fun q hq => List.mem_append_right _ hq)⟩

theorem good_stmt {fx : Fx} {st st' : St} {s : HStmt} {bo rest : List HStmt} (hg : Good fx st)
    (hds : ∀ d ∈ s.dsts, DstOk fx d.1) (hspec : StmtSpec fx st s bo st' rest) : Good fx st' ∧ st.Ext st' := by
  cases hspec with
  | @scalar d ty r o st' rest hs ho hv h =>
    subst hs
    exact good_scalar hg (hds (d, ty) (by simp)) h
  | @affine d ty r o st' rest hs ho hv h =>
    subst hs
    exact good_affine hg (hds (d, ty) (by simp)) h
  | @affine1 d ty r o st' rest hs ho hv h =>
    subst hs
    exact good_affine1 hg (hds (d, ty) (by simp)) h
  | @table d ty r o st' rest hs ho hv h =>
    subst hs
    exact good_table hg (hds (d, ty) (by simp)) h
  | @agg d ty r o st' rest hs ho hv h =>
    subst hs
    obtain ⟨x, rfl, hx⟩ := originOf_var ho
    exact good_agg hg (hds (d, ty) (by simp)) hx hv h
  | store hs hagg hloc hno h => exact good_store hg h
  | call hs hps h =>
    obtain ⟨args', hbo, rfl, -⟩ := stepCall_spec h
    exact ⟨hg, St.Ext.refl _⟩
  | keep hcp h =>
    obtain ⟨-, -, rest0, hbo, rfl, rfl⟩ := keep_spec h
    exact ⟨hg, St.Ext.refl _⟩

theorem stepStmt_spec {fx : Fx} {st st' : St} {s : HStmt} {bo rest : List HStmt}
    (h : stepStmt fx st s bo = .ok (st', rest)) : StmtSpec fx st s bo st' rest := by
  obtain ⟨dsts, inst⟩ := s
  unfold stepStmt at h
  have keepCase : (∀ g args, inst ≠ .base (.call g args)) → stepStmt.keep st ⟨dsts, inst⟩ bo = .ok (st', rest) →
      StmtSpec fx st ⟨dsts, inst⟩ bo st' rest := fun hn hk => .keep (fun g args hg => absurd hg (hn g args)) hk
  have callCase : ∀ g args, inst = .base (.call g args) →
      (match fx.cx.calleeParams g with
        | some ps => stepCall fx st ⟨dsts, inst⟩ g args ps bo
        | none => stepStmt.keep st ⟨dsts, inst⟩ bo) = .ok (st', rest) → StmtSpec fx st ⟨dsts, inst⟩ bo st' rest := by
    intro g args hi hm
    cases hp : fx.cx.calleeParams g with
    | some ps =>
      rw [hp] at hm
      exact .call hi hp hm
    | none =>
      rw [hp] at hm
      refine .keep (fun g' args' hg' => ?_) hm
      rw [hi] at hg'
      simp only [HInst.base.injEq, Inst.call.injEq] at hg'
      obtain ⟨rfl, -⟩ := hg'
      exact hp
  have noCall : ∀ i : Inst, (∀ g args, i ≠ .call g args) → ∀ g args, HInst.base i ≠ .base (.call g args) := by
    intro i hi g args hg
    simp only [HInst.base.injEq] at hg
    exact hi g args hg
  rcases dsts with _ | ⟨⟨d, T⟩, _ | ⟨d2, ds⟩⟩
  · cases inst with
    | objStore ty dst val =>
      cases val with
      | imm b n => exact keepCase (fun g args hg => by cases hg) h
      | var v =>
        cases ha : st.agg.lookup v with
        | none =>
          simp only [ha] at h
          exact keepCase (fun g args hg => by cases hg) h
        | some pr =>
          obtain ⟨aty, o⟩ := pr
          simp only [ha] at h
          by_cases hl : (!(o.dyn.isEmpty || st.loc.contains v)) = true
          · rw [if_pos hl] at h
            cases h
          · rw [if_neg hl] at h
            cases hn : originOf st dst with
            | some _ => simp [hn] at h
            | none =>
              simp only [hn] at h
              cases hs : stepStore fx st ty dst aty o bo with
              | ok r =>
                simp only [hs, pure, Except.pure, Except.ok.injEq] at h
                exact .store rfl ha (by revert hl; cases (o.dyn.isEmpty || st.loc.contains v) <;> simp) hn (by rw [hs, h])
              | error e =>
                simp only [hs] at h
                by_cases hsub : (st.sub.lookup v).isSome = true
                · rw [if_pos hsub] at h
                  cases hk : stepStmt.keep st ⟨[], .objStore ty dst (.var v)⟩ bo with
                  | ok r =>
                    simp only [hk, pure, Except.pure, Except.ok.injEq] at h
                    exact keepCase (fun g args hg => by cases hg) (by rw [hk, h])
                  | error e' =>
                    simp only [hk] at h
                    cases h
                · rw [if_neg hsub] at h
                  cases h
    | base i =>
      cases i with
      | call g args => exact callCase g args rfl h
      | _ => exact keepCase (noCall _ (fun g args hg => by cases hg)) h
    | _ => exact keepCase (fun g args hg => by cases hg) h
  · cases inst with
    | constLoad ty r =>
      cases ho : originOf st r with
      | none => simp only [ho] at h; split at h <;> cases h
      | some o =>
        simp only [ho] at h
        by_cases hT : (T != ty) = true
        · rw [if_pos hT] at h
          cases h
        · rw [if_neg hT] at h
          have hT' : T = ty := by simpa using hT
          subst hT'
          by_cases hv : Ty.value T = true
          · rw [if_pos hv] at h
            cases ha : stepLoadAffine fx st d T o bo with
            | ok r =>
              rw [ha] at h
              simp only [pure, Except.pure, Except.ok.injEq] at h
              exact .affine rfl ho hv (by rw [ha, h])
            | error e =>
              simp only [ha] at h
              cases ha1 : stepLoadAffine1 fx st d T o bo with
              | ok r =>
                rw [ha1] at h
                simp only [pure, Except.pure, Except.ok.injEq] at h
                exact .affine1 rfl ho hv (by rw [ha1, h])
              | error e1 =>
                simp only [ha1] at h
                cases ht : stepLoadTable fx st d T o bo with
                | ok r =>
                  rw [ht] at h
                  simp only [pure, Except.pure, Except.ok.injEq] at h
                  exact .table rfl ho hv (by rw [ht, h])
                | error e' =>
                  simp only [ht] at h
                  exact .scalar rfl ho hv h
          · rw [if_neg hv] at h
            exact .agg rfl ho (by simpa using hv) h
    | base i =>
      cases i with
      | call g args => exact callCase g args rfl h
      | _ => exact keepCase (noCall _ (fun g args hg => by cases hg)) h
    | _ => exact keepCase (fun g args hg => by cases hg) h
  · cases inst with
    | base i =>
      cases i with
      | call g args => exact callCase g args rfl h
      | _ => exact keepCase (noCall _ (fun g args hg => by cases hg)) h
    | _ => exact keepCase (fun g args hg => by cases hg) h

theorem StmtSpec.suffix {fx : Fx} {st st' : St} {s : HStmt} {bo rest : List HStmt} (h : StmtSpec fx st s bo st' rest) :
    rest <:+ bo := by
  cases h with
  | scalar hs ho hv hstep =>
    obtain ⟨bits, p, d', a, st1, exp, hty, hw, hoty, hexp, hbo, -⟩ := stepLoadScalar_spec hstep
    rw [hbo]
    exact (List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _))
  | affine hs ho hv hstep =>
    obtain ⟨g, p, x, gl, items, c₀, k, d1, d2, st1, hty, hoty, hroot, hpin, hdyn, hform, hfind, hpath, hprog, hbnd, hbo, hf2, hnk, hcl, hst'⟩ := stepLoadAffine_spec hstep
    rw [hbo]
    exact List.suffix_cons _ _
  | affine1 hs ho hv hstep =>
    obtain ⟨g, p, tl, x, gl, ety, items, c₀, d2, st1, hty, hoty, hroot, hpin, hdyn, hxint, hfind, hpath, hprog, hbnd, hbo, hf2, hnk, hcl, hst'⟩ := stepLoadAffine1_spec hstep
    rw [hbo]
    exact List.suffix_cons _ _
  | table hs ho hv hstep =>
    obtain ⟨g, p, x, gl, n₀, item, items, r, st1, hty, hoty, hroot, hpin, hdyn, hgl, hpath, hfit, hnk, hm, hst'⟩ := stepLoadTable_spec hstep
    exact (matchTable_state _ _ _ _ _ _ _ _ hm).2.1
  | agg hs ho hv hstep =>
    cases stepLoadAgg_spec hstep with
    | defer => exact List.suffix_refl _
    | build hty hnk hso hleaf hm => exact matchAgg_suffix _ _ _ _ _ _ _ _ hm
    | alloc hty hnk hso hal =>
      cases hal with
      | zero hw hw0 hbo =>
        rw [hbo]
        exact (List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans
          ((List.suffix_cons _ _).trans (List.suffix_cons _ _))))
      | bulk hw hw0 hbo =>
        rw [hbo]
        exact (List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _)))
  | store hs hagg hloc hno hstep =>
    cases stepStore_spec hstep with
    | @zero w p z rest1 rest2 st0 st1 stA hty hw hw0 hbo hfp hcl hsk hclz hzf hzl hfz =>
      have := skipFresh_suffix (fx := fx) rest1 st0
      rw [hsk] at this
      rw [hbo]
      exact (((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans this).trans (List.suffix_cons _ _)
    | @bulk w p a exp rest1 rest2 st0 st1 hty hw hw0 hbo hfp hcl hsk hexp hlin =>
      have := skipFresh_suffix (fx := fx) rest1 st0
      rw [hsk] at this
      rw [hbo]
      exact ((List.suffix_cons _ _).trans this).trans (List.suffix_cons _ _)
    | @leaves w linit st'' rest' hty hw hw0 hsl hbase hleaf hm => exact (matchLeaves_state _ _ _ _ _ _ _ _ hm).2
  | call hs hps hstep =>
    obtain ⟨args', hbo, rfl, -⟩ := stepCall_spec hstep
    rw [hbo]
    exact List.suffix_cons _ _
  | keep hcp hk =>
    obtain ⟨-, -, rest0, hbo, rfl, rfl⟩ := keep_spec hk
    rw [hbo]
    exact List.suffix_cons _ _

/-- The ids a statement leaves frozen are ids of the input. -/
theorem keptIds_fresh {fx : Fx} {s : HStmt} (hd : ∀ d ∈ s.dsts, DstOk fx d.1) : ∀ q ∈ keptIds s, fx.fresh q = false := by
  intro q hq
  unfold keptIds at hq
  split at hq
  · cases hq
  · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hq
    exact (hd d hd').1

theorem keptIds_sub {s : HStmt} : ∀ q ∈ keptIds s, q ∈ s.dsts.map (·.1) := by
  intro q hq
  unfold keptIds at hq
  split at hq
  · cases hq
  · exact hq

theorem St.Ext.freeze (st : St) (s : HStmt) : st.Ext (st.freeze s) := St.Ext.of_eq rfl rfl rfl fun _ h => h

theorem Good.freeze {fx : Fx} {st : St} (hg : Good fx st) {s : HStmt} (hd : ∀ d ∈ s.dsts, DstOk fx d.1) : Good fx (st.freeze s) :=
  { final := hg.final.congr rfl rfl rfl rfl
    linOwned := hg.linOwned
    linND := hg.linND
    fzFresh := fun q hq => (List.mem_append.mp hq).elim (keptIds_fresh hd q) (hg.fzFresh q) }

theorem walkBody_cons_spec {fx : Fx} {st st' : St} {s : HStmt} {rest0 bo bo' : List HStmt}
    (h : walkBody fx st (s :: rest0) bo = .ok (st', bo')) :
    ∃ st1 bo1, skipFresh fx st bo = (st1, bo1) ∧
      ((∃ st2, stepRef fx st1 rest0 s = .ok (some st2) ∧ walkBody fx st2 rest0 bo1 = .ok (st', bo')) ∨
        (stepRef fx st1 rest0 s = .ok none ∧ ∃ st2 bo2, stepStmt fx st1 s bo1 = .ok (st2, bo2) ∧
          walkBody fx (st2.freeze s) rest0 bo2 = .ok (st', bo'))) := by
  unfold walkBody at h
  cases hsk : skipFresh fx st bo with
  | mk st1 bo1 =>
    simp only [hsk] at h
    refine ⟨st1, bo1, rfl, ?_⟩
    cases hr : stepRef fx st1 rest0 s with
    | error e => rw [hr] at h; cases h
    | ok res =>
      cases res with
      | some st2 =>
        simp only [hr] at h
        exact .inl ⟨st2, rfl, h⟩
      | none =>
        simp only [hr] at h
        cases hs : stepStmt fx st1 s bo1 with
        | error e => rw [hs] at h; cases h
        | ok res2 =>
          obtain ⟨st2, bo2⟩ := res2
          simp only [hs] at h
          exact .inr ⟨rfl, st2, bo2, rfl, h⟩

theorem walkBody_nil_spec {fx : Fx} {st st' : St} {bo bo' : List HStmt}
    (h : walkBody fx st [] bo = .ok (st', bo')) : skipFresh fx st bo = (st', bo') := by
  simp only [walkBody, pure, Except.pure, Except.ok.injEq] at h
  exact h

/-- A walked body leaves the tables of the state the walk ends in as an extension, and keeps `Good`. -/
theorem walkBody_good {fx : Fx} : ∀ (body : List HStmt) (st : St) (bo : List HStmt) (st' : St) (rest : List HStmt),
    walkBody fx st body bo = .ok (st', rest) → Good fx st → (∀ s ∈ body, ∀ d ∈ s.dsts, DstOk fx d.1) →
    Good fx st' ∧ st.Ext st'
  | [], st, bo, st', rest, h, hg, hds => by
    have := walkBody_nil_spec h
    have hsk := good_skipFresh st bo hg
    rw [show st' = (skipFresh fx st bo).1 from by rw [this]] 
    exact hsk
  | s :: rest0, st, bo, st', rest, h, hg, hds => by
    obtain ⟨st1, bo1, hsk, hcase⟩ := walkBody_cons_spec h
    have h1 := good_skipFresh st bo hg
    rw [hsk] at h1
    obtain ⟨hg1, he1⟩ := h1
    have hds' : ∀ s' ∈ rest0, ∀ d ∈ s'.dsts, DstOk fx d.1 := fun s' hs' => hds s' (List.mem_cons_of_mem _ hs')
    have hdss : ∀ d ∈ s.dsts, DstOk fx d.1 := hds s (List.mem_cons_self ..)
    rcases hcase with ⟨st2, hr, hw⟩ | ⟨hr, st2, bo2, hs, hw⟩
    · obtain ⟨hg2, he2⟩ := good_ref hg1 hdss (stepRef_spec hr)
      obtain ⟨hg', he'⟩ := walkBody_good rest0 st2 bo1 st' rest hw hg2 hds'
      exact ⟨hg', he1.trans (he2.trans he')⟩
    · obtain ⟨hg2, he2⟩ := good_stmt hg1 hdss (stepStmt_spec hs)
      obtain ⟨hg', he'⟩ := walkBody_good rest0 (st2.freeze s) bo2 st' rest hw (hg2.freeze hdss) hds'
      exact ⟨hg', he1.trans (he2.trans ((St.Ext.freeze st2 s).trans he'))⟩


theorem skipFresh_fz {fx : Fx} (st : St) (bo : List HStmt) : (skipFresh fx st bo).1.fz = st.fz := by
  obtain ⟨L, new, hL, -⟩ := skipFresh_state (fx := fx) bo st
  rw [hL]

theorem skipFresh_ints {fx : Fx} (st : St) (bo : List HStmt) : (skipFresh fx st bo).1.ints = st.ints := by
  obtain ⟨L, new, hL, -⟩ := skipFresh_state (fx := fx) bo st
  rw [hL]

theorem stepRef_fz {fx : Fx} {st st' : St} {rest : List HStmt} {s : HStmt} (h : stepRef fx st rest s = .ok (some st')) :
    st'.fz = st.fz := by
  cases stepRef_spec h <;> rfl

theorem stepRef_ints {fx : Fx} {st st' : St} {rest : List HStmt} {s : HStmt} (h : stepRef fx st rest s = .ok (some st')) :
    st'.ints = st.ints := by
  cases stepRef_spec h <;> rfl

/-- A window changes neither the frozen ids nor the ids recorded as integers. -/
theorem stmt_fz_ints {fx : Fx} {st st' : St} {s : HStmt} {bo rest : List HStmt} (h : StmtSpec fx st s bo st' rest) :
    st'.fz = st.fz ∧ st'.ints = st.ints := by
  cases h with
  | scalar hs ho hv hstep =>
    obtain ⟨bits, p, d', a, st1, exp, hty, hw, hoty, hexp, hbo, hcl, hfp, hfd, hlin, hao, hnk, hst'⟩ := stepLoadScalar_spec hstep
    obtain ⟨hst1, -, -⟩ := St.claim_eq hcl
    subst hst1 hst'
    exact ⟨rfl, rfl⟩
  | affine hs ho hv hstep =>
    obtain ⟨g, p, x, gl, items, c₀, k, d1, d2, st1, hty, hoty, hroot, hpin, hdyn, hform, hfind, hpath, hprog, hbnd, hbo, hf2, hnk, hcl, hst'⟩ := stepLoadAffine_spec hstep
    obtain ⟨hst1, -, -⟩ := St.claim_eq hcl
    subst hst1 hst'
    exact ⟨rfl, rfl⟩
  | affine1 hs ho hv hstep =>
    obtain ⟨g, p, tl, x, gl, ety, items, c₀, d2, st1, hty, hoty, hroot, hpin, hdyn, hxint, hfind, hpath, hprog, hbnd, hbo, hf2, hnk, hcl, hst'⟩ := stepLoadAffine1_spec hstep
    obtain ⟨hst1, -, -⟩ := St.claim_eq hcl
    subst hst1 hst'
    exact ⟨rfl, rfl⟩
  | table hs ho hv hstep =>
    obtain ⟨g, p, x, gl, n₀, item, items, r, st1, hty, hoty, hroot, hpin, hdyn, hgl, hpath, hfit, hnk, hm, hst'⟩ := stepLoadTable_spec hstep
    obtain ⟨⟨O, hst1, -⟩, -, -⟩ := matchTable_state _ _ _ _ _ _ _ _ hm
    subst hst1 hst'
    exact ⟨rfl, rfl⟩
  | agg hs ho hv hstep =>
    cases stepLoadAgg_spec hstep with
    | defer => exact ⟨rfl, rfl⟩
    | build hty hnk hso hleaf hm =>
      obtain ⟨O, hst1, -⟩ := matchAgg_state _ _ _ _ _ _ _ _ hm
      subst hst1
      exact ⟨rfl, rfl⟩
    | alloc hty hnk hso hal =>
      cases hal with
      | zero hw hw0 hbo hfa hfp hfz hfd' hcl =>
        obtain ⟨hst1, -, -⟩ := St.claim_eq hcl
        subst hst1
        exact ⟨rfl, rfl⟩
      | bulk hw hw0 hbo hfa hfp hfd' hexp hlin hao hcl =>
        obtain ⟨hst1, -, -⟩ := St.claim_eq hcl
        subst hst1
        exact ⟨rfl, rfl⟩
  | store hs hagg hloc hno hstep =>
    cases stepStore_spec hstep with
    | @zero w p z rest1 rest2 st0 st1 stA hty hw hw0 hbo hfp hcl hsk hclz hzf hzl hfz =>
      obtain ⟨hst0, -, -⟩ := St.claim_eq hcl
      obtain ⟨hstA, -, -⟩ := St.claim_eq hclz
      have h1 := skipFresh_fz (fx := fx) st0 rest1
      have h2 := skipFresh_ints (fx := fx) st0 rest1
      rw [hsk] at h1 h2
      subst hst0 hstA
      exact ⟨h1, h2⟩
    | @bulk w p a exp rest1 rest2 st0 st1 hty hw hw0 hbo hfp hcl hsk hexp hlin hao =>
      obtain ⟨hst0, -, -⟩ := St.claim_eq hcl
      have h1 := skipFresh_fz (fx := fx) st0 rest1
      have h2 := skipFresh_ints (fx := fx) st0 rest1
      rw [hsk] at h1 h2
      subst hst0
      exact ⟨h1, h2⟩
    | @leaves w linit st'' rest' hty hw hw0 hsl hbase hleaf hm =>
      obtain ⟨⟨O, rfl, -, -⟩, -⟩ := matchLeaves_state _ _ _ _ _ _ _ _ hm
      exact ⟨rfl, rfl⟩
  | call hs hps hstep =>
    obtain ⟨args', hbo, rfl, -⟩ := stepCall_spec hstep
    exact ⟨rfl, rfl⟩
  | keep hcp hk =>
    obtain ⟨-, -, rest0, hbo, rfl, rfl⟩ := keep_spec hk
    exact ⟨rfl, rfl⟩

theorem stmt_fz {fx : Fx} {st st' : St} {s : HStmt} {bo rest : List HStmt} (h : StmtSpec fx st s bo st' rest) :
    st'.fz = st.fz := (stmt_fz_ints h).1

theorem stmt_ints {fx : Fx} {st st' : St} {s : HStmt} {bo rest : List HStmt} (h : StmtSpec fx st s bo st' rest) :
    st'.ints = st.ints := (stmt_fz_ints h).2

/-! ## The blocks, one after the other -/

theorem St.Ext.ids {st st' : St} (h : st.Ext st') {x : Nat} (hx : x ∈ st.ids) : x ∈ st'.ids := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨q, h.owned q hq, rfl⟩

/-- The forms recorded for the blocks walked: distinct keys, ids the walk took. -/
def EndsOk (st : St) (E : Ends) : Prop :=
  ∀ k e, E.lookup k = some e → (e.lin.map (·.1)).Nodup ∧ ∀ x, (e.lin.lookup x).isSome = true → x ∈ st.ids

theorem EndsOk.ext {st st' : St} {E : Ends} (h : EndsOk st E) (he : st.Ext st') : EndsOk st' E :=
  fun k e hk => ⟨(h k e hk).1, fun x hx => he.ids ((h k e hk).2 x hx)⟩

/-- A block starts with some forms, the frozen ids it fixes and no reference made in it yet. -/
theorem Good.with_start {fx : Fx} {st : St} (hg : Good fx st) {l : List (Nat × Lin)} {fz loc ints : List Nat}
    (hnd : (l.map (·.1)).Nodup) (hown : ∀ x, (l.lookup x).isSome = true → x ∈ st.ids)
    (hfz : ∀ q ∈ fz, fx.fresh q = false) : Good fx { st with lin := l, loc := loc, fz := fz, ints := ints } where
  final := hg.final.congr rfl rfl rfl rfl
  linOwned := hown
  linND := hnd
  fzFresh := hfz

theorem St.Ext.with_start (st : St) (l : List (Nat × Lin)) (fz loc ints : List Nat) :
    st.Ext { st with lin := l, loc := loc, fz := fz, ints := ints } :=
  St.Ext.of_eq rfl rfl rfl (fun _ h => h)

theorem stableLin_nodup (fz : List Nat) {l : List (Nat × Lin)} (h : (l.map (·.1)).Nodup) : ((stableLin fz l).map (·.1)).Nodup :=
  h.sublist (List.Sublist.map _ (List.filter_sublist ..))

theorem stableLin_isSome (fz : List Nat) {l : List (Nat × Lin)} {x : Nat} (h : ((stableLin fz l).lookup x).isSome = true) :
    (l.lookup x).isSome = true := by
  unfold stableLin at h
  induction l with
  | nil => simp [List.filter] at h
  | cons a l ih =>
    obtain ⟨k, v⟩ := a
    by_cases hx : x = k
    · subst hx; simp [List.lookup]
    · have hx' : (x == k) = false := by simp [hx]
      simp only [List.lookup, hx', Bool.false_eq_true, ite_false]
      simp only [List.filter] at h
      split at h
      · simp only [List.lookup, hx', Bool.false_eq_true, ite_false] at h
        exact ih h
      · exact ih h

/-- A form a block starts with is stable for the ids it freezes. -/
theorem stableLin_stable (fz : List Nat) {l : List (Nat × Lin)} {k : Nat} {f : Lin} (h : (stableLin fz l).lookup k = some f) :
    f.stable fz = true := by
  unfold stableLin at h
  induction l with
  | nil => simp [List.filter] at h
  | cons a l ih =>
    obtain ⟨k₀, v⟩ := a
    simp only [List.filter] at h
    split at h
    · next hv =>
      by_cases hk : k = k₀
      · subst hk
        simp only [List.lookup, beq_self_eq_true, ite_true, Option.some.injEq] at h
        subst h
        exact hv
      · have hkb : (k == k₀) = false := by simp [hk]
        simp only [List.lookup, hkb, Bool.false_eq_true, ite_false] at h
        exact ih h
    · exact ih h

/-- A key the check carries into a block is a key of the walk's tables, and its indices are frozen there: whatever the final state's
    tables hold for it. -/
theorem locKeyOk_spec {fx : Fx} {fz : List Nat} {st S : St} {x : Nat} (h : locKeyOk fz st x = true) (he : st.Ext S) (hF : Final fx S) :
    (∀ o, S.org.lookup x = some o → ∀ y ∈ o.dyn, y.1 ∈ fz) ∧ (∀ ty o, S.agg.lookup x = some (ty, o) → ∀ y ∈ o.dyn, y.1 ∈ fz) := by
  unfold locKeyOk at h
  rcases ho : st.org.lookup x with _ | o0
  · rcases ha : st.agg.lookup x with _ | a
    · simp [ho, ha] at h
    · simp only [ho, ha] at h
      have hSa := he.agg x a ha
      refine ⟨fun o hoS => ?_, fun ty o hoS y hy => ?_⟩
      · have h2 := (hF.disjOrg x (by rw [hoS]; rfl)).2
        simp [hSa] at h2
      · rw [hSa] at hoS
        obtain rfl := Option.some.inj hoS
        exact List.contains_iff_mem.mp (List.all_eq_true.mp h y hy)
  · simp only [ho] at h
    have hS := he.org x o0 ho
    refine ⟨fun o hoS y hy => ?_, fun ty o hoS => ?_⟩
    · rw [hS] at hoS
      obtain rfl := Option.some.inj hoS
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h y hy)
    · have h2 := (hF.disjOrg x (by rw [hS]; rfl)).2
      simp [hoS] at h2

/-- The frozen ids of a block are ids of the input. -/
theorem fzOf_fresh {fx : Fx} (hfxf : ∀ x, fx.fresh x = !fx.f.ids.contains x) (hrp : ∀ p ∈ fx.refParams, fx.fresh p = false)
    (b : HBlock) : ∀ q ∈ fzOf fx b, fx.fresh q = false := by
  intro q hq
  simp only [fzOf, List.mem_append, List.mem_filter] at hq
  rcases hq with hq | ⟨hq, -⟩
  · exact hrp q hq
  · rw [hfxf q]
    simp [List.contains_iff_mem, hq]

/-- The blocks walked one after the other: every stage is `Good`; a block starts with the forms and references its dominator left that
    its frozen ids allow, and what it started and ended with is recorded under its id. -/
theorem walkBlocks_spec {fx : Fx} {idom : Nat → Option Nat} (hfxf : ∀ x, fx.fresh x = !fx.f.ids.contains x) :
    ∀ (pairs : List (HBlock × HBlock)) (st S : St) (E E' : Ends), walkBlocks fx idom st E pairs = .ok (S, E') →
      Good fx st → EndsOk st E → (∀ pr ∈ pairs, ∀ s ∈ pr.1.body, ∀ d ∈ s.dsts, DstOk fx d.1) →
      (∀ pr ∈ pairs, ∀ φ ∈ pr.1.phis, fx.fresh φ.dst = false) →
      (pairs.map (·.1.id)).Nodup → (∀ pr ∈ pairs, E.lookup pr.1.id = none) →
      Good fx S ∧ st.Ext S ∧ EndsOk S E' ∧ (∀ k l, E.lookup k = some l → E'.lookup k = some l) ∧
      (∀ k l, E'.lookup k = some l → E.lookup k = some l ∨ ∃ pr ∈ pairs, pr.1.id = k) ∧
      ∀ pr ∈ pairs, ∃ st_in st_out, Good fx st_in ∧ Good fx st_out ∧ st_in.Ext S ∧ st_out.Ext S ∧
        walkBody fx { st_in with fz := fzStart fx pr.1 } pr.1.body pr.2.body = .ok (st_out, []) ∧
        E'.lookup pr.1.id = some ⟨st_in.lin, st_in.loc, st_out.lin, st_out.loc⟩ ∧
        (idom pr.1.id = none → st_in.lin = [] ∧ st_in.loc = []) ∧
        (∀ k l, st_in.lin.lookup k = some l → l.stable (fzOf fx pr.1) = true) ∧
        st_in.fz = fzOf fx pr.1 ∧ st_in.ints = [] ∧
        ∀ x ∈ st_in.loc, (∀ o, S.org.lookup x = some o → ∀ y ∈ o.dyn, y.1 ∈ st_in.fz) ∧
          (∀ ty o, S.agg.lookup x = some (ty, o) → ∀ y ∈ o.dyn, y.1 ∈ st_in.fz)
  | [], st, S, E, E', h, hg, hE, _, _, _, _ => by
    simp only [walkBlocks, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hg, St.Ext.refl _, hE, fun _ _ h => h, fun k l h => .inl h, fun pr hpr => by simp at hpr⟩
  | (b, b') :: rest, st, S, E, E', h, hg, hE, hds, hphi, hnd, hnew => by
    unfold walkBlocks at h
    cases hl : startOf fx st idom E b with
    | error e => rw [hl] at h; cases h
    | ok res =>
      obtain ⟨l₀, loc₀⟩ := res
      rw [hl] at h
      dsimp only at h
      have hl₀ : (idom b.id = none → l₀ = [] ∧ loc₀ = []) ∧
          ∀ p, idom b.id = some p → ∃ ep, E.lookup p = some ep ∧ l₀ = stableLin (fzOf fx b) ep.lin ∧
            loc₀ = ep.loc.filter (locKeyOk (fzOf fx b) st) := by
        unfold startOf at hl
        split at hl
        · next hi =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hl
          exact ⟨fun _ => ⟨hl.1.symm, hl.2.symm⟩, fun p hp => by rw [hi] at hp; cases hp⟩
        · next p hi =>
          split at hl
          · next ep hp =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hl
            refine ⟨fun h => absurd h (by rw [hi]; simp), fun q hq => ?_⟩
            rw [hi] at hq
            have hqp : p = q := Option.some.inj hq
            subst hqp
            exact ⟨ep, hp, hl.1.symm, hl.2.symm⟩
          · cases hl
      have hl₁good : (l₀.map (·.1)).Nodup ∧ ∀ x, (l₀.lookup x).isSome = true → x ∈ st.ids := by
        cases hi : idom b.id with
        | none => rw [(hl₀.1 hi).1]; exact ⟨List.nodup_nil, fun x hx => by simp at hx⟩
        | some p =>
          obtain ⟨ep, hep, hl, -⟩ := hl₀.2 p hi
          subst hl
          exact ⟨stableLin_nodup _ (hE p ep hep).1, fun x hx => (hE p ep hep).2 x (stableLin_isSome _ hx)⟩
      have hl₂ : ∀ k l, l₀.lookup k = some l → l.stable (fzOf fx b) = true := by
        cases hi : idom b.id with
        | none => intro k l hk; rw [(hl₀.1 hi).1] at hk; simp [List.lookup] at hk
        | some p =>
          obtain ⟨ep, hep, hl, -⟩ := hl₀.2 p hi
          subst hl
          exact fun k l hk => stableLin_stable _ hk
      cases hw : walkBody fx { st with lin := l₀, loc := loc₀, fz := fzStart fx b, ints := [] } b.body b'.body with
      | error e => rw [hw] at h; cases h
      | ok res =>
        obtain ⟨st1, bo⟩ := res
        rw [hw] at h
        dsimp only at h
        by_cases hbo : bo.isEmpty = true
        · rw [if_pos hbo] at h
          have hbo' : bo = [] := List.isEmpty_iff.mp hbo
          subst hbo'
          have hg0 : Good fx { st with lin := l₀, loc := loc₀, fz := fzOf fx b, ints := [] } :=
            hg.with_start hl₁good.1 hl₁good.2 (fzOf_fresh hfxf hg.final.paramsFresh b)
          have hgw : Good fx { st with lin := l₀, loc := loc₀, fz := fzStart fx b, ints := [] } :=
            hg.with_start hl₁good.1 hl₁good.2 fun q hq => by
              rcases List.mem_append.mp hq with hq | hq
              · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hq
                exact hphi (b, b') (List.mem_cons_self ..) φ hφ
              · exact fzOf_fresh hfxf hg.final.paramsFresh b q hq
          obtain ⟨hg1, he1⟩ := walkBody_good b.body _ b'.body st1 [] hw hgw
            (fun s hs => hds (b, b') (List.mem_cons_self ..) s hs)
          have hE1 : EndsOk st1 ((b.id, ⟨l₀, loc₀, st1.lin, st1.loc⟩) :: E) := by
            intro k e hk
            by_cases hkb : k = b.id
            · subst hkb
              simp only [List.lookup, beq_self_eq_true, ite_true, Option.some.injEq] at hk
              subst hk
              exact ⟨hg1.linND, hg1.linOwned⟩
            · have hkb' : (k == b.id) = false := by simp [hkb]
              simp only [List.lookup, hkb'] at hk
              exact ⟨(hE k e hk).1, fun x hx => ((St.Ext.with_start st l₀ (fzStart fx b) loc₀ []).trans he1).ids ((hE k e hk).2 x hx)⟩
          obtain ⟨hgS, heS, hES, hpers, hkeys, hall⟩ := walkBlocks_spec hfxf rest st1 S ((b.id, ⟨l₀, loc₀, st1.lin, st1.loc⟩) :: E) E' h hg1 hE1
            (fun pr hpr => hds pr (List.mem_cons_of_mem _ hpr)) (fun pr hpr => hphi pr (List.mem_cons_of_mem _ hpr))
            (List.nodup_cons.mp hnd).2
            (fun pr hpr => by
              have hne : pr.1.id ≠ b.id := fun he => (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨pr, hpr, he⟩)
              have hne' : (pr.1.id == b.id) = false := by simp [hne]
              simp only [List.lookup, hne']
              exact hnew pr (List.mem_cons_of_mem _ hpr))
          have hext : st.Ext S := (St.Ext.with_start st l₀ (fzStart fx b) loc₀ []).trans (he1.trans heS)
          refine ⟨hgS, hext, hES, fun k l hk => hpers k l ?_, fun k l hk => ?_, fun pr hpr => ?_⟩
          · by_cases hkb : k = b.id
            · subst hkb
              rw [hnew (b, b') (List.mem_cons_self ..)] at hk
              cases hk
            · have hkb' : (k == b.id) = false := by simp [hkb]
              simp only [List.lookup, hkb']
              exact hk
          · rcases hkeys k l hk with h1 | ⟨pr, hpr, hk'⟩
            · by_cases hkb : k = b.id
              · exact .inr ⟨(b, b'), List.mem_cons_self .., hkb.symm⟩
              · have hkb' : (k == b.id) = false := by simp [hkb]
                simp only [List.lookup, hkb'] at h1
                exact .inl h1
            · exact .inr ⟨pr, List.mem_cons_of_mem _ hpr, hk'⟩
          · rcases List.mem_cons.mp hpr with rfl | hpr
            · refine ⟨{ st with lin := l₀, loc := loc₀, fz := fzOf fx b, ints := [] }, st1, hg0, hg1,
                (St.Ext.of_eq (st := { st with lin := l₀, loc := loc₀, fz := fzOf fx b, ints := [] })
                  (st' := { st with lin := l₀, loc := loc₀, fz := fzStart fx b, ints := [] }) rfl rfl rfl fun _ h => h).trans
                  (he1.trans heS), heS, hw,
                hpers b.id _ (by simp [List.lookup]), hl₀.1, hl₂, rfl, rfl, fun x hx => ?_⟩
              obtain ⟨p, hi⟩ : ∃ p, idom b.id = some p := by
                cases hi : idom b.id with
                | none =>
                  have := (hl₀.1 hi).2
                  simp only [this] at hx
                  cases hx
                | some p => exact ⟨p, rfl⟩
              obtain ⟨ep, -, -, hloc⟩ := hl₀.2 p hi
              have hx' : x ∈ loc₀ := hx
              rw [hloc, List.mem_filter] at hx'
              exact locKeyOk_spec hx'.2 hext hgS.final
            · exact hall pr hpr
        · rw [if_neg hbo] at h
          cases h

end Fe.Sonatina.Stage3.Place.ConstData
