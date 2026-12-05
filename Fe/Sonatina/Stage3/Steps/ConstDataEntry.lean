import Fe.Sonatina.Stage3.Steps.ConstDataBlock

/-!
# A changed function's entry (`s3/constdata`, stage 3)

The output's parameters are the input's, a `constref` one an `i256` (`paramOut`).  A call that relates its arguments by `ArgsRel`
(a `constref` parameter by `ConstRel`, every other by `ValRel`) binds the parameters of both functions, and `Inv.entry` is the relation
at the function's first block.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-! ## Parameters of the function -/

theorem hPre_decls_nodup {f : HFunc} (h : hPre f = true) : (f.decls.map (·.1)).Nodup := by
  unfold H.HFunc.decls
  rw [declTypes_keys]
  exact Steps.UniqueDefs.of_ssa (hPre_ssa h)

/-- The ids of the parameters are distinct, and no statement's result is one. -/
theorem hPre_params {f : HFunc} (h : hPre f = true) :
    (f.params.map (·.1)).Nodup ∧ ∀ blk ∈ f.blocks, ∀ s ∈ blk.body, ∀ d ∈ s.dsts, ∀ p ∈ f.params, d.1 ≠ p.1 := by
  have hnd := hPre_decls_nodup h
  simp only [H.HFunc.decls, H.Parse.declTypes, List.map_append] at hnd
  rw [List.nodup_append] at hnd
  refine ⟨hnd.1, fun blk hb s hs d hd p hp hdp => ?_⟩
  refine hnd.2.2 p.1 (List.mem_map_of_mem hp) d.1 (List.mem_map_of_mem ?_) hdp.symm
  refine List.mem_flatMap.mpr ⟨blk, hb, List.mem_append.mpr (.inr ?_)⟩
  exact List.mem_flatMap.mpr ⟨s, hs, hd⟩

/-- No phi's result is a parameter's id. -/
theorem hPre_params_phis {f : HFunc} (h : hPre f = true) :
    ∀ blk ∈ f.blocks, ∀ φ ∈ blk.phis, ∀ p ∈ f.params, φ.dst ≠ p.1 := by
  have hnd := hPre_decls_nodup h
  simp only [H.HFunc.decls, H.Parse.declTypes, List.map_append] at hnd
  rw [List.nodup_append] at hnd
  intro blk hb φ hφ p hp hdp
  refine hnd.2.2 p.1 (List.mem_map_of_mem hp) φ.dst (List.mem_map.mpr ⟨(φ.dst, φ.ty), ?_, rfl⟩) hdp.symm
  refine List.mem_flatMap.mpr ⟨blk, hb, List.mem_append.mpr (.inl ?_)⟩
  exact List.mem_map.mpr ⟨φ, hφ, rfl⟩

/-- A block's phis and statements bind distinct ids. -/
theorem hPre_blockDefs_nodup {f : HFunc} (h : hPre f = true) : ∀ blk ∈ f.blocks, (blockDefs blk).Nodup := by
  have hnd := hPre_decls_nodup h
  simp only [H.HFunc.decls, H.Parse.declTypes, List.map_append, List.map_flatMap] at hnd
  intro blk hb
  have h2 := (List.nodup_append.mp hnd).2.1
  rw [List.nodup_flatMap] at h2
  simpa [blockDefs, List.map_append, List.map_map, Function.comp_def, List.map_flatMap] using h2.1 blk hb

theorem mem_refParams {f : HFunc} {x : Nat} : x ∈ (org0Of f).map (·.1) ↔ ∃ t, (x, Ty.constRef t) ∈ f.params := by
  unfold org0Of
  simp only [List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨o, ⟨⟨p, T⟩, hp, ho⟩, rfl⟩
    cases T with
    | constRef t =>
      simp only [Option.some.injEq] at ho
      subst ho
      exact ⟨t, hp⟩
    | _ => simp at ho
  · rintro ⟨t, ht⟩
    exact ⟨_, ⟨(x, .constRef t), ht, rfl⟩, rfl⟩

/-! ## Binding the parameters of the two functions -/

theorem foldl_zip_ids {ds ds' : List (Nat × Ty)} (h : ds.map (·.1) = ds'.map (·.1)) (vs : List H.Val) (e : HEnv) :
    (ds'.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e = (ds.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e := by
  induction ds generalizing ds' vs e with
  | nil => cases ds' with
    | nil => rfl
    | cons => simp at h
  | cons d ds ih =>
    cases ds' with
    | nil => simp at h
    | cons d' ds' =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases vs with
      | nil => rfl
      | cons v vs =>
        simp only [List.zip_cons_cons, List.foldl_cons, h.1]
        exact ih h.2 vs _

theorem ArgsRel.length {c' c : H.Ctx} {ρ : InjW} :
    ∀ {ps : List Ty} {vs' vs : List H.Val}, ArgsRel c' c ρ ps vs' vs → vs'.length = ps.length ∧ vs.length = ps.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | [], [], _ :: _, h => by simp [ArgsRel] at h
  | [], _ :: _, _, h => by simp [ArgsRel] at h
  | _ :: _, [], _, h => by simp [ArgsRel] at h
  | _ :: _, _ :: _, [], h => by simp [ArgsRel] at h
  | _ :: ps, _ :: vs', _ :: vs, h => by
    have := ArgsRel.length h.2
    simp [this.1, this.2]

theorem entry_get (c' c : H.Ctx) (ρ : InjW) : ∀ (ps : List (Nat × Ty)) (vs' vs : List H.Val) (e' e : HEnv),
    ArgsRel c' c ρ (ps.map (·.2)) vs' vs → (ps.map (·.1)).Nodup → ∀ x T, (x, T) ∈ ps →
    ∃ v' v, ((ps.zip vs').foldl (fun env (d, v) => env.insert d.1 v) e')[x]? = some v' ∧
      ((ps.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e)[x]? = some v ∧ ArgRel c' c ρ T v' v
  | [], _, _, _, _, _, _, x, T, h => by simp at h
  | (p, U) :: ps, vs', vs, e', e, hr, hnd, x, T, hmem => by
    cases vs' with
    | nil => simp [ArgsRel] at hr
    | cons v' vs' =>
      cases vs with
      | nil => simp [ArgsRel] at hr
      | cons v vs =>
        simp only [List.map_cons, ArgsRel] at hr
        obtain ⟨h1, h2⟩ := hr
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.zip_cons_cons, List.foldl_cons]
        rcases List.mem_cons.mp hmem with h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨v', v, ?_, ?_, h1⟩
          · rw [foldl_insert_other hnd.1 (e'.insert x v')]
            simp
          · rw [foldl_insert_other hnd.1 (e.insert x v)]
            simp
        · exact entry_get c' c ρ ps vs' vs (e'.insert p v') (e.insert p v) h2 hnd.2 x T h

/-- Binding the arguments to the input's parameters, given the output binds its (`constref` ones `i256`). -/
theorem bind_entry {c' c : H.Ctx} (hs : c'.structs = c.structs) {ρ : InjW} {ps : List (Nat × Ty)} {vs' vs : List H.Val}
    (hr : ArgsRel c' c ρ (ps.map (·.2)) vs' vs) {env' : HEnv}
    (hb' : H.bindVals c'.structs {} (ps.map fun q => (q.1, paramOut q.2)) vs' = some env') :
    ∃ env, H.bindVals c.structs {} ps vs = some env := by
  have hlen := ArgsRel.length hr
  have key : ∀ (ps : List (Nat × Ty)) (vs' vs : List H.Val), ArgsRel c' c ρ (ps.map (·.2)) vs' vs →
      (((ps.map fun q => (q.1, paramOut q.2)).zip vs').all fun (d, v) => v.fitsIn c'.structs d.2) = true →
      ((ps.zip vs).all fun (d, v) => v.fitsIn c.structs d.2) = true := by
    intro ps
    induction ps with
    | nil => intro vs' vs _ _; rfl
    | cons q ps ih =>
      intro vs' vs hr hall
      cases vs' with
      | nil => simp [ArgsRel] at hr
      | cons v' vs' =>
        cases vs with
        | nil => simp [ArgsRel] at hr
        | cons v vs =>
          simp only [List.map_cons, ArgsRel] at hr
          simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall ⊢
          refine ⟨?_, ih vs' vs hr.2 hall.2⟩
          obtain ⟨p, T⟩ := q
          cases T with
          | constRef t =>
            obtain ⟨g, P, addr, rfl, rfl, -⟩ := hr.1
            simp [Val.fitsIn]
          | _ =>
            have := hr.1
            simp only [ArgRel] at this
            have h1 := hall.1
            simp only [paramOut] at h1
            rw [ValRel.fitsIn_eq c'.structs this] at h1
            rw [← hs]
            exact h1
  unfold H.bindVals at hb' ⊢
  split at hb'
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [if_pos]
    · exact ⟨_, rfl⟩
    · simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨?_, key ps vs' vs hr hc.2⟩
      simp only [List.length_map] at hc
      rw [hlen.2]
      exact (by rw [← hlen.1]; exact hc.1.symm ▸ rfl)
  · cases hb'


theorem bindVals_eq_fold {structs : List (String × List Ty)} {e e₁ : HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs e ds vs = some e₁) : (ds.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e = e₁ := by
  unfold H.bindVals at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem ArgRel.valRel {c' c : H.Ctx} {ρ : InjW} {T : Ty} {v' v : H.Val} (h : ArgRel c' c ρ T v' v) (hne : ∀ t, T ≠ .constRef t) :
    ValRel ρ.inj v' v := by
  cases T <;> first | exact h | exact absurd rfl (hne _)

/-- The relation at a changed function's entry: both functions have bound their parameters to the call's arguments. -/
theorem Inv.entry {fx : Fx} {c' c : H.Ctx} {S st₀ : St} {f : HFunc} (hlin₀ : st₀.lin = []) (hloc₀ : st₀.loc = [])
    (hfz₀ : ∀ p ∈ fx.refParams, p ∈ st₀.fz) (hfx : fx.f = f) (hfresh : ∀ x, fx.fresh x = !f.ids.contains x)
    (hrefs : fx.refParams = (org0Of f).map (·.1)) (hP : hPre f = true) (hF : Final fx S)
    (horg : ∀ p o, S.org.lookup p = some o → p ∈ fx.refParams →
      ∃ t, (p, Ty.constRef t) ∈ f.params ∧ o.ty = t ∧ o.root = .param p ∧ o.exp = .ok ⟨none, 0, [(p, 1)]⟩ ∧ o.pin = none)
    {ρ : InjW} {σ' σ : H.State} (hst : StRelW ρ σ' σ) {vs' vs : List H.Val}
    (hr : ArgsRel c' c ρ (f.params.map (·.2)) vs' vs) {env' env : HEnv}
    (hb' : H.bindVals c'.structs {} (f.params.map fun q => (q.1, paramOut q.2)) vs' = some env')
    (hb : H.bindVals c.structs {} f.params vs = some env) : Inv fx c' c S st₀ ρ env' env σ' σ := by
  obtain ⟨hpnd, hpd⟩ := hPre_params hP
  have hmap : (f.params.map fun q => (q.1, paramOut q.2)).map (·.1) = f.params.map (·.1) := by
    simp [List.map_map, Function.comp_def]
  have hf1 := bindVals_eq_fold hb'
  rw [foldl_zip_ids hmap.symm] at hf1
  have hf2 := bindVals_eq_fold hb
  have hget : ∀ x T, (x, T) ∈ f.params → ∃ v' v, env'[x]? = some v' ∧ env[x]? = some v ∧ ArgRel c' c ρ T v' v := by
    intro x T hmem
    obtain ⟨v', v, h1, h2, h3⟩ := entry_get c' c ρ f.params vs' vs {} {} hr hpnd x T hmem
    exact ⟨v', v, by rw [← hf1]; exact h1, by rw [← hf2]; exact h2, h3⟩
  have hout : ∀ x, x ∉ f.params.map (·.1) → env'[x]? = none := by
    intro x hx
    rw [bindVals_other hb' (by rw [hmap]; exact hx)]
    simp
  have hin' : ∀ x, x ∉ f.params.map (·.1) → env[x]? = none := by
    intro x hx
    rw [bindVals_other hb hx]
    simp
  have hin : ∀ x v', env'[x]? = some v' → ∃ T, (x, T) ∈ f.params := by
    intro x v' hx
    by_contra hno
    have : x ∉ f.params.map (·.1) := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact hno ⟨p.2, hp⟩
    rw [hout x this] at hx
    cases hx
  have hin2 : ∀ x v, env[x]? = some v → ∃ T, (x, T) ∈ f.params := by
    intro x v hx
    by_contra hno
    have : x ∉ f.params.map (·.1) := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact hno ⟨p.2, hp⟩
    rw [hin' x this] at hx
    cases hx
  have hstmt : ∀ x, S.erased x → x ∉ fx.refParams → x ∉ f.params.map (·.1) := by
    intro x hx hxr hm
    obtain ⟨blk, hb₀, s, hs, d, hd, rfl⟩ := hF.keysStmt x hx hxr
    rw [hfx] at hb₀
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hm
    exact hpd blk hb₀ s hs d hd p hp hpx.symm
  have hrefmem : ∀ x, x ∈ fx.refParams → ∃ t, (x, Ty.constRef t) ∈ f.params := fun x hx => by
    rw [hrefs] at hx
    exact mem_refParams.mp hx
  refine ⟨hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x v' hx hfr hxr
    obtain ⟨T, hT⟩ := hin x v' hx
    obtain ⟨v'', v, h1, h2, h3⟩ := hget x T hT
    rw [hx] at h1
    cases h1
    refine ⟨v, h2, h3.valRel fun t ht => hxr ?_⟩
    subst ht
    rw [hrefs]
    exact mem_refParams.mpr ⟨t, hT⟩
  · intro x hx hxr
    exact hout x (hstmt x hx hxr)
  · intro x op hop v' hv'
    obtain ⟨y, rfl⟩ := hF.subVar x op hop
    exfalso
    obtain ⟨T, hT⟩ := hin y v' hv'
    have hown := hF.ownedFresh y (List.mem_map_of_mem (f := (·.1)) (hF.subTagged x y hop))
    have hy : y ∈ f.ids := by
      simp only [H.HFunc.ids, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨(y, T), hT, rfl⟩)
    rw [hfresh] at hown
    simp [hy] at hown
  · intro x o ho hg v hv
    obtain ⟨T, hT⟩ := hin2 x v hv
    have hxr : x ∈ fx.refParams := by
      by_contra hxr
      exact hstmt x (Or.inl (by simp [ho])) hxr (List.mem_map.mpr ⟨(x, T), hT, rfl⟩)
    obtain ⟨t, ht, hty, hroot, hexp, hpin⟩ := horg x o ho hxr
    obtain ⟨v', v₁, h1, h2, g, P, addr, rfl, rfl, hcr⟩ := hget x (.constRef t) ht
    rw [hv] at h2
    cases h2
    refine ⟨g, P, by rw [hty], ?_, (fun p tl hp => by rw [hpin] at hp; cases hp), fun l hl => ?_⟩
    · intro g0 h
      rw [hroot] at h
      cases h
    rw [hexp] at hl
    cases hl
    rw [hty]
    have : Lin.val c' σ' env' ⟨none, 0, [(x, 1)]⟩ = addr := by
      simp only [Lin.val, Lin.eval, wordOf, h1, H.State.word, H.Val.word, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      simp
      exact hcr.1
    rw [this]
    exact hcr
  · intro x ty o ho hg v hv
    exfalso
    obtain ⟨T, hT⟩ := hin2 x v hv
    have hxr : x ∈ fx.refParams := by
      by_contra hxr
      exact hstmt x (Or.inr (Or.inr (by simp [ho]))) hxr (List.mem_map.mpr ⟨(x, T), hT, rfl⟩)
    have h3 := (hF.disjOrg x (hF.paramsOrg x hxr)).2
    simp [ho] at h3
  · exact ⟨fun k l hl => by simp [hlin₀] at hl, fun k l hl => by simp [hlin₀] at hl, fun k hk => by simp [hlin₀] at hk,
      fun p hp => by
        obtain ⟨t, ht⟩ := hrefmem p (by simpa using hp)
        obtain ⟨v', v, h1, -, g, P, addr, -, rfl, hcr⟩ := hget p (.constRef t) ht
        exact ⟨addr, h1, hcr.1⟩, hfz₀⟩
  · intro x w hx hfr hxr hn
    obtain ⟨T, hT⟩ := hin2 x w hx
    obtain ⟨v', v, h1, h2, h3⟩ := hget x T hT
    rw [hx] at h2
    cases h2
    refine ⟨v', h1, h3.valRel fun t ht => hxr ?_⟩
    subst ht
    rw [hrefs]
    exact mem_refParams.mpr ⟨t, hT⟩
  · intro x hx
    rw [hloc₀] at hx
    cases hx

end Fe.Sonatina.Stage3.Place.ConstData
