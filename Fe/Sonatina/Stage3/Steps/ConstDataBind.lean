import Fe.Sonatina.Stage3.Steps.ConstDataInv

/-!
# Binding in both runs (`s3/constdata`, stage 3)

What `bindVals` does to an environment, and what binding related values (the output's and the input's, or the output's alone, or the
input's alone) keeps of `Inv`.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## `bindVals` -/

theorem foldl_insert_other {ds : List (Nat × Ty)} {vs : List H.Val} {x : Nat} (hx : x ∉ ds.map (·.1)) :
    ∀ (e : HEnv), ((ds.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e)[x]? = e[x]? := by
  induction ds generalizing vs with
  | nil => intro e; cases vs <;> rfl
  | cons d ds ih =>
    intro e
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [ih hx.2, insert_get, if_neg (Ne.symm hx.1)]

theorem bindVals_other {structs : List (String × List Ty)} {e e₁ : HEnv} {ds : List (Nat × Ty)} {vs : List H.Val} {x : Nat}
    (h : H.bindVals structs e ds vs = some e₁) (hx : x ∉ ds.map (·.1)) : e₁[x]? = e[x]? := by
  unfold H.bindVals at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact foldl_insert_other hx e
  · cases h

/-- Binding related values keeps the output's values of the ids it does not bind related to the input's, and relates its own. -/
theorem foldl_insert_relOn {P : Nat → Prop} {ρ : Inj} {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel ρ) vs' vs) :
    ∀ (ds : List (Nat × Ty)) {e' e : HEnv}, (∀ x v', e'[x]? = some v' → P x → ∃ w, e[x]? = some w ∧ ValRel ρ v' w) →
      ∀ x v', ((ds.zip vs').foldl (fun env (d, v) => env.insert d.1 v) e')[x]? = some v' → P x →
        ∃ w, ((ds.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e)[x]? = some w ∧ ValRel ρ v' w := by
  induction hv with
  | nil => intro ds e' e he; cases ds <;> exact he
  | cons h _ ih =>
    intro ds e' e he
    cases ds with
    | nil => exact he
    | cons d ds =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      refine ih ds ?_
      intro x v' hx hP
      by_cases hk : d.1 = x
      · rw [insert_get, if_pos hk] at hx
        cases hx
        exact ⟨_, by rw [insert_get, if_pos hk], h⟩
      · rw [insert_get, if_neg hk] at hx
        obtain ⟨w, hw, hr⟩ := he x v' hx hP
        exact ⟨w, by rw [insert_get, if_neg hk]; exact hw, hr⟩

theorem bindVals_relOn {structs : List (String × List Ty)} {P : Nat → Prop} {ρ : Inj} {e' e e₁' : HEnv}
    (he : ∀ x v', e'[x]? = some v' → P x → ∃ w, e[x]? = some w ∧ ValRel ρ v' w) {ds : List (Nat × Ty)}
    {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel ρ) vs' vs) (h : H.bindVals structs e' ds vs' = some e₁') :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧
      ∀ x v', e₁'[x]? = some v' → P x → ∃ w, e₁[x]? = some w ∧ ValRel ρ v' w := by
  unfold H.bindVals at h ⊢
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [ite_eq_left]
    · exact ⟨_, rfl, foldl_insert_relOn hv ds he⟩
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hc.1.trans hv.length_eq, by rw [← zip_fits_eq structs hv]; exact hc.2⟩
  · cases h


/-- The reverse: binding related values leaves the input's values of the ids it does not bind with an output value related to them,
    and gives the ids it binds one. -/
theorem foldl_insert_relOn_rev {P : Nat → Prop} {ρ : Inj} {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel ρ) vs' vs) :
    ∀ (ds : List (Nat × Ty)) {e' e : HEnv}, (∀ x w, e[x]? = some w → P x → ∃ v', e'[x]? = some v' ∧ ValRel ρ v' w) →
      ∀ x w, ((ds.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e)[x]? = some w → P x →
        ∃ v', ((ds.zip vs').foldl (fun env (d, v) => env.insert d.1 v) e')[x]? = some v' ∧ ValRel ρ v' w := by
  induction hv with
  | nil => intro ds e' e he; cases ds <;> exact he
  | cons h _ ih =>
    intro ds e' e he
    cases ds with
    | nil => exact he
    | cons d ds =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      refine ih ds ?_
      intro x w hx hP
      by_cases hk : d.1 = x
      · rw [insert_get, if_pos hk] at hx
        cases hx
        exact ⟨_, by rw [insert_get, if_pos hk], h⟩
      · rw [insert_get, if_neg hk] at hx
        obtain ⟨v', hv', hr⟩ := he x w hx hP
        exact ⟨v', by rw [insert_get, if_neg hk]; exact hv', hr⟩

theorem bindVals_relOn_rev {structs : List (String × List Ty)} {P : Nat → Prop} {ρ : Inj} {e' e e₁' e₁ : HEnv}
    (he : ∀ x w, e[x]? = some w → P x → ∃ v', e'[x]? = some v' ∧ ValRel ρ v' w) {ds : List (Nat × Ty)}
    {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel ρ) vs' vs) (h' : H.bindVals structs e' ds vs' = some e₁')
    (h : H.bindVals structs e ds vs = some e₁) :
    ∀ x w, e₁[x]? = some w → P x → ∃ v', e₁'[x]? = some v' ∧ ValRel ρ v' w := by
  unfold H.bindVals at h h'
  split at h'
  · split at h
    · simp only [Option.some.injEq] at h h'
      subst h h'
      exact foldl_insert_relOn_rev hv ds he
    · cases h
  · cases h'

/-! ## What the final state says -/

/-- An id the walk may take as a key: an id of the input, defined by a statement of the function. -/
def DstOk (fx : Fx) (d : Nat) : Prop :=
  fx.fresh d = false ∧ ∃ blk ∈ fx.f.blocks, ∃ s ∈ blk.body, ∃ d' ∈ s.dsts, d'.1 = d

structure Final (fx : Fx) (S : St) : Prop where
  ownedFresh : ∀ x ∈ S.ids, fx.fresh x = true
  keysFresh : ∀ x, S.erased x → fx.fresh x = false
  paramsOrg : ∀ p ∈ fx.refParams, (S.org.lookup p).isSome = true
  paramsStatic : ∀ p ∈ fx.refParams, ∀ o, S.org.lookup p = some o → o.dyn = []
  expWithin : ∀ x o l, S.org.lookup x = some o → o.exp = .ok l →
    ∀ t ∈ l.terms, t.1 ∈ fx.refParams ∨ ∃ w, (t.1, w) ∈ o.dyn
  aggWithin : ∀ x ty o l, S.agg.lookup x = some (ty, o) → o.exp = .ok l →
    ∀ t ∈ l.terms, t.1 ∈ fx.refParams ∨ ∃ w, (t.1, w) ∈ o.dyn
  dynOk : ∀ x o, S.org.lookup x = some o → ∀ y ∈ o.dyn, fx.fresh y.1 = false
  aggDynOk : ∀ x ty o, S.agg.lookup x = some (ty, o) → ∀ y ∈ o.dyn, fx.fresh y.1 = false
  expOf : ∀ x o, S.org.lookup x = some o → ∃ st₀, o.exp = expLin fx.cx st₀ o.root o.off o.dyn
  aggExpOf : ∀ x ty o, S.agg.lookup x = some (ty, o) → ∃ st₀, o.exp = expLin fx.cx st₀ o.root o.off o.dyn
  disjOrg : ∀ x, (S.org.lookup x).isSome = true → (S.sub.lookup x).isNone = true ∧ (S.agg.lookup x).isNone = true
  subTagged : ∀ k y, S.sub.lookup k = some (.var y) → (y, k) ∈ S.owned
  ownedND : (S.owned.map (·.1)).Nodup
  paramsFresh : ∀ p ∈ fx.refParams, fx.fresh p = false
  orgData : ∀ x o, S.org.lookup x = some o → Ty.constData fx.cx.structs sizeFuel o.ty = true
  rootOk : ∀ x o, S.org.lookup x = some o → ∀ p, o.root = .param p → p ∈ fx.refParams
  keysStmt : ∀ x, S.erased x → x ∉ fx.refParams → ∃ blk ∈ fx.f.blocks, ∃ s ∈ blk.body, ∃ d ∈ s.dsts, d.1 = x
  aggData : ∀ x ty o, S.agg.lookup x = some (ty, o) → Ty.constData fx.cx.structs sizeFuel ty = true
  subVar : ∀ k op, S.sub.lookup k = some op → ∃ y, op = .var y

/-- What the checker verifies once the whole function is walked: an index of a dynamic reference is a value the output keeps. -/
structure FinalDyn (fx : Fx) (S : St) : Prop where
  dynKept : ∀ x o, S.org.lookup x = some o → ∀ y ∈ o.dyn, ¬ S.erased y.1 ∧ y.1 ∉ fx.refParams
  aggDynKept : ∀ x ty o, S.agg.lookup x = some (ty, o) → ∀ y ∈ o.dyn, ¬ S.erased y.1 ∧ y.1 ∉ fx.refParams

theorem LinInv.of_agree {c' : H.Ctx} {rp fz : List Nat} {σ σ₁ : H.State} {e e₁ : HEnv} {lin : List (Nat × Lin)}
    (hi : LinInv c' rp fz σ e lin) (hk : ∀ k, (lin.lookup k).isSome = true → e₁[k]? = e[k]?)
    (hp : ∀ p ∈ fz, e₁[p]? = e[p]?) (hw : ∀ q ∈ fz, ∀ v, e[q]? = some v → σ₁.word v = σ.word v) :
    LinInv c' rp fz σ₁ e₁ lin where
  ok k l hl v hv := by
    rw [Lin.val_congr (σ := σ) (hi.stable k l hl) hp hw]
    exact hi.ok k l hl v (by rw [← hk k (by simp [hl])]; exact hv)
  stable := hi.stable
  fresh := hi.fresh
  params p hp' := by
    obtain ⟨n, hn, hlt⟩ := hi.params p hp'
    exact ⟨n, by rw [hp p (hi.rpfz p hp')]; exact hn, hlt⟩
  rpfz := hi.rpfz

/-- The word of a kept id is the same in a later state of the output's run: an integer, or a pointer into a block that exists (the
    relation to the input's value says so). -/
theorem Inv.word_stable {fx : Fx} {c' c : H.Ctx} {S st : St} {ρ : InjW} {e' e : HEnv} {σ' σ σ'₁ : H.State}
    (h : Inv fx c' c S st ρ e' e σ' σ) (hext : σ'.Ext σ'₁) {q : Nat} (hq : fx.fresh q = false) :
    ∀ v, e'[q]? = some v → σ'₁.word v = σ'.word v := by
  intro v hv
  by_cases hr : q ∈ fx.refParams
  · obtain ⟨n, hn, -⟩ := h.lin.params q hr
    rw [hn] at hv
    cases hv
    simp [H.State.word, H.Val.word]
  · obtain ⟨v₀, -, hrel⟩ := h.kept q v hv hq hr
    exact hext.word (valRel_inBlocks h.rel hrel)

/-- The relation holds at a larger world and later states of both runs: the forms read reference parameters (integers), ids the
    block does not rebind and the indices of references (kept ids), whose words a run does not change. -/
theorem Inv.world {fx : Fx} {c' c : H.Ctx} {S st : St} {ρ ρ' : InjW} {e' e : HEnv} {σ' σ σ'₁ σ₁ : H.State}
    (h : Inv fx c' c S st ρ e' e σ' σ) (hF : Final fx S) (hfz : ∀ q ∈ st.fz, fx.fresh q = false) (hext : σ'.Ext σ'₁)
    (hle : InjW.le ρ ρ') (hs : StRelW ρ' σ'₁ σ₁) : Inv fx c' c S st ρ' e' e σ'₁ σ₁ where
  rel := hs
  kept x v' hx hf hp := by
    obtain ⟨v, hv, hr⟩ := h.kept x v' hx hf hp
    exact ⟨v, hv, hr.mono hle.inj⟩
  keptRev x v hv hf hp hn := by
    obtain ⟨v', hv', hr⟩ := h.keptRev x v hv hf hp hn
    exact ⟨v', hv', hr.mono hle.inj⟩
  hide := h.hide
  sub x op hop v' hv' := by
    obtain ⟨v, hv, hr⟩ := h.sub x op hop v' hv'
    exact ⟨v, hv, hr.mono hle.inj⟩
  org x o ho hg v hv := by
    obtain ⟨g, P, hvv, hroot, hpin, hrel⟩ := h.org x o ho hg v hv
    refine ⟨g, P, hvv, hroot, hpin.state fun y hy v hv => h.word_stable hext (hF.dynOk x o ho y hy) v hv, fun l hl => ?_⟩
    rw [Lin.val_congr_on (σ := σ') (P := fun q => q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) (hF.expWithin x o l ho hl)
      (fun _ _ => rfl) (fun q hq => ?_)]
    · exact hrel l hl
    · rcases hq with hq | ⟨w, hw⟩
      · exact h.word_stable hext (hF.paramsFresh q hq)
      · exact h.word_stable hext (hF.dynOk x o ho (q, w) hw)
  agg x ty o ho hg v hv := by
    obtain ⟨g, P, init, hroot, hrel, hleaf, hval⟩ := h.agg x ty o ho hg v hv
    refine ⟨g, P, init, hroot, fun l hl => ?_, hleaf, hval⟩
    rw [Lin.val_congr_on (σ := σ') (P := fun q => q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) (hF.aggWithin x ty o l ho hl)
      (fun _ _ => rfl) (fun q hq => ?_)]
    · exact hrel l hl
    · rcases hq with hq | ⟨w, hw⟩
      · exact h.word_stable hext (hF.paramsFresh q hq)
      · exact h.word_stable hext (hF.aggDynOk x ty o ho (q, w) hw)
  lin := h.lin.ext fun q hq => h.word_stable hext (hfz q hq)
  locFz := h.locFz

/-- Both runs bind related values to ids of the input that the pass kept. -/
theorem Inv.bind_both {fx : Fx} {c' c : H.Ctx} {S st : St} {ρ ρ' : InjW} {e' e e'₁ e₁ : HEnv} {σ' σ σ'₁ σ₁ : H.State}
    {ds : List (Nat × Ty)} {vals' vals : List H.Val}
    (hinv : Inv fx c' c S st ρ e' e σ' σ) (hF : Final fx S) (hlk : ∀ k, (st.lin.lookup k).isSome = true → k ∈ S.ids)
    (hstruct : c'.structs = c.structs) (hle : InjW.le ρ ρ') (hst : StRelW ρ' σ'₁ σ₁)
    (hv : List.Forall₂ (ValRel ρ'.inj) vals' vals)
    (hb' : H.bindVals c'.structs e' ds vals' = some e'₁) (hb : H.bindVals c.structs e ds vals = some e₁)
    (hds : ∀ d ∈ ds, fx.fresh d.1 = false ∧ ¬ S.erased d.1) (hfz : ∀ q ∈ st.fz, fx.fresh q = false)
    (hext : σ'.Ext σ'₁) (hfzds : ∀ q ∈ st.fz, q ∉ ds.map (·.1)) : Inv fx c' c S st ρ' e'₁ e₁ σ'₁ σ₁ := by
  have hw := hinv.world hF hfz hext hle hst
  obtain ⟨e₁', hb1, hkept⟩ := bindVals_relOn (P := fun x => fx.fresh x = false ∧ x ∉ fx.refParams) (ρ := ρ'.inj)
    (fun x v' hx hP => hw.kept x v' hx hP.1 hP.2) hv hb'
  rw [hstruct] at hb1
  have he₁ : e₁' = e₁ := by rw [hb1] at hb; exact Option.some.inj hb
  have hnd : ∀ x, S.erased x → x ∉ ds.map (·.1) := by
    intro x hx hxd
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hxd
    exact (hds d hd).2 hx
  have hndf : ∀ x, fx.fresh x = true → x ∉ ds.map (·.1) := by
    intro x hx hxd
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hxd
    rw [(hds d hd).1] at hx
    cases hx
  have hout : ∀ x, S.erased x ∨ fx.fresh x = true → e'₁[x]? = e'[x]? := fun x hx =>
    bindVals_other hb' (hx.elim (hnd x) (hndf x))
  have hin : ∀ x, S.erased x → e₁[x]? = e[x]? := fun x hx => bindVals_other hb (hnd x hx)
  have hpar : ∀ p ∈ fx.refParams, e'₁[p]? = e'[p]? := fun p hp =>
    hout p (.inl (Or.inl (hF.paramsOrg p hp)))
  have hP : ∀ x o, S.org.lookup x = some o → (o.dyn = [] ∨ x ∈ st.loc) → ∀ q,
      (q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) → e'₁[q]? = e'[q]? := by
    intro x o ho hg q hq
    rcases hq with hq | ⟨w, hw'⟩
    · exact hpar q hq
    · rcases hg with hg | hg
      · rw [hg] at hw'; simp at hw'
      · exact bindVals_other hb' (hfzds q ((hinv.locFz x hg).1 o ho (q, w) hw'))
  have hPa : ∀ x ty o, S.agg.lookup x = some (ty, o) → (o.dyn = [] ∨ x ∈ st.loc) → ∀ q,
      (q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) → e'₁[q]? = e'[q]? := by
    intro x ty o ho hg q hq
    rcases hq with hq | ⟨w, hw'⟩
    · exact hpar q hq
    · rcases hg with hg | hg
      · rw [hg] at hw'; simp at hw'
      · exact bindVals_other hb' (hfzds q ((hinv.locFz x hg).2 ty o ho (q, w) hw'))
  exact
    { rel := hst
      kept := fun x v' hx hf hp => by rw [← he₁]; exact hkept x v' hx ⟨hf, hp⟩
      keptRev := fun x w hx hf hp hn => by
        obtain ⟨v', hv', hr⟩ := bindVals_relOn_rev (P := fun x => fx.fresh x = false ∧ x ∉ fx.refParams ∧ ¬ S.erased x)
          (fun x w hx hP => hw.keptRev x w hx hP.1 hP.2.1 hP.2.2) hv hb' (by rw [hstruct]; exact hb) x w hx ⟨hf, hp, hn⟩
        exact ⟨v', hv', hr⟩
      hide := fun x hx hp => by rw [hout x (.inl hx)]; exact hw.hide x hx hp
      sub := fun x op hop v' hv' => by
        have hxe : S.erased x := .inr (.inl (by simp [hop]))
        cases op with
        | imm b n => rw [hin x hxe]; exact hw.sub x _ hop v' hv'
        | var y =>
          have hy : fx.fresh y = true := hF.ownedFresh y (List.mem_map_of_mem (f := (·.1)) (hF.subTagged x y hop))
          rw [hin x hxe]
          refine hw.sub x _ hop v' ?_
          simpa [H.evalOp, hout y (.inr hy)] using hv'
      org := fun x o hx hg v hv => by
        have hxe : S.erased x := .inl (by simp [hx])
        rw [hin x hxe] at hv
        obtain ⟨g, P, hvv, hroot, hpin, hrel⟩ := hw.org x o hx hg v hv
        refine ⟨g, P, hvv, hroot, hpin.env fun y hy => hP x o hx hg y.1 (.inr ⟨y.2, hy⟩), fun l hl => ?_⟩
        rw [Lin.val_congr_on (σ := σ'₁) (P := fun q => q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) (hF.expWithin x o l hx hl)
          (hP x o hx hg) (fun _ _ _ _ => rfl)]
        exact hrel l hl
      agg := fun x ty o hx hg v hv => by
        have hxe : S.erased x := .inr (.inr (by simp [hx]))
        rw [hin x hxe] at hv
        obtain ⟨g, P, init, hroot, hrel, hleaf, hval'⟩ := hw.agg x ty o hx hg v hv
        refine ⟨g, P, init, hroot, fun l hl => ?_, hleaf, hval'⟩
        rw [Lin.val_congr_on (σ := σ'₁) (P := fun q => q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) (hF.aggWithin x ty o l hx hl)
          (hPa x ty o hx hg) (fun _ _ _ _ => rfl)]
        exact hrel l hl
      lin := hw.lin.of_agree (fun k hk => hout k (.inr (hF.ownedFresh k (hlk k hk))))
        (fun p hp => bindVals_other hb' (hfzds p hp)) (fun _ _ _ _ => rfl)
      locFz := hw.locFz }


/-- Two ids the walk took for different inputs are different. -/
theorem Final.owned_tag {fx : Fx} {S : St} (hF : Final fx S) {y k k' : Nat} (h : (y, k) ∈ S.owned) (h' : (y, k') ∈ S.owned) :
    k = k' := by
  have := List.inj_on_of_nodup_map hF.ownedND h h' rfl
  simpa using this

/-- A window of the input binds the renamed value `key`; the output binds the new ids `N`, the first of them the one `key` is renamed
    to: the relation holds of the new environments. -/
theorem Inv.sub_window {fx : Fx} {c' c : H.Ctx} {S st₁ : St} {ρ ρ' : InjW} {e' e e'₁ : HEnv} {σ' σ σ'₁ σ₁ : H.State}
    {N : List Nat} {key : Nat} {r : Operand} {v : H.Val}
    (hinv : Inv fx c' c S st₁ ρ e' e σ' σ) (hF : Final fx S) (hN : ∀ x ∈ N, fx.fresh x = true)
    (hNtag : ∀ x ∈ N, (x, key) ∈ S.owned) (hag : ∀ x, x ∉ N → e'₁[x]? = e'[x]?)
    (hr : S.sub.lookup key = some r) (hv : ∀ v', H.evalOp e'₁ r = some v' → ValRel ρ'.inj v' v)
    (hle : InjW.le ρ ρ') (hσ : StRelW ρ' σ'₁ σ₁) (hlin : LinInv c' fx.refParams st₁.fz σ'₁ e'₁ st₁.lin)
    (hfz : ∀ q ∈ st₁.fz, fx.fresh q = false) (hext : σ'.Ext σ'₁)
    (hagg : ∀ ty o, S.agg.lookup key = some (ty, o) →
      ∃ g P init, (∀ g0, o.root = .global g0 → o.dyn = [] → g = g0 ∧ P = o.path) ∧
        (∀ l, o.exp = .ok l → ConstRel c' c ty g P (l.val c' σ'₁ e')) ∧
        (∃ gl, c.global? g = some gl ∧ evalConstPath c.structs gl.ty gl.init P = .ok ty init) ∧
        ginitToVal c.structs sizeFuel ty init = some v) :
    Inv fx c' c S st₁ ρ' e'₁ (e.insert key v) σ'₁ σ₁ := by
  have hw := hinv.world hF hfz hext hle hσ
  have hkey : S.erased key := .inr (.inl (by simp [hr]))
  have hnN : ∀ x, S.erased x → x ∉ N := by
    intro x hx hxN
    have := hF.ownedFresh
    have h1 := hN x hxN
    rw [hF.keysFresh x hx] at h1
    cases h1
  have hpar : ∀ p ∈ fx.refParams, e'₁[p]? = e'[p]? := fun p hp =>
    hag p (hnN p (.inl (hF.paramsOrg p hp)))
  have hagz : ∀ q, fx.fresh q = false → e'₁[q]? = e'[q]? := fun q hq => hag q fun hqN => by rw [hN q hqN] at hq; cases hq
  have hP : ∀ x o, S.org.lookup x = some o → ∀ q, (q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) → e'₁[q]? = e'[q]? := by
    intro x o ho q hq
    rcases hq with hq | ⟨w, hw'⟩
    · exact hpar q hq
    · exact hagz q (hF.dynOk x o ho (q, w) hw')
  have hPa : ∀ x ty o, S.agg.lookup x = some (ty, o) → ∀ q, (q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) → e'₁[q]? = e'[q]? := by
    intro x ty o ho q hq
    rcases hq with hq | ⟨w, hw'⟩
    · exact hpar q hq
    · exact hagz q (hF.aggDynOk x ty o ho (q, w) hw')
  exact
    { rel := hσ
      kept := fun x v' hx hf hp => by
        have hxN : x ∉ N := fun hxN => by rw [hN x hxN] at hf; cases hf
        rw [hag x hxN] at hx
        by_cases hxk : x = key
        · subst hxk
          rw [hw.hide x hkey hp] at hx
          cases hx
        · obtain ⟨w, hw', hr'⟩ := hw.kept x v' hx hf hp
          exact ⟨w, by rw [insert_get, if_neg (Ne.symm hxk)]; exact hw', hr'⟩
      keptRev := fun x w hx hf hp hn => by
        have hxk : x ≠ key := fun h => hn (h ▸ hkey)
        rw [insert_get, if_neg (Ne.symm hxk)] at hx
        obtain ⟨v', hv', hr⟩ := hw.keptRev x w hx hf hp hn
        have hxN : x ∉ N := fun hxN => by rw [hN x hxN] at hf; cases hf
        exact ⟨v', by rw [hag x hxN]; exact hv', hr⟩
      hide := fun x hx hp => by rw [hag x (hnN x hx)]; exact hw.hide x hx hp
      sub := fun x op hop v' hv' => by
        by_cases hxk : x = key
        · subst hxk
          rw [hr] at hop
          cases hop
          exact ⟨v, by rw [insert_get, if_pos rfl], hv v' hv'⟩
        · cases op with
          | imm b n =>
            obtain ⟨w, hw', hr'⟩ := hw.sub x _ hop v' hv'
            exact ⟨w, by rw [insert_get, if_neg (Ne.symm hxk)]; exact hw', hr'⟩
          | var y =>
            have hyN : y ∉ N := by
              intro hyN
              have h1 := hF.subTagged x y hop
              have h2 := hNtag y hyN
              exact hxk (hF.owned_tag h1 h2)
            obtain ⟨w, hw', hr'⟩ := hw.sub x _ hop v' (by simpa [H.evalOp, hag y hyN] using hv')
            exact ⟨w, by rw [insert_get, if_neg (Ne.symm hxk)]; exact hw', hr'⟩
      org := fun x o hx hg w hw' => by
        have hxk : x ≠ key := by
          intro hxk
          subst hxk
          have := (hF.disjOrg x (by simp [hx])).1
          simp [hr] at this
        rw [insert_get, if_neg (Ne.symm hxk)] at hw'
        obtain ⟨g, P, hvv, hroot, hpin, hrel⟩ := hw.org x o hx hg w hw'
        refine ⟨g, P, hvv, hroot, hpin.env fun y hy => hP x o hx y.1 (.inr ⟨y.2, hy⟩), fun l hl => ?_⟩
        rw [Lin.val_congr_on (σ := σ'₁) (P := fun q => q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) (hF.expWithin x o l hx hl)
          (hP x o hx) (fun _ _ _ _ => rfl)]
        exact hrel l hl
      agg := fun x ty o hx hg w hw' => by
        by_cases hxk : x = key
        · subst hxk
          rw [insert_get, if_pos rfl] at hw'
          cases hw'
          obtain ⟨g, P, init, hroot, hrel, hleaf, hval'⟩ := hagg ty o hx
          refine ⟨g, P, init, hroot, fun l hl => ?_, hleaf, hval'⟩
          rw [Lin.val_congr_on (σ := σ'₁) (P := fun q => q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) (hF.aggWithin x ty o l hx hl)
            (hPa x ty o hx) (fun _ _ _ _ => rfl)]
          exact hrel l hl
        · rw [insert_get, if_neg (Ne.symm hxk)] at hw'
          obtain ⟨g, P, init, hroot, hrel, hleaf, hval'⟩ := hw.agg x ty o hx hg w hw'
          refine ⟨g, P, init, hroot, fun l hl => ?_, hleaf, hval'⟩
          rw [Lin.val_congr_on (σ := σ'₁) (P := fun q => q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) (hF.aggWithin x ty o l hx hl)
            (hPa x ty o hx) (fun _ _ _ _ => rfl)]
          exact hrel l hl
      lin := hlin
      locFz := hw.locFz }

end Fe.Sonatina.Stage3.Place.ConstData
