import Fe.Sonatina.Stage3.Steps.EvmLegCls
import Fe.Sonatina.Stage3.Steps.EvmLegOvf

/-!
# EVM legalization, core tier: a body (`s3/s7a`)

`body_sim`: from the output's run of a body the checker accepted, the input's run of the input's
body: its statements in place or as windows, by induction on the input's statements.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The input's run of a body, from the output's. -/
def BodySim {c : H.Ctx} {I : ExecutionEnv} (C : CallRel (HLang c I))
    (structs : List (String × List Ty)) (D : List (Nat × Ty)) (ρ : Nat → Nat) (ss : List HStmt)
    (e : HEnv) (st : H.State) (b' : (HLang c I).BO) : Prop :=
  (∃ x, (HLang c I).Excuse x ∧ ExecBodyO (HLang c I) C e ss st (.halt x)) ∨
  (∃ x, b' = .halt x ∧ ExecBodyO (HLang c I) C e ss st (.halt x)) ∨
  (∃ e'₁ e₁ st₁, b' = .cont e'₁ st₁ ∧ EnvT structs D ρ e'₁ e₁ ∧
    ExecBodyO (HLang c I) C e ss st (.cont e₁ st₁))

theorem StmtSim.body {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)}
    {structs : List (String × List Ty)} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {bnd : List (Nat × Nat)} {s : HStmt} {rest rest' : List HStmt} {e : HEnv} {st : H.State}
    {b' : (HLang c I).BO} (hss : StmtSim C' C structs D ρ bnd s e st rest' b')
    (ih : ∀ e'₁ e₁ st₁, EnvT structs D ρ e'₁ e₁ → BoundsOk D e₁ (updBounds D bnd s) →
      ExecBodyO (HLang c I) C' e'₁ rest' st₁ b' → BodySim C structs D ρ rest e₁ st₁ b') :
    BodySim C structs D ρ (s :: rest) e st b' := by
  rcases hss with ⟨x, hx, hh⟩ | ⟨x, rfl, hh⟩ | ⟨e'₁, e₁, st₁, hE₁, hB₁, hcl, hr⟩
  · exact .inl ⟨x, hx, hh rest⟩
  · exact .inr (.inl ⟨x, rfl, hh rest⟩)
  · rcases ih e'₁ e₁ st₁ hE₁ hB₁ hr with ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e'₂, e₂, st₂, rfl, hE₂, hex⟩
    · exact .inl ⟨x, hx, hcl rest _ hex⟩
    · exact .inr (.inl ⟨x, rfl, hcl rest _ hex⟩)
    · exact .inr (.inr ⟨e'₂, e₂, st₂, rfl, hE₂, hcl rest _ hex⟩)

/-- The renaming and the temporaries of a function's windows, against its declarations. -/
structure RenOk (D : List (Nat × Ty)) (m : List (Nat × Nat)) (T : List Nat) : Prop where
  inj : RInj D (renId m)
  ren : ∀ p ∈ m, renId m p.1 = p.2
  tmp : ∀ t ∈ T, ∀ x ∈ D.map (·.1), renId m x ≠ t

theorem renId_fix {m : List (Nat × Nat)} {x : Nat} (h : x ∉ m.map (·.1)) : renId m x = x := by
  have : m.lookup x = none := by
    induction m with
    | nil => rfl
    | cons p m ih =>
      obtain ⟨k, v⟩ := p
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hne : (x == k) = false := by simpa using h.1
      simp only [List.lookup, hne]
      exact ih h.2
  simp [renId, this]

theorem win_zext {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d k : Nat} {x : Operand} {ids : List Nat}
    {body' : List HStmt} (hid : winIds (body'.take 1) = some ids)
    (hmem : body'.take 1 ∈ expectWins bnd ρ (.zext d k x) ids) :
    ∃ d' rest', ids = [d'] ∧ body' = ⟨[(d', .int 256)], .base (if k == 1 then .cast .bitcast (wop ρ x) (.int 256)
      else .bin .or (wop ρ x) (.imm 256 0))⟩ :: rest' := by
  rcases ids with _ | ⟨d', _ | ⟨d'', ids⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨d', body'.drop 1, rfl, ?_⟩
  cases body' with
  | nil => simp at hmem
  | cons w rest' =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hmem
    simp [hmem]

theorem win_trunc256 {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d n : Nat} {x : Operand}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 1) = some ids)
    (hmem : body'.take 1 ∈ expectWins bnd ρ (.trunc d n 256 x) ids) :
    ∃ d' rest', ids = [d'] ∧
      (body' = ⟨[(d', .int 256)], .base (.bin .and (wop ρ x) (.imm 256 (2 ^ n - 1)))⟩ :: rest' ∨
        (fitsLocally bnd x n = true ∧
          body' = ⟨[(d', .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩ :: rest')) := by
  rcases ids with _ | ⟨d', _ | ⟨d2, _ | ⟨d3, ids⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨d', body'.drop 1, rfl, ?_⟩
  cases body' with
  | nil => simp at hmem
  | cons w rest' =>
    simp only [List.take_succ_cons, List.take_zero] at hmem
    by_cases hf : fitsLocally bnd x n = true
    · simp only [hf, if_true, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, List.cons.injEq, and_true] at hmem
      rcases hmem with h | h
      · exact .inl (by simp [h])
      · exact .inr ⟨hf, by simp [h]⟩
    · simp only [hf, if_false, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, List.cons.injEq, and_true] at hmem
      rcases hmem with h | h
      · exact .inl (by simp [h])
      · exact absurd h.1 (by simp)

theorem win_trunc_narrow {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d n k : Nat} {x : Operand}
    {ids : List Nat} {body' : List HStmt} (hk : k ≠ 256) (hid : winIds (body'.take 2) = some ids)
    (hmem : body'.take 2 ∈ expectWins bnd ρ (.trunc d n k x) ids) :
    ∃ e d' rest', ids = [e, d'] ∧
      body' = ⟨[(e, .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩ ::
        ⟨[(d', .int 256)], .base (.bin .and (.var e) (.imm 256 (2 ^ n - 1)))⟩ :: rest' := by
  rcases ids with _ | ⟨e, _ | ⟨d', _ | ⟨d'', ids⟩⟩⟩ <;> simp [expectWins, hk] at hmem
  refine ⟨e, d', body'.drop 2, rfl, ?_⟩
  rcases body' with _ | ⟨w₁, _ | ⟨w₂, rest'⟩⟩ <;> simp at hmem
  simp [hmem]

theorem win_ovf {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {add : Bool} {d f : Nat} {a b : Operand}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 2) = some ids)
    (hmem : body'.take 2 ∈ expectWins bnd ρ (.ovf add d f a b) ids) :
    ∃ s' f' rest', ids = [s', f'] ∧
      body' = ⟨[(s', .int 256)], .base (.bin (if add then .add else .sub) (wop ρ a) (wop ρ b))⟩ ::
        ⟨[(f', .int 1)], .base (.cmp .lt (if add then .var s' else wop ρ a)
          (if add then wop ρ a else wop ρ b))⟩ :: rest' := by
  rcases ids with _ | ⟨s', _ | ⟨f', _ | ⟨d'', ids⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨s', f', body'.drop 2, rfl, ?_⟩
  rcases body' with _ | ⟨w₁, _ | ⟨w₂, rest'⟩⟩ <;> simp at hmem
  simp [hmem]

/-- No statements: the run continues at once. -/
theorem ExecBodyO.nil_inv {F B S T : Type} {Y : Syn F B S T} {L : Lang Y} {C : CallRel L}
    {e : L.Env} {st : L.St} {b : L.BO} (h : ExecBodyO L C e ([] : List S) st b) :
    b = .cont e st := by
  cases h with
  | nil => rfl

/-- A body the checker accepted, run by the output, is run by the input. -/
theorem body_sim (hovf : OvfStep) {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)}
    {M : HModule} (hC : CallLeConv (K c I M) C' C) {D : List (Nat × Ty)} {m : List (Nat × Nat)}
    {T : List Nat} (hR : RenOk D m T) :
    ∀ (ss body' : List HStmt) (bnd : List (Nat × Nat)) (r : Found) (e' e : HEnv) (st : H.State)
      (b' : (HLang c I).BO),
      bodyOk c.structs M D (renId m) bnd ss body' = .ok r →
      (∀ p ∈ r.ren, p ∈ m) → (∀ t ∈ r.tmp, t ∈ T) →
      (∀ w ∈ body', ∀ d ∈ w.dsts, d.1 ∉ m.map (·.1)) →
      (∀ s ∈ ss, ∀ d ∈ s.dsts, D.lookup d.1 = some d.2 ∧ d.1 ∈ D.map (·.1)) →
      EnvT c.structs D (renId m) e' e → BoundsOk D e bnd →
      ExecBodyO (HLang c I) C' e' body' st b' → BodySim C c.structs D (renId m) ss e st b'
  | [], body', bnd, r, e', e, st, b', hok, _, _, _, _, hE, _, h => by
    cases body' with
    | nil =>
      rw [ExecBodyO.nil_inv h]
      exact .inr (.inr ⟨e', e, st, rfl, hE, .nil⟩)
    | cons _ _ => simp [bodyOk] at hok
  | s :: rest, body', bnd, r, e', e, st, b', hok, hr, ht, hout, hD, hE, hB, h => by
    have hsD := hD s (List.mem_cons_self ..)
    have hrestD : ∀ s' ∈ rest, ∀ d ∈ s'.dsts, D.lookup d.1 = some d.2 ∧ d.1 ∈ D.map (·.1) :=
      fun s' hs' => hD s' (List.mem_cons_of_mem _ hs')
    cases hcl : classify D s with
    | error msg => simp [bodyOk, hcl] at hok
    | ok k =>
      cases k with
      | inPlace =>
        obtain ⟨rest', rfl, hw, hp, hrec⟩ := bodyOk_inplace hok hcl
        have hdst : ∀ d ∈ s.dsts, D.lookup d.1 = some d.2 ∧ renId m d.1 = d.1 ∧ d.1 ∈ D.map (·.1) := by
          intro d hd
          obtain ⟨h1, h2⟩ := hsD d hd
          refine ⟨h1, renId_fix (hout (legalStmt (renId m) s) (List.mem_cons_self ..)
            (d.1, legalTy d.2) ?_), h2⟩
          simp only [legalStmt, List.mem_map]
          exact ⟨d, hd, rfl⟩
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' := by
          by_cases hnc : ∀ g as, s.inst ≠ .base (.call g as)
          · exact inplace_sim hR.inj hnc hp hdst hE
              (fun vs st' e₁ hst hb => bounds_inplace hE hB hdst hst hb) h
          · obtain ⟨g, as, hsi⟩ : ∃ g as, s.inst = .base (.call g as) := by
              by_contra hcon
              exact hnc fun g as h' => hcon ⟨g, as, h'⟩
            have hw' : callWhy c.structs M D s g as = none := by simpa [inPlaceWhy, hsi] using hw
            exact call_sim hC hR.inj hsi hw' hdst hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hovf hC hR rest rest' (updBounds D bnd s) r e'₁ e₁ st₁ b' hrec hr ht
            (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hE₁ hB₁ hr₁
      | zext d k x =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win hok hcl (by intro h; cases h)
        obtain ⟨m₀, hsd, hsi, hk, hk1, hkm, hm⟩ := classify_zext hcl
        have hwl : (RK.zext d k x).winLen = 1 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨d', rest', rfl, rfl⟩ := win_zext hids hmem
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        obtain ⟨hdl, hdk⟩ := hsD (d, .int m₀) (by simp [hsd])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          zext_sim hR.inj hsd hsi hk hk1 hkm hm hdl hdk hρd hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hovf hC hR rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp])) (fun t htt => ht t (by rw [hreq]; simp [htt]))
            (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hE₁ hB₁ hr₁
      | trunc d n k x =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win hok hcl (by intro h; cases h)
        obtain ⟨hsd, hsi, hk, hn, hk', hnk⟩ := classify_trunc hcl
        obtain ⟨hdl, hdk⟩ := hsD (d, .int n) (by simp [hsd])
        by_cases hk256 : k = 256
        · subst hk256
          have hwl : (RK.trunc d n 256 x).winLen = 1 := by simp [RK.winLen]
          rw [hwl] at hids hmem hrec
          obtain ⟨d', rest', rfl, hb⟩ := win_trunc256 hids hmem
          have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
          rcases hb with rfl | ⟨hfit, rfl⟩
          · simp only [List.drop_succ_cons, List.drop_zero] at hrec
            have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
              trunc256_sim hR.inj hsd hsi hk hn hdl hdk hρd hE hB h
            exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
              body_sim hovf hC hR rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
                (fun p hp => hr p (by rw [hreq]; simp [hp]))
                (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt]))
                (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hE₁ hB₁ hr₁
          · simp only [List.drop_succ_cons, List.drop_zero] at hrec
            have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
              trunc_omit_sim hR.inj hsd hsi hk hn hdl hdk hρd hE hB hfit h
            exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
              body_sim hovf hC hR rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
                (fun p hp => hr p (by rw [hreq]; simp [hp]))
                (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt]))
                (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hE₁ hB₁ hr₁
        · have hkn : narrow k = true := hk'.resolve_right hk256
          have hwl : (RK.trunc d n k x).winLen = 2 := by simp [RK.winLen, hk256]
          rw [hwl] at hids hmem hrec
          obtain ⟨e₀, d', rest', rfl, rfl⟩ := win_trunc_narrow hk256 hids hmem
          have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
          have he₀ : e₀ ∈ T := ht e₀ (by rw [hreq]; simp [RK.tmpIds, hk256])
          simp only [List.drop_succ_cons, List.drop_zero] at hrec
          have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
            trunc_narrow_sim hR.inj hsd hsi hk hkn hn hdl hdk hρd (hR.tmp e₀ he₀) hE hB h
          exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
            body_sim hovf hC hR rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
              (fun p hp => hr p (by rw [hreq]; simp [hp]))
              (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt]))
              (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
              hrestD hE₁ hB₁ hr₁
      | ovf add d f a b =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win hok hcl (by intro h; cases h)
        obtain ⟨op, hsd, hsi, hop, ha, hb, had, hbd⟩ := classify_ovf hcl
        have hwl : (RK.ovf add d f a b).winLen = 2 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨s', f', rest', rfl, rfl⟩ := win_ovf hids hmem
        have hρd : renId m d = s' := hR.ren (d, s') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hρf : renId m f = f' := hR.ren (f, f') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        obtain ⟨hdl₁, hdk₁⟩ := hsD (d, .int 256) (by simp [hsd])
        obtain ⟨hdl₂, hdk₂⟩ := hsD (f, .int 1) (by simp [hsd])
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          ovf_sim hovf hR.inj hsd hsi hop ha hb had hbd hdl₁ hdl₂ hdk₁ hdk₂ hρd hρf hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hovf hC hR rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t htt => ht t (by rw [hreq]; simp [htt]))
            (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
            hrestD hE₁ hB₁ hr₁

end Fe.Sonatina.Stage3.Place.EvmLeg
