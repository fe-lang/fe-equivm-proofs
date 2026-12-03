import Fe.Sonatina.Stage3.Steps.MemLegBody

/-!
# Entering a block (`s3/memleg2a`)

`slots_run`: the output's entry block starts by allocating the slots; each is a new block, unmapped
and not frozen, so the world is unchanged.  `inv_entry`: the invariant at the start of the entry
block, after the slots, where no `agg.make` result is in scope.  `inv_enter`: the invariant at the
start of a block entered from a block whose end it holds at (the phis bind plain values; no
`agg.make` operand is a phi, `no_clobber_phi`).  `blks_find`: a block of the output is the block of
the input with that id, which is the entry block when it is the first.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-! ## Allocating the slots -/

section slots

variable {c : H.Ctx} {I : ExecutionEnv}

theorem slots_run {C' : CallRel (HLang c I)} :
    ∀ (ss : List (Nat × Ty)) (rest : List HStmt) (e' : HEnv) (st' st : H.State) (w : InjW)
      (o' : BOut H.Val H.State H.Outcome), (ss.map (·.1)).Nodup → StRelW w st' st →
      ExecBodyO (HLang c I) C' e' (slotStmts ss ++ rest) st' o' →
      ∃ e₁' st₁', ExecBodyO (HLang c I) C' e₁' rest st₁' o' ∧ StRelW w st₁' st ∧
        (∀ x, x ∉ ss.map (·.1) → e₁'[x]? = e'[x]?) ∧
        (∀ b, b < st'.blocks.size → st₁'.blocks[b]? = st'.blocks[b]?) ∧
        (∀ q ∈ ss, ∀ b₂, e₁'[q.1]? = some (.ptr b₂ 0) → st'.blocks.size ≤ b₂) ∧
        SlotsOkFor c.structs ss w st₁' e₁'
  | [], rest, e', st', st, w, o', _, hs, h =>
    ⟨e', st', by simpa [slotStmts] using h, hs, fun _ _ => rfl, fun _ _ => rfl,
      fun q hq => by simp at hq, fun p hp => by simp at hp⟩
  | p :: ss, rest, e', st', st, w, o', hnd, hs, h => by
    have hnd' : p.1 ∉ ss.map (·.1) ∧ (ss.map (·.1)).Nodup := List.nodup_cons.mp hnd
    have hl : slotStmts (p :: ss) ++ rest =
        ⟨[(p.1, .ptr p.2)], .base (.alloca p.2)⟩ :: (slotStmts ss ++ rest) := by
      simp [slotStmts]
    rw [hl] at h
    obtain ⟨n, addr, fresh, hn, haddr, hfl, h₁⟩ := S11a.exec_alloca (c := c) (I := I) (C := C') h
    obtain ⟨-, haddr2⟩ := haddr
    obtain ⟨hs₁, hnL, hum, hpr⟩ := hs.alloc_left .alloca n addr fresh
    obtain ⟨e₂', st₂', hrest, hs₂, hfr, hblk, hge, hok⟩ :=
      slots_run ss rest _ _ st w o' hnd'.2 hs₁ h₁
    have hsz₁ : (st'.alloc .alloca n addr fresh).blocks.size = st'.blocks.size + 1 := by
      simp [H.State.alloc]
    have hnew : st₂'.blocks[st'.blocks.size]? =
        some ⟨n, (fresh.map MByte.byte).toArray, addr, .alloca⟩ := by
      rw [hblk st'.blocks.size (by omega), H.alloc_get?, ite_eq_left rfl]
    have hep : e₂'[p.1]? = some (.ptr st'.blocks.size 0) := by
      rw [hfr p.1 hnd'.1, insert_get, ite_eq_left rfl]
    refine ⟨e₂', st₂', hrest, hs₂, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hx' : x ∉ ss.map (·.1) := fun hm => hx (List.mem_cons_of_mem _ hm)
      have hpx : p.1 ≠ x := fun hh => hx (by simp [hh])
      rw [hfr x hx', insert_get, ite_eq_right hpx]
    · intro b hb
      rw [hblk b (by omega), H.alloc_get?, ite_eq_right (by omega)]
    · intro q hq b₂ hqb
      rcases List.mem_cons.mp hq with hqp | hq
      · rw [hqp, hep] at hqb
        have : st'.blocks.size = b₂ := by simpa using hqb
        omega
      · have := hge q hq b₂ hqb
        omega
    · intro p' hp'
      rcases List.mem_cons.mp hp' with hpp | hp'
      · rw [hpp]
        refine ⟨st'.blocks.size, ⟨n, (fresh.map MByte.byte).toArray, addr, .alloca⟩, n, hep, hnew,
          hn, rfl, by simp [hfl], by omega, hum, hpr, ?_⟩
        intro q hq hqb
        rcases List.mem_cons.mp hq with hqp | hq
        · rw [hqp]
        · have := hge q hq _ hqb
          omega
      · obtain ⟨b₂, blk₂, n₂, hep₂, hbl₂, hn₂, hsz₂, hbs₂, hlt₂, hum₂, hpr₂, hdist₂⟩ := hok p' hp'
        refine ⟨b₂, blk₂, n₂, hep₂, hbl₂, hn₂, hsz₂, hbs₂, hlt₂, hum₂, hpr₂, ?_⟩
        intro q hq hqb
        rcases List.mem_cons.mp hq with hqp | hq
        · rw [hqp, hep] at hqb
          have hb₂ : st'.blocks.size = b₂ := by simpa using hqb
          have := hge p' hp' b₂ hep₂
          omega
        · exact hdist₂ q hq hqb

end slots

/-! ## The blocks, one by one -/

section blocks

variable {structs : List (String × List Ty)} {decls : List (Nat × Ty)}
  {D : List (Nat × AggDef)} {m : LegMap} {geps lds : List Nat} {all : List HBlock}

/-- A block of the output is that of the input with the same id, and the entry block of the
    output is aligned as the first only if it is the head. -/
theorem blks_find : ∀ {first : Bool} {bs' bs : List HBlock},
    BlksSpec structs decls D m geps lds all first bs' bs → ∀ {id : Nat} {ob : HBlock},
      bs'.find? (·.id == id) = some ob →
      ∃ (bb : HBlock) (fl : Bool), bs.find? (·.id == id) = some bb ∧
        BlkSpec structs decls D m geps lds all fl ob bb ∧ (fl = true → first = true ∧ bs'.head? = some ob) ∧
        (∀ e₀, bs'.head? = some e₀ → e₀.id = id → fl = first)
  | _, [], [], _, _, _, h => by simp at h
  | first, b' :: bs', b :: bs, ⟨hb, hr⟩, id, ob, h => by
    simp only [List.find?_cons] at h ⊢
    rw [hb.id] at h
    cases hid : (b.id == id) with
    | true =>
      rw [hid] at h
      cases h
      exact ⟨b, first, rfl, hb, fun hf => ⟨hf, rfl⟩, fun _ _ _ => rfl⟩
    | false =>
      rw [hid] at h
      obtain ⟨bb, fl, hf, hspec, hfl, -⟩ := blks_find hr h
      refine ⟨bb, fl, hf, hspec, fun hh => absurd (hfl hh).1 (by simp), fun e₀ he₀ hid' => ?_⟩
      simp only [List.head?_cons, Option.some.injEq] at he₀
      subst he₀
      rw [hb.id] at hid'
      simp [hid'] at hid
  | _, [], _ :: _, h, _, _, _ => h.elim
  | _, _ :: _, [], h, _, _, _ => h.elim

theorem blks_head : ∀ {bs' bs : List HBlock}, BlksSpec structs decls D m geps lds all true bs' bs →
    ∀ {b' : HBlock}, bs'.head? = some b' →
      ∃ b, bs.head? = some b ∧ BlkSpec structs decls D m geps lds all true b' b ∧ b'.id = b.id
  | [], [], _, _, h => by simp at h
  | b' :: bs', b :: bs, ⟨hb, _⟩, e', h => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact ⟨b, rfl, hb, hb.id⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

end blocks

/-! ## Facts about the input -/

/-- What entering a block binds: the phis' results only. -/
theorem enter_get {structs : List (String × List Ty)} {e e₁ : HEnv} {prev : Option Nat}
    {blk : HBlock} (h : H.enter structs e prev blk = some e₁) :
    ∀ x, x ∉ blk.phis.map (·.dst) → e₁[x]? = e[x]? := by
  obtain ⟨vals, hbind⟩ : ∃ vals, H.bindVals structs e (blk.phis.map fun phi => (phi.dst, phi.ty))
      vals = some e₁ := by
    unfold H.enter at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨vals, -, hbind⟩ := h
    exact ⟨vals, hbind⟩
  intro x hx
  exact (bindVals_get hbind).1 x (by simpa [List.map_map, Function.comp_def] using hx)

/-! ## The invariant at the start of a block -/

theorem bindVals_cons {structs : List (String × List Ty)} {env env₁ : HEnv} {d : Nat × Ty}
    {ds : List (Nat × Ty)} {v : H.Val} {vs : List H.Val}
    (h : H.bindVals structs env (d :: ds) (v :: vs) = some env₁) :
    v.fitsIn structs d.2 = true ∧ H.bindVals structs (env.insert d.1 v) ds vs = some env₁ := by
  unfold H.bindVals at h
  split at h
  · rename_i hc
    simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      beq_iff_eq] at hc
    obtain ⟨hlen, hfit, hall⟩ := hc
    refine ⟨hfit, ?_⟩
    unfold H.bindVals
    have hlen' : ds.length = vs.length := by omega
    simp only [hlen', beq_self_eq_true, hall, Bool.and_self, ↓reduceIte]
    simp only [List.zip_cons_cons, List.foldl_cons, Option.some.injEq] at h
    rw [h]
  · cases h

theorem bindVals_cons_of {structs : List (String × List Ty)} {env env₁ : HEnv} {d : Nat × Ty}
    {ds : List (Nat × Ty)} {v : H.Val} {vs : List H.Val} (hf : v.fitsIn structs d.2 = true)
    (h : H.bindVals structs (env.insert d.1 v) ds vs = some env₁) :
    H.bindVals structs env (d :: ds) (v :: vs) = some env₁ := by
  unfold H.bindVals at h ⊢
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq]
    rw [ite_eq_left]
    · simp only [List.zip_cons_cons, List.foldl_cons]
      simpa using h
    · exact ⟨by omega, hf, hc.2⟩
  · cases h

/-- What entering a block binds each phi to: the value it takes, which fits its type. -/
theorem enter_phis_get {structs : List (String × List Ty)} {e : HEnv} {prev : Option Nat} :
    ∀ (phis : List Phi) (vals : List H.Val) (env env₁ : HEnv),
      phiVals e prev phis = some vals →
      H.bindVals structs env (phis.map fun φ => (φ.dst, φ.ty)) vals = some env₁ →
      (phis.map (·.dst)).Nodup → ∀ φ ∈ phis, ∃ v, phiVal e prev φ = some v ∧
        v.fitsIn structs φ.ty = true ∧ env₁[φ.dst]? = some v
  | [], vals, env, env₁, _, _, _, φ, hφ => by simp at hφ
  | φ₀ :: phis, vals, env, env₁, hpv, hb, hnd, φ, hφ => by
    obtain ⟨v₀, vs₁, hv₀, hvs₁, rfl⟩ := (mapM_cons_some (phiVal e prev) φ₀ phis vals).mp hpv
    have hdsts : ((φ₀ :: phis).map fun φ => (φ.dst, φ.ty)) =
        (φ₀.dst, φ₀.ty) :: phis.map (fun φ => (φ.dst, φ.ty)) := rfl
    rw [hdsts] at hb
    obtain ⟨hfit₀, hb'⟩ := bindVals_cons hb
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · refine ⟨v₀, hv₀, hfit₀, ?_⟩
      have := (bindVals_get hb').1 φ.dst (by simpa [List.map_map, Function.comp_def] using hnd.1)
      rw [this, insert_get]
      simp
    · obtain ⟨v, hv, hf, hge⟩ :=
        enter_phis_get phis vs₁ (env.insert φ₀.dst v₀) env₁ hvs₁ hb' hnd.2 φ hφ'
      exact ⟨v, hv, hf, hge⟩

/-- A block whose phis take values that fit is entered. -/
theorem enter_exists {structs : List (String × List Ty)} {e : HEnv} {prev : Option Nat} :
    ∀ (phis : List Phi) (env : HEnv),
      (∀ φ ∈ phis, ∃ v, phiVal e prev φ = some v ∧ v.fitsIn structs φ.ty = true) →
      ∃ vals env₁, phiVals e prev phis = some vals ∧
        H.bindVals structs env (phis.map fun φ => (φ.dst, φ.ty)) vals = some env₁
  | [], env, _ => ⟨[], env, rfl, by simp [H.bindVals]⟩
  | φ₀ :: phis, env, h => by
    obtain ⟨v₀, hv₀, hf₀⟩ := h φ₀ (List.mem_cons_self ..)
    obtain ⟨vs₁, env₁, hvs, hb⟩ := enter_exists phis (env.insert φ₀.dst v₀)
      (fun φ hφ => h φ (List.mem_cons_of_mem _ hφ))
    refine ⟨v₀ :: vs₁, env₁, ?_, bindVals_cons_of hf₀ hb⟩
    exact (mapM_cons_some (phiVal e prev) φ₀ phis (v₀ :: vs₁)).mpr ⟨v₀, vs₁, hv₀, hvs, rfl⟩


section enter

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps lds : List Nat}

theorem phiVal_mapOps' {g : Operand → Operand} {e₁ e₂ : H.HEnv} (prev : Option Nat) {φ : Phi}
    (h : ∀ q ∈ φ.incoming, prev = some q.2 → H.evalOp e₁ (g q.1) = H.evalOp e₂ q.1) :
    phiVal e₁ prev (mapPhi g φ) = phiVal e₂ prev φ := by
  cases prev with
  | none => rfl
  | some p =>
    simp only [phiVal, mapPhi, find_mapPhi]
    rcases hf : φ.incoming.find? (·.2 == p) with _ | q
    · simp [hf]
    · have hq2 : q.2 = p := by simpa using List.find?_some hf
      simp [hf, h q (List.mem_of_find?_eq_some hf) (by rw [hq2])]

theorem phiVals_mapOps' {g : Operand → Operand} {e₁ e₂ : H.HEnv} (prev : Option Nat) :
    ∀ (phis : List Phi), (∀ φ ∈ phis, ∀ q ∈ φ.incoming, prev = some q.2 →
      H.evalOp e₁ (g q.1) = H.evalOp e₂ q.1) →
      phiVals e₁ prev (phis.map (mapPhi g)) = phiVals e₂ prev phis
  | [], _ => rfl
  | φ :: phis, h => by
    have hrest := phiVals_mapOps' (g := g) prev phis
      (fun φ' hφ' => h φ' (List.mem_cons_of_mem _ hφ'))
    simp only [phiVals, List.map_cons, List.mapM_cons] at hrest ⊢
    rw [hrest, phiVal_mapOps' prev (h φ (List.mem_cons_self ..))]

/-- Entering an aligned block from the same predecessor: the output's phis, which are the input's
    renamed, take related values, if the operands taken from that predecessor are keys. -/
theorem enter_sim' {structs : List (String × List Ty)} {keys : List Nat} {ren : Nat → Nat}
    {ρ : Inj} {e' e : HEnv} {prev : Option Nat} {b b' : HBlock}
    (hk : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, prev = some q.2 → ∀ x ∈ q.1.ids, x ∈ keys)
    (hph : b'.phis = b.phis.map (mapPhi (renOp ren)))
    (hpl : ∀ φ ∈ b.phis, Plain keys ren φ.dst) (he : EnvM keys ren ρ e' e) {e₁' : HEnv}
    (h : H.enter structs e' prev b' = some e₁') :
    ∃ e₁, H.enter structs e prev b = some e₁ ∧ EnvM keys ren ρ e₁' e₁ := by
  rw [enter_phiVals] at h ⊢
  rcases hv : phiVals e' prev b'.phis with _ | vs'
  · rw [hv] at h; simp at h
  rw [hv] at h
  simp only [Option.bind_some] at h
  rw [hph, phiVals_mapOps' prev b.phis
    (fun φ hφ q hq hp => (evalOp_pull (hk φ hφ q hq hp)).symm)] at hv
  obtain ⟨vs, hvs, hrel⟩ := S11a.phiVals_rel he.pull prev b.phis hv
  rw [hvs]
  simp only [Option.bind_some]
  rw [hph] at h
  have hds : (b.phis.map (mapPhi (renOp ren))).map (fun phi => (phi.dst, phi.ty)) =
      b.phis.map fun phi => (phi.dst, phi.ty) := by
    simp [List.map_map, Function.comp_def, mapPhi]
  rw [hds] at h
  exact he.bindVals structs hrel (fun d hd => by
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact hpl φ hφ) h

theorem EnvM.keys_mono {keys keys' : List Nat} {ren : Nat → Nat} {ρ : Inj} {e' e : HEnv}
    (h : EnvM keys ren ρ e' e) (hs : ∀ x ∈ keys', x ∈ keys) : EnvM keys' ren ρ e' e :=
  fun k hk v' hv => h k (hs k hk) v' hv

/-- Entering the output's block and the input's: the environments are related (at the keys, which
    hold the operands the phis take), and differ from the earlier ones at the phis' results only. -/
theorem enter_rel (G : Spec structs f f' m geps lds) {prev : Option Nat} {blk ob : HBlock}
    (hbi : BlockIn f.ids blk) (hph : ob.phis = blk.phis.map (mapPhi (renOp (m.rn))))
    (hdst' : ∀ φ ∈ ob.phis, φ.dst ∈ f'.ids) {w : InjW} {e' e : HEnv} {K : List Nat}
    (hK0 : ∀ x ∈ keys0 f m, x ∈ K)
    (hK : ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, prev = some q.2 → ∀ x ∈ q.1.ids, x ∈ K)
    (henv : EnvM K (m.rn) w.inj e' e) {e₁' : HEnv}
    (hen : (HLang c I).enter e' prev ob = some e₁') :
    ∃ e₁, (HLang c I).enter e prev blk = some e₁ ∧
      EnvM K (m.rn) w.inj e₁' e₁ ∧
      (∀ x, x ∉ blk.phis.map (·.dst) → e₁'[x]? = e'[x]?) ∧
      (∀ x, x ∉ blk.phis.map (·.dst) → e₁[x]? = e[x]?) ∧
      (∀ x ∈ blk.phis.map (·.dst), x ∈ f.ids ∧ x ∈ f'.ids) := by
  have hphK : ∀ x ∈ blk.phis.map (·.dst), x ∈ f.ids ∧ x ∈ f'.ids := by
    intro x hx
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
    exact ⟨hbi.phiDst φ hφ, hdst' (mapPhi (renOp (m.rn)) φ)
      (by rw [hph]; exact List.mem_map_of_mem hφ)⟩
  have hplain : ∀ φ ∈ blk.phis, Plain K (m.rn) φ.dst := fun φ hφ => by
    have hd' := hdst' (mapPhi (renOp (m.rn)) φ) (by rw [hph]; exact List.mem_map_of_mem hφ)
    have hd := hbi.phiDst φ hφ
    exact G.plainK (hK0 φ.dst (mem_keys0.mpr ⟨hd, fun h => G.viewsK _ h hd'⟩)) hd hd'
  have hen' : H.enter c.structs e' prev ob = some e₁' := (enter_eq c I e' _ ob).trans hen
  obtain ⟨e₁, hen₁, henv₁⟩ := enter_sim' hK hph hplain henv hen'
  have hphd : ob.phis.map (·.dst) = blk.phis.map (·.dst) := by rw [hph]; simp [mapPhi]
  exact ⟨e₁, (enter_eq c I e _ blk).symm.trans hen₁, henv₁,
    fun x hx => enter_get hen' x (by rw [hphd]; exact hx), enter_get hen₁, hphK⟩

/-- The entry block has no phis. -/
theorem entry_phis_nil {f : HFunc} (hP : hPre f = true) {e : HBlock} (he : f.blocks.head? = some e) :
    e.phis = [] := by
  have hc := hPre_cfgOk hP
  unfold Func.cfgOk at hc
  rw [skel_head f he] at hc
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
  simpa [H.HBlock.skel] using hc.1.1

/-- The entry block, after the slots: no `agg.make` result is in scope. -/
theorem inv_entry (G : Spec structs f f' m geps lds) {b : Nat} {blk ob : HBlock}
    (hb : f.block? b = some blk) (hnp : blk.phis = [])
    (hph : ob.phis = (blk.phis.filter fun φ => Ty.value φ.ty).map (mapPhi (renOp (m.rn))))
    (hdst' : ∀ φ ∈ ob.phis, φ.dst ∈ f'.ids) {w : InjW} {e' e : HEnv} {st' st : H.State}
    (henv : EnvM (keys0 f m) (m.rn) w.inj e' e) (hna : NoAgg ((aggDefs f).map (·.1)) e')
    (hbinv : BlockInv f c.structs e none b) (hstw : StRelW w st' st) {e₁' : HEnv}
    (hen : (HLang c I).enter e' none ob = some e₁') :
    ∃ e₁, (HLang c I).enter e none blk = some e₁ ∧
      ∀ {C' : CallRel (HLang c I)} {rest : List HStmt} {o' : BOut H.Val H.State H.Outcome},
        ExecBodyO (HLang c I) C' e₁' (slotStmts m.slots ++ rest) st' o' →
        ∃ e₂' st₂', ExecBodyO (HLang c I) C' e₂' rest st₂' o' ∧
          Inv c f m w b 0 e₂' e₁ st₂' st := by
  have hph' : ob.phis = blk.phis.map (mapPhi (renOp (m.rn))) := by
    rw [hnp] at hph ⊢
    simpa using hph
  obtain ⟨e₁, hen₁, henv₁, hfr', -, hphK⟩ :=
    enter_rel G (Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hb)) hph' hdst' (K := keys0 f m)
      (fun x hx => hx) (fun φ hφ q hq hp => by cases hp) henv hen
  refine ⟨e₁, hen₁, fun {C' rest o'} h => ?_⟩
  have hpt := point_zero G.hP hbinv hb hen₁
  have hnd : (m.slots.map (·.1)).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp G.new_nodup).1).1).1
  have hna₁ : NoAgg ((aggDefs f).map (·.1)) e₁' := fun a ha => by
    rw [hfr' a (fun hx => G.repK a (List.mem_append_left _ ha) (hphK a hx).2)]
    exact hna a ha
  obtain ⟨e₂', st₂', hrest, hs₂, hfr, -, -, hok⟩ :=
    slots_run m.slots rest e₁' st' st w o' hnd hstw h
  have hroot : f.dom.idom.find? b = none := hbinv.2.2
  refine ⟨e₂', st₂', hrest, hs₂,
    envM_frame (fun x hx k hk => G.ren_ne_slot (mem_keys0.mp hk).1 hx) hfr henv₁,
    ?_, noAgg_frame (fun x hx => G.slot_notK hx) hfr hna₁, hpt, hok, ?_, ?_, ?_, hbinv.reach, ?_⟩
  · intro x l hl hdom
    obtain ⟨ba, ka, hSa⟩ := G.views_stmtAt (List.mem_map_of_mem (f := (·.1))
      (Steps.mem_of_lookup hl))
    exact absurd hdom (no_domAt_entry (uniqueDefs_of G.hP) hroot hSa)
  · intro a d hlk hdom
    exact absurd hdom (aggDefs_not_domAt_entry G.hP hroot hb hnp hlk)
  · intro a d sl hlk hso hdom
    exact absurd hdom (aggDefs_not_domAt_entry G.hP hroot hb hnp hlk)
  · intro r T addr pairs hlk hsn hdom
    exact absurd hdom (aggDefs_not_domAt_entry G.hP hroot hb hnp hlk)
  · intro d hd
    rcases hd.inv with rfl | ⟨i, hi, -⟩
    · exact hbinv.reach
    · rw [hroot] at hi; cases hi

theorem phiVal_of_find {e : HEnv} {p : Nat} {φ : Phi} {o : Operand} {v : H.Val}
    (hf : φ.incoming.find? (·.2 == p) = some (o, p)) (hv : H.evalOp e o = some v) :
    phiVal e (some p) φ = some v := by
  simp [phiVal, hf, hv]

/-- The aggregate phis of a block the invariant holds before are filled by the copies: the copies
    are those of the block's aggregate phis (or there is none, as the edge is no `jump` to it). -/
theorem copies_cover {all : List HBlock} {pblk blk : HBlock} {cp : List (Nat × Ty × Operand)}
    (hcp : copiesOf all pblk = .ok cp) (hedge : edgeOk all pblk = true) {b : Nat}
    (hd : b ∈ pblk.term.succs) (hb : all.find? (·.id == b) = some blk)
    (hnd : (blk.phis.map (·.dst)).Nodup) :
    (∀ φ ∈ blk.phis, Ty.value φ.ty = false → ∃ cpi ∈ cp, cpi.1 = φ.dst ∧ cpi.2.1 = φ.ty ∧
      φ.incoming.find? (·.2 == pblk.id) = some (cpi.2.2, pblk.id)) ∧
    (∀ cpi ∈ cp, ∃ φ ∈ blk.phis, Ty.value φ.ty = false ∧ cpi.1 = φ.dst ∧ cpi.2.1 = φ.ty) := by
  by_cases hj : pblk.term = .base (.jump b)
  · obtain ⟨hmap, hmem⟩ := copiesOf_jump hcp hj hb
    refine ⟨fun φ hφ hv => ?_, fun cpi hcpi => ?_⟩
    · have hin : φ.dst ∈ cp.map (·.1) := by
        rw [hmap]
        exact List.mem_map.mpr ⟨φ, List.mem_filter.mpr ⟨hφ, by simpa using hv⟩, rfl⟩
      obtain ⟨cpi, hcpi, hc1⟩ := List.mem_map.mp hin
      obtain ⟨φ', hφ', hv', h1, h2, h3⟩ := hmem cpi hcpi
      have hdd : φ'.dst = φ.dst := h1.symm.trans hc1
      have hφφ' : φ' = φ := by
        exact List.inj_on_of_nodup_map hnd hφ' hφ hdd
      subst hφφ'
      exact ⟨cpi, hcpi, hc1, h2, h3⟩
    · obtain ⟨φ', hφ', hv', h1, h2, -⟩ := hmem cpi hcpi
      exact ⟨φ', hφ', hv', h1, h2⟩
  · have hcp0 : cp = [] := by
      rcases copiesOf_nil_or hcp with h0 | ⟨t, tb, hterm, -⟩
      · exact h0
      · exfalso
        have : b = t := by
          rw [hterm] at hd
          simpa [HTerm.succs, Term.succs] using hd
        subst this
        exact hj hterm
    subst hcp0
    refine ⟨fun φ hφ hv => ?_, fun cpi hcpi => by simp at hcpi⟩
    exfalso
    simp only [edgeOk, List.all_eq_true] at hedge
    have h := hedge b hd
    simp only [hb, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have := h φ hφ
      rw [hv] at this
      exact absurd this (by simp)
    · exact hj h

/-- Entering a block whose aggregate phis the output does not have: the output enters with its
    value phis, the input with all; the environments are related at the keys, the output's
    differs from the earlier one at the value phis' results only, the input's at all the phis'. -/
theorem enter_rel_agg (G : Spec structs f f' m geps lds) {pb : Nat} {blk ob : HBlock}
    (hbi : BlockIn f.ids blk)
    (hph : ob.phis = (blk.phis.filter fun φ => Ty.value φ.ty).map (mapPhi (renOp (m.rn))))
    (hdst' : ∀ φ ∈ ob.phis, φ.dst ∈ f'.ids) {w : InjW} {e' e : HEnv} {K : List Nat}
    (hK0 : ∀ x ∈ keys0 f m, x ∈ K)
    (hK : ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, some pb = some q.2 → ∀ x ∈ q.1.ids, x ∈ K)
    (henv : EnvM K (m.rn) w.inj e' e) (hna : NoAgg ((aggDefs f).map (·.1)) e')
    (hnd : (blk.phis.map (·.dst)).Nodup)
    (hD : ∀ φ ∈ blk.phis, Ty.value φ.ty = false → φ.dst ∈ (aggDefs f).map (·.1))
    (hagg : ∀ φ ∈ blk.phis, Ty.value φ.ty = false →
      ∃ v, phiVal e (some pb) φ = some v ∧ v.fitsIn c.structs φ.ty = true) {e₁' : HEnv}
    (hen : (HLang c I).enter e' (some pb) ob = some e₁') :
    ∃ e₁, (HLang c I).enter e (some pb) blk = some e₁ ∧ EnvM K (m.rn) w.inj e₁' e₁ ∧
      (∀ x, x ∉ ob.phis.map (·.dst) → e₁'[x]? = e'[x]?) ∧
      (∀ x, x ∉ blk.phis.map (·.dst) → e₁[x]? = e[x]?) ∧
      (∀ x ∈ blk.phis.map (·.dst), x ∈ f.ids) ∧ (∀ x ∈ ob.phis.map (·.dst), x ∈ f'.ids) ∧
      (∀ φ ∈ blk.phis, ∃ v, phiVal e (some pb) φ = some v ∧ v.fitsIn c.structs φ.ty = true ∧
        e₁[φ.dst]? = some v) := by
  let bv : HBlock := { blk with phis := blk.phis.filter fun φ => Ty.value φ.ty }
  have hbv : BlockIn f.ids bv :=
    ⟨fun φ hφ => hbi.phiDst φ (List.mem_of_mem_filter hφ),
     fun φ hφ q hq x hx => hbi.phiOps φ (List.mem_of_mem_filter hφ) q hq x hx,
     hbi.dsts, hbi.ops, hbi.term⟩
  obtain ⟨e₁v, hen_v, henv_v, -, -, -⟩ :=
    enter_rel G hbv hph hdst' hK0
      (fun φ hφ q hq hp x hx => hK φ (List.mem_of_mem_filter hφ) q hq hp x hx) henv hen
  have hen_v' : H.enter c.structs e (some pb) bv = some e₁v := (enter_eq c I e _ bv).trans hen_v
  have hen' : H.enter c.structs e' (some pb) ob = some e₁' := (enter_eq c I e' _ ob).trans hen
  have hndv : (bv.phis.map (·.dst)).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hnd
  rw [enter_phiVals] at hen_v'
  obtain ⟨valsV, hpvV, hbV⟩ : ∃ vals, phiVals e (some pb) bv.phis = some vals ∧
      H.bindVals c.structs e (bv.phis.map fun φ => (φ.dst, φ.ty)) vals = some e₁v := by
    rcases hv : phiVals e (some pb) bv.phis with _ | vals
    · rw [hv] at hen_v'; simp at hen_v'
    · rw [hv] at hen_v'
      exact ⟨vals, rfl, hen_v'⟩
  have hvalφ : ∀ φ ∈ blk.phis, Ty.value φ.ty = true → ∃ v, phiVal e (some pb) φ = some v ∧
      v.fitsIn c.structs φ.ty = true ∧ e₁v[φ.dst]? = some v := fun φ hφ hv =>
    enter_phis_get bv.phis valsV e e₁v hpvV hbV hndv φ (List.mem_filter.mpr ⟨hφ, hv⟩)
  have hall : ∀ φ ∈ blk.phis, ∃ v, phiVal e (some pb) φ = some v ∧
      v.fitsIn c.structs φ.ty = true := by
    intro φ hφ
    by_cases hv : Ty.value φ.ty = true
    · obtain ⟨v, h1, h2, -⟩ := hvalφ φ hφ hv
      exact ⟨v, h1, h2⟩
    · exact hagg φ hφ (by simpa using hv)
  obtain ⟨vals, e₁, hpv, hb⟩ := enter_exists blk.phis e hall
  have hentry : H.enter c.structs e (some pb) blk = some e₁ := by
    rw [enter_phiVals, hpv]
    exact hb
  have hget := fun φ (hφ : φ ∈ blk.phis) => enter_phis_get blk.phis vals e e₁ hpv hb hnd φ hφ
  have hphd : ∀ y ∈ ob.phis.map (·.dst), y ∈ blk.phis.map (·.dst) := by
    intro y hy
    rw [hph] at hy
    obtain ⟨φ', hφ', rfl⟩ := List.mem_map.mp hy
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
    exact List.mem_map.mpr ⟨φ, List.mem_of_mem_filter hφ, rfl⟩
  refine ⟨e₁, (enter_eq c I e _ blk).symm.trans hentry, ?_,
    fun x hx => enter_get hen' x hx, enter_get hentry,
    fun x hx => ?_, fun x hx => ?_, hget⟩
  · intro k hk v' hv'
    obtain ⟨v, hv, hr⟩ := henv_v k hk v' hv'
    refine ⟨v, ?_, hr⟩
    by_cases hk' : k ∈ blk.phis.map (·.dst)
    · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hk'
      by_cases hval : Ty.value φ.ty = true
      · obtain ⟨v₂, hpv₂, -, hge₂⟩ := hvalφ φ hφ hval
        obtain ⟨v₃, hpv₃, -, hge₃⟩ := hget φ hφ
        rw [hpv₂] at hpv₃
        have hv₂₃ : v₂ = v₃ := Option.some.inj hpv₃
        rw [hge₂] at hv
        have hvv₂ : v₂ = v := Option.some.inj hv
        rw [hge₃, ← hvv₂, hv₂₃]
      · exfalso
        have hDa := hD φ hφ (by simpa using hval)
        rw [G.rn_agg hDa] at hv'
        have hnot : φ.dst ∉ ob.phis.map (·.dst) := fun hm => by
          obtain ⟨φ', hφ', hd⟩ := List.mem_map.mp hm
          exact G.repK φ.dst (List.mem_append_left _ hDa) (hd ▸ hdst' φ' hφ')
        rw [enter_get hen' φ.dst hnot, hna φ.dst hDa] at hv'
        cases hv'
    · rw [enter_get hentry k hk']
      rw [enter_get hen_v' k (fun hm => hk' (by
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨φ, List.mem_of_mem_filter hφ, rfl⟩))] at hv
      exact hv
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
    exact hbi.phiDst φ hφ
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
    exact hdst' φ hφ

/-- A block entered from a block whose end the invariant holds at, after the copies of the
    edge's aggregate phis. -/
theorem inv_enter (G : Spec structs f f' m geps lds) {pb b : Nat} {pblk blk ob : HBlock}
    (hpb : f.block? pb = some pblk) (hb : f.block? b = some blk) (hd : b ∈ pblk.term.succs)
    (hph : ob.phis = (blk.phis.filter fun φ => Ty.value φ.ty).map (mapPhi (renOp (m.rn))))
    (hdst' : ∀ φ ∈ ob.phis, φ.dst ∈ f'.ids)
    (hphis : ∀ φ ∈ blk.phis, Ty.value φ.ty = false →
      (aggDefs f).lookup φ.dst = some (.phi φ.ty) ∧ ∃ ls, aggLayout c.structs φ.ty = some ls)
    {cp : List (Nat × Ty × Operand)} (hcp : copiesOf f.blocks pblk = .ok cp)
    (hedge : edgeOk f.blocks pblk = true) {w : InjW} {e₁' e' e : HEnv} {st₁' st' st : H.State}
    (hinv : Inv c f m w pb pblk.body.length e₁' e st₁' st)
    (hpost : PostCp c f m w cp e₁' st₁' e' st' e st) {e'' : HEnv}
    (hen : (HLang c I).enter e' (some pb) ob = some e'') :
    ∃ e₁, (HLang c I).enter e (some pb) blk = some e₁ ∧ Inv c f m w b 0 e'' e₁ st' st := by
  obtain ⟨hstw, hF2, hslots, hF4, hF5⟩ := hpost
  have hU := uniqueDefs_of G.hP
  have hbi := Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hb)
  have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hpid : pblk.id = pb := by simpa using List.find?_some hpb
  have hnd : (blk.phis.map (·.dst)).Nodup := by
    simpa [H.HBlock.skel] using
      hU.phis (List.mem_map_of_mem (f := H.HBlock.skel) hbm)
  obtain ⟨hcov, hcpsub⟩ := copies_cover hcp hedge hd hb hnd
  -- the keys: the unrenamed ids, and what the phis take from `pb`
  let K : List Nat := keys0 f m ++
    blk.phis.flatMap fun φ => (φ.incoming.filter (·.2 == pb)).flatMap fun q => q.1.ids
  have hKmem : ∀ x, x ∈ K ↔ x ∈ keys0 f m ∨ ∃ φ ∈ blk.phis, ∃ q ∈ φ.incoming, q.2 = pb ∧
      x ∈ q.1.ids := by
    intro x
    simp only [K, List.mem_append, List.mem_flatMap, List.mem_filter, beq_iff_eq]
    constructor
    · rintro (h | ⟨φ, hφ, q, ⟨hq, hq2⟩, hx⟩)
      · exact .inl h
      · exact .inr ⟨φ, hφ, q, hq, hq2, hx⟩
    · rintro (h | ⟨φ, hφ, q, hq, hq2, hx⟩)
      · exact .inl h
      · exact .inr ⟨φ, hφ, q, ⟨hq, hq2⟩, hx⟩
  have hKf : ∀ x ∈ K, x ∈ f.ids := by
    intro x hx
    rcases (hKmem x).mp hx with h | ⟨φ, hφ, q, hq, -, hxq⟩
    · exact (mem_keys0.mp h).1
    · exact hbi.phiOps φ hφ q hq x hxq
  have hbinv := blockInv_of_point G.hP hpb hinv.reach hinv.pt hd
  -- the output's environment after the copies is related to the input's
  have hfid : ∀ k ∈ f.ids, (m.rn k ∈ f.ids ∨ m.rn k ∈ m.snapIds ∨ m.rn k ∈ m.slots.map (·.1) ∨
      m.rn k ∈ m.ren.map (·.2)) := by
    intro k hk
    rcases G.rn_cases hk with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
  have henvK₁ : EnvM K (m.rn) w.inj e₁' e := by
    refine hinv.envOps G fun x hx => ⟨hKf x hx, fun hxv => ?_⟩
    rcases (hKmem x).mp hx with h | ⟨φ, hφ, q, hq, hq2, hxq⟩
    · exact absurd hxv (mem_keys0.mp h).2
    · exact phi_ops_domAt G.hP hpb hb hbinv.reach hinv.reach φ hφ q hq hq2 x hxq
  have henvK : EnvM K (m.rn) w.inj e' e := fun k hk v' hv' => by
    rw [hF2 _ (hfid k (hKf k hk))] at hv'
    exact henvK₁ k hk v' hv'
  have hna' : NoAgg ((aggDefs f).map (·.1)) e' := fun a ha => by
    rw [hF2 a (.inl (aggDefs_ids ha))]
    exact hinv.noAgg a ha
  -- the aggregate phis take values the input has
  have hagg : ∀ φ ∈ blk.phis, Ty.value φ.ty = false →
      ∃ v, phiVal e (some pb) φ = some v ∧ v.fitsIn c.structs φ.ty = true := by
    intro φ hφ hv
    obtain ⟨cpi, hcpi, h1, h2, h3⟩ := hcov φ hφ hv
    obtain ⟨x, sl, b₀, us, v, hox, -, -, hev, hfit, -, -⟩ := hF5 cpi hcpi
    have h3' : φ.incoming.find? (·.2 == pb) = some (cpi.2.2, pb) := by simpa [hpid] using h3
    exact ⟨v, phiVal_of_find h3' (by rw [hox]; exact hev), h2 ▸ hfit⟩
  obtain ⟨e₁, hen₁, henv, hfr', hg, hphK, hphK', hget⟩ :=
    enter_rel_agg G hbi hph hdst' (K := K) (fun x hx => (hKmem x).mpr (.inl hx))
      (fun φ hφ q hq hp x hx => (hKmem x).mpr (.inr ⟨φ, hφ, q, hq, by simpa using hp.symm, hx⟩))
      henvK hna' hnd (fun φ hφ hv => List.mem_map_of_mem (f := (·.1))
        (Steps.mem_of_lookup (hphis φ hφ hv).1)) hagg hen
  refine ⟨e₁, hen₁, ?_⟩
  have hpt := point_zero G.hP hbinv hb hen₁
  have hnotD : ∀ a ∈ (aggDefs f).map (·.1), a ∉ ob.phis.map (·.dst) := fun a ha hx => by
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
    exact G.repK φ.dst (List.mem_append_left _ ha) (hdst' φ hφ)
  have hnotS : ∀ p ∈ m.slots, p.1 ∉ blk.phis.map (·.dst) := fun p hp hx =>
    G.slot_notK (List.mem_map_of_mem (f := (·.1)) hp) (hphK p.1 hx)
  have hpb' : f.skel.block? pb = some pblk.skel := by rw [skel_block?, hpb]; rfl
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  obtain ⟨e₀, hroot, hre⟩ := root_anc G.hP hb hbinv.reach
  have hedge' : Steps.Edge f.skel pb b := edge_skel.mpr ⟨pblk, hpb, hd⟩
  -- an aggregate in scope that is not a phi of the block was in scope at the end of `pb`
  have hkey : ∀ a d, (aggDefs f).lookup a = some d → DomAt f.skel f.dom b 0 a →
      a ∉ blk.phis.map (·.dst) → DomAt f.skel f.dom pb pblk.body.length a := by
    intro a d hlk hdom hnot
    by_cases hnp : ∀ T, d ≠ .phi T
    · obtain ⟨ba₀, ka₀, hSa₀⟩ := aggDefs_stmtAt G.hP hlk hnp
      have := domAt_edge hU (hPre_valid G.hP) hinv.reach hedge' hpb' hSa₀ hdom
      simpa [H.HBlock.skel] using this
    · obtain ⟨T, rfl⟩ : ∃ T, d = .phi T := by
        by_contra hh
        exact hnp fun T hT => hh ⟨T, hT⟩
      obtain ⟨ba, hPh⟩ := aggDefs_phiAt G.hP hlk
      have hba : ba ≠ b := by
        intro hbb
        subst hbb
        obtain ⟨blk', hblk', hmem'⟩ := hPh
        rw [hbs] at hblk'
        cases hblk'
        exact hnot (by simpa [H.HBlock.skel] using hmem')
      have := domAt_edge_phi hU (hPre_valid G.hP) hinv.reach hedge' hPh hba hdom (blkp := pblk.skel)
      simpa [H.HBlock.skel] using this
  have hkeyS : ∀ a, (∃ ba ka, StmtAt f.skel ba ka a) → DomAt f.skel f.dom b 0 a →
      DomAt f.skel f.dom pb pblk.body.length a ∧ a ∉ blk.phis.map (·.dst) := by
    intro a ⟨ba₀, ka₀, hSa₀⟩ hdom
    refine ⟨?_, fun hm => ?_⟩
    · have := domAt_edge hU (hPre_valid G.hP) hinv.reach hedge' hpb' hSa₀ hdom
      simpa [H.HBlock.skel] using this
    · obtain ⟨φ, hφ, hφa⟩ := List.mem_map.mp hm
      exact StmtAt.not_phi hU hSa₀ (List.mem_map_of_mem (f := H.HBlock.skel)
        (List.mem_of_find?_eq_some hb)) (φ := φ) hφ hφa
  have hphd : ∀ y ∈ ob.phis.map (·.dst), y ∈ blk.phis.map (·.dst) := by
    intro y hy
    rw [hph] at hy
    obtain ⟨φ', hφ', rfl⟩ := List.mem_map.mp hy
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
    exact List.mem_map.mpr ⟨φ, List.mem_of_mem_filter hφ, rfl⟩
  have hphiAgg : ∀ a ∈ blk.phis.map (·.dst), a ∈ (aggDefs f).map (·.1) → ∃ φ ∈ blk.phis,
      φ.dst = a ∧ Ty.value φ.ty = false := by
    intro a ha haD
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp ha
    refine ⟨φ, hφ, rfl, ?_⟩
    by_contra hv
    have hv' : Ty.value φ.ty = true := by simpa using hv
    have : φ.dst ∈ ob.phis.map (·.dst) := by
      rw [hph]
      exact List.mem_map.mpr ⟨mapPhi (renOp (m.rn)) φ, List.mem_map.mpr ⟨φ,
        List.mem_filter.mpr ⟨hφ, hv'⟩, rfl⟩, rfl⟩
    obtain ⟨φ', hφ', hd'⟩ := List.mem_map.mp this
    exact G.repK φ.dst (List.mem_append_left _ haD) (hd' ▸ hdst' φ' hφ')
  refine ⟨hstw, EnvM.keys_mono henv (fun x hx => (hKmem x).mpr (.inl hx)), ?_, ?_, hpt, ?_, ?_,
    ?_, ?_, hbinv.reach, ?_⟩
  · intro x l hl hdom v' hv'
    obtain ⟨hdom', hxph⟩ := hkeyS x (G.views_stmtAt (List.mem_map_of_mem (f := (·.1))
      (Steps.mem_of_lookup hl))) hdom
    have hlm : l ∈ m.snapIds := G.views_snap (x, l) (Steps.mem_of_lookup hl)
    have hlph : l ∉ blk.phis.map (·.dst) := fun hx => G.snapK l hlm (hphK l hx)
    rw [hfr' l (fun hm => hlph (hphd l hm)), hF2 l (.inr (.inl hlm))] at hv'
    obtain ⟨v, hv, hr⟩ := hinv.viewV x l hl hdom' v' hv'
    exact ⟨v, by rw [hg x hxph]; exact hv, hr⟩
  · intro a ha
    rw [hfr' a (hnotD a ha), hF2 a (.inl (aggDefs_ids ha))]
    exact hinv.noAgg a ha
  · exact slots_frame hslots (fun p hp => hfr' p.1 (fun hm => hnotS p hp (hphd _ hm)))
      fun _ _ h₂ => ⟨_, h₂, rfl, rfl⟩
  · intro a d hlk hdom
    by_cases ha : a ∈ blk.phis.map (·.dst)
    · obtain ⟨φ, hφ, hdst, hv⟩ := hphiAgg a ha (List.mem_map_of_mem (f := (·.1))
        (Steps.mem_of_lookup hlk))
      obtain ⟨hlkφ, ls, hlay⟩ := hphis φ hφ hv
      rw [hdst] at hlkφ
      rw [hlk] at hlkφ
      cases hlkφ
      obtain ⟨v, -, hfit, hge⟩ := hget φ hφ
      obtain ⟨-, -, hleaves, -⟩ := aggLayout_spec hlay
      obtain ⟨vs, rfl⟩ := fitsIn_isAgg hleaves hv hfit
      refine ⟨vs, b, by rw [← hdst]; exact hge, hfit, blk.skel, hbs, ?_⟩
      exact List.mem_map.mpr ⟨φ, by simpa [H.HBlock.skel] using hφ, hdst⟩
    · have hdom' := hkey a d hlk hdom ha
      have hv := hinv.virt a d hlk hdom'
      cases d with
      | make T args =>
        obtain ⟨vs, ba, ka, hea, hvs, hfit, hSa, hopsd⟩ := hv
        refine ⟨vs, ba, ka, by rw [hg a ha]; exact hea, ?_, hfit, hSa, hopsd⟩
        have hag : ∀ o ∈ args.filterMap AggArg.operand?, ∀ x ∈ o.ids, e₁[x]? = e[x]? := by
          intro o ho x hx
          apply hg x
          intro hxm
          have hxo : o = .var x := Operand.eq_var_of_mem_ids hx
          exact no_clobber_phi hU hroot hre hbs hxm hSa hdom (hopsd o ho x hxo)
        rw [mapM_evalAggArg_agree hag]
        exact hvs
      | ext T s' j' =>
        obtain ⟨vs, ba, ka, fs, hea, hfit, hSa, hdsrc, hes, hfsj⟩ := hv
        refine ⟨vs, ba, ka, fs, by rw [hg a ha]; exact hea, hfit, hSa, hdsrc, ?_, hfsj⟩
        rw [hg s' (fun hxm => no_clobber_phi hU hroot hre hbs hxm hSa hdom hdsrc)]
        exact hes
      | load T addr =>
        obtain ⟨vs, ba, ka, hea, hfit, hSa⟩ := hv
        exact ⟨vs, ba, ka, by rw [hg a ha]; exact hea, hfit, hSa⟩
      | phi T =>
        obtain ⟨vs, ba, hea, hfit, hPa⟩ := hv
        exact ⟨vs, ba, by rw [hg a ha]; exact hea, hfit, hPa⟩
  · intro a d sl hlk hso hdom
    obtain ⟨d₃, -, hsT⟩ := G.slotOf_slots (a, sl) (Steps.mem_of_lookup hso)
    have hslS : sl ∈ m.slots.map (·.1) :=
      List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hsT)
    have hsph : sl ∉ blk.phis.map (·.dst) := fun hx => G.slot_notK hslS (hphK sl hx)
    have hsle : e''[sl]? = e₁'[sl]? := by
      rw [hfr' sl (fun hm => hsph (hphd sl hm)), hF2 sl (.inr (.inr (.inl hslS)))]
    by_cases ha : a ∈ blk.phis.map (·.dst)
    · obtain ⟨φ, hφ, hdst, hv⟩ := hphiAgg a ha (List.mem_map_of_mem (f := (·.1))
        (Steps.mem_of_lookup hlk))
      obtain ⟨cpi, hcpi, h1, h2, h3⟩ := hcov φ hφ hv
      obtain ⟨x, sl', b', us', v, hox, hso', hep', hev, hfit, hrel, hcells⟩ := hF5 cpi hcpi
      rw [h1, hdst, hso] at hso'
      have hsl' : sl = sl' := Option.some.inj hso'
      obtain ⟨v₃, hpv₃, -, hge⟩ := hget φ hφ
      have h3' : φ.incoming.find? (·.2 == pb) = some (cpi.2.2, pb) := by simpa [hpid] using h3
      have hpvv : phiVal e (some pb) φ = some v :=
        phiVal_of_find h3' (by rw [hox]; exact hev)
      rw [hpvv] at hpv₃
      have hv₃ : v = v₃ := Option.some.inj hpv₃
      refine ⟨b', us', v, ?_, ?_, hrel, hcells⟩
      · rw [hsle, hsl']; exact hep'
      · rw [hdst] at hge
        rw [hge, hv₃]
    · have hdom' := hkey a d hlk hdom ha
      obtain ⟨b₀, us', v, hep, hea, hrel, hcells⟩ := hinv.cont a d sl hlk hso hdom'
      have hnc : sl ∉ cpSlots m cp := by
        intro hm
        obtain ⟨cpi, hcpi, hlk'⟩ := List.mem_filterMap.mp hm
        obtain ⟨φ, hφ, -, h1, -⟩ := hcpsub cpi hcpi
        have haa := lookup_inj G.slotOf_nodup hlk' hso
        exact ha (List.mem_map.mpr ⟨φ, hφ, by rw [← h1, haa]⟩)
      have hblkeq := hF4 sl hslS hnc b₀ hep
      refine ⟨b₀, us', v, by rw [hsle]; exact hep, by rw [hg a ha]; exact hea, hrel, fun j hj => ?_⟩
      rw [cellsAt_congr hblkeq]
      exact hcells j hj
  · intro r T addr pairs hlk hsn hdom
    obtain ⟨hdom', hrph⟩ := hkeyS r (aggDefs_stmtAt G.hP hlk (fun T' h => by cases h)) hdom
    obtain ⟨v, hv, hl⟩ := hinv.snap r T addr pairs hlk hsn hdom'
    refine ⟨v, by rw [hg r hrph]; exact hv, fun idx l hmem => ?_⟩
    obtain ⟨v', vl, hv', hvl, hr⟩ := hl idx l hmem
    have hlm : l ∈ m.snapIds := LegMap.snap_mem' hsn hmem
    have hlph : l ∉ blk.phis.map (·.dst) := fun hx => G.snapK l hlm (hphK l hx)
    exact ⟨v', vl, by rw [hfr' l (fun hm => hlph (hphd l hm)), hF2 l (.inr (.inl hlm))]; exact hv',
      hvl, hr⟩
  · intro d' hd'
    rcases Steps.DomTree.anc_of_edge (hPre_valid G.hP) hinv.reach hedge' hd' with rfl | hanc
    · exact hbinv.reach
    · exact hinv.anc d' hanc

end enter

end Fe.Sonatina.Stage3.Place.MemLeg
