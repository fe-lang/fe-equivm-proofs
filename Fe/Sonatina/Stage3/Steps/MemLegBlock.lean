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
  {D : List (Nat × AggDef)} {m : LegMap} {geps lds : List Nat}

/-- A block of the output is that of the input with the same id, and the entry block of the
    output is aligned as the first only if it is the head. -/
theorem blks_find : ∀ {first : Bool} {bs' bs : List HBlock},
    BlksSpec structs decls D m geps lds first bs' bs → ∀ {id : Nat} {ob : HBlock},
      bs'.find? (·.id == id) = some ob →
      ∃ (bb : HBlock) (fl : Bool), bs.find? (·.id == id) = some bb ∧
        BlkSpec structs decls D m geps lds fl ob bb ∧ (fl = true → first = true ∧ bs'.head? = some ob) ∧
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

theorem blks_head : ∀ {bs' bs : List HBlock}, BlksSpec structs decls D m geps lds true bs' bs →
    ∀ {b' : HBlock}, bs'.head? = some b' →
      ∃ b, bs.head? = some b ∧ BlkSpec structs decls D m geps lds true b' b ∧ b'.id = b.id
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
    (hbm : blk ∈ f.blocks) (hph : ob.phis = blk.phis.map (mapPhi (renOp (m.rn))))
    (hdst' : ∀ φ ∈ ob.phis, φ.dst ∈ f'.ids) {w : InjW} {e' e : HEnv} {K : List Nat}
    (hKf : ∀ x ∈ K, x ∈ f.ids) (hK0 : ∀ x ∈ keys0 f m, x ∈ K)
    (hK : ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, prev = some q.2 → ∀ x ∈ q.1.ids, x ∈ K)
    (henv : EnvM K (m.rn) w.inj e' e) {e₁' : HEnv}
    (hen : (HLang c I).enter e' prev ob = some e₁') :
    ∃ e₁, (HLang c I).enter e prev blk = some e₁ ∧
      EnvM K (m.rn) w.inj e₁' e₁ ∧
      (∀ x, x ∉ blk.phis.map (·.dst) → e₁'[x]? = e'[x]?) ∧
      (∀ x, x ∉ blk.phis.map (·.dst) → e₁[x]? = e[x]?) ∧
      (∀ x ∈ blk.phis.map (·.dst), x ∈ f.ids ∧ x ∈ f'.ids) := by
  have hbi := Cfg.HFunc.blockIn hbm
  have hphK : ∀ x ∈ blk.phis.map (·.dst), x ∈ f.ids ∧ x ∈ f'.ids := by
    intro x hx
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
    exact ⟨hbi.phiDst φ hφ, hdst' (mapPhi (renOp (m.rn)) φ)
      (by rw [hph]; exact List.mem_map_of_mem hφ)⟩
  have hplain : ∀ φ ∈ blk.phis, Plain K (m.rn) φ.dst := fun φ hφ => by
    have hd' := hdst' (mapPhi (renOp (m.rn)) φ) (by rw [hph]; exact List.mem_map_of_mem hφ)
    have hd := hbi.phiDst φ hφ
    exact G.plainK hKf (hK0 φ.dst (mem_keys0.mpr ⟨hd, fun h => G.viewsK _ h hd'⟩)) hd hd'
  have hen' : H.enter c.structs e' prev ob = some e₁' := (enter_eq c I e' _ ob).trans hen
  obtain ⟨e₁, hen₁, henv₁⟩ := enter_sim' hK hph hplain henv hen'
  have hphd : ob.phis.map (·.dst) = blk.phis.map (·.dst) := by rw [hph]; simp [mapPhi]
  exact ⟨e₁, (enter_eq c I e _ blk).symm.trans hen₁, henv₁,
    fun x hx => enter_get hen' x (by rw [hphd]; exact hx), enter_get hen₁, hphK⟩

/-- The entry block, after the slots: no `agg.make` result is in scope. -/
theorem inv_entry (G : Spec structs f f' m geps lds) {b : Nat} {blk ob : HBlock}
    (hb : f.block? b = some blk) (hph : ob.phis = blk.phis.map (mapPhi (renOp (m.rn))))
    (hdst' : ∀ φ ∈ ob.phis, φ.dst ∈ f'.ids) {w : InjW} {e' e : HEnv} {st' st : H.State}
    (henv : EnvM (keys0 f m) (m.rn) w.inj e' e) (hna : NoAgg ((aggDefs f).map (·.1)) e')
    (hbinv : BlockInv f c.structs e none b) (hstw : StRelW w st' st) {e₁' : HEnv}
    (hen : (HLang c I).enter e' none ob = some e₁') :
    ∃ e₁, (HLang c I).enter e none blk = some e₁ ∧
      ∀ {C' : CallRel (HLang c I)} {rest : List HStmt} {o' : BOut H.Val H.State H.Outcome},
        ExecBodyO (HLang c I) C' e₁' (slotStmts m.slots ++ rest) st' o' →
        ∃ e₂' st₂', ExecBodyO (HLang c I) C' e₂' rest st₂' o' ∧
          Inv c f m w b 0 e₂' e₁ st₂' st := by
  obtain ⟨e₁, hen₁, henv₁, hfr', -, hphK⟩ :=
    enter_rel G (List.mem_of_find?_eq_some hb) hph hdst' (K := keys0 f m)
      (fun x hx => (mem_keys0.mp hx).1) (fun x hx => hx)
      (fun φ hφ q hq hp => by cases hp) henv hen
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
    obtain ⟨ba, ka, hSa⟩ := aggDefs_stmtAt G.hP hlk
    exact absurd hdom (no_domAt_entry (uniqueDefs_of G.hP) hroot hSa)
  · intro a d sl hlk hso hdom
    obtain ⟨ba, ka, hSa⟩ := aggDefs_stmtAt G.hP hlk
    exact absurd hdom (no_domAt_entry (uniqueDefs_of G.hP) hroot hSa)
  · intro r T addr pairs hlk hsn hdom
    obtain ⟨ba, ka, hSa⟩ := aggDefs_stmtAt G.hP hlk
    exact absurd hdom (no_domAt_entry (uniqueDefs_of G.hP) hroot hSa)
  · intro d hd
    rcases hd.inv with rfl | ⟨i, hi, -⟩
    · exact hbinv.reach
    · rw [hroot] at hi; cases hi

/-- A block entered from a block whose end the invariant holds at. -/
theorem inv_enter (G : Spec structs f f' m geps lds) {pb b : Nat} {pblk blk ob : HBlock}
    (hpb : f.block? pb = some pblk) (hb : f.block? b = some blk) (hd : b ∈ pblk.term.succs)
    (hph : ob.phis = blk.phis.map (mapPhi (renOp (m.rn))))
    (hdst' : ∀ φ ∈ ob.phis, φ.dst ∈ f'.ids) {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w pb pblk.body.length e' e st' st) {e₁' : HEnv}
    (hen : (HLang c I).enter e' (some pb) ob = some e₁') :
    ∃ e₁, (HLang c I).enter e (some pb) blk = some e₁ ∧ Inv c f m w b 0 e₁' e₁ st' st := by
  have hU := uniqueDefs_of G.hP
  have hbi := Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hb)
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
  have henvK : EnvM K (m.rn) w.inj e' e := by
    refine hinv.envOps G fun x hx => ⟨hKf x hx, fun hxv => ?_⟩
    rcases (hKmem x).mp hx with h | ⟨φ, hφ, q, hq, hq2, hxq⟩
    · exact absurd hxv (mem_keys0.mp h).2
    · exact phi_ops_domAt G.hP hpb hb hbinv.reach hinv.reach φ hφ q hq hq2 x hxq
  obtain ⟨e₁, hen₁, henv, hfr', hg, hphK⟩ :=
    enter_rel G (List.mem_of_find?_eq_some hb) hph hdst' hKf
      (fun x hx => (hKmem x).mpr (.inl hx))
      (fun φ hφ q hq hp x hx => (hKmem x).mpr (.inr ⟨φ, hφ, q, hq, by
        simpa using hp.symm, hx⟩)) henvK hen
  refine ⟨e₁, hen₁, ?_⟩
  have hpt := point_zero G.hP hbinv hb hen₁
  have hnotD : ∀ a ∈ (aggDefs f).map (·.1), a ∉ blk.phis.map (·.dst) := fun a ha hx =>
    G.repK a (List.mem_append_left _ ha) (hphK a hx).2
  have hnotS : ∀ p ∈ m.slots, p.1 ∉ blk.phis.map (·.dst) := fun p hp hx =>
    G.slot_notK (List.mem_map_of_mem (f := (·.1)) hp) (hphK p.1 hx).1
  have hpb' : f.skel.block? pb = some pblk.skel := by rw [skel_block?, hpb]; rfl
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  obtain ⟨e₀, hroot, hre⟩ := root_anc G.hP hb hbinv.reach
  have hedge : Steps.Edge f.skel pb b := edge_skel.mpr ⟨pblk, hpb, hd⟩
  have hkeyS : ∀ a, (∃ ba ka, StmtAt f.skel ba ka a) → DomAt f.skel f.dom b 0 a →
      DomAt f.skel f.dom pb pblk.body.length a ∧ a ∉ blk.phis.map (·.dst) := by
    intro a ⟨ba₀, ka₀, hSa₀⟩ hdom
    refine ⟨?_, fun hm => ?_⟩
    · have := domAt_edge hU (hPre_valid G.hP) hinv.reach hedge hpb' hSa₀ hdom
      simpa [H.HBlock.skel] using this
    · obtain ⟨φ, hφ, hφa⟩ := List.mem_map.mp hm
      exact StmtAt.not_phi hU hSa₀ (List.mem_map_of_mem (f := H.HBlock.skel)
        (List.mem_of_find?_eq_some hb)) (φ := φ) hφ hφa
  have hkey : ∀ a d, (aggDefs f).lookup a = some d → DomAt f.skel f.dom b 0 a →
      DomAt f.skel f.dom pb pblk.body.length a ∧ a ∉ blk.phis.map (·.dst) := fun a d hlk hdom =>
    hkeyS a (aggDefs_stmtAt G.hP hlk) hdom
  refine ⟨hinv.stw, EnvM.keys_mono henv (fun x hx => (hKmem x).mpr (.inl hx)), ?_, ?_, hpt, ?_, ?_, ?_,
    ?_, hbinv.reach, ?_⟩
  · intro x l hl hdom v' hv'
    obtain ⟨hdom', hxph⟩ := hkeyS x (G.views_stmtAt (List.mem_map_of_mem (f := (·.1))
      (Steps.mem_of_lookup hl))) hdom
    have hlm : l ∈ m.snapIds := G.views_snap (x, l) (Steps.mem_of_lookup hl)
    have hlph : l ∉ blk.phis.map (·.dst) := fun hx => G.snapK l hlm (hphK l hx).1
    rw [hfr' l hlph] at hv'
    obtain ⟨v, hv, hr⟩ := hinv.viewV x l hl hdom' v' hv'
    exact ⟨v, by rw [hg x hxph]; exact hv, hr⟩
  · intro a ha
    rw [hfr' a (hnotD a ha)]
    exact hinv.noAgg a ha
  · exact slots_frame hinv.slots (fun p hp => hfr' p.1 (hnotS p hp)) fun _ _ h₂ => ⟨_, h₂, rfl, rfl⟩
  · intro a d hlk hdom
    obtain ⟨hdom', haphi⟩ := hkey a d hlk hdom
    have hv := hinv.virt a d hlk hdom'
    cases d with
    | make T args =>
      obtain ⟨vs, ba, ka, hea, hvs, hfit, hSa, hopsd⟩ := hv
      refine ⟨vs, ba, ka, by rw [hg a haphi]; exact hea, ?_, hfit, hSa, hopsd⟩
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
      refine ⟨vs, ba, ka, fs, by rw [hg a haphi]; exact hea, hfit, hSa, hdsrc, ?_, hfsj⟩
      rw [hg s' (fun hxm => no_clobber_phi hU hroot hre hbs hxm hSa hdom hdsrc)]
      exact hes
    | load T addr =>
      obtain ⟨vs, ba, ka, hea, hfit, hSa⟩ := hv
      exact ⟨vs, ba, ka, by rw [hg a haphi]; exact hea, hfit, hSa⟩
  · intro a d sl hlk hso hdom
    obtain ⟨hdom', haphi⟩ := hkey a d hlk hdom
    obtain ⟨b₀, us', v, hep, hea, hrel, hcells⟩ := hinv.cont a d sl hlk hso hdom'
    obtain ⟨d₃, -, hsT⟩ := G.slotOf_slots (a, sl) (Steps.mem_of_lookup hso)
    have hslS : sl ∈ m.slots.map (·.1) :=
      List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hsT)
    have hsph : sl ∉ blk.phis.map (·.dst) := fun hx => G.slot_notK hslS (hphK sl hx).1
    exact ⟨b₀, us', v, by rw [hfr' sl hsph]; exact hep, by rw [hg a haphi]; exact hea, hrel,
      hcells⟩
  · intro r T addr pairs hlk hsn hdom
    obtain ⟨hdom', hrph⟩ := hkey r _ hlk hdom
    obtain ⟨v, hv, hl⟩ := hinv.snap r T addr pairs hlk hsn hdom'
    refine ⟨v, by rw [hg r hrph]; exact hv, fun idx l hmem => ?_⟩
    obtain ⟨v', vl, hv', hvl, hr⟩ := hl idx l hmem
    have hlm : l ∈ m.snapIds := LegMap.snap_mem' hsn hmem
    have hlph : l ∉ blk.phis.map (·.dst) := fun hx => G.snapK l hlm (hphK l hx).1
    exact ⟨v', vl, by rw [hfr' l hlph]; exact hv', hvl, hr⟩
  · intro d' hd'
    rcases Steps.DomTree.anc_of_edge (hPre_valid G.hP) hinv.reach hedge hd' with rfl | hanc
    · exact hbinv.reach
    · exact hinv.anc d' hanc

end enter

end Fe.Sonatina.Stage3.Place.MemLeg
