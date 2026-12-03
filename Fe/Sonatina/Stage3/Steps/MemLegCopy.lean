import Fe.Sonatina.Stage3.Steps.MemLegLoad

/-!
# The copies at the end of a block (`s3/memleg3`)

The input's `jump` to a block with aggregate `phi`s binds them all at once, to the values its
operands have; the output copies the operands' leaves into the phis' slots, one phi after the
other, before the `jump`.  `copies_run` says what the run of the copies does: each copy reads its
operand's leaves where the aggregate holds them at the end of the block (a source that is the slot
of an aggregate the earlier copies did not write is as it was, and the slot of the phi itself is read
leaf for leaf: `copySrcsOk`), writes them into the phi's slot, and the other slots are untouched.
`PostCp` (`MemLegSim.lean`) is what the run leaves.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-! ## What a source reads, when the state moved -/

/-- A source reads the same where the environment agrees on the ids it reads and the blocks of the
    slots it reads are the same. -/
theorem SrcAt.agree {ren : Nat → Nat} {e₀ e : HEnv} {st₀ st : H.State} {s : LeafSrc} {u : H.Val}
    (h : SrcAt ren e₀ st₀ s u) (he : ∀ x ∈ s.ids ren, e[x]? = e₀[x]?)
    (hst : ∀ sl sT k leaf, s = .slot sl sT k leaf → ∀ b', e₀[sl]? = some (.ptr b' 0) →
      st.blocks[b']? = st₀.blocks[b']?) : SrcAt ren e st s u := by
  cases s with
  | op o =>
    cases h with
    | op hv =>
      refine .op ?_
      rw [← hv]
      cases o with
      | var x =>
        have := he (ren x) (by simp [LeafSrc.ids, renOp, Operand.ids])
        simpa [renOp, H.evalOp] using this
      | imm b n => rfl
  | snap l =>
    cases h with
    | snap hv => exact .snap (by rw [he l (by simp [LeafSrc.ids])]; exact hv)
  | slot sl sT k leaf =>
    obtain ⟨b', bs, hsl, hbs, hle, hlt, hc, hf, hv⟩ := h.slot_inv
    have hb := hst sl sT k leaf rfl b' hsl
    refine .slot (by rw [he sl (by simp [LeafSrc.ids])]; exact hsl) (by rw [hb]; exact hbs) hle
      hlt ?_ hf hv
    rw [cellsAt_congr hb]
    exact hc
  | zeroHead n ty => cases h; exact .zeroHead
  | zeroTail ty => cases h; exact .zeroTail

/-- The sources of a copy: none reads a slot an earlier copy of the block wrote, and one that reads
    the slot copied into reads leaf `q` for leaf `q`. -/
def SrcPosOk (written : List Nat) (sl : Nat) : Nat → List LeafSrc → Prop
  | _, [] => True
  | q, s :: ss => (match s with
      | .slot sl' _ k _ => sl' ∉ written ∧ (sl' ≠ sl ∨ k = q)
      | _ => True) ∧ SrcPosOk written sl (q + 1) ss

theorem copySrcsOkAt_pos {written : List Nat} {sl : Nat} :
    ∀ (srcs : List LeafSrc) (q : Nat), copySrcsOkAt written sl q srcs = true →
      SrcPosOk written sl q srcs
  | [], q, _ => trivial
  | s :: ss, q, h => by
    simp only [copySrcsOkAt, Bool.and_eq_true] at h
    refine ⟨?_, copySrcsOkAt_pos ss (q + 1) h.2⟩
    cases s with
    | slot sl' sT k leaf =>
      have h1 := h.1
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq, Bool.or_eq_true,
        bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_false] at h1
      obtain ⟨h2, h3⟩ := h1
      refine ⟨fun hm => by simpa using h2 sl' hm, ?_⟩
      rcases h3 with h3 | h3
      · exact .inl h3
      · exact .inr h3
    | op o => trivial
    | snap l => trivial
    | zeroHead n ty => trivial
    | zeroTail ty => trivial

theorem SrcPosOk.notWritten {written : List Nat} {sl : Nat} {srcs : List LeafSrc} :
    ∀ {q : Nat}, SrcPosOk written sl q srcs → ∀ s ∈ srcs,
      ∀ sl' sT k leaf, s = .slot sl' sT k leaf → sl' ∉ written := by
  induction srcs with
  | nil => intro q _ s hs; simp at hs
  | cons s₀ ss ih =>
    intro q h s hs sl' sT k leaf hss
    rcases List.mem_cons.mp hs with rfl | hs
    · subst hss
      exact h.1.1
    · exact ih h.2 s hs sl' sT k leaf hss

theorem SrcsPre.of_pos {structs : List (String × List Ty)} {ren : Nat → Nat} {e : HEnv}
    {st : H.State} {d : Nat} {written : List Nat} {sl : Nat} :
    ∀ (srcs : List LeafSrc) (q : Nat), (∀ s ∈ srcs, s.Ok structs) →
      (∀ s ∈ srcs, SrcPre ren e st s) → SrcPosOk written sl q srcs →
      (∀ s ∈ srcs, ∀ sl' sT k leaf, s = .slot sl' sT k leaf → sl' ≠ sl →
        ∀ b', e[sl']? = some (.ptr b' 0) → b' ≠ d) →
      SrcsPre structs ren e st d 0 q srcs
  | [], q, _, _, _, _ => trivial
  | s :: ss, q, hok, hpre, hpos, hne => by
    refine ⟨hok s (List.mem_cons_self ..), hpre s (List.mem_cons_self ..), ?_,
      SrcsPre.of_pos ss (q + 1) (fun s' hs' => hok s' (List.mem_cons_of_mem _ hs'))
        (fun s' hs' => hpre s' (List.mem_cons_of_mem _ hs')) hpos.2
        (fun s' hs' => hne s' (List.mem_cons_of_mem _ hs'))⟩
    have h1 := hpos.1
    cases s with
    | slot sl' sT k leaf =>
      intro b' hb'
      rcases h1.2 with h2 | h2
      · exact .inl (hne _ (List.mem_cons_self ..) sl' sT k leaf rfl h2 b' hb')
      · exact .inr ⟨rfl, h2⟩
    | op o => trivial
    | snap l => trivial
    | zeroHead n ty => trivial
    | zeroTail ty => trivial

section copies

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps lds : List Nat}

/-- A new id of a window is none the invariant reads. -/
theorem Spec.fresh_not_key (G : Spec structs f f' m geps lds) {x : Nat} (hx : x ∈ geps ++ lds) :
    ¬ (x ∈ f.ids ∨ x ∈ m.snapIds ∨ x ∈ m.slots.map (·.1) ∨ x ∈ m.ren.map (·.2)) := by
  rintro (h | h | h | h)
  · rcases List.mem_append.mp hx with hg | hl
    · exact G.gep_notK hg h
    · exact G.ld_notK hl h
  · exact G.snap_ne_new hx h rfl
  · exact G.new_ne_slot hx h rfl
  · rcases List.mem_append.mp hx with hg | hl
    · exact G.gep_ne_load hg h rfl
    · exact G.ld_ne_load hl h rfl

/-- The ids the sources of an aggregate read are ones the invariant reads. -/
theorem srcs_keys (G : Spec structs f f' m geps lds) {srcs : List LeafSrc}
    (hok : ∀ s ∈ srcs, s.Ok structs ∧ (∀ o, s = .op o → ∀ y ∈ o.ids, y ∈ f.ids) ∧
      (∀ sl sT k leaf, s = .slot sl sT k leaf → ∃ y d, (aggDefs f).lookup y = some d ∧
        (∀ T args, d ≠ .make T args) ∧ m.slotOf.lookup y = some sl ∧
        m.slots.lookup sl = some sT) ∧
      ∀ l, s = .snap l → l ∈ m.snapIds) :
    ∀ s ∈ srcs, ∀ y ∈ s.ids (m.rn),
      (y ∈ f.ids ∨ y ∈ m.snapIds ∨ y ∈ m.slots.map (·.1) ∨ y ∈ m.ren.map (·.2)) := by
  intro s hs y hy
  cases s with
  | op o =>
    cases o with
    | var z =>
      have hyz : y = m.rn z := by simpa [LeafSrc.ids, renOp, Operand.ids] using hy
      have hz : z ∈ f.ids := (hok _ hs).2.1 (.var z) rfl z (by simp [Operand.ids])
      rcases G.rn_cases hz with h | h | h
      · exact .inl (hyz ▸ h)
      · exact .inr (.inr (.inr (hyz ▸ h)))
      · exact .inr (.inl (hyz ▸ h))
    | imm b n => simp [LeafSrc.ids, renOp, Operand.ids] at hy
  | snap l =>
    have : y = l := by simpa [LeafSrc.ids] using hy
    exact .inr (.inl (this ▸ (hok _ hs).2.2.2 l rfl))
  | slot sl sT k leaf =>
    have : y = sl := by simpa [LeafSrc.ids] using hy
    obtain ⟨z, d, -, -, -, hzsl⟩ := (hok _ hs).2.2.1 sl sT k leaf rfl
    exact .inr (.inr (.inl (this ▸ List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hzsl))))
  | zeroHead n ty => simp [LeafSrc.ids] at hy
  | zeroTail ty => simp [LeafSrc.ids] at hy

/-- The parallel-copy lemma.  The input binds all the phis of a block at once, so each takes the
    value its operand has before any of them is bound; the output copies one phi after the other.
    The check lets a copy read any slot but those the earlier copies of its block wrote
    (`copySrcsOk`; its own slot only leaf for leaf, which is a no-op), and then the sources of a copy
    give after the earlier copies what they gave before them: the environment differs at the new ids
    only, and the blocks of the slots no copy wrote are as they were. -/
theorem parallel_copy (G : Spec structs f f' m geps lds) {srcs : List LeafSrc} {written : List Nat}
    {sl : Nat} {pre : List (Nat × Ty × Operand)} {e₀' e' : HEnv} {st₀' st' : H.State}
    (hok : ∀ s ∈ srcs, s.Ok structs ∧ (∀ o, s = .op o → ∀ y ∈ o.ids, y ∈ f.ids) ∧
      (∀ sl' sT k leaf, s = .slot sl' sT k leaf → ∃ y d, (aggDefs f).lookup y = some d ∧
        (∀ T args, d ≠ .make T args) ∧ m.slotOf.lookup y = some sl' ∧
        m.slots.lookup sl' = some sT) ∧
      ∀ l, s = .snap l → l ∈ m.snapIds)
    (hcs : copySrcsOk written sl srcs = true) (hw : ∀ sl', sl' ∈ written ↔ sl' ∈ cpSlots m pre)
    (henv : ∀ x, (x ∈ f.ids ∨ x ∈ m.snapIds ∨ x ∈ m.slots.map (·.1) ∨ x ∈ m.ren.map (·.2)) →
      e'[x]? = e₀'[x]?)
    (hblk : ∀ sl ∈ m.slots.map (·.1), sl ∉ cpSlots m pre → ∀ b', e₀'[sl]? = some (.ptr b' 0) →
      st'.blocks[b']? = st₀'.blocks[b']?) :
    ∀ s ∈ srcs, ∀ u, SrcAt (m.rn) e' st' s u ↔ SrcAt (m.rn) e₀' st₀' s u := by
  have hkeys := srcs_keys G hok
  have hposok : SrcPosOk written sl 0 srcs := copySrcsOkAt_pos srcs 0 hcs
  have hslotmem : ∀ s ∈ srcs, ∀ sl' sT k' leaf, s = .slot sl' sT k' leaf →
      sl' ∈ m.slots.map (·.1) := by
    intro s hs' sl' sT k' leaf hss
    obtain ⟨y, d, -, -, -, hysl⟩ := (hok s hs').2.2.1 sl' sT k' leaf hss
    exact List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hysl)
  have hblks : ∀ s ∈ srcs, ∀ sl' sT k' leaf, s = .slot sl' sT k' leaf → ∀ b',
      e₀'[sl']? = some (.ptr b' 0) → st'.blocks[b']? = st₀'.blocks[b']? := by
    intro s hs' sl' sT k' leaf hss b' hb'
    have hnw : sl' ∉ written := SrcPosOk.notWritten hposok s hs' sl' sT k' leaf hss
    have hnc : sl' ∉ cpSlots m pre := fun hm => hnw ((hw sl').mpr hm)
    exact hblk sl' (hslotmem s hs' sl' sT k' leaf hss) hnc b' hb'
  intro s hs' u
  constructor
  · intro h
    exact h.agree (fun y hy => (henv y (hkeys s hs' y hy)).symm)
      (fun sl' sT k' leaf hss b' hb' => by
        have hb₀ : e₀'[sl']? = some (.ptr b' 0) := by
          rw [← henv sl' (.inr (.inr (.inl (hslotmem s hs' sl' sT k' leaf hss))))]
          exact hb'
        exact (hblks s hs' sl' sT k' leaf hss b' hb₀).symm)
  · intro h
    exact h.agree (fun y hy => henv y (hkeys s hs' y hy)) (hblks s hs')

/-- The run of the copies at the end of a block: each fills the slot of its phi from the leaves of
    the aggregate the phi takes, and nothing else the invariant reads changes.  By induction on the
    copies left (`cs`), after those done (`pre`), whose slots are `written`. -/
theorem copies_run (G : Spec c.structs f f' m geps lds) {C' : CallRel (HLang c I)} {b k : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) {w : InjW} {e₀' e : HEnv}
    {st₀' st : H.State} (hinv : Inv c f m w b k e₀' e st₀' st)
    {cp : List (Nat × Ty × Operand)}
    (hdomcp : ∀ cpi ∈ cp, ∀ x, cpi.2.2 = .var x → DomAt f.skel f.dom b k x)
    (hnd : (cpSlots m cp).Nodup) (cs : List (Nat × Ty × Operand)) :
    ∀ (pre : List (Nat × Ty × Operand)) (written : List Nat) (body' : List HStmt) (r : Found),
      cp = pre ++ cs → (∀ sl, sl ∈ written ↔ sl ∈ cpSlots m pre) →
      copiesOk c.structs f.decls (aggDefs f) m written cs body' = .ok r →
      (∀ g ∈ r.geps, g ∈ geps) → (∀ x ∈ r.lds, x ∈ lds) →
      ∀ (e' : HEnv) (st' : H.State) (o' : BOut H.Val H.State H.Outcome),
        PostCp c f m w pre e₀' st₀' e' st' e st → ExecBodyO (HLang c I) C' e' body' st' o' →
        ∃ e'' st'', o' = .cont e'' st'' ∧ PostCp c f m w cp e₀' st₀' e'' st'' e st := by
  induction cs with
  | nil =>
    intro pre written body' r hcp hw h hgs hls e' st' o' hpost hexec
    obtain ⟨rfl, -⟩ := copiesOk_nil h
    obtain rfl := S11a.execBody_nil hexec
    have hcp' : cp = pre := by simpa using hcp
    exact ⟨e', st', rfl, hcp' ▸ hpost⟩
  | cons cpi cs ih =>
    obtain ⟨φ, T, o⟩ := cpi
    intro pre written body' r hcp hw h hgs hls e' st' o' hpost hexec
    obtain ⟨x, sl, ls, srcs, gs, lds', body'', r', rfl, hso, hlay, hsl, hsrc, hcs, hwin, hrest,
      rfl⟩ := copiesOk_cons h
    have hgs₁ : ∀ g ∈ gs, g ∈ geps := fun g hg => hgs g (List.mem_append_left _ hg)
    have hgs₂ : ∀ g ∈ r'.geps, g ∈ geps := fun g hg => hgs g (List.mem_append_right _ hg)
    have hls₁ : ∀ y ∈ lds', y ∈ lds := fun y hy => hls y (List.mem_append_left _ hy)
    have hls₂ : ∀ y ∈ r'.lds, y ∈ lds := fun y hy => hls y (List.mem_append_right _ hy)
    have hmem : (φ, T, Operand.var x) ∈ cp := by rw [hcp]; simp
    have hdomx : DomAt f.skel f.dom b k x := hdomcp _ hmem x rfl
    obtain ⟨v, hev, hfit, hpre₀, hrel₀⟩ :=
      aggSrcs_sound G rfl hb hinv sizeFuel x T srcs hsrc hdomx
    have hok := aggSrcs_ok (ids := f.ids) (fun a' T' args' hD' => aggDefs_keys hD') sizeFuel x T
      srcs hsrc
    obtain ⟨hstw, henv, hslots, hblk, hdone⟩ := hpost
    have hposok : SrcPosOk written sl 0 srcs := copySrcsOkAt_pos srcs 0 hcs
    have hiff := parallel_copy G hok hcs hw henv hblk
    have hpre' : ∀ s ∈ srcs, SrcPre (m.rn) e' st' s := by
      intro s hs'
      cases s with
      | op o => trivial
      | snap l => trivial
      | zeroHead n ty => trivial
      | zeroTail ty => trivial
      | slot sl' sT k' leaf =>
        obtain ⟨u, hu⟩ := hpre₀ _ hs'
        exact ⟨u, (hiff _ hs' u).mpr hu⟩
    have hrelS : ∀ us, List.Forall₂ (SrcAt (m.rn) e' st') srcs us → ValsRel w.inj us v.leaves :=
      fun us hus => hrel₀ us (forall₂_dep hus (fun s hs' u hu => (hiff s hs' u).mp hu))
    have hne : ∀ b₀', e'[sl]? = some (.ptr b₀' 0) → ∀ s ∈ srcs, ∀ sl' sT k' leaf,
        s = .slot sl' sT k' leaf → sl' ≠ sl → ∀ b', e'[sl']? = some (.ptr b' 0) → b' ≠ b₀' := by
      intro b₀' hep' s hs' sl' sT k' leaf hss hne b' hb' hbb
      obtain ⟨y, d, -, -, -, hysl⟩ := (hok s hs').2.2.1 sl' sT k' leaf hss
      obtain ⟨b₁, -, -, hep₁, -, -, -, -, -, -, -, hdist₁⟩ :=
        hslots (sl', sT) (Steps.mem_of_lookup hysl)
      have hep₁' : e'[sl']? = some (.ptr b₁ 0) := hep₁
      rw [hb'] at hep₁'
      have hb1 : b' = b₁ := by simpa using hep₁'
      have hsl' : sl = sl' := hdist₁ (sl, T) (Steps.mem_of_lookup hsl)
        (by show e'[sl]? = _; rw [hep', ← hbb, hb1])
      exact hne hsl'.symm
    obtain ⟨b₀, us, ea, hep, hrel, hea, hrest₂, hstw', hslots', hbne, hother, hcells⟩ :=
      fill_slot (c := c) (I := I) G (C' := C') (v := v) hsl hlay hwin hgs₁ hls₁ hslots hstw
        (fun b₀' hep' => SrcsPre.of_pos srcs 0 (fun s hs' => (hok s hs').1) hpre' hposok
          (fun s hs' sl' sT k' leaf hss hne' b' hb' => hne b₀' hep' s hs' sl' sT k' leaf hss hne'
            b' hb'))
        (fun y hy s hs' => G.src_fresh hok hy hs') hfit hrelS hexec
    have hcps : cpSlots m (pre ++ [(φ, T, Operand.var x)]) = cpSlots m pre ++ [sl] := by
      simp [cpSlots, List.filterMap_append, hso]
    have hnsl : sl ∉ cpSlots m pre := by
      have : cpSlots m cp = cpSlots m pre ++ (sl :: cpSlots m cs) := by
        rw [hcp]; simp [cpSlots, List.filterMap_append, hso]
      rw [this] at hnd
      exact fun hm => (List.nodup_append.mp hnd).2.2 sl hm sl (List.mem_cons_self ..) rfl
    have hslotsmem : ∀ cpi' ∈ cp, ∀ sl', m.slotOf.lookup cpi'.1 = some sl' →
        ∃ d : AggDef, m.slots.lookup sl' = some d.ty := fun cpi' _ sl' hso' => by
      obtain ⟨d, -, hsT⟩ := G.slotOf_slots (cpi'.1, sl') (Steps.mem_of_lookup hso')
      exact ⟨d, hsT⟩
    have hnew : PostCp c f m w (pre ++ [(φ, T, Operand.var x)]) e₀' st₀' ea
        (writeLeaves st' b₀ 0 us) e st := by
      refine ⟨hstw', ?_, hslots', ?_, ?_⟩
      · intro y hy
        have hnf : y ∉ gs ++ lds' := fun hm => G.fresh_not_key (Spec.new_of hgs₁ hls₁ hm) hy
        rw [hea y hnf]
        exact henv y hy
      · intro sl₂ hsl₂ hnot b' hb'
        rw [hcps] at hnot
        have hnot1 : sl₂ ∉ cpSlots m pre := fun hm => hnot (List.mem_append_left _ hm)
        have hne₂ : sl₂ ≠ sl := fun hh => hnot (List.mem_append_right _ (by simp [hh]))
        have hb'' : e'[sl₂]? = some (.ptr b' 0) := by
          rw [henv sl₂ (.inr (.inr (.inl hsl₂)))]
          exact hb'
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hsl₂
        subst hpe
        have := hother p hp hne₂ b' hb''
        rw [hbne b' this]
        exact hblk _ hsl₂ hnot1 b' hb'
      · intro cpi' hcpi'
        rcases List.mem_append.mp hcpi' with hold | hnewc
        · obtain ⟨x', sl', b', us', v', hox', hso', hep', hev', hfit', hrel', hcells'⟩ :=
            hdone cpi' hold
          refine ⟨x', sl', b', us', v', hox', hso', hep', hev', hfit', hrel', fun j hj => ?_⟩
          have hcpold : cpi' ∈ cp := by rw [hcp]; exact List.mem_append_left _ hold
          obtain ⟨d, hsT⟩ := hslotsmem cpi' hcpold sl' hso'
          have hsl'pre : sl' ∈ cpSlots m pre := List.mem_filterMap.mpr ⟨cpi', hold, hso'⟩
          have hsl'ne : sl' ≠ sl := fun hh => hnsl (hh ▸ hsl'pre)
          have hb'' : e'[sl']? = some (.ptr b' 0) := by
            rw [henv sl' (.inr (.inr (.inl (List.mem_map_of_mem (f := (·.1))
              (Steps.mem_of_lookup hsT)))))]
            exact hep'
          have hbb := hother (sl', d.ty) (Steps.mem_of_lookup hsT) hsl'ne b' hb''
          rw [cellsAt_congr (hbne b' hbb)]
          exact hcells' j hj
        · simp only [List.mem_singleton] at hnewc
          subst hnewc
          refine ⟨x, sl, b₀, us, v, rfl, hso, ?_, hev, hfit, hrel, hcells⟩
          rw [← henv sl (.inr (.inr (.inl (List.mem_map_of_mem (f := (·.1))
            (Steps.mem_of_lookup hsl)))))]
          exact hep
    refine ih (pre ++ [(φ, T, Operand.var x)]) (sl :: written) body'' r'
      (by rw [hcp]; simp) (fun sl' => by
        rw [hcps]
        simp only [List.mem_cons, List.mem_append, hw sl', List.not_mem_nil, or_false]
        exact or_comm) hrest hgs₂ hls₂ ea (writeLeaves st' b₀ 0 us) o' hnew hrest₂

theorem filterMap_lookup_nodup {m : LegMap} (hnd : (m.slotOf.map (·.2)).Nodup) :
    ∀ (l : List Nat), l.Nodup → (∀ a ∈ l, ∃ s, m.slotOf.lookup a = some s) →
      (l.filterMap fun a => m.slotOf.lookup a).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hs => by
    obtain ⟨s, hsa⟩ := hs a (List.mem_cons_self ..)
    simp only [List.filterMap_cons, hsa]
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, filterMap_lookup_nodup hnd l (List.nodup_cons.mp h).2
      (fun a' ha' => hs a' (List.mem_cons_of_mem _ ha'))⟩
    obtain ⟨a', ha', hlk⟩ := List.mem_filterMap.mp hm
    have := lookup_inj hnd hlk hsa
    exact (List.nodup_cons.mp h).1 (this ▸ ha')

theorem copiesOf_nil_or {all : List HBlock} {pb : HBlock} {cp : List (Nat × Ty × Operand)}
    (h : copiesOf all pb = .ok cp) :
    cp = [] ∨ ∃ t tb, pb.term = .base (.jump t) ∧ all.find? (·.id == t) = some tb := by
  simp only [copiesOf] at h
  split at h
  · rename_i t hterm
    obtain ⟨y, hy⟩ : ∃ y, all.find? (·.id == t) = y := ⟨_, rfl⟩
    rw [hy] at h
    rcases y with _ | tb
    · simp only [Except.ok.injEq] at h
      exact .inl h.symm
    · exact .inr ⟨t, tb, hterm, hy⟩
  · simp only [Except.ok.injEq] at h
    exact .inl h.symm

/-- The copies at the end of a reachable block: the operands they take are in scope at its end, and
    the slots they fill are distinct. -/
theorem copies_facts (G : Spec c.structs f f' m geps lds) {pb : Nat} {pblk : HBlock}
    {cp : List (Nat × Ty × Operand)} (hpb : f.block? pb = some pblk)
    (hpr : (f.dom.reach.find? pb).isSome = true)
    (hcp : copiesOf f.blocks pblk = .ok cp) :
    (∀ cpi ∈ cp, ∀ x, cpi.2.2 = .var x → DomAt f.skel f.dom pb pblk.body.length x) ∧
      (cpSlots m cp).Nodup := by
  rcases copiesOf_nil_or hcp with rfl | ⟨t, tb, hterm, htb⟩
  · exact ⟨fun _ h => by simp at h, List.nodup_nil⟩
  obtain ⟨hmap, hmem⟩ := copiesOf_jump hcp hterm htb
  have htb' : f.block? t = some tb := htb
  have hd : t ∈ pblk.term.succs := by rw [hterm]; simp [HTerm.succs, Term.succs]
  have hedge : Steps.Edge f.skel pb t := edge_skel.mpr ⟨pblk, hpb, hd⟩
  have hreach : (f.dom.reach.find? t).isSome = true :=
    (Steps.DomTree.valid_edge (hPre_valid G.hP) hpr hedge).1
  have htbm : tb ∈ f.blocks := List.mem_of_find?_eq_some htb
  refine ⟨fun cpi hcpi x hx => ?_, ?_⟩
  · obtain ⟨φ, hφ, -, -, -, hin⟩ := hmem cpi hcpi
    have hpid : pblk.id = pb := by simpa using List.find?_some hpb
    refine phi_ops_domAt G.hP hpb htb' hreach hpr φ hφ _ (List.mem_of_find?_eq_some hin) ?_ x
      (by rw [hx]; simp [Operand.ids])
    exact hpid
  · obtain ⟨b', fl, hspec⟩ := BlksSpec.of_mem G.blocks tb htbm
    obtain ⟨sp, hsp⟩ := hspec.aggPhis
    obtain ⟨-, hphi⟩ := phiSlots_spec _ sp hsp
    have hnd₀ : (tb.phis.map (·.dst)).Nodup := by
      simpa [H.HBlock.skel] using
        (uniqueDefs_of G.hP).phis (List.mem_map_of_mem (f := H.HBlock.skel) htbm)
    have hnd₁ : (cp.map (·.1)).Nodup := by
      rw [hmap]
      exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hnd₀
    have hcps : cpSlots m cp = (cp.map (·.1)).filterMap fun a => m.slotOf.lookup a := by
      simp [cpSlots, List.filterMap_map]
    rw [hcps]
    refine filterMap_lookup_nodup G.slotOf_nodup _ hnd₁ (fun a ha => ?_)
    rw [hmap] at ha
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp ha
    obtain ⟨sl, ls, hslo, -⟩ := hphi φ hφ
    exact ⟨sl, hslo⟩

/-- The output's environment after the copies is related to the input's where it was before them. -/
theorem EnvM.post (G : Spec structs f f' m geps lds) {keys : List Nat} {w : InjW} {e₁' e' e : HEnv}
    (hkf : ∀ k ∈ keys, k ∈ f.ids) (h : EnvM keys (m.rn) w.inj e₁' e)
    (hF2 : ∀ x, (x ∈ f.ids ∨ x ∈ m.snapIds ∨ x ∈ m.slots.map (·.1) ∨ x ∈ m.ren.map (·.2)) →
      e'[x]? = e₁'[x]?) : EnvM keys (m.rn) w.inj e' e := fun k hk v' hv' => by
  have hk' := hkf k hk
  have : m.rn k ∈ f.ids ∨ m.rn k ∈ m.snapIds ∨ m.rn k ∈ m.slots.map (·.1) ∨
      m.rn k ∈ m.ren.map (·.2) := by
    rcases G.rn_cases hk' with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
  rw [hF2 _ this] at hv'
  exact h k hk v' hv'

end copies

end Fe.Sonatina.Stage3.Place.MemLeg
