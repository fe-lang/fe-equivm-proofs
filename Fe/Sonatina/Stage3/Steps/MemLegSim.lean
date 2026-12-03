import Fe.Sonatina.Stage3.Steps.MemLegInv

/-!
# One statement of the input and its window (`s3/memleg2a`)

`StepOut`: what the output's run of one input statement's window (and what follows) gives: the
input's matching step (or its halt, which excuses the output or is the output's), the invariant at
the next point, and the output's remaining run.  `assemble` joins it with the simulation of the
rest.  `plain_step`: the unchanged statements, calls included.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-! ## Facts about the ids -/

section facts

variable {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap} {geps lds : List Nat}

theorem Spec.plainK (G : Spec structs f f' m geps lds) {K : List Nat} {d : Nat} (hdK : d ∈ K)
    (hd : d ∈ f.ids) (hd' : d ∈ f'.ids) : Plain K (m.rn) d := by
  have hnone : m.ren.lookup d = none :=
    S11a.lookup_eq_none (fun p hp hpd =>
      G.repK p.1 (List.mem_append_right _ (List.mem_map_of_mem hp)) (hpd ▸ hd'))
  have hvn : m.views.lookup d = none :=
    S11a.lookup_eq_none (fun p hp hpd =>
      G.viewsK p.1 (List.mem_map_of_mem hp) (hpd ▸ hd'))
  refine ⟨hdK, m.rn_none hnone hvn, fun k hk hkd => ?_⟩
  cases hl : m.ren.lookup k with
  | none =>
    cases hw : m.views.lookup k with
    | none => rw [m.rn_none hl hw] at hkd; exact hkd
    | some t =>
      rw [m.rn_views hl hw] at hkd
      exact absurd (hkd ▸ hd) (G.snapK t (G.views_snap (k, t) (Steps.mem_of_lookup hw)))
  | some l =>
    rw [m.rn_ren hl] at hkd
    exact absurd (hkd ▸ hd) (G.newK l (List.mem_append_right _ (S11a.digest_mem hl)))

theorem Spec.plain (G : Spec structs f f' m geps lds) {d : Nat} (hd : d ∈ f.ids)
    (hd' : d ∈ f'.ids) : Plain (keys0 f m) (m.rn) d :=
  G.plainK (mem_keys0.mpr ⟨hd, fun h => G.viewsK d h hd'⟩) hd hd'

theorem Spec.slot_notK (G : Spec structs f f' m geps lds) {sl : Nat}
    (h : sl ∈ m.slots.map (·.1)) : sl ∉ f.ids :=
  G.newK sl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))

theorem Spec.gep_notK (G : Spec structs f f' m geps lds) {g : Nat} (h : g ∈ geps) : g ∉ f.ids :=
  G.newK g (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

theorem Spec.ld_notK (G : Spec structs f f' m geps lds) {x : Nat} (h : x ∈ lds) : x ∉ f.ids :=
  G.newK x (List.mem_append_left _ (List.mem_append_right _ h))

theorem Spec.load_notK (G : Spec structs f f' m geps lds) {l : Nat} (h : l ∈ m.ren.map (·.2)) :
    l ∉ f.ids :=
  G.newK l (List.mem_append_right _ h)

theorem Spec.gep_ne_slot (G : Spec structs f f' m geps lds) {g sl : Nat} (hg : g ∈ geps)
    (hs : sl ∈ m.slots.map (·.1)) : g ≠ sl :=
  fun h => (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    G.new_nodup).1).1).2.2 sl hs g hg h.symm

theorem Spec.gep_ne_load (G : Spec structs f f' m geps lds) {g l : Nat} (hg : g ∈ geps)
    (hl : l ∈ m.ren.map (·.2)) : g ≠ l :=
  (List.nodup_append.mp G.new_nodup).2.2 g
    (List.mem_append_left _ (List.mem_append_right _ hg)) l hl

theorem Spec.slot_ne_load (G : Spec structs f f' m geps lds) {sl l : Nat}
    (hs : sl ∈ m.slots.map (·.1)) (hl : l ∈ m.ren.map (·.2)) : sl ≠ l :=
  (List.nodup_append.mp G.new_nodup).2.2 sl
    (List.mem_append_left _ (List.mem_append_left _ hs)) l hl

theorem Spec.ld_ne_slot (G : Spec structs f f' m geps lds) {x sl : Nat} (hx : x ∈ lds)
    (hs : sl ∈ m.slots.map (·.1)) : x ≠ sl :=
  fun h => (List.nodup_append.mp (List.nodup_append.mp G.new_nodup).1).2.2 sl
    (List.mem_append_left _ hs) x hx h.symm

theorem Spec.ld_ne_gep (G : Spec structs f f' m geps lds) {x g : Nat} (hx : x ∈ lds)
    (hg : g ∈ geps) : g ≠ x :=
  (List.nodup_append.mp (List.nodup_append.mp G.new_nodup).1).2.2 g
    (List.mem_append_right _ hg) x hx

theorem Spec.ld_ne_load (G : Spec structs f f' m geps lds) {x l : Nat} (hx : x ∈ lds)
    (hl : l ∈ m.ren.map (·.2)) : x ≠ l :=
  (List.nodup_append.mp G.new_nodup).2.2 x (List.mem_append_right _ hx) l hl

theorem Spec.snap_disj (G : Spec structs f f' m geps lds) {x y : Nat}
    (hx : x ∈ m.slots.map (·.1) ++ geps ++ lds ++ m.ren.map (·.2)) (hy : y ∈ m.snapIds) :
    x ≠ y :=
  (List.nodup_append.mp G.snap_new_nodup).2.2 x hx y hy

/-- A new id of a window is not the load of a snapshot. -/
theorem Spec.snap_ne_new (G : Spec structs f f' m geps lds) {x l : Nat} (hx : x ∈ geps ++ lds)
    (hl : l ∈ m.snapIds) : x ≠ l := by
  refine G.snap_disj ?_ hl
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  · exact List.mem_append_left _ (List.mem_append_right _ h)

/-- An id of the input is, renamed, an id of the input, a load of a scalar `extract_value` from a slot,
    or a snapshot load. -/
theorem Spec.rn_cases (G : Spec structs f f' m geps lds) {x : Nat} (hx : x ∈ f.ids) :
    m.rn x ∈ f.ids ∨ m.rn x ∈ m.ren.map (·.2) ∨ m.rn x ∈ m.snapIds := by
  rcases m.rn_mem hx with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
    exact .inr (.inr (hpe ▸ G.views_snap p hp))

/-- The renaming of an id of the input is not a new pointer or a slot. -/
theorem Spec.ren_ne_gep (G : Spec structs f f' m geps lds) {x g : Nat} (hx : x ∈ f.ids)
    (hg : g ∈ geps) : m.rn x ≠ g := by
  rcases G.rn_cases hx with h | h | h
  · exact fun hh => G.gep_notK hg (hh ▸ h)
  · exact fun hh => G.gep_ne_load hg (hh ▸ h) rfl
  · exact fun hh => G.snap_disj (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hg))) h hh.symm

theorem Spec.ren_ne_ld (G : Spec structs f f' m geps lds) {x l : Nat} (hx : x ∈ f.ids)
    (hl : l ∈ lds) : m.rn x ≠ l := by
  rcases G.rn_cases hx with h | h | h
  · exact fun hh => G.ld_notK hl (hh ▸ h)
  · exact fun hh => G.ld_ne_load hl (hh ▸ h) rfl
  · exact fun hh => G.snap_disj (List.mem_append_left _ (List.mem_append_right _ hl)) h hh.symm

theorem Spec.ren_ne_slot (G : Spec structs f f' m geps lds) {x sl : Nat} (hx : x ∈ f.ids)
    (hs : sl ∈ m.slots.map (·.1)) : m.rn x ≠ sl := by
  rcases G.rn_cases hx with h | h | h
  · exact fun hh => G.slot_notK hs (hh ▸ h)
  · exact fun hh => G.slot_ne_load hs (hh ▸ h) rfl
  · exact fun hh => G.snap_disj (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hs))) h hh.symm

end facts

/-! ## A run of statements -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

/-- The slots of the aggregate phis `cp` copies. -/
def cpSlots (m : LegMap) (cp : List (Nat × Ty × Operand)) : List Nat :=
  cp.filterMap fun p => m.slotOf.lookup p.1

/-- A copy at the end of a block is done: the slot of its phi holds the leaves of the aggregate
    `x` it takes, as the input has it at the end of the block (before the phis are bound). -/
def CopyDone (c : H.Ctx) (w : InjW) (m : LegMap) (e₀' : HEnv) (st' : H.State) (e : HEnv)
    (cpi : Nat × Ty × Operand) : Prop :=
  ∃ x sl b' us' v, cpi.2.2 = .var x ∧ m.slotOf.lookup cpi.1 = some sl ∧
    e₀'[sl]? = some (.ptr b' 0) ∧ e[x]? = some v ∧ v.fitsIn c.structs cpi.2.1 = true ∧
    ValsRel w.inj us' v.leaves ∧
    ∀ k (hk : k < us'.length), st'.cellsAt b' (32 * k) 32 = us'[k].cells

/-- The output after the copies `pre` of the copies `cp` at the end of a block, from the state
    `(e₀', st₀')` where the invariant held: the states are related, the environment differs at ids
    the invariant does not read only, the slots are as they were, the blocks of the slots no copy
    wrote are as they were, and each copy done filled its slot with the leaves of what it took. -/
def PostCp (c : H.Ctx) (f : HFunc) (m : LegMap) (w : InjW) (pre : List (Nat × Ty × Operand))
    (e₀' : HEnv) (st₀' : H.State) (e' : HEnv) (st' : H.State) (e : HEnv) (st : H.State) :
    Prop :=
  StRelW w st' st ∧
  (∀ x, (x ∈ f.ids ∨ x ∈ m.snapIds ∨ x ∈ m.slots.map (·.1) ∨ x ∈ m.ren.map (·.2)) →
    e'[x]? = e₀'[x]?) ∧
  SlotsOk c.structs m w st' e' ∧
  (∀ sl ∈ m.slots.map (·.1), sl ∉ cpSlots m pre → ∀ b', e₀'[sl]? = some (.ptr b' 0) →
    st'.blocks[b']? = st₀'.blocks[b']?) ∧
  ∀ cpi ∈ pre, CopyDone c w m e₀' st' e cpi

theorem PostCp.nil {c : H.Ctx} {f : HFunc} {m : LegMap} {w : InjW} {e' e : HEnv}
    {st' st : H.State} (hs : StRelW w st' st) (hsl : SlotsOk c.structs m w st' e') :
    PostCp c f m w [] e' st' e' st' e st :=
  ⟨hs, fun _ _ => rfl, hsl, fun _ _ _ _ _ => rfl, fun _ h => by simp at h⟩

/-- How a run of statements of the output ends, against the input's: the invariant at the end, then
    the copies `cp` that follow the statements. -/
def BodyOut (f : HFunc) (m : LegMap) (cp : List (Nat × Ty × Operand)) (b k : Nat) (w : InjW) :
    BOut H.Val H.State H.Outcome → BOut H.Val H.State H.Outcome → Prop
  | .cont e₂' st₂', .cont e₂ st₂ => ∃ w₂ e₁' st₁', InjW.le w w₂ ∧
      Inv c f m w₂ b k e₁' e₂ st₁' st₂ ∧ PostCp c f m w₂ cp e₁' st₁' e₂' st₂' e₂ st₂
  | .halt x', .halt x => x' = x
  | _, _ => False

/-- What one statement of the input and the window of it the output runs give. -/
def StepOut (C' C : CallRel (HLang c I)) (f : HFunc) (m : LegMap) (b k : Nat) (s : HStmt)
    (w : InjW) (e : HEnv) (st : H.State) (REST : List HStmt)
    (o' : BOut H.Val H.State H.Outcome) : Prop :=
  (∃ vs e₁ e₁' w₁ st₁' st₁, InjW.le w w₁ ∧ HStep c I e st s (.ok vs st₁) ∧
      H.bindVals c.structs e s.dsts vs = some e₁ ∧ Inv c f m w₁ b (k + 1) e₁' e₁ st₁' st₁ ∧
      ExecBodyO (HLang c I) C' e₁' REST st₁' o') ∨
  (∃ g as vs rs e₁ e₁' w₁ st₁' st₁, InjW.le w w₁ ∧ hSyn.call? s = some (g, as) ∧
      as.mapM (H.evalOp e) = some vs ∧ C g vs st (.ret rs st₁) ∧
      H.bindVals c.structs e s.dsts rs = some e₁ ∧ Inv c f m w₁ b (k + 1) e₁' e₁ st₁' st₁ ∧
      ExecBodyO (HLang c I) C' e₁' REST st₁' o') ∨
  (∃ x, HStep c I e st s (.halt x) ∧ ((HLang c I).Excuse x ∨ o' = .halt x)) ∨
  (∃ g as vs x, hSyn.call? s = some (g, as) ∧ as.mapM (H.evalOp e) = some vs ∧
      C g vs st (.halt x) ∧ ((HLang c I).Excuse x ∨ o' = .halt x))

theorem BodyOut.weaken {f : HFunc} {m : LegMap} {cp : List (Nat × Ty × Operand)} {b k : Nat}
    {w w₁ : InjW} (hle : InjW.le w w₁) :
    ∀ {o' o : BOut H.Val H.State H.Outcome}, BodyOut (c := c) f m cp b k w₁ o' o →
      BodyOut (c := c) f m cp b k w o' o
  | .cont _ _, .cont _ _, ⟨w₂, e₁', st₁', hle₂, hinv, hpost⟩ =>
    ⟨w₂, e₁', st₁', InjW.le_trans hle hle₂, hinv, hpost⟩
  | .halt _, .halt _, h => h
  | .cont _ _, .halt _, h => h.elim
  | .halt _, .cont _ _, h => h.elim

theorem assemble {C' C : CallRel (HLang c I)} {f : HFunc} {m : LegMap}
    {cp : List (Nat × Ty × Operand)} {b k : Nat} {s : HStmt}
    {rest : List HStmt} {w : InjW} {e : HEnv} {st : H.State} {REST : List HStmt}
    {o' : BOut H.Val H.State H.Outcome}
    (hs : StepOut C' C f m b k s w e st REST o')
    (ih : ∀ w₁ e₁' e₁ st₁' st₁, Inv c f m w₁ b (k + 1) e₁' e₁ st₁' st₁ →
      ExecBodyO (HLang c I) C' e₁' REST st₁' o' →
      ∃ b₀, ExecBodyO (HLang c I) C e₁ rest st₁ b₀ ∧
        ((∃ x, b₀ = .halt x ∧ (HLang c I).Excuse x) ∨
          BodyOut (c := c) f m cp b (k + 1 + rest.length) w₁ o' b₀)) :
    ∃ b₀, ExecBodyO (HLang c I) C e (s :: rest) st b₀ ∧
      ((∃ x, b₀ = .halt x ∧ (HLang c I).Excuse x) ∨
        BodyOut (c := c) f m cp b (k + (s :: rest).length) w o' b₀) := by
  have hlen : k + 1 + rest.length = k + (s :: rest).length := by simp; omega
  rcases hs with ⟨vs, e₁, e₁', w₁, st₁', st₁, hle, hst, hbd, hinv, hr⟩ |
      ⟨g, as, vs, rs, e₁, e₁', w₁, st₁', st₁, hle, hcs, ha, hc, hbd, hinv, hr⟩ |
      ⟨x, hst, hx⟩ | ⟨g, as, vs, x, hcs, ha, hc, hx⟩
  · obtain ⟨b₀, hb₀, hrel⟩ := ih w₁ e₁' e₁ st₁' st₁ hinv hr
    refine ⟨b₀, .step hst hbd hb₀, ?_⟩
    rcases hrel with hx | hrel
    · exact .inl hx
    · rw [hlen] at hrel
      exact .inr (BodyOut.weaken hle hrel)
  · obtain ⟨b₀, hb₀, hrel⟩ := ih w₁ e₁' e₁ st₁' st₁ hinv hr
    refine ⟨b₀, .call hcs ha hc hbd hb₀, ?_⟩
    rcases hrel with hx | hrel
    · exact .inl hx
    · rw [hlen] at hrel
      exact .inr (BodyOut.weaken hle hrel)
  · rcases hx with hx | rfl
    · exact ⟨_, .halt hst, .inl ⟨x, rfl, hx⟩⟩
    · exact ⟨_, .halt hst, .inr rfl⟩
  · rcases hx with hx | rfl
    · exact ⟨_, .callHalt hcs ha hc, .inl ⟨x, rfl, hx⟩⟩
    · exact ⟨_, .callHalt hcs ha hc, .inr rfl⟩

/-! ## Unchanged statements -/

/-- A statement of the output that is the input's, renamed, steps as the input's does. -/
theorem stmt_simW {ren : Nat → Nat} {keys : List Nat} {w : InjW} {st' st : H.State}
    {e' e : HEnv} {s : HStmt} {r' : SRes H.Val H.State H.Outcome} (hs : StRelW w st' st)
    (he : EnvM keys ren w.inj e' e) (hk : KeysOps keys s.inst.ops)
    (h : HStep c I e' st' (s.mapOps (renOp ren)) r') :
    ∃ r, HStep c I e st s r ∧ SResFrame w st' st r' r :=
  hstep_relW_frame hs he.pull (hstep_mapOps (fun o ho => (evalOp_pull (hk o ho)).symm) h)

/-- The invariant after an unchanged statement: its results are bound alike, in a world above
    the old one, the slots unchanged. -/
theorem plain_inv {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    (hdsts' : ∀ d ∈ s.dsts, d.1 ∈ f'.ids)
    {w w₁ : InjW} {e' e e₁' : HEnv} {st' st st₁' st₁ : H.State} {vs' vs : List H.Val}
    (hinv : Inv c f m w b k e' e st' st) (hle : InjW.le w w₁) (hst : StRelW w₁ st₁' st₁)
    (hvs : List.Forall₂ (ValRel w₁.inj) vs' vs) (hpriv : w₁.priv = w.priv)
    (hfr : ∀ p ∈ m.slots, ∀ b', e'[p.1]? = some (.ptr b' 0) →
      st₁'.blocks[b']? = st'.blocks[b']? ∧ w₁.inj.map b' = none)
    (hbind : H.bindVals c.structs e' s.dsts vs' = some e₁') :
    ∃ e₁, H.bindVals c.structs e s.dsts vs = some e₁ ∧
      Inv c f m w₁ b (k + 1) e₁' e₁ st₁' st₁ := by
  have hbi := Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hb)
  have hsmem : s ∈ blk.body := List.mem_of_getElem? hs
  have hplain : ∀ d ∈ s.dsts, Plain (keys0 f m) (m.rn) d.1 := fun d hd =>
    G.plain (hbi.dsts s hsmem d hd) (hdsts' d hd)
  obtain ⟨e₁, hb₀, henv⟩ := (hinv.env.mono hle.inj).bindVals c.structs hvs hplain hbind
  have hsd : ∀ p ∈ m.slots, p.1 ∉ s.dsts.map (·.1) := by
    intro p hp hm
    obtain ⟨d, hd, hdp⟩ := List.mem_map.mp hm
    exact G.slot_notK (List.mem_map_of_mem hp) (hdp ▸ hbi.dsts s hsmem d hd)
  have hda : ∀ a ∈ s.dsts.map (·.1), a ∉ (aggDefs f).map (·.1) := by
    intro a ha hD
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    exact G.repK d.1 (List.mem_append_left _ hD) (hdsts' d hd)
  refine ⟨e₁, hb₀, inv_next G hb hs hinv hle hst henv ?_ ?_ ?_ ?_ ?_ ?_ [] ?_ (fun _ _ _ hy => by simp at hy)
    (fun _ _ _ _ _ => by simp) ?_ ?_ ?_ ?_⟩
  · exact hinv.noAgg.bind hbind (fun d hd hdD => hda d.1 (List.mem_map_of_mem hd) hdD)
  · exact point_succ G.hP hb hs hinv.pt hb₀
  · intro p hp
    obtain ⟨b', blk', n, hep, hbl, hn, hsz, hbs, hlt, hum, hpr, hdist⟩ := hinv.slots p hp
    have hep₁ : e₁'[p.1]? = some (.ptr b' 0) := by
      rw [(bindVals_get hbind).1 p.1 (hsd p hp)]; exact hep
    obtain ⟨hf1, hf2⟩ := hfr p hp b' hep
    refine ⟨b', blk', n, hep₁, by rw [hf1]; exact hbl, hn, hsz, hbs, hlt, hf2,
      by rw [hpriv]; exact hpr, ?_⟩
    intro q hq hq₁
    apply hdist q hq
    rw [← (bindVals_get hbind).1 q.1 (hsd q hq)]
    exact hq₁
  · exact (bindVals_get hb₀).1
  · intro p hp
    exact (bindVals_get hbind).1 p.1 (hsd p hp)
  · intro a₂ d₂ sl₂ b₂' hlk hso hdom hep₂
    obtain ⟨d₃, -, hsT⟩ := G.slotOf_slots (a₂, sl₂) (Steps.mem_of_lookup hso)
    exact (hfr (sl₂, d₃.ty) (Steps.mem_of_lookup hsT) b₂' hep₂).1
  · rintro l hl -
    exact (bindVals_get hbind).1 l (fun hm => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
      exact G.snapK d.1 hl (hbi.dsts s hsmem d hd))
  · intro a d hlk hdom ha
    exact absurd (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk)) (hda a ha)
  · intro a d sl hlk hso hdom ha
    exact absurd (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk)) (hda a ha)
  · intro x l hl hdom ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    exact absurd (hdsts' d hd) (G.viewsK d.1 (List.mem_map_of_mem (f := (·.1))
      (Steps.mem_of_lookup hl)))
  · intro r T addr pairs hlk hsn hdom ha
    exact absurd (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk)) (hda r ha)


/-- The output's blocks of the slots, as they are unmapped in `w`, are as they were and unmapped in
    `w₁`, if every block that was unmapped is. -/
theorem slot_frame {f : HFunc} {m : LegMap}
    {w w₁ : InjW} {b k : Nat} {e' e : HEnv} {st' st st₁' : H.State}
    (hinv : Inv c f m w b k e' e st' st)
    (hfr : ∀ b', b' < st'.blocks.size → w.inj.map b' = none →
      st₁'.blocks[b']? = st'.blocks[b']? ∧ w₁.inj.map b' = none) :
    ∀ p ∈ m.slots, ∀ b', e'[p.1]? = some (.ptr b' 0) →
      st₁'.blocks[b']? = st'.blocks[b']? ∧ w₁.inj.map b' = none := by
  intro p hp b' hep
  obtain ⟨b'', blk'', n, hep', hbl, -, -, -, -, hum, -, -⟩ := hinv.slots p hp
  rw [hep] at hep'
  have : b' = b'' := by simpa using hep'
  subst this
  exact hfr b' (Array.getElem?_eq_some_iff.mp hbl).1 hum

theorem plain_step {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) {C' C : CallRel (HLang c I)}
    (hC : CallLe (Rel.injW c I) C' C) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    (hdsts' : ∀ d ∈ s.dsts, d.1 ∈ f'.ids)
    {w : InjW} {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st)
    {rest' : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C' e' (s.mapOps (renOp (m.rn)) :: rest') st' o') :
    StepOut C' C f m b k s w e st rest' o' := by
  have hbi := Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hb)
  have hsmem := List.mem_of_getElem? hs
  have hk : KeysOps (s.inst.ops.flatMap Operand.ids) s.inst.ops :=
    fun o ho x hx => List.mem_flatMap.mpr ⟨o, ho, hx⟩
  have henvS := hinv.envStmt G hb hs
  rcases S11a.execBody_full h with ⟨vs', st₁', e₁', hstep, hbind, hr⟩ | ⟨x', hstep, rfl⟩ |
      ⟨g, as', vs', rs', st₁', e₁', hcall, ha, hc', hbind, hr⟩ | ⟨g, as', vs', x', hcall, ha, hc', rfl⟩
  · obtain ⟨r, hr₀, hrel⟩ := stmt_simW hinv.stw henvS hk hstep
    cases r with
    | halt x => exact hrel.elim
    | ok vs st₁ =>
      obtain ⟨w₁, hle, hpriv, hvs, hst, hfr, -⟩ := hrel
      obtain ⟨e₁, hb₀, hinv₁⟩ := plain_inv G hb hs hdsts' hinv hle hst hvs hpriv
        (slot_frame hinv hfr) hbind
      exact .inl ⟨vs, e₁, e₁', w₁, st₁', st₁, hle, hr₀, hb₀, hinv₁, hr⟩
  · obtain ⟨r, hr₀, hrel⟩ := stmt_simW hinv.stw henvS hk hstep
    cases r with
    | ok vs st₁ => exact hrel.elim
    | halt x =>
      have hx : x' = x := hrel
      subst hx
      exact .inr (.inr (.inl ⟨x', hr₀, .inr rfl⟩))
  · obtain ⟨as, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := renOp (m.rn)) hcall
    have hargs : as.mapM (H.evalOp (pullEnv (s.inst.ops.flatMap Operand.ids) (m.rn) e')) = some vs' := by
      rw [← mapM_agree (H.evalOp e') (H.evalOp (pullEnv (s.inst.ops.flatMap Operand.ids) (m.rn) e'))
        (renOp (m.rn)) as (fun o ho => (evalOp_pull (hk o (by
          simpa [hsi, HInst.ops, Inst.args] using ho))).symm)]
      exact ha
    obtain ⟨vs, hvs, hrel⟩ := mapM_evalOp_rel henvS.pull as hargs
    have hS : ∀ b' ∈ m.slots.filterMap (fun p => match e'[p.1]? with
        | some (H.Val.ptr b' _) => some b' | _ => none),
        b' < st'.blocks.size ∧ w.inj.map b' = none ∧ w.priv b' = none := by
      intro b' hb'
      obtain ⟨p, hp, hpb⟩ := List.mem_filterMap.mp hb'
      obtain ⟨b'', blk'', n, hep, hbl, -, -, -, -, hum, hpr, -⟩ := hinv.slots p hp
      rw [hep] at hpb
      simp only [Option.some.injEq] at hpb
      subst hpb
      exact ⟨(Array.getElem?_eq_some_iff.mp hbl).1, hum, hpr⟩
    obtain ⟨o, ho, hor⟩ := injW_call hC hinv.stw hrel hS hc'
    have hcs : hSyn.call? s = some (g, as) := hSyn_call.mpr hsi
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact .inr (.inr (.inr ⟨g, as, vs, x, hcs, hvs, ho, .inl hx⟩))
    · cases o with
      | halt x => exact hor.elim
      | ret rs st₁ =>
        obtain ⟨w₁, hle, hpriv, hrs, hst₁, -, -, hSf⟩ := hor
        obtain ⟨e₁, hb₀, hinv₁⟩ := plain_inv G hb hs hdsts' hinv hle hst₁ hrs hpriv
          (fun p hp b' hep => by
            have := hSf b' (List.mem_filterMap.mpr ⟨p, hp, by rw [hep]⟩)
            exact this) hbind
        exact .inr (.inl ⟨g, as, vs, rs, e₁, e₁', w₁, st₁', st₁, hle, hcs, hvs, ho, hb₀, hinv₁, hr⟩)
  · obtain ⟨as, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := renOp (m.rn)) hcall
    have hargs : as.mapM (H.evalOp (pullEnv (s.inst.ops.flatMap Operand.ids) (m.rn) e')) = some vs' := by
      rw [← mapM_agree (H.evalOp e') (H.evalOp (pullEnv (s.inst.ops.flatMap Operand.ids) (m.rn) e'))
        (renOp (m.rn)) as (fun o ho => (evalOp_pull (hk o (by
          simpa [hsi, HInst.ops, Inst.args] using ho))).symm)]
      exact ha
    obtain ⟨vs, hvs, hrel⟩ := mapM_evalOp_rel henvS.pull as hargs
    have hS : ∀ b' ∈ m.slots.filterMap (fun p => match e'[p.1]? with
        | some (H.Val.ptr b' _) => some b' | _ => none),
        b' < st'.blocks.size ∧ w.inj.map b' = none ∧ w.priv b' = none := by
      intro b' hb'
      obtain ⟨p, hp, hpb⟩ := List.mem_filterMap.mp hb'
      obtain ⟨b'', blk'', n, hep, hbl, -, -, -, -, hum, hpr, -⟩ := hinv.slots p hp
      rw [hep] at hpb
      simp only [Option.some.injEq] at hpb
      subst hpb
      exact ⟨(Array.getElem?_eq_some_iff.mp hbl).1, hum, hpr⟩
    obtain ⟨o, ho, hor⟩ := injW_call hC hinv.stw hrel hS hc'
    have hcs : hSyn.call? s = some (g, as) := hSyn_call.mpr hsi
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact .inr (.inr (.inr ⟨g, as, vs, x, hcs, hvs, ho, .inl hx⟩))
    · cases o with
      | ret rs st₁ => exact hor.elim
      | halt x =>
        have hx : x' = x := hor
        subst hx
        exact .inr (.inr (.inr ⟨g, as, vs, x', hcs, hvs, ho, .inr rfl⟩))

end sim

end Fe.Sonatina.Stage3.Place.MemLeg
