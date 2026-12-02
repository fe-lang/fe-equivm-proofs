import Fe.Sonatina.Stage3.Steps.MemLeg2Src

/-!
# Frame facts for the windows (`s3/memleg2a`)

What a window leaves of the invariant: it changes the environment at the new ids only (`noAgg_frame`,
`envM_frame`), the state in one block only (`slots_frame`); the facts about operands in scope, the
extraction of a field's value, and the range an `mstore` resolves.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg2

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-! ## Helpers -/

/-- The operands a statement of the input uses are in scope where it is. -/
theorem ops_domAt {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {s : HStmt}
    (hs : blk.body[k]? = some s) :
    ∀ o ∈ s.inst.args, ∀ x, o = .var x → DomAt f.skel f.dom b k x := by
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hr' : (f.dom.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  obtain ⟨_, hbody, _⟩ := Steps.ssa_block (hPre_ssa hP) hmem hr'
  intro o ho x hox
  subst hox
  have hs' : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  have hu := hbody k _ hs' (.var x) ho
  have := Steps.useOk_sound (hPre_ids hP) hu
  rw [show blk.skel.id = b from hid] at this
  exact this

theorem agg_fitsIn {structs : List (String × List Ty)} {T : Ty} {fs : List Ty} {vs : List H.Val}
    (hf : T.fieldTys structs = some fs) (h : H.Val.fitsEach structs vs fs = true) :
    (H.Val.agg vs).fitsIn structs T = true := by
  simp only [H.Val.fitsIn, hf]
  exact h

theorem bindVals_one {structs : List (String × List Ty)} {e : HEnv} {d : Nat} {ty : Ty}
    {v : H.Val} (h : v.fitsIn structs ty = true) :
    H.bindVals structs e [(d, ty)] [v] = some (e.insert d v) := by
  simp [H.bindVals, h]

theorem envM_insert_in {keys : List Nat} {ren : Nat → Nat} {ρ : Inj} {e' e : HEnv}
    (he : EnvM keys ren ρ e' e) {a : Nat} {v : H.Val} (hna : e'[ren a]? = none) :
    EnvM keys ren ρ e' (e.insert a v) := by
  intro k hk v' hv
  obtain ⟨v₂, hv₂, hr⟩ := he k hk v' hv
  have hak : a ≠ k := by
    intro hak
    subst hak
    rw [hna] at hv
    cases hv
  refine ⟨v₂, ?_, hr⟩
  rw [insert_get]
  simp [hak, hv₂]

theorem lookup_inj {l : List (Nat × Nat)} (hnd : (l.map (·.2)).Nodup) {a₁ a₂ s : Nat}
    (h₁ : l.lookup a₁ = some s) (h₂ : l.lookup a₂ = some s) : a₁ = a₂ := by
  have := List.inj_on_of_nodup_map hnd (Steps.mem_of_lookup h₁) (Steps.mem_of_lookup h₂) rfl
  exact (Prod.mk.inj this).1

theorem forall₂_fits_scalar : ∀ {vs : List H.Val} {fs : List Ty},
    List.Forall₂ (fun v τ => v.fits τ = true) vs fs → ∀ x ∈ vs, x.isScalar = true
  | _, _, .nil, x, hx => by simp at hx
  | _, _, .cons h hs, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact H.Val.isScalar_of_fits h
    · exact forall₂_fits_scalar hs x hx

theorem Spec.ren_agg {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) {a : Nat}
    (ha : a ∈ (aggDefs f).map (·.1)) : m.ren.lookup a = none :=
  S11a.lookup_eq_none (fun p hp hpa =>
    (List.nodup_append.mp G.D_nodup).2.2 a ha p.1 (List.mem_map_of_mem hp) hpa.symm)

/-- A result of the statement is not in scope before it. -/
theorem domAt_not_dst {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {a : Nat}
    (hdom : DomAt f.skel f.dom b k a) (ha : a ∈ s.dsts.map (·.1)) : False :=
  Before.irrefl ((domAt_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hb hs ha)).mp hdom)

theorem noAgg_frame {f : HFunc} {X : List Nat} (hX : ∀ x ∈ X, x ∉ f.ids) {e' ea : HEnv}
    (hea : ∀ x, x ∉ X → ea[x]? = e'[x]?) (h : NoAgg ((aggDefs f).map (·.1)) e') :
    NoAgg ((aggDefs f).map (·.1)) ea := by
  intro a ha
  rw [hea a (fun hx => hX a hx (aggDefs_ids ha))]
  exact h a ha

theorem envM_frame {f : HFunc} {ren : Nat → Nat} {X : List Nat} {ρ : Inj} {e' ea e : HEnv}
    (hX : ∀ x ∈ X, ∀ k ∈ f.ids, ren k ≠ x) (hea : ∀ x, x ∉ X → ea[x]? = e'[x]?)
    (he : EnvM f.ids ren ρ e' e) : EnvM f.ids ren ρ ea e := by
  intro k hk v hv
  rw [hea _ (fun hx => hX _ hx k hk rfl)] at hv
  exact he k hk v hv

theorem slots_frame {structs : List (String × List Ty)} {ss : List (Nat × Ty)} {w : InjW}
    {st' st₁' : H.State} {e' e₁' : HEnv} (h : SlotsOkFor structs ss w st' e')
    (hsl : ∀ p ∈ ss, e₁'[p.1]? = e'[p.1]?)
    (hblk : ∀ (b₂ : Nat) (blk : H.MemBlock), st'.blocks[b₂]? = some blk → ∃ blk₂ : H.MemBlock,
      st₁'.blocks[b₂]? = some blk₂ ∧
      blk₂.size = blk.size ∧ blk₂.bytes.size = blk.bytes.size) :
    SlotsOkFor structs ss w st₁' e₁' := by
  intro p hp
  obtain ⟨b', blk, n, hep, hbl, hn, hsz, hbs, hlt, hum, hpr, hdist⟩ := h p hp
  obtain ⟨blk₂, hbl₂, hs₂, hb₂⟩ := hblk b' blk hbl
  refine ⟨b', blk₂, n, by rw [hsl p hp]; exact hep, hbl₂, hn, by rw [hs₂]; exact hsz,
    by rw [hb₂]; exact hbs, hlt, hum, hpr, ?_⟩
  intro q hq hq₁
  exact hdist q hq (by rw [← hsl q hq]; exact hq₁)

theorem writeLeaves_size_get {b : Nat} {v : H.Val} {vs : List H.Val} (st : H.State) (o : Nat)
    (hsc : ∀ x ∈ v :: vs, x.isScalar = true) {b' : Nat} {blk : H.MemBlock}
    (h : st.blocks[b']? = some blk) :
    ∃ blk', (writeLeaves st b o (v :: vs)).blocks[b']? = some blk' ∧ blk'.size = blk.size ∧
      blk'.bytes.size = blk.bytes.size := by
  rw [writeLeaves_eq b v vs st o hsc]
  exact write_size_get st b o _ h

theorem fitsEach_get {structs : List (String × List Ty)} :
    ∀ {vs : List H.Val} {fs : List Ty} {j : Nat} {τ : Ty},
      H.Val.fitsEach structs vs fs = true → fs[j]? = some τ →
        ∃ vj, vs[j]? = some vj ∧ vj.fitsIn structs τ = true
  | [], [], j, τ, _, h => by simp at h
  | v :: vs, t :: ts, 0, τ, hf, h => by
    simp only [H.Val.fitsEach, Bool.and_eq_true] at hf
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨v, rfl, hf.1⟩
  | v :: vs, t :: ts, j + 1, τ, hf, h => by
    simp only [H.Val.fitsEach, Bool.and_eq_true] at hf
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨vj, hvj, hfit⟩ := fitsEach_get hf.2 h
    exact ⟨vj, by simpa using hvj, hfit⟩
  | [], _ :: _, _, _, hf, _ => by simp [H.Val.fitsEach] at hf
  | _ :: _, [], _, _, hf, _ => by simp [H.Val.fitsEach] at hf

theorem valsRel_get {ρ : Inj} {vs' vs : List H.Val} (h : ValsRel ρ vs' vs) {j : Nat}
    {vj : H.Val} (hj : vs[j]? = some vj) : ∃ v', vs'[j]? = some v' ∧ ValRel ρ v' vj := by
  have hr := ValsRel.getElem?_rel h j
  rw [hj] at hr
  generalize vs'[j]? = x at hr
  cases hr with
  | some hr => exact ⟨_, rfl, hr⟩

theorem range_ptr_inv {st : H.State} {b o len : Nat} {r : H.Range} (hl : len ≠ 0)
    (h : st.range (.ptr b o) len = some r) :
    ∃ blk, st.blocks[b]? = some blk ∧ o + len ≤ blk.size ∧ r = .at b o := by
  unfold H.State.range at h
  simp only [hl, ↓reduceIte] at h
  cases hb : st.blocks[b]? with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb] at h
    by_cases hle : o + len ≤ blk.size ∧ o + len < 2 ^ 256
    · rw [ite_eq_left hle] at h
      exact ⟨blk, rfl, hle.1, (Option.some.inj h).symm⟩
    · rw [ite_eq_right hle] at h
      cases h

theorem range_is_ptr {st : H.State} {x : H.Val} {len : Nat} {r : H.Range} (hl : len ≠ 0)
    (h : st.range x len = some r) : ∃ b o, x = .ptr b o := by
  cases x with
  | ptr b o => exact ⟨b, o, rfl⟩
  | int _ _ => simp [H.State.range, hl] at h
  | agg _ => simp [H.State.range, hl] at h



end Fe.Sonatina.Stage3.Place.MemLeg2
