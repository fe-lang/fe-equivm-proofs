import Fe.Sonatina.Stage3.Steps.MemLegMake

/-!
# `agg.make` into a slot (`s3/memleg`)

The output stores the fields of the aggregate into its slot (`storeAll_run`): the slot then holds
the cells of the values the output's operands have, which are related to the values the input's
aggregate has (`ContAt`).  The invariant's other parts are carried over the window by the frame
facts: the window changes the environment at the new pointers only, and the state in the slot's
block only.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-! ## Frame facts -/

theorem aggTable_ids {f : HFunc} {a : Nat} (ha : a ∈ (aggTable f).map (·.1)) : a ∈ f.ids := by
  obtain ⟨⟨a', T, os⟩, hm, rfl⟩ := List.mem_map.mp ha
  obtain ⟨blk, hblk, k, hk⟩ := aggTable_mem hm
  exact (Cfg.HFunc.blockIn hblk).dsts _ (List.mem_of_getElem? hk) (a', T) (by simp)

/-- A result of the statement is not in scope before it. -/
theorem domAt_not_dst {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {a : Nat}
    (hdom : DomAt f.skel f.dom b k a) (ha : a ∈ s.dsts.map (·.1)) : False :=
  Before.irrefl ((domAt_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hb hs ha)).mp hdom)

theorem noAgg_frame {f : HFunc} {X : List Nat} (hX : ∀ x ∈ X, x ∉ f.ids) {e' ea : HEnv}
    (hea : ∀ x, x ∉ X → ea[x]? = e'[x]?) (h : NoAgg ((aggTable f).map (·.1)) e') :
    NoAgg ((aggTable f).map (·.1)) ea := by
  intro a ha
  rw [hea a (fun hx => hX a hx (aggTable_ids ha))]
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

/-- The values of the output's operands are related to the input's. -/
theorem window_vals {f : HFunc} {m : LegMap} {w : InjW} {e' e : HEnv} {os : List Operand}
    {vs'' vs : List H.Val} (hk : KeysOps f.ids os)
    (he : EnvM f.ids (S11a.renId m.ren) w.inj e' e)
    (hvs'' : (os.map (renOp (S11a.renId m.ren))).mapM (H.evalOp e') = some vs'')
    (hvs : os.mapM (H.evalOp e) = some vs) : ValsRel w.inj vs'' vs := by
  rw [mapM_agree (H.evalOp e') (H.evalOp (pullEnv f.ids (S11a.renId m.ren) e'))
    (renOp (S11a.renId m.ren)) os (fun o ho => (evalOp_pull (hk o ho)).symm)] at hvs''
  obtain ⟨vs₂, hvs₂, hr⟩ := mapM_evalOp_rel he.pull os hvs''
  rw [hvs] at hvs₂
  cases hvs₂
  exact ValsRel.ofForall₂ hr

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

/-! ## The window of an `agg.make` -/

section make

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps : List Nat}

/-- `agg.make` of the tier with a slot: the output stores the fields into it. -/
theorem make_slot (G : Spec structs f f' m geps) (hc : c.structs = structs)
    {C' C : CallRel (HLang c I)} {b k : Nat} {blk : HBlock} {a : Nat} {T : Ty} {os : List Operand}
    {fs : List Ty} {sl : Nat} {gs : List Nat} {body' body'' : List HStmt}
    (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(a, T)], .aggMake T (os.map AggArg.op)⟩)
    (hlk : (aggTable f).lookup a = some (T, os)) (hmk : makeOk structs f.decls T os = some fs)
    (hso : m.slotOf.lookup a = some sl) (hsl : m.slots.lookup sl = some T)
    (hw : storeWin T (.var sl) 0 fs (os.map (renOp (S11a.renId m.ren))) body' = some (gs, body''))
    (hgs : ∀ g ∈ gs, g ∈ geps) {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w b k e' e st' st) {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[(a, T)], .aggMake T (os.map AggArg.op)⟩ w e st body'' o' := by
  obtain ⟨vs, hvs, hf, hst, hbd⟩ := make_input (I := I) G hc hb hs hmk hinv
  subst hc
  obtain ⟨b₀, blk₀, n, hep, hbl, hn, hsz, hbs, hlt, hum, hpr, hdist⟩ :=
    hinv.slots (sl, T) (Steps.mem_of_lookup hsl)
  obtain ⟨hgl, hol, hbody'⟩ := storeWin_spec T (.var sl) 0 fs _ body' gs body'' hw
  obtain ⟨hfld, -, hne, hval, -, hsize, hoff⟩ := aggFields_spec (makeOk_spec hmk).1
  have hn' : n = 32 * fs.length := by
    have h1 : H.sizeOf c.structs sizeFuel T = some n := hn
    rw [hsize] at h1
    exact (Option.some.inj h1).symm
  obtain ⟨hb₀, hbk⟩ := Array.getElem?_eq_some_iff.mp hbl
  have hbi := Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hb)
  have hk : KeysOps f.ids os := by
    have := hbi.ops _ (List.mem_of_getElem? hs)
    simpa only [ops_aggMake] using this
  have hfresh : ∀ g ∈ gs, g ∉ (Operand.var sl).ids ∧
      ∀ o ∈ os.map (renOp (S11a.renId m.ren)), g ∉ o.ids := by
    intro g hg
    refine ⟨fun hmem => ?_, fun o ho hmem => ?_⟩
    · have : g = sl := by simpa [Operand.ids] using hmem
      exact G.gep_ne_slot (hgs g hg) (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hsl))
        this
    · obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.mp ho
      cases o₀ with
      | var x =>
        have : g = S11a.renId m.ren x := by simpa [renOp, Operand.ids] using hmem
        exact G.ren_ne_gep (hk _ ho₀ x (by simp [Operand.ids])) (hgs g hg) this.symm
      | imm bb nn => simp [renOp, Operand.ids] at hmem
  rw [hbody'] at h
  obtain ⟨vs'', ea, hvs'', hfit'', hea, hrest⟩ := storeAll_run (c := c) (I := I) (C := C')
    (T := T) (base := .var sl) (d := b₀) (off := 0) fs gs (os.map (renOp (S11a.renId m.ren))) 0
    e' st' blk₀ body'' o' hgl hol (by simpa [H.evalOp] using hep) hval
    (fun j hj => by simpa using hoff j hj) hbl (by omega) (by omega) hfresh h
  have hrel := window_vals hk hinv.env hvs'' hvs
  have hlen : vs''.length = fs.length := hfit''.length_eq
  obtain ⟨v₀, vs₀, rfl⟩ : ∃ v₀ vs₀, vs'' = v₀ :: vs₀ := by
    cases vs'' with
    | nil =>
      exfalso
      apply hne
      cases fs with
      | nil => rfl
      | cons x xs => simp at hlen
    | cons v vs => exact ⟨v, vs, rfl⟩
  simp only [Nat.mul_zero, Nat.zero_add] at hrest
  have hsc : ∀ x ∈ v₀ :: vs₀, x.isScalar = true := forall₂_fits_scalar hfit''
  have hstw : StRelW w (writeLeaves st' b₀ 0 (v₀ :: vs₀)) st :=
    writeLeaves_private hinv.stw hum hpr 0 v₀ vs₀ hsc
  have hgnot : ∀ x ∈ gs, x ∉ f.ids := fun g hg => G.gep_notK (hgs g hg)
  have haD : a ∈ (aggTable f).map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk)
  have hsl' : ∀ p ∈ m.slots, ea[p.1]? = e'[p.1]? := fun p hp =>
    hea _ (fun hg => G.gep_ne_slot (hgs _ hg) (List.mem_map_of_mem (f := (·.1)) hp) rfl)
  have hblk : ∀ (b₂ : Nat) (blk₂ : H.MemBlock), st'.blocks[b₂]? = some blk₂ →
      ∃ blk₃ : H.MemBlock, (writeLeaves st' b₀ 0 (v₀ :: vs₀)).blocks[b₂]? = some blk₃ ∧
        blk₃.size = blk₂.size ∧ blk₃.bytes.size = blk₂.bytes.size :=
    fun _ _ h₂ => writeLeaves_size_get (b := b₀) st' 0 hsc h₂
  have hinv₁ : Inv c f m w b (k + 1) ea (e.insert a (.agg vs)) (writeLeaves st' b₀ 0 (v₀ :: vs₀))
      st := by
    refine inv_next G hb hs hinv (InjW.le_refl w) hstw ?_
      (noAgg_frame hgnot hea hinv.noAgg) (point_succ G.hP hb hs hinv.pt hbd)
      (slots_frame hinv.slots hsl' hblk) ?_ hsl' ?_ ?_ ?_
    · refine envM_insert_in (envM_frame (fun g hg k hk => G.ren_ne_gep hk (hgs g hg)) hea
        hinv.env) ?_
      rw [S11a.renId_none (G.ren_agg haD), hea a (fun hg => hgnot a hg (aggTable_ids haD))]
      exact hinv.noAgg a haD
    · intro x hx
      have hax : a ≠ x := fun h => hx (by simp [h])
      rw [insert_get]
      simp [hax]
    · intro a₂ T₂ os₂ sl₂ b₂' hlk₂ hso₂ hdom₂ hep₂
      have hne₂ : b₂' ≠ b₀ := by
        intro hbb
        obtain ⟨T₃, os₃, -, hsT⟩ := G.slotOf_slots (a₂, sl₂) (Steps.mem_of_lookup hso₂)
        have hsl₂ : sl₂ = sl :=
          hdist (sl₂, T₃) (Steps.mem_of_lookup hsT) (by show e'[sl₂]? = _; rw [hep₂, hbb])
        rw [hsl₂] at hso₂
        have haa := lookup_inj G.slotOf_nodup hso₂ hso
        have hd : DomAt f.skel f.dom b k a := by rw [← haa]; exact hdom₂
        exact domAt_not_dst G.hP hb hs hd (by simp)
      exact writeLeaves_blocks_ne st' hne₂ 0 v₀ vs₀ hsc
    · intro a₂ T₂ os₂ hlk₂ hdom₂ ha₂
      have haa : a₂ = a := by simpa using ha₂
      rw [haa, hlk] at hlk₂
      cases hlk₂
      rw [haa]
      exact make_virt_at G hb hs hinv hvs hf
    · intro a₂ T₂ os₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
      have haa : a₂ = a := by simpa using ha₂
      rw [haa, hso] at hso₂
      have hsl₂ : sl = sl₂ := Option.some.inj hso₂
      rw [haa, ← hsl₂]
      refine ⟨b₀, v₀ :: vs₀, vs, ?_, by rw [insert_get]; simp, hrel, ?_⟩
      · rw [hea sl (fun hg => G.gep_ne_slot (hgs _ hg)
          (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hsl)) rfl)]
        exact hep
      · intro j hj
        have hsz₂ : 0 + 32 * (v₀ :: vs₀).length ≤ st'.blocks[b₀].bytes.size := by
          rw [hbk, hbs, hlen, hn']
          omega
        have := cellsAt_writeLeaves st' hb₀ v₀ vs₀ hsc hsz₂ hj
        rwa [Nat.zero_add] at this
  exact .inl ⟨[.agg vs], e.insert a (.agg vs), ea, w, writeLeaves st' b₀ 0 (v₀ :: vs₀), st,
    InjW.le_refl w, hst, hbd, hinv₁, hrest⟩

end make

end Fe.Sonatina.Stage3.Place.MemLeg
