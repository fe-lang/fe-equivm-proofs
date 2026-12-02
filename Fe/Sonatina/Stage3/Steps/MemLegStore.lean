import Fe.Sonatina.Stage3.Steps.MemLegLeaf

/-!
# The aggregate `mstore` (`s3/memleg`)

The output stores the fields at the destination (`storeAll_run`) when the input's `mstore` of the
aggregate resolves.  The output's run of the first `gep` gives the destination's value
(`exec_storeAll_base`); related states resolve both or neither (`StRel.range_rel`); an input that
does not resolve is `ub`, which excuses the output.  The offsets the window adds do not wrap
(`State.range_no_wrap`, the one place the bound is used).
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

theorem aggTable_keys {f : HFunc} {a : Nat} {T : Ty} {os : List Operand}
    (h : (aggTable f).lookup a = some (T, os)) : KeysOps f.ids os := by
  obtain ⟨blk, hblk, k, hk⟩ := aggTable_mem (Steps.mem_of_lookup h)
  have := (Cfg.HFunc.blockIn hblk).ops _ (List.mem_of_getElem? hk)
  simpa only [ops_aggMake] using this

theorem rangeRel_at {ρ : Inj} {d' o : Nat} {r : H.Range} (h : RangeRel ρ (.at d' o) r) :
    ∃ d₀, ρ.map d' = some d₀ ∧ r = .at d₀ o := by
  cases h
  exact ⟨_, ‹_›, rfl⟩

/-- A value of the input's operand and the output's renamed operand, both evaluated. -/
theorem window_val {f : HFunc} {m : LegMap} {w : InjW} {e' e : HEnv} {dst : Operand}
    {x' x : H.Val} (hk : ∀ y ∈ dst.ids, y ∈ f.ids)
    (he : EnvM f.ids (S11a.renId m.ren) w.inj e' e)
    (hx' : H.evalOp e' (renOp (S11a.renId m.ren) dst) = some x') (hx : H.evalOp e dst = some x) :
    ValRel w.inj x' x := by
  have := window_vals (os := [dst]) (vs'' := [x']) (vs := [x]) (fun o ho => by rw [List.mem_singleton.mp ho]; exact hk) he
    (by simp [hx']) (by simp [hx])
  cases this with
  | cons hv _ => exact hv

section store

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps : List Nat}

theorem Spec.renOp_ids_ne (G : Spec structs f f' m geps) {o : Operand} {g : Nat}
    (ho : ∀ x ∈ o.ids, x ∈ f.ids) (hg : g ∈ geps) : g ∉ (renOp (S11a.renId m.ren) o).ids := by
  cases o with
  | var x =>
    intro hmem
    have : g = S11a.renId m.ren x := by simpa [renOp, Operand.ids] using hmem
    exact G.ren_ne_gep (ho x (by simp [Operand.ids])) hg this.symm
  | imm bb nn => simp [renOp, Operand.ids]

theorem exec_storeAll_base' {C : CallRel (HLang c I)} {T : Ty} {base : Operand} {j : Nat}
    {τs : List Ty} {gs : List Nat} {os : List Operand} {rest : List HStmt} {e : HEnv}
    {st : H.State} {o' : BOut H.Val H.State H.Outcome} (hτ : τs ≠ [])
    (hg : gs.length = τs.length) (ho : os.length = τs.length)
    (h : ExecBodyO (HLang c I) C e (storeAll T base j gs τs os ++ rest) st o') :
    ∃ x, H.evalOp e base = some x := by
  cases τs with
  | nil => exact absurd rfl hτ
  | cons τ τs =>
    cases gs with
    | nil => simp at hg
    | cons g gs =>
      cases os with
      | nil => simp at ho
      | cons o os => exact exec_storeAll_base h

/-- The aggregate `mstore` of the tier: the output stores the fields at the destination. -/
theorem store_step (G : Spec structs f f' m geps) (hc : c.structs = structs)
    {C' C : CallRel (HLang c I)} {b k : Nat} {blk : HBlock} {dst : Operand} {a : Nat} {T : Ty}
    {os : List Operand} {fs : List Ty} {gs : List Nat} {body' body'' : List HStmt}
    (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[], .base (.mstore dst (.var a) T)⟩) (hvT : Ty.value T = false)
    (hlk : (aggTable f).lookup a = some (T, os)) (hvd : valueOp f.decls dst = true)
    (hmk : makeOk structs f.decls T os = some fs)
    (hw : storeWin T (renOp (S11a.renId m.ren) dst) 0 fs (os.map (renOp (S11a.renId m.ren)))
      body' = some (gs, body''))
    (hgs : ∀ g ∈ gs, g ∈ geps) {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w b k e' e st' st) {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[], .base (.mstore dst (.var a) T)⟩ w e st body'' o' := by
  subst hc
  obtain ⟨hgl, hol, hbody'⟩ := storeWin_spec T _ 0 fs _ body' gs body'' hw
  obtain ⟨hfld, -, hne, hval, hh, hsize, hoff⟩ := aggFields_spec (makeOk_spec hmk).1
  have hbi := Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hb)
  have hkd : ∀ y ∈ dst.ids, y ∈ f.ids :=
    hbi.ops _ (List.mem_of_getElem? hs) dst (by simp [HInst.ops, Inst.args])
  have hops := stmt_uses G.hP hb hinv.reach hs hinv.pt
  have hokd : OperandOk f c.structs e dst := hops dst (by simp [HInst.args, HInst.skel, Inst.args])
  have hdom : DomAt f.skel f.dom b k a :=
    ops_domAt G.hP hb hinv.reach hs (.var a) (by simp [HInst.args, HInst.skel, Inst.args]) a rfl
  obtain ⟨x, hx, hxs⟩ := valueOp_scalar hvd hokd
  obtain ⟨vs, -, -, hea, hvs, hfit, -, -⟩ := hinv.virt a T os hlk hdom
  have hn : H.sizeOf c.structs sizeFuel T = some (32 * fs.length) := hsize
  obtain ⟨hmst1, hmst2⟩ := stepInst_mstore_agg c I e st hx hxs hea hvT hh hfit hn
  have hn0 : 32 * fs.length ≠ 0 := by
    have : 0 < fs.length := List.length_pos_of_ne_nil hne
    omega
  rcases hrx : st.range x (32 * fs.length) with _ | r
  · exact .inr (.inr (.inl ⟨.ub, .ub (hmst1 hrx), .inl (by exact Or.inl rfl)⟩))
  rw [hbody'] at h
  obtain ⟨x', hx'⟩ := exec_storeAll_base' hne hgl hol h
  have hrelx : ValRel w.inj x' x := window_val hkd hinv.env hx' hx
  have hor := hinv.stw.base.range_rel hrelx (32 * fs.length)
  rw [hrx] at hor
  obtain ⟨r', hr', hrr⟩ : ∃ r', st'.range x' (32 * fs.length) = some r' ∧ RangeRel w.inj r' r := by
    generalize st'.range x' (32 * fs.length) = q at hor
    cases hor with
    | some hh => exact ⟨_, rfl, hh⟩
  obtain ⟨d', o₁, rfl⟩ := range_is_ptr hn0 hr'
  obtain ⟨blk', hbl', hle', rfl⟩ := range_ptr_inv hn0 hr'
  have hnw : o₁ + 32 * fs.length < 2 ^ 256 := H.State.range_no_wrap hn0 hr'
  obtain ⟨d₀, hm, rfl⟩ := rangeRel_at hrr
  have hst : HStep c I e st ⟨[], .base (.mstore dst (.var a) T)⟩
      (.ok [] (st.write (.at d₀ o₁) (H.Val.agg vs).cells)) := .ok (hmst2 _ hrx)
  have hbd : H.bindVals c.structs e [] [] = some e := S11a.bindVals_nil c.structs e
  have hk := aggTable_keys hlk
  have hfresh : ∀ g ∈ gs, g ∉ (renOp (S11a.renId m.ren) dst).ids ∧
      ∀ o ∈ os.map (renOp (S11a.renId m.ren)), g ∉ o.ids := by
    intro g hg
    refine ⟨G.renOp_ids_ne hkd (hgs g hg), fun o ho => ?_⟩
    obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.mp ho
    exact G.renOp_ids_ne (hk o₀ ho₀) (hgs g hg)
  obtain ⟨vs'', ea, hvs'', hfit'', hea', hrest⟩ := storeAll_run (c := c) (I := I) (C := C')
    (T := T) (base := renOp (S11a.renId m.ren) dst) (d := d') (off := o₁) fs gs
    (os.map (renOp (S11a.renId m.ren))) 0 e' st' blk' body'' o' hgl hol hx' hval
    (fun j hj => by simpa using hoff j hj) hbl' (by omega) (by omega) hfresh h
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
  simp only [Nat.mul_zero, Nat.add_zero] at hrest
  have hsc : ∀ y ∈ v₀ :: vs₀, y.isScalar = true := forall₂_fits_scalar hfit''
  cases hrel with
  | cons hv hrs =>
    have hstw := writeLeaves_mapped hinv.stw hm o₁ hsc (ValsRel.cons hv hrs)
    have hgnot : ∀ y ∈ gs, y ∉ f.ids := fun g hg => G.gep_notK (hgs g hg)
    have hsl' : ∀ p ∈ m.slots, ea[p.1]? = e'[p.1]? := fun p hp =>
      hea' _ (fun hg => G.gep_ne_slot (hgs _ hg) (List.mem_map_of_mem (f := (·.1)) hp) rfl)
    refine .inl ⟨[], e, ea, w, _, _, InjW.le_refl w, hst, hbd, ?_, hrest⟩
    refine inv_next G hb hs hinv (InjW.le_refl w) hstw
      (envM_frame (fun g hg k hk => G.ren_ne_gep hk (hgs g hg)) hea' hinv.env)
      (noAgg_frame hgnot hea' hinv.noAgg) (point_succ G.hP hb hs hinv.pt hbd)
      (slots_frame hinv.slots hsl' fun _ _ h₂ => writeLeaves_size_get (b := d') st' o₁ hsc h₂)
      (fun _ _ => rfl) hsl' ?_ ?_ ?_
    · intro a₂ T₂ os₂ sl₂ b₂' hlk₂ hso₂ hdom₂ hep₂
      have hne₂ : b₂' ≠ d' := by
        intro hbb
        obtain ⟨T₃, os₃, -, hsT⟩ := G.slotOf_slots (a₂, sl₂) (Steps.mem_of_lookup hso₂)
        obtain ⟨b₃, blk₃, n₃, hep₃, -, -, -, -, -, hum₃, -, -⟩ :=
          hinv.slots (sl₂, T₃) (Steps.mem_of_lookup hsT)
        have hep₃' : e'[sl₂]? = some (.ptr b₃ 0) := hep₃
        have hb₃ : b₂' = b₃ := by
          rw [hep₂] at hep₃'
          simpa using hep₃'
        rw [← hb₃, hbb, hm] at hum₃
        cases hum₃
      exact writeLeaves_blocks_ne st' hne₂ o₁ v₀ vs₀ hsc
    · intro a₂ T₂ os₂ hlk₂ hdom₂ ha₂
      simp at ha₂
    · intro a₂ T₂ os₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
      simp at ha₂

end store

end Fe.Sonatina.Stage3.Place.MemLeg
