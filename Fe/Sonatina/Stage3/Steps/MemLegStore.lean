import Fe.Sonatina.Stage3.Steps.MemLegLeaf

/-!
# The aggregate `mstore` (`s3/memleg2a`)

The output runs the window of the aggregate's leaves at the destination (`copyWin_run`) when the
input's `mstore` of the aggregate resolves.  The output's run starts by evaluating the destination
(`copyWin_base`); related states resolve both or neither (`StRel.range_rel`); an input that does not
resolve is `ub`, which excuses the output.  The offsets the window adds do not wrap
(`State.range_no_wrap`, the one place the bound is used).
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

theorem rangeRel_at {ρ : Inj} {d' o : Nat} {r : H.Range} (h : RangeRel ρ (.at d' o) r) :
    ∃ d₀, ρ.map d' = some d₀ ∧ r = .at d₀ o := by
  cases h
  exact ⟨_, ‹_›, rfl⟩

/-- A value operand of the input has a scalar value. -/
theorem valueOp_scalar {f : HFunc} {structs : List (String × List Ty)} {e : HEnv} {dst : Operand}
    (hvd : valueOp f.decls dst = true) (hok : OperandOk f structs e dst) :
    ∃ x, H.evalOp e dst = some x ∧ x.isScalar = true := by
  obtain ⟨x, hx, hty⟩ := hok
  refine ⟨x, hx, ?_⟩
  cases dst with
  | var y =>
    rcases hl : f.decls.lookup y with _ | ty
    · simp [valueOp, hl] at hvd
    · simp only [valueOp, hl, Option.any_some] at hvd
      have hfit := hty y ty rfl (decl_of_lookup hl)
      rw [H.Val.fitsIn_eq_fits_of_value hvd] at hfit
      exact H.Val.isScalar_of_fits hfit
  | imm bb nn =>
    simp only [H.evalOp, Option.some.injEq] at hx
    subst hx
    rfl

/-- The leaf stores into a related destination keep the states related to the input's write. -/
theorem writeLeaves_mapped' {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {d' d : Nat}
    (hm : w.inj.map d' = some d) (o : Nat) {us us₀ : List H.Val}
    (hsc : ∀ x ∈ us, x.isScalar = true) (hv : ValsRel w.inj us us₀) (hne : us ≠ []) :
    StRelW w (writeLeaves st' d' o us) (st.write (.at d o) (H.Val.cellsAll us₀)) := by
  cases us with
  | nil => exact absurd rfl hne
  | cons v' vs' =>
    cases hv with
    | cons hv hvs =>
      exact writeLeaves_mapped hs hm o hsc (ValsRel.cons hv hvs)

section store

variable {snap : Bool}

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps lds : List Nat}

/-- A new id is not read by a renamed operand of the input. -/
theorem Spec.new_ne_renOp (G : Spec structs f f' m geps lds) {x : Nat} (hx : x ∈ geps ++ lds)
    {o : Operand} (ho : ∀ y ∈ o.ids, y ∈ f.ids) : x ∉ (renOp (m.rn) o).ids := by
  cases o with
  | var y =>
    intro hm
    have : x = m.rn y := by simpa [renOp, Operand.ids] using hm
    exact G.new_ne_ren hx (ho y (by simp [Operand.ids])) this.symm
  | imm bb nn => simp [renOp, Operand.ids]

/-- The aggregate `mstore` of the tier: the output runs the window of the leaves at the
    destination. -/
theorem store_step (G : Spec c.structs f f' m geps lds) {C' C : CallRel (HLang c I)} {b k : Nat}
    {blk : HBlock} {dst : Operand} {a : Nat} {T : Ty} {d : AggDef} {ls : List Leaf}
    {srcs : List LeafSrc} {gs lds' : List Nat} {body' body'' : List HStmt}
    (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[], .base (.mstore dst (.var a) T)⟩) (hvT : Ty.value T = false)
    (hlk : (aggDefs f).lookup a = some d) (hdT : d.ty = T) (hvd : valueOp f.decls dst = true)
    (hlay : aggLayout c.structs T = some ls)
    (hsrc : aggSrcs c.structs f.decls (aggDefs f) m snap sizeFuel a T = .ok srcs)
    (hw : copyWin T (renOp (m.rn) dst) (m.rn) ls srcs body' =
      some (gs, lds', body''))
    (hgs : ∀ g ∈ gs, g ∈ geps) (hls : ∀ x ∈ lds', x ∈ lds) {w : InjW} {e' e : HEnv}
    {st' st : H.State} (hinv : Inv c f m w b k e' e st' st) {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[], .base (.mstore dst (.var a) T)⟩ w e st body'' o' := by
  obtain ⟨-, hh, hleaves, hne, hsize, hlk'⟩ := aggLayout_spec hlay
  have hbi := Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hb)
  have hkd : ∀ y ∈ dst.ids, y ∈ f.ids :=
    hbi.ops _ (List.mem_of_getElem? hs) dst (by simp [HInst.ops, Inst.args])
  have hops := stmt_uses G.hP hb hinv.reach hs hinv.pt
  have hokd : OperandOk f c.structs e dst := hops dst (by simp [HInst.args, HInst.skel, Inst.args])
  have hdom : DomAt f.skel f.dom b k a :=
    ops_domAt G.hP hb hinv.reach hs (.var a) (by simp [HInst.args, HInst.skel, Inst.args]) a rfl
  obtain ⟨x, hx, hxs⟩ := valueOp_scalar hvd hokd
  obtain ⟨vs, hea, hfit⟩ := virt_agg (hinv.virt a d hlk hdom)
  rw [hdT] at hfit
  obtain ⟨v, hev, -, hpre, hrel⟩ := aggSrcs_sound G rfl hb hinv sizeFuel a T srcs hsrc hdom
  rw [hea] at hev
  have hv : v = .agg vs := (Option.some.inj hev).symm
  subst hv
  have hn : H.sizeOf c.structs sizeFuel T = some (32 * ls.length) := hsize
  obtain ⟨hmst1, hmst2⟩ := stepInst_mstore_agg c I e st hx hxs hea hvT hh hfit hn
  have hn0 : 32 * ls.length ≠ 0 := by
    have : 0 < ls.length := List.length_pos_of_ne_nil hne
    omega
  have hok := aggSrcs_ok (ids := f.ids) (fun a' T' args' hD' => aggDefs_keys hD') sizeFuel a T
    srcs hsrc
  have hfr : ∀ y ∈ gs ++ lds', y ∉ (renOp (m.rn) dst).ids ∧
      ∀ s ∈ srcs, y ∉ s.ids (m.rn) := fun y hy =>
    ⟨G.new_ne_renOp (Spec.new_of hgs hls hy) hkd, fun s hs' => G.src_fresh hok (Spec.new_of hgs hls hy) hs'⟩
  rcases hrx : st.range x (32 * ls.length) with _ | r
  · exact .inr (.inr (.inl ⟨.ub, .ub (hmst1 hrx), .inl (by exact Or.inl rfl)⟩))
  obtain ⟨x', hx'⟩ : ∃ x', H.evalOp e' (renOp (m.rn) dst) = some x' := by
    cases ls with
    | nil => exact absurd rfl hne
    | cons l ls₁ =>
      exact copyWin_base (c := c) (I := I) (C := C') hw
        (fun s hs' => ⟨(hok s hs').1, hpre s hs'⟩) hfr h
  have hrelx : ValRel w.inj x' x := window_val (keys := dst.ids) (fun y hy => hy)
    (hinv.envOps G fun y hy => ⟨hkd y hy, fun _ => ops_domAt G.hP hb hinv.reach hs dst
      (by simp [HInst.args, HInst.skel, Inst.args]) y (Operand.eq_var_of_mem_ids hy)⟩) hx' hx
  have hor := hinv.stw.base.range_rel hrelx (32 * ls.length)
  rw [hrx] at hor
  obtain ⟨r', hr', hrr⟩ : ∃ r', st'.range x' (32 * ls.length) = some r' ∧ RangeRel w.inj r' r := by
    generalize st'.range x' (32 * ls.length) = q at hor
    cases hor with
    | some hh => exact ⟨_, rfl, hh⟩
  obtain ⟨d', o₁, rfl⟩ := range_is_ptr hn0 hr'
  obtain ⟨blk', hbl', hle', rfl⟩ := range_ptr_inv hn0 hr'
  have hnw : o₁ + 32 * ls.length < 2 ^ 256 := H.State.range_no_wrap hn0 hr'
  obtain ⟨d₀, hm, rfl⟩ := rangeRel_at hrr
  have hst : HStep c I e st ⟨[], .base (.mstore dst (.var a) T)⟩
      (.ok [] (st.write (.at d₀ o₁) (H.Val.agg vs).cells)) := .ok (hmst2 _ hrx)
  have hbd : H.bindVals c.structs e [] [] = some e := S11a.bindVals_nil c.structs e
  have hdisj : ∀ s ∈ srcs, SrcDisj d' e' s := by
    intro s hs'
    cases s with
    | op o => trivial
    | snap l => trivial
    | zeroHead n ty => trivial
    | zeroTail ty => trivial
    | slot sl' sT k' leaf =>
      intro b' hb' hbb
      obtain ⟨y, d₀, hyD, hnm, hyso, hysl⟩ := (hok _ hs').2.2.1 sl' sT k' leaf rfl
      obtain ⟨b₁, -, -, hep₁, -, -, -, -, -, hum₁, -, -⟩ :=
        hinv.slots (sl', sT) (Steps.mem_of_lookup hysl)
      have hep₁' : e'[sl']? = some (.ptr b₁ 0) := hep₁
      rw [hb'] at hep₁'
      have hb1 : b' = b₁ := by simpa using hep₁'
      rw [← hb1, hbb, hm] at hum₁
      cases hum₁
  obtain ⟨us, ea, hfit'', hsrc'', hea', hrest⟩ := copyWin_run (c := c) (I := I) (C := C')
    (T := T) (dst := renOp (m.rn) dst) (ren := m.rn) (d := d')
    (off := o₁) ls srcs 0 body' gs lds' body'' e' st' blk' o' hw hx'
    (fun i l hl => by rw [Nat.zero_add]; exact hlk' i l hl)
    (SrcsPre.of_forall (d := d') (off := o₁) (fun s hs' => ⟨(hok s hs').1, hpre s hs', hdisj s hs'⟩) 0)
    hbl' (by omega) (by omega) hfr
    (fun g hg hm' => G.ld_ne_gep (hls _ hm') (hgs g hg) rfl) h
  have hrelu := hrel us hsrc''
  have hlenus : us.length = ls.length := hfit''.length_eq
  obtain ⟨u₀, us₀, rfl⟩ : ∃ u₀ us₀, us = u₀ :: us₀ := by
    cases us with
    | nil =>
      exfalso
      apply hne
      cases ls with
      | nil => rfl
      | cons x xs => simp at hlenus
    | cons u us₀ => exact ⟨u, us₀, rfl⟩
  have hsc : ∀ y ∈ u₀ :: us₀, y.isScalar = true := forall₂_fits_scalar_leaf hfit''
  simp only [Nat.mul_zero, Nat.add_zero] at hrest
  have hstw := writeLeaves_mapped' hinv.stw hm o₁ hsc hrelu (List.cons_ne_nil _ _)
  rw [← H.Val.cells_eq_cellsAll_leaves (.agg vs)] at hstw
  have hgnot : ∀ y ∈ gs ++ lds', y ∉ f.ids := fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact G.gep_notK (hgs y hy)
    · exact G.ld_notK (hls y hy)
  have hsl' : ∀ p ∈ m.slots, ea[p.1]? = e'[p.1]? := fun p hp =>
    hea' _ (fun hg => G.new_ne_slot (Spec.new_of hgs hls hg)
      (List.mem_map_of_mem (f := (·.1)) hp) rfl)
  refine .inl ⟨[], e, ea, w, _, _, InjW.le_refl w, hst, hbd, ?_, hrest⟩
  refine inv_next0 G hb hs hinv (InjW.le_refl w) hstw
    (envM_frame (X := gs ++ lds')
      (fun g hg k hk => G.new_ne_ren (Spec.new_of hgs hls hg) (mem_keys0.mp hk).1)
      hea' hinv.env)
    (noAgg_frame hgnot hea' hinv.noAgg) (point_succ G.hP hb hs hinv.pt hbd)
    (slots_frame hinv.slots hsl' fun _ _ h₂ => writeLeaves_size_get (b := d') st' o₁ hsc h₂)
    (fun _ _ => rfl) hsl' ?_
    (fun l hl => hea' l (fun hx => G.snap_ne_new (Spec.new_of hgs hls hx) hl rfl)) ?_ ?_ ?_ ?_
  · intro a₂ d₂ sl₂ b₂' hlk₂ hso₂ hdom₂ hep₂
    have hne₂ : b₂' ≠ d' := by
      intro hbb
      obtain ⟨d₃, -, hsT⟩ := G.slotOf_slots (a₂, sl₂) (Steps.mem_of_lookup hso₂)
      obtain ⟨b₃, blk₃, n₃, hep₃, -, -, -, -, -, hum₃, -, -⟩ :=
        hinv.slots (sl₂, d₃.ty) (Steps.mem_of_lookup hsT)
      have hep₃' : e'[sl₂]? = some (.ptr b₃ 0) := hep₃
      have hb₃ : b₂' = b₃ := by
        rw [hep₂] at hep₃'
        simpa using hep₃'
      rw [← hb₃, hbb, hm] at hum₃
      cases hum₃
    exact writeLeaves_blocks_ne st' hne₂ o₁ u₀ us₀ hsc
  · intro a₂ d₂ hlk₂ hdom₂ ha₂
    simp at ha₂
  · intro a₂ d₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
    simp at ha₂
  · intro x l hl hdom hx
    simp at hx
  · intro r T' addr pairs hlk hsn hdom hr
    simp at hr

end store

end Fe.Sonatina.Stage3.Place.MemLeg
