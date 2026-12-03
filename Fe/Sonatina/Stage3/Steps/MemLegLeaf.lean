import Fe.Sonatina.Stage3.Steps.MemLegMake

/-!
# `extract_value` (`s3/memleg2a`)

A scalar result: the output loads the leaf from the slot of the aggregate (`loadStmts_run`); the
slot's cells are those of values related to the leaves of the aggregate (`ContAt`), and leaf
`fieldOffset` of them is the field.  An aggregate result: the output copies its leaves out of the
slot of the aggregate into a slot of its own (`copyWin_run`), the leaves of the field being a run
of the aggregate's.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

theorem Spec.ren_nodup {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) : (m.ren.map (·.2)).Nodup :=
  (List.nodup_append.mp G.new_nodup).2.1

theorem option_mapM_get {α β : Type} (g : α → Option β) :
    ∀ (l : List α) (bs : List β), l.mapM g = some bs →
      bs.length = l.length ∧ ∀ (i : Nat) (a : α), l[i]? = some a → ∃ b, g a = some b ∧ bs[i]? = some b
  | [], bs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | a :: l, bs, h => by
    obtain ⟨b, bs', hb, hr, rfl⟩ := (mapM_cons_some g a l bs).mp h
    obtain ⟨hl, ih⟩ := option_mapM_get g l bs' hr
    refine ⟨by simp [hl], fun i a' ha' => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha'
      subst ha'
      exact ⟨b, hb, rfl⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at ha'
      obtain ⟨b', hb', hbi⟩ := ih i a' ha'
      exact ⟨b', hb', by simpa using hbi⟩

/-- What `extSrcs` finds: leaf `i` of the field is leaf `off + i` of the aggregate, read from the
    slot. -/
theorem extSrcs_get {structs : List (String × List Ty)} {sl : Nat} {T τ : Ty} {j : Nat}
    {ls : List Leaf} {srcs : List LeafSrc} (h : extSrcs structs sl T τ j = .ok (ls, srcs)) :
    ∃ fs lsA off, T.fieldTys structs = some fs ∧ fs[j]? = some τ ∧
      aggLayout structs T = some lsA ∧ aggLayout structs τ = some ls ∧
      fieldOffset structs T j = some off ∧ srcs.length = ls.length ∧
      ∀ i l, ls[i]? = some l → ∃ la, lsA[off + i]? = some la ∧ la = ⟨j :: l.path, l.ty⟩ ∧
        srcs[i]? = some (LeafSrc.slot sl T (off + i) la) := by
  unfold extSrcs at h
  obtain ⟨x₁, hx₁⟩ : ∃ x, T.fieldTys structs = x := ⟨_, rfl⟩
  rw [hx₁] at h
  rcases x₁ with _ | fs
  · simp at h
  simp only at h
  by_cases hfj : fs[j]? ≠ some τ
  · rw [ite_eq_left hfj] at h; cases h
  rw [ite_eq_right hfj] at h
  have hfj' : fs[j]? = some τ := by simpa using hfj
  obtain ⟨y1, hy1⟩ : ∃ y, aggLayout structs T = y := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y, aggLayout structs τ = y := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ y, fieldOffset structs T j = y := ⟨_, rfl⟩
  rw [hy1, hy2, hy3] at h
  rcases y1 with _ | lsA <;> rcases y2 with _ | lsτ <;> rcases y3 with _ | off <;>
    simp only at h <;> try simp at h
  obtain ⟨y4, hy4⟩ : ∃ y, (lsτ.zipIdx).mapM (extLeafSrc sl T lsA off j) = y := ⟨_, rfl⟩
  rw [hy4] at h
  rcases y4 with _ | srcs'
  · simp at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hlen, hget⟩ := option_mapM_get _ _ _ hy4
  refine ⟨fs, lsA, off, hx₁, hfj', hy1, hy2, hy3, by simpa using hlen, fun i l hl => ?_⟩
  have hz : (lsτ.zipIdx)[i]? = some (l, i) := by simp [List.getElem?_zipIdx, hl]
  obtain ⟨s, hs, hsi⟩ := hget i (l, i) hz
  unfold extLeafSrc at hs
  simp only at hs
  obtain ⟨y5, hy5⟩ : ∃ y, lsA[off + i]? = y := ⟨_, rfl⟩
  rw [hy5] at hs
  rcases y5 with _ | la
  · simp at hs
  simp only at hs
  by_cases hla : la = ⟨j :: l.path, l.ty⟩
  · rw [ite_eq_left hla] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    exact ⟨la, hy5, hla, hsi⟩
  · rw [ite_eq_right hla] at hs
    cases hs

theorem fitsIn_isAgg {structs : List (String × List Ty)} {fuel : Nat} {T : Ty} {ls : List Leaf}
    {v : H.Val} (hl : aggLeaves structs fuel T = some ls) (hv : Ty.value T = false)
    (hf : v.fitsIn structs T = true) : ∃ vs, v = .agg vs := by
  obtain ⟨fuel', fs, lss, -, hft, -⟩ := aggLeaves_agg hl hv
  cases v with
  | agg vs => exact ⟨vs, rfl⟩
  | int b x =>
    exfalso
    cases T <;> simp_all [Ty.fieldTys, H.Val.fitsIn]
  | ptr b o =>
    exfalso
    cases T <;> simp_all [Ty.fieldTys, H.Val.fitsIn]
  | cref t g p =>
    exfalso
    cases T <;> simp_all [Ty.fieldTys, H.Val.fitsIn]

section leaf

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps lds : List Nat}

/-- The scalar `extract_value` of the tier: the output loads the leaf from the slot. -/
theorem extract_scalar (G : Spec c.structs f f' m geps lds) {C' C : CallRel (HLang c I)}
    {b k : Nat} {blk : HBlock} {v : Nat} {τ : Ty} {a j : Nat} {d : AggDef} {sl : Nat}
    {ls : List Leaf} {off g l : Nat} {body' rest' : List HStmt}
    (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(v, τ)], .extractConst (.var a) j⟩)
    (hlk : (aggDefs f).lookup a = some d) (hso : m.slotOf.lookup a = some sl)
    (hlay : aggLayout c.structs d.ty = some ls) (hfo : fieldOffset c.structs d.ty j = some off)
    (hfj : (d.ty.fieldTys c.structs).bind (·[j]?) = some τ) (hleaf : ls[off]? = some ⟨[j], τ⟩)
    (hsl : m.slots.lookup sl = some d.ty) (hren : m.ren.lookup v = some l)
    (hbody : body' = loadStmts d.ty sl ⟨[j], τ⟩ g l ++ rest') (hg : g ∈ geps)
    {w : InjW} {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st)
    {o' : BOut H.Val H.State H.Outcome} (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[(v, τ)], .extractConst (.var a) j⟩ w e st rest' o' := by
  have hdom : DomAt f.skel f.dom b k a :=
    ops_domAt G.hP hb hinv.reach hs (.var a) (by simp [HInst.args, HInst.skel, Inst.args]) a rfl
  obtain ⟨vs, hea, hfit⟩ := virt_agg (hinv.virt a d hlk hdom)
  obtain ⟨b₀, us', v₁, hep, hev₁, hrel, hcells⟩ := hinv.cont a d sl hlk hso hdom
  have hv₁ : v₁ = .agg vs := by
    rw [hea] at hev₁
    exact (Option.some.inj hev₁).symm
  subst hv₁
  obtain ⟨tys, hft, htj⟩ : ∃ tys, d.ty.fieldTys c.structs = some tys ∧ tys[j]? = some τ := by
    rcases hx : d.ty.fieldTys c.structs with _ | tys
    · rw [hx] at hfj; simp at hfj
    · rw [hx] at hfj
      exact ⟨tys, rfl, by simpa using hfj⟩
  have hfe : H.Val.fitsEach c.structs vs tys = true := by
    rwa [H.Val.fitsIn_agg_of_fieldTys hft] at hfit
  obtain ⟨vj, hvj, hfitj⟩ := fitsEach_get hfe htj
  obtain ⟨-, -, hleaves, hne, hsize, hlk'⟩ := aggLayout_spec hlay
  obtain ⟨hτ, hgo⟩ := hlk' off _ hleaf
  have hfitsj : vj.fits τ = true := by
    rw [← H.Val.fitsIn_eq_fits_of_value (structs := c.structs) hτ vj]; exact hfitj
  have hl1 : vj.leaves = [vj] := H.Val.leaves_scalar (H.Val.isScalar_of_fits hfitsj)
  have hoff : off = (H.Val.leavesAll (vs.take j)).length := fieldOffset_eq hft hfe hfo
  have hleaf' : (H.Val.leavesAll vs)[off]? = some vj := by
    have := H.Val.leavesAll_getElem? hvj (i := 0) (by rw [hl1]; simp)
    rw [hl1] at this
    rw [hoff]
    simpa using this
  have hrr := ValsRel.getElem?_rel hrel off
  rw [H.Val.leaves_agg, hleaf'] at hrr
  obtain ⟨u', hu', hr'⟩ : ∃ u', us'[off]? = some u' ∧ ValRel w.inj u' vj := by
    generalize us'[off]? = x at hrr
    cases hrr with
    | some hr => exact ⟨_, rfl, hr⟩
  have hoffl : off < us'.length := (List.getElem?_eq_some_iff.mp hu').1
  have hlen : us'.length = ls.length := slotUs_length rfl hlay hfit hrel
  have hfits' : u'.fits τ = true := by rw [ValRel.fits_eq hr' τ]; exact hfitsj
  obtain ⟨b₁, blk₁, n, hep₁, hbl, hn, hsz, hbs, hlt, hum, hpr, hdist⟩ :=
    hinv.slots (sl, d.ty) (Steps.mem_of_lookup hsl)
  have hep₁' : e'[sl]? = some (.ptr b₁ 0) := hep₁
  have hbb : b₀ = b₁ := by
    rw [hep] at hep₁'
    simpa using hep₁'
  have hn' : n = 32 * ls.length := by
    have h1 : H.sizeOf c.structs sizeFuel d.ty = some n := hn
    rw [hsize] at h1
    exact (Option.some.inj h1).symm
  have hoffls : off < ls.length := (List.getElem?_eq_some_iff.mp hleaf).1
  have hcl : st'.cellsAt b₁ (32 * off) 32 = u'.cells := by
    rw [← hbb, hcells off hoffl]
    have := (List.getElem?_eq_some_iff.mp hu').2
    rw [this]
  rw [hbody] at h
  have hrest := loadStmts_run (c := c) (I := I) (C := C') (T := d.ty) (sl := sl) (g := g)
    (ld := l) (b' := b₁) (k := off) (leaf := ⟨[j], τ⟩) (u := u') (bs := blk₁) (rest := rest')
    (o' := o') hep₁' hgo (by omega) hbl (by omega) hcl hfits' hτ h
  have hst : HStep c I e st ⟨[(v, τ)], .extractConst (.var a) j⟩ (.ok [vj] st) :=
    .ok (stepInst_extractConst c I e st hea hvj)
  have hbd : H.bindVals c.structs e [(v, τ)] [vj] = some (e.insert v vj) := bindVals_one hfitj
  have hlmem : l ∈ m.ren.map (·.2) :=
    List.mem_map_of_mem (f := (·.2)) (Steps.mem_of_lookup hren)
  have hvD : v ∉ (aggDefs f).map (·.1) := fun hv =>
    (List.nodup_append.mp G.D_nodup).2.2 v hv v
      (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hren)) rfl
  have hX : ∀ x ∈ [g, l], x ∉ f.ids := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact G.gep_notK hg
    · rw [List.mem_singleton.mp hx]
      exact G.load_notK hlmem
  have hea' : ∀ x, x ∉ [g, l] →
      ((e'.insert g (.ptr b₁ (32 * off))).insert l u')[x]? = e'[x]? := by
    intro x hx
    have h1 : l ≠ x := fun h => hx (by simp [h])
    have h2 : g ≠ x := fun h => hx (by simp [h])
    rw [insert_get_ne' h1, insert_get_ne' h2]
  have hsl' : ∀ p ∈ m.slots,
      ((e'.insert g (.ptr b₁ (32 * off))).insert l u')[p.1]? = e'[p.1]? := by
    intro p hp
    refine hea' _ (fun hx => ?_)
    have hpm : p.1 ∈ m.slots.map (·.1) := List.mem_map_of_mem (f := (·.1)) hp
    rcases List.mem_cons.mp hx with hx | hx
    · exact G.gep_ne_slot hg (hx ▸ hpm) rfl
    · exact G.slot_ne_load (List.mem_singleton.mp hx ▸ hpm) hlmem rfl
  have hvviews : m.views.lookup v = none :=
    S11a.lookup_eq_none (fun p hp hpv =>
      (List.nodup_append.mp G.views_nodup).2.2 v
        (List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hren)))
        p.1 (List.mem_map_of_mem (f := (·.1)) hp) hpv.symm)
  have henv : EnvM (keys0 f m) (m.rn) w.inj
      ((e'.insert g (.ptr b₁ (32 * off))).insert l u') (e.insert v vj) := by
    intro k' hk' x hx
    have hk'f : k' ∈ f.ids := (mem_keys0.mp hk').1
    by_cases hkv : k' = v
    · rw [hkv, m.rn_ren hren, insert_get, ite_eq_left rfl] at hx
      refine ⟨vj, by rw [hkv, insert_get, ite_eq_left rfl], ?_⟩
      rw [← Option.some.inj hx]
      exact hr'
    · have hkl : m.rn k' ≠ l := by
        intro hh
        rcases hlk' : m.ren.lookup k' with _ | l₂
        · rcases hwk : m.views.lookup k' with _ | t
          · rw [m.rn_none hlk' hwk] at hh
            exact G.load_notK hlmem (by rw [← hh]; exact hk'f)
          · rw [m.rn_views hlk' hwk] at hh
            exact G.snap_disj (List.mem_append_right _ hlmem)
              (G.views_snap (k', t) (Steps.mem_of_lookup hwk)) hh.symm
        · rw [m.rn_ren hlk'] at hh
          rw [hh] at hlk'
          exact hkv (lookup_inj G.ren_nodup hlk' hren)
      rw [hea' _ (fun hx' => by
        rcases List.mem_cons.mp hx' with hx' | hx'
        · exact G.ren_ne_gep hk'f hg hx'
        · exact hkl (List.mem_singleton.mp hx'))] at hx
      obtain ⟨v₂, hv₂, hrr⟩ := hinv.env k' hk' x hx
      refine ⟨v₂, ?_, hrr⟩
      rw [insert_get_ne' (Ne.symm hkv)]
      exact hv₂
  have hinv₁ : Inv c f m w b (k + 1) ((e'.insert g (.ptr b₁ (32 * off))).insert l u')
      (e.insert v vj) st' st := by
    refine inv_next0 G hb hs hinv (InjW.le_refl w) hinv.stw henv
      (noAgg_frame hX hea' hinv.noAgg) (point_succ G.hP hb hs hinv.pt hbd)
      (slots_frame hinv.slots hsl' fun _ blk₂ h₂ => ⟨blk₂, h₂, rfl, rfl⟩) ?_ hsl'
      (fun _ _ _ _ _ _ _ _ => rfl) (fun l' hl' => hea' l' (fun hx' => by
        rcases List.mem_cons.mp hx' with hx' | hx'
        · exact G.snap_ne_new (List.mem_append_left _ hg) hl' hx'.symm
        · exact G.snap_disj (List.mem_append_right _ hlmem) hl'
            (List.mem_singleton.mp hx' ▸ rfl))) ?_ ?_ ?_ ?_
    · intro x hx
      have hvx : v ≠ x := fun h => hx (by simp [h])
      rw [insert_get_ne' hvx]
    · intro a₂ d₂ hlk₂ hdom₂ ha₂
      have haa : a₂ = v := by simpa using ha₂
      exact absurd (haa ▸ List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk₂)) hvD
    · intro a₂ d₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
      have haa : a₂ = v := by simpa using ha₂
      exact absurd (haa ▸ List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk₂)) hvD
    · intro x l' hl' hdom' hx
      have hxv : x = v := by simpa using hx
      rw [hxv, hvviews] at hl'
      cases hl'
    · intro r T' addr pairs hlk₂ hsn hdom' hr
      have hrv : r = v := by simpa using hr
      exact absurd (hrv ▸ List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk₂)) hvD
  exact .inl ⟨[vj], e.insert v vj, _, w, st', st, InjW.le_refl w, hst, hbd, hinv₁, hrest⟩

/-- The aggregate `extract_value` of the tier: the output copies the leaves of the field out of the
    slot of the aggregate into a slot of its own. -/
theorem extract_agg (G : Spec c.structs f f' m geps lds) {C' C : CallRel (HLang c I)} {b k : Nat}
    {blk : HBlock} {v : Nat} {τ : Ty} {a j : Nat} {d : AggDef} {sl dsl : Nat} {ls : List Leaf}
    {srcs : List LeafSrc} {gs lds' : List Nat} {body' body'' : List HStmt}
    (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(v, τ)], .extractConst (.var a) j⟩) (hvτ : Ty.value τ = false)
    (hlk : (aggDefs f).lookup a = some d) (hso : m.slotOf.lookup a = some sl)
    (hlkv : (aggDefs f).lookup v = some (.ext τ a j)) (hsov : m.slotOf.lookup v = some dsl)
    (hsl : m.slots.lookup sl = some d.ty) (hsl' : m.slots.lookup dsl = some τ)
    (hext : extSrcs c.structs sl d.ty τ j = .ok (ls, srcs))
    (hw : copyWin τ (.var dsl) (m.rn) ls srcs body' = some (gs, lds', body''))
    (hgs : ∀ g ∈ gs, g ∈ geps) (hls : ∀ x ∈ lds', x ∈ lds) {w : InjW} {e' e : HEnv}
    {st' st : H.State} (hinv : Inv c f m w b k e' e st' st) {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[(v, τ)], .extractConst (.var a) j⟩ w e st body'' o' := by
  obtain ⟨fs, lsA, off, hft, hfj, hlayA, hlayτ, hfo, hlen, hget⟩ := extSrcs_get hext
  have hdom : DomAt f.skel f.dom b k a :=
    ops_domAt G.hP hb hinv.reach hs (.var a) (by simp [HInst.args, HInst.skel, Inst.args]) a rfl
  obtain ⟨vs, hea, hfit⟩ := virt_agg (hinv.virt a d hlk hdom)
  obtain ⟨b₀, us', v₁, hep, hev₁, hrel, hcells⟩ := hinv.cont a d sl hlk hso hdom
  have hv₁ : v₁ = .agg vs := by
    rw [hea] at hev₁
    exact (Option.some.inj hev₁).symm
  subst hv₁
  have hfe : H.Val.fitsEach c.structs vs fs = true := by
    rwa [H.Val.fitsIn_agg_of_fieldTys hft] at hfit
  obtain ⟨vj, hvj, hfitj⟩ := fitsEach_get hfe hfj
  obtain ⟨-, -, hleavesτ, hneτ, hsizeτ, hlkτ⟩ := aggLayout_spec hlayτ
  obtain ⟨vsj, rfl⟩ := fitsIn_isAgg hleavesτ hvτ hfitj
  have hoff : off = (H.Val.leavesAll (vs.take j)).length := fieldOffset_eq hft hfe hfo
  have hvjlen : (H.Val.agg vsj).leaves.length = ls.length :=
    fitsIn_leaves_length hfitj hleavesτ
  have hlr : ∀ i, i < ls.length →
      (H.Val.leavesAll vs)[off + i]? = (H.Val.agg vsj).leaves[i]? := fun i hi => by
    rw [hoff]
    exact H.Val.leavesAll_getElem? hvj (by omega)
  obtain ⟨bd, blkd, nd, hepd, hbld, hnd, hszd, hbsd, hltd, humd, hprd, hdistd⟩ :=
    hinv.slots (dsl, τ) (Steps.mem_of_lookup hsl')
  have hnd' : nd = 32 * ls.length := by
    have h1 : H.sizeOf c.structs sizeFuel τ = some nd := hnd
    rw [hsizeτ] at h1
    exact (Option.some.inj h1).symm
  obtain ⟨hbd₀, hbkd⟩ := Array.getElem?_eq_some_iff.mp hbld
  have hdslid : dsl ∈ m.slots.map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hsl')
  have hslid : sl ∈ m.slots.map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hsl)
  have hb0ne : b₀ ≠ bd := by
    intro hbb
    have hsd : sl = dsl :=
      hdistd (sl, d.ty) (Steps.mem_of_lookup hsl) (by show e'[sl]? = _; rw [hep, hbb])
    rw [hsd] at hso
    have hav := lookup_inj G.slotOf_nodup hso hsov
    exact domAt_not_dst G.hP hb hs (hav ▸ hdom) (by simp)
  have hsrcs : ∀ s ∈ srcs, ∃ i la, ls[i]? ≠ none ∧ lsA[off + i]? = some la ∧
      s = .slot sl d.ty (off + i) la := by
    intro s hs'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs'
    have hil : i < srcs.length := (List.getElem?_eq_some_iff.mp hi).1
    have hil' : i < ls.length := by omega
    obtain ⟨l, hl⟩ : ∃ l, ls[i]? = some l := ⟨ls[i], List.getElem?_eq_getElem hil'⟩
    obtain ⟨la, hla, -, hsi⟩ := hget i l hl
    have : s = .slot sl d.ty (off + i) la := Option.some.inj (hi.symm.trans hsi)
    exact ⟨i, la, by rw [hl]; simp, hla, this⟩
  have hsrc : ∀ s ∈ srcs, s.Ok c.structs ∧ SrcPre (m.rn) e' st' s ∧ SrcDisj bd e' s := by
    intro s hs'
    obtain ⟨i, la, -, hla, rfl⟩ := hsrcs s hs'
    refine ⟨⟨lsA, hlayA, hla⟩, ?_, ?_⟩
    · obtain ⟨u, -, hsa⟩ := slotSrc_at rfl hinv.slots hsl hlayA hfit hep hrel hcells hla
      exact ⟨u, hsa⟩
    · intro b' hb' hbb
      rw [hep] at hb'
      have : b₀ = b' := by simpa using hb'
      exact hb0ne (this.trans hbb)
  have hdis : ∀ g ∈ gs, g ∉ lds' := fun g hg hm => G.ld_ne_gep (hls _ hm) (hgs g hg) rfl
  have hfr : ∀ x ∈ gs ++ lds', x ∉ (Operand.var dsl).ids ∧
      ∀ s ∈ srcs, x ∉ s.ids (m.rn) := by
    intro x hx
    have hxn := Spec.new_of hgs hls hx
    refine ⟨fun hm => ?_, fun s hs' hm => ?_⟩
    · have : x = dsl := by simpa [Operand.ids] using hm
      exact G.new_ne_slot hxn hdslid this
    · obtain ⟨i, la, -, -, rfl⟩ := hsrcs s hs'
      have : x = sl := by simpa [LeafSrc.ids] using hm
      exact G.new_ne_slot hxn hslid this
  obtain ⟨us, ea, hfit'', hsrc'', hea', hrest⟩ := copyWin_run (c := c) (I := I) (C := C')
    (T := τ) (dst := .var dsl) (ren := m.rn) (d := bd) (off := 0) ls srcs 0 body' gs
    lds' body'' e' st' blkd o' hw (by simpa [H.evalOp] using hepd)
    (fun i l hl => by rw [Nat.zero_add]; exact hlkτ i l hl)
    (SrcsPre.of_forall (d := bd) (off := 0) hsrc 0) hbld (by omega) (by omega) hfr
    hdis h
  have hlenus : us.length = ls.length := hfit''.length_eq
  have hrelv : ValsRel w.inj us (H.Val.agg vsj).leaves := by
    refine valsRel_of_get (by rw [hlenus, hvjlen]) (fun i u uv hu huv => ?_)
    have hil : i < ls.length := by
      have := (List.getElem?_eq_some_iff.mp hu).1
      omega
    obtain ⟨l, hl⟩ : ∃ l, ls[i]? = some l := ⟨ls[i], List.getElem?_eq_getElem hil⟩
    obtain ⟨la, hla, -, hsi⟩ := hget i l hl
    have hsa := forall₂_getElem? hsrc'' hsi hu
    obtain ⟨ua, hua, hsa'⟩ := slotSrc_at rfl hinv.slots hsl hlayA hfit hep hrel hcells hla
    have hueq : u = ua := SrcAt.unique hsa hsa'
    have hrr := ValsRel.getElem?_rel hrel (off + i)
    rw [hua, H.Val.leaves_agg, hlr i hil, huv] at hrr
    cases hrr with
    | some hr => rw [hueq]; exact hr
  obtain ⟨v₀, vs₀, rfl⟩ : ∃ v₀ vs₀, us = v₀ :: vs₀ := by
    cases us with
    | nil =>
      exfalso
      apply hneτ
      cases ls with
      | nil => rfl
      | cons x xs => simp at hlenus
    | cons x xs => exact ⟨x, xs, rfl⟩
  simp only [Nat.mul_zero, Nat.zero_add] at hrest
  have hsc : ∀ x ∈ v₀ :: vs₀, x.isScalar = true := forall₂_fits_scalar_leaf hfit''
  have hstw : StRelW w (writeLeaves st' bd 0 (v₀ :: vs₀)) st :=
    writeLeaves_private hinv.stw humd hprd 0 v₀ vs₀ hsc
  have hgnot : ∀ x ∈ gs ++ lds', x ∉ f.ids := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact G.gep_notK (hgs x hx)
    · exact G.ld_notK (hls x hx)
  have hvD : v ∈ (aggDefs f).map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlkv)
  have hsl₂ : ∀ p ∈ m.slots, ea[p.1]? = e'[p.1]? := fun p hp =>
    hea' _ (fun hx => G.new_ne_slot (Spec.new_of hgs hls hx)
      (List.mem_map_of_mem (f := (·.1)) hp) rfl)
  have hblk : ∀ (b₂ : Nat) (blk₂ : H.MemBlock), st'.blocks[b₂]? = some blk₂ →
      ∃ blk₃ : H.MemBlock, (writeLeaves st' bd 0 (v₀ :: vs₀)).blocks[b₂]? = some blk₃ ∧
        blk₃.size = blk₂.size ∧ blk₃.bytes.size = blk₂.bytes.size :=
    fun _ _ h₂ => writeLeaves_size_get (b := bd) st' 0 hsc h₂
  have hst : HStep c I e st ⟨[(v, τ)], .extractConst (.var a) j⟩ (.ok [.agg vsj] st) :=
    .ok (stepInst_extractConst c I e st hea hvj)
  have hbd : H.bindVals c.structs e [(v, τ)] [.agg vsj] = some (e.insert v (.agg vsj)) :=
    bindVals_one hfitj
  have hinv₁ : Inv c f m w b (k + 1) ea (e.insert v (.agg vsj))
      (writeLeaves st' bd 0 (v₀ :: vs₀)) st := by
    refine inv_next0 G hb hs hinv (InjW.le_refl w) hstw ?_
      (noAgg_frame hgnot hea' hinv.noAgg) (point_succ G.hP hb hs hinv.pt hbd)
      (slots_frame hinv.slots hsl₂ hblk) ?_ hsl₂ ?_
      (fun l hl => hea' l (fun hx => G.snap_ne_new (Spec.new_of hgs hls hx) hl rfl)) ?_ ?_ ?_ ?_
    · refine envM_insert_in (envM_frame (X := gs ++ lds')
        (fun g hg k hk => G.new_ne_ren (Spec.new_of hgs hls hg) (mem_keys0.mp hk).1) hea'
        hinv.env) ?_
      rw [G.rn_agg hvD, hea' v (fun hg => hgnot v hg (aggDefs_ids hvD))]
      exact hinv.noAgg v hvD
    · intro x hx
      have hvx : v ≠ x := fun h => hx (by simp [h])
      rw [insert_get_ne' hvx]
    · intro a₂ d₂ sl₂ b₂' hlk₂ hso₂ hdom₂ hep₂
      have hne₂ : b₂' ≠ bd := by
        intro hbb
        obtain ⟨d₃, -, hsT⟩ := G.slotOf_slots (a₂, sl₂) (Steps.mem_of_lookup hso₂)
        have hsl₃ : sl₂ = dsl :=
          hdistd (sl₂, d₃.ty) (Steps.mem_of_lookup hsT) (by show e'[sl₂]? = _; rw [hep₂, hbb])
        rw [hsl₃] at hso₂
        have haa := lookup_inj G.slotOf_nodup hso₂ hsov
        exact domAt_not_dst G.hP hb hs (haa ▸ hdom₂) (by simp)
      exact writeLeaves_blocks_ne st' hne₂ 0 v₀ vs₀ hsc
    · intro a₂ d₂ hlk₂ hdom₂ ha₂
      have haa : a₂ = v := by simpa using ha₂
      rw [haa, hlkv] at hlk₂
      cases hlk₂
      rw [haa]
      have hav : v ≠ a := fun h => domAt_not_dst G.hP hb hs hdom (by simp [h])
      exact ⟨vsj, b, k, vs, by simp, hfitj, stmtAt_of_hblock hb hs (by simp), hdom,
        by rw [insert_get_ne' hav]; exact hea, hvj⟩
    · intro a₂ d₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
      have haa : a₂ = v := by simpa using ha₂
      rw [haa, hsov] at hso₂
      have hsl₄ : dsl = sl₂ := Option.some.inj hso₂
      rw [haa, ← hsl₄]
      refine ⟨bd, v₀ :: vs₀, .agg vsj, ?_, by simp, hrelv, ?_⟩
      · rw [hea' dsl (fun hg => G.new_ne_slot (Spec.new_of hgs hls hg) hdslid rfl)]
        exact hepd
      · intro j' hj
        have hsz₂ : 0 + 32 * (v₀ :: vs₀).length ≤ st'.blocks[bd].bytes.size := by
          rw [hbkd, hbsd, hlenus, hnd']
          omega
        have := cellsAt_writeLeaves st' hbd₀ v₀ vs₀ hsc hsz₂ hj
        rwa [Nat.zero_add] at this
    · intro x l' hl' hdom' hx
      have hxv : x = v := by simpa using hx
      rw [hxv, G.views_agg hvD] at hl'
      cases hl'
    · intro r T' addr pairs hlk₂ hsn hdom' hr
      have hrv : r = v := by simpa using hr
      rw [hrv, hlkv] at hlk₂
      cases hlk₂
  exact .inl ⟨[.agg vsj], e.insert v (.agg vsj), ea, w, writeLeaves st' bd 0 (v₀ :: vs₀), st,
    InjW.le_refl w, hst, hbd, hinv₁, hrest⟩

end leaf

end Fe.Sonatina.Stage3.Place.MemLeg
