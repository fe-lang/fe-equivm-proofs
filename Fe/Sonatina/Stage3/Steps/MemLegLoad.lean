import Fe.Sonatina.Stage3.Steps.MemLegFill

/-!
# Aggregate `mload` and the views of it (`s3/memleg2b`)

An aggregate `mload` is, in the output, a `gep` and a scalar `mload` for each demanded leaf, in
increasing leaf order (`loadWin_run`).  Its result has no slot: the input reads the whole aggregate,
which excuses the output (a leaf the input cannot load is `ub` there, and the output loads fewer).
A scalar `extract_value` of it (or of a view of it) emits nothing: the id is renamed to the load of
its leaf, which the output bound at the `mload`.  An aggregate `extract_value` of it emits nothing.
`view_root_dom`: a view in scope has the load it reads in scope, so a later `mload` of the same
statement (which rebinds the loads) is not in scope of a view, and the loads' ids are fresh.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-- Witness-parameterized `hblock?_of_mem` using an explicit validated dominator tree `T`. -/
theorem hblock?_of_memW {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    {blk : HBlock} (hblk : blk ∈ f.blocks) :
    f.block? blk.id = some blk := by
  have hn : (f.blocks.map (·.id)).Nodup := by
    have := hPreWith_ids hP
    simpa [skel_blocks, List.map_map, Function.comp_def, H.HBlock.skel] using this
  exact find?_of_nodup_mem (fun b : HBlock => b.id) hn hblk

theorem hblock?_of_mem {f : HFunc} (hP : hPre f = true) {blk : HBlock} (hblk : blk ∈ f.blocks) :
    f.block? blk.id = some blk :=
  hblock?_of_memW hP hblk

theorem projView_lookup {structs : List (String × List Ty)} {D : List (Nat × AggDef)}
    {fuel a r fl cnt : Nat} (h : projView structs D fuel a = some (r, fl, cnt)) :
    ∃ d, D.lookup a = some d := by
  cases fuel with
  | zero => simp [projView] at h
  | succ fuel =>
    simp only [projView] at h
    rcases hd : D.lookup a with _ | d
    · rw [hd] at h; simp at h
    · exact ⟨d, rfl⟩

section view

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps lds : List Nat}

/-- A view in scope has the load it reads in scope. -/
theorem view_root_dom (G : Spec c.structs f f' m geps lds) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w b k e' e st' st) {x l : Nat} (hl : m.views.lookup x = some l)
    (hdom : DomAt f.skel f.dom b k x) :
    ∃ rt T addr pairs idx, (aggDefs f).lookup rt = some (.load T addr) ∧
      DomAt f.skel f.dom b k rt ∧ m.snaps.lookup rt = some pairs ∧ (idx, l) ∈ pairs := by
  obtain ⟨blk₁, hblk₁, s, hs, τ, a, j, rt, fl, cnt, pairs, idx, hcl, hτ, hproj, hsn, hmem⟩ :=
    G.views_spec (x, l) (Steps.mem_of_lookup hl)
  obtain rfl := classify_extract hcl
  obtain ⟨kx, hkx⟩ := List.mem_iff_getElem?.mp hs
  have hb₁ := hblock?_of_mem G.hP hblk₁
  have hSx : StmtAt f.skel blk₁.id kx x := stmtAt_of_hblock hb₁ hkx (by simp)
  have hreach₁ : (f.dom.reach.find? blk₁.id).isSome = true := by
    rcases (domAt_stmt (uniqueDefs_of G.hP) hSx).mp hdom with ⟨hbb, -⟩ | ⟨-, hanc⟩
    · rw [hbb]; exact hinv.reach
    · exact hinv.anc _ hanc
  have hda₀ : DomAt f.skel f.dom blk₁.id kx a :=
    ops_domAt G.hP hb₁ hreach₁ hkx (.var a) (by simp [HInst.args, HInst.skel, Inst.args]) a rfl
  obtain ⟨d, hlkd⟩ := projView_lookup hproj
  obtain ⟨ba, ka, hSa⟩ := aggDefs_stmtAt G.hP hlkd (projView_not_phi hproj hlkd)
  have hda : DomAt f.skel f.dom b k a := domAt_trans G.hP hinv.reach hb hSx hSa hda₀ hdom
  obtain ⟨T, addr, -, -, hlr, hdr, -⟩ := view_facts G rfl hb hinv sizeFuel a rt fl cnt hproj hda
  exact ⟨rt, T, addr, pairs, idx, hlr, hdr, hsn, hmem⟩

/-- A view is not an aggregate of the table. -/
theorem Spec.views_not_agg (G : Spec structs f f' m geps lds) {x l : Nat}
    (hl : m.views.lookup x = some l) : (aggDefs f).lookup x = none := by
  rcases hx : (aggDefs f).lookup x with _ | d
  · rfl
  · have := G.views_agg (a := x) (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hx))
    rw [this] at hl
    cases hl

theorem Spec.snapIds_nodup (G : Spec structs f f' m geps lds) : m.snapIds.Nodup :=
  (List.nodup_append.mp G.snap_new_nodup).2.1

/-- The loads of one `mload` are distinct. -/
theorem Spec.pairs_nodup (G : Spec structs f f' m geps lds) {r : Nat} {pairs : List (Nat × Nat)}
    (hsn : m.snaps.lookup r = some pairs) : (pairs.map (·.2)).Nodup := by
  have := G.snapIds_nodup
  unfold LegMap.snapIds at this
  exact (List.nodup_flatMap.mp this).1 (r, pairs) (Steps.mem_of_lookup hsn)

/-- A load is the load of one leaf of one `mload`. -/
theorem Spec.snaps_disj (G : Spec structs f f' m geps lds) {r r' : Nat}
    {pairs pairs' : List (Nat × Nat)} (hsn : m.snaps.lookup r = some pairs)
    (hsn' : m.snaps.lookup r' = some pairs') {i i' l : Nat} (hi : (i, l) ∈ pairs)
    (hi' : (i', l) ∈ pairs') : r = r' := by
  by_contra hne
  have hnd := G.snapIds_nodup
  unfold LegMap.snapIds at hnd
  have hp := (List.nodup_flatMap.mp hnd).2
  have hm1 : (r, pairs) ∈ m.snaps := Steps.mem_of_lookup hsn
  have hm2 : (r', pairs') ∈ m.snaps := Steps.mem_of_lookup hsn'
  have hne' : (r, pairs) ≠ (r', pairs') := fun h => hne (Prod.mk.inj h).1
  have : Std.Symm (Function.onFun List.Disjoint
      fun p : Nat × List (Nat × Nat) => List.map (fun x => x.2) p.2) :=
    ⟨fun a b h => List.Disjoint.symm h⟩
  have hdis := hp.forall hm1 hm2 hne'
  exact hdis (List.mem_map.mpr ⟨(i, l), hi, rfl⟩) (List.mem_map.mpr ⟨(i', l), hi', rfl⟩)

theorem Spec.rn_keys0_ne_snap (G : Spec structs f f' m geps lds) {k l : Nat}
    (hk : k ∈ keys0 f m) (hl : l ∈ m.snapIds) : m.rn k ≠ l := by
  obtain ⟨hkf, hkv⟩ := mem_keys0.mp hk
  rcases hrk : m.ren.lookup k with _ | l₂
  · have hvk : m.views.lookup k = none :=
      S11a.lookup_eq_none (fun p hp hpk => hkv (hpk ▸ List.mem_map_of_mem (f := (·.1)) hp))
    rw [m.rn_none hrk hvk]
    exact fun h => G.snapK l hl (h ▸ hkf)
  · rw [m.rn_ren hrk]
    exact fun h => G.snap_disj (List.mem_append_right _ (S11a.digest_mem hrk)) hl h

theorem LegMap.snap_mem' {m : LegMap} {r j l : Nat} {ps : List (Nat × Nat)}
    (hps : m.snaps.lookup r = some ps) (hl : (j, l) ∈ ps) : l ∈ m.snapIds :=
  List.mem_flatMap.mpr ⟨(r, ps), Steps.mem_of_lookup hps,
    List.mem_map.mpr ⟨(j, l), hl, rfl⟩⟩

theorem snapsOk_lt {n : Nat} : ∀ {lo : Nat} {pairs : List (Nat × Nat)},
    snapsOk n lo pairs = true → ∀ p ∈ pairs, p.1 < n
  | lo, [], _, p, hp => by simp at hp
  | lo, (i, l) :: ps, h, p, hp => by
    simp only [snapsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1.2
    · exact snapsOk_lt h.2 p hp

theorem load_rel_some {ρ : Inj} {st' st : H.State} (hs : StRel ρ st' st) {d' b₀ o : Nat} {ty : Ty}
    {uv : H.Val} (hm : ρ.map d' = some b₀) (h : st.load b₀ o ty = some uv) :
    ∃ u, st'.load d' o ty = some u ∧ ValRel ρ u uv := by
  have := hs.load_rel hm o ty
  rw [h] at this
  generalize st'.load d' o ty = q at this
  cases this with
  | some hr => exact ⟨_, rfl, hr⟩

/-- An aggregate `mload` of an aggregate type. -/
theorem stepInst_mload_agg (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State)
    {addr : Operand} {T : Ty} {x : H.Val} {n : Nat} (hx : H.evalOp e addr = some x)
    (hxs : x.isScalar = true) (hv : Ty.value T = false) (hh : Ty.hType c.structs sizeFuel T = true)
    (hn : sizeOf c.structs sizeFuel T = some n) :
    (st.range x n = none → H.stepInst c I e st (.base (.mload addr T)) = .ub) ∧
    (∀ b o, st.range x n = some (.at b o) → st.loadTy c.structs b sizeFuel o T = none →
      H.stepInst c I e st (.base (.mload addr T)) = .ub) ∧
    (∀ b o v n', st.range x n = some (.at b o) → st.loadTy c.structs b sizeFuel o T = some (v, n') →
      H.stepInst c I e st (.base (.mload addr T)) = .ok [v] st) := by
  refine ⟨fun hr => ?_, fun b o hr hl => ?_, fun b o v n' hr hl => ?_⟩
  · simp [H.stepInst, hx, hxs, hv, hh, hn, hr]
  · simp [H.stepInst, hx, hxs, hv, hh, hn, hr, hl]
  · simp [H.stepInst, hx, hxs, hv, hh, hn, hr, hl]

/-- A run of a window of loads starts by evaluating the base. -/
theorem loadWin_base {C : CallRel (HLang c I)} {T : Ty} {base : Operand} {ls : List Leaf}
    {i l : Nat} {ps : List (Nat × Nat)} {body : List HStmt} {gs ids : List Nat}
    {rest : List HStmt} {e : HEnv} {st : H.State} {o' : BOut H.Val H.State H.Outcome}
    (hw : loadWin T base ls ((i, l) :: ps) body = some (gs, ids, rest))
    (h : ExecBodyO (HLang c I) C e body st o') : ∃ x, H.evalOp e base = some x := by
  obtain ⟨leaf, g, gs', ids', body₂, hleaf, hbody, -, -, -⟩ := loadWin_cons_inv hw
  rw [hbody] at h
  have hlist : loadAt T base leaf g l ++ body₂ =
      ⟨[(g, .ptr leaf.ty)], .gep (.ptr T) base leaf.idxs⟩ ::
        ⟨[(l, leaf.ty)], .base (.mload (.var g) leaf.ty)⟩ :: body₂ := by simp [loadAt]
  rw [hlist] at h
  exact exec_gep_base h

/-- The loads of an aggregate `mload` of the tier: the output loads each demanded leaf, in a run
    that does not halt (the input's step is `ub` otherwise). -/
theorem load_prefix (G : Spec c.structs f f' m geps lds) {C' : CallRel (HLang c I)} {b k : Nat}
    {blk : HBlock} {r : Nat} {T : Ty} {addr : Operand} {ls : List Leaf}
    {pairs : List (Nat × Nat)} {gs ids : List Nat} {body' body'' : List HStmt}
    (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(r, T)], .base (.mload addr T)⟩) (hvT : Ty.value T = false)
    (hlk : (aggDefs f).lookup r = some (.load T addr)) (hvd : valueOp f.decls addr = true)
    (hlay : aggLayout c.structs T = some ls)
    (hsn : m.snaps.lookup r = some pairs) (hok : snapsOk ls.length 0 pairs = true)
    (hw : loadWin T (renOp m.rn addr) ls pairs body' = some (gs, ids, body''))
    (hgs : ∀ g ∈ gs, g ∈ geps) {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w b k e' e st' st) {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    (∃ x, HStep c I e st ⟨[(r, T)], .base (.mload addr T)⟩ (.halt x) ∧
        ((HLang c I).Excuse x ∨ o' = .halt x)) ∨
      ∃ (vs : List H.Val) (ea : HEnv), (H.Val.agg vs).fitsIn c.structs T = true ∧
        HStep c I e st ⟨[(r, T)], .base (.mload addr T)⟩ (.ok [.agg vs] st) ∧
        H.bindVals c.structs e [(r, T)] [.agg vs] = some (e.insert r (.agg vs)) ∧
        (∀ y, y ∉ gs ++ ids → ea[y]? = e'[y]?) ∧
        (∀ p ∈ pairs, ∃ u uv : H.Val, ea[p.2]? = some u ∧ (H.Val.agg vs).leaves[p.1]? = some uv ∧
          ValRel w.inj u uv) ∧ ExecBodyO (HLang c I) C' ea body'' st' o' := by
  obtain ⟨-, hh, hleaves, hne, hsize, hlk'⟩ := aggLayout_spec hlay
  have hbi := Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hb)
  have hkd : ∀ y ∈ addr.ids, y ∈ f.ids :=
    hbi.ops _ (List.mem_of_getElem? hs) addr (by simp [HInst.ops, Inst.args])
  have hops := stmt_uses G.hP hb hinv.reach hs hinv.pt
  have hokd : OperandOk f c.structs e addr := hops addr (by simp [HInst.args, HInst.skel, Inst.args])
  obtain ⟨x, hx, hxs⟩ := valueOp_scalar hvd hokd
  have hn : H.sizeOf c.structs sizeFuel T = some (32 * ls.length) := hsize
  have hn0 : 32 * ls.length ≠ 0 := by
    have : 0 < ls.length := List.length_pos_of_ne_nil hne
    omega
  obtain ⟨hm1, hm2, hm3⟩ := stepInst_mload_agg c I e st hx hxs hvT hh hn
  have hids : ids = pairs.map (·.2) := loadWin_ids pairs body' gs ids body'' hw
  have hidsnap : ∀ y ∈ ids, y ∈ m.snapIds := by
    intro y hy
    rw [hids] at hy
    obtain ⟨⟨i, y'⟩, hp, rfl⟩ := List.mem_map.mp hy
    exact LegMap.snap_mem' hsn hp
  have haD : r ∈ (aggDefs f).map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk)
  rcases hrx : st.range x (32 * ls.length) with _ | r₀
  · exact .inl ⟨.ub, .ub (hm1 hrx), .inl (by exact Or.inl rfl)⟩
  obtain ⟨b₀, o₁, rfl⟩ := range_is_ptr hn0 hrx
  obtain ⟨blk₀, hbl₀, hle₀, rfl⟩ := range_ptr_inv hn0 hrx
  have hnw : o₁ + 32 * ls.length < 2 ^ 256 := H.State.range_no_wrap hn0 hrx
  rcases hlt : st.loadTy c.structs b₀ sizeFuel o₁ T with _ | ⟨v, n'⟩
  · exact .inl ⟨.ub, .ub (hm2 b₀ o₁ hrx hlt), .inl (by exact Or.inl rfl)⟩
  have hfit : v.fitsIn c.structs T = true :=
    H.State.loadTy_fitsIn c.structs st b₀ sizeFuel T o₁ v n' hlt
  obtain ⟨vs, rfl⟩ := fitsIn_isAgg hleaves hvT hfit
  have hst : HStep c I e st ⟨[(r, T)], .base (.mload addr T)⟩ (.ok [.agg vs] st) :=
    .ok (hm3 b₀ o₁ _ n' hrx hlt)
  have hbd : H.bindVals c.structs e [(r, T)] [.agg vs] = some (e.insert r (.agg vs)) :=
    bindVals_one hfit
  obtain ⟨-, hvlen, hldp⟩ := loadTy_leaf st b₀ sizeFuel o₁ T ls _ n' hleaves hlt
  rw [H.Val.leaves_agg] at hvlen hldp
  -- the loads are fresh
  have hidsnd : ids.Nodup := hids ▸ G.pairs_nodup hsn
  have hdis : ∀ g ∈ gs, g ∉ ids := fun g hg hm =>
    G.snap_ne_new (List.mem_append_left _ (hgs g hg)) (hidsnap _ hm) rfl
  have hdomr : ∀ y, y ∈ addr.ids → DomAt f.skel f.dom b k y := fun y hy =>
    ops_domAt G.hP hb hinv.reach hs addr (by simp [HInst.args, HInst.skel, Inst.args]) y
      (Operand.eq_var_of_mem_ids hy)
  have hnotdom : ¬ DomAt f.skel f.dom b k r := fun hd => domAt_not_dst G.hP hb hs hd (by simp)
  have hfr : ∀ y ∈ gs ++ ids, y ∉ (renOp m.rn addr).ids := by
    intro y hy
    rcases List.mem_append.mp hy with hyg | hyi
    · exact G.new_ne_renOp (List.mem_append_left _ (hgs y hyg)) hkd
    · cases addr with
      | imm bb nn => simp [renOp, Operand.ids]
      | var z =>
        intro hm
        have hyz : y = m.rn z := by simpa [renOp, Operand.ids] using hm
        have hzf : z ∈ f.ids := hkd z (by simp [Operand.ids])
        have hys : y ∈ m.snapIds := hidsnap y hyi
        rcases hwk : m.views.lookup z with _ | t
        · rcases hrk : m.ren.lookup z with _ | l₂
          · rw [m.rn_none hrk hwk] at hyz
            exact G.snapK y hys (hyz ▸ hzf)
          · rw [m.rn_ren hrk] at hyz
            exact G.snap_disj (List.mem_append_right _ (S11a.digest_mem hrk)) hys hyz.symm
        · have hzv : z ∈ m.views.map (·.1) :=
            List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hwk)
          rw [m.rn_views (G.views_ren hzv) hwk] at hyz
          obtain ⟨rt, T₂, ad₂, pairs₂, idx, hlr₂, hdr₂, hsn₂, hmem₂⟩ :=
            view_root_dom G hb hinv hwk (hdomr z (by simp [Operand.ids]))
          rw [hids] at hyi
          obtain ⟨⟨i, y'⟩, hp, rfl⟩ := List.mem_map.mp hyi
          have hrt : rt = r := G.snaps_disj hsn₂ hsn (hyz ▸ hmem₂) hp
          rw [hrt] at hdr₂
          exact hnotdom hdr₂
  -- the output's loads
  have hrun : ∃ ea : HEnv, (∀ y, y ∉ gs ++ ids → ea[y]? = e'[y]?) ∧
      (∀ p ∈ pairs, ∃ u uv : H.Val, ea[p.2]? = some u ∧ (H.Val.agg vs).leaves[p.1]? = some uv ∧
        ValRel w.inj u uv) ∧ ExecBodyO (HLang c I) C' ea body'' st' o' := by
    rcases pairs with _ | ⟨p₀, ps⟩
    · obtain ⟨-, -, rfl⟩ := loadWin_nil_inv hw
      exact ⟨e', fun _ _ => rfl, fun p hp => by simp at hp, h⟩
    · obtain ⟨i₀, l₀⟩ := p₀
      obtain ⟨x', hx'⟩ := loadWin_base hw h
      have hrelx : ValRel w.inj x' (.ptr b₀ o₁) := window_val (keys := addr.ids)
        (fun y hy => hy) (hinv.envOps G fun y hy => ⟨hkd y hy, fun _ => hdomr y hy⟩) hx' hx
      have hor := hinv.stw.base.range_rel hrelx (32 * ls.length)
      rw [hrx] at hor
      obtain ⟨r', hr', hrr⟩ : ∃ r', st'.range x' (32 * ls.length) = some r' ∧
          RangeRel w.inj r' (.at b₀ o₁) := by
        generalize st'.range x' (32 * ls.length) = q at hor
        cases hor with
        | some hh => exact ⟨_, rfl, hh⟩
      obtain ⟨d', o₂, rfl⟩ := range_is_ptr hn0 hr'
      obtain ⟨blk', hbl', hle', rfl⟩ := range_ptr_inv hn0 hr'
      obtain ⟨d₀, hm, hrd⟩ := rangeRel_at hrr
      obtain ⟨rfl, rfl⟩ : b₀ = d₀ ∧ o₁ = o₂ := by simpa using hrd
      have hpl := snapsOk_lt hok
      have hld : ∀ p ∈ (i₀, l₀) :: ps, ∃ lf u, ls[p.1]? = some lf ∧
          st'.load d' (o₁ + 32 * p.1) lf.ty = some u := by
        intro p hp
        have hpi := hpl p hp
        obtain ⟨lf, hlf⟩ : ∃ lf, ls[p.1]? = some lf := ⟨ls[p.1], List.getElem?_eq_getElem hpi⟩
        obtain ⟨uv, huv⟩ : ∃ uv, (H.Val.agg vs).leaves[p.1]? = some uv :=
          ⟨(H.Val.agg vs).leaves[p.1]'(by rw [H.Val.leaves_agg]; omega),
            List.getElem?_eq_getElem _⟩
        rw [H.Val.leaves_agg] at huv
        obtain ⟨u, hu, -⟩ := load_rel_some hinv.stw.base hm (hldp p.1 lf uv hlf huv)
        exact ⟨lf, u, hlf, hu⟩
      obtain ⟨ea, hea, hld₂, hrest⟩ := loadWin_run (c := c) (I := I) (C := C') (T := T)
        (base := renOp m.rn addr) (ls := ls) (d := d') (off := o₁) (blk := blk') (st := st')
        ((i₀, l₀) :: ps) body' gs ids body'' e' o' hw hx' hlk' hbl'
        (fun p hp => by have := hpl p hp; omega) hld hfr hdis hidsnd h
      refine ⟨ea, hea, fun p hp => ?_, hrest⟩
      obtain ⟨lf, u₁, hlf, hu₁, hep⟩ := hld₂ p hp
      have hpi := hpl p hp
      obtain ⟨uv, huv⟩ : ∃ uv, (H.Val.agg vs).leaves[p.1]? = some uv :=
        ⟨(H.Val.agg vs).leaves[p.1]'(by rw [H.Val.leaves_agg]; omega),
          List.getElem?_eq_getElem _⟩
      have huv' := huv
      rw [H.Val.leaves_agg] at huv'
      obtain ⟨u, hu, hrel⟩ := load_rel_some hinv.stw.base hm (hldp p.1 lf uv hlf huv')
      rw [hu₁] at hu
      have hu_eq : u₁ = u := Option.some.inj hu
      rw [hu_eq] at hep
      exact ⟨u, uv, hep, huv, hrel⟩
  obtain ⟨ea, hea, hsnap, hrest⟩ := hrun
  exact .inr ⟨vs, ea, hfit, hst, hbd, hea, hsnap, hrest⟩


/-- The aggregate `mload` of the tier whose aggregate has a slot: the output loads each demanded
    leaf, then stores the loads into the slot. -/
theorem load_slot_step (G : Spec c.structs f f' m geps lds) {C' C : CallRel (HLang c I)}
    {b k : Nat} {blk : HBlock} {r : Nat} {T : Ty} {addr : Operand} {ls : List Leaf}
    {pairs : List (Nat × Nat)} {gs ids gs₂ lds₂ : List Nat} {srcs : List LeafSrc} {sl : Nat}
    {body' body'' body₃ : List HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(r, T)], .base (.mload addr T)⟩) (hvT : Ty.value T = false)
    (hlk : (aggDefs f).lookup r = some (.load T addr)) (hvd : valueOp f.decls addr = true)
    (hso : m.slotOf.lookup r = some sl) (hsl : m.slots.lookup sl = some T)
    (hlay : aggLayout c.structs T = some ls)
    (hsn : m.snaps.lookup r = some pairs) (hok : snapsOk ls.length 0 pairs = true)
    (hw : loadWin T (renOp m.rn addr) ls pairs body' = some (gs, ids, body''))
    (hsrcs : snapSrcs (some pairs) 0 ls.length = .ok srcs)
    (hw₂ : copyWin T (.var sl) (m.rn) ls srcs body'' = some (gs₂, lds₂, body₃))
    (hgs : ∀ g ∈ gs, g ∈ geps) (hgs₂ : ∀ g ∈ gs₂, g ∈ geps) (hls₂ : ∀ x ∈ lds₂, x ∈ lds)
    {w : InjW} {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st)
    {o' : BOut H.Val H.State H.Outcome} (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[(r, T)], .base (.mload addr T)⟩ w e st body₃ o' := by
  obtain ⟨-, hh, hleaves, hne, hsize, hlk'⟩ := aggLayout_spec hlay
  rcases load_prefix G hb hs hvT hlk hvd hlay hsn hok hw hgs hinv h with hub |
    ⟨vs, ea, hfit, hst, hbd, hea, hsnap, hrest⟩
  · exact .inr (.inr (.inl hub))
  have hids : ids = pairs.map (·.2) := loadWin_ids pairs body' gs ids body'' hw
  have hidsnap : ∀ y ∈ ids, y ∈ m.snapIds := by
    intro y hy
    rw [hids] at hy
    obtain ⟨⟨i, y'⟩, hp, rfl⟩ := List.mem_map.mp hy
    exact LegMap.snap_mem' hsn hp
  have haD : r ∈ (aggDefs f).map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk)
  have hnotdom : ¬ DomAt f.skel f.dom b k r := fun hd => domAt_not_dst G.hP hb hs hd (by simp)
  have hgnot : ∀ y ∈ (gs ++ ids) ++ (gs₂ ++ lds₂), y ∉ f.ids := fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact G.gep_notK (hgs y hy)
      · exact G.snapK y (hidsnap y hy)
    · rcases List.mem_append.mp hy with hy | hy
      · exact G.gep_notK (hgs₂ y hy)
      · exact G.ld_notK (hls₂ y hy)
  have hsl₁ : ∀ p ∈ m.slots, ea[p.1]? = e'[p.1]? := fun p hp =>
    hea _ (fun hx' => by
      have hpm : p.1 ∈ m.slots.map (·.1) := List.mem_map_of_mem (f := (·.1)) hp
      rcases List.mem_append.mp hx' with hx' | hx'
      · exact G.gep_ne_slot (hgs _ hx') hpm rfl
      · exact G.snap_disj (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ hpm))) (hidsnap _ hx') rfl)
  have hslotsea : SlotsOk c.structs m w st' ea :=
    slots_frame hinv.slots hsl₁ fun _ _ h₂ => ⟨_, h₂, rfl, rfl⟩
  -- the sources of the slot's window: the loads
  obtain ⟨ps, hps, hslen, hi⟩ := snapSrcs_inv hsrcs
  have hpsp : ps = pairs := by simpa using hps.symm
  subst hpsp
  have hsnapl : ∀ s ∈ srcs, ∃ l, s = .snap l ∧ l ∈ m.snapIds := by
    intro s hs'
    obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hs'
    obtain ⟨l, rfl, hlk₀⟩ := hi i s hi'
    exact ⟨l, rfl, LegMap.snap_mem hsn hlk₀⟩
  have hlenv : (H.Val.agg vs).leaves.length = ls.length := fitsIn_leaves_length hfit hleaves
  have hrelS : ∀ us, List.Forall₂ (SrcAt (m.rn) ea st') srcs us →
      ValsRel w.inj us (H.Val.agg vs).leaves := by
    intro us hus
    refine valsRel_of_get (by rw [← hus.length_eq, hslen, hlenv]) fun i u v' hu hv => ?_
    have hiu : i < us.length := (List.getElem?_eq_some_iff.mp hu).1
    have hic : i < ls.length := by rw [← hslen, hus.length_eq]; exact hiu
    obtain ⟨s, hs'⟩ : ∃ s, srcs[i]? = some s :=
      ⟨srcs[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨l, rfl, hlk₀⟩ := hi i s hs'
    have hsa := forall₂_getElem? hus hs' hu
    cases hsa with
    | snap hel =>
      obtain ⟨u₁, uv, hu₁, huv, hr⟩ := hsnap (0 + i, l) (S11a.lookup_mem hlk₀)
      rw [hel] at hu₁
      have hu₂ : u = u₁ := Option.some.inj hu₁
      simp only [Nat.zero_add] at huv
      rw [hv] at huv
      have hv₂ : v' = uv := Option.some.inj huv
      rw [hu₂, hv₂]
      exact hr
  obtain ⟨b₀, us, ea₂, hep, hrel, hea₂, hrest₂, hstw, hslots₂, hbne, hother, hcells⟩ :=
    fill_slot (c := c) (I := I) G (C' := C') (v := .agg vs) hsl hlay hw₂ hgs₂ hls₂ hslotsea
      hinv.stw
      (fun b₀' _ => SrcsPre.of_forall (fun s hs' => by
        obtain ⟨l, rfl, -⟩ := hsnapl s hs'
        exact ⟨trivial, trivial, trivial⟩) 0)
      (fun x hx s hs' => by
        obtain ⟨l, rfl, hl⟩ := hsnapl s hs'
        intro hm
        have : x = l := by simpa [LeafSrc.ids] using hm
        exact G.snap_ne_new hx hl this)
      hfit hrelS hrest
  have hea' : ∀ y, y ∉ (gs ++ ids) ++ (gs₂ ++ lds₂) → ea₂[y]? = e'[y]? := fun y hy => by
    rw [hea₂ y (fun hm => hy (List.mem_append_right _ hm)),
      hea y (fun hm => hy (List.mem_append_left _ hm))]
  have hsl₂ : ∀ p ∈ m.slots, ea₂[p.1]? = e'[p.1]? := fun p hp =>
    hea' _ (fun hx' => by
      have hpm : p.1 ∈ m.slots.map (·.1) := List.mem_map_of_mem (f := (·.1)) hp
      rcases List.mem_append.mp hx' with hx' | hx'
      · rcases List.mem_append.mp hx' with hx' | hx'
        · exact G.gep_ne_slot (hgs _ hx') hpm rfl
        · exact G.snap_disj (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ hpm))) (hidsnap _ hx') rfl
      · exact G.new_ne_slot (Spec.new_of hgs₂ hls₂ hx') hpm rfl)
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨[(r, T)], (HInst.base (.mload addr T)).skel⟩ := by
    simp [H.HBlock.skel, hs]
  refine .inl ⟨[.agg vs], e.insert r (.agg vs), ea₂, w, writeLeaves st' b₀ 0 us, st,
    InjW.le_refl w, hst, hbd, ?_, hrest₂⟩
  refine inv_next G hb hs hinv (InjW.le_refl w) hstw ?_ (noAgg_frame hgnot hea' hinv.noAgg)
    (point_succ G.hP hb hs hinv.pt hbd) hslots₂ ?_ hsl₂ ?_ ids ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine envM_insert_in (envM_frame (X := (gs ++ ids) ++ (gs₂ ++ lds₂)) (fun y hy k hk => ?_)
      hea' hinv.env) ?_
    · rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact G.new_ne_ren (List.mem_append_left _ (hgs y hy)) (mem_keys0.mp hk).1
        · exact G.rn_keys0_ne_snap hk (hidsnap y hy)
      · exact G.new_ne_ren (Spec.new_of hgs₂ hls₂ hy) (mem_keys0.mp hk).1
    · rw [G.rn_agg haD, hea' r (fun hg => hgnot r hg (aggDefs_ids haD))]
      exact hinv.noAgg r haD
  · intro y hy
    have hry : r ≠ y := fun h => hy (by simp [h])
    rw [insert_get_ne' hry]
  · intro a₂ d₂ sl₂ b₂' hlk₂ hso₂ hdom₂ hep₂
    obtain ⟨d₃, -, hsT⟩ := G.slotOf_slots (a₂, sl₂) (Steps.mem_of_lookup hso₂)
    have hne₂ : sl₂ ≠ sl := by
      intro hh₂
      rw [hh₂] at hso₂
      have haa := lookup_inj G.slotOf_nodup hso₂ hso
      exact hnotdom (haa ▸ hdom₂)
    have hsl₃ := hsl₁ (sl₂, d₃.ty) (Steps.mem_of_lookup hsT)
    simp only at hsl₃
    exact hbne b₂' (hother (sl₂, d₃.ty) (Steps.mem_of_lookup hsT) hne₂ b₂'
      (by simp only; rw [hsl₃]; exact hep₂))
  · intro y hy hnot
    refine hea' y (fun hm => ?_)
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact G.snap_ne_new (List.mem_append_left _ (hgs y hm)) hy rfl
      · exact hnot hm
    · exact G.snap_ne_new (Spec.new_of hgs₂ hls₂ hm) hy rfl
  · intro x₂ l' hl' hl'ids hdom'
    rcases domAt_succ hbs hss hdom' with hd | hxr
    · obtain ⟨rt, T₂, ad₂, pairs₂, idx, hlr₂, hdr₂, hsn₂, hmem₂⟩ := view_root_dom G hb hinv hl' hd
      rw [hids] at hl'ids
      obtain ⟨⟨i, y'⟩, hp, rfl⟩ := List.mem_map.mp hl'ids
      have hrt : rt = r := G.snaps_disj hsn₂ hsn hmem₂ hp
      rw [hrt] at hdr₂
      exact hnotdom hdr₂
    · have hx₂ : x₂ = r := by simpa using hxr
      rw [hx₂] at hl'
      have := G.views_not_agg hl'
      rw [hlk] at this
      cases this
  · intro r₂ pairs₂ hsn₂ hd₂ p hp hpids
    obtain ⟨i₂, l₂⟩ := p
    rw [hids] at hpids
    obtain ⟨⟨i, y'⟩, hpp, hy'⟩ := List.mem_map.mp hpids
    have hy'' : y' = l₂ := hy'
    have hrt : r₂ = r := G.snaps_disj hsn₂ hsn hp (hy'' ▸ hpp)
    rw [hrt] at hd₂
    exact hnotdom hd₂
  · intro a₂ d₂ hlk₂ hdom₂ ha₂
    have haa : a₂ = r := by simpa using ha₂
    rw [haa, hlk] at hlk₂
    cases hlk₂
    rw [haa]
    exact ⟨vs, b, k, by simp, hfit, stmtAt_of_hblock hb hs (by simp)⟩
  · intro a₂ d₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
    have haa : a₂ = r := by simpa using ha₂
    rw [haa, hso] at hso₂
    have hsl₃ : sl = sl₂ := Option.some.inj hso₂
    rw [haa, ← hsl₃]
    refine ⟨b₀, us, .agg vs, ?_, by rw [insert_get]; simp, hrel, hcells⟩
    rw [hea₂ sl (fun hm => G.new_ne_slot (Spec.new_of hgs₂ hls₂ hm)
      (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hsl)) rfl)]
    exact hep
  · intro x₂ l' hl' hdom₂ hx₂
    have hxr : x₂ = r := by simpa using hx₂
    rw [hxr] at hl'
    have := G.views_not_agg hl'
    rw [hlk] at this
    cases this
  · intro r₂ T₂ ad₂ pairs₂ hlk₂ hsn₂ hdom₂ hr₂
    have hrr : r₂ = r := by simpa using hr₂
    rw [hrr] at hsn₂ ⊢
    rw [hsn] at hsn₂
    cases hsn₂
    refine ⟨.agg vs, by rw [insert_get]; simp, fun idx l hmem => ?_⟩
    obtain ⟨u, uv, hu, huv, hrel'⟩ := hsnap (idx, l) hmem
    refine ⟨u, uv, ?_, huv, hrel'⟩
    rw [hea₂ l (fun hm => G.snap_ne_new (Spec.new_of hgs₂ hls₂ hm) (LegMap.snap_mem' hsn hmem) rfl)]
    exact hu

/-- The aggregate `mload` of the tier: the output loads each demanded leaf. -/
theorem load_step (G : Spec c.structs f f' m geps lds) {C' C : CallRel (HLang c I)} {b k : Nat}
    {blk : HBlock} {r : Nat} {T : Ty} {addr : Operand} {ls : List Leaf}
    {pairs : List (Nat × Nat)} {gs ids : List Nat} {body' body'' : List HStmt}
    (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(r, T)], .base (.mload addr T)⟩) (hvT : Ty.value T = false)
    (hlk : (aggDefs f).lookup r = some (.load T addr)) (hvd : valueOp f.decls addr = true)
    (hso : m.slotOf.lookup r = none) (hlay : aggLayout c.structs T = some ls)
    (hsn : m.snaps.lookup r = some pairs) (hok : snapsOk ls.length 0 pairs = true)
    (hw : loadWin T (renOp m.rn addr) ls pairs body' = some (gs, ids, body''))
    (hgs : ∀ g ∈ gs, g ∈ geps) {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w b k e' e st' st) {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[(r, T)], .base (.mload addr T)⟩ w e st body'' o' := by
  obtain ⟨-, hh, hleaves, hne, hsize, hlk'⟩ := aggLayout_spec hlay
  rcases load_prefix G hb hs hvT hlk hvd hlay hsn hok hw hgs hinv h with hub |
    ⟨vs, ea, hfit, hst, hbd, hea, hsnap, hrest⟩
  · exact .inr (.inr (.inl hub))
  have hids : ids = pairs.map (·.2) := loadWin_ids pairs body' gs ids body'' hw
  have hidsnap : ∀ y ∈ ids, y ∈ m.snapIds := by
    intro y hy
    rw [hids] at hy
    obtain ⟨⟨i, y'⟩, hp, rfl⟩ := List.mem_map.mp hy
    exact LegMap.snap_mem' hsn hp
  have haD : r ∈ (aggDefs f).map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk)
  have hnotdom : ¬ DomAt f.skel f.dom b k r := fun hd => domAt_not_dst G.hP hb hs hd (by simp)
  have hgnot : ∀ y ∈ gs ++ ids, y ∉ f.ids := fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact G.gep_notK (hgs y hy)
    · exact G.snapK y (hidsnap y hy)
  have hsl' : ∀ p ∈ m.slots, ea[p.1]? = e'[p.1]? := fun p hp =>
    hea _ (fun hx' => by
      have hpm : p.1 ∈ m.slots.map (·.1) := List.mem_map_of_mem (f := (·.1)) hp
      rcases List.mem_append.mp hx' with hx' | hx'
      · exact G.gep_ne_slot (hgs _ hx') hpm rfl
      · exact G.snap_disj (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ hpm))) (hidsnap _ hx') rfl)
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨[(r, T)], (HInst.base (.mload addr T)).skel⟩ := by
    simp [H.HBlock.skel, hs]
  refine .inl ⟨[.agg vs], e.insert r (.agg vs), ea, w, st', st, InjW.le_refl w, hst, hbd, ?_, hrest⟩
  refine inv_next G hb hs hinv (InjW.le_refl w) hinv.stw ?_ (noAgg_frame hgnot hea hinv.noAgg)
    (point_succ G.hP hb hs hinv.pt hbd) (slots_frame hinv.slots hsl' fun _ _ h₂ => ⟨_, h₂, rfl, rfl⟩)
    ?_ hsl' (fun _ _ _ _ _ _ _ _ => rfl) ids ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine envM_insert_in (envM_frame (X := gs ++ ids) (fun y hy k hk => ?_) hea hinv.env) ?_
    · rcases List.mem_append.mp hy with hy | hy
      · exact G.new_ne_ren (List.mem_append_left _ (hgs y hy)) (mem_keys0.mp hk).1
      · exact G.rn_keys0_ne_snap hk (hidsnap y hy)
    · rw [G.rn_agg haD, hea r (fun hg => hgnot r hg (aggDefs_ids haD))]
      exact hinv.noAgg r haD
  · intro y hy
    have hry : r ≠ y := fun h => hy (by simp [h])
    rw [insert_get_ne' hry]
  · intro y hy hnot
    exact hea y (fun hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact G.snap_ne_new (List.mem_append_left _ (hgs y hm)) hy rfl
      · exact hnot hm)
  · intro x₂ l' hl' hl'ids hdom'
    rcases domAt_succ hbs hss hdom' with hd | hxr
    · obtain ⟨rt, T₂, ad₂, pairs₂, idx, hlr₂, hdr₂, hsn₂, hmem₂⟩ := view_root_dom G hb hinv hl' hd
      rw [hids] at hl'ids
      obtain ⟨⟨i, y'⟩, hp, rfl⟩ := List.mem_map.mp hl'ids
      have hrt : rt = r := G.snaps_disj hsn₂ hsn hmem₂ hp
      rw [hrt] at hdr₂
      exact hnotdom hdr₂
    · have hx₂ : x₂ = r := by simpa using hxr
      rw [hx₂] at hl'
      have := G.views_not_agg hl'
      rw [hlk] at this
      cases this
  · intro r₂ pairs₂ hsn₂ hd₂ p hp hpids
    obtain ⟨i₂, l₂⟩ := p
    rw [hids] at hpids
    obtain ⟨⟨i, y'⟩, hpp, hy'⟩ := List.mem_map.mp hpids
    have hy'' : y' = l₂ := hy'
    have hrt : r₂ = r := G.snaps_disj hsn₂ hsn hp (hy'' ▸ hpp)
    rw [hrt] at hd₂
    exact hnotdom hd₂
  · intro a₂ d₂ hlk₂ hdom₂ ha₂
    have haa : a₂ = r := by simpa using ha₂
    rw [haa, hlk] at hlk₂
    cases hlk₂
    rw [haa]
    exact ⟨vs, b, k, by simp, hfit, stmtAt_of_hblock hb hs (by simp)⟩
  · intro a₂ d₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
    have haa : a₂ = r := by simpa using ha₂
    rw [haa, hso] at hso₂
    cases hso₂
  · intro x₂ l' hl' hdom₂ hx₂
    have hxr : x₂ = r := by simpa using hx₂
    rw [hxr] at hl'
    have := G.views_not_agg hl'
    rw [hlk] at this
    cases this
  · intro r₂ T₂ ad₂ pairs₂ hlk₂ hsn₂ hdom₂ hr₂
    have hrr : r₂ = r := by simpa using hr₂
    rw [hrr] at hsn₂ ⊢
    rw [hsn] at hsn₂
    cases hsn₂
    refine ⟨.agg vs, by rw [insert_get]; simp, fun idx l hmem => ?_⟩
    obtain ⟨u, uv, hu, huv, hrel⟩ := hsnap (idx, l) hmem
    exact ⟨u, uv, hu, huv, hrel⟩

theorem projView_ext_layout {structs : List (String × List Ty)} {D : List (Nat × AggDef)}
    {fuel v r fl cnt : Nat} {τ : Ty} {a j : Nat}
    (h : projView structs D (fuel + 1) v = some (r, fl, cnt)) (hD : D.lookup v = some (.ext τ a j)) :
    ∃ ls, aggLayout structs τ = some ls := by
  simp only [projView] at h
  rw [hD] at h
  simp only at h
  obtain ⟨p₁, hp₁⟩ : ∃ p, projView structs D fuel a = p := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p, D.lookup a = p := ⟨_, rfl⟩
  rw [hp₁, hp₂] at h
  rcases p₁ with _ | ⟨r₀, fl₀, cnt₀⟩
  · simp at h
  rcases p₂ with _ | d
  · simp at h
  simp only at h
  obtain ⟨q1, hq1⟩ : ∃ q, fieldOffset structs d.ty j = q := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q, aggLayout structs τ = q := ⟨_, rfl⟩
  rw [hq1, hq2] at h
  rcases q1 with _ | off
  · simp at h
  rcases q2 with _ | ls
  · simp at h
  exact ⟨ls, hq2⟩

/-- A scalar `extract_value` of a loaded aggregate or a view of one: the output emits nothing; the
    id is renamed to the load of the leaf, which holds the leaf's value. -/
theorem vscalar_step (G : Spec c.structs f f' m geps lds) {C' C : CallRel (HLang c I)} {b k : Nat}
    {blk : HBlock} {v : Nat} {τ : Ty} {a j rt fl cnt off l : Nat} {d : AggDef} {ls : List Leaf}
    {pairs : List (Nat × Nat)} {body' : List HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(v, τ)], .extractConst (.var a) j⟩)
    (hpv : projView c.structs (aggDefs f) sizeFuel a = some (rt, fl, cnt))
    (hlk : (aggDefs f).lookup a = some d) (hfj : (d.ty.fieldTys c.structs).bind (·[j]?) = some τ)
    (hlay : aggLayout c.structs d.ty = some ls) (hfo : fieldOffset c.structs d.ty j = some off)
    (hleaf : ls[off]? = some ⟨[j], τ⟩) (hsn : m.snaps.lookup rt = some pairs)
    (hl : pairs.lookup (fl + off) = some l) (hview : m.views.lookup v = some l)
    {w : InjW} {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st)
    {o' : BOut H.Val H.State H.Outcome} (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[(v, τ)], .extractConst (.var a) j⟩ w e st body' o' := by
  have hdom : DomAt f.skel f.dom b k a :=
    ops_domAt G.hP hb hinv.reach hs (.var a) (by simp [HInst.args, HInst.skel, Inst.args]) a rfl
  obtain ⟨vs, hea, hfit⟩ := virt_agg (hinv.virt a d hlk hdom)
  obtain ⟨tys, hft, htj⟩ : ∃ tys, d.ty.fieldTys c.structs = some tys ∧ tys[j]? = some τ := by
    rcases hx : d.ty.fieldTys c.structs with _ | tys
    · rw [hx] at hfj; simp at hfj
    · rw [hx] at hfj
      exact ⟨tys, rfl, by simpa using hfj⟩
  have hfe : H.Val.fitsEach c.structs vs tys = true := by
    rwa [H.Val.fitsIn_agg_of_fieldTys hft] at hfit
  obtain ⟨vj, hvj, hfitj⟩ := fitsEach_get hfe htj
  obtain ⟨-, -, hleaves, hne, hsize, hlk'⟩ := aggLayout_spec hlay
  obtain ⟨hτl, -⟩ := hlk' off _ hleaf
  have hfitsj : vj.fits τ = true := by
    rw [← H.Val.fitsIn_eq_fits_of_value (structs := c.structs) hτl vj]; exact hfitj
  have hl1 : vj.leaves = [vj] := H.Val.leaves_scalar (H.Val.isScalar_of_fits hfitsj)
  have hoff : off = (H.Val.leavesAll (vs.take j)).length := fieldOffset_eq hft hfe hfo
  have hleaf' : (H.Val.agg vs).leaves[off]? = some vj := by
    have := H.Val.leavesAll_getElem? hvj (i := 0) (by rw [hl1]; simp)
    rw [hl1] at this
    rw [H.Val.leaves_agg, hoff]
    simpa using this
  have hst : HStep c I e st ⟨[(v, τ)], .extractConst (.var a) j⟩ (.ok [vj] st) :=
    .ok (stepInst_extractConst c I e st hea hvj)
  have hbd : H.bindVals c.structs e [(v, τ)] [vj] = some (e.insert v vj) := bindVals_one hfitj
  obtain ⟨T₁, ad₁, vr, vs₁, hlr, hdr, her, hea₁, hlen, hleafv⟩ :=
    view_facts G rfl hb hinv sizeFuel a rt fl cnt hpv hdom
  rw [hea] at hea₁
  have hvs : vs = vs₁ := by simpa using hea₁
  subst hvs
  have hoffc : off < cnt := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hleaf').1
  have hvrl : vr.leaves[fl + off]? = some vj := by rw [← hleafv off hoffc]; exact hleaf'
  obtain ⟨vr', her', hsnap⟩ := hinv.snap rt T₁ ad₁ pairs hlr hsn hdr
  rw [her] at her'
  have hvr : vr = vr' := by simpa using her'
  subst hvr
  obtain ⟨u, uv, hu, huv, hrel⟩ := hsnap (fl + off) l (S11a.lookup_mem hl)
  rw [hvrl] at huv
  have huv' : uv = vj := (Option.some.inj huv).symm
  have hvD : (aggDefs f).lookup v = none := G.views_not_agg hview
  have hvk : v ∉ keys0 f m := fun hk =>
    (mem_keys0.mp hk).2 (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hview))
  refine .inl ⟨[vj], e.insert v vj, e', w, st', st, InjW.le_refl w, hst, hbd, ?_, h⟩
  refine inv_next0 G hb hs hinv (InjW.le_refl w) hinv.stw ?_ hinv.noAgg
    (point_succ G.hP hb hs hinv.pt hbd) hinv.slots ?_ (fun _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
  · intro k' hk' v' hv'
    obtain ⟨v₂, hv₂, hr⟩ := hinv.env k' hk' v' hv'
    refine ⟨v₂, ?_, hr⟩
    have hne' : v ≠ k' := fun hh => hvk (hh ▸ hk')
    rw [insert_get_ne' hne']
    exact hv₂
  · intro y hy
    have hvy : v ≠ y := fun hh => hy (by simp [hh])
    rw [insert_get_ne' hvy]
  · intro a₂ d₂ hlk₂ hdom₂ ha₂
    have haa : a₂ = v := by simpa using ha₂
    rw [haa, hvD] at hlk₂
    cases hlk₂
  · intro a₂ d₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
    have haa : a₂ = v := by simpa using ha₂
    rw [haa, hvD] at hlk₂
    cases hlk₂
  · intro x l' hl' hdom' hx v' hv'
    have hxv : x = v := by simpa using hx
    rw [hxv, hview] at hl'
    have hll : l = l' := Option.some.inj hl'
    rw [← hll, hu] at hv'
    have hvu : u = v' := Option.some.inj hv'
    refine ⟨vj, by rw [hxv, insert_get]; simp, ?_⟩
    rw [← hvu, ← huv']
    exact hrel
  · intro r₂ T₂ ad₂ pairs₂ hlk₂ hsn₂ hdom₂ hr₂
    have hrr : r₂ = v := by simpa using hr₂
    rw [hrr, hvD] at hlk₂
    cases hlk₂

/-- An aggregate `extract_value` of a loaded aggregate or a view of one: the output emits nothing; the
    result is a view, the slice of the loads the check follows. -/
theorem vagg_step (G : Spec c.structs f f' m geps lds) {C' C : CallRel (HLang c I)} {b k : Nat}
    {blk : HBlock} {v : Nat} {τ : Ty} {a j : Nat} {d : AggDef} {body' : List HStmt}
    (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(v, τ)], .extractConst (.var a) j⟩) (hτ : Ty.value τ = false)
    (hlk : (aggDefs f).lookup a = some d) (hfj : (d.ty.fieldTys c.structs).bind (·[j]?) = some τ)
    (hlkv : (aggDefs f).lookup v = some (.ext τ a j)) (hsov : m.slotOf.lookup v = none)
    (hpvv : (projView c.structs (aggDefs f) sizeFuel v).isSome = true)
    {w : InjW} {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st)
    {o' : BOut H.Val H.State H.Outcome} (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[(v, τ)], .extractConst (.var a) j⟩ w e st body' o' := by
  have hdom : DomAt f.skel f.dom b k a :=
    ops_domAt G.hP hb hinv.reach hs (.var a) (by simp [HInst.args, HInst.skel, Inst.args]) a rfl
  obtain ⟨vs, hea, hfit⟩ := virt_agg (hinv.virt a d hlk hdom)
  obtain ⟨tys, hft, htj⟩ : ∃ tys, d.ty.fieldTys c.structs = some tys ∧ tys[j]? = some τ := by
    rcases hx : d.ty.fieldTys c.structs with _ | tys
    · rw [hx] at hfj; simp at hfj
    · rw [hx] at hfj
      exact ⟨tys, rfl, by simpa using hfj⟩
  have hfe : H.Val.fitsEach c.structs vs tys = true := by
    rwa [H.Val.fitsIn_agg_of_fieldTys hft] at hfit
  obtain ⟨vj, hvj, hfitj⟩ := fitsEach_get hfe htj
  obtain ⟨ls, hlayτ⟩ : ∃ ls, aggLayout c.structs τ = some ls := by
    obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.mp hpvv
    obtain ⟨r₀, fl₀, cnt₀⟩ := pv
    exact projView_ext_layout (fuel := 63) hpv hlkv
  obtain ⟨-, -, hleavesτ, -⟩ := aggLayout_spec hlayτ
  obtain ⟨vsj, rfl⟩ := fitsIn_isAgg hleavesτ hτ hfitj
  have hst : HStep c I e st ⟨[(v, τ)], .extractConst (.var a) j⟩ (.ok [.agg vsj] st) :=
    .ok (stepInst_extractConst c I e st hea hvj)
  have hbd : H.bindVals c.structs e [(v, τ)] [.agg vsj] = some (e.insert v (.agg vsj)) :=
    bindVals_one hfitj
  have hvD : v ∈ (aggDefs f).map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlkv)
  have hav : v ≠ a := fun hh => domAt_not_dst G.hP hb hs hdom (by simp [hh])
  refine .inl ⟨[.agg vsj], e.insert v (.agg vsj), e', w, st', st, InjW.le_refl w, hst, hbd, ?_, h⟩
  refine inv_next0 G hb hs hinv (InjW.le_refl w) hinv.stw ?_ hinv.noAgg
    (point_succ G.hP hb hs hinv.pt hbd) hinv.slots ?_ (fun _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
  · refine envM_insert_in hinv.env ?_
    rw [G.rn_agg hvD]
    exact hinv.noAgg v hvD
  · intro y hy
    have hvy : v ≠ y := fun hh => hy (by simp [hh])
    rw [insert_get_ne' hvy]
  · intro a₂ d₂ hlk₂ hdom₂ ha₂
    have haa : a₂ = v := by simpa using ha₂
    rw [haa, hlkv] at hlk₂
    cases hlk₂
    rw [haa]
    exact ⟨vsj, b, k, vs, by rw [insert_get]; simp, hfitj, stmtAt_of_hblock hb hs (by simp), hdom,
      by rw [insert_get_ne' hav]; exact hea, hvj⟩
  · intro a₂ d₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
    have haa : a₂ = v := by simpa using ha₂
    rw [haa, hsov] at hso₂
    cases hso₂
  · intro x l' hl' hdom' hx
    have hxv : x = v := by simpa using hx
    rw [hxv, G.views_agg hvD] at hl'
    cases hl'
  · intro r₂ T₂ ad₂ pairs₂ hlk₂ hsn₂ hdom₂ hr₂
    have hrr : r₂ = v := by simpa using hr₂
    rw [hrr, hlkv] at hlk₂
    cases hlk₂

/-- An aggregate `extract_value` of a loaded aggregate or a view of one, whose result has a slot:
    the output stores the loads of the leaves of the view into the slot. -/
theorem vagg_slot_step (G : Spec c.structs f f' m geps lds) {C' C : CallRel (HLang c I)}
    {b k : Nat} {blk : HBlock} {v : Nat} {τ : Ty} {a j rt' fl' cnt' sl : Nat} {d : AggDef}
    {ls : List Leaf} {srcs : List LeafSrc} {gs lds' : List Nat} {body' body'' : List HStmt}
    (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(v, τ)], .extractConst (.var a) j⟩) (hτ : Ty.value τ = false)
    (hlk : (aggDefs f).lookup a = some d) (hfj : (d.ty.fieldTys c.structs).bind (·[j]?) = some τ)
    (hlkv : (aggDefs f).lookup v = some (.ext τ a j))
    (hpv : projView c.structs (aggDefs f) sizeFuel v = some (rt', fl', cnt'))
    (hlayτ : aggLayout c.structs τ = some ls) (hso : m.slotOf.lookup v = some sl)
    (hsl : m.slots.lookup sl = some τ)
    (hsrcs : snapSrcs (m.snaps.lookup rt') fl' ls.length = .ok srcs)
    (hw : copyWin τ (.var sl) (m.rn) ls srcs body' = some (gs, lds', body''))
    (hgs : ∀ g ∈ gs, g ∈ geps) (hls : ∀ x ∈ lds', x ∈ lds)
    {w : InjW} {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st)
    {o' : BOut H.Val H.State H.Outcome} (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[(v, τ)], .extractConst (.var a) j⟩ w e st body'' o' := by
  have hdom : DomAt f.skel f.dom b k a :=
    ops_domAt G.hP hb hinv.reach hs (.var a) (by simp [HInst.args, HInst.skel, Inst.args]) a rfl
  obtain ⟨vs, hea, hfit⟩ := virt_agg (hinv.virt a d hlk hdom)
  obtain ⟨tys, hft, htj⟩ : ∃ tys, d.ty.fieldTys c.structs = some tys ∧ tys[j]? = some τ := by
    rcases hx : d.ty.fieldTys c.structs with _ | tys
    · rw [hx] at hfj; simp at hfj
    · rw [hx] at hfj
      exact ⟨tys, rfl, by simpa using hfj⟩
  have hfe : H.Val.fitsEach c.structs vs tys = true := by
    rwa [H.Val.fitsIn_agg_of_fieldTys hft] at hfit
  obtain ⟨vj, hvj, hfitj⟩ := fitsEach_get hfe htj
  obtain ⟨-, -, hleavesτ, -⟩ := aggLayout_spec hlayτ
  obtain ⟨vsj, rfl⟩ := fitsIn_isAgg hleavesτ hτ hfitj
  have hst : HStep c I e st ⟨[(v, τ)], .extractConst (.var a) j⟩ (.ok [.agg vsj] st) :=
    .ok (stepInst_extractConst c I e st hea hvj)
  have hbd : H.bindVals c.structs e [(v, τ)] [.agg vsj] = some (e.insert v (.agg vsj)) :=
    bindVals_one hfitj
  have hvD : v ∈ (aggDefs f).map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlkv)
  have hav : v ≠ a := fun hh => domAt_not_dst G.hP hb hs hdom (by simp [hh])
  have hnotdom : ¬ DomAt f.skel f.dom b k v := fun hd => domAt_not_dst G.hP hb hs hd (by simp)
  -- the view's leaves are leaves of the load it reads
  have hpv' : projView c.structs (aggDefs f) (63 + 1) v = some (rt', fl', cnt') := hpv
  obtain ⟨T₁, ad₁, vr, hlr, hdr, her, hlenx, hleafx⟩ := view_ext_facts G rfl hinv (fuel := 63)
    (fun s₀' r₀' fl₀' cnt₀' hp hd => view_facts G rfl hb hinv 63 s₀' r₀' fl₀' cnt₀' hp hd)
    hlkv hpv' hfitj hea hvj hdom
  have hlenls : (H.Val.agg vsj).leaves.length = ls.length := fitsIn_leaves_length hfitj hleavesτ
  have hcnt : cnt' = ls.length := hlenx.symm.trans hlenls
  obtain ⟨ps, hps, hslen, hi⟩ := snapSrcs_inv hsrcs
  obtain ⟨vr', her', hsnap⟩ := hinv.snap rt' T₁ ad₁ ps hlr hps hdr
  rw [her] at her'
  have hvr : vr = vr' := by simpa using her'
  subst hvr
  have hsnapl : ∀ s ∈ srcs, ∃ l, s = .snap l ∧ l ∈ m.snapIds := by
    intro s hs'
    obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hs'
    obtain ⟨l, rfl, hlk₀⟩ := hi i s hi'
    exact ⟨l, rfl, LegMap.snap_mem hps hlk₀⟩
  have hrelS : ∀ us, List.Forall₂ (SrcAt (m.rn) e' st') srcs us →
      ValsRel w.inj us (H.Val.agg vsj).leaves := by
    intro us hus
    refine valsRel_of_get (by rw [← hus.length_eq, hslen, hlenls]) fun i u v' hu hv => ?_
    have hiu : i < us.length := (List.getElem?_eq_some_iff.mp hu).1
    have hic : i < ls.length := by rw [← hslen, hus.length_eq]; exact hiu
    obtain ⟨s, hs'⟩ : ∃ s, srcs[i]? = some s :=
      ⟨srcs[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨l, rfl, hlk₀⟩ := hi i s hs'
    have hsa := forall₂_getElem? hus hs' hu
    cases hsa with
    | snap hel =>
      obtain ⟨u₁, vl, hu₁, hvl, hr⟩ := hsnap (fl' + i) l (S11a.lookup_mem hlk₀)
      rw [hel] at hu₁
      have hu₂ : u = u₁ := Option.some.inj hu₁
      have := hleafx i (by omega)
      rw [hv, hvl] at this
      have hv₂ : v' = vl := Option.some.inj this
      rw [hu₂, hv₂]
      exact hr
  have hslots₀ : SlotsOk c.structs m w st' e' := hinv.slots
  obtain ⟨b₀, us, ea, hep, hrel, hea', hrest, hstw, hslots₂, hbne, hother, hcells⟩ :=
    fill_slot (c := c) (I := I) G (C' := C') (v := .agg vsj) hsl hlayτ hw hgs hls hslots₀
      hinv.stw
      (fun b₀' _ => SrcsPre.of_forall (fun s hs' => by
        obtain ⟨l, rfl, -⟩ := hsnapl s hs'
        exact ⟨trivial, trivial, trivial⟩) 0)
      (fun x hx s hs' => by
        obtain ⟨l, rfl, hl⟩ := hsnapl s hs'
        intro hm
        have : x = l := by simpa [LeafSrc.ids] using hm
        exact G.snap_ne_new hx hl this)
      hfitj hrelS h
  have hgnot : ∀ y ∈ gs ++ lds', y ∉ f.ids := fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact G.gep_notK (hgs y hy)
    · exact G.ld_notK (hls y hy)
  have hsl₂ : ∀ p ∈ m.slots, ea[p.1]? = e'[p.1]? := fun p hp =>
    hea' _ (fun hx => G.new_ne_slot (Spec.new_of hgs hls hx)
      (List.mem_map_of_mem (f := (·.1)) hp) rfl)
  refine .inl ⟨[.agg vsj], e.insert v (.agg vsj), ea, w, writeLeaves st' b₀ 0 us, st,
    InjW.le_refl w, hst, hbd, ?_, hrest⟩
  refine inv_next0 G hb hs hinv (InjW.le_refl w) hstw ?_
    (noAgg_frame hgnot hea' hinv.noAgg) (point_succ G.hP hb hs hinv.pt hbd) hslots₂ ?_ hsl₂ ?_
    (fun l hl => hea' l (fun hx => G.snap_ne_new (Spec.new_of hgs hls hx) hl rfl)) ?_ ?_ ?_ ?_
  · refine envM_insert_in (envM_frame (X := gs ++ lds') (fun g hg k hk =>
      G.new_ne_ren (Spec.new_of hgs hls hg) (mem_keys0.mp hk).1) hea' hinv.env) ?_
    rw [G.rn_agg hvD, hea' v (fun hg => hgnot v hg (aggDefs_ids hvD))]
    exact hinv.noAgg v hvD
  · intro y hy
    have hvy : v ≠ y := fun hh => hy (by simp [hh])
    rw [insert_get_ne' hvy]
  · intro a₂ d₂ sl₂ b₂' hlk₂ hso₂ hdom₂ hep₂
    obtain ⟨d₃, -, hsT⟩ := G.slotOf_slots (a₂, sl₂) (Steps.mem_of_lookup hso₂)
    have hne₂ : sl₂ ≠ sl := by
      intro hh₂
      rw [hh₂] at hso₂
      have haa := lookup_inj G.slotOf_nodup hso₂ hso
      exact hnotdom (haa ▸ hdom₂)
    exact hbne b₂' (hother (sl₂, d₃.ty) (Steps.mem_of_lookup hsT) hne₂ b₂' hep₂)
  · intro a₂ d₂ hlk₂ hdom₂ ha₂
    have haa : a₂ = v := by simpa using ha₂
    rw [haa, hlkv] at hlk₂
    cases hlk₂
    rw [haa]
    exact ⟨vsj, b, k, vs, by rw [insert_get]; simp, hfitj, stmtAt_of_hblock hb hs (by simp), hdom,
      by rw [insert_get_ne' hav]; exact hea, hvj⟩
  · intro a₂ d₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
    have haa : a₂ = v := by simpa using ha₂
    rw [haa, hso] at hso₂
    have hsl₃ : sl = sl₂ := Option.some.inj hso₂
    rw [haa, ← hsl₃]
    refine ⟨b₀, us, .agg vsj, ?_, by rw [insert_get]; simp, hrel, hcells⟩
    rw [hea' sl (fun hm => G.new_ne_slot (Spec.new_of hgs hls hm)
      (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hsl)) rfl)]
    exact hep
  · intro x l' hl' hdom' hx
    have hxv : x = v := by simpa using hx
    rw [hxv, G.views_agg hvD] at hl'
    cases hl'
  · intro r₂ T₂ ad₂ pairs₂ hlk₂ hsn₂ hdom₂ hr₂
    have hrr : r₂ = v := by simpa using hr₂
    rw [hrr, hlkv] at hlk₂
    cases hlk₂

end view

end Fe.Sonatina.Stage3.Place.MemLeg
