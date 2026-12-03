import Fe.Sonatina.Stage3.Steps.MemLegSlot

/-!
# `agg.make` (`s3/memleg2a`)

Without a slot the output has nothing; with one it runs the window of the aggregate's leaves
(`copyWin_run`): each leaf is stored from its operand, or copied from the slot of an aggregate
operand that is an `extract_value` (`aggSrcs`).  The input makes the aggregate of the values of its
operands, which the output's window reads through the renaming: `EnvM` relates them.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

section make

variable {snap : Bool}

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps lds : List Nat}

/-- A type with leaves is no object reference (an aggregate or a value type). -/
theorem aggLeaves_isObjRef {structs : List (String × List Ty)} {fuel : Nat} {T : Ty}
    {ls : List Leaf} (h : aggLeaves structs fuel T = some ls) : Ty.isObjRef T = false := by
  cases T <;> cases fuel <;> simp_all [aggLeaves, Ty.value, Ty.isObjRef, Ty.fieldTys]

theorem args_aggMake (T : Ty) (args : List AggArg) :
    (HInst.aggMake T args).args = args.filterMap AggArg.operand? := by
  simp [HInst.args, HInst.skel, Inst.args]

theorem ops_aggMake (T : Ty) (args : List AggArg) :
    (HInst.aggMake T args).ops = args.filterMap AggArg.operand? := by
  simp [HInst.ops]

/-- The fields of an `agg.make` the check accepts evaluate, and fit their types. -/
theorem args_eval {e : HEnv} {rec : Nat → Ty → Except String (List LeafSrc)} :
    ∀ (args : List AggArg) (fs : List Ty) (ss : List (List LeafSrc)),
      (args.zip fs).mapM (fun p : AggArg × Ty => fieldSrcs c.structs f.decls rec p.1 p.2) = .ok ss →
      args.length = fs.length → (∀ o ∈ args.filterMap AggArg.operand?, OperandOk f c.structs e o) →
      ∃ vs, args.mapM (H.evalAggArg c e) = some vs ∧ H.Val.fitsEach c.structs vs fs = true
  | [], fs, ss, hm, hl, hok => by
    cases fs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons => simp at hl
  | a :: args, fs, ss, hm, hl, hok => by
    cases fs with
    | nil => simp at hl
    | cons G fs₁ =>
      rw [List.zip_cons_cons] at hm
      obtain ⟨s₀, ss₁, hs₀, hrest, -⟩ := (mapM_ok_cons _ _ _ _).mp hm
      obtain ⟨vs₁, hvs₁, hfe₁⟩ := args_eval args fs₁ ss₁ hrest (by simpa using hl)
        (fun o ho => hok o (by
          obtain ⟨x, hx, hxo⟩ := List.mem_filterMap.mp ho
          exact List.mem_filterMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxo⟩))
      have hhead : ∃ v₀, H.evalAggArg c e a = some v₀ ∧ v₀.fitsIn c.structs G = true := by
        rcases fieldSrcs_inv hs₀ with ⟨zT, rfl, rfl, hvz, hht, hzc⟩ | ⟨o, rfl, hvG, hao, -⟩ |
            ⟨y, rfl, hvG, hdl, -⟩
        · obtain ⟨z, hz⟩ := Ty.hType_zeroOf c.structs sizeFuel zT hht
          have hobj : Ty.isObjRef zT = false := by
            rcases hzc with ⟨hl, -⟩ | ⟨l, ls, hl, -⟩ <;> exact aggLeaves_isObjRef hl
          exact ⟨z, H.evalAggArg_zero_of hvz hobj hz, H.Val.zeroOf_fitsIn c.structs sizeFuel zT z hz⟩
        · obtain ⟨val, hval, hty⟩ := hok o (List.mem_filterMap.mpr
            ⟨.op o, List.mem_cons_self .., rfl⟩)
          refine ⟨val, hval, ?_⟩
          cases o with
          | var x =>
            simp only [argOk, decide_eq_true_eq] at hao
            exact hty x G rfl (decl_of_lookup hao)
          | imm bb nn =>
            simp only [H.evalOp, Option.some.injEq] at hval
            subst hval
            exact hao
        · obtain ⟨val, hval, hty⟩ := hok (.var y) (List.mem_filterMap.mpr
            ⟨.op (.var y), List.mem_cons_self .., rfl⟩)
          exact ⟨val, hval, hty y G rfl (decl_of_lookup hdl)⟩
      obtain ⟨v₀, hv₀, hf₀⟩ := hhead
      exact ⟨v₀ :: vs₁, by rw [List.mapM_cons, hv₀, hvs₁]; rfl, by simp [H.Val.fitsEach, hf₀, hfe₁]⟩

/-- What the input's `agg.make` of the tier does: the aggregate of its operands' values. -/
theorem make_input (G : Spec c.structs f f' m geps lds) {b k : Nat} {blk : HBlock} {a : Nat}
    {T : Ty} {args : List AggArg} {srcs : List LeafSrc} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(a, T)], .aggMake T args⟩)
    (hD : (aggDefs f).lookup a = some (.make T args))
    (hsrc : aggSrcs c.structs f.decls (aggDefs f) m snap sizeFuel a T = .ok srcs) {w : InjW}
    {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st) :
    ∃ vs, args.mapM (H.evalAggArg c e) = some vs ∧ (H.Val.agg vs).fitsIn c.structs T = true ∧
      HStep c I e st ⟨[(a, T)], .aggMake T args⟩ (.ok [.agg vs] st) ∧
      H.bindVals c.structs e [(a, T)] [.agg vs] = some (e.insert a (.agg vs)) := by
  have h63 : aggSrcs c.structs f.decls (aggDefs f) m snap (63 + 1) a T = .ok srcs := hsrc
  obtain ⟨-, hh, fs, ss, hft, hlen, hm, -⟩ := aggSrcs_make_inv h63 hD
  have hops : ∀ o ∈ args.filterMap AggArg.operand?, OperandOk f c.structs e o := by
    have := stmt_uses G.hP hb hinv.reach hs hinv.pt
    intro o ho
    exact this o (by rw [args_aggMake]; exact ho)
  obtain ⟨vs, hvs, hfe⟩ := args_eval args fs ss hm hlen hops
  have hf := agg_fitsIn hft hfe
  exact ⟨vs, hvs, hf, .ok (stepInst_aggMake c I e st hvs hh hf), bindVals_one hf⟩

/-- What the sources of an `agg.make` give: every one can be read, and what the window reads is
    related to the leaves of the aggregate. -/
theorem makeSrcs_sound (G : Spec c.structs f f' m geps lds) {b k : Nat} {blk : HBlock} {a : Nat}
    {T : Ty} {args : List AggArg} {srcs : List LeafSrc} {vs : List H.Val}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some ⟨[(a, T)], .aggMake T args⟩)
    (hD : (aggDefs f).lookup a = some (.make T args))
    (hsrc : aggSrcs c.structs f.decls (aggDefs f) m snap sizeFuel a T = .ok srcs) {w : InjW}
    {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st)
    (hvs : args.mapM (H.evalAggArg c e) = some vs)
    (hf : (H.Val.agg vs).fitsIn c.structs T = true) :
    (∀ s ∈ srcs, SrcPre (m.rn) e' st' s) ∧
      ∀ us, List.Forall₂ (SrcAt (m.rn) e' st') srcs us →
        ValsRel w.inj us (H.Val.agg vs).leaves := by
  have h63 : aggSrcs c.structs f.decls (aggDefs f) m snap (63 + 1) a T = .ok srcs := hsrc
  obtain ⟨-, -, fs, ss, hft, hlen, hm, rfl⟩ := aggSrcs_make_inv h63 hD
  have hfe : H.Val.fitsEach c.structs vs fs = true := by
    rwa [H.Val.fitsIn_agg_of_fieldTys hft] at hf
  obtain ⟨hpre, hrel⟩ := fields_sound G rfl hinv
    (fun y F' srcs' h' hd' => aggSrcs_sound G rfl hb hinv 63 y F' srcs' h' hd')
    args fs vs ss hvs hfe hm (aggDefs_keys hD)
    (fun o ho y hy _ => ops_domAt G.hP hb hinv.reach hs o
      (by rw [args_aggMake]; exact ho) y (Operand.eq_var_of_mem_ids hy))
    (fun y dd hy hlk => by
      exact ops_domAt G.hP hb hinv.reach hs (.var y)
        (by rw [args_aggMake]; exact List.mem_filterMap.mpr ⟨.op (.var y), hy, rfl⟩) y rfl)
  exact ⟨hpre, fun us hus => by rw [H.Val.leaves_agg]; exact hrel us hus⟩

/-- The invariant's facts for the new `agg.make` result, once it is bound. -/
theorem make_virt_at (G : Spec structs f f' m geps lds) {b k : Nat} {blk : HBlock} {a : Nat}
    {T : Ty} {args : List AggArg} {vs : List H.Val} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(a, T)], .aggMake T args⟩) {w : InjW}
    {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st)
    (hvs : args.mapM (H.evalAggArg c e) = some vs)
    (hf : (H.Val.agg vs).fitsIn c.structs T = true) :
    VirtAt c f (e.insert a (.agg vs)) a (.make T args) := by
  have hopsd := ops_domAt G.hP hb hinv.reach hs
  have hopsd' : ∀ o ∈ args.filterMap AggArg.operand?, ∀ x, o = .var x →
      DomAt f.skel f.dom b k x := fun o ho x hox =>
    hopsd o (by rw [args_aggMake]; exact ho) x hox
  have hSa : StmtAt f.skel b k a := stmtAt_of_hblock hb hs (by simp)
  have hnot : ∀ o ∈ args.filterMap AggArg.operand?, ∀ x ∈ o.ids, e[x]? = (e.insert a (.agg vs))[x]? := by
    intro o ho x hx
    have hxo : o = .var x := by
      cases o with
      | var y =>
        have hxy : x = y := by simpa [Operand.ids] using hx
        rw [hxy]
      | imm bb nn => simp [Operand.ids] at hx
    have hax : a ≠ x := by
      intro hax
      subst hax
      exact Before.irrefl ((domAt_stmt (uniqueDefs_of G.hP) hSa).mp (hopsd' o ho a hxo))
    rw [insert_get_ne' hax]
  refine ⟨vs, b, k, by simp, ?_, hf, hSa, hopsd'⟩
  rw [mapM_evalAggArg_agree (e := e) (fun o ho x hx => (hnot o ho x hx).symm)]
  exact hvs

end make

/-! ## The ids a window defines -/

section ids

variable {c : H.Ctx} {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
  {geps lds : List Nat}

theorem forall₂_fits_scalar_leaf : ∀ {us : List H.Val} {ls : List Leaf},
    List.Forall₂ (fun (u : H.Val) (l : Leaf) => u.fits l.ty = true) us ls →
      ∀ x ∈ us, x.isScalar = true
  | _, _, .nil, x, hx => by simp at hx
  | _, _, .cons h hs, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact H.Val.isScalar_of_fits h
    · exact forall₂_fits_scalar_leaf hs x hx

theorem Spec.new_of {gs lds' : List Nat} (hgs : ∀ g ∈ gs, g ∈ geps) (hls : ∀ x ∈ lds', x ∈ lds)
    {x : Nat} (hx : x ∈ gs ++ lds') : x ∈ geps ++ lds := by
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ (hgs x h)
  · exact List.mem_append_right _ (hls x h)

theorem Spec.new_ne_slot (G : Spec structs f f' m geps lds) {x sl : Nat} (hx : x ∈ geps ++ lds)
    (hs : sl ∈ m.slots.map (·.1)) : x ≠ sl := by
  rcases List.mem_append.mp hx with h | h
  · exact G.gep_ne_slot h hs
  · exact G.ld_ne_slot h hs

theorem Spec.new_ne_ren (G : Spec structs f f' m geps lds) {x y : Nat} (hx : x ∈ geps ++ lds)
    (hy : y ∈ f.ids) : m.rn y ≠ x := by
  rcases List.mem_append.mp hx with h | h
  · exact G.ren_ne_gep hy h
  · exact G.ren_ne_ld hy h

/-- A new id is not read by a source of a window. -/
theorem Spec.src_fresh (G : Spec structs f f' m geps lds) {srcs : List LeafSrc}
    (hok : ∀ s ∈ srcs, s.Ok structs ∧ (∀ o, s = .op o → ∀ y ∈ o.ids, y ∈ f.ids) ∧
      (∀ sl sT k leaf, s = .slot sl sT k leaf → ∃ y d, (aggDefs f).lookup y = some d ∧
        (∀ T args, d ≠ .make T args) ∧
        m.slotOf.lookup y = some sl ∧ m.slots.lookup sl = some sT) ∧
      ∀ l, s = .snap l → l ∈ m.snapIds)
    {x : Nat} (hx : x ∈ geps ++ lds) {s : LeafSrc} (hs : s ∈ srcs) :
    x ∉ s.ids (m.rn) := by
  cases s with
  | op o =>
    cases o with
    | var y =>
      intro hm
      have hy : y ∈ f.ids := (hok _ hs).2.1 (.var y) rfl y (by simp [Operand.ids])
      have : x = m.rn y := by simpa [LeafSrc.ids, renOp, Operand.ids] using hm
      exact G.new_ne_ren hx hy this.symm
    | imm b n => simp [LeafSrc.ids, renOp, Operand.ids]
  | slot sl sT k leaf =>
    intro hm
    have : x = sl := by simpa [LeafSrc.ids] using hm
    obtain ⟨y, d, -, -, -, hsl⟩ := (hok _ hs).2.2.1 sl sT k leaf rfl
    exact G.new_ne_slot hx (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hsl)) this
  | snap l =>
    intro hm
    have : x = l := by simpa [LeafSrc.ids] using hm
    exact G.snap_ne_new hx ((hok _ hs).2.2.2 l rfl) this
  | zeroHead n ty => simp [LeafSrc.ids]
  | zeroTail ty => simp [LeafSrc.ids]

end ids

section make2

variable {snap : Bool}

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps lds : List Nat}

/-- `agg.make` of the tier with no slot: the output runs nothing. -/
theorem make_virt (G : Spec c.structs f f' m geps lds) {C' C : CallRel (HLang c I)} {b k : Nat}
    {blk : HBlock} {a : Nat} {T : Ty} {args : List AggArg} {srcs : List LeafSrc}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some ⟨[(a, T)], .aggMake T args⟩)
    (hD : (aggDefs f).lookup a = some (.make T args))
    (hsrc : aggSrcs c.structs f.decls (aggDefs f) m snap sizeFuel a T = .ok srcs)
    (hso : m.slotOf.lookup a = none) {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w b k e' e st' st) {body' : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[(a, T)], .aggMake T args⟩ w e st body' o' := by
  obtain ⟨vs, hvs, hf, hst, hbd⟩ := make_input (I := I) G hb hs hD hsrc hinv
  have haD : a ∈ (aggDefs f).map (·.1) := List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hD)
  refine .inl ⟨[.agg vs], e.insert a (.agg vs), e', w, st', st, InjW.le_refl w, hst, hbd, ?_, h⟩
  refine inv_next0 G hb hs hinv (InjW.le_refl w) hinv.stw ?_ hinv.noAgg
    (point_succ G.hP hb hs hinv.pt hbd) hinv.slots ?_ (fun _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
  · refine envM_insert_in hinv.env ?_
    rw [G.rn_agg haD]
    exact hinv.noAgg a haD
  · intro x hx
    have hax : a ≠ x := fun h => hx (by simp [h])
    rw [insert_get]
    simp [hax]
  · intro a' d' hlk' hdom ha'
    have haa : a' = a := by simpa using ha'
    rw [haa, hD] at hlk'
    cases hlk'
    rw [haa]
    exact make_virt_at G hb hs hinv hvs hf
  · intro a' d' sl hlk' hso' hdom ha'
    have haa : a' = a := by simpa using ha'
    rw [haa, hso] at hso'
    cases hso'
  · intro x l hl hdom hx
    have hxa : x = a := by simpa using hx
    rw [hxa, G.views_agg haD] at hl
    cases hl
  · intro r T' addr pairs hlk' hsn hdom hr
    have hra : r = a := by simpa using hr
    rw [hra, hD] at hlk'
    cases hlk'

/-- `agg.make` of the tier with a slot: the output runs the window of its leaves into it. -/
theorem make_slot (G : Spec c.structs f f' m geps lds) {C' C : CallRel (HLang c I)} {b k : Nat}
    {blk : HBlock} {a : Nat} {T : Ty} {args : List AggArg} {srcs : List LeafSrc} {sl : Nat}
    {ls : List Leaf} {gs lds' : List Nat} {body' body'' : List HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some ⟨[(a, T)], .aggMake T args⟩)
    (hD : (aggDefs f).lookup a = some (.make T args))
    (hsrc : aggSrcs c.structs f.decls (aggDefs f) m snap sizeFuel a T = .ok srcs)
    (hso : m.slotOf.lookup a = some sl) (hsl : m.slots.lookup sl = some T)
    (hlay : aggLayout c.structs T = some ls)
    (hw : copyWin T (.var sl) (m.rn) ls srcs body' = some (gs, lds', body''))
    (hgs : ∀ g ∈ gs, g ∈ geps) (hls : ∀ x ∈ lds', x ∈ lds) {w : InjW} {e' e : HEnv}
    {st' st : H.State} (hinv : Inv c f m w b k e' e st' st) {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[(a, T)], .aggMake T args⟩ w e st body'' o' := by
  obtain ⟨vs, hvs, hf, hst, hbd⟩ := make_input (I := I) G hb hs hD hsrc hinv
  obtain ⟨hpre, hrelS⟩ := makeSrcs_sound G hb hs hD hsrc hinv hvs hf
  obtain ⟨b₀, blk₀, n, hep, hbl, hn, hsz, hbs, hlt, hum, hpr, hdist⟩ :=
    hinv.slots (sl, T) (Steps.mem_of_lookup hsl)
  obtain ⟨-, -, -, hne, hsize, hlk⟩ := aggLayout_spec hlay
  have hn' : n = 32 * ls.length := by
    have h1 : H.sizeOf c.structs sizeFuel T = some n := hn
    rw [hsize] at h1
    exact (Option.some.inj h1).symm
  obtain ⟨hb₀, hbk⟩ := Array.getElem?_eq_some_iff.mp hbl
  have hok := aggSrcs_ok (ids := f.ids) (fun a' T' args' hD' => aggDefs_keys hD') sizeFuel a T
    srcs hsrc
  have hslid : sl ∈ m.slots.map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hsl)
  have hdisj : ∀ s ∈ srcs, SrcDisj b₀ e' s := by
    intro s hs'
    cases s with
    | op o => trivial
    | snap l => trivial
    | zeroHead n ty => trivial
    | zeroTail ty => trivial
    | slot sl' sT k' leaf =>
      intro b' hb' hbb
      rw [hbb] at hb'
      obtain ⟨y, d₀, hyD, hnm, hyso, hysl⟩ := (hok _ hs').2.2.1 sl' sT k' leaf rfl
      obtain ⟨b₁, -, -, hep₁, -, -, -, -, -, -, -, hdist₁⟩ :=
        hinv.slots (sl', sT) (Steps.mem_of_lookup hysl)
      have hep₁' : e'[sl']? = some (.ptr b₁ 0) := hep₁
      rw [hb'] at hep₁'
      have hb1 : b₀ = b₁ := by simpa using hep₁'
      have hsl' : sl = sl' := hdist₁ (sl, T) (Steps.mem_of_lookup hsl)
        (by show e'[sl]? = _; rw [hep, hb1])
      rw [← hsl'] at hyso
      have hya : y = a := lookup_inj G.slotOf_nodup hyso hso
      rw [hya, hD] at hyD
      cases hyD
      exact hnm T args rfl
  have hdis : ∀ g ∈ gs, g ∉ lds' := fun g hg hm => G.ld_ne_gep (hls _ hm) (hgs g hg) rfl
  have hfr : ∀ x ∈ gs ++ lds', x ∉ (Operand.var sl).ids ∧
      ∀ s ∈ srcs, x ∉ s.ids (m.rn) := by
    intro x hx
    have hxn := Spec.new_of hgs hls hx
    refine ⟨fun hm => ?_, fun s hs' => G.src_fresh hok hxn hs'⟩
    have : x = sl := by simpa [Operand.ids] using hm
    exact G.new_ne_slot hxn hslid this
  obtain ⟨us, ea, hfit'', hsrc'', hea, hrest⟩ := copyWin_run (c := c) (I := I) (C := C')
    (T := T) (dst := .var sl) (ren := m.rn) (d := b₀) (off := 0) ls srcs 0 body' gs
    lds' body'' e' st' blk₀ o' hw (by simpa [H.evalOp] using hep)
    (fun i l hl => by rw [Nat.zero_add]; exact hlk i l hl)
    (SrcsPre.of_forall (d := b₀) (off := 0) (fun s hs' => ⟨(hok s hs').1, hpre s hs', hdisj s hs'⟩) 0)
    hbl (by omega) (by omega) hfr hdis h
  have hrel := hrelS us hsrc''
  have hlen : us.length = ls.length := hfit''.length_eq
  obtain ⟨v₀, vs₀, rfl⟩ : ∃ v₀ vs₀, us = v₀ :: vs₀ := by
    cases us with
    | nil =>
      exfalso
      apply hne
      cases ls with
      | nil => rfl
      | cons x xs => simp at hlen
    | cons v vs => exact ⟨v, vs, rfl⟩
  simp only [Nat.mul_zero, Nat.zero_add] at hrest
  have hsc : ∀ x ∈ v₀ :: vs₀, x.isScalar = true := forall₂_fits_scalar_leaf hfit''
  have hstw : StRelW w (writeLeaves st' b₀ 0 (v₀ :: vs₀)) st :=
    writeLeaves_private hinv.stw hum hpr 0 v₀ vs₀ hsc
  have hgnot : ∀ x ∈ gs ++ lds', x ∉ f.ids := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact G.gep_notK (hgs x hx)
    · exact G.ld_notK (hls x hx)
  have haD : a ∈ (aggDefs f).map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hD)
  have hsl' : ∀ p ∈ m.slots, ea[p.1]? = e'[p.1]? := fun p hp =>
    hea _ (fun hx => G.new_ne_slot (Spec.new_of hgs hls hx)
      (List.mem_map_of_mem (f := (·.1)) hp) rfl)
  have hblk : ∀ (b₂ : Nat) (blk₂ : H.MemBlock), st'.blocks[b₂]? = some blk₂ →
      ∃ blk₃ : H.MemBlock, (writeLeaves st' b₀ 0 (v₀ :: vs₀)).blocks[b₂]? = some blk₃ ∧
        blk₃.size = blk₂.size ∧ blk₃.bytes.size = blk₂.bytes.size :=
    fun _ _ h₂ => writeLeaves_size_get (b := b₀) st' 0 hsc h₂
  have hinv₁ : Inv c f m w b (k + 1) ea (e.insert a (.agg vs)) (writeLeaves st' b₀ 0 (v₀ :: vs₀))
      st := by
    refine inv_next0 G hb hs hinv (InjW.le_refl w) hstw ?_
      (noAgg_frame hgnot hea hinv.noAgg) (point_succ G.hP hb hs hinv.pt hbd)
      (slots_frame hinv.slots hsl' hblk) ?_ hsl' ?_
      (fun l hl => hea l (fun hx => G.snap_ne_new (Spec.new_of hgs hls hx) hl rfl)) ?_ ?_ ?_ ?_
    · refine envM_insert_in (envM_frame (X := gs ++ lds') (fun g hg k hk => G.new_ne_ren (Spec.new_of hgs hls hg) (mem_keys0.mp hk).1) hea
        hinv.env) ?_
      rw [G.rn_agg haD, hea a (fun hg => hgnot a hg (aggDefs_ids haD))]
      exact hinv.noAgg a haD
    · intro x hx
      have hax : a ≠ x := fun h => hx (by simp [h])
      rw [insert_get]
      simp [hax]
    · intro a₂ d₂ sl₂ b₂' hlk₂ hso₂ hdom₂ hep₂
      have hne₂ : b₂' ≠ b₀ := by
        intro hbb
        obtain ⟨d₃, -, hsT⟩ := G.slotOf_slots (a₂, sl₂) (Steps.mem_of_lookup hso₂)
        have hsl₂ : sl₂ = sl :=
          hdist (sl₂, d₃.ty) (Steps.mem_of_lookup hsT) (by show e'[sl₂]? = _; rw [hep₂, hbb])
        rw [hsl₂] at hso₂
        have haa := lookup_inj G.slotOf_nodup hso₂ hso
        have hd : DomAt f.skel f.dom b k a := by rw [← haa]; exact hdom₂
        exact domAt_not_dst G.hP hb hs hd (by simp)
      exact writeLeaves_blocks_ne st' hne₂ 0 v₀ vs₀ hsc
    · intro a₂ d₂ hlk₂ hdom₂ ha₂
      have haa : a₂ = a := by simpa using ha₂
      rw [haa, hD] at hlk₂
      cases hlk₂
      rw [haa]
      exact make_virt_at G hb hs hinv hvs hf
    · intro a₂ d₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
      have haa : a₂ = a := by simpa using ha₂
      rw [haa, hso] at hso₂
      have hsl₂ : sl = sl₂ := Option.some.inj hso₂
      rw [haa, ← hsl₂]
      refine ⟨b₀, v₀ :: vs₀, .agg vs, ?_, by rw [insert_get]; simp, hrel, ?_⟩
      · rw [hea sl (fun hg => G.new_ne_slot (Spec.new_of hgs hls hg) hslid rfl)]
        exact hep
      · intro j hj
        have hsz₂ : 0 + 32 * (v₀ :: vs₀).length ≤ st'.blocks[b₀].bytes.size := by
          rw [hbk, hbs, hlen, hn']
          omega
        have := cellsAt_writeLeaves st' hb₀ v₀ vs₀ hsc hsz₂ hj
        rwa [Nat.zero_add] at this
    · intro x l hl hdom hx
      have hxa : x = a := by simpa using hx
      rw [hxa, G.views_agg haD] at hl
      cases hl
    · intro r T' addr pairs hlk' hsn hdom hr
      have hra : r = a := by simpa using hr
      rw [hra, hD] at hlk'
      cases hlk'
  exact .inl ⟨[.agg vs], e.insert a (.agg vs), ea, w, writeLeaves st' b₀ 0 (v₀ :: vs₀), st,
    InjW.le_refl w, hst, hbd, hinv₁, hrest⟩

end make2

end Fe.Sonatina.Stage3.Place.MemLeg
