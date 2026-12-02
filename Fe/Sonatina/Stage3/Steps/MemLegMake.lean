import Fe.Sonatina.Stage3.Steps.MemLegSim

/-!
# `agg.make` (`s3/memleg`)

Without a slot the output has nothing; with one it stores the fields (`storeAll_run`).  The input
makes the aggregate of the values of its operands, which the output's window read through the
renaming: `EnvM` relates them.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-! ## Helpers -/

theorem filterMap_operand_op : ∀ (os : List Operand),
    (os.map AggArg.op).filterMap AggArg.operand? = os
  | [] => rfl
  | o :: os => by
    have h : AggArg.operand? (AggArg.op o) = some o := rfl
    rw [List.map_cons, List.filterMap_cons, h]
    exact congrArg (o :: ·) (filterMap_operand_op os)

theorem args_aggMake (T : Ty) (os : List Operand) :
    (HInst.aggMake T (os.map AggArg.op)).args = os := by
  simp only [HInst.args, HInst.skel, Inst.args]
  exact filterMap_operand_op os

theorem ops_aggMake (T : Ty) (os : List Operand) :
    (HInst.aggMake T (os.map AggArg.op)).ops = os := by
  simp only [HInst.ops]
  exact filterMap_operand_op os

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

theorem mapM_of_some {α β : Type} {g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, g a = some b) → ∃ bs, l.mapM g = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, hbs⟩ := mapM_of_some (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: bs, by rw [List.mapM_cons, hb, hbs]; rfl⟩

theorem fitsEach_of_ok {structs : List (String × List Ty)} {f : HFunc} {e : HEnv} :
    ∀ (os : List Operand) (fs : List Ty) (vs : List H.Val), os.length = fs.length →
      (∀ p ∈ os.zip fs, argOk structs f.decls p.2 p.1 = true) →
      (∀ o ∈ os, OperandOk f structs e o) → os.mapM (H.evalOp e) = some vs →
      H.Val.fitsEach structs vs fs = true
  | [], [], vs, _, _, _, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm; rfl
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | o :: os, τ :: fs, vs, hl, harg, hok, hm => by
    rw [List.mapM_cons] at hm
    rcases hv : H.evalOp e o with _ | v
    · rw [hv] at hm; simp at hm
    rcases hvs : os.mapM (H.evalOp e) with _ | vs'
    · rw [hv, hvs] at hm; simp at hm
    rw [hv, hvs] at hm
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
    subst hm
    simp only [H.Val.fitsEach, Bool.and_eq_true]
    refine ⟨?_, fitsEach_of_ok os fs vs' (by simpa using hl)
      (fun p hp => harg p (List.mem_cons_of_mem _ hp))
      (fun o' ho => hok o' (List.mem_cons_of_mem _ ho)) hvs⟩
    have ha := harg (o, τ) (List.mem_cons_self ..)
    obtain ⟨val, hval, hty⟩ := hok o (List.mem_cons_self ..)
    rw [hv] at hval
    cases hval
    cases o with
    | var x =>
      simp only [argOk, decide_eq_true_eq] at ha
      exact hty x τ rfl (decl_of_lookup ha)
    | imm bb nn =>
      simp only [H.evalOp, Option.some.injEq] at hv
      subst hv
      exact ha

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
    {geps : List Nat} (G : Spec structs f f' m geps) {a : Nat}
    (ha : a ∈ (aggTable f).map (·.1)) : m.ren.lookup a = none :=
  S11a.lookup_eq_none (fun p hp hpa =>
    (List.nodup_append.mp G.D_nodup).2.2 a ha p.1 (List.mem_map_of_mem hp) hpa.symm)

section make

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps : List Nat}

/-- What the input's `agg.make` of the tier does: the aggregate of its operands' values. -/
theorem make_input (G : Spec structs f f' m geps) (hc : c.structs = structs) {b k : Nat}
    {blk : HBlock} {a : Nat} {T : Ty} {os : List Operand} {fs : List Ty}
    (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(a, T)], .aggMake T (os.map AggArg.op)⟩)
    (hmk : makeOk structs f.decls T os = some fs) {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w b k e' e st' st) :
    ∃ vs, os.mapM (H.evalOp e) = some vs ∧ (H.Val.agg vs).fitsIn c.structs T = true ∧
      HStep c I e st ⟨[(a, T)], .aggMake T (os.map AggArg.op)⟩ (.ok [.agg vs] st) ∧
      H.bindVals c.structs e [(a, T)] [.agg vs] = some (e.insert a (.agg vs)) := by
  subst hc
  obtain ⟨hlen, hargok⟩ := (makeOk_spec hmk).2
  obtain ⟨hfld, -, -, -, hht, -, -⟩ := aggFields_spec (makeOk_spec hmk).1
  have hops : ∀ o ∈ os, OperandOk f c.structs e o := by
    have := stmt_uses G.hP hb hinv.reach hs hinv.pt
    intro o ho
    exact this o (by rw [args_aggMake]; exact ho)
  obtain ⟨vs, hvs⟩ := mapM_of_some (g := H.evalOp e) (fun o ho => (hops o ho).imp fun v hv => hv.1)
  have hfe := fitsEach_of_ok os fs vs hlen hargok hops hvs
  have hf := agg_fitsIn hfld hfe
  exact ⟨vs, hvs, hf, .ok (stepInst_aggMake c I e st hvs hht hf), bindVals_one hf⟩

/-- The invariant's facts for the new `agg.make` result, once it is bound. -/
theorem make_virt_at (G : Spec structs f f' m geps) {b k : Nat} {blk : HBlock} {a : Nat}
    {T : Ty} {os : List Operand} {vs : List H.Val} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(a, T)], .aggMake T (os.map AggArg.op)⟩) {w : InjW}
    {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st)
    (hvs : os.mapM (H.evalOp e) = some vs) (hf : (H.Val.agg vs).fitsIn c.structs T = true) :
    VirtAt c f (e.insert a (.agg vs)) a T os := by
  have hopsd := ops_domAt G.hP hb hinv.reach hs
  have hopsd' : ∀ o ∈ os, ∀ x, o = .var x → DomAt f.skel f.dom b k x := fun o ho x hox =>
    hopsd o (by rw [args_aggMake]; exact ho) x hox
  have hSa : StmtAt f.skel b k a := stmtAt_of_hblock hb hs (by simp)
  have hnot : ∀ o ∈ os, a ∉ o.ids := by
    intro o ho hao
    have hxo : o = .var a := by
      cases o with
      | var y =>
        have hxy : a = y := by simpa [Operand.ids] using hao
        rw [hxy]
      | imm bb nn => simp [Operand.ids] at hao
    exact Before.irrefl ((domAt_stmt (uniqueDefs_of G.hP) hSa).mp (hopsd' o ho a hxo))
  refine ⟨vs, b, k, by simp, ?_, hf, hSa, hopsd'⟩
  rw [mapM_evalOp_insert_ne e _ hnot]
  exact hvs

/-- `agg.make` of the tier with no slot: the output runs nothing. -/
theorem make_virt (G : Spec structs f f' m geps) (hc : c.structs = structs)
    {C' C : CallRel (HLang c I)} {b k : Nat} {blk : HBlock} {s : HStmt} {a : Nat} {T : Ty}
    {args : List AggArg} {os : List Operand} {fs : List Ty} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) (hcl : classify s = .make a T args)
    (hlk : (aggTable f).lookup a = some (T, os)) (hargs : args = os.map AggArg.op)
    (hmk : makeOk structs f.decls T os = some fs) (hso : m.slotOf.lookup a = none)
    {w : InjW} {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st)
    {body' : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k s w e st body' o' := by
  obtain rfl := classify_make hcl
  subst hargs
  obtain ⟨vs, hvs, hf, hst, hbd⟩ := make_input (I := I) G hc hb hs hmk hinv
  have haD : a ∈ (aggTable f).map (·.1) := List.mem_map_of_mem (Steps.mem_of_lookup hlk)
  refine .inl ⟨[.agg vs], e.insert a (.agg vs), e', w, st', st, InjW.le_refl w, hst, hbd, ?_, h⟩
  refine inv_next G hb hs hinv (InjW.le_refl w) hinv.stw ?_ hinv.noAgg
    (point_succ G.hP hb hs hinv.pt hbd) hinv.slots ?_ (fun _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ => rfl) ?_ ?_
  · refine envM_insert_in hinv.env ?_
    rw [S11a.renId_none (G.ren_agg haD)]
    exact hinv.noAgg a haD
  · intro x hx
    have hax : a ≠ x := fun h => hx (by simp [h])
    rw [insert_get]
    simp [hax]
  · intro a' T' os' hlk' hdom ha'
    have haa : a' = a := by simpa using ha'
    rw [haa, hlk] at hlk'
    cases hlk'
    rw [haa]
    exact make_virt_at G hb hs hinv hvs hf
  · intro a' T' os' sl hlk' hso' hdom ha'
    have haa : a' = a := by simpa using ha'
    rw [haa, hso] at hso'
    cases hso'

end make

end Fe.Sonatina.Stage3.Place.MemLeg
