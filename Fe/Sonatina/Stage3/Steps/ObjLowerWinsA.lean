import Fe.Sonatina.Stage3.Steps.ObjLowerWins

/-!
# The value-level enum windows of the object lowering (`s3/enumtier`, step 3)

`enum.tag`, `enum.is_variant`, `enum.assert_variant`, `enum.extract` and the unfolded `enum.make`, each as a
`WinRes` lemma against its `Win` constructor.  They touch no memory: the output's statements are `extract_value`s,
casts, a `cmp` and `agg.make`s, which leave the state alone (`PRun`), and the values are related by `VT.enum`.

`winRes_fresh` is the common end of a window whose last result is a fresh value `z` of the output (`EnvT.winFresh`): from
the output's run of the window's statements to `z` (a `PRun` that defines only ids of the window's supply), the input's
step to the value `val`, and `VT` between the two values.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (ops_domAt)

/-! ## Pure runs -/

/-- An instruction that no rule of `HStep` but `ok`, `exit` and `ub` applies to. -/
def _root_.Fe.Sonatina.H.HInst.noAlloc : HInst → Bool
  | .base (.alloca _) | .base (.malloc _) | .objAlloc _ => false
  | _ => true

theorem HStep.eq_of_stepInst {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st st₁ : H.State} {s : HStmt}
    {vs : List H.Val} (hi : H.stepInst c I env st s.inst = .ok vs st₁) (hna : s.inst.noAlloc = true)
    {r : SRes H.Val H.State H.Outcome} (h : HStep c I env st s r) : r = .ok vs st₁ := by
  cases h with
  | ok h' => rw [hi] at h'; cases h'; rfl
  | exit h' => rw [hi] at h'; cases h'
  | ub h' => rw [hi] at h'; cases h'
  | alloca hs => rw [hs] at hna; simp [HInst.noAlloc] at hna
  | objAlloc hs => rw [hs] at hna; simp [HInst.noAlloc] at hna
  | malloc hs => rw [hs] at hna; simp [HInst.noAlloc] at hna
  | exhausted hs => rw [hs] at hna; simp [HInst.noAlloc] at hna

/-- The statements run from `env` to `env₁`, each of them an instruction that leaves the state alone. -/
inductive PRun (c : H.Ctx) (I : ExecutionEnv) (st : H.State) : HEnv → List HStmt → HEnv → Prop
  | nil {env : HEnv} : PRun c I st env [] env
  | cons {env env₁ env₂ : HEnv} {s : HStmt} {ss : List HStmt} {vs : List H.Val}
      (hna : s.inst.noAlloc = true) (hnc : ∀ g as, s.inst ≠ .base (.call g as))
      (hi : H.stepInst c I env st s.inst = .ok vs st) (hb : H.bindVals c.structs env s.dsts vs = some env₁)
      (hr : PRun c I st env₁ ss env₂) : PRun c I st env (s :: ss) env₂

theorem PRun.exec {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State} :
    ∀ {env' : HEnv} {ss : List HStmt} {env₁' : HEnv}, PRun c' I st' env' ss env₁' →
      ∀ {rest : List HStmt} {bo : (HLang c' I).BO}, ExecBodyO (HLang c' I) C' env' (ss ++ rest) st' bo →
        ExecBodyO (HLang c' I) C' env₁' rest st' bo
  | _, _, _, .nil, _, _, h => h
  | _, _, _, .cons hna hnc hi hb hr, rest, bo, h => by
    rcases exec_cons_nocall hnc h with ⟨vs', st₁', env₁'', hst', hbind', hrest⟩ | ⟨x, hst', rfl⟩
    · cases HStep.eq_of_stepInst hi hna hst'
      rw [hb] at hbind'
      cases hbind'
      exact PRun.exec hr hrest
    · cases HStep.eq_of_stepInst hi hna hst'

theorem PRun.agree {c : H.Ctx} {I : ExecutionEnv} {st : H.State} :
    ∀ {env : HEnv} {ss : List HStmt} {env₁ : HEnv}, PRun c I st env ss env₁ →
      ∀ y, y ∉ ss.flatMap (fun s => s.dsts.map (·.1)) → env₁[y]? = env[y]?
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons hna hnc hi hb hr, y, hy => by
    simp only [List.flatMap_cons, List.mem_append, not_or] at hy
    rw [PRun.agree hr y hy.2]
    exact (bindVals_get hb).1 y hy.1

theorem PRun.fit {c : H.Ctx} {I : ExecutionEnv} {st : H.State} :
    ∀ {env : HEnv} {ss : List HStmt} {env₁ : HEnv}, PRun c I st env ss env₁ → EnvFit env → EnvFit env₁
  | _, _, _, .nil, h => h
  | _, _, _, .cons hna hnc hi hb hr, h => PRun.fit hr (bindVals_envFit hb h)


/-! ## Windows that end in a fresh value -/

theorem rn_ne_fresh {cx : Cx} {x y : Nat} (hd : cx.decls.lookup x ≠ none) (hy : cx.FreshP y) :
    cx.rn (.var x) ≠ .var y := by
  intro h
  have h' : S11a.renId cx.ren x = y := by
    simp only [Cx.rn, renOp] at h
    exact Operand.var.inj h
  cases hl : cx.ren.lookup x with
  | none =>
    rw [S11a.renId_none hl] at h'
    subst h'
    exact hd hy.1
  | some z =>
    rw [S11a.renId_some hl] at h'
    exact hy.2.2 (x, z) (mem_of_lookup hl) h'

theorem winRes_fresh {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {s : HStmt} {v : Nat} {Tv : Ty} {rest : List HStmt} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) (hsd : s.dsts = [(v, Tv)]) (hfr : s.inst.isFresh = true)
    {ops : List Operand} {g : GM Operand} {stmts : List HStmt}
    (hg : GenAt (mkCx tb f f') (mkCx tb f f').FreshP v ops g stmts)
    (hopsF : ∀ o ∈ ops, ∀ y, (mkCx tb f f').FreshP y → o ≠ .var y)
    {val : H.Val} (hinp : HStep c I env st s (.ok [val] st)) (hfit : val.fitsIn c.structs Tv = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env') (hff : st'.FragFit)
    (hS : StP st' st)
    (hgen : ∀ zs z, GM.run g zs = .ok (.var z, stmts, []) → zs.Nodup → (∀ o ∈ ops, ∀ y ∈ zs, o ≠ .var y) →
      ∃ env₁' v', PRun c' I st' env' stmts env₁' ∧ (∀ s ∈ stmts, ∀ d ∈ s.dsts, d.1 ∈ zs) ∧ env₁'[z]? = some v' ∧
        VT c' c tb.em tb.les Tv v' val)
    (hrun : ExecBodyO (HLang c' I) C' env' (stmts ++ rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [s] rest env st bo := by
  obtain ⟨zs, z, hGM, hnd, hfresh, hz, hd, hren, hopsz⟩ := hg
  have hops' : ∀ o ∈ ops, ∀ y ∈ zs, o ≠ .var y := by
    intro o ho y hy
    by_cases hyz : y = z
    · subst hyz; exact hopsz o ho
    · exact hopsF o ho y (hfresh y hy hyz)
  obtain ⟨env₁', v', hP, hids, hres, hVT⟩ := hgen zs z hGM hnd hops'
  have hrest := hP.exec hrun
  have hbind : H.bindVals c.structs env s.dsts [val] = some (env.insert v val) := by
    rw [hsd]
    unfold H.bindVals
    simp [hfit]
  have hE₁ := EnvT.winFresh (hPre_declUnique T.G.hP) T.G.renOk T.G.hP hb hr hs hsd hfr hren hE (zs := zs)
    (fun y hy hne => ⟨(hfresh y hy hne).1, (hfresh y hy hne).2.2⟩)
    (fun y hy => hP.agree y (fun hmem => hy (by
      obtain ⟨s', hs', hy'⟩ := List.mem_flatMap.mp hmem
      obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hy'
      exact hids s' hs' d hd'))) hres hVT
  exact .inr (.inr ⟨env₁', env.insert v val, st, st', fun post o hex => ExecBodyO.step hinp hbind hex, hE₁,
    hP.fit hEF, hS, hff, hrest⟩)



/-! ## `enum.tag` -/

theorem VT.enum_shape {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {E : String} {v' v : H.Val}
    (h : VT c' c em les (.enum E) v' v) :
    ∃ tb t vs parts' fs, enumEntry c.structs E = some (tb, vs) ∧ v' = .agg (.int tb t :: parts') ∧
      v = .agg [.int tb t, .agg fs] := by
  cases h with
  | enum _ _ _ _ hent _ _ _ _ _ _ _ _ => exact ⟨_, _, _, _, _, hent, rfl, rfl⟩
  | agg _ hF => simp [Ty.fieldTys] at hF

theorem tagged_spec {cx : Cx} {E : String} {W : Nat} {le : LoweredEnum} (h : cx.tagged E W = some le) :
    cx.leOf E = some le ∧ enumTagBits cx.structs E = some le.tagBits ∧ le.tagBits = W := by
  unfold Cx.tagged at h
  rcases hl : cx.leOf E with _ | le'
  · rw [hl] at h; simp at h
  · rw [hl] at h
    simp only [] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain rfl := Option.some.inj h
      exact ⟨rfl, hc.1.1.2, hc.1.2⟩
    · simp at h

theorem run_enumTag {le : LoweredEnum} {src : Operand} {zs left : List Nat} {o : Operand} {stmts : List HStmt}
    (h : GM.run (enumTagG le src) zs = .ok (o, stmts, left)) :
    ∃ z, zs = z :: left ∧ o = .var z ∧ stmts = [⟨[(z, .int le.tagBits)], .extractConst src 0⟩] := by
  cases zs with
  | nil => exact absurd h (by intro h; cases h)
  | cons z zs' =>
    have e : GM.run (enumTagG le src) (z :: zs') =
        .ok (.var z, [⟨[(z, .int le.tagBits)], .extractConst src 0⟩], zs') := rfl
    rw [e] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨z, rfl, rfl, rfl⟩

theorem win_enumTag {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v W : Nat} {E : String} {le : LoweredEnum} {a : Operand} {stmts rest : List HStmt}
    {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(v, .int W)], .enumTag a⟩)
    (ha : (mkCx tb f f').opTy' a = some (.enum E)) (hl : (mkCx tb f f').tagged E W = some le)
    (hg : GenAt (mkCx tb f f') (mkCx tb f f').FreshP v [(mkCx tb f f').rn a] (enumTagG le ((mkCx tb f f').rn a)) stmts)
    (hnf : (mkCx tb f f').noFold (HInst.enumTag a).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' (stmts ++ rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(v, .int W)], .enumTag a⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hP := T.G.hP
  obtain ⟨-, -, hrel⟩ : True ∧ True ∧ ∀ o ∈ (HInst.enumTag a).ops, ∃ x x', H.evalOp env o = some x ∧
      H.evalOp env' (renOp (S11a.renId (mkCx tb f f').ren) o) = some x' ∧
      ((mkCx tb f f').refOp o = false → x' = x) ∧
      ∀ T', (mkCx tb f f').opTy' o = some T' → VT c' c tb.em tb.les T' x' x :=
    ⟨trivial, trivial, stmt_ops_rel hag hP hb hr hs hnf hE hpi⟩
  obtain ⟨vv, vv', hvv, hvv', -, hVV⟩ := hrel a (by simp [HInst.ops])
  have hVT := hVV _ ha
  have hfv := fits_operand T hb hr hs hpi (o := a) (by simp [HInst.ops]) ha hvv
  obtain ⟨tb₀, vs, t, fs, tys, hent, ht, htlt, rfl, -, -⟩ := Val.fitsIn_enum_inv hfv
  obtain ⟨tb₁, t₁, vs₁, parts', fs₁, hent₁, rfl, hveq⟩ := hVT.enum_shape
  cases hveq
  obtain ⟨-, hetb, hW⟩ := tagged_spec hl
  have hee : enumTagBits c.structs E = some tb₀ := by simp [enumTagBits, hent]
  rw [hag.structs] at hetb
  have htb : tb₀ = le.tagBits := Option.some.inj (hee.symm.trans hetb)
  have hW' : tb₀ = W := htb.trans hW
  subst hW'
  have hopsF : ∀ o ∈ [(mkCx tb f f').rn a], ∀ y, (mkCx tb f f').FreshP y → o ≠ .var y := by
    intro o ho y hy
    rw [List.mem_singleton] at ho
    subst ho
    cases a with
    | imm w n => simp [Cx.rn, renOp]
    | var x =>
      refine rn_ne_fresh ?_ hy
      simp only [Cx.opTy', opTy] at ha
      intro hn
      rw [hn] at ha
      cases ha
  have hinp : HStep c I env st ⟨[(v, .int tb₀)], .enumTag a⟩ (.ok [.int tb₀ t] st) :=
    .ok (by simp [H.stepInst, hvv, Val.enumParts])
  refine winRes_fresh T hb hr hs rfl (by simp [HInst.isFresh]) hg hopsF hinp
    (by simp [H.Val.fitsIn, htlt]) hE hEF hff hS ?_ hrun
  intro zs z hGM hnd hops
  obtain ⟨z', hzs, hzz, hst⟩ := run_enumTag hGM
  have hzz' : z = z' := Operand.var.inj hzz
  subst hzz'
  subst hst
  refine ⟨env'.insert z (.int tb₀ t), .int tb₀ t, ?_, ?_, by simp [insert_get], .int _ _⟩
  · refine .cons (vs := [.int tb₀ t]) (by simp [HInst.noAlloc]) (by intro g as h; cases h) ?_ ?_ .nil
    · have hvv'' : H.evalOp env' ((mkCx tb f f').rn a) = some (.agg (.int tb₀ t :: parts')) := hvv'
      simp [H.stepInst, hvv'']
    · refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
      intro q hq
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hq
      subst hq
      simp only [H.Val.fitsIn, htb, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      rw [← htb]
      exact htlt
  · intro s' hs' d hd
    simp only [List.mem_singleton] at hs'
    subst hs'
    simp only [List.mem_singleton] at hd
    subst hd
    simp [hzs]


/-! ## `enum.is_variant` -/

theorem run_enumIsVariant {le : LoweredEnum} {src : Operand} {V : Nat} {zs left : List Nat} {o : Operand}
    {stmts : List HStmt} (h : GM.run (enumIsVariantG le src V) zs = .ok (o, stmts, left)) :
    ∃ z₁ z, zs = z₁ :: z :: left ∧ o = .var z ∧
      stmts = [⟨[(z₁, .int le.tagBits)], .extractConst src 0⟩,
        ⟨[(z, .int 1)], .base (.cmp .eq (.var z₁) (.imm le.tagBits V))⟩] := by
  cases zs with
  | nil => exact absurd h (by intro h; cases h)
  | cons z₁ zs₁ =>
    cases zs₁ with
    | nil => exact absurd h (by intro h; cases h)
    | cons z zs' =>
      have e : GM.run (enumIsVariantG le src V) (z₁ :: z :: zs') =
          .ok (.var z, [⟨[(z₁, .int le.tagBits)], .extractConst src 0⟩,
            ⟨[(z, .int 1)], .base (.cmp .eq (.var z₁) (.imm le.tagBits V))⟩], zs') := rfl
      rw [e] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨z₁, z, rfl, rfl, rfl⟩

theorem win_enumIsVariant {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v V : Nat} {E : String} {le : LoweredEnum} {a : Operand} {stmts rest : List HStmt}
    {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(v, .int 1)], .enumIsVariant a V⟩)
    (ha : (mkCx tb f f').opTy' a = some (.enum E))
    (hl : (mkCx tb f f').tagged E ((enumTagBits (mkCx tb f f').structs E).getD 0) = some le)
    (hg : GenAt (mkCx tb f f') (mkCx tb f f').FreshP v [(mkCx tb f f').rn a]
      (enumIsVariantG le ((mkCx tb f f').rn a) V) stmts)
    (hnf : (mkCx tb f f').noFold (HInst.enumIsVariant a V).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' (stmts ++ rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(v, .int 1)], .enumIsVariant a V⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hP := T.G.hP
  obtain ⟨-, -, hrel⟩ : True ∧ True ∧ ∀ o ∈ (HInst.enumIsVariant a V).ops, ∃ x x', H.evalOp env o = some x ∧
      H.evalOp env' (renOp (S11a.renId (mkCx tb f f').ren) o) = some x' ∧
      ((mkCx tb f f').refOp o = false → x' = x) ∧
      ∀ T', (mkCx tb f f').opTy' o = some T' → VT c' c tb.em tb.les T' x' x :=
    ⟨trivial, trivial, stmt_ops_rel hag hP hb hr hs hnf hE hpi⟩
  obtain ⟨vv, vv', hvv, hvv', -, hVV⟩ := hrel a (by simp [HInst.ops])
  have hVT := hVV _ ha
  have hfv := fits_operand T hb hr hs hpi (o := a) (by simp [HInst.ops]) ha hvv
  obtain ⟨tb₀, vs, t, fs, tys, hent, ht, htlt, rfl, -, -⟩ := Val.fitsIn_enum_inv hfv
  obtain ⟨tb₁, t₁, vs₁, parts', fs₁, hent₁, rfl, hveq⟩ := hVT.enum_shape
  cases hveq
  obtain ⟨-, hetb, hW⟩ := tagged_spec hl
  have hee : enumTagBits c.structs E = some tb₀ := by simp [enumTagBits, hent]
  rw [hag.structs] at hetb
  have hgd : ((enumTagBits (mkCx tb f f').structs E).getD 0) = tb₀ := by
    rw [hag.structs, hee]; rfl
  have htb : tb₀ = le.tagBits := Option.some.inj (hee.symm.trans hetb)
  have hopsF : ∀ o ∈ [(mkCx tb f f').rn a], ∀ y, (mkCx tb f f').FreshP y → o ≠ .var y := by
    intro o ho y hy
    rw [List.mem_singleton] at ho
    subst ho
    cases a with
    | imm w n => simp [Cx.rn, renOp]
    | var x =>
      refine rn_ne_fresh ?_ hy
      simp only [Cx.opTy', opTy] at ha
      intro hn
      rw [hn] at ha
      cases ha
  have hinp : HStep c I env st ⟨[(v, .int 1)], .enumIsVariant a V⟩ (.ok [.int 1 (if t == V then 1 else 0)] st) :=
    .ok (by simp [H.stepInst, hvv, Val.enumParts])
  refine winRes_fresh T hb hr hs rfl (by simp [HInst.isFresh]) hg hopsF hinp
    (by simp [H.Val.fitsIn]; split <;> simp) hE hEF hff hS ?_ hrun
  intro zs z hGM hnd hops
  obtain ⟨z₁, z', hzs, hzz, hst⟩ := run_enumIsVariant hGM
  have hzz' : z = z' := Operand.var.inj hzz
  subst hzz'
  subst hst
  have hvv'' : H.evalOp env' ((mkCx tb f f').rn a) = some (.agg (.int tb₀ t :: parts')) := hvv'
  have hfitB : (H.Val.int 1 (if t == V then 1 else 0)).fitsIn c'.structs (.int 1) = true := by
    simp [H.Val.fitsIn]; split <;> simp
  refine ⟨(env'.insert z₁ (.int tb₀ t)).insert z (.int 1 (if t == V then 1 else 0)),
    .int 1 (if t == V then 1 else 0), ?_, ?_, by simp [insert_get], .int _ _⟩
  · refine .cons (env₁ := env'.insert z₁ (.int tb₀ t)) (vs := [.int tb₀ t]) (by simp [HInst.noAlloc])
      (by intro g as h; cases h) ?_ ?_
      (.cons (env := env'.insert z₁ (.int tb₀ t)) (vs := [.int 1 (if t == V then 1 else 0)])
        (by simp [HInst.noAlloc]) (by intro g as h; cases h) ?_ ?_ .nil)
    · simp [H.stepInst, hvv'']
    · refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
      intro q hq
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hq
      subst hq
      simp only [H.Val.fitsIn, htb, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      rw [← htb]
      exact htlt
    · simp [H.stepInst, H.evalOp, insert_get, CmpOp.eval, H.Val.bits, H.State.word, H.Val.word, H.Val.isScalar, htb]
    · refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
      intro q hq
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hq
      subst hq
      exact hfitB
  · intro s' hs' d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl <;> simp only [List.mem_singleton] at hd <;> subst hd <;> simp [hzs]

end Fe.Sonatina.Stage3.Place.ObjLower
