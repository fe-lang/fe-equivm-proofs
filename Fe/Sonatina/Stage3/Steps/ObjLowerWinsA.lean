import Fe.Sonatina.Stage3.Steps.ObjLowerWins
import Fe.Sonatina.Stage3.Steps.ObjLowerFoldIn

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
  | enum _ _ _ _ hent _ _ _ _ _ _ _ _ _ => exact ⟨_, _, _, _, _, hent, rfl, rfl⟩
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

/-! ## `enum.assert_variant` -/

theorem win_enumAssertVariant {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {V : Nat} {E : String} {a : Operand} {rest : List HStmt}
    {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[], .enumAssertVariant a V⟩)
    (ha : (mkCx tb f f').opTy' a = some (.enum E))
    (hnf : (mkCx tb f f').noFold (HInst.enumAssertVariant a V).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' rest st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[], .enumAssertVariant a V⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hP := T.G.hP
  obtain ⟨-, -, hrel⟩ : True ∧ True ∧ ∀ o ∈ (HInst.enumAssertVariant a V).ops, ∃ x x', H.evalOp env o = some x ∧
      H.evalOp env' (renOp (S11a.renId (mkCx tb f f').ren) o) = some x' ∧
      ((mkCx tb f f').refOp o = false → x' = x) ∧
      ∀ T', (mkCx tb f f').opTy' o = some T' → VT c' c tb.em tb.les T' x' x :=
    ⟨trivial, trivial, stmt_ops_rel hag hP hb hr hs hnf hE hpi⟩
  obtain ⟨vv, vv', hvv, hvv', -, hVV⟩ := hrel a (by simp [HInst.ops])
  have hfv := fits_operand T hb hr hs hpi (o := a) (by simp [HInst.ops]) ha hvv
  obtain ⟨tb₀, vs, t, fs, tys, hent, ht, htlt, rfl, -, -⟩ := Val.fitsIn_enum_inv hfv
  by_cases htV : t = V
  · have hi : H.stepInst c I env st (.enumAssertVariant a V) = .ok [] st := by
      simp [H.stepInst, hvv, Val.enumParts, htV]
    have hinp : HStep c I env st ⟨[], .enumAssertVariant a V⟩ (.ok [] st) := .ok hi
    have hbind0 : H.bindVals c.structs env [] [] = some env := by simp [H.bindVals]
    have hbind' : H.bindVals c'.structs env' (([] : List (Nat × Ty)).map (lowerDst tb.em)) [] = some env' := by
      simp [H.bindVals]
    obtain ⟨env₁, hbind, hE₁⟩ := EnvT.bind T.hT (hPre_declUnique hP) T.G.renOk hP hb hr hs
      (by simp [HInst.isAlias, HInst.isFresh]) (fun d hd => by simp at hd) hE (VTs.nil) hbind'
    have hbind1 : env₁ = env := by
      have : (some env₁ : Option HEnv) = some env := hbind.symm.trans hbind0
      exact Option.some.inj this
    subst hbind1
    exact .inr (.inr ⟨env', env₁, st, st', fun post o hex => ExecBodyO.step hinp hbind0 hex, hE₁, hEF, hS, hff, hrun⟩)
  · have hi : H.stepInst c I env st (.enumAssertVariant a V) = .ub := by
      simp [H.stepInst, hvv, Val.enumParts, htV]
    exact .inl ⟨.ub, Or.inl rfl, fun post => ExecBodyO.halt (.ub hi)⟩


/-! ## The generators as functions of a supply and an output -/

theorem GM.bind_apply {α β : Type} (x : GM α) (f : α → GM β) (s : List Nat × List HStmt) :
    (x >>= f) s = (match x s with | .ok (a, s') => f a s' | .error e => .error e) := by
  change StateT.bind x f s = _
  unfold StateT.bind
  cases hx : x s with
  | error e => rfl
  | ok p => obtain ⟨a, s'⟩ := p; rfl

theorem GM.pure_apply {α : Type} (a : α) (s : List Nat × List HStmt) : (pure a : GM α) s = .ok (a, s) := rfl

theorem GM.throw_apply {α : Type} (e : String) (s : List Nat × List HStmt) : (throw e : GM α) s = .error e := rfl

theorem GM.map_apply {α β : Type} (f : α → β) (x : GM α) (s : List Nat × List HStmt) :
    (f <$> x) s = (match x s with | .ok (a, s') => .ok (f a, s') | .error e => .error e) := by
  change StateT.map f x s = _
  unfold StateT.map
  cases hx : x s with
  | error e => rfl
  | ok p => obtain ⟨a, s'⟩ := p; rfl

theorem GM.emit1_cons (ty : Ty) (inst : HInst) (z : Nat) (zs : List Nat) (out : List HStmt) :
    GM.emit1 ty inst (z :: zs, out) = .ok (.var z, (zs, out ++ [⟨[(z, ty)], inst⟩])) := rfl

theorem GM.emit1_nil (ty : Ty) (inst : HInst) (out : List HStmt) :
    ∃ e, GM.emit1 ty inst ([], out) = .error e := ⟨_, rfl⟩

/-- The run of a generator consumed `used` of its supply and emitted `new`. -/
def Ran (zs zs' : List Nat) (out out' : List HStmt) (used : List Nat) (new : List HStmt) : Prop :=
  zs = used ++ zs' ∧ out' = out ++ new ∧ ∀ s ∈ new, ∀ d ∈ s.dsts, d.1 ∈ used

theorem Ran.refl (zs : List Nat) (out : List HStmt) : Ran zs zs out out [] [] :=
  ⟨rfl, by simp, by simp⟩

theorem Ran.trans {zs zs₁ zs₂ : List Nat} {out out₁ out₂ : List HStmt} {u₁ u₂ : List Nat} {n₁ n₂ : List HStmt}
    (h₁ : Ran zs zs₁ out out₁ u₁ n₁) (h₂ : Ran zs₁ zs₂ out₁ out₂ u₂ n₂) :
    Ran zs zs₂ out out₂ (u₁ ++ u₂) (n₁ ++ n₂) := by
  obtain ⟨hz1, ho1, hi1⟩ := h₁
  obtain ⟨hz2, ho2, hi2⟩ := h₂
  refine ⟨by rw [hz1, hz2, List.append_assoc], by rw [ho2, ho1, List.append_assoc], fun s hs d hd => ?_⟩
  rcases List.mem_append.mp hs with h | h
  · exact List.mem_append_left _ (hi1 s h d hd)
  · exact List.mem_append_right _ (hi2 s h d hd)

/-! ## Running one pure statement -/

theorem exec_pure_step {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {env : HEnv} {st : H.State}
    {s : HStmt} {rest : List HStmt} {bo : (HLang c' I).BO} {vs : List H.Val}
    (hna : s.inst.noAlloc = true) (hnc : ∀ g as, s.inst ≠ .base (.call g as))
    (hi : H.stepInst c' I env st s.inst = .ok vs st) (h : ExecBodyO (HLang c' I) C' env (s :: rest) st bo) :
    ∃ env₁, H.bindVals c'.structs env s.dsts vs = some env₁ ∧ ExecBodyO (HLang c' I) C' env₁ rest st bo := by
  rcases exec_cons_nocall hnc h with ⟨vs', st₁', env₁, hst', hbind', hrest⟩ | ⟨x, hst', rfl⟩
  · cases HStep.eq_of_stepInst hi hna hst'
    exact ⟨env₁, hbind', hrest⟩
  · cases HStep.eq_of_stepInst hi hna hst'

theorem bindVals_single {structs : List (String × List Ty)} {env env₁ : HEnv} {z : Nat} {t : Ty} {y : H.Val}
    (h : H.bindVals structs env [(z, t)] [y] = some env₁) : env₁ = env.insert z y := by
  obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp h
  simp

theorem evalOp_insert_var {env : HEnv} {z : Nat} {y : H.Val} : H.evalOp (env.insert z y) (.var z) = some y := by
  simp [H.evalOp, insert_get]

/-! ## `extract_value` chains -/

theorem extractChain_run {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State} :
    ∀ (path : List (Nat × Ty)) (src0 : Operand) (Y y : H.Val) (zs zs' : List Nat)
      (out out' : List HStmt) (o : Operand),
      (path.foldlM (fun v (it : Nat × Ty) => extractG v it.1 it.2) src0) (zs, out) = .ok (o, (zs', out')) →
      Val.extractPath Y path = some y → zs.Nodup →
      ∃ used new, Ran zs zs' out out' used new ∧ used.length = path.length ∧
        (o = src0 ∨ ∃ z ∈ used, o = .var z) ∧
        ∀ env, H.evalOp env src0 = some Y → ∀ rest bo, ExecBodyO (HLang c' I) C' env (new ++ rest) st' bo →
          ∃ env₁, PRun c' I st' env new env₁ ∧ H.evalOp env₁ o = some y ∧
            ExecBodyO (HLang c' I) C' env₁ rest st' bo
  | [], src0, Y, y, zs, zs', out, out', o, h, hy, hnd => by
    simp only [List.foldlM_nil] at h
    have h' : (pure src0 : GM Operand) (zs, out) = .ok (o, (zs', out')) := h
    rw [GM.pure_apply] at h'
    simp only [Except.ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    simp only [Val.extractPath, Option.some.injEq] at hy
    subst hy
    exact ⟨[], [], Ran.refl _ _, rfl, Or.inl rfl, fun env hv rest bo hx => ⟨env, .nil, hv, hx⟩⟩
  | (i, t) :: path, src0, Y, y, zs, zs', out, out', o, h, hy, hnd => by
    rw [List.foldlM_cons, GM.bind_apply] at h
    cases zs with
    | nil =>
      obtain ⟨e, he⟩ := GM.emit1_nil t (.extractConst src0 i) out
      have he' : extractG src0 i t ([], out) = .error e := he
      simp only [he'] at h
      cases h
    | cons z zs₁ =>
      have he : extractG src0 i t (z :: zs₁, out) = .ok (.var z, (zs₁, out ++ [⟨[(z, t)], .extractConst src0 i⟩])) :=
        GM.emit1_cons t (.extractConst src0 i) z zs₁ out
      simp only [he] at h
      obtain ⟨fs, hY, Y₁, hfs, hy₁⟩ : ∃ fs, Y = .agg fs ∧ ∃ Y₁, fs[i]? = some Y₁ ∧
          Val.extractPath Y₁ path = some y := by
        cases Y with
        | agg fs =>
          simp only [Val.extractPath, Option.bind_eq_bind, Option.bind_eq_some_iff] at hy
          obtain ⟨Y₁, h1, h2⟩ := hy
          exact ⟨fs, rfl, Y₁, h1, h2⟩
        | _ => simp [Val.extractPath] at hy
      have hnd' : zs₁.Nodup := (List.nodup_cons.mp hnd).2
      obtain ⟨used, new, hran, hlen, hres, hexec⟩ := extractChain_run path (.var z) Y₁ y zs₁ zs'
        (out ++ [⟨[(z, t)], .extractConst src0 i⟩]) out' o h hy₁ hnd'
      obtain ⟨hz1, ho1, hi1⟩ := hran
      refine ⟨z :: used, ⟨[(z, t)], .extractConst src0 i⟩ :: new, ⟨by simp [hz1], by simp [ho1], ?_⟩, by simp [hlen], ?_, ?_⟩
      · intro s' hs' d hd
        rcases List.mem_cons.mp hs' with rfl | hs'
        · simp only [List.mem_singleton] at hd
          subst hd
          simp
        · exact List.mem_cons_of_mem _ (hi1 s' hs' d hd)
      · rcases hres with rfl | ⟨z', hz', rfl⟩
        · exact Or.inr ⟨z, by simp, rfl⟩
        · exact Or.inr ⟨z', List.mem_cons_of_mem _ hz', rfl⟩
      · intro env hv rest bo hx
        have hi : H.stepInst c' I env st' (.extractConst src0 i) = .ok [Y₁] st' := by
          simp [H.stepInst, hv, hY, hfs]
        obtain ⟨env₁, hb, hx₁⟩ := exec_pure_step (s := ⟨[(z, t)], .extractConst src0 i⟩) (by simp [HInst.noAlloc])
          (by intro g as h; cases h) hi hx
        have hev : H.evalOp env₁ (.var z) = some Y₁ := by
          rw [bindVals_single hb]; exact evalOp_insert_var
        obtain ⟨env₂, hp, hv₂, hx₂⟩ := hexec env₁ hev rest bo hx₁
        exact ⟨env₂, .cons (by simp [HInst.noAlloc]) (by intro g as h; cases h) hi hb hp, hv₂, hx₂⟩

/-! ## Casts -/

theorem castOpVal_castVal {st : H.State} {op : CastOp} {Y y : H.Val} {ty : Ty} (h : castOpVal op Y ty = some y) :
    H.castVal st op Y ty = some y ∧ Y.isScalar = true := by
  unfold castOpVal at h
  by_cases hv : Ty.value ty = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    unfold H.castVal
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases Y with
    | agg _ => simp at h
    | cref _ _ _ => simp at h
    | int bits n =>
      cases op <;> cases ty <;> simp_all [H.Val.isScalar, H.State.word, H.Val.word, H.Val.bits]
    | ptr b o =>
      have key : ∀ m : Nat, (m = 256 ∨ m ≠ 256) := fun m => by omega
      cases ty with
      | int m =>
        rcases key m with rfl | hm
        · cases op <;> first | (simp at h; done) | (simp at h; subst h; simp [H.Val.isScalar])
        · cases op <;> simp_all [H.Val.isScalar]
      | _ => cases op <;> first | (simp at h; done) | (simp at h; subst h; simp [H.Val.isScalar]) | simp_all [H.Val.isScalar]
  · simp [hv] at h

theorem truncNuwVal_step {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {a : Operand} {Y y : H.Val}
    {ty : Ty} (hv : H.evalOp env a = some Y) (h : truncNuwVal Y ty = some y) :
    H.stepInst c I env st (.truncNuw a ty) = .ok [y] st := by
  cases Y with
  | int bits n =>
    cases ty with
    | int w =>
      simp only [truncNuwVal] at h
      by_cases hc : Ty.value (Ty.int w) = true
      · by_cases hn : n < 2 ^ w
        · simp only [hc, hn, Bool.and_self, ↓reduceIte, Option.some.injEq, Ty.bits] at h
          subst h
          simp [H.stepInst, hv, H.Val.isScalar, hc, hn, H.Val.isPtr, H.State.word, H.Val.word, Ty.bits]
        · simp [hc, hn, Ty.bits] at h
      · simp [hc] at h
    | _ => simp [truncNuwVal] at h
  | ptr _ _ => simp [truncNuwVal] at h
  | agg _ => simp [truncNuwVal] at h
  | cref _ _ _ => simp [truncNuwVal] at h

theorem cast_stepInst {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {leaf : Operand} {Y y : H.Val}
    {op : CastOp} {ty : Ty} (hv : H.evalOp env leaf = some Y) (h : castOpVal op Y ty = some y) :
    H.stepInst c I env st (.base (.cast op leaf ty)) = .ok [y] st := by
  obtain ⟨hc, hs⟩ := castOpVal_castVal (st := st) h
  simp [H.stepInst, hv, hs, hc]

/-! ## One emitted statement -/

theorem single_run {ty : Ty} {inst : HInst} {zs zs' : List Nat} {out out' : List HStmt} {o : Operand}
    (h : GM.emit1 ty inst (zs, out) = .ok (o, (zs', out'))) :
    ∃ z, zs = z :: zs' ∧ o = .var z ∧ out' = out ++ [⟨[(z, ty)], inst⟩] := by
  cases zs with
  | nil => obtain ⟨e, he⟩ := GM.emit1_nil ty inst out; rw [he] at h; cases h
  | cons z zs₁ =>
    rw [GM.emit1_cons] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨z, rfl, rfl, rfl⟩

theorem single_exec {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State} {z : Nat} {ty : Ty}
    {inst : HInst} {y : H.Val} (hna : inst.noAlloc = true) (hnc : ∀ g as, inst ≠ .base (.call g as)) {env : HEnv}
    (hi : H.stepInst c' I env st' inst = .ok [y] st') {rest : List HStmt} {bo : (HLang c' I).BO}
    (hx : ExecBodyO (HLang c' I) C' env (⟨[(z, ty)], inst⟩ :: rest) st' bo) :
    ∃ env₁, PRun c' I st' env [⟨[(z, ty)], inst⟩] env₁ ∧ H.evalOp env₁ (.var z) = some y ∧
      ExecBodyO (HLang c' I) C' env₁ rest st' bo := by
  obtain ⟨env₁, hb, hx₁⟩ := exec_pure_step (s := ⟨[(z, ty)], inst⟩) hna hnc hi hx
  refine ⟨env₁, .cons hna hnc hi hb .nil, ?_, hx₁⟩
  rw [bindVals_single hb]
  exact evalOp_insert_var

/-- A generator that emits one statement. -/
theorem single_ran {ty : Ty} {inst : HInst} {zs zs' : List Nat} {out out' : List HStmt} {o : Operand}
    (h : GM.emit1 ty inst (zs, out) = .ok (o, (zs', out'))) :
    ∃ z, o = .var z ∧ Ran zs zs' out out' [z] [⟨[(z, ty)], inst⟩] := by
  obtain ⟨z, rfl, rfl, rfl⟩ := single_run h
  exact ⟨z, rfl, rfl, rfl, by simp⟩

/-! ## `cast_word` -/

theorem castWordG_run {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State}
    (leaf : Operand) (fromTy toTy : Ty) (Y y : H.Val) (zs zs' : List Nat) (out out' : List HStmt) (o : Operand)
    (h : castWordG leaf fromTy toTy (zs, out) = .ok (o, (zs', out'))) (hy : castWordVal Y fromTy toTy = some y) :
    ∃ used new, Ran zs zs' out out' used new ∧ (o = leaf ∨ ∃ z ∈ used, o = .var z) ∧
      ∀ env, H.evalOp env leaf = some Y → ∀ rest bo, ExecBodyO (HLang c' I) C' env (new ++ rest) st' bo →
        ∃ env₁, PRun c' I st' env new env₁ ∧ H.evalOp env₁ o = some y ∧
          ExecBodyO (HLang c' I) C' env₁ rest st' bo := by
  unfold castWordG at h
  by_cases hf : (fromTy == toTy) = true
  · simp only [hf, ↓reduceIte] at h
    have h' : (pure leaf : GM Operand) (zs, out) = .ok (o, (zs', out')) := h
    rw [GM.pure_apply] at h'
    simp only [Except.ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    simp only [castWordVal, hf, ↓reduceIte, Option.some.injEq] at hy
    subst hy
    exact ⟨[], [], Ran.refl _ _, Or.inl rfl, fun env hv rest bo hx => ⟨env, .nil, hv, hx⟩⟩
  · have hf' : (fromTy == toTy) = false := by simpa using hf
    simp only [hf', Bool.false_eq_true, ↓reduceIte] at h
    simp only [castWordVal, hf', Bool.false_eq_true, ↓reduceIte] at hy
    -- the five shapes
    have gen : ∀ (inst : HInst), GM.emit1 toTy inst (zs, out) = .ok (o, (zs', out')) →
        (∀ env, H.evalOp env leaf = some Y → H.stepInst c' I env st' inst = .ok [y] st') →
        inst.noAlloc = true → (∀ g as, inst ≠ .base (.call g as)) →
        ∃ used new, Ran zs zs' out out' used new ∧ (o = leaf ∨ ∃ z ∈ used, o = .var z) ∧
          ∀ env, H.evalOp env leaf = some Y → ∀ rest bo, ExecBodyO (HLang c' I) C' env (new ++ rest) st' bo →
            ∃ env₁, PRun c' I st' env new env₁ ∧ H.evalOp env₁ o = some y ∧
              ExecBodyO (HLang c' I) C' env₁ rest st' bo := by
      intro inst he hsi hna hnc
      obtain ⟨z, rfl, hran⟩ := single_ran he
      refine ⟨[z], _, hran, Or.inr ⟨z, by simp, rfl⟩, fun env hv rest bo hx => ?_⟩
      exact single_exec hna hnc (hsi env hv) hx
    cases fromTy with
    | ptr U =>
      cases toTy with
      | ptr V =>
        exact gen (.base (.cast .bitcast leaf (.ptr V))) h (fun env hv => cast_stepInst hv hy) (by simp [HInst.noAlloc])
          (by intro g as hh; cases hh)
      | int n =>
        exact gen (.base (.cast .ptrToInt leaf (.int n))) h (fun env hv => cast_stepInst hv hy) (by simp [HInst.noAlloc])
          (by intro g as hh; cases hh)
      | _ => simp [GM.throw_apply] at h
    | int a =>
      cases toTy with
      | ptr V =>
        exact gen (.base (.cast .intToPtr leaf (.ptr V))) h (fun env hv => cast_stepInst hv hy) (by simp [HInst.noAlloc])
          (by intro g as hh; cases hh)
      | int b =>
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte] at h hy
          exact gen (.base (.cast .zext leaf (.int b))) h (fun env hv => cast_stepInst hv hy)
            (by simp [HInst.noAlloc]) (by intro g as hh; cases hh)
        · simp only [hab, ↓reduceIte] at h hy
          exact gen (.truncNuw leaf (.int b)) h (fun env hv => truncNuwVal_step hv hy) (by simp [HInst.noAlloc])
            (by intro g as hh; cases hh)
      | _ => simp [GM.throw_apply] at h
    | _ => simp [GM.throw_apply] at h

/-! ## `read_word_value` -/

theorem evalOp_agree {env env₁ : HEnv} {src : Operand} {ids : List Nat} (hsrc : ∀ z ∈ ids, src ≠ .var z)
    (hag : ∀ y, y ∉ ids → env₁[y]? = env[y]?) : H.evalOp env₁ src = H.evalOp env src := by
  cases src with
  | imm w n => rfl
  | var x =>
    simp only [H.evalOp]
    exact hag x (fun hx => hsrc x hx rfl)

theorem GM.bind_ok {α β : Type} {x : GM α} {f : α → GM β} {s : List Nat × List HStmt} {b : β}
    {s'' : List Nat × List HStmt} (h : (x >>= f) s = .ok (b, s'')) :
    ∃ a s', x s = .ok (a, s') ∧ f a s' = .ok (b, s'') := by
  rw [GM.bind_apply] at h
  cases hx : x s with
  | error e => simp [hx] at h
  | ok p =>
    obtain ⟨a, s'⟩ := p
    simp only [hx] at h
    exact ⟨a, s', rfl, h⟩

theorem GM.pure_ok {α : Type} {a b : α} {s s' : List Nat × List HStmt} (h : (pure a : GM α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  rw [GM.pure_apply] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- An argument of `agg.make` the run built: the operand it reads is the source or one of the ids the run took. -/
def ArgFrom (src : Operand) (used : List Nat) : AggArg → Prop
  | .zero _ => True
  | .op o => o = src ∨ ∃ z ∈ used, o = .var z

theorem ArgFrom.mono {src : Operand} {u v : List Nat} (h : ∀ z ∈ u, z ∈ v) {a : AggArg} (ha : ArgFrom src u a) :
    ArgFrom src v a := by
  cases a with
  | zero _ => trivial
  | op o =>
    rcases ha with rfl | ⟨z, hz, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨z, h z hz, rfl⟩

theorem PRun.append {c : H.Ctx} {I : ExecutionEnv} {st : H.State} :
    ∀ {env : HEnv} {ss : List HStmt} {env₁ : HEnv}, PRun c I st env ss env₁ →
      ∀ {ss₂ : List HStmt} {env₂ : HEnv}, PRun c I st env₁ ss₂ env₂ → PRun c I st env (ss ++ ss₂) env₂
  | _, _, _, .nil, _, _, h => h
  | _, _, _, .cons hna hnc hi hb hr, _, _, h => .cons hna hnc hi hb (PRun.append hr h)

theorem Ran.ids_mem {zs zs' : List Nat} {out out' : List HStmt} {used : List Nat} {new : List HStmt}
    (h : Ran zs zs' out out' used new) : ∀ y, y ∈ new.flatMap (fun s => s.dsts.map (·.1)) → y ∈ used := by
  intro y hy
  obtain ⟨s', hs', hy'⟩ := List.mem_flatMap.mp hy
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy'
  exact h.2.2 s' hs' d hd

/-- An argument the run built still evaluates after statements that define other ids. -/
theorem evalAggArg_agree {c' : H.Ctx} {env env₁ : HEnv} {a : AggArg} {ids : List Nat} {src : Operand}
    {used : List Nat} (hf : ArgFrom src used a) (hsrc : ∀ z ∈ ids, src ≠ .var z)
    (hu : ∀ z ∈ used, z ∉ ids) (hag : ∀ y, y ∉ ids → env₁[y]? = env[y]?) :
    evalAggArg c' env₁ a = evalAggArg c' env a := by
  cases a with
  | zero _ => rfl
  | op o =>
    simp only [evalAggArg]
    rcases hf with rfl | ⟨z, hz, rfl⟩
    · exact evalOp_agree hsrc hag
    · simp only [H.evalOp]
      exact hag z (hu z hz)

theorem stepInst_aggMake_ok {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st st₁ : H.State} {ty : Ty}
    {args : List AggArg} {ys vs : List H.Val} (hargs : args.mapM (evalAggArg c env) = some ys)
    (h : H.stepInst c I env st (.aggMake ty args) = .ok vs st₁) : vs = [.agg ys] ∧ st₁ = st := by
  simp only [H.stepInst, hargs] at h
  split at h
  · simp only [IRes.ok.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  · split at h
    · simp only [IRes.ok.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
    · cases h

theorem aggMake_exec {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State} {env : HEnv}
    {z : Nat} {ty : Ty} {args : List AggArg} {ys : List H.Val} {rest : List HStmt} {bo : (HLang c' I).BO}
    (hargs : args.mapM (evalAggArg c' env) = some ys)
    (hx : ExecBodyO (HLang c' I) C' env (⟨[(z, ty)], .aggMake ty args⟩ :: rest) st' bo) :
    ∃ env₁, PRun c' I st' env [⟨[(z, ty)], .aggMake ty args⟩] env₁ ∧ H.evalOp env₁ (.var z) = some (.agg ys) ∧
      ExecBodyO (HLang c' I) C' env₁ rest st' bo := by
  rcases exec_cons_nocall (by intro g as h; cases h) hx with ⟨vs', st₁', env₁, hst', hbind', hrest⟩ | ⟨x, hst', rfl⟩
  · have hi : ∃ vs₁ st₁, H.stepInst c' I env st' (.aggMake ty args) = .ok vs₁ st₁ := by
      cases hst' with
      | ok hi' => exact ⟨_, _, hi'⟩
      | alloca hs => cases hs
      | objAlloc hs => cases hs
      | malloc hs => cases hs
    obtain ⟨vs₁, st₁, hi⟩ := hi
    obtain ⟨rfl, rfl⟩ := stepInst_aggMake_ok hargs hi
    cases HStep.eq_of_stepInst hi (by simp [HInst.noAlloc]) hst'
    refine ⟨env₁, .cons (by simp [HInst.noAlloc]) (by intro g as h; cases h) hi hbind' .nil, ?_, hrest⟩
    rw [bindVals_single hbind']
    exact evalOp_insert_var
  · cases hst' with
    | exit hi' =>
      simp only [H.stepInst, hargs] at hi'
      split at hi'
      · cases hi'
      · split at hi' <;> cases hi'
    | ub hi' =>
      simp only [H.stepInst, hargs] at hi'
      split at hi'
      · cases hi'
      · split at hi' <;> cases hi'
    | exhausted hs => cases hs

theorem readWordF_fold {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State}
    (le : LoweredEnum) (src : Operand) (fuel : Nat) (X : H.Val)
    (ih : ∀ (word : Nat) (ty : Ty) (y : H.Val) (zs zs' : List Nat) (out out' : List HStmt) (a : AggArg),
      readWordF c'.structs le src fuel word ty (zs, out) = .ok (a, (zs', out')) →
      readWordVal c'.structs le fuel word ty X = some y → zs.Nodup → (∀ z ∈ zs, src ≠ .var z) →
      ∃ used new, Ran zs zs' out out' used new ∧ ArgFrom src used a ∧
        ∀ env, H.evalOp env src = some X → ∀ rest bo, ExecBodyO (HLang c' I) C' env (new ++ rest) st' bo →
          ∃ env₁, PRun c' I st' env new env₁ ∧ evalAggArg c' env₁ a = some y ∧
            ExecBodyO (HLang c' I) C' env₁ rest st' bo)
    (F : List AggArg × Nat → Ty → GM (List AggArg × Nat))
    (hF : ∀ vals at_ child zs out acc s', F (vals, at_) child (zs, out) = .ok (acc, s') →
      ∃ a cw zs₁ out₁, readWordF c'.structs le src fuel at_ child (zs, out) = .ok (a, (zs₁, out₁)) ∧
        wordsOf c'.structs child = some cw ∧ acc = (vals ++ [a], at_ + cw) ∧ s' = (zs₁, out₁))
    (G : Nat × List H.Val → Ty → Option (Nat × List H.Val))
    (hG : ∀ at_ ys child r', G (at_, ys) child = some r' →
      ∃ x cw, readWordVal c'.structs le fuel at_ child X = some x ∧ wordsOf c'.structs child = some cw ∧
        r' = (at_ + cw, ys ++ [x])) :
    ∀ (cs : List Ty) (at_ : Nat) (vals0 : List AggArg) (ys0 : List H.Val) (zs zs' : List Nat)
      (out out' : List HStmt) (vals : List AggArg) (at' : Nat) (r : Nat × List H.Val),
      (cs.foldlM F (vals0, at_)) (zs, out) = .ok ((vals, at'), (zs', out')) →
      cs.foldlM G (at_, ys0) = some r → zs.Nodup → (∀ z ∈ zs, src ≠ .var z) →
      ∃ used new valsN ysN, vals = vals0 ++ valsN ∧ r.2 = ys0 ++ ysN ∧ Ran zs zs' out out' used new ∧
        (∀ a ∈ valsN, ArgFrom src used a) ∧
        ∀ env, H.evalOp env src = some X → ∀ rest bo, ExecBodyO (HLang c' I) C' env (new ++ rest) st' bo →
          ∃ env₁, PRun c' I st' env new env₁ ∧ valsN.mapM (evalAggArg c' env₁) = some ysN ∧
            ExecBodyO (HLang c' I) C' env₁ rest st' bo
  | [], at_, vals0, ys0, zs, zs', out, out', vals, at', r, h, hg, hnd, hsrc => by
    simp only [List.foldlM_nil] at h hg
    obtain rfl : r = (at_, ys0) := (Option.some.inj hg).symm
    obtain ⟨hv, hs⟩ := GM.pure_ok h
    simp only [Prod.mk.injEq] at hv hs
    obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨[], [], [], [], by simp, by simp, Ran.refl _ _, by simp,
      fun env hv rest bo hx => ⟨env, .nil, rfl, hx⟩⟩
  | child :: cs, at_, vals0, ys0, zs, zs', out, out', vals, at', r, h, hg, hnd, hsrc => by
    rw [List.foldlM_cons] at h hg
    obtain ⟨acc, s₁, hhead, htail⟩ := GM.bind_ok h
    obtain ⟨zs₀, out₀⟩ := s₁
    obtain ⟨a, cw, zs₁, out₁, hread, hcw, hacc, hs₁⟩ := hF vals0 at_ child zs out acc (zs₀, out₀) hhead
    simp only [Prod.mk.injEq] at hs₁
    obtain ⟨rfl, rfl⟩ := hs₁
    subst hacc
    -- the semantic side
    rcases hG1 : G (at_, ys0) child with _ | r₁
    · simp [hG1] at hg
    · simp only [Option.bind_eq_bind, hG1, Option.bind_some] at hg
      obtain ⟨x, cw', hx, hcw', hr₁⟩ := hG at_ ys0 child r₁ hG1
      have hcwe : cw' = cw := Option.some.inj (hcw'.symm.trans hcw)
      rw [hcwe] at hr₁
      subst hr₁
      obtain ⟨u₁, n₁, hran₁, hfrom₁, hexec₁⟩ := ih at_ child x zs zs₀ out out₀ a hread hx hnd hsrc
      have hnd₁ : zs₀.Nodup := by
        rw [hran₁.1] at hnd
        exact (List.nodup_append.mp hnd).2.1
      have hdisj : ∀ z ∈ u₁, z ∉ zs₀ := by
        rw [hran₁.1] at hnd
        exact fun z hz hz' => (List.nodup_append.mp hnd).2.2 z hz z hz' rfl
      have hsrc₁ : ∀ z ∈ zs₀, src ≠ .var z := fun z hz => hsrc z (by rw [hran₁.1]; exact List.mem_append_right _ hz)
      obtain ⟨u₂, n₂, valsN₂, ysN₂, hv2, hr2, hran₂, hfrom₂, hexec₂⟩ :=
        readWordF_fold le src fuel X ih F hF G hG cs (at_ + cw) (vals0 ++ [a]) (ys0 ++ [x]) zs₀ zs' out₀ out' vals at' r
          htail hg hnd₁ hsrc₁
      refine ⟨u₁ ++ u₂, n₁ ++ n₂, a :: valsN₂, x :: ysN₂, by simp [hv2], by simp [hr2], hran₁.trans hran₂, ?_, ?_⟩
      · intro a' ha'
        rcases List.mem_cons.mp ha' with rfl | ha'
        · exact hfrom₁.mono (fun z hz => List.mem_append_left _ hz)
        · exact (hfrom₂ a' ha').mono (fun z hz => List.mem_append_right _ hz)
      · intro env hv rest bo hx'
        rw [List.append_assoc] at hx'
        obtain ⟨env₁, hp₁, hva₁, hx₁⟩ := hexec₁ env hv (n₂ ++ rest) bo hx'
        have hsrcE : H.evalOp env₁ src = some X := by
          rw [evalOp_agree (env := env) (ids := n₁.flatMap (fun s => s.dsts.map (·.1)))
            (fun z hz => hsrc z (by rw [hran₁.1]; exact List.mem_append_left _ (hran₁.ids_mem z hz))) hp₁.agree]
          exact hv
        obtain ⟨env₂, hp₂, hvals₂, hx₂⟩ := hexec₂ env₁ hsrcE rest bo hx₁
        refine ⟨env₂, hp₁.append hp₂, ?_, hx₂⟩
        have hva₂ : evalAggArg c' env₂ a = some x := by
          rw [evalAggArg_agree (env := env₁) (ids := n₂.flatMap (fun s => s.dsts.map (·.1))) (src := src) (used := u₁)
            hfrom₁ (fun z hz => hsrc₁ z (by rw [hran₂.1]; exact List.mem_append_left _ (hran₂.ids_mem z hz)))
            (fun z hz hz' => hdisj z hz (by rw [hran₂.1]; exact List.mem_append_left _ (hran₂.ids_mem z hz'))) hp₂.agree]
          exact hva₁
        simp [List.mapM_cons, hva₂, hvals₂]



theorem readWordF_run {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State}
    (le : LoweredEnum) (src : Operand) :
    ∀ (fuel word : Nat) (ty : Ty) (X y : H.Val) (zs zs' : List Nat) (out out' : List HStmt) (a : AggArg),
      readWordF c'.structs le src fuel word ty (zs, out) = .ok (a, (zs', out')) →
      readWordVal c'.structs le fuel word ty X = some y → zs.Nodup → (∀ z ∈ zs, src ≠ .var z) →
      ∃ used new, Ran zs zs' out out' used new ∧ ArgFrom src used a ∧
        ∀ env, H.evalOp env src = some X → ∀ rest bo, ExecBodyO (HLang c' I) C' env (new ++ rest) st' bo →
          ∃ env₁, PRun c' I st' env new env₁ ∧ evalAggArg c' env₁ a = some y ∧
            ExecBodyO (HLang c' I) C' env₁ rest st' bo := by
  intro fuel
  induction fuel with
  | zero =>
    intro word ty X y zs zs' out out' a h
    simp [readWordF, GM.throw_apply] at h
  | succ fuel ih =>
    intro word ty X y zs zs' out out' a h hy hnd hsrc
    unfold readWordVal at hy
    rcases hw : wordsOf c'.structs ty with _ | w
    · simp [hw] at hy
    · simp only [hw, Option.bind_eq_bind, Option.bind_some] at hy
      unfold readWordF at h
      simp only [hw, GM.bind_apply] at h
      by_cases hw0 : (w == 0) = true
      · simp only [hw0, ↓reduceIte] at h hy
        obtain ⟨rfl, rfl, rfl⟩ : a = .zero ty ∧ zs' = zs ∧ out' = out := by
          have := GM.pure_ok h
          exact ⟨this.1, by simpa using congrArg Prod.fst this.2, by simpa using congrArg Prod.snd this.2⟩
        refine ⟨[], [], Ran.refl _ _, trivial, fun env hv rest bo hx => ⟨env, .nil, ?_, hx⟩⟩
        by_cases hvv : (Ty.value ty || Ty.isObjRef ty) = true
        · simp [hvv] at hy
        · simp only [hvv, Bool.false_eq_true, ↓reduceIte] at hy
          simp [evalAggArg, hvv, hy]
      · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at h hy
        rcases hp : LoweredEnum.path c'.structs le word ty with _ | path
        · simp [hp] at hy
        · simp only [hp, Option.bind_some] at hy
          rcases hl : path.getLast? with _ | ⟨fst, nodeTy⟩
          · simp [hl] at hy
          · simp only [hl, Option.bind_some] at hy
            simp only [hp, hl] at h
            by_cases hnt : (nodeTy == ty) = true
            · simp only [hnt, ↓reduceIte] at h hy
              obtain ⟨o, s₁, hfold, hpure⟩ := GM.bind_ok h
              obtain ⟨hao, hs₁⟩ := GM.pure_ok hpure
              obtain ⟨zs₁, out₁⟩ := s₁
              simp only [Prod.mk.injEq] at hs₁
              obtain ⟨rfl, rfl⟩ := hs₁
              subst hao
              obtain ⟨used, new, hran, -, hres, hexec⟩ := extractChain_run (c' := c') (I := I) (C' := C') (st' := st')
                path src X y zs zs' out out' o hfold hy hnd
              refine ⟨used, new, hran, hres, fun env hv rest bo hx => ?_⟩
              obtain ⟨env₁, hp₁, hv₁, hx₁⟩ := hexec env hv rest bo hx
              exact ⟨env₁, hp₁, by simpa [evalAggArg] using hv₁, hx₁⟩
            · simp only [hnt, Bool.false_eq_true, ↓reduceIte] at h hy
              rcases hf : Ty.fieldTys c'.structs ty with _ | children
              · simp only [hf] at h hy
                obtain ⟨leaf, s₁, hfold, hrest⟩ := GM.bind_ok h
                obtain ⟨o, s₂, hcast, hpure⟩ := GM.bind_ok hrest
                obtain ⟨hao, hs₂⟩ := GM.pure_ok hpure
                obtain ⟨zs₁, out₁⟩ := s₁
                obtain ⟨zs₂, out₂⟩ := s₂
                simp only [Prod.mk.injEq] at hs₂
                obtain ⟨rfl, rfl⟩ := hs₂
                subst hao
                obtain ⟨Y, hYp, hfilt⟩ : ∃ Y, Val.extractPath X path = some Y ∧
                    (castWordVal Y nodeTy ty).filter (fun y' => y'.cells == Y.cells) = some y := by
                  rcases hx : Val.extractPath X path with _ | Y
                  · simp [hx] at hy
                  · simp only [hx, Option.bind_some] at hy
                    exact ⟨Y, rfl, hy⟩
                obtain ⟨y₀, hcw⟩ : ∃ y₀, castWordVal Y nodeTy ty = some y₀ := by
                  rcases hx : castWordVal Y nodeTy ty with _ | y₀
                  · simp [hx] at hfilt
                  · exact ⟨y₀, rfl⟩
                have hy₀ : y₀ = y := by
                  rw [hcw] at hfilt
                  simp only [Option.filter] at hfilt
                  split at hfilt
                  · exact Option.some.inj hfilt
                  · simp at hfilt
                subst hy₀
                obtain ⟨u₁, n₁, hran₁, -, hres₁, hexec₁⟩ := extractChain_run (c' := c') (I := I) (C' := C') (st' := st')
                  path src X Y zs zs₁ out out₁ leaf hfold hYp hnd
                have hnd₁ : zs₁.Nodup := by
                  rw [hran₁.1] at hnd
                  exact (List.nodup_append.mp hnd).2.1
                obtain ⟨u₂, n₂, hran₂, hres₂, hexec₂⟩ := castWordG_run (c' := c') (I := I) (C' := C') (st' := st')
                  leaf nodeTy ty Y y₀ zs₁ zs' out₁ out' o hcast hcw
                refine ⟨u₁ ++ u₂, n₁ ++ n₂, hran₁.trans hran₂, ?_, fun env hv rest bo hx => ?_⟩
                · show o = src ∨ ∃ z ∈ u₁ ++ u₂, o = .var z
                  rcases hres₂ with rfl | ⟨z, hz, rfl⟩
                  · rcases hres₁ with rfl | ⟨z, hz, rfl⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨z, List.mem_append_left _ hz, rfl⟩
                  · exact Or.inr ⟨z, List.mem_append_right _ hz, rfl⟩
                · rw [List.append_assoc] at hx
                  obtain ⟨env₁, hp₁, hv₁, hx₁⟩ := hexec₁ env hv (n₂ ++ rest) bo hx
                  obtain ⟨env₂, hp₂, hv₂, hx₂⟩ := hexec₂ env₁ hv₁ rest bo hx₁
                  exact ⟨env₂, hp₁.append hp₂, by simpa [evalAggArg] using hv₂, hx₂⟩
              · simp only [hf] at h hy
                obtain ⟨xx, s₁, hfold, hrest⟩ := GM.bind_ok h
                obtain ⟨vals, at'⟩ := xx
                obtain ⟨zs₁, out₁⟩ := s₁
                obtain ⟨r, hfo, hyy⟩ := Option.bind_eq_some_iff.mp hy
                have hnd₀ := hnd
                obtain ⟨u₁, n₁, valsN, ysN, hvals, hr2, hran₁, hfrom₁, hexec₁⟩ :=
                  readWordF_fold le src fuel X (fun word ty y zs zs' out out' a => ih word ty X y zs zs' out out' a)
                    _ (by
                      intro vals' at_ child zs₂ out₂ acc s' hFc
                      dsimp only at hFc
                      obtain ⟨a₁, s₃, hread, hmatch⟩ := GM.bind_ok hFc
                      obtain ⟨zs₃, out₃⟩ := s₃
                      rcases hcw : wordsOf c'.structs child with _ | cw
                      · simp only [hcw] at hmatch
                        rw [GM.throw_apply] at hmatch
                        cases hmatch
                      · simp only [hcw] at hmatch
                        obtain ⟨hacc, hs'⟩ := GM.pure_ok hmatch
                        exact ⟨a₁, cw, zs₃, out₃, hread, rfl, hacc, hs'⟩)
                    _ (by
                      intro at_ ys child r' hGc
                      dsimp only at hGc
                      rcases hx : readWordVal c'.structs le fuel at_ child X with _ | x
                      · simp [hx] at hGc
                      · simp only [hx, Option.bind_some, Option.bind_eq_bind] at hGc
                        rcases hcw : wordsOf c'.structs child with _ | cw
                        · simp [hcw] at hGc
                        · simp only [hcw, Option.bind_some] at hGc
                          exact ⟨x, cw, rfl, rfl, (Option.some.inj hGc).symm⟩)
                    children word [] [] zs zs₁ out out₁ vals at' r hfold hfo hnd hsrc
                dsimp only at hrest
                obtain ⟨o, s₂, hemit, hpure⟩ := GM.bind_ok hrest
                obtain ⟨hao, hs₂⟩ := GM.pure_ok hpure
                obtain ⟨z, rfl, hran₂⟩ := single_ran hemit
                obtain ⟨zs₂, out₂⟩ := s₂
                simp only [Prod.mk.injEq] at hs₂
                obtain ⟨rfl, rfl⟩ := hs₂
                subst hao
                refine ⟨u₁ ++ [z], n₁ ++ [⟨[(z, ty)], .aggMake ty vals⟩], hran₁.trans hran₂,
                  Or.inr ⟨z, by simp, rfl⟩, fun env hv rest bo hx => ?_⟩
                rw [List.append_assoc] at hx
                obtain ⟨env₁, hp₁, hva₁, hx₁⟩ := hexec₁ env hv _ bo hx
                have hvals' : vals = valsN := by simpa using hvals
                subst hvals'
                obtain ⟨env₂, hp₂, hv₂, hx₂⟩ := aggMake_exec hva₁ hx₁
                refine ⟨env₂, hp₁.append hp₂, ?_, hx₂⟩
                have hy' : y = .agg ysN := by
                  have := Option.some.inj hyy
                  rw [hr2] at this
                  simpa using this.symm
                subst hy'
                simpa [evalAggArg] using hv₂



/-! ## `enum.extract` -/

theorem GM.run_ok {α : Type} {g : GM α} {zs left : List Nat} {a : α} {out : List HStmt} :
    GM.run g zs = .ok (a, out, left) ↔ g (zs, []) = .ok (a, (left, out)) := by
  unfold GM.run
  cases hg : g (zs, []) with
  | error e => simp
  | ok p =>
    obtain ⟨a', zs', out'⟩ := p
    simp only [Except.ok.injEq, Prod.mk.injEq]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

theorem run_enumExtractG {structs' : List (String × List Ty)} {le : LoweredEnum} {src : Operand} {V kk word : Nat}
    {ty : Ty} {zs zs' : List Nat} {out' : List HStmt} {o : Operand}
    (hfld : (le.fields[V]?).bind (·[kk]?) = some (word, ty))
    (h : enumExtractG structs' le src V kk (zs, []) = .ok (o, (zs', out'))) :
    readWordF structs' le src sizeFuel word ty (zs, []) = .ok (.op o, (zs', out')) := by
  unfold enumExtractG at h
  simp only [hfld] at h
  obtain ⟨a, s₁, hread, hmatch⟩ := GM.bind_ok h
  cases a with
  | zero t => simp only [GM.throw_apply] at hmatch; cases hmatch
  | op o' =>
    obtain ⟨rfl, hs⟩ := GM.pure_ok hmatch
    rw [← hs] at hread
    exact hread

theorem LoweredEnum.eq_of_name {structs structs' : List (String × List Ty)} {em : EnumMap} {dead : List String}
    {les : List LoweredEnum} (hT : TableOk structs structs' em dead les) {le₁ le₂ : LoweredEnum} (h₁ : le₁ ∈ les)
    (h₂ : le₂ ∈ les) (hn : le₁.enumName = le₂.enumName) : le₁ = le₂ := by
  have s₁ := hT.enums le₁ h₁
  have s₂ := hT.enums le₂ h₂
  rw [← hn] at s₂
  obtain ⟨vss₁, hv₁, -, -, -, hp₁, hf₁, htb₁⟩ := s₁.variants
  obtain ⟨vss₂, hv₂, -, -, -, hp₂, hf₂, htb₂⟩ := s₂.variants
  have hvv : vss₁ = vss₂ := Option.some.inj (hv₁.symm.trans hv₂)
  subst hvv
  have hl : le₁.loweredName = le₂.loweredName := Option.some.inj (s₁.name.symm.trans s₂.name)
  have hp : le₁.parts = le₂.parts := Option.some.inj (hp₁.symm.trans hp₂)
  have hf : le₁.fields = le₂.fields := Option.some.inj (hf₁.symm.trans hf₂)
  have htb : le₁.tagBits = le₂.tagBits := htb₁.trans htb₂.symm
  cases le₁; cases le₂
  simp_all

theorem winRes_fresh2 {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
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
    (hrun : ExecBodyO (HLang c' I) C' env' (stmts ++ rest) st' bo)
    (hgen : ∀ zs z, GM.run g zs = .ok (.var z, stmts, []) → zs.Nodup → (∀ o ∈ ops, ∀ y ∈ zs, o ≠ .var y) →
      ∃ env₁' v', PRun c' I st' env' stmts env₁' ∧ (∀ s ∈ stmts, ∀ d ∈ s.dsts, d.1 ∈ zs) ∧ env₁'[z]? = some v' ∧
        VT c' c tb.em tb.les Tv v' val ∧ ExecBodyO (HLang c' I) C' env₁' rest st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [s] rest env st bo := by
  obtain ⟨zs, z, hGM, hnd, hfresh, hz, hd, hren, hopsz⟩ := hg
  have hops' : ∀ o ∈ ops, ∀ y ∈ zs, o ≠ .var y := by
    intro o ho y hy
    by_cases hyz : y = z
    · subst hyz; exact hopsz o ho
    · exact hopsF o ho y (hfresh y hy hyz)
  obtain ⟨env₁', v', hP, hids, hres, hVT, hrest⟩ := hgen zs z hGM hnd hops'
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


theorem VT.enum_extract {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {E : String} {v' v : H.Val}
    (h : VT c' c em les (.enum E) v' v) :
    ∃ le tb t parts' fs tys wfs vss, v' = .agg (.int tb t :: parts') ∧ v = .agg [.int tb t, .agg fs] ∧ le ∈ les ∧
      le.enumName = E ∧ enumVariants c.structs E = some vss ∧ vss[t]? = some tys ∧ fs.length = tys.length ∧
      le.fields[t]? = some wfs ∧
      (∀ (k w : Nat) (lty : Ty), wfs[k]? = some (w, lty) → wordsOf c'.structs lty ≠ some 0 →
        ∃ fv', readWordVal c'.structs le sizeFuel w lty (.agg (.int tb t :: parts')) = some fv') ∧
      (∀ (k w : Nat) (lty ty : Ty) (f fv' : H.Val), wfs[k]? = some (w, lty) → wordsOf c'.structs lty ≠ some 0 →
        tys[k]? = some ty → fs[k]? = some f →
        readWordVal c'.structs le sizeFuel w lty (.agg (.int tb t :: parts')) = some fv' → VT c' c em les ty fv' f) := by
  cases h with
  | enum _ hle hE _ _ hvar htys hfs hwfs _ hread hrel _ _ => exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, hle, hE, hvar, htys, hfs, hwfs, hread, hrel⟩
  | agg _ hF => simp [Ty.fieldTys] at hF

theorem win_enumExtract {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v V kk : Nat} {F : Ty} {E : String} {le : LoweredEnum} {tys : List Ty} {a : Operand}
    {stmts rest : List HStmt} {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(v, F)], .enumExtract a V kk⟩)
    (ha : (mkCx tb f f').opTy' a = some (.enum E)) (hv : (mkCx tb f f').variant E V = some (le, tys))
    (hk : tys[kk]? = some F) (hw : wordsOf (mkCx tb f f').structs' ((mkCx tb f f').lt F) ≠ some 0)
    (hg : GenAt (mkCx tb f f') (mkCx tb f f').FreshP v [(mkCx tb f f').rn a]
      (enumExtractG (mkCx tb f f').structs' le ((mkCx tb f f').rn a) V kk) stmts)
    (hnf : (mkCx tb f f').noFold (HInst.enumExtract a V kk).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' (stmts ++ rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(v, F)], .enumExtract a V kk⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hP := T.G.hP
  obtain ⟨-, -, hrel⟩ : True ∧ True ∧ ∀ o ∈ (HInst.enumExtract a V kk).ops, ∃ x x', H.evalOp env o = some x ∧
      H.evalOp env' (renOp (S11a.renId (mkCx tb f f').ren) o) = some x' ∧
      ((mkCx tb f f').refOp o = false → x' = x) ∧
      ∀ T', (mkCx tb f f').opTy' o = some T' → VT c' c tb.em tb.les T' x' x :=
    ⟨trivial, trivial, stmt_ops_rel hag hP hb hr hs hnf hE hpi⟩
  obtain ⟨vv, vv', hvv, hvv', -, hVV⟩ := hrel a (by simp [HInst.ops])
  have hVT := hVV _ ha
  have hfv := fits_operand T hb hr hs hpi (o := a) (by simp [HInst.ops]) ha hvv
  obtain ⟨le₂, tb₁, t, parts', fs, tys₂, wfs, vss, rfl, rfl, hle₂, hE₂, hvar, htys, hfs, hwfs, hread, hrel₂⟩ :=
    hVT.enum_extract
  obtain ⟨tb₀, vs, t₀, fs₀, tys₀, hent₀, ht₀, htlt, heq, hlk, hfe⟩ := Val.fitsIn_enum_inv hfv
  cases heq
  by_cases htV : t = V
  · have htV' : V = t := htV.symm
    subst htV'
    obtain ⟨vss₂, wfs₂, hleOf, hvar₂, hvs₂, hfl₂, hmap, -⟩ := variant_spec hv
    obtain ⟨hle₁, hE₁⟩ := leOf_mem_spec hleOf
    rw [hag.les] at hle₁
    have hlee : le = le₂ := LoweredEnum.eq_of_name T.hT hle₁ hle₂ (hE₁.trans hE₂.symm)
    subst hlee
    rw [hag.structs] at hvar₂
    have hvss : vss = vss₂ := Option.some.inj (hvar.symm.trans hvar₂)
    subst hvss
    have htys' : tys = tys₂ := Option.some.inj (hvs₂.symm.trans htys)
    subst htys'
    have hwfs' : wfs = wfs₂ := Option.some.inj (hwfs.symm.trans hfl₂)
    subst hwfs'
    -- the field
    obtain ⟨p, hwk, hp2⟩ : ∃ p, wfs[kk]? = some p ∧ p.2 = (mkCx tb f f').lt F := by
      have h1 := congrArg (fun l => l[kk]?) hmap
      simp only [List.getElem?_map, hk, Option.map_some] at h1
      cases hp : wfs[kk]? with
      | none => simp [hp] at h1
      | some p => rw [hp] at h1; exact ⟨p, rfl, Option.some.inj h1⟩
    obtain ⟨w, lty⟩ := p
    simp only at hp2
    have hlen : kk < fs.length := by
      rw [hfs]; exact (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨f₀, hfk⟩ : ∃ f₀, fs[kk]? = some f₀ := ⟨fs[kk], List.getElem?_eq_getElem hlen⟩
    have hwne : wordsOf c'.structs lty ≠ some 0 := by
      rw [hp2, ← hag.structs']; exact hw
    obtain ⟨fv', hrv⟩ := hread kk w lty hwk hwne
    have hVTf := hrel₂ kk w lty F f₀ fv' hwk hwne hk hfk hrv
    -- the input's step and fits
    have hfitF : f₀.fitsIn c.structs F = true := by
      obtain ⟨-, hz⟩ := fitsEach_spec hfe
      have hvs : vss.length = vss.length := rfl
      obtain ⟨tbs, vs₂, hent₂, -, -, hall⟩ := enumVariants_spec hvar
      obtain ⟨-, hlk'⟩ := hall V tys htys
      have : tys₀ = tys := Option.some.inj (hlk.symm.trans hlk')
      subst this
      exact hz (F, f₀) (by
        rw [List.mem_iff_getElem?]
        exact ⟨kk, by simp [List.getElem?_zip_eq_some, hk, hfk]⟩)
    have hi : H.stepInst c I env st (.enumExtract a V kk) = .ok [f₀] st := by
      simp [H.stepInst, hvv, Val.enumParts, hfk]
    have hinp : HStep c I env st ⟨[(v, F)], .enumExtract a V kk⟩ (.ok [f₀] st) := .ok hi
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
    refine winRes_fresh2 T hb hr hs rfl (by simp [HInst.isFresh]) hg hopsF hinp hfitF hE hEF hff hS hrun ?_
    intro zs z hGM hnd hops
    have hGM' := GM.run_ok.mp hGM
    rw [hag.structs'] at hGM'
    have hfld : (le.fields[V]?).bind (·[kk]?) = some (w, lty) := by simp [hwfs, hwk]
    have hrw := run_enumExtractG hfld hGM'
    have hsrc : ∀ z' ∈ zs, (mkCx tb f f').rn a ≠ .var z' := fun z' hz' => hops _ (List.mem_singleton_self _) z' hz'
    obtain ⟨used, new, hran, hfrom, hexec⟩ := readWordF_run (c' := c') (I := I) (C' := C') (st' := st') le
      ((mkCx tb f f').rn a) sizeFuel w lty (.agg (.int tb₁ V :: parts')) fv' zs [] [] stmts (.op (.var z)) hrw hrv hnd hsrc
    obtain ⟨hz1, ho1, hi1⟩ := hran
    simp only [List.append_nil, List.nil_append] at hz1 ho1
    subst hz1 ho1
    obtain ⟨env₁, hp₁, hv₁, hx₁⟩ := hexec env' hvv' rest bo hrun
    refine ⟨env₁, fv', hp₁, hi1, ?_, hVTf, hx₁⟩
    simpa [evalAggArg, H.evalOp] using hv₁
  · have hi : H.stepInst c I env st (.enumExtract a V kk) = .ub := by
      simp [H.stepInst, hvv, Val.enumParts, htV]
    exact .inl ⟨.ub, Or.inl rfl, fun post => ExecBodyO.halt (.ub hi)⟩

end Fe.Sonatina.Stage3.Place.ObjLower
