import Fe.Sonatina.Stage3.Steps.ObjLowerWinsA
import Fe.Sonatina.Stage3.Steps.ObjLowerGep
import Fe.Sonatina.Stage3.Steps.ObjLowerPlain

/-!
# The reference-level enum windows of the object lowering (`s3/enumtier`, step 3)

`enum.get_tag` (a `gep` to the tag and an `mload`), and `enum.proj` (a `gep` along the path to the payload word, and a
bitcast).  The input's step leaves the state alone and gives one value, so each is `winRes_fresh` on a `PRun` of the
output's statements.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.MemLeg (ops_domAt)

theorem State.range_ptr {st : H.State} {x : H.Val} {len b o : Nat} (h : st.range x len = some (.at b o)) :
    x = .ptr b o := by
  unfold State.range at h
  by_cases hl : len = 0
  · simp [hl] at h
  · simp only [hl, if_false] at h
    cases x with
    | ptr b' o' =>
      simp only at h
      cases hb : st.blocks[b']? with
      | none => simp [hb] at h
      | some blk =>
        simp only [hb] at h
        split at h
        · simp only [Option.some.injEq, Range.at.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
        · simp at h
    | int _ _ => simp at h
    | agg _ => simp at h
    | cref _ _ _ => simp at h

theorem State.enumTagAt_some {st : H.State} {tb n t : Nat} {x : H.Val} (h : st.enumTagAt tb n x = some t) :
    ∃ b o, x = .ptr b o ∧ st.range x 32 = some (.at b o) ∧ st.load b o (.int tb) = some (.int tb t) ∧ t < n := by
  unfold State.enumTagAt at h
  cases hr : st.range x 32 with
  | none => simp [hr] at h
  | some r =>
    cases r with
    | empty => simp [hr] at h
    | «at» b o =>
      simp only [hr] at h
      by_cases hw : (st.cellsAt b o 32).all MByte.written = true
      · simp only [hw, if_true] at h
        cases hld : st.load b o (.int tb) with
        | none => simp [hld] at h
        | some v =>
          simp only [hld] at h
          cases v with
          | int bits t' =>
            simp only at h
            by_cases hlt : t' < n
            · simp only [hlt, if_true, Option.some.injEq] at h
              subst h
              refine ⟨b, o, State.range_ptr hr, rfl, ?_, hlt⟩
              rw [load_int_bits hld] at hld
              exact hld
            · simp [hlt] at h
          | ptr _ _ => simp at h
          | agg _ => simp at h
          | cref _ _ _ => simp at h
      · simp [hw] at h

theorem gepOffset_tag {structs' : List (String × List Ty)} {w : H.Val → Nat} (hw : ∀ b k, w (.int b k) = k)
    {L : String} {bits n : Nat} {ps : List Ty} (hL : structs'.lookup L = some (.int bits :: ps))
    (hn : H.sizeOf structs' sizeFuel (.struct L) = some n) :
    gepOffset structs' w (.ptr (.struct L)) [.int 64 0, .int 64 0] = some 0 := by
  simp [gepOffset, hn, hL, hw]

theorem run_enumGetTag {le : LoweredEnum} {obj : Operand} {zs left : List Nat} {o : Operand} {stmts : List HStmt}
    (h : GM.run (enumGetTagG le obj) zs = .ok (o, stmts, left)) :
    ∃ z₁ z, zs = z₁ :: z :: left ∧ o = .var z ∧
      stmts = [⟨[(z₁, .ptr (.int le.tagBits))], .gep (.ptr (.struct le.loweredName)) obj [.imm 64 0, .imm 64 0]⟩,
        ⟨[(z, .int le.tagBits)], .base (.mload (.var z₁) (.int le.tagBits))⟩] := by
  cases zs with
  | nil => exact absurd h (by intro h; cases h)
  | cons z₁ zs₁ =>
    cases zs₁ with
    | nil => exact absurd h (by intro h; cases h)
    | cons z zs' =>
      have e : GM.run (enumGetTagG le obj) (z₁ :: z :: zs') =
          .ok (.var z, [⟨[(z₁, .ptr (.int le.tagBits))], .gep (.ptr (.struct le.loweredName)) obj [.imm 64 0, .imm 64 0]⟩,
            ⟨[(z, .int le.tagBits)], .base (.mload (.var z₁) (.int le.tagBits))⟩], zs') := rfl
      rw [e] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨z₁, z, rfl, rfl, rfl⟩

theorem leOf_mem_spec {cx : Cx} {E : String} {le : LoweredEnum} (h : cx.leOf E = some le) :
    le ∈ cx.les ∧ le.enumName = E := by
  unfold Cx.leOf at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- `enum.get_tag`: a `gep` to the tag word and an `mload` of it, against the input's read of the tag. -/
theorem win_enumGetTag {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v W : Nat} {E : String} {le : LoweredEnum} {o : Operand} {stmts rest : List HStmt}
    {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(v, .int W)], .enumGetTag E o⟩)
    (ho : (mkCx tb f f').opTy' o = some (.objRef (.enum E))) (hl : (mkCx tb f f').tagged E W = some le)
    (hg : GenAt (mkCx tb f f') (mkCx tb f f').FreshP v [(mkCx tb f f').rn o] (enumGetTagG le ((mkCx tb f f').rn o))
      stmts)
    (hnf : (mkCx tb f f').noFold (HInst.enumGetTag E o).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' (stmts ++ rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(v, .int W)], .enumGetTag E o⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hP := T.G.hP
  obtain ⟨vv, vv', hvv, hvv', -, hVV⟩ := stmt_ops_rel hag hP hb hr hs hnf hE hpi o (by simp [HInst.ops])
  have hRR := (hVV _ ho).objRef_inv
  have hsc : vv.isScalar = true :=
    ref_scalar T hb hr hs hpi (by simp [H.HInst.args, H.HInst.skel, Inst.args]) ho hvv
  obtain ⟨hleOf, -, hW⟩ := tagged_spec hl
  obtain ⟨hlemem, hEq⟩ := leOf_mem_spec hleOf
  have hspec := T.hT.enums le (hag.les ▸ hlemem)
  obtain ⟨vs, hent⟩ := hspec.entry
  rw [hEq] at hent
  subst hW
  have hopsF : ∀ o' ∈ [(mkCx tb f f').rn o], ∀ y, (mkCx tb f f').FreshP y → o' ≠ .var y := by
    intro o' ho' y hy
    rw [List.mem_singleton] at ho'
    subst ho'
    cases o with
    | imm w n => simp [Cx.rn, renOp]
    | var x =>
      refine rn_ne_fresh ?_ hy
      simp only [Cx.opTy', opTy] at ho
      intro hn
      rw [hn] at ho
      cases ho
  cases hta : st.enumTagAt le.tagBits vs.length vv with
  | none =>
    exact .inl ⟨.ub, Or.inl rfl, fun post => ExecBodyO.halt (.ub (by simp [H.stepInst, hent, hvv, hsc, hta]))⟩
  | some t =>
    obtain ⟨b₀, o₀, hx, hrg, hld, hlt⟩ := State.enumTagAt_some hta
    have hvv'eq : vv' = vv := by
      rcases hRR with h | ⟨b1, o1, w, h1, h2, -⟩
      · exact h
      · rw [hx] at h2; cases h2
    have hvv'' : H.evalOp env' ((mkCx tb f f').rn o) = some (.ptr b₀ o₀) := by
      rw [← hx, ← hvv'eq]; exact hvv'
    have hrg' : st.range (.ptr b₀ o₀) 32 = some (.at b₀ o₀) := hx ▸ hrg
    have hno : o₀ + 32 < 2 ^ 256 := State.range_no_wrap (by norm_num) hrg'
    have hfl := st.load_fits_leaf (Or.inl ⟨le.tagBits, rfl⟩) hld
    have hfit : (H.Val.int le.tagBits t).fitsIn c.structs (.int le.tagBits) = true := by
      simpa [H.Val.fits, H.Val.fitsIn] using hfl
    have hval : Ty.value (.int le.tagBits) = true := by
      obtain ⟨vss, -, -, -, -, -, -, htb⟩ := hspec.variants
      simpa [Ty.value, htb] using tagBits_mem vss.length
    have hinp : HStep c I env st ⟨[(v, .int le.tagBits)], .enumGetTag E o⟩ (.ok [.int le.tagBits t] st) :=
      .ok (by simp [H.stepInst, hent, hvv, hsc, hta])
    refine winRes_fresh T hb hr hs rfl (by simp [HInst.isFresh]) hg hopsF hinp hfit hE hEF hff hS ?_ hrun
    intro zs z hGM hnd hops
    obtain ⟨z₁, z', hzs, hzz, hst⟩ := run_enumGetTag hGM
    have hzz' : z = z' := Operand.var.inj hzz
    subst hzz'
    subst hst
    obtain ⟨n, -, hn'⟩ := hspec.size
    have hgep : H.stepInst c' I env' st' (.gep (.ptr (.struct le.loweredName)) ((mkCx tb f f').rn o)
        [.imm 64 0, .imm 64 0]) = .ok [.ptr b₀ o₀] st' := by
      have hoff := gepOffset_tag (w := st'.word) (fun _ _ => rfl) hspec.table hn'
      have h0 : H.evalOp env' (.imm 64 0) = some (.int 64 0) := rfl
      have hlt256 : o₀ < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
        omega
      simp [H.stepInst, hvv'', h0, hoff, H.Val.isScalar, hlt256]
    refine ⟨(env'.insert z₁ (.ptr b₀ o₀)).insert z (.int le.tagBits t), .int le.tagBits t, ?_, ?_,
      by simp [insert_get], .int _ _⟩
    · refine .cons (env₁ := env'.insert z₁ (.ptr b₀ o₀)) (vs := [.ptr b₀ o₀]) (by simp [HInst.noAlloc])
        (by intro g as h; cases h) hgep ?_
        (.cons (vs := [.int le.tagBits t]) (by simp [HInst.noAlloc]) (by intro g as h; cases h) ?_ ?_ .nil)
      · refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
        intro q hq
        simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hq
        subst hq
        simp only [H.Val.fitsIn, decide_eq_true_eq]
        omega
      · simp [H.stepInst, H.evalOp, insert_get, hval, H.Val.isScalar, hS.range, hrg', hS.load hld]
      · refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
        intro q hq
        simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hq
        subst hq
        simpa [H.Val.fits, H.Val.fitsIn] using hfl
    · intro s' hs' d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl <;> simp only [List.mem_singleton] at hd <;> subst hd <;> simp [hzs]

theorem foldl_add_eq_sum : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.sum_cons]
    rw [foldl_add_eq_sum l (a + x)]
    omega

theorem mapM_sizeOf_lowerTyE {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {f : Nat} (hf : f ≤ sizeFuel) :
    ∀ (tys : List Ty) (ss : List Nat), (∀ F ∈ tys, Ty.live c.structs em dead f F = true) →
      tys.mapM (H.sizeOf c.structs f) = some ss → (tys.map (lowerTyE em)).mapM (H.sizeOf c'.structs f) = some ss
  | [], ss, _, h => by simpa using h
  | t :: tys, ss, hl, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, hs, ss', hss', rfl⟩ := h
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq]
    exact ⟨s, sizeOf_lowerTyE hT f hf t s (hl t (List.mem_cons_self ..)) hs, ss',
      mapM_sizeOf_lowerTyE hT hf tys ss' (fun F hF => hl F (List.mem_cons_of_mem _ hF)) hss', rfl⟩

theorem fieldWords_of_mapM {structs' : List (String × List Ty)} {vss' : List (List Ty)}
    {fields : List (List (Nat × Ty))} (h : vss'.mapM (fieldWords structs') = some fields) {t : Nat}
    {wfs : List (Nat × Ty)} {tys : List Ty} (hv : vss'[t]? = some tys) (hf : fields[t]? = some wfs) :
    fieldWords structs' tys = some wfs := by
  obtain ⟨hl, hg⟩ := getElem_of_mapM_some _ h
  have ht : t < vss'.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hv; cases hv
  have h1 := hg t ht
  rw [List.getElem?_eq_getElem ht] at hv
  rw [List.getElem?_eq_getElem (by omega)] at hf
  obtain rfl := Option.some.inj hv
  obtain rfl := Option.some.inj hf
  exact h1

/-- The offset `enum.proj` adds in the input is the one the output's `gep` along the path adds. -/
theorem enumProj_gep {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {le : LoweredEnum} (hle : le ∈ les) {E : String}
    (hEq : le.enumName = E) {vss : List (List Ty)} (hvss : enumVariants c.structs E = some vss) {V k : Nat}
    {tys : List Ty} (hV : vss[V]? = some tys) {wfs : List (Nat × Ty)} (hwfs : le.fields[V]? = some wfs) {F : Ty}
    (hk : tys[k]? = some F) {word : Nat} {lty : Ty} (hwk : wfs[k]? = some (word, lty))
    (hlv : Ty.live c.structs em dead sizeFuel (.enum E) = true) (hw : wordsOf c'.structs lty ≠ some 0)
    {p : List (Nat × Ty)} (hp : le.path c'.structs word lty = some p) {w : H.Val → Nat}
    (hwd : ∀ b k, w (.int b k) = k) :
    lty = lowerTyE em F ∧ enumFieldOffset c.structs (H.sizeOf c.structs sizeFuel) E V k = some (32 + 32 * word) ∧
      gepOffset c'.structs w (.ptr (.struct le.loweredName)) (.int 64 0 :: p.map fun q => H.Val.int 64 q.1) =
        some (32 + 32 * word) := by
  subst hEq
  have spec := hT.enums le hle
  obtain ⟨n, hsE, hsL⟩ := spec.size
  obtain ⟨tb', vs, hent, -, hlen, hlk⟩ := enumVariants_spec hvss
  obtain ⟨hVlt, hlookup⟩ := hlk V tys hV
  obtain ⟨g, hg⟩ : ∃ g, sizeFuel = g + 1 := ⟨sizeFuel - 1, by simp [sizeFuel]⟩
  have hsE' := hsE
  rw [hg] at hsE'
  obtain ⟨f', ss, hgf, hss, hsum⟩ := enum_variant_sizes hsE' hent hVlt hlookup
  have hssF : tys.mapM (H.sizeOf c.structs sizeFuel) = some ss := mapM_sizeOf_mono (by omega) hss
  have hlvg : ∀ F' ∈ tys, Ty.live c.structs em dead sizeFuel F' = true := by
    intro F' hF'
    have hlv' := hlv
    rw [hg] at hlv'
    simp only [Ty.live, Bool.and_eq_true, hvss] at hlv'
    exact live_mono g F' sizeFuel (by omega)
      (List.all_eq_true.mp (List.all_eq_true.mp hlv'.2 tys (List.mem_of_getElem? hV)) F' hF')
  have hssL : ((tys.take k).map (lowerTyE em)).mapM (H.sizeOf c'.structs sizeFuel) = some (ss.take k) :=
    mapM_sizeOf_lowerTyE hT le_rfl (tys.take k) (ss.take k) (fun F' hF' => hlvg F' (List.mem_of_mem_take hF'))
      (mapM_take hssF k)
  obtain ⟨vss', hvss', -, -, -, -, hfields, -⟩ := spec.variants
  obtain rfl : vss' = vss := Option.some.inj (hvss'.symm.trans hvss)
  have hfw := fieldWords_of_mapM hfields (t := V) (tys := tys.map (lowerTyE em)) (by simp [hV]) hwfs
  obtain ⟨hlt', ws, hws, hwordeq⟩ := fieldWords_pos hfw k word lty hwk
  have hlty : lty = lowerTyE em F := by simpa [hk] using hlt'.symm
  rw [← List.map_take] at hws
  have hsw : (ss.take k).sum = 32 * ws.sum := mapM_sizes_words (le_refl _) _ _ _ hssL hws
  refine ⟨hlty, ?_, ?_⟩
  · unfold enumFieldOffset
    simp [hent, hVlt, hlookup, hk, mapM_take hssF k, foldl_add_eq_sum]
    omega
  · obtain ⟨sk, hsk, hssk⟩ := mapM_getElem?_some hssF hk
    have hsk' : H.sizeOf c'.structs sizeFuel lty = some sk := by
      rw [hlty]; exact sizeOf_lowerTyE hT sizeFuel le_rfl F sk (hlvg F (List.mem_of_getElem? hk)) hsk
    have hwords := wordsOf_eq (le_refl sizeFuel) hsk'
    have hmul := wordsOf_mul (le_refl sizeFuel) hsk' hwords
    have hw0 : sk / 32 ≠ 0 := fun h => hw (by rw [hwords, h])
    have hsplit := congrArg List.sum (List.take_append_drop (k + 1) ss)
    rw [List.sum_append, List.take_succ, hssk] at hsplit
    simp only [List.sum_append, Option.toList_some, List.sum_cons, List.sum_nil] at hsplit
    have hword : word < (n - 32) / 32 := by omega
    exact path_gep hwd spec.table (fun q hq => WordTy.of_wordType _ _ (spec.wordType q hq)) spec.cumulative
      (f := g) (by omega) (n := n) (by rw [← hg]; exact hsL) hp hword

end Fe.Sonatina.Stage3.Place.ObjLower
