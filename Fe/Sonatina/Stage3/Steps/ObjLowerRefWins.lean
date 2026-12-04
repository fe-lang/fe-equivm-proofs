import Fe.Sonatina.Stage3.Steps.ObjLowerWinsA
import Fe.Sonatina.Stage3.Steps.ObjLowerGep
import Fe.Sonatina.Stage3.Steps.ObjLowerPlain
import Fe.Sonatina.Stage3.Steps.ObjLowerFoldIn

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

/-- The statements `field_ptr` emits: a `gep` along the word's path and, if the node's type is not the field's, a bitcast. -/
theorem run_fieldPtr {structs' : List (String × List Ty)} {le : LoweredEnum} {obj : Operand} {word : Nat} {ty : Ty}
    {zs left : List Nat} {out out1 : List HStmt} {o : Operand}
    (h : fieldPtrG structs' le obj word ty (zs, out) = .ok (o, (left, out1))) (hw : wordsOf structs' ty ≠ some 0) :
    ∃ p nodeTy i, le.path structs' word ty = some p ∧ p.getLast? = some (i, nodeTy) ∧
      ((nodeTy = ty ∧ ∃ z, zs = z :: left ∧ o = .var z ∧
        out1 = out ++ [⟨[(z, .ptr nodeTy)], .gep (.ptr (.struct le.loweredName)) obj
          (.imm 64 0 :: p.map fun q => Operand.imm 64 q.1)⟩]) ∨
      (nodeTy ≠ ty ∧ ∃ z₁ z, zs = z₁ :: z :: left ∧ o = .var z ∧
        out1 = out ++ [⟨[(z₁, .ptr nodeTy)], .gep (.ptr (.struct le.loweredName)) obj
          (.imm 64 0 :: p.map fun q => Operand.imm 64 q.1)⟩,
          ⟨[(z, .ptr ty)], .base (.cast .bitcast (.var z₁) (.ptr ty))⟩])) := by
  unfold fieldPtrG at h
  cases hww : wordsOf structs' ty with
  | none => simp [hww] at h; exact absurd h (by intro h; cases h)
  | some w =>
    have hw0 : (w == 0) = false := by
      rw [hww] at hw
      simpa using hw
    simp only [hww, hw0, Bool.false_eq_true, ↓reduceIte] at h
    cases hpath : le.path structs' word ty with
    | none => simp [hpath] at h; exact absurd h (by intro h; cases h)
    | some path =>
      simp only [hpath] at h
      cases hgl : path.getLast? with
      | none => simp [hgl] at h; exact absurd h (by intro h; cases h)
      | some r =>
        obtain ⟨i, nodeTy⟩ := r
        simp only [hgl] at h
        refine ⟨path, nodeTy, i, rfl, hgl, ?_⟩
        by_cases hnt : (nodeTy == ty) = true
        · have hnt' : nodeTy = ty := beq_iff_eq.mp hnt
          simp only [hnt, ↓reduceIte] at h
          left
          refine ⟨hnt', ?_⟩
          cases zs with
          | nil => exact absurd h (by intro h; cases h)
          | cons z zs' =>
            have h' : (Except.ok (Operand.var z, (zs', out ++ [⟨[(z, nodeTy.ptr)], .gep (.ptr (.struct le.loweredName) ) obj
                (.imm 64 0 :: path.map fun q => Operand.imm 64 q.1)⟩])) :
                Except String (Operand × List Nat × List HStmt)) = Except.ok (o, (left, out1)) := h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h'
            obtain ⟨rfl, rfl, rfl⟩ := h'
            exact ⟨z, rfl, rfl, rfl⟩
        · have hnt' : (nodeTy == ty) = false := by simpa using hnt
          simp only [hnt', Bool.false_eq_true, ↓reduceIte] at h
          right
          refine ⟨fun h => hnt (by simp [h]), ?_⟩
          cases zs with
          | nil => exact absurd h (by intro h; cases h)
          | cons z₁ zs₁ =>
            cases zs₁ with
            | nil => exact absurd h (by intro h; cases h)
            | cons z zs' =>
              have h' : (Except.ok (Operand.var z, (zs', out ++ [⟨[(z₁, nodeTy.ptr)], .gep (.ptr (.struct le.loweredName)) obj
                  (.imm 64 0 :: path.map fun q => Operand.imm 64 q.1)⟩] ++
                  [⟨[(z, ty.ptr)], .base (.cast .bitcast (.var z₁) ty.ptr)⟩])) :
                  Except String (Operand × List Nat × List HStmt)) = Except.ok (o, (left, out1)) := h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h'
              obtain ⟨rfl, rfl, h2⟩ := h'
              exact ⟨z₁, z, rfl, rfl, by rw [← h2]; simp⟩

theorem run_enumProj {structs' : List (String × List Ty)} {le : LoweredEnum} {obj : Operand} {V k : Nat}
    {zs left : List Nat} {o : Operand} {stmts : List HStmt}
    (h : GM.run (enumProjG structs' le obj V k) zs = .ok (o, stmts, left)) {word : Nat} {ty : Ty}
    (hwt : (le.fields[V]?).bind (·[k]?) = some (word, ty)) (hw : wordsOf structs' ty ≠ some 0) :
    ∃ p nodeTy i, le.path structs' word ty = some p ∧ p.getLast? = some (i, nodeTy) ∧
      ((nodeTy = ty ∧ ∃ z, zs = z :: left ∧ o = .var z ∧
        stmts = [⟨[(z, .ptr nodeTy)], .gep (.ptr (.struct le.loweredName)) obj
          (.imm 64 0 :: p.map fun q => Operand.imm 64 q.1)⟩]) ∨
      (nodeTy ≠ ty ∧ ∃ z₁ z, zs = z₁ :: z :: left ∧ o = .var z ∧
        stmts = [⟨[(z₁, .ptr nodeTy)], .gep (.ptr (.struct le.loweredName)) obj
          (.imm 64 0 :: p.map fun q => Operand.imm 64 q.1)⟩,
          ⟨[(z, .ptr ty)], .base (.cast .bitcast (.var z₁) (.ptr ty))⟩])) := by
  unfold GM.run enumProjG at h
  simp only [hwt] at h
  cases hfp : fieldPtrG structs' le obj word ty (zs, []) with
  | error e => simp [hfp] at h
  | ok r =>
    obtain ⟨o', zs', out'⟩ := r
    simp only [hfp, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨p, nodeTy, i, hp, hgl, hc⟩ := run_fieldPtr hfp hw
    refine ⟨p, nodeTy, i, hp, hgl, ?_⟩
    simpa using hc

/-- The value `gep` and `enum.proj` give: the address moved by `off`. -/
def shiftVal : H.Val → Nat → H.Val
  | .ptr b o, off => .ptr b ((o + off) % 2 ^ 256)
  | .int _ n, off => .int 256 ((n + off) % 2 ^ 256)
  | v, _ => v

theorem shiftVal_fits {x : H.Val} (hsc : x.isScalar = true) (off : Nat) (structs : List (String × List Ty)) (U : Ty)
    (hU : (∃ P, U = .ptr P) ∨ ∃ P, U = .objRef P) : (shiftVal x off).fitsIn structs U = true := by
  cases x with
  | ptr b o =>
    rcases hU with ⟨P, rfl⟩ | ⟨P, rfl⟩ <;> simp [shiftVal, H.Val.fitsIn, Nat.mod_lt]
  | int bits n =>
    rcases hU with ⟨P, rfl⟩ | ⟨P, rfl⟩ <;> simp [shiftVal, H.Val.fitsIn, Nat.mod_lt]
  | agg _ => simp [H.Val.isScalar] at hsc
  | cref _ _ _ => simp [H.Val.isScalar] at hsc

theorem shiftVal_rel {x' x : H.Val} (hr : RefRel x' x) (off : Nat) : RefRel (shiftVal x' off) (shiftVal x off) := by
  rcases hr with rfl | ⟨b, o, w, rfl, rfl, hw⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨b, (o + off) % 2 ^ 256, (w + off) % 2 ^ 256, rfl, rfl, Nat.mod_lt _ (by positivity)⟩

theorem mapM_imm (env : HEnv) : ∀ (p : List (Nat × Ty)),
    (p.map fun q => Operand.imm 64 q.1).mapM (H.evalOp env) = some (p.map fun q => H.Val.int 64 q.1)
  | [] => rfl
  | q :: p => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    rw [mapM_imm env p]
    rfl

theorem stepInst_gep_shift {c' : H.Ctx} {I : ExecutionEnv} {env' : HEnv} {st' : H.State} {obj : Operand}
    {vv' : H.Val} (hv : H.evalOp env' obj = some vv') (hsc : vv'.isScalar = true) {L : String}
    {p : List (Nat × Ty)} {off : Nat}
    (hoff : gepOffset c'.structs st'.word (.ptr (.struct L)) (.int 64 0 :: p.map fun q => H.Val.int 64 q.1) = some off) :
    H.stepInst c' I env' st' (.gep (.ptr (.struct L)) obj (.imm 64 0 :: p.map fun q => Operand.imm 64 q.1)) =
      .ok [shiftVal vv' off] st' := by
  have hm : (Operand.imm 64 0 :: p.map fun q => Operand.imm 64 q.1).mapM (H.evalOp env') =
      some (H.Val.int 64 0 :: p.map fun q => H.Val.int 64 q.1) := by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    rw [mapM_imm env' p]
    rfl
  have hall : (H.Val.int 64 0 :: p.map fun q => H.Val.int 64 q.1).all H.Val.isScalar = true := by
    simp [List.all_map, Function.comp_def, H.Val.isScalar]
  cases vv' with
  | ptr b o => simp [H.stepInst, hv, hm, hsc, hall, hoff, shiftVal]
  | int bits n => simp [H.stepInst, hv, hm, hsc, hall, hoff, shiftVal]
  | agg _ => simp [H.Val.isScalar] at hsc
  | cref _ _ _ => simp [H.Val.isScalar] at hsc

/-- `enum.proj`: a `gep` along the payload word's path (and a bitcast to the field's type), against the input's
    address arithmetic. -/
theorem win_enumProj {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b j : Nat}
    {blk : HBlock} {v V k : Nat} {E : String} {F : Ty} {le : LoweredEnum} {tys : List Ty} {o : Operand}
    {stmts rest : List HStmt} {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[j]? = some ⟨[(v, .objRef F)], .enumProj E o V k⟩)
    (ho : (mkCx tb f f').opTy' o = some (.objRef (.enum E))) (hv : (mkCx tb f f').variant E V = some (le, tys))
    (hk : tys[k]? = some F) (hw : wordsOf (mkCx tb f f').structs' ((mkCx tb f f').lt F) ≠ some 0)
    (hg : GenAt (mkCx tb f f') (mkCx tb f f').FreshP v [(mkCx tb f f').rn o]
      (enumProjG (mkCx tb f f').structs' le ((mkCx tb f f').rn o) V k) stmts)
    (hlv : liveTy (mkCx tb f f').structs (mkCx tb f f').em (mkCx tb f f').dead sizeFuel (.enum E) = true)
    (hnf : (mkCx tb f f').noFold (HInst.enumProj E o V k).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b j env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b j env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' (stmts ++ rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b j [⟨[(v, .objRef F)], .enumProj E o V k⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hP := T.G.hP
  obtain ⟨vv, vv', hvv, hvv', -, hVV⟩ := stmt_ops_rel hag hP hb hr hs hnf hE hpi o (by simp [HInst.ops])
  have hRR := (hVV _ ho).objRef_inv
  have hsc : vv.isScalar = true :=
    ref_scalar T hb hr hs hpi (by simp [H.HInst.args, H.HInst.skel, Inst.args]) ho hvv
  have hsc' : vv'.isScalar = true := by
    rcases hRR with rfl | ⟨b1, o1, w, rfl, -, -⟩
    · exact hsc
    · rfl
  obtain ⟨vss, wfs, hleOf, hvss, hV, hwfs, hwmap, -, -⟩ := variant_spec hv
  obtain ⟨hlemem, hEq⟩ := leOf_mem_spec hleOf
  have hle : le ∈ tb.les := hag.les ▸ hlemem
  have hvss' : enumVariants c.structs E = some vss := hag.structs ▸ hvss
  have hlive := live_of_liveTy T hlv
  obtain ⟨⟨word, lty⟩, hwk, hlty⟩ : ∃ q, wfs[k]? = some q ∧ q.2 = (mkCx tb f f').lt F := by
    have := congrArg (fun l => l[k]?) hwmap
    simp only [List.getElem?_map, hk, Option.map_some] at this
    cases hq : wfs[k]? with
    | none => simp [hq] at this
    | some q => simp only [hq, Option.map_some, Option.some.injEq] at this; exact ⟨q, rfl, this⟩
  simp only at hlty
  have hwc : wordsOf (mkCx tb f f').structs' lty ≠ some 0 := by rw [hlty]; exact hw
  have hw' : wordsOf c'.structs lty ≠ some 0 := by rw [← hag.structs']; exact hwc
  have hwt : (le.fields[V]?).bind (·[k]?) = some (word, lty) := by simp [hwfs, hwk]
  have hg0 := hg
  obtain ⟨zs₀, z₀, hGM₀, -⟩ := hg0
  obtain ⟨p, nodeTy, i, hp, hgl, -⟩ := run_enumProj hGM₀ hwt hwc
  have hp' : le.path c'.structs word lty = some p := by rw [← hag.structs']; exact hp
  obtain ⟨hlty', hoff, hgoff⟩ := enumProj_gep T.hT hle hEq hvss' hV hwfs hk hwk hlive hw' hp' (w := st'.word)
    (fun _ _ => rfl)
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
  have hinp : HStep c I env st ⟨[(v, .objRef F)], .enumProj E o V k⟩ (.ok [shiftVal vv (32 + 32 * word)] st) := by
    refine .ok ?_
    cases vv with
    | ptr b₀ o₀ => simp [H.stepInst, hoff, hvv, shiftVal]
    | int bits n => simp [H.stepInst, hoff, hvv, shiftVal]
    | agg _ => simp [H.Val.isScalar] at hsc
    | cref _ _ _ => simp [H.Val.isScalar] at hsc
  refine winRes_fresh T hb hr hs rfl (by simp [HInst.isFresh]) hg hopsF hinp
    (shiftVal_fits hsc _ _ _ (Or.inr ⟨F, rfl⟩)) hE hEF hff hS ?_ hrun
  intro zs z hGM hnd hops
  obtain ⟨p', nodeTy', i', hp2, hgl2, hcase⟩ := run_enumProj hGM hwt hwc
  obtain rfl : p' = p := Option.some.inj (hp2.symm.trans hp)
  have hvv'' : H.evalOp env' ((mkCx tb f f').rn o) = some vv' := hvv'
  have hgep := stepInst_gep_shift (c' := c') (I := I) (st' := st') hvv'' hsc' hgoff
  have hfitP : ∀ (U : Ty) (hU : (∃ P, U = .ptr P) ∨ ∃ P, U = .objRef P),
      (shiftVal vv' (32 + 32 * word)).fitsIn c'.structs U = true := fun U hU => shiftVal_fits hsc' _ _ U hU
  have hVTo : VT c' c tb.em tb.les (.objRef F) (shiftVal vv' (32 + 32 * word)) (shiftVal vv (32 + 32 * word)) :=
    .objRef F (shiftVal_rel hRR _)
  rcases hcase with ⟨hnt, z', hzs, hzz, hst⟩ | ⟨hnt, z₁, z', hzs, hzz, hst⟩
  · have hzz' : z = z' := Operand.var.inj hzz
    subst hzz'
    subst hst
    refine ⟨env'.insert z (shiftVal vv' (32 + 32 * word)), shiftVal vv' (32 + 32 * word), ?_, ?_,
      by simp [insert_get], hVTo⟩
    · refine .cons (vs := [shiftVal vv' (32 + 32 * word)]) (by simp [HInst.noAlloc]) (by intro g as h; cases h)
        hgep ?_ .nil
      refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
      intro q hq
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hq
      subst hq
      exact hfitP _ (Or.inl ⟨_, rfl⟩)
    · intro s' hs' d hd
      simp only [List.mem_singleton] at hs'
      subst hs'
      simp only [List.mem_singleton] at hd
      subst hd
      simp [hzs]
  · have hzz' : z = z' := Operand.var.inj hzz
    subst hzz'
    subst hst
    have hcast : H.stepInst c' I (env'.insert z₁ (shiftVal vv' (32 + 32 * word))) st'
        (.base (.cast .bitcast (.var z₁) (.ptr lty))) = .ok [shiftVal vv' (32 + 32 * word)] st' := by
      cases vv' with
      | ptr b₀ o₀ => simp [H.stepInst, H.evalOp, insert_get, shiftVal, H.Val.isScalar, castVal, Ty.value]
      | int bits n => simp [H.stepInst, H.evalOp, insert_get, shiftVal, H.Val.isScalar, castVal, Ty.value]
      | agg _ => simp [H.Val.isScalar] at hsc'
      | cref _ _ _ => simp [H.Val.isScalar] at hsc'
    refine ⟨(env'.insert z₁ (shiftVal vv' (32 + 32 * word))).insert z (shiftVal vv' (32 + 32 * word)),
      shiftVal vv' (32 + 32 * word), ?_, ?_, by simp [insert_get], hVTo⟩
    · refine .cons (env₁ := env'.insert z₁ (shiftVal vv' (32 + 32 * word))) (vs := [shiftVal vv' (32 + 32 * word)])
        (by simp [HInst.noAlloc]) (by intro g as h; cases h) hgep ?_
        (.cons (vs := [shiftVal vv' (32 + 32 * word)]) (by simp [HInst.noAlloc]) (by intro g as h; cases h) hcast ?_ .nil)
      · refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
        intro q hq
        simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hq
        subst hq
        exact hfitP _ (Or.inl ⟨_, rfl⟩)
      · refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
        intro q hq
        simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hq
        subst hq
        exact hfitP _ (Or.inl ⟨_, rfl⟩)
    · intro s' hs' d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl <;> simp only [List.mem_singleton] at hd <;> subst hd <;> simp [hzs]

/-! ## The dispatch lemmas -/

theorem winSim_enumGetTag {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} {out rest : List HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo) {dsts : List (Nat × Ty)} {E : String} {o : Operand}
    (hs : blk.body[k]? = some ⟨dsts, .enumGetTag E o⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .enumGetTag E o⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.enumGetTag E o).ops = true) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .enumGetTag E o⟩] rest env st bo := by
  cases hw with
  | enumGetTag hl ho hg hsz hlv => exact win_enumGetTag T hb hr hs ho hl hg hnf hE hEF hpi hff hS hrun
  | plain hn _ => simp [HInst.isObj] at hn

theorem winSim_enumAssertVariantRef {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} {out rest : List HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo) {dsts : List (Nat × Ty)} {E : String} {o : Operand}
    {V : Nat} (hs : blk.body[k]? = some ⟨dsts, .enumAssertVariantRef E o V⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .enumAssertVariantRef E o V⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.enumAssertVariantRef E o V).ops = true) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .enumAssertVariantRef E o V⟩] rest env st bo := by
  cases hw with
  | enumAssertVariantRef hvs hV hl hd hren hch hsz hlv =>
    exact win_enumAssertVariantRef T hb hr hs hvs hd hren hnf hE hEF hpi hff hS hrun
  | plain hn _ => simp [HInst.isObj] at hn

theorem winSim_enumProj {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b j : Nat}
    {blk : HBlock} {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} {out rest : List HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b j env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b j env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo) {dsts : List (Nat × Ty)} {E : String} {o : Operand}
    {V k : Nat} (hs : blk.body[j]? = some ⟨dsts, .enumProj E o V k⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .enumProj E o V k⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.enumProj E o V k).ops = true) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b j [⟨dsts, .enumProj E o V k⟩] rest env st bo := by
  cases hw with
  | enumProj ho hv hk hw hg hsz hlv => exact win_enumProj T hb hr hs ho hv hk hw hg hlv hnf hE hEF hpi hff hS hrun
  | plain hn _ => simp [HInst.isObj] at hn

end Fe.Sonatina.Stage3.Place.ObjLower
