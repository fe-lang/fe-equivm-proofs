import Fe.Sonatina.Stage3.Steps.ObjLowerWins

/-!
# The input's `enum.make` (`s3/enumtier`, step 3)

What the input's `enum.make E V args` does, from the facts about its operands the body simulation holds: its fields are
the operands' values (or the zero of a `zero.T` argument), they fit the variant's field types, the value fits the enum.
It is the input side of the unfolded `enum.make` and of the fold `enum.make; obj.store`.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

theorem leOf_mem_spec {cx : Cx} {E : String} {le : LoweredEnum} (h : cx.leOf E = some le) :
    le ∈ cx.les ∧ le.enumName = E := by
  unfold Cx.leOf at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem variant_spec {cx : Cx} {E : String} {V : Nat} {le : LoweredEnum} {tys : List Ty}
    (h : cx.variant E V = some (le, tys)) :
    ∃ vss wfs, cx.leOf E = some le ∧ enumVariants cx.structs E = some vss ∧ vss[V]? = some tys ∧
      le.fields[V]? = some wfs ∧ wfs.map (·.2) = tys.map cx.lt ∧ V < 2 ^ le.tagBits ∧
      hasRef cx.structs sizeFuel (.enum E) = false := by
  unfold Cx.variant at h
  rcases hl : cx.leOf E with _ | le'
  · simp [hl] at h
  · rcases hv : enumVariants cx.structs E with _ | vss
    · simp [hl, hv] at h
    · simp only [hl, hv] at h
      rcases hV : vss[V]? with _ | tys'
      · simp [hV] at h
      · rcases hf : le'.fields[V]? with _ | wfs
        · simp [hV, hf] at h
        · simp only [hV, hf] at h
          split at h
          · rename_i hc
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact ⟨vss, wfs, rfl, rfl, hV, hf, hc.1.2, of_decide_eq_true hc.2, by simpa using hc.1.1.1.1⟩
          · simp at h

theorem hType_of_vType_enumFree (structs : List (String × List Ty)) :
    ∀ (f : Nat) (T : Ty), Ty.vType structs f T = true → Ty.enumFree structs f T = true → Ty.hType structs f T = true
  | _, .int _, h, _ => by simpa [Ty.vType, Ty.hType] using h
  | _, .ptr _, _, _ | _, .objRef _, _, _ => by simp [Ty.hType]
  | f, .unit, h, _ => by cases f <;> simp [Ty.vType] at h
  | f, .constRef _, h, _ => by cases f <;> simp [Ty.vType] at h
  | _, .enum _, _, he => by simp [Ty.enumFree] at he
  | 0, .array _ _, h, _ | 0, .struct _, h, _ => by simp [Ty.vType] at h
  | f + 1, .array e n, h, he => by
    simp only [Ty.vType] at h
    simp only [Ty.enumFree] at he
    simpa [Ty.hType] using hType_of_vType_enumFree structs f e h he
  | f + 1, .struct nm, h, he => by
    simp only [Ty.vType] at h
    simp only [Ty.enumFree] at he
    cases hl : structs.lookup nm with
    | none => simp [hl] at h
    | some fs =>
      simp only [hl, List.all_eq_true] at h
      simp only [hl, Option.getD_some, List.all_eq_true] at he
      simp only [Ty.hType, hl, List.all_eq_true]
      exact fun t ht => hType_of_vType_enumFree structs f t (h t ht) (he t ht)

theorem fitsEach_of {structs : List (String × List Ty)} :
    ∀ (vs : List H.Val) (tys : List Ty), vs.length = tys.length →
      (∀ (i : Nat) (x : H.Val) (F : Ty), vs[i]? = some x → tys[i]? = some F → x.fitsIn structs F = true) → H.Val.fitsEach structs vs tys = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: vs, F :: tys, h, hf => by
    simp only [H.Val.fitsEach, Bool.and_eq_true]
    exact ⟨hf 0 x F rfl rfl, fitsEach_of vs tys (by simpa using h) fun i y G hy hG => hf (i + 1) y G hy hG⟩

/-- The arguments of an `enum.make`, from the facts about its operands: the fields' values, and what relates each to the
    output's. -/
theorem args_input {cx : Cx} {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {env' env : HEnv}
    {args : List AggArg}
    (hop : ∀ y, AggArg.op y ∈ args → ∀ F, cx.opTy' y = some F → ∃ vx vx', H.evalOp env y = some vx ∧
      H.evalOp env' (cx.rn y) = some vx' ∧ VT c' c em les F vx' vx ∧ vx.fitsIn c.structs F = true)
    (hzero : ∀ t, AggArg.zero t ∈ args →
      ∃ z, H.evalAggArg c env (AggArg.zero t) = some z ∧ z.fitsIn c.structs t = true) :
    ∀ (as : List AggArg) (Fs : List Ty), (∀ a ∈ as, a ∈ args) → as.length = Fs.length →
      (∀ p ∈ as.zip Fs, cx.argOk p.2 p.1 = true) →
      ∃ vals, as.mapM (H.evalAggArg c env) = some vals ∧ vals.length = as.length ∧
        ∀ (i : Nat) (a : AggArg) (F : Ty) (x' : H.Val), as[i]? = some a → Fs[i]? = some F → vals[i]? = some x' →
          x'.fitsIn c.structs F = true ∧
          ((∃ y y', a = AggArg.op y ∧ H.evalOp env y = some x' ∧ H.evalOp env' (cx.rn y) = some y' ∧
              VT c' c em les F y' x') ∨
            ∃ t, a = AggArg.zero t ∧ t = F ∧ H.evalAggArg c env (AggArg.zero t) = some x')
  | [], [], _, _, _ => ⟨[], rfl, rfl, fun i a F x' h => by simp at h⟩
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: as, F :: Fs, hm, hl, hok => by
    have hok0 := hok (a, F) (by simp)
    obtain ⟨vals, hvals, hlen, hrest⟩ := args_input hop hzero as Fs (fun a' ha' => hm a' (List.mem_cons_of_mem _ ha'))
      (by simpa using hl) (fun p hp => hok p (List.mem_cons_of_mem _ hp))
    cases a with
    | op y =>
      have hty : cx.opTy' y = some F := by simpa [Cx.argOk] using hok0
      obtain ⟨vx, vx', hvx, hvx', hvt, hfit⟩ := hop y (hm _ (List.mem_cons_self ..)) F hty
      refine ⟨vx :: vals, ?_, by simp [hlen], ?_⟩
      · simp only [List.mapM_cons, H.evalAggArg, hvx, Option.bind_some, hvals, Option.pure_def]
        rfl
      · intro i a' F' x' ha hF hx
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hF hx
          subst ha; subst hF; subst hx
          exact ⟨hfit, Or.inl ⟨y, vx', rfl, hvx, hvx', hvt⟩⟩
        | succ i => exact hrest i a' F' x' ha hF hx
    | zero t =>
      have htF : t = F := by simp only [Cx.argOk, Bool.and_eq_true, beq_iff_eq] at hok0; exact hok0.1.1
      obtain ⟨z, hz, hzf⟩ := hzero t (hm _ (List.mem_cons_self ..))
      refine ⟨z :: vals, ?_, by simp [hlen], ?_⟩
      · simp only [List.mapM_cons, hz, Option.bind_some, hvals, Option.pure_def]
        rfl
      · intro i a' F' x' ha hF hx
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hF hx
          subst ha; subst hF; subst hx
          exact ⟨htF ▸ hzf, Or.inr ⟨t, rfl, htF, hz⟩⟩
        | succ i => exact hrest i a' F' x' ha hF hx

/-- The input's `enum.make E V args` steps to the enum value of the operands' values, whose fields fit the variant. -/
theorem enumMake_input {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b j : Nat}
    {blk : HBlock} {v V : Nat} {E : String} {args : List AggArg} {le : LoweredEnum} {tys : List Ty}
    {env' env : HEnv} {st : H.State} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[j]? = some ⟨[(v, .enum E)], .enumMake E V args⟩)
    (hv : (mkCx tb f f').variant E V = some (le, tys))
    (ha : (mkCx tb f f').argsOk args tys = true)
    (hz : ∀ t, AggArg.zero t ∈ args → wordsOf (mkCx tb f f').structs' ((mkCx tb f f').lt t) = some 0)
    (hnf : (mkCx tb f f').noFold (HInst.enumMake E V args).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b j env' env) (hpi : PointInv f c.structs b j env) :
    ∃ vals, H.stepInst c I env st (.enumMake E V args) = .ok [.agg [.int le.tagBits V, .agg vals]] st ∧
      vals.length = tys.length ∧ (H.Val.agg [.int le.tagBits V, .agg vals]).fitsIn c.structs (.enum E) = true ∧
      ∀ (i : Nat) (a : AggArg) (F : Ty) (x' : H.Val), args[i]? = some a → tys[i]? = some F → vals[i]? = some x' →
        x'.fitsIn c.structs F = true ∧
        ((∃ y y', a = AggArg.op y ∧ H.evalOp env y = some x' ∧ H.evalOp env' ((mkCx tb f f').rn y) = some y' ∧
            VT c' c tb.em tb.les F y' x') ∨
          ∃ t, a = AggArg.zero t ∧ t = F ∧ H.Val.zeroOf c.structs sizeFuel t = some x') := by
  have hag := mkCx_agrees T
  have hP := T.G.hP
  obtain ⟨vss, wfs, hleOf, hvss, hV, hwfs, hwmap, hVb, -⟩ := variant_spec hv
  obtain ⟨hlemem, hEq⟩ := leOf_mem_spec hleOf
  have hle : le ∈ tb.les := hag.les ▸ hlemem
  have hvss' : enumVariants c.structs E = some vss := hag.structs ▸ hvss
  have spec := T.hT.enums le hle
  rw [hEq] at spec
  obtain ⟨vs, hent⟩ := spec.entry
  obtain ⟨tb', vs', hent', -, -, hlk⟩ := enumVariants_spec hvss'
  rw [hent] at hent'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hent')
  obtain ⟨hVlt, hlookup⟩ := hlk V tys hV
  obtain ⟨vss', hvss2, -, hvt, -⟩ := spec.variants
  obtain rfl : vss' = vss := Option.some.inj (hvss2.symm.trans hvss')
  simp only [Cx.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha
  obtain ⟨hlen, hok⟩ := ha
  have hop : ∀ y, AggArg.op y ∈ args → ∀ F, (mkCx tb f f').opTy' y = some F → ∃ vx vx', H.evalOp env y = some vx ∧
      H.evalOp env' ((mkCx tb f f').rn y) = some vx' ∧ VT c' c tb.em tb.les F vx' vx ∧
        vx.fitsIn c.structs F = true := by
    intro y hy F hty
    have hyops : y ∈ (HInst.enumMake E V args).ops := by
      simp only [HInst.ops, List.mem_filterMap]
      exact ⟨AggArg.op y, hy, rfl⟩
    obtain ⟨vx, vx', hvx, hvx', -, hVV⟩ := stmt_ops_rel hag hP hb hr hs hnf hE hpi y hyops
    exact ⟨vx, vx', hvx, hvx', hVV F hty, fits_operand T hb hr hs hpi hyops hty hvx⟩
  have hzero : ∀ t, AggArg.zero t ∈ args →
      ∃ z, H.evalAggArg c env (AggArg.zero t) = some z ∧ z.fitsIn c.structs t = true := by
    intro t ht
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    obtain ⟨F, hF⟩ : ∃ F, tys[i]? = some F :=
      ⟨tys[i]'(by have := (List.getElem?_eq_some_iff.mp hi).1; omega), List.getElem?_eq_getElem _⟩
    have hzip : (args.zip tys)[i]? = some (AggArg.zero t, F) := List.getElem?_zip_eq_some.mpr ⟨hi, hF⟩
    have hargok := hok (AggArg.zero t, F) (List.mem_of_getElem? hzip)
    simp only [Cx.argOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hargok
    obtain ⟨⟨htF, hhe⟩, hhr⟩ := hargok
    subst htF
    have hw0 := hz t ht
    have hvo : Ty.value t = false ∧ Ty.isObjRef t = false := by
      cases t <;> first | exact ⟨rfl, rfl⟩ | (exfalso; simp [Cx.lt, lowerTyE, wordsOf, H.sizeOf] at hw0)
    have hh : Ty.hType c.structs sizeFuel t = true := by
      refine hType_of_vType_enumFree c.structs sizeFuel t ?_ ?_
      · exact hvt tys (List.mem_of_getElem? hV) t (List.mem_of_getElem? hF)
      · exact Ty.enumFree_of_hasEnum c.structs sizeFuel t (by rw [← hag.structs]; exact hhe)
    obtain ⟨z, hz0⟩ := Ty.hType_zeroOf c.structs sizeFuel t hh
    exact ⟨z, evalAggArg_zero_of hvo.1 hvo.2 hz0, Val.zeroOf_fitsIn c.structs sizeFuel t z hz0⟩
  obtain ⟨vals, hvals, hvl, hfacts⟩ := args_input hop hzero args tys (fun a ha => ha) hlen hok
  have hfacts' : ∀ (i : Nat) (a : AggArg) (F : Ty) (x' : H.Val), args[i]? = some a → tys[i]? = some F →
      vals[i]? = some x' → x'.fitsIn c.structs F = true ∧
      ((∃ y y', a = AggArg.op y ∧ H.evalOp env y = some x' ∧ H.evalOp env' ((mkCx tb f f').rn y) = some y' ∧
          VT c' c tb.em tb.les F y' x') ∨
        ∃ t, a = AggArg.zero t ∧ t = F ∧ H.Val.zeroOf c.structs sizeFuel t = some x') := by
    intro i a F x' ha hF hx
    obtain ⟨hf1, hf2⟩ := hfacts i a F x' ha hF hx
    refine ⟨hf1, hf2.imp id fun ⟨t, h1, h2, h3⟩ => ⟨t, h1, h2, (evalAggArg_zero_some h3).2.2⟩⟩
  have hvl' : vals.length = tys.length := by rw [hvl, hlen]
  have hfit : (H.Val.agg [.int le.tagBits V, .agg vals]).fitsIn c.structs (.enum E) = true := by
    have hvsV : vs[V] = Ty.struct (variantName E V) := enumEntry_getElem hent hVlt
    have hfe : H.Val.fitsEach c.structs vals tys = true := by
      refine fitsEach_of vals tys hvl' fun i x F hx hF => ?_
      have hi : i < args.length := by have := (List.getElem?_eq_some_iff.mp hx).1; omega
      exact (hfacts' i (args[i]'hi) F x (List.getElem?_eq_getElem hi) hF hx).1
    simp [H.Val.fitsIn, enumShape, hent, hVlt, hvsV, H.Val.fitsEach, Ty.fieldTys, hlookup, hfe, hVb]
  refine ⟨vals, ?_, hvl', hfit, hfacts'⟩
  have htb : enumTagBits c.structs E = some le.tagBits := by simp [enumTagBits, hent]
  simp only [H.stepInst, hvals, htb, hfit, ite_true]

end Fe.Sonatina.Stage3.Place.ObjLower
