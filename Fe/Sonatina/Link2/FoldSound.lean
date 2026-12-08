import Fe.Sonatina.Link2.Fold

/-!
# The evaluator of folds is the specification (tip T4c1)

Each mirror of `Fold.lean` is the helper it mirrors where it gives a value: `helper … = pure x` for every host, `ρ` and
`σ` (`binaryP_eq`, `unaryP_eq`, `castP_eq`, `constP_eq`, `exprP_eq`, `scalarArgsP_eq`, `intrinsicP_eq`, `enterP_eq`,
`jumpP_eq`).  From them, the machine's steps, with the cells and the world unchanged: a run of `runS` is the machine's
run of the same frames (`runS_sound`); a call `callP` evaluates returns its value (`callP_sound`, the tie lemma); a
`define` whose value `foldP` computes from known values steps to the frame with that value defined (`foldP_steps`).
-/

namespace Fe.Link2.Fold

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem

variable {ρ σ : Type}

/-! ## `Option` against a monad -/

theorem list_mapM_some {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f : α → Option β} {g : α → m β}
    (hfg : ∀ a b, f a = some b → g a = pure b) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.mapM g = pure ys
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    rw [List.mapM_cons, hfg x y hy, pure_bind, list_mapM_some hfg hys', pure_bind]

theorem array_mapM_some {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f : α → Option β}
    {g : α → m β} (hfg : ∀ a b, f a = some b → g a = pure b) {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) : xs.mapM g = pure ys := by
  rw [Array.mapM_eq_mapM_toList] at h ⊢
  simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, rfl⟩ := h
  rw [list_mapM_some hfg hl, map_pure]

theorem list_foldlM_some {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f : β → α → Option β}
    {g : β → α → m β} (hfg : ∀ b a b', f b a = some b' → g b a = pure b') :
    ∀ {l : List α} {b r : β}, l.foldlM f b = some r → l.foldlM g b = pure r
  | [], b, r, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | a :: l, b, r, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b', hb', h⟩ := h
    rw [List.foldlM_cons, hfg b a b' hb', pure_bind, list_foldlM_some hfg h]

theorem list_foldlM_inv {α β : Type} {f : β → α → Option β} {Q : β → Prop}
    (hf : ∀ b a b', f b a = some b' → Q b → Q b') :
    ∀ {l : List α} {b r : β}, l.foldlM f b = some r → Q b → Q r
  | [], b, r, h, hq => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    exact h ▸ hq
  | a :: l, b, r, h, hq => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b', hb', h⟩ := h
    exact list_foldlM_inv hf h (hf b a b' hb' hq)

/-! ## Operators, casts, constants -/

theorem opP_eq {α : Type} {r : OpResult α} {a : α} (h : opP r = some a) : (liftOp r : InterpM ρ σ α) = pure a := by
  cases r with
  | ok a' =>
    simp only [opP, Option.some.injEq] at h
    subst h
    rfl
  | error e => simp [opP] at h

theorem typeInfo_eq {P : Program} {ty : TypeId} {info : TypeInfo} (h : P.types[ty]? = some info) :
    (typeInfo P ty : InterpM ρ σ TypeInfo) = pure info := by
  simp only [typeInfo, h, expectSome_some]

theorem intTyOf_eq {P : Program} {ty : TypeId} {t : Sem.IntTy} (h : intTy? P ty = some t) :
    (intTyOf P ty : InterpM ρ σ Sem.IntTy) = pure t := by
  simp only [intTyOf, h, expectSome_some]

theorem value_eq {fr : Frame} {v : ValueId} {x : Value} (h : fr.env[v]? = some (some x)) :
    (fr.value v : InterpM ρ σ Value) = pure x := by
  simp only [Frame.value, h]

theorem valueTy_eq {fr : Frame} {v : ValueId} {info : ValueInfo} (h : fr.body.values[v]? = some info) :
    (fr.valueTy v : InterpM ρ σ TypeId) = pure info.ty := by
  simp only [Frame.valueTy, h, expectSome_some, map_pure]

theorem valP_some {fr : Frame} {v : ValueId} {x : Value} (h : valP fr v = some x) : fr.env[v]? = some (some x) := by
  unfold valP at h
  split at h
  · next y hy => cases h; exact hy
  · cases h

theorem binaryP_eq {P : Program} {ty : TypeId} {op : BinOp} {a b x : Value} (h : binaryP P ty op a b = some x) :
    (binaryValue P ty op a b : InterpM ρ σ Value) = pure x := by
  cases a <;> cases b
  all_goals try (simp [binaryP] at h; done)
  case int.int m n =>
    cases op
    case comp c =>
      simp only [binaryP, Option.some.injEq] at h
      subst h
      rfl
    all_goals
      simp only [binaryP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨t, ht, z, hz, rfl⟩ := h
      simp only [binaryValue, intTyOf_eq ht, pure_bind, opP_eq hz, map_pure]
  case bool.bool p q =>
    cases op
    case comp c =>
      cases c <;> first
        | (simp [binaryP] at h; done)
        | (simp only [binaryP, Option.some.injEq] at h; subst h; rfl)
    all_goals first
      | (simp [binaryP] at h; done)
      | (simp only [binaryP, Option.some.injEq] at h; subst h; rfl)

theorem unaryP_eq {P : Program} {ty : TypeId} {op : UnOp} {a x : Value} (h : unaryP P ty op a = some x) :
    (unaryValue P ty op a : InterpM ρ σ Value) = pure x := by
  cases op <;> cases a
  all_goals try (simp [unaryP] at h; done)
  case neg.int o n =>
    simp only [unaryP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, ht, z, hz, rfl⟩ := h
    simp only [unaryValue, intTyOf_eq ht, pure_bind, opP_eq hz, map_pure]
  case not.bool c =>
    simp only [unaryP, Option.some.injEq] at h
    subst h
    rfl
  case bitNot.int n =>
    simp only [unaryP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, ht, rfl⟩ := h
    simp only [unaryValue, intTyOf_eq ht, pure_bind]

theorem castWrapP_eq {P : Program} {from_ dst : TypeId} {v x : Value} (h : castWrapP P from_ dst v = some x)
    (fuel : Nat) : (castWrap P fuel from_ dst v : InterpM ρ σ Value) = pure x := by
  simp only [castWrapP, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨fi, hfi, ti, hti, h⟩ := h
  -- No equation lemma for `castWrap` (see fe-spec's `castValue_int'`): unfold it through `Nat.brecOn`.
  cases fuel <;>
  · delta castWrap
    dsimp only [Nat.brecOn, Nat.brecOn.go]
    show castWrap._f P _ _ from_ dst v = _
    delta castWrap._f
    dsimp only
    simp only [typeInfo_eq hfi, typeInfo_eq hti, pure_bind]
    generalize fi.kind = kf at h ⊢
    generalize ti.kind = kt at h ⊢
    split at h <;> first | (cases h; rfl) | cases h

theorem castP_eq {P : Program} {from_ dst : TypeId} {v x : Value} (h : castP P from_ dst v = some x) (fuel : Nat) :
    (castValue P fuel from_ dst v : InterpM ρ σ Value) = pure x := by
  simp only [castP, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨info, hi, h⟩ := h
  split at h
  · cases h
  · next hof =>
    have hn : oneField info = none := Option.not_isSome_iff_eq_none.mp hof
    simp only [castValue]
    rw [peelScalar]
    simp only [typeInfo_eq hi, pure_bind, hn]
    exact castWrapP_eq h fuel

mutual

theorem constP_eq {P : Program} (host : Fe.Host.Host ρ σ) :
    ∀ {c : ConstValue} {x : Value}, constP P c = some x → (constValue P host c : InterpM ρ σ Value) = pure x
  | .unit, x, h => by
    simp only [constP, Option.some.injEq] at h
    subst h
    rfl
  | .bool _ b, x, h => by
    simp only [constP, Option.some.injEq] at h
    subst h
    rfl
  | .int ty n, x, h => by
    simp only [constP] at h
    split at h
    · next t ht =>
      split at h
      · next hf => cases h; simp only [constValue, ht, hf, ite_true]
      · cases h
    · cases h
  | .bytes .., x, h => by simp [constP] at h
  | .tuple _ ⟨elems⟩, x, h => by
    simp only [constP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    simp only [constValue, constsP_eq host hvs, pure_bind]
  | .struct _ ⟨elems⟩, x, h => by
    simp only [constP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    simp only [constValue, constsP_eq host hvs, pure_bind]
  | .array _ ⟨elems⟩, x, h => by
    simp only [constP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    simp only [constValue, constsP_eq host hvs, pure_bind]
  | .enum _ variant ⟨fields⟩, x, h => by
    simp only [constP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    simp only [constValue, constsP_eq host hvs, pure_bind]

theorem constsP_eq {P : Program} (host : Fe.Host.Host ρ σ) :
    ∀ {cs : List ConstValue} {xs : List Value}, constsP P cs = some xs →
      (constValues P host cs : InterpM ρ σ (List Value)) = pure xs
  | [], xs, h => by
    simp only [constsP, Option.some.injEq] at h
    subst h
    rfl
  | c :: cs, xs, h => by
    simp only [constsP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    simp only [constValues, constP_eq host hv, constsP_eq host hvs, pure_bind]

end

/-! ## Expressions and intrinsics -/

theorem exprP_eq {P : Program} (host : Fe.Host.Host ρ σ) {fr : Frame} {b : Body} {val : ValueId → Option Value}
    {e : Expr} {x : Value} (hb : fr.body = b) (hval : ∀ u y, val u = some y → fr.env[u]? = some (some y))
    (h : exprP P b val e = some x) : (evalExpr P host fr e : InterpM ρ σ (Value × Frame)) = pure (x, fr) := by
  subst hb
  have hv : ∀ u y, val u = some y → (fr.value u : InterpM ρ σ Value) = pure y := fun u y h => value_eq (hval u y h)
  cases e
  case forward src =>
    simp only [exprP] at h
    simp only [evalExpr, hv _ _ h, pure_bind]
  case «const» c =>
    cases c
    case value c | description c | evidence c =>
      simp only [exprP] at h
      simp only [evalExpr, constP_eq host h, pure_bind]
    case «ref» f ty o =>
      cases o with
      | none => simp [exprP] at h
      | some c =>
        simp only [exprP] at h
        simp only [evalExpr, constP_eq host h, pure_bind]
    case invalid => simp [exprP] at h
  case unary op u =>
    simp only [exprP, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨info, hinfo, a, ha, h⟩ := h
    simp only [evalExpr, valueTy_eq hinfo, hv _ _ ha, unaryP_eq h, pure_bind]
  case binary op p q =>
    simp only [exprP, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨info, hinfo, a, ha, c, hc, h⟩ := h
    simp only [evalExpr, valueTy_eq hinfo, hv _ _ ha, hv _ _ hc, binaryP_eq h, pure_bind]
  case scalarCast u dst =>
    simp only [exprP, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨info, hinfo, a, ha, h⟩ := h
    simp only [evalExpr, valueTy_eq hinfo, hv _ _ ha, castP_eq h, pure_bind]
  case aggregateMake ty fields =>
    simp only [exprP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    have hm : (fields.mapM (fun o => fr.value o.value) : InterpM ρ σ (Array Value)) = pure vs :=
      array_mapM_some (f := fun o : Operand => val o.value) (fun o y h => hv _ _ h) hvs
    simp only [evalExpr]
    rw [hm, pure_bind]
  case enumMake ty variant fields =>
    simp only [exprP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    have hm : (fields.mapM (fun o => fr.value o.value) : InterpM ρ σ (Array Value)) = pure vs :=
      array_mapM_some (f := fun o : Operand => val o.value) (fun o y h => hv _ _ h) hvs
    simp only [evalExpr]
    rw [hm, pure_bind]
  case structuralRepack src mapping =>
    simp only [exprP] at h
    simp only [evalExpr, hv _ _ h, pure_bind]
  all_goals simp [exprP] at h

theorem scalarArgsP_eq {P : Program} (host : Fe.Host.Host ρ σ) (keep : Bool) {params : Array TypeId}
    {args : Array Value} {r : Array TypeId × Array Value} (h : scalarArgsP P params args = some r) :
    (scalarArgs P host keep params args : InterpM ρ σ (Array TypeId × Array Value)) = pure r := by
  simp only [scalarArgsP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨typed, ht, rfl⟩ := h
  simp only [scalarArgs]
  rw [array_mapM_some ?_ ht, pure_bind]
  rintro ⟨param, arg⟩ y hy
  simp only [Option.bind_eq_some_iff] at hy
  obtain ⟨info, hi, hy⟩ := hy
  simp only [typeInfo_eq hi, pure_bind]
  cases hk : info.kind <;> simp only [hk, Option.some.injEq] at hy ⊢
  all_goals first
    | (subst hy; rfl)
    | (cases arg <;> simp only [reduceCtorEq, Option.some.injEq] at hy ⊢ <;> subst hy <;> rfl)

theorem intrinsicP_builtin {P : Program} {name : Builtin} {params : Array TypeId} {result : TypeId}
    {args : Array Value} : intrinsicP P (.builtin name) params result args = none := by
  unfold intrinsicP
  split
  · rfl
  · cases scalarArgsP P params args <;> rfl

theorem intrinsicP_eq {P : Program} (host : Fe.Host.Host ρ σ) {kind : IntrinsicKind} {params : Array TypeId}
    {result : TypeId} (tyArgs : Array TypeId) {args : Array Value} {x : Value}
    (h : intrinsicP P kind params result args = some x) :
    (intrinsic P host kind params result tyArgs args : InterpM ρ σ Value) = pure x := by
  unfold intrinsicP at h
  split at h
  · cases h
  next hne =>
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ps, as⟩, hsa, h⟩ := h
  have h0 : (ps[0]? <|> some result) = some (ps[0]?.getD result) := by cases ps[0]? <;> rfl
  have hs := scalarArgsP_eq (ρ := ρ) (σ := σ) host (kind matches .builtin .Clear) hsa
  cases kind
  case bitcast =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    unfold intrinsic
    simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_bind, hs, h0, expectSome_some, ha, castP_eq h]
  case numeric op =>
    cases op
    case binary bop =>
      simp only at h
      split at h
      · next a b hab =>
        unfold intrinsic
        simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_bind, hs, h0, expectSome_some, hab, binaryP_eq h]
      · cases h
    case unary uop =>
      simp only at h
      split at h
      · next a ha =>
        unfold intrinsic
        simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_bind, hs, h0, expectSome_some, ha, unaryP_eq h]
      · cases h
    all_goals simp at h
  all_goals simp at h

/-! ## Frames -/

/-- A frame of the evaluator's: no work, no call pending, nothing open, no drop flag updated. -/
structure FrOk (fr : Frame) : Prop where
  work : fr.work = []
  pending : fr.pending = none
  sessions : fr.sessions = #[]
  borrows : fr.borrows = #[]
  flags : NoFlags fr.body

theorem FrOk.setVal {fr : Frame} (h : FrOk fr) (v : ValueId) (x : Value) : FrOk (fr.setVal v x) :=
  ⟨h.work, h.pending, h.sessions, h.borrows, h.flags⟩

theorem FrOk.setVal_succ {fr : Frame} (h : FrOk fr) (v : ValueId) (x : Value) : FrOk (fr.setVal v x).succ :=
  ⟨rfl, h.pending, h.sessions, h.borrows, h.flags⟩

theorem noFlags_of_bool {b : Body} (h : noFlags b = true) : NoFlags b := by
  intro d hd
  simp only [noFlags, hd, Option.all_some, Array.isEmpty_iff] at h
  exact h

theorem inputP_some {P : Program} {args : Array Value} {fr fr' : Frame} {input : Input}
    (h : inputP P args fr input = some fr') : ∃ v x, fr' = fr.setVal v x := by
  unfold inputP at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨info, -, arg, -, tinfo, -, h⟩ := h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
      exact ⟨_, _, rfl⟩
    · cases h
  · cases h

theorem materialize_eq {P : Program} {ty : TypeId} {tinfo : TypeInfo} {v : Value} (hti : P.types[ty]? = some tinfo)
    (hc : ¬isCap tinfo.kind = true) : (materialize P ty v : InterpM ρ σ Value) = pure v := by
  unfold materialize
  simp only [typeInfo_eq hti, pure_bind]
  cases hk : tinfo.kind <;> simp_all [isCap]

theorem enterP_eq {P : Program} (host : Fe.Host.Host ρ σ) {g : FuncId} {f : Func} {owner : Owner}
    {proj dimpl : Bool} {res : TypeId} {b : Body} {args : Array Value} {fr : Frame}
    (hf : P.funcs[g]? = some f) (hk : f.kind = .body owner proj dimpl res b) (h : enterP P g b args = some fr) :
    (enter P host g args #[] : InterpM ρ σ Frame) = pure fr ∧ FrOk fr ∧ fr.body = b := by
  unfold enterP at h
  split at h
  · next hc =>
    obtain ⟨hpc, hroots, hfl⟩ := hc
    have hnf := noFlags_of_bool hfl
    rw [← Array.foldlM_toList] at h
    refine ⟨?_, ?_⟩
    · unfold enter
      simp only [hf, expectSome_some, pure_bind, hk, hpc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [array_mapM_of (g := fun _ => (none : Option Ref))]
      · simp (disch := exact hnf) only [pure_bind, applyFlags_eq]
        rw [← Array.foldlM_toList]
        refine list_foldlM_some ?_ h
        intro fr₁ input fr₂ hin
        obtain ⟨inp, tgt⟩ := input
        cases inp with
        | effect p => cases tgt <;> simp [inputP] at hin
        | param index sp sc =>
          cases tgt with
          | root r => simp [inputP] at hin
          | value v =>
            simp only [inputP, Option.bind_eq_bind, Option.bind_eq_some_iff] at hin
            obtain ⟨info, hinfo, arg, harg, tinfo, hti, hin⟩ := hin
            split at hin
            · cases hin
            next hcap =>
            split at hin
            · cases hin
            next href =>
            split at hin
            · next hv =>
              cases hin
              simp only [valueTy_eq hinfo, expectSome_some, harg, pure_bind]
              split
              all_goals first
                | (simp [isRef] at href; done)
                | simp only [pure_bind, materialize_eq hti hcap, define_eq hv]
            · cases hin
      · intro info hin
        have := Array.all_eq_true_iff_forall_mem.mp hroots info hin
        unfold pureRoot at this
        split at this <;> simp_all
    · refine list_foldlM_inv (Q := fun g => FrOk g ∧ g.body = b) ?_ h ⟨⟨rfl, rfl, rfl, rfl, hnf⟩, rfl⟩
      intro g input g' hin hq
      obtain ⟨v, x, rfl⟩ := inputP_some hin
      exact ⟨hq.1.setVal v x, hq.2⟩
  · cases h

theorem jumpP_eq {fr fr' : Frame} {target : Successor} (hok : FrOk fr) (h : jumpP fr target = some fr') :
    (jump fr target : InterpM ρ σ Frame) = pure fr' ∧ FrOk fr' ∧ fr'.body = fr.body := by
  simp only [jumpP, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨blk, hblk, h⟩ := h
  split at h
  · cases h
  next hne =>
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨as, has, fr₁, hfold, rfl⟩ := h
  rw [← Array.foldlM_toList] at hfold
  have hq : fr₁.body = fr.body ∧ fr₁.pending = fr.pending ∧ fr₁.sessions = fr.sessions ∧
      fr₁.borrows = fr.borrows := by
    refine list_foldlM_inv (Q := fun g => g.body = fr.body ∧ g.pending = fr.pending ∧ g.sessions = fr.sessions ∧
      g.borrows = fr.borrows) ?_ hfold ⟨rfl, rfl, rfl, rfl⟩
    rintro g ⟨p, a⟩ g' hg hq
    simp only at hg
    split at hg
    · cases hg; exact hq
    · cases hg
  have hf₁ : NoFlags fr₁.body := hq.1 ▸ hok.flags
  refine ⟨?_, ⟨rfl, hq.2.1 ▸ hok.pending, hq.2.2.1 ▸ hok.sessions, hq.2.2.2 ▸ hok.borrows, hf₁⟩, hq.1⟩
  have hm : (target.args.mapM (fun o => fr.value o.value) : InterpM ρ σ (Array Value)) = pure as :=
    array_mapM_some (f := fun o : Operand => valP fr o.value) (fun o y h => value_eq (valP_some h)) has
  unfold jump
  simp only [hblk, expectSome_some, pure_bind, hne, Bool.false_eq_true, ↓reduceIte]
  rw [hm, pure_bind, ← Array.foldlM_toList, list_foldlM_some ?_ hfold, pure_bind]
  · exact applyFlags_eq (fr := { fr₁ with block := target.block, stmt := 0, work := [] }) hf₁ _
  · rintro g ⟨p, a⟩ g' hg
    simp only at hg ⊢
    split at hg
    · next hp => cases hg; exact define_eq hp
    · cases hg

/-! ## The machine's steps -/

section Steps

variable {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}

/-- `define v = e` of an expression `exprP` evaluates from known values: one step. -/
theorem stepTo_exprP {fr : Frame} {blk : Block} {id v : Nat} {e : Expr} {b : Body} {val : ValueId → Option Value}
    {x : Value} {rest : List Frame} {s : InterpState} {w : World} (h : AtStmt fr blk ⟨id, .define v e⟩)
    (hb : fr.body = b) (hval : ∀ u y, val u = some y → fr.env[u]? = some (some y)) (hx : exprP P b val e = some x)
    (hv : v < fr.env.size) : StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v x).succ :: rest⟩ s w := by
  have he := exprP_eq host hb hval hx
  unfold StepTo
  rw [step_atStmt P host h]
  cases e
  all_goals try (simp [exprP] at hx; done)
  all_goals
    simp only [execStatement, statementWork, he, pure_bind, define_eq hv,
      next_eq (fr := fr.setVal v x) h.flags h.block h.stmt]
    rfl

/-- `define v = call g(args)` of an intrinsic `intrinsicP` evaluates: one step. -/
theorem stepTo_intrinsicP {fr : Frame} {blk : Block} {id v : Nat} {sp : String} {g : FuncId}
    {args : Array Operand} {effs : Array EffectArg} {f : Func} {kind : IntrinsicKind} {params : Array TypeId}
    {result : TypeId} {tyArgs : Array TypeId} {argv : Array Value} {x : Value} {rest : List Frame}
    {s : InterpState} {w : World} (h : AtStmt fr blk ⟨id, .define v (.call sp g args effs)⟩)
    (hg : P.funcs[g]? = some f) (hk : f.kind = .intrinsic kind params result tyArgs)
    (ha : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv)
    (hx : intrinsicP P kind params result argv = some x) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v x).succ :: rest⟩ s w := by
  have he := intrinsicP_eq host tyArgs hx
  unfold StepTo
  rw [step_atStmt P host h]
  cases kind
  case builtin name => rw [intrinsicP_builtin] at hx; cases hx
  all_goals
    simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, ha, hk, he, define_eq hv,
      next_eq (fr := fr.setVal v x) h.flags h.block h.stmt]
    rfl

/-- `define v = call g(args)` of a body, with no effect argument: the call's work item, then `enter`. -/
theorem steps_invoke {fr : Frame} {blk : Block} {id v : Nat} {sp : String} {g : FuncId} {args : Array Operand}
    {f : Func} {owner : Owner} {proj dimpl : Bool} {res : TypeId} {b : Body} {argv : Array Value} {fr₀ : Frame}
    {rest : List Frame} {s s₀ : InterpState} {w w₀ : World}
    (h : AtStmt fr blk ⟨id, .define v (.call sp g args #[])⟩) (hg : P.funcs[g]? = some f)
    (hk : f.kind = .body owner proj dimpl res b)
    (ha : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv)
    (he : EnterOk P host I g argv #[] s w fr₀ s₀ w₀) :
    Steps P host I ⟨fr :: rest⟩ s w
      ⟨fr₀ :: { fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest⟩ s₀ w₀ := by
  refine .step (m₁ := ⟨{ fr with work := [.invoke v g argv #[] #[]] } :: rest⟩) (s₁ := s) (w₁ := w) ?_ (.single ?_)
  · unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, ha, hk]
    rfl
  · unfold StepTo
    unfold EnterOk at he
    simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork, go_map, go_bind, Fe.M.exec_bind]
    rw [he]
    rfl

/-- A callee at its `return` of `x` to a caller at its call, which defines `v`: the return, the store-backs (none),
    the definition. -/
theorem steps_return {frR c : Frame} {v : ValueId} {x : Value} {rest : List Frame} {s : InterpState} {w : World}
    {blk : Block} {st : Statement} (hat : AtReturn frR x) (hc : FrOk c)
    (hb : c.body.blocks[c.block]? = some blk) (hs : blk.statements[c.stmt]? = some st) (hv : v < c.env.size) :
    Steps P host I ⟨frR :: { c with work := [], pending := some ⟨.define v, #[]⟩ } :: rest⟩ s w
      ⟨(c.setVal v x).succ :: rest⟩ s w := by
  obtain ⟨hw, hss, hbr, hf, rblk, ret, hrb, hrs, ht, hrv⟩ := hat
  have heq : (({ c with work := [.define v x], pending := none } : Frame).setVal v x).succ = (c.setVal v x).succ := by
    have hp := hc.pending
    cases c
    simp only at hp
    subst hp
    rfl
  have h3 := stepTo_define P host I (fr := { c with work := [.define v x], pending := none }) (rest := rest) (s := s)
    (w := w) hc.flags hb hs rfl hv
  rw [heq] at h3
  refine .step (m₁ := ⟨{ c with work := [.storeBacks [], .define v x], pending := none } :: rest⟩) (s₁ := s)
    (w₁ := w) ?_ (.step (m₁ := ⟨{ c with work := [.define v x], pending := none } :: rest⟩) (s₁ := s) (w₁ := w) ?_
    (.single h3))
  · unfold StepTo
    simp only [Sem.step, hrb, expectSome_some, pure_bind, hw, hrs, go_bind, hf, ht, execTerminator, hss, hbr,
      Array.isEmpty_empty, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
    cases ret with
    | none =>
      simp only [RetVal] at hrv
      subst hrv
      rfl
    | some op =>
      simp only [RetVal] at hrv
      simp only [Frame.value, hrv]
      rfl
  · unfold StepTo
    simp only [Sem.step, hb, expectSome_some, pure_bind, stepWork]
    rfl

/-- A terminator that goes on to the frame `fr'`: one step. -/
theorem stepTo_term {fr fr' : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World} (hok : FrOk fr)
    (hb : fr.body.blocks[fr.block]? = some blk) (hs : blk.statements[fr.stmt]? = none)
    (ht : (execTerminator P host ⟨fr :: rest⟩ fr rest blk.terminator : InterpM Env World (Machine ⊕ Value)) =
      pure (.inl ⟨fr' :: rest⟩)) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w := by
  unfold StepTo
  simp only [Sem.step, hb, expectSome_some, pure_bind, hok.work, hs, applyFlags_eq hok.flags, ht]
  rfl

/-- The value `retP` gives is the `return`'s. -/
theorem retP_retVal {fr : Frame} {ret : Option Operand} {x : Value} (h : retP fr ret = some x) : RetVal fr ret x := by
  cases ret with
  | none => simp only [retP, Option.some.injEq] at h; exact h.symm
  | some o => exact valP_some h

/-- A caller on the evaluator's stack: its frame at its call, with the value the call defines. -/
def callerFrame (e : Frame × ValueId) : Frame := { e.1 with work := [], pending := some ⟨.define e.2, #[]⟩ }

/-- A caller on the evaluator's stack: an evaluator's frame at a statement, the value it defines one of its own. -/
structure CallerOk (e : Frame × ValueId) : Prop where
  ok : FrOk e.1
  size : e.2 < e.1.env.size
  at_ : ∃ blk st, e.1.body.blocks[e.1.block]? = some blk ∧ blk.statements[e.1.stmt]? = some st

/-- A run of `runS` is the machine's: from its frame, its callers above it, to the outermost's `return`. -/
theorem runS_sound :
    ∀ (n : Nat) {fr : Frame} {stk : List (Frame × ValueId)} {x : Value}, runS P n fr stk = some x → FrOk fr →
      (∀ e ∈ stk, CallerOk e) → ∀ (rest : List Frame) (s : InterpState) (w : World),
      ∃ frR, Steps P host I ⟨fr :: (stk.map callerFrame ++ rest)⟩ s w ⟨frR :: rest⟩ s w ∧ AtReturn frR x
  | 0, _, _, _, h, _, _, _, _, _ => by simp [runS] at h
  | n + 1, fr, stk, x, h, hok, hstk, rest, s, w => by
    simp only [runS, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨blk, hblk, h⟩ := h
    split at h
    · next st hst =>
      obtain ⟨id, kind⟩ := st
      have hat : AtStmt fr blk ⟨id, kind⟩ := ⟨hok.flags, hblk, hst, hok.work⟩
      cases kind
      case define v e =>
        cases e
        case call sp g args effs =>
          simp only at h
          split at h
          · next hc =>
            obtain ⟨heff, hv⟩ := hc
            have heff' : effs = #[] := Array.isEmpty_iff.mp heff
            subst heff'
            simp only [Option.bind_eq_some_iff] at h
            obtain ⟨argv, hargv, h⟩ := h
            have ha : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv :=
              array_mapM_some (f := fun o : Operand => valP fr o.value) (fun o y h => value_eq (valP_some h)) hargv
            split at h
            · next o p d r b heq =>
              obtain ⟨f, hg, hk⟩ := Option.map_eq_some_iff.mp heq
              simp only [Option.bind_eq_some_iff] at h
              obtain ⟨fr₀, h0, h⟩ := h
              obtain ⟨hent, hok₀, -⟩ := enterP_eq host hg hk h0
              have hc : CallerOk (fr, v) := ⟨hok, hv, blk, _, hblk, hst⟩
              obtain ⟨frR, hsteps, hret⟩ := runS_sound n h hok₀ (fun e he => by
                rcases List.mem_cons.mp he with rfl | he
                · exact hc
                · exact hstk e he) rest s w
              exact ⟨frR, (steps_invoke hat hg hk ha (by unfold EnterOk; rw [hent]; rfl)).trans hsteps, hret⟩
            · next kind params result _ heq =>
              obtain ⟨f, hg, hk⟩ := Option.map_eq_some_iff.mp heq
              simp only [Option.bind_eq_some_iff] at h
              obtain ⟨y, hy, h⟩ := h
              obtain ⟨frR, hsteps, hret⟩ := runS_sound n h (hok.setVal_succ v y) hstk rest s w
              exact ⟨frR, .step (stepTo_intrinsicP hat hg hk ha hy hv) hsteps, hret⟩
            · cases h
          · cases h
        all_goals
          simp only at h
          split at h
          · next hv =>
            simp only [Option.bind_eq_some_iff] at h
            obtain ⟨y, hy, h⟩ := h
            obtain ⟨frR, hsteps, hret⟩ := runS_sound n h (hok.setVal_succ v y) hstk rest s w
            exact ⟨frR, .step (stepTo_exprP hat rfl (fun u z h => valP_some h) hy hv) hsteps, hret⟩
          · cases h
      all_goals simp at h
    · next hst =>
      split at h
      · next ret ht =>
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨y, hy, h⟩ := h
        have hatR : AtReturn fr y :=
          atReturn_of hok.flags hblk hst ht hok.work hok.sessions hok.borrows (retP_retVal hy)
        split at h
        · cases h
          exact ⟨fr, .refl _ _ _, hatR⟩
        · next c u stk' =>
          have hc := hstk (c, u) List.mem_cons_self
          obtain ⟨cblk, cst, hcb, hcs⟩ := hc.at_
          obtain ⟨frR, hsteps, hret⟩ := runS_sound n h (hc.ok.setVal_succ u y)
            (fun e he => hstk e (List.mem_cons_of_mem _ he)) rest s w
          exact ⟨frR, (steps_return hatR hc.ok hcb hcs hc.size).trans hsteps, hret⟩
      · next target ht =>
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨fr', hj, h⟩ := h
        obtain ⟨hjump, hok', -⟩ := jumpP_eq (ρ := Env) (σ := World) hok hj
        obtain ⟨frR, hsteps, hret⟩ := runS_sound n h hok' hstk rest s w
        refine ⟨frR, .step (stepTo_term hok hblk hst ?_) hsteps, hret⟩
        simp only [ht, execTerminator, hjump, pure_bind]
      · next cond a z ht =>
        split at h
        · next c hcond =>
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨fr', hj, h⟩ := h
          obtain ⟨hjump, hok', -⟩ := jumpP_eq (ρ := Env) (σ := World) hok hj
          obtain ⟨frR, hsteps, hret⟩ := runS_sound n h hok' hstk rest s w
          refine ⟨frR, .step (stepTo_term hok hblk hst ?_) hsteps, hret⟩
          simp only [ht, execTerminator, value_eq (valP_some hcond), pure_bind, hjump]
        · cases h
      · cases h

/-- The tie lemma: a call of a body that `callP` evaluates to `x` returns `x`, with no host operation and no cell, under
    any frames. -/
theorem callP_sound {n : Nat} {g : FuncId} {args : Array Value} {x : Value} (h : callP P n g args = some x)
    (rest : List Frame) (s : InterpState) (w : World) : ReturnsTo P host I g args #[] rest s w x s w := by
  unfold callP at h
  split at h
  · next o p d r b heq =>
    obtain ⟨f, hg, hk⟩ := Option.map_eq_some_iff.mp heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨fr₀, h0, hrun⟩ := h
    obtain ⟨hent, hok₀, -⟩ := enterP_eq host hg hk h0
    obtain ⟨frR, hsteps, hret⟩ := runS_sound n hrun hok₀ (by simp) rest s w
    exact ⟨fr₀, s, w, frR, by unfold EnterOk; rw [hent]; rfl, hsteps, hret⟩
  · cases h

/-- A `define` whose value `foldP` computes from known values: its steps, to the frame with the value defined. -/
theorem foldP_steps {fr : Frame} {blk : Block} {id v : Nat} {e : Expr} {b : Body} {val : ValueId → Option Value}
    {x : Value} {rest : List Frame} {s : InterpState} {w : World} (h : AtStmt fr blk ⟨id, .define v e⟩)
    (hok : FrOk fr) (hb : fr.body = b) (hval : ∀ u y, val u = some y → fr.env[u]? = some (some y))
    (hx : foldP P b val e = some x) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v x).succ :: rest⟩ s w := by
  cases e
  case call sp g args effs =>
    simp only [foldP] at hx
    split at hx
    · next heff =>
      have heff' : effs = #[] := Array.isEmpty_iff.mp heff
      subst heff'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
      obtain ⟨argv, hargv, hx⟩ := hx
      have ha : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv :=
        array_mapM_some (f := fun o : Operand => val o.value) (fun o y h => value_eq (hval _ _ h)) hargv
      unfold calleeP at hx
      split at hx
      · next kind params result _ heq =>
        obtain ⟨f, hg, hk⟩ := Option.map_eq_some_iff.mp heq
        exact .single (stepTo_intrinsicP h hg hk ha hx hv)
      · have hcall := hx
        unfold callP at hx
        split at hx
        · next o p d r b' heq =>
          obtain ⟨f, hg, hk⟩ := Option.map_eq_some_iff.mp heq
          obtain ⟨fr₀, s₀, w₀, frR, hent, hsteps, hret⟩ :=
            callP_sound (host := host) (I := I) hcall ({ fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest)
              s w
          exact (steps_invoke h hg hk ha hent).trans (hsteps.trans (steps_return hret hok h.block h.stmt hv))
        · cases hx
    · cases hx
  all_goals
    simp only [foldP] at hx
    exact .single (stepTo_exprP h hb hval hx hv)

end Steps

end Fe.Link2.Fold
