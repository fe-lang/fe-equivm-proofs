import Fe.Sonatina.Stage3.Steps.EvmLegNarrow

/-!
# EVM legalization: loads of aggregates with narrow members (`s3/s7b`)

`d = mload a ty` of a struct or array whose members include narrow or `i1` integers stays in place; the
output's `ty` is `legalTy ty`, whose members are words, so each member the input loads at `iN` the output
loads at `i256`.  By `H.State.load_narrow` the input's load is `ub`, or gives the members the output's gives,
widened (`loadTy_widen`); the whole load is then `ub` or the output's value is `norm` of the input's.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

variable {T' T : List (String × List Ty)}

/-- A load at a type the pass keeps the width of gives a value the widening leaves as it is. -/
theorem normM_load {st : H.State} {b o : Nat} {ty : Ty} {v : H.Val}
    (hty : ∀ n, ty = .int n → ¬ (narrow n = true ∨ n = 1))
    (hp : (∃ n, ty = .int n) ∨ ∃ p, ty = .ptr p) (h : st.load b o ty = some v) : normM v = v := by
  have hf := H.State.load_fits st hp h
  cases ty with
  | int n =>
    have hw : wmem n = n := by
      unfold wmem
      rw [if_neg (by simpa using hty n rfl)]
    cases v with
    | int bits x =>
      simp only [H.Val.fits, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨rfl, -⟩ := hf
      simp [normM, hw]
    | ptr _ _ => rfl
    | agg _ => simp [H.Val.fits] at hf
    | cref _ _ _ => simp [H.Val.fits] at hf
  | ptr p =>
    cases v with
    | int bits x =>
      simp only [H.Val.fits, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨rfl, -⟩ := hf
      simp [normM, wmem_256]
    | ptr _ _ => rfl
    | agg _ => simp [H.Val.fits] at hf
    | cref _ _ _ => simp [H.Val.fits] at hf
  | _ => simp at hp

/-- A scalar load, widened: the same cells at the widened type give the widened value. -/
theorem load_widen (st : H.State) (b o : Nat) (t : Ty) (v : H.Val)
    (ht : (∃ n, t = .int n) ∨ ∃ p, t = .ptr p) (h : st.load b o t = some v) :
    st.load b o (legalMem t) = some (normM v) := by
  rcases ht with ⟨n, rfl⟩ | ⟨p, rfl⟩
  · by_cases hn : narrow n = true ∨ n = 1
    · rcases H.State.load_narrow st b o (narrow_or_one_lt hn) with hn' | ⟨w, hw, hl, hl256⟩
      · rw [hn'] at h; simp at h
      · rw [hl] at h
        obtain rfl := Option.some.inj h
        have hwm : wmem n = 256 := by
          unfold wmem
          rw [if_pos (by simpa using hn)]
        rw [legalMem_int, hwm, hl256]
        simp [normM, hwm]
    · have hw : wmem n = n := by
        unfold wmem
        rw [if_neg (by simpa using hn)]
      rw [legalMem_int, hw, h, normM_load (fun m hm => by cases hm; exact hn) (.inl ⟨n, rfl⟩) h]
  · have := normM_load (fun n hn => by cases hn) (.inr ⟨p, rfl⟩) h
    simp only [legalMem, legalTy]
    rw [load_ptr st b o (legalTy p) p, h, this]

theorem foldlM_loadTy_widen (st : H.State) (b fuel : Nat)
    (ih : ∀ t, tyIn T' T fuel t = true → ∀ o (r : H.Val × Nat), st.loadTy T b fuel o t = some r →
      st.loadTy T' b fuel o (legalMem t) = some (normM r.1, r.2)) :
    ∀ (tys : List Ty), (∀ t ∈ tys, tyIn T' T fuel t = true) → ∀ (o : Nat) (acc : List H.Val × Nat)
      (r : List H.Val × Nat),
      tys.foldlM (fun (acc : List H.Val × Nat) t =>
        (st.loadTy T b fuel (o + acc.2) t).bind fun x => some (acc.1 ++ [x.1], acc.2 + x.2)) acc =
          some r →
      (tys.map legalMem).foldlM (fun (acc : List H.Val × Nat) t =>
        (st.loadTy T' b fuel (o + acc.2) t).bind fun x => some (acc.1 ++ [x.1], acc.2 + x.2))
        (acc.1.map normM, acc.2) = some (r.1.map normM, r.2)
  | [], _, o, acc, r, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | t :: tys, hi, o, acc, r, h => by
    simp only [List.foldlM_cons] at h
    cases hl : st.loadTy T b fuel (o + acc.2) t with
    | none => simp [hl] at h
    | some x =>
      simp only [hl, Option.bind_eq_bind, Option.bind_some] at h
      simp only [List.map_cons, List.foldlM_cons, ih t (hi t (List.mem_cons_self ..)) _ x hl,
        Option.bind_eq_bind, Option.bind_some]
      have := foldlM_loadTy_widen st b fuel ih tys
        (fun t' ht' => hi t' (List.mem_cons_of_mem _ ht')) o (acc.1 ++ [x.1], acc.2 + x.2) r h
      simpa [List.map_append] using this

theorem loadTy_widen (st : H.State) (b : Nat) :
    ∀ (fuel : Nat) (t : Ty), tyIn T' T fuel t = true → ∀ o (r : H.Val × Nat),
      st.loadTy T b fuel o t = some r → st.loadTy T' b fuel o (legalMem t) = some (normM r.1, r.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t ht o r h
    cases t with
    | int n =>
      simp only [H.State.loadTy, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      have hl := load_widen st b o _ v (.inl ⟨n, rfl⟩) hv
      rw [legalMem_int] at hl
      simp [legalMem_int, H.State.loadTy, hl]
    | ptr p =>
      simp only [H.State.loadTy, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      have := load_widen st b o _ v (.inr ⟨p, rfl⟩) hv
      simpa [legalMem, legalTy, H.State.loadTy] using this
    | objRef p => simp [tyIn] at ht
    | _ => simp [H.State.loadTy] at h
  | succ fuel ih =>
    intro t ht o r h
    cases t with
    | int n =>
      simp only [H.State.loadTy, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      have hl := load_widen st b o _ v (.inl ⟨n, rfl⟩) hv
      rw [legalMem_int] at hl
      simp [legalMem_int, H.State.loadTy, hl]
    | ptr p =>
      simp only [H.State.loadTy, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      have := load_widen st b o _ v (.inr ⟨p, rfl⟩) hv
      simpa [legalMem, legalTy, H.State.loadTy] using this
    | objRef p => simp [tyIn] at ht
    | struct name =>
      obtain ⟨hT, hf⟩ := tyIn_struct ht
      simp only [H.State.loadTy, Ty.fieldTys] at h
      cases hl : T.lookup name with
      | none => simp [hl] at h
      | some tys =>
        simp only [hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        cases hf' : tys.foldlM (fun (acc : List H.Val × Nat) t =>
            (st.loadTy T b fuel (o + acc.2) t).bind fun x => some (acc.1 ++ [x.1], acc.2 + x.2))
            ([], 0) with
        | none => simp [hf'] at h
        | some q =>
          simp only [hf', Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
          subst h
          have key := foldlM_loadTy_widen st b fuel (fun t' ht' o' r' h' => ih t' ht' o' r' h')
            tys (hf tys hl) o ([], 0) q hf'
          simp only [legalMem, legalTy, H.State.loadTy, Ty.fieldTys, hT, hl, Option.map_some,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          simp only [List.map_nil] at key
          rw [key]
          simp [normM, normMs_eq_map]
    | array e n =>
      simp only [H.State.loadTy, Ty.fieldTys, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def] at h
      cases hf' : (List.replicate n e).foldlM (fun (acc : List H.Val × Nat) t =>
          (st.loadTy T b fuel (o + acc.2) t).bind fun x => some (acc.1 ++ [x.1], acc.2 + x.2))
          ([], 0) with
      | none => simp [hf'] at h
      | some q =>
        simp only [hf', Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h
        have key := foldlM_loadTy_widen st b fuel (fun t' ht' o' r' h' => ih t' ht' o' r' h')
          (List.replicate n e) (fun t ht' => by rw [(List.mem_replicate.mp ht').2]; exact tyIn_array ht)
          o ([], 0) q hf'
        simp only [List.map_nil] at key
        simp only [legalMem_array, H.State.loadTy, Ty.fieldTys, List.map_replicate,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [List.map_replicate] at key
        rw [key]
        simp [normM, normMs_eq_map]
    | unit => simp [H.State.loadTy, Ty.fieldTys] at h
    | constRef p => simp [H.State.loadTy, Ty.fieldTys] at h
    | enum p => simp [tyIn] at ht

/-- A type of H that is not a value and is touched by the pass is a struct or an array (or `unit`). -/
theorem agg_ty_cases {ty : Ty} (hv : Ty.value ty = false) (hh : Ty.hType T sizeFuel ty = true)
    (hi : tyIn T' T sizeFuel ty = true) :
    (∀ n, ty ≠ .int n) ∧ (∀ p, ty ≠ .ptr p) ∧ legalTy ty = legalMem ty ∧
      Ty.value (legalTy ty) = false ∧ ∀ p, ty ≠ .objRef p := by
  cases ty with
  | int n => simp [Ty.value, Ty.hType] at hv hh; simp_all
  | ptr p => simp [Ty.value] at hv
  | objRef p => simp [tyIn] at hi
  | array e n => exact ⟨by simp, by simp, rfl, by simp [Ty.value, legalTy_array], by simp⟩
  | struct n => exact ⟨by simp, by simp, rfl, by simp [Ty.value, legalTy], by simp⟩
  | unit => exact ⟨by simp, by simp, rfl, by simp [Ty.value, legalTy], by simp⟩
  | constRef p => exact ⟨by simp, by simp, rfl, by simp [Ty.value, legalTy], by simp⟩
  | enum p => simp [tyIn] at hi

theorem fitsIn_agg {T : List (String × List Ty)} {v : H.Val} {ty : Ty} (hf : v.fitsIn T ty = true)
    (hni : ∀ n, ty ≠ .int n) (hnp : ∀ p, ty ≠ .ptr p) (ho : ∀ p, ty ≠ .objRef p)
    (hh : Ty.hType T sizeFuel ty = true) : ∃ vs, v = .agg vs := by
  cases v with
  | agg vs => exact ⟨vs, rfl⟩
  | cref _ g p => cases ty <;> simp_all [H.Val.fitsIn, Ty.hType, sizeFuel]
  | int bits x => cases ty <;> simp_all [H.Val.fitsIn]
  | ptr b o => cases ty <;> simp_all [H.Val.fitsIn]

/-- A load of an aggregate with narrow members and the output's, in place: the input is `ub`, or both
    give a value, the output's the input's widened. -/
theorem mload_agg_rel {c' c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {a : Operand} {ty : Ty} (hv : Ty.value ty = false)
    (ha : opBits D a = some 256) (hh : Ty.hType c.structs sizeFuel ty = true)
    (hi : tyIn c'.structs c.structs sizeFuel ty = true) {e' e : HEnv}
    (hE : EnvT c.structs D ρ e' e) (st : H.State) :
    ∀ r, H.stepInst c' I e' st (.base (.mload (wop ρ a) (legalTy ty))) = r →
      ((∃ vs st₁, r = .ok vs st₁) ∨ r = .ub) →
      H.stepInst c I e st (.base (.mload a ty)) = .ub ∨
        ∃ v, H.stepInst c I e st (.base (.mload a ty)) = .ok [v] st ∧ r = .ok [norm v] st ∧
          v.fitsIn c.structs ty = true := by
  intro r hr hr'
  obtain ⟨hni, hnp, hl, hv', hno⟩ := agg_ty_cases hv hh hi
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value ha
  have hev : evalOp e' (wop ρ a) = (evalOp e a).map norm := evalOp_wide hE hvo
  have hty := (hType_widen sizeFuel ty hi).1
  have hsz := (sizeOf_widen sizeFuel ty hi).1
  cases hxa : evalOp e a with
  | none =>
    rw [hxa] at hev
    simp [H.stepInst, hev] at hr
    subst hr
    simp at hr'
  | some x =>
    have hW := W256_of_fits hval (by rw [hbits]) (operand_fits hE hvo ht hxa)
    rw [hxa] at hev
    simp only [Option.map_some] at hev
    have hxs := hW.isScalar
    simp only [H.stepInst, hev, hxa, norm_isScalar, hxs, ite_true, hv, hv', hty, hsz, hh,
      Bool.false_eq_true, ite_false, norm_range] at hr ⊢
    cases hsz' : H.sizeOf c.structs sizeFuel ty with
    | none => simp [hsz'] at hr; subst hr; simp at hr'
    | some n =>
      simp only [hsz'] at hr ⊢
      cases hrng : st.range x n with
      | none => left; simp [hrng]
      | some rg =>
        cases rg with
        | empty =>
          have hzw0 := zeroOf_widen (T' := c'.structs) (T := c.structs) sizeFuel ty hi
          rw [← hl] at hzw0
          cases hz : Val.zeroOf c.structs sizeFuel ty with
          | none =>
            rw [hz] at hzw0
            simp only [Option.map_none] at hzw0
            simp only [hrng, hzw0] at hr
            subst hr
            simp at hr'
          | some z =>
            right
            have hzw := hzw0
            rw [hz] at hzw
            have hfit := Val.zeroOf_fitsIn c.structs sizeFuel ty z hz
            have hzagg : ∃ vs, z = .agg vs := fitsIn_agg hfit hni hnp hno hh
            obtain ⟨vs, rfl⟩ := hzagg
            refine ⟨.agg vs, by simp [hrng, hz], ?_, hfit⟩
            simp only [hrng, hzw, Option.map_some] at hr
            rw [← hr]
            rfl
        | «at» b o =>
          cases hlt : st.loadTy c.structs b sizeFuel o ty with
          | none => left; simp [hrng, hlt]
          | some q =>
            right
            have hw := loadTy_widen st b sizeFuel ty hi o q hlt
            rw [← hl] at hw
            have hfit := H.State.loadTy_fitsIn c.structs st b sizeFuel ty o q.1 q.2 hlt
            have hqagg : ∃ vs, q.1 = .agg vs := fitsIn_agg hfit hni hnp hno hh
            obtain ⟨vs, hvs⟩ := hqagg
            refine ⟨q.1, by simp [hrng, hlt], ?_, hfit⟩
            simp only [hrng, hw] at hr
            rw [← hr, hvs]
            rfl

theorem newBound_nonint {D : List (Nat × Ty)} {s : HStmt} {d : Nat} {τ : Ty} (hni : ∀ k, τ ≠ .int k)
    (hsd : s.dsts = [(d, τ)]) : newBound D s = none := by
  unfold newBound
  rw [hsd]
  split <;> simp_all

/-- A load of an aggregate with narrow members, in place. -/
theorem loadAgg_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    (hinj : RInj D ρ) {s : HStmt} {d : Nat} {a : Operand} {ty : Ty} (hsd : s.dsts = [(d, ty)])
    (hsi : s.inst = .base (.mload a ty)) (hv : Ty.value ty = false) (ha : opBits D a = some 256)
    (hh : Ty.hType c.structs sizeFuel ty = true) (hi : tyIn c'.structs c.structs sizeFuel ty = true)
    (hdl : D.lookup d = some ty) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(d, legalTy ty)], .base (.mload (wop ρ a) (legalTy ty))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  have hrel := mload_agg_rel (c' := c') (c := c) (I := I) hv ha hh hi hE st
  obtain ⟨hni, -, -, -, -⟩ := agg_ty_cases hv hh hi
  refine load1_sim hinj hsd hdl hdk hρ (i' := .base (.mload (wop ρ a) (legalTy ty)))
    (by simp) (by simp) (by simp) (stepInst_mload_noexit c' I e' st _ _) ?_ ?_ hE h
  · intro hu
    rw [hsi]
    rcases hrel _ rfl (.inr hu) with hi' | ⟨v, -, hr, -⟩
    · exact hi'
    · rw [hu] at hr; simp at hr
  · intro vs st₁ hok
    rw [hsi]
    rcases hrel _ rfl (.inl ⟨vs, st₁, hok⟩) with hi' | ⟨v, hin, hout, hfit⟩
    · exact .inl hi'
    · right
      rw [hok] at hout
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hout
      obtain ⟨rfl, rfl⟩ := hout
      refine ⟨v, norm v, rfl, rfl, hin, rfl, hfit, fitsIn_norm hi hfit, ?_⟩
      refine hB.upd hdk ?_
      intro p hp
      simp only [updBounds, newBound_nonint hni hsd, Option.toList_none, List.nil_append] at hp
      exact .inl (filter_ext hsd p hp)

end Fe.Sonatina.Stage3.Place.EvmLeg
