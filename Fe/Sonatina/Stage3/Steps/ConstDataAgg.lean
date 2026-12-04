import Fe.Sonatina.Stage3.Steps.ConstDataSpec
import Fe.Sonatina.Stage3.Steps.ExpandAbiInv

/-!
# The `agg.make` tree of a constant (`s3/constdata`, `A2a`)

`matchAgg` consumed the output's `agg.make`s that build the constant `init` of type `ty`; `matchAgg_run`: running them gives the
value `ginitToVal` gives, at the operand `matchAgg` returned, in an environment that binds only ids the walk took as the output's own.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.ExpandAbi

section run

variable {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}

/-- What a run of a part of the tree gives: the environment after it, the rest of the output, the operand's value, and that only
    the ids the walk took (in `O`, new to its table) changed. -/
def AggOut (fx : Fx) (key : Nat) (st st' : St) (bo' : List HStmt) (r : Operand) (v : H.Val) (e : HEnv) (σ : H.State)
    (o' : BOut H.Val H.State H.Outcome) : Prop :=
  ∃ (e₁ : HEnv) (O : List Nat), ExecBodyO (HLang c' I) C' e₁ bo' σ o' ∧ H.evalOp e₁ r = some v ∧
    st'.owned = O.map (·, key) ++ st.owned ∧ (∀ x ∈ O, x ∉ st.owned.map (·.1)) ∧ (∀ x, x ∉ O → e₁[x]? = e[x]?) ∧ (∀ x ∈ O, fx.fresh x = true) ∧
    st' = { st with owned := st'.owned } ∧ (∀ x, r = .var x → x ∈ O)

theorem matchMake_run {fx : Fx} {key : Nat} {st st' : St} {ty : Ty} {args : List AggArg} {bo bo' : List HStmt} {r : Operand}
    {vals : List H.Val} {e : HEnv} {σ : H.State} {o' : BOut H.Val H.State H.Outcome}
    (hm : matchMake fx key ty args st bo = .ok (r, st', bo')) (hargs : args.mapM (H.evalAggArg c' e) = some vals)
    (h : ExecBodyO (HLang c' I) C' e bo σ o') :
    AggOut (c' := c') (I := I) (C' := C') fx key st st' bo' r (.agg vals) e σ o' := by
  unfold matchMake at hm
  split at hm
  · next d ty' ty'' args' rest =>
    split at hm
    · next hc =>
      split at hm
      · next st1 hcl =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hty', hty''⟩, hargs'⟩, hfresh⟩ := hc
        subst hty' hty'' hargs'
        obtain ⟨vals', e₁, hvals, -, -, hbd, hr⟩ := exec_aggMake (c := c') (I := I) (C := C') h
        rw [hargs] at hvals
        cases hvals
        have he₁ := bindVals_single_eq hbd
        subst he₁
        unfold St.claim at hcl
        split at hcl
        · next hdist =>
          simp only [Option.some.injEq] at hcl
          subst hcl
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hdist
          refine ⟨_, [d], hr, ?_, rfl, ?_, ?_, ?_, rfl, ?_⟩
          · simp [H.evalOp, insert_get]
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            have := hdist.2 x (by simp)
            simpa [St.isOwned] using this
          · intro x hx
            simp only [List.mem_singleton] at hx
            rw [insert_get, if_neg (Ne.symm hx)]
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            exact hfresh
          · intro x hx
            cases hx
            simp
        · cases hcl
      · cases hm
    · cases hm
  · cases hm


/-- The ids the output defines for the walk so far. -/
abbrev _root_.Fe.Sonatina.Stage3.Place.ConstData.St.ids (st : St) : List Nat := st.owned.map (·.1)

theorem St.ids_eq {st st' : St} {O : List Nat} {key : Nat} (h : st'.owned = O.map (·, key) ++ st.owned) :
    st'.ids = O ++ st.ids := by
  simp [St.ids, h, List.map_map, Function.comp_def]

/-- The arguments built so far are numbers and ids the walk took. -/
def OpArgs (owned : List Nat) (args : List AggArg) : Prop :=
  ∀ a ∈ args, ∃ o, a = .op o ∧ ∀ x, o = .var x → x ∈ owned

theorem opArgs_mapM {c' : H.Ctx} {owned : List Nat} {args : List AggArg} (h : OpArgs owned args) {e e₁ : HEnv}
    (hf : ∀ x ∈ owned, e₁[x]? = e[x]?) : args.mapM (H.evalAggArg c' e₁) = args.mapM (H.evalAggArg c' e) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨o, rfl, ho⟩ := h a (List.mem_cons_self ..)
    rw [List.mapM_cons, List.mapM_cons, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have : H.evalOp e₁ o = H.evalOp e o := by
      cases o with
      | imm b n => rfl
      | var x => exact hf x (ho x rfl)
    simp only [H.evalAggArg, this]

theorem matchKids_run {fx : Fx} {key : Nat}
    (m : Ty → GInit → St → List HStmt → Except String (Operand × St × List HStmt))
    (val : Ty → GInit → Option H.Val)
    (hm : ∀ (t : Ty) (g : GInit) (st : St) (bo : List HStmt) (r : Operand) (st' : St) (bo' : List HStmt) (v : H.Val)
      (e : HEnv) (σ : H.State) (o' : BOut H.Val H.State H.Outcome), m t g st bo = .ok (r, st', bo') → val t g = some v →
      ExecBodyO (HLang c' I) C' e bo σ o' → AggOut (c' := c') (I := I) (C' := C') fx key st st' bo' r v e σ o') :
    ∀ (kids : List (Ty × GInit)) (args : List AggArg) (st : St) (bo : List HStmt) (args' : List AggArg) (st' : St)
      (bo' : List HStmt) (vs vals0 : List H.Val) (e : HEnv) (σ : H.State) (o' : BOut H.Val H.State H.Outcome),
      matchKids m kids args st bo = .ok (args', st', bo') → kids.mapM (fun p => val p.1 p.2) = some vs →
      OpArgs st.ids args → args.mapM (H.evalAggArg c' e) = some vals0 → ExecBodyO (HLang c' I) C' e bo σ o' →
      ∃ (e₁ : HEnv) (O : List Nat), ExecBodyO (HLang c' I) C' e₁ bo' σ o' ∧
        args'.mapM (H.evalAggArg c' e₁) = some (vals0 ++ vs) ∧
        st'.owned = O.map (·, key) ++ st.owned ∧ (∀ x ∈ O, x ∉ st.ids) ∧ (∀ x, x ∉ O → e₁[x]? = e[x]?) ∧
        (∀ x ∈ O, fx.fresh x = true) ∧ st' = { st with owned := st'.owned } ∧ OpArgs st'.ids args'
  | [], args, st, bo, args', st', bo', vs, vals0, e, σ, o', hk, hv, hargs, hev, h => by
    simp only [matchKids, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hv
    subst hv
    exact ⟨e, [], h, by simpa using hev, rfl, fun x hx => by simp at hx, fun _ _ => rfl, fun x hx => by simp at hx, rfl,
      hargs⟩
  | (t, g) :: kids, args, st, bo, args', st', bo', vs, vals0, e, σ, o', hk, hv, hargs, hev, h => by
    unfold matchKids at hk
    cases hm1 : m t g st bo with
    | error err => rw [hm1] at hk; cases hk
    | ok res =>
      obtain ⟨r, st1, bo1⟩ := res
      rw [hm1] at hk
      have hk' : matchKids m kids (args ++ [AggArg.op r]) st1 bo1 = .ok (args', st', bo') := hk
      rw [List.mapM_cons] at hv
      cases hvt : val t g with
      | none => simp [hvt] at hv
      | some v =>
        cases hvk : kids.mapM (fun p => val p.1 p.2) with
        | none => simp [hvt, hvk] at hv
        | some vs' =>
          simp [hvt, hvk] at hv
          subst hv
          obtain ⟨e₁, O₁, hr1, hev1, how1, hnew1, hfr1, hfresh1, hst1, hop1⟩ := hm t g st bo r st1 bo1 v e σ o' hm1 hvt h
          have hids1 : st1.ids = O₁ ++ st.ids := St.ids_eq how1
          have hargs1 : args.mapM (H.evalAggArg c' e₁) = some vals0 := by
            rw [opArgs_mapM hargs (fun x hx => hfr1 x (fun hxO => hnew1 x hxO hx))]
            exact hev
          have hop' : OpArgs st1.ids (args ++ [AggArg.op r]) := by
            intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · obtain ⟨o, rfl, ho⟩ := hargs a ha
              exact ⟨o, rfl, fun x hx => by rw [hids1]; exact List.mem_append_right _ (ho x hx)⟩
            · simp only [List.mem_singleton] at ha
              subst ha
              exact ⟨r, rfl, fun x hx => by rw [hids1]; exact List.mem_append_left _ (hop1 x hx)⟩
          have hev' : (args ++ [AggArg.op r]).mapM (H.evalAggArg c' e₁) = some (vals0 ++ [v]) := by
            rw [List.mapM_append]
            simp [hargs1, H.evalAggArg, hev1]
          obtain ⟨e₂, O₂, hr2, hev2, how2, hnew2, hfr2, hfresh2, hst2, hop2⟩ :=
            matchKids_run m val hm kids (args ++ [AggArg.op r]) st1 bo1 args' st' bo' vs' (vals0 ++ [v]) e₁ σ o' hk' hvk hop'
              hev' hr1
          refine ⟨e₂, O₂ ++ O₁, hr2, by simpa [List.append_assoc] using hev2, ?_, ?_, ?_, ?_, ?_, hop2⟩
          · rw [how2, how1, List.map_append, List.append_assoc]
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · intro hs
              exact hnew2 x hx (by rw [hids1]; exact List.mem_append_right _ hs)
            · exact hnew1 x hx
          · intro x hx
            rw [hfr2 x (fun h2 => hx (List.mem_append_left _ h2)), hfr1 x (fun h1 => hx (List.mem_append_right _ h1))]
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hfresh2 x hx
            · exact hfresh1 x hx
          · rw [hst2, hst1]

theorem mapM_map {α β γ : Type} (f : α → β) (g : β → Option γ) :
    ∀ l : List α, (l.map f).mapM g = l.mapM (fun a => g (f a))
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, mapM_map f g l]

theorem matchAgg_run {fx : Fx} {key : Nat} : ∀ (f : Nat) (ty : Ty) (init : GInit) (st : St) (bo : List HStmt) (r : Operand)
    (st' : St) (bo' : List HStmt) (v : H.Val) (e : HEnv) (σ : H.State) (o' : BOut H.Val H.State H.Outcome),
    matchAgg fx key f ty init st bo = .ok (r, st', bo') → ginitToVal fx.cx.structs f ty init = some v →
    ExecBodyO (HLang c' I) C' e bo σ o' → AggOut (c' := c') (I := I) (C' := C') fx key st st' bo' r v e σ o'
  | f, ty, init, st, bo, r, st', bo', v, e, σ, o', hm, hv, h => by
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        simp only [matchAgg] at hm
        split at hm
        · next hc =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl, rfl⟩ := hm
          simp only [ginitToVal] at hv
          rw [if_pos hc] at hv
          cases hv
          exact ⟨e, [], h, rfl, rfl, fun x hx => by simp at hx, fun _ _ => rfl, fun x hx => by simp at hx, rfl,
            fun x hx => by cases hx⟩
        · cases hm
      | array _ => cases f <;> simp [matchAgg] at hm
      | struct _ => cases f <;> simp [matchAgg] at hm
    | array el len =>
      cases init with
      | array items =>
        cases f with
        | zero => simp [matchAgg] at hm
        | succ f =>
          simp only [matchAgg] at hm
          split at hm
          · cases hm
          · next hlen =>
            cases hk : matchKids (fun t g st bo => matchAgg fx key f t g st bo) (items.map (el, ·)) [] st bo with
            | error err => rw [hk] at hm; cases hm
            | ok res =>
              obtain ⟨args, st1, bo1⟩ := res
              rw [hk] at hm
              have hm' : matchMake fx key (.array el len) args st1 bo1 = .ok (r, st', bo') := hm
              simp only [ginitToVal] at hv
              rw [if_pos (by simpa using hlen)] at hv
              simp only [Functor.map, Option.map_eq_some_iff] at hv
              obtain ⟨vs, hvs, rfl⟩ := hv
              have hkv : (items.map (el, ·)).mapM (fun p => ginitToVal fx.cx.structs f p.1 p.2) = some vs := by
                rw [mapM_map]; exact hvs
              obtain ⟨e₁, O₁, hr1, hev1, how1, hnew1, hfr1, hfresh1, hst1, hop1⟩ :=
                matchKids_run (c' := c') (I := I) (C' := C') (fx := fx) (key := key) (fun t g st bo => matchAgg fx key f t g st bo)
                  (fun t g => ginitToVal fx.cx.structs f t g)
                  (fun t g st bo r st' bo' v e σ o' hm hv h => matchAgg_run (key := key) f t g st bo r st' bo' v e σ o' hm hv h)
                  _ [] st bo args st1 bo1 vs [] e σ o' hk hkv (fun a ha => by cases ha) rfl h
              obtain ⟨e₂, O₂, hr2, hev2, how2, hnew2, hfr2, hfresh2, hst2, hop2⟩ :=
                matchMake_run (c' := c') (I := I) (C' := C') hm' (by simpa using hev1) hr1
              refine ⟨e₂, O₂ ++ O₁, hr2, by simpa using hev2, ?_, ?_, ?_, ?_, ?_, fun x hx => List.mem_append_left _ (hop2 x hx)⟩
              · rw [how2, how1, List.map_append, List.append_assoc]
              · intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · intro hs
                  exact hnew2 x hx (by show x ∈ st1.ids; rw [St.ids_eq how1]; exact List.mem_append_right _ hs)
                · exact hnew1 x hx
              · intro x hx
                rw [hfr2 x (fun h2 => hx (List.mem_append_left _ h2)), hfr1 x (fun h1 => hx (List.mem_append_right _ h1))]
              · intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hfresh2 x hx
                · exact hfresh1 x hx
              · rw [hst2, hst1]
      | int _ => cases f <;> simp [matchAgg] at hm
      | struct _ => cases f <;> simp [matchAgg] at hm
    | struct name =>
      cases init with
      | struct fields =>
        cases f with
        | zero => simp [matchAgg] at hm
        | succ f =>
          simp only [matchAgg] at hm
          cases hl : fx.cx.structs.lookup name with
          | none => simp [hl] at hm
          | some tys =>
            simp only [hl] at hm
            split at hm
            · cases hm
            · next hlen =>
              cases hk : matchKids (fun t g st bo => matchAgg fx key f t g st bo) (tys.zip fields) [] st bo with
              | error err => rw [hk] at hm; cases hm
              | ok res =>
                obtain ⟨args, st1, bo1⟩ := res
                rw [hk] at hm
                have hm' : matchMake fx key (.struct name) args st1 bo1 = .ok (r, st', bo') := hm
                simp only [ginitToVal, hl] at hv
                change (if (tys.length == fields.length) = true then H.Val.agg <$> List.mapM
                  (fun x => ginitToVal fx.cx.structs f x.1 x.2) (tys.zip fields) else none) = some v at hv
                rw [if_pos (by simpa using hlen)] at hv
                simp only [Functor.map, Option.map_eq_some_iff] at hv
                obtain ⟨vs, hvs, rfl⟩ := hv
                have hkv : (tys.zip fields).mapM (fun p => ginitToVal fx.cx.structs f p.1 p.2) = some vs := hvs
                obtain ⟨e₁, O₁, hr1, hev1, how1, hnew1, hfr1, hfresh1, hst1, hop1⟩ :=
                  matchKids_run (c' := c') (I := I) (C' := C') (fx := fx) (key := key) (fun t g st bo => matchAgg fx key f t g st bo)
                    (fun t g => ginitToVal fx.cx.structs f t g)
                    (fun t g st bo r st' bo' v e σ o' hm hv h => matchAgg_run (key := key) f t g st bo r st' bo' v e σ o' hm hv h)
                    _ [] st bo args st1 bo1 vs [] e σ o' hk hkv (fun a ha => by cases ha) rfl h
                obtain ⟨e₂, O₂, hr2, hev2, how2, hnew2, hfr2, hfresh2, hst2, hop2⟩ :=
                  matchMake_run (c' := c') (I := I) (C' := C') hm' (by simpa using hev1) hr1
                refine ⟨e₂, O₂ ++ O₁, hr2, by simpa using hev2, ?_, ?_, ?_, ?_, ?_, fun x hx => List.mem_append_left _ (hop2 x hx)⟩
                · rw [how2, how1, List.map_append, List.append_assoc]
                · intro x hx
                  rcases List.mem_append.mp hx with hx | hx
                  · intro hs
                    exact hnew2 x hx (by show x ∈ st1.ids; rw [St.ids_eq how1]; exact List.mem_append_right _ hs)
                  · exact hnew1 x hx
                · intro x hx
                  rw [hfr2 x (fun h2 => hx (List.mem_append_left _ h2)), hfr1 x (fun h1 => hx (List.mem_append_right _ h1))]
                · intro x hx
                  rcases List.mem_append.mp hx with hx | hx
                  · exact hfresh2 x hx
                  · exact hfresh1 x hx
                · rw [hst2, hst1]
      | int _ => cases f <;> simp [matchAgg] at hm
      | array _ => cases f <;> simp [matchAgg] at hm
    | _ => cases init <;> cases f <;> simp [matchAgg] at hm

end run

end Fe.Sonatina.Stage3.Place.ConstData
