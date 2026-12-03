import Fe.Sonatina.Stage3.Steps.ExpandAbiInv

/-!
# Running the windows of the aggregate ABI expansion (`s3/s5`)

The statements a changed function's output has besides the input's are in windows: the
`agg.make`s that rebuild a parameter or a call's result from its leaves (`matchRebuild`), the
`extract_value`s that take a leaf out of an aggregate (`matchLeaf`).  Each lemma here takes the run of
the output's block from the window's first statement and gives the run from the one after it, with
what the window did to the environment: the aggregate it built, as the leaves it was built from
(`leaves_inj` then says it is the input's), and that it touched only what is not in scope at its
start (`frame`) and no image of the renaming but the result (`frameImg`).
-/

namespace Fe.Sonatina.Stage3.Place.ExpandAbi

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg
  (aggLeaves aggLeaves_value stmtAt_of_hblock uniqueDefs_of root_anc)

/-- The output function, one of its reachable blocks, and the tables the checker matched with. -/
structure OutCtx (c : H.Ctx) (f' : HFunc) (X : Out) (b : Nat) (B' : HBlock) : Prop where
  hP : hPre f' = true
  structs : X.structs = c.structs
  D : X.D = Steps.defsOf f'.skel
  T : X.T = Steps.domTree f'.skel
  makes : X.makes = makesOf X.D X.T f'
  hb : f'.block? b = some B'
  reach : (f'.dom.reach.find? b).isSome = true

/-- What a window did, from the point `k` with the environment `env` to the point `k₁` with `env₁`. -/
structure Won (c : H.Ctx) (f' : HFunc) (X : Out) (b : Nat) (excl : List Nat) (env : HEnv) (k : Nat)
    (env₁ : HEnv) (k₁ : Nat) : Prop where
  agg : AggOk c f' b k₁ env₁
  mono : k ≤ k₁
  frame : ∀ x, DomAt f'.skel f'.dom b k x → env₁[x]? = env[x]?
  frameImg : ∀ x, (X.imgs.find? x).isSome = true → x ∉ excl → env₁[x]? = env[x]?
  scope : ∀ x, DomAt f'.skel f'.dom b k x → DomAt f'.skel f'.dom b k₁ x

theorem Won.refl {c : H.Ctx} {f' : HFunc} {X : Out} {b : Nat} {excl : List Nat} {env : HEnv} {k : Nat}
    (h : AggOk c f' b k env) : Won c f' X b excl env k env k :=
  ⟨h, Nat.le_refl _, fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => h⟩

theorem Won.trans {c : H.Ctx} {f' : HFunc} {X : Out} {b : Nat} {excl : List Nat} {env env₁ env₂ : HEnv}
    {k k₁ k₂ : Nat} (h₁ : Won c f' X b excl env k env₁ k₁) (h₂ : Won c f' X b excl env₁ k₁ env₂ k₂) :
    Won c f' X b excl env k env₂ k₂ :=
  ⟨h₂.agg, Nat.le_trans h₁.mono h₂.mono,
    fun x hx => (h₂.frame x (h₁.scope x hx)).trans (h₁.frame x hx),
    fun x hx hn => (h₂.frameImg x hx hn).trans (h₁.frameImg x hx hn),
    fun x hx => h₂.scope x (h₁.scope x hx)⟩

theorem Won.excl {c : H.Ctx} {f' : HFunc} {X : Out} {b : Nat} {excl excl' : List Nat} {env env₁ : HEnv}
    {k k₁ : Nat} (h : Won c f' X b excl env k env₁ k₁) (hs : ∀ x ∈ excl, x ∈ excl') :
    Won c f' X b excl' env k env₁ k₁ :=
  ⟨h.agg, h.mono, h.frame, fun x hx hn => h.frameImg x hx (fun hm => hn (hs x hm)), h.scope⟩

theorem drop_cons_of_getElem? {α : Type} {l : List α} {k : Nat} {s : α} (h : l[k]? = some s) :
    l.drop k = s :: l.drop (k + 1) := by
  obtain ⟨hk, hs⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hk, hs]

theorem mapM_frame (e e₁ : HEnv) (ids : List Nat) (h : ∀ x ∈ ids, e₁[x]? = e[x]?) :
    ids.mapM (fun x => e₁[x]?) = ids.mapM (fun x => e[x]?) :=
  mapM_congr_some h

theorem Won.drop_root {c : H.Ctx} {f' : HFunc} {X : Out} {b : Nat} {r : Nat} {env env₁ : HEnv}
    {k k₁ : Nat} (h : Won c f' X b [r] env k env₁ k₁) (hr : (X.imgs.find? r).isNone = true) :
    Won c f' X b [] env k env₁ k₁ :=
  ⟨h.agg, h.mono, h.frame, fun x hx _ => h.frameImg x hx (fun hm => by
    simp only [List.mem_singleton] at hm
    subst hm
    simp [Option.isNone_iff_eq_none.mp hr] at hx), h.scope⟩

/-- The value of a field in an environment: an operand's, or some zero. -/
def ArgVal (c : H.Ctx) (env : HEnv) : AggArg → H.Val → Prop
  | .op o, v => H.evalOp env o = some v
  | .zero T, v => ∃ fuel, H.Val.zeroOf c.structs fuel T = some v

theorem ArgVal.of_eval {c : H.Ctx} {env : HEnv} {a : AggArg} {v : H.Val}
    (h : H.evalAggArg c env a = some v) : ArgVal c env a v := by
  cases a with
  | op o => exact h
  | zero T =>
    simp only [H.evalAggArg] at h
    split at h
    · cases h
    · exact ⟨sizeFuel, h⟩

theorem MakeAt.args_dom {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {d : Nat} {ty : Ty}
    {args : List AggArg} (hm : MakeAt f d ty args) (hd : DomAt f.skel f.dom b k d) :
    ∀ x, AggArg.op (.var x) ∈ args → DomAt f.skel f.dom b k x := by
  obtain ⟨bd, kd, blkd, sd, hbd, hsd, hdsts, hinst, hops⟩ := hm
  have hU := uniqueDefs_of hP
  have hSd : StmtAt f.skel bd kd d := stmtAt_of_hblock hbd hsd (by simp [hdsts])
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
  have hbef : Steps.Before f.dom bd kd b k := by
    rcases (domAt_stmt hU hSd).mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
    · exact .inl ⟨h1, h2⟩
  intro x hx
  exact Steps.Schemas.domAt_trans hroot hre (hops x hx) hbef

theorem orElse_some_cases {α : Type} {a b : Option α} {r : α} (h : (a <|> b) = some r) :
    a = some r ∨ b = some r := by
  cases a <;> simp_all

/-- One statement of the output, run: the invariant, the scope and the images are kept, except for the
    results it defines, none of which is an image but those in `excl`. -/
theorem Won.of_step {c : H.Ctx} {f' : HFunc} {X : Out} {b : Nat} {B' : HBlock} {excl : List Nat}
    (O : OutCtx c f' X b B') {env env₁ : HEnv} {k : Nat} {s : HStmt} {vs : List H.Val}
    (hs : B'.body[k]? = some s) (hbind : H.bindVals c.structs env s.dsts vs = some env₁)
    (hok : AggOk c f' b k env)
    (hmake : ∀ ty args, s.inst = .aggMake ty args →
      ∃ vals, args.mapM (H.evalAggArg c env) = some vals ∧ vs = [.agg vals])
    (himg : ∀ d ∈ s.dsts.map (·.1), d ∈ excl ∨ (X.imgs.find? d).isNone = true) :
    Won c f' X b excl env k env₁ (k + 1) := by
  have hfr : ∀ x, x ∉ s.dsts.map (·.1) → env₁[x]? = env[x]? := fun x hx => (bindVals_get hbind).1 x hx
  refine ⟨aggOk_step O.hP O.hb O.reach hs hok hbind hmake, Nat.le_succ _, fun x hx => ?_,
    fun x hx hn => ?_, fun x hx => domAt_mono hx⟩
  · exact hfr x fun hm => scope_ne O.hP hx (stmtAt_of_hblock O.hb hs hm) (Nat.le_refl _) rfl
  · refine hfr x fun hm => ?_
    rcases himg x hm with h | h
    · exact hn h
    · simp [Option.isNone_iff_eq_none.mp h] at hx

/-- The leaf at `path` of the value `val` of `cur`, from statement `k`: `matchLeaf` reads the output's
    `extract_value`s, or an `agg.make` that dominates the use. -/
theorem matchLeaf_exec {c : H.Ctx} {I : ExecutionEnv} {f' : HFunc} {X : Out} {b : Nat} {B' : HBlock}
    (O : OutCtx c f' X b B') (C : CallRel (HLang c I)) :
    ∀ (path : List Nat) (k : Nat) (cur : AggArg) (curTy : Ty) (k₁ : Nat) (o : Operand) (env : HEnv)
      (st : H.State) (bo : (HLang c I).BO) (val : H.Val),
      matchLeaf X b B'.body k cur curTy path = some (k₁, o) → ArgVal c env cur val →
      (∀ T, cur = .zero T → T = curTy) → (path = [] → ∀ x, cur = .op (.var x) → DomAt f'.skel f'.dom b k x) → AggOk c f' b k env →
      ExecBodyO (HLang c I) C env (B'.body.drop k) st bo →
      ∃ (env₁ : HEnv) (w : H.Val), Won c f' X b [] env k env₁ k₁ ∧
        ExecBodyO (HLang c I) C env₁ (B'.body.drop k₁) st bo ∧ H.evalOp env₁ o = some w ∧
        valAtPath val path = some w ∧ (∀ x, o = .var x → DomAt f'.skel f'.dom b k₁ x)
  | [], k, cur, curTy, k₁, o, env, st, bo, val, h, hv, hzt, hin, hok, hrun => by
    cases cur with
    | op o' =>
      simp only [matchLeaf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨env, val, Won.refl hok, hrun, hv, valAtPath_nil val, fun x hx => hin rfl x (by rw [hx])⟩
    | zero T =>
      cases T with
      | int bits =>
        simp only [matchLeaf, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨fuel, hz⟩ := hv
        have hz' : val = .int bits 0 := by
          simp only [H.Val.zeroOf] at hz
          split at hz
          · exact (Option.some.inj hz).symm
          · cases hz
        subst hz'
        exact ⟨env, .int bits 0, Won.refl hok, hrun, rfl, valAtPath_nil _, fun x hx => by cases hx⟩
      | _ => simp [matchLeaf] at h
  | i :: rest, k, cur, curTy, k₁, o, env, st, bo, val, h, hv, hzt, hin, hok, hrun => by
    simp only [matchLeaf] at h
    obtain ⟨fs, hfs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨childTy, hct, h⟩ := Option.bind_eq_some_iff.mp h
    cases cur with
    | zero T =>
      obtain ⟨fuel, hz⟩ := hv
      obtain rfl := hzt T rfl
      rw [O.structs] at hfs
      obtain ⟨fuel', fs', w, -, rfl, hw, hz'⟩ := zeroOf_field hz hfs hct
      obtain ⟨env₁, w₁, hwon, hrun₁, hev, hva, hdom⟩ := matchLeaf_exec O C rest k (.zero childTy)
        childTy k₁ o env st bo w h ⟨fuel', hz'⟩ (fun _ h => (by cases h; rfl)) (fun _ x hx => by cases hx) hok hrun
      refine ⟨env₁, w₁, hwon, hrun₁, hev, ?_, hdom⟩
      simpa [valAtPath_agg_cons, hw] using hva
    | op o₀ =>
      rcases orElse_some_cases h with hA | hB
      · split at hA
        · rename_i e eTy o' i' hbk
          split at hA
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, himg⟩ := hc
            rw [drop_cons_of_getElem? hbk] at hrun
            obtain ⟨fs₂, w, env₁, hev, hfi, hbind, hrun₁⟩ := exec_extract hrun
            obtain rfl : val = .agg fs₂ := Option.some.inj (hv.symm.trans hev)
            have hwon : Won c f' X b [] env k env₁ (k + 1) :=
              Won.of_step O hbk hbind hok (fun ty args h => by simp at h) (fun d hd => by
                simp only [List.map_cons, List.map_nil, List.mem_singleton] at hd
                subst hd; exact Or.inr himg)
            have hew : env₁[e]? = some w :=
              bindVals_nth (ds := [(e, eTy)]) (vs := [w]) (by simp) hbind (i := 0) rfl rfl
            obtain ⟨env₂, w₂, hwon₂, hrun₂, hev₂, hva₂, hdom₂⟩ := matchLeaf_exec O C rest (k + 1)
              (.op (.var e)) eTy k₁ o env₁ st bo w hA hew (fun _ h => by cases h) (fun _ x hx => by
                simp only [AggArg.op.injEq, Operand.var.injEq] at hx
                subst hx
                exact domAt_result O.hP (stmtAt_of_hblock O.hb hbk (by simp))) hwon.agg hrun₁
            refine ⟨env₂, w₂, hwon.trans hwon₂, hrun₂, hev₂, ?_, hdom₂⟩
            simpa [valAtPath_agg_cons, hfi] using hva₂
          · cases hA
        · cases hA
      · cases o₀ with
        | imm bits v => cases hB
        | var v =>
          simp only at hB
          obtain ⟨⟨mTy, mArgs⟩, hmk, hB⟩ := Option.bind_eq_some_iff.mp hB
          split at hB
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨-, hu⟩ := hc
            obtain ⟨next, hnext, hB⟩ := Option.bind_eq_some_iff.mp hB
            have hnz : zeroFits childTy next = true := by
              by_contra hn
              rw [if_neg hn] at hB
              cases hB
            rw [if_pos hnz] at hB
            have hmk' := hmk
            rw [O.makes, O.D, O.T] at hmk'
            have hMake := makesOf_make O.hP hmk'
            rw [O.D, O.T] at hu
            have hDom : DomAt f'.skel f'.dom b k v := Steps.useOk_sound (hPre_ids O.hP) hu
            obtain ⟨vs, hvs, hmapM⟩ := hok v mTy mArgs hMake hDom
            obtain rfl : val = .agg vs := Option.some.inj (hv.symm.trans hvs)
            obtain ⟨w, hw, hevw⟩ := (mapM_some_getElem hmapM).2 hnext
            obtain ⟨env₁, w₁, hwon, hrun₁, hev, hva, hdom⟩ := matchLeaf_exec O C rest k next childTy
              k₁ o env st bo w hB (ArgVal.of_eval hevw) (fun F hF => by
                subst hF; simpa [zeroFits] using hnz) (fun _ x hx =>
                hMake.args_dom O.hP O.hb O.reach hDom x (by rw [← hx]; exact List.mem_of_getElem? hnext))
              hok hrun
            refine ⟨env₁, w₁, hwon, hrun₁, hev, ?_, hdom⟩
            simpa [valAtPath_agg_cons, hw] using hva
          · cases hB

section rebuild

variable {c : H.Ctx} {I : ExecutionEnv} {f' : HFunc} {X : Out} {b : Nat} {B' : HBlock}

/-- What `matchRebuild` with this fuel says of a run. -/
def RebuildExec (O : OutCtx c f' X b B') (C : CallRel (HLang c I)) (fuel : Nat) : Prop :=
  ∀ (T : Ty) (k : Nat) (ids : List Nat) (k₁ : Nat) (ids₁ : List Nat) (r : Nat) (env : HEnv)
    (st : H.State) (o : (HLang c I).BO) (ws : List H.Val),
    matchRebuild c.structs X.imgs B'.body fuel T (k, ids) = some (k₁, ids₁, r) →
    (∀ x ∈ ids, DomAt f'.skel f'.dom b k x) → ids.mapM (fun x => env[x]?) = some ws →
    (∀ w ∈ ws, w.isScalar = true) → AggOk c f' b k env →
    ExecBodyO (HLang c I) C env (B'.body.drop k) st o →
    ∃ (env₁ : HEnv) (v : H.Val) (m : Nat), ids₁ = ids.drop m ∧ ExecBodyO (HLang c I) C env₁ (B'.body.drop k₁) st o ∧
      Won c f' X b [r] env k env₁ k₁ ∧ env₁[r]? = some v ∧ v.fitsIn c.structs T = true ∧
      v.leaves = ws.take m ∧ DomAt f'.skel f'.dom b k₁ r

theorem rebuildFields_exec (O : OutCtx c f' X b B') (C : CallRel (HLang c I)) (fuel : Nat)
    (ih : RebuildExec O C fuel) :
    ∀ (Fs : List Ty) (k : Nat) (ids : List Nat) (args : List AggArg) (k₁ : Nat) (ids₁ : List Nat)
      (args₁ : List AggArg) (env : HEnv) (st : H.State) (o : (HLang c I).BO) (ws L₀ : List H.Val),
      rebuildFields c.structs X.imgs (fun st F => matchRebuild c.structs X.imgs B'.body fuel F st)
        Fs (k, ids, args) = some (k₁, ids₁, args₁) →
      (∀ x ∈ ids, DomAt f'.skel f'.dom b k x) →
      (∀ x, AggArg.op (.var x) ∈ args → DomAt f'.skel f'.dom b k x) →
      ids.mapM (fun x => env[x]?) = some ws → (∀ w ∈ ws, w.isScalar = true) → AggOk c f' b k env →
      ExecBodyO (HLang c I) C env (B'.body.drop k) st o →
      (∀ vals, args.mapM (H.evalAggArg c env) = some vals → H.Val.leavesAll vals = L₀) →
      ∃ (env₁ : HEnv) (m : Nat), ids₁ = ids.drop m ∧ ExecBodyO (HLang c I) C env₁ (B'.body.drop k₁) st o ∧
        Won c f' X b [] env k env₁ k₁ ∧
        (∀ x, AggArg.op (.var x) ∈ args₁ → DomAt f'.skel f'.dom b k₁ x) ∧
        (∀ vals, args₁.mapM (H.evalAggArg c env₁) = some vals →
          H.Val.leavesAll vals = L₀ ++ ws.take m)
  | [], k, ids, args, k₁, ids₁, args₁, env, st, o, ws, L₀, h, hin, hargs, hws, hsc, hok, hrun, hacc => by
    simp only [rebuildFields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨env, 0, rfl, hrun, Won.refl hok, hargs, by simpa using hacc⟩
  | F :: Fs, k, ids, args, k₁, ids₁, args₁, env, st, o, ws, L₀, h, hin, hargs, hws, hsc, hok, hrun,
      hacc => by
    simp only [rebuildFields] at h
    obtain ⟨st', hst, hrest⟩ := Option.bind_eq_some_iff.mp h
    unfold rebuildField at hst
    rcases hal : aggLeaves c.structs sizeFuel F with _ | _ | ⟨l, ls⟩
    · rw [hal] at hst; cases hst
    · -- no leaf: `zero.F`
      rw [hal] at hst
      simp only at hst
      split at hst
      · rename_i hT
        simp only [Option.some.injEq] at hst
        subst hst
        have hnv : Ty.value F = false := by
          by_contra hv
          rw [aggLeaves_value (by simpa using hv)] at hal
          cases hal
        obtain ⟨env₁, m, hids, hrun₁, hw, hargs₁, hacc₁⟩ := rebuildFields_exec O C fuel ih Fs k ids
          (args ++ [.zero F]) k₁ ids₁ args₁ env st o ws L₀ hrest hin
          (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact hargs x hx
            · simp at hx)
          hws hsc hok hrun (fun vals hv => by
            obtain ⟨vals₀, r₂, h₁, h₂, rfl⟩ := mapM_append_inv hv
            obtain ⟨z, bs, hz, hbs, rfl⟩ := (MemLeg.mapM_cons_some _ _ _ _).mp h₂
            have hz' : H.Val.zeroOf c.structs sizeFuel F = some z := by
              simpa [H.evalAggArg, hnv] using hz
            have hzl : z.leaves = [] := MemLeg.zeroOf_leaves hz' hal
            have hbs' : bs = [] := by simpa using hbs
            subst hbs'
            rw [H.Val.leavesAll_append, hacc vals₀ h₁]
            simp [H.Val.leavesAll, hzl])
        exact ⟨env₁, m, hids, hrun₁, hw, hargs₁, hacc₁⟩
      · cases hst
    · -- a leaf of a value type, or a child aggregate
      rw [hal] at hst
      simp only at hst
      split at hst
      · rename_i hv
        cases ids with
        | nil => simp at hst
        | cons x ids' =>
          simp only [Option.some.injEq] at hst
          subst hst
          obtain ⟨w, ws', hxw, hws', rfl⟩ := (MemLeg.mapM_cons_some _ x ids' ws).mp hws
          have hws_sc : w.isScalar = true := hsc w (List.mem_cons_self ..)
          have hxin := hin x (List.mem_cons_self ..)
          obtain ⟨env₁, m, hids, hrun₁, hw, hargs₁, hacc₁⟩ := rebuildFields_exec O C fuel ih Fs k ids'
            (args ++ [.op (.var x)]) k₁ ids₁ args₁ env st o ws' (L₀ ++ [w]) hrest
            (fun y hy => hin y (List.mem_cons_of_mem _ hy))
            (fun y hy => by
              rcases List.mem_append.mp hy with hy | hy
              · exact hargs y hy
              · simp only [List.mem_singleton, AggArg.op.injEq, Operand.var.injEq] at hy
                rw [hy]
                exact hxin)
            hws' (fun w' hw' => hsc w' (List.mem_cons_of_mem _ hw')) hok hrun
            (fun vals hv => by
              obtain ⟨vals₀, r₂, h₁, h₂, rfl⟩ := mapM_append_inv hv
              obtain ⟨z, bs, hz, hbs, rfl⟩ := (MemLeg.mapM_cons_some _ _ _ _).mp h₂
              have hbs' : bs = [] := by simpa using hbs
              subst hbs'
              have hzw : z = w := by simpa [H.evalAggArg, H.evalOp, hxw] using hz.symm
              subst hzw
              rw [H.Val.leavesAll_append, hacc vals₀ h₁]
              simp [H.Val.leavesAll, H.Val.leaves_scalar hws_sc])
          refine ⟨env₁, m + 1, by simpa using hids, hrun₁, hw, hargs₁, fun vals hv => ?_⟩
          rw [hacc₁ vals hv]
          simp [List.append_assoc, List.take_succ_cons]
      · -- a child
        rename_i hnv
        have hnv' : Ty.value F = false := by simpa using hnv
        rcases hch : matchRebuild c.structs X.imgs B'.body fuel F (k, ids) with _ | ⟨k₂, ids₂, rc⟩
        · rw [hch] at hst; cases hst
        · rw [hch] at hst
          simp only at hst
          split at hst
          · rename_i himg
            simp only [Option.some.injEq] at hst
            subst hst
            obtain ⟨env₂, vc, mc, hids₂, hrun₂, hwon, hvc, hfit, hleaf, hdomrc⟩ :=
              ih F k ids k₂ ids₂ rc env st o ws hch hin hws hsc hok hrun
            have hwon' := hwon.drop_root himg
            have hin₂ : ∀ y ∈ ids₂, DomAt f'.skel f'.dom b k₂ y := fun y hy => by
              rw [hids₂] at hy
              exact hwon.scope y (hin y (List.mem_of_mem_drop hy))
            have hargs₂ : ∀ y, AggArg.op (.var y) ∈ args ++ [.op (.var rc)] →
                DomAt f'.skel f'.dom b k₂ y := fun y hy => by
              rcases List.mem_append.mp hy with hy | hy
              · exact hwon.scope y (hargs y hy)
              · simp only [List.mem_singleton, AggArg.op.injEq, Operand.var.injEq] at hy
                rw [hy]; exact hdomrc
            have hws₂ : ids₂.mapM (fun x => env₂[x]?) = some (ws.drop mc) := by
              rw [hids₂, mapM_frame env env₂ _ (fun y hy => hwon.frame y
                (hin y (List.mem_of_mem_drop hy)))]
              exact mapM_drop mc hws
            obtain ⟨env₁, m, hids, hrun₁, hw, hargs₁, hacc₁⟩ := rebuildFields_exec O C fuel ih Fs k₂ ids₂
              (args ++ [.op (.var rc)]) k₁ ids₁ args₁ env₂ st o (ws.drop mc) (L₀ ++ ws.take mc) hrest
              hin₂ hargs₂ hws₂ (fun w hw => hsc w (List.mem_of_mem_drop hw)) hwon.agg hrun₂
              (fun vals hv => by
                obtain ⟨vals₀, r₂, h₁, h₂, rfl⟩ := mapM_append_inv hv
                obtain ⟨z, bs, hz, hbs, rfl⟩ := (MemLeg.mapM_cons_some _ _ _ _).mp h₂
                have hbs' : bs = [] := by simpa using hbs
                subst hbs'
                have hzv : z = vc := by simpa [H.evalAggArg, H.evalOp, hvc] using hz.symm
                subst hzv
                rw [evalAggArg_frame (e := env) (fun y hy => hwon.frame y (hargs y hy))] at h₁
                rw [H.Val.leavesAll_append, hacc vals₀ h₁]
                simp [H.Val.leavesAll, hleaf])
            refine ⟨env₁, mc + m, by rw [hids, hids₂, List.drop_drop], hrun₁, hwon'.trans hw, hargs₁,
              fun vals hv => ?_⟩
            rw [hacc₁ vals hv, List.take_add, List.append_assoc]
          · cases hst

theorem rebuildExec_all (O : OutCtx c f' X b B') (C : CallRel (HLang c I)) :
    ∀ fuel, RebuildExec O C fuel
  | 0 => by
    intro T k ids k₁ ids₁ r env st o ws h
    simp [matchRebuild] at h
  | fuel + 1 => by
    intro T k ids k₁ ids₁ r env st o ws h hin hws hsc hok hrun
    simp only [matchRebuild] at h
    obtain ⟨fs, hfs, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨k₃, ids₃, args⟩, hloop, h3⟩ := Option.bind_eq_some_iff.mp h2
    simp only at h3
    rcases hs : B'.body[k₃]? with _ | s
    · rw [hs] at h3; cases h3
    rw [hs] at h3
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h3
    obtain ⟨r', hr', rfl, rfl, rfl⟩ := h3
    have hsr := makeRoot_spec hr'
    obtain ⟨env₃, m, hids, hrun₃, hw, hargs₃, hacc₃⟩ := rebuildFields_exec O C fuel (rebuildExec_all O C fuel)
      fs k ids [] k₃ ids₃ args env st o ws [] hloop hin (fun x hx => by simp at hx) hws hsc hok hrun
      (fun vals hv => by simp at hv; subst hv; rfl)
    rw [drop_cons_of_getElem? hs, hsr] at hrun₃
    obtain ⟨vals, env₄, hvals, hT, hfit, hbind, hrun₄⟩ := exec_aggMake hrun₃
    have hs' : B'.body[k₃]? = some ⟨[(r', T)], .aggMake T args⟩ := hsr ▸ hs
    have hSt : StmtAt f'.skel b k₃ r' := stmtAt_of_hblock O.hb hs' (by simp)
    have hmake : ∀ ty' args', (⟨[(r', T)], .aggMake T args⟩ : HStmt).inst = .aggMake ty' args' →
        ∃ vals', args'.mapM (H.evalAggArg c env₃) = some vals' ∧ [H.Val.agg vals] = [.agg vals'] := by
      intro ty' args' h
      cases h
      exact ⟨vals, hvals, rfl⟩
    have hok4 : AggOk c f' b (k₃ + 1) env₄ := aggOk_step O.hP O.hb O.reach hs' hw.agg hbind hmake
    have hfr : ∀ x, x ≠ r' → env₄[x]? = env₃[x]? := fun x hx =>
      (bindVals_get hbind).1 x (by simpa using hx)
    have hsc3 : ∀ x, DomAt f'.skel f'.dom b k x → x ≠ r' := fun x hx =>
      scope_ne O.hP hx hSt hw.mono
    have hr4 : env₄[r']? = some (.agg vals) := by
      have := bindVals_nth (ds := [(r', T)]) (vs := [H.Val.agg vals]) (by simp) hbind
        (i := 0) (d := (r', T)) (v := .agg vals) rfl rfl
      exact this
    refine ⟨env₄, .agg vals, m, hids, hrun₄, ⟨hok4, Nat.le_succ_of_le hw.mono, fun x hx => ?_,
      fun x hx hn => ?_, fun x hx => domAt_mono (hw.scope x hx)⟩, hr4, hfit, ?_, domAt_result O.hP hSt⟩
    · rw [hfr x (hsc3 x hx)]; exact hw.frame x hx
    · have hne : x ≠ r' := fun h => hn (by simp [h])
      rw [hfr x hne]; exact hw.frameImg x hx (by simp)
    · have := hacc₃ vals hvals
      simpa [H.Val.leaves] using this

end rebuild

/-! ## Operands that outlive the windows -/

/-- What the windows leave alone: an image of the renaming, or a value in scope at the point. -/
def Stable (X : Out) (f' : HFunc) (b k : Nat) (o : Operand) : Prop :=
  ∀ x, o = .var x → (X.imgs.find? x).isSome = true ∨ DomAt f'.skel f'.dom b k x

theorem Won.eval {c : H.Ctx} {f' : HFunc} {X : Out} {b : Nat} {env env₁ : HEnv} {k k₁ : Nat}
    (h : Won c f' X b [] env k env₁ k₁) {o : Operand} (hs : Stable X f' b k o) :
    H.evalOp env₁ o = H.evalOp env o := by
  cases o with
  | imm bits v => rfl
  | var x =>
    rcases hs x rfl with h1 | h1
    · exact h.frameImg x h1 (by simp)
    · exact h.frame x h1

theorem Won.stable {c : H.Ctx} {f' : HFunc} {X : Out} {b : Nat} {excl : List Nat} {env env₁ : HEnv}
    {k k₁ : Nat} (h : Won c f' X b excl env k env₁ k₁) {o : Operand} (hs : Stable X f' b k o) :
    Stable X f' b k₁ o :=
  fun x hx => (hs x hx).imp id (h.scope x)

theorem Won.mapM_eval {c : H.Ctx} {f' : HFunc} {X : Out} {b : Nat} {env env₁ : HEnv} {k k₁ : Nat}
    (h : Won c f' X b [] env k env₁ k₁) {l : List Operand} (hs : ∀ o ∈ l, Stable X f' b k o) :
    l.mapM (H.evalOp env₁) = l.mapM (H.evalOp env) :=
  mapM_congr_some fun o ho => h.eval (hs o ho)

/-- The images are those of the keys. -/
theorem imgs_isSome {keys : List Nat} {g : Nat → Nat} {k : Nat} (hk : k ∈ keys) :
    ((Steps.NatMap.ofList (keys.map fun k => (g k, ()))).find? (g k)).isSome = true := by
  rw [Steps.NatMap.find?_ofList]
  induction keys with
  | nil => cases hk
  | cons a l ih =>
    by_cases h : g a = g k
    · simp [List.lookup, h]
    · have hk' : k ∈ l := by
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact absurd rfl h
        · exact hk'
      have h' : (g k == g a) = false := by simpa using Ne.symm h
      simp only [List.map_cons, List.lookup, h']
      exact ih hk'

/-- The leaves of an aggregate operand, from the statement `k`. -/
theorem leafOps_exec {c : H.Ctx} {I : ExecutionEnv} {f' : HFunc} {X : Out} {b : Nat} {B' : HBlock}
    (O : OutCtx c f' X b B') (C : CallRel (HLang c I)) (src : Operand) (T : Ty) :
    ∀ (ls : List MemLeg.Leaf) (k : Nat) (acc : List Operand) (k₁ : Nat) (ops : List Operand)
      (env : HEnv) (st : H.State) (bo : (HLang c I).BO) (val : H.Val) (ws₀ : List H.Val),
      ls.foldlM (leafStep X b B'.body src T) (k, acc) = some (k₁, ops) →
      (∀ l ∈ ls, l.path ≠ []) → H.evalOp env src = some val → Stable X f' b k src →
      acc.mapM (H.evalOp env) = some ws₀ → (∀ o ∈ acc, Stable X f' b k o) → AggOk c f' b k env →
      ExecBodyO (HLang c I) C env (B'.body.drop k) st bo →
      ∃ (env₁ : HEnv) (ws : List H.Val), Won c f' X b [] env k env₁ k₁ ∧
        ExecBodyO (HLang c I) C env₁ (B'.body.drop k₁) st bo ∧
        ls.mapM (fun l => valAtPath val l.path) = some ws ∧
        ops.mapM (H.evalOp env₁) = some (ws₀ ++ ws) ∧ (∀ o ∈ ops, Stable X f' b k₁ o)
  | [], k, acc, k₁, ops, env, st, bo, val, ws₀, h, hne, hv, hsrc, hacc, hst, hok, hrun => by
    simp only [List.foldlM, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨env, [], Won.refl hok, hrun, rfl, by simpa using hacc, hst⟩
  | l :: ls, k, acc, k₁, ops, env, st, bo, val, ws₀, h, hne, hv, hsrc, hacc, hst, hok, hrun => by
    simp only [List.foldlM_cons] at h
    obtain ⟨⟨k₂, acc₂⟩, hstep, hrest⟩ := Option.bind_eq_some_iff.mp h
    simp only [leafStep] at hstep
    obtain ⟨⟨k₂', o⟩, hleaf, hstep⟩ := Option.bind_eq_some_iff.mp hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨env₁, w, hwon, hrun₁, hev, hva, hdom⟩ := matchLeaf_exec O C l.path k (.op src) T k₂' o
      env st bo val hleaf hv (fun _ h => by cases h) (fun hp => (hne l (List.mem_cons_self ..) hp).elim)
      hok hrun
    have hacc₁ : acc.mapM (H.evalOp env₁) = some ws₀ := by rw [hwon.mapM_eval hst]; exact hacc
    have hsrc₁ : H.evalOp env₁ src = some val := by rw [hwon.eval hsrc]; exact hv
    obtain ⟨env₂, ws, hwon₂, hrun₂, hmap, hops, hstab⟩ := leafOps_exec O C src T ls k₂' (acc ++ [o])
      k₁ ops env₁ st bo val (ws₀ ++ [w]) hrest (fun l' hl' => hne l' (List.mem_cons_of_mem _ hl'))
      hsrc₁ (hwon.stable hsrc) (by
        exact mapM_append_some _ _ _ hacc₁ (by simp [hev]))
      (fun o' ho' => by
        rcases List.mem_append.mp ho' with h' | h'
        · exact hwon.stable (hst o' h')
        · simp only [List.mem_singleton] at h'
          subst h'
          exact fun x hx => Or.inr (hdom x hx))
      hwon.agg hrun₁
    refine ⟨env₂, w :: ws, hwon.trans hwon₂, hrun₂, ?_, ?_, hstab⟩
    · simp [hva, hmap]
    · simpa [List.append_assoc] using hops

/-- The images of the keys are unchanged by a window: the output still reads the input's values. -/
theorem Won.renv {c : H.Ctx} {f' : HFunc} {X : Out} {b : Nat} {excl : List Nat} {env env₁ e : HEnv}
    {k k₁ : Nat} {keys : List Nat} {ren : List (Nat × Nat)}
    (hR : X.imgs = Steps.NatMap.ofList (keys.map fun k => (S11a.renId ren k, ())))
    (h : Won c f' X b excl env k env₁ k₁) (hre : REnv keys (S11a.renId ren) env e)
    (hx : ∀ k ∈ keys, S11a.renId ren k ∉ excl) : REnv keys (S11a.renId ren) env₁ e := fun x hxk =>
  (h.frameImg _ (by rw [hR]; exact imgs_isSome hxk) (hx x hxk)).trans (hre x hxk)

theorem evalOp_renOp {keys : List Nat} {r : Nat → Nat} {env e : HEnv} (hre : REnv keys r env e)
    {o : Operand} (hk : ∀ x, o = .var x → x ∈ keys) :
    H.evalOp env (renOp r o) = H.evalOp e o := by
  cases o with
  | imm bits v => rfl
  | var x => exact hre x (hk x rfl)

theorem stable_renOp {X : Out} {f' : HFunc} {b k : Nat} {keys : List Nat} {ren : List (Nat × Nat)}
    (hR : X.imgs = Steps.NatMap.ofList (keys.map fun k => (S11a.renId ren k, ()))) {o : Operand}
    (hk : ∀ x, o = .var x → x ∈ keys) : Stable X f' b k (renOp (S11a.renId ren) o) := by
  intro x hx
  cases o with
  | imm bits v => cases hx
  | var y =>
    simp only [renOp, Operand.var.injEq] at hx
    subst hx
    left
    rw [hR]
    exact imgs_isSome (hk y rfl)

/-- The operands of a call or a `return`, expanded: scalars renamed, aggregates as their leaves. -/
theorem expandOps_exec {c : H.Ctx} {I : ExecutionEnv} {f' : HFunc} {X : Out} {b : Nat} {B' : HBlock}
    (O : OutCtx c f' X b B') (C : CallRel (HLang c I)) (decls : List (Nat × Ty))
    (ren : List (Nat × Nat)) (keys : List Nat)
    (hR : X.imgs = Steps.NatMap.ofList (keys.map fun k => (S11a.renId ren k, ()))) (e : HEnv) :
    ∀ (os : List Operand) (Ts : List Ty) (k : Nat) (acc : List Operand) (k₁ : Nat)
      (ops : List Operand) (env : HEnv) (st : H.State) (bo : (HLang c I).BO) (vs ws₀ : List H.Val),
      expandOps X decls ren b B'.body os Ts (k, acc) = .ok (k₁, ops) →
      os.mapM (H.evalOp e) = some vs → List.Forall₂ (fun v T => v.fitsIn c.structs T = true) vs Ts →
      (∀ o ∈ os, ∀ x, o = .var x → x ∈ keys) → REnv keys (S11a.renId ren) env e →
      acc.mapM (H.evalOp env) = some ws₀ → (∀ o ∈ acc, Stable X f' b k o) → AggOk c f' b k env →
      ExecBodyO (HLang c I) C env (B'.body.drop k) st bo →
      ∃ (env₁ : HEnv), Won c f' X b [] env k env₁ k₁ ∧
        ExecBodyO (HLang c I) C env₁ (B'.body.drop k₁) st bo ∧
        ops.mapM (H.evalOp env₁) = some (ws₀ ++ H.Val.leavesAll vs) ∧
        (∀ o ∈ ops, Stable X f' b k₁ o)
  | [], [], k, acc, k₁, ops, env, st, bo, vs, ws₀, h, hos, hfit, hkeys, hre, hacc, hst, hok, hrun => by
    simp only [expandOps, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.mapM_nil, pure, Option.some.injEq] at hos
    subst hos
    exact ⟨env, Won.refl hok, hrun, by simpa [H.Val.leavesAll] using hacc, hst⟩
  | [], _ :: _, k, acc, k₁, ops, env, st, bo, vs, ws₀, h, _, _, _, _, _, _, _, _ => by
    simp [expandOps] at h
  | _ :: _, [], k, acc, k₁, ops, env, st, bo, vs, ws₀, h, _, _, _, _, _, _, _, _ => by
    simp [expandOps] at h
  | o :: os, T :: Ts, k, acc, k₁, ops, env, st, bo, vs, ws₀, h, hos, hfit, hkeys, hre, hacc, hst, hok,
      hrun => by
    obtain ⟨v, vs', hov, hos', rfl⟩ := (MemLeg.mapM_cons_some _ o os vs).mp hos
    cases hfit with
    | cons hv hfit' =>
    have hkeys' : ∀ o' ∈ os, ∀ x, o' = .var x → x ∈ keys := fun o' ho' => hkeys o' (List.mem_cons_of_mem _ ho')
    have hko : ∀ x, o = .var x → x ∈ keys := hkeys o (List.mem_cons_self ..)
    simp only [expandOps] at h
    by_cases hop : (!opFits X.structs decls T o) = true
    · rw [if_pos hop] at h; cases h
    simp only [hop, ↓reduceIte] at h
    by_cases hval : Ty.value T = true
    · rw [if_pos hval] at h
      have hsc : v.isScalar = true := ConvTests.isScalar_of_fitsIn hval hv
      have hev : H.evalOp env (renOp (S11a.renId ren) o) = some v := by
        rw [evalOp_renOp hre hko]; exact hov
      obtain ⟨env₁, hwon, hrun₁, hops, hstab⟩ := expandOps_exec O C decls ren keys hR e os Ts k
        (acc ++ [renOp (S11a.renId ren) o]) k₁ ops env st bo vs' (ws₀ ++ [v]) h hos' hfit' hkeys' hre
        (mapM_append_some _ _ _ hacc (by simp [hev]))
        (fun o' ho' => by
          rcases List.mem_append.mp ho' with h' | h'
          · exact hst o' h'
          · simp only [List.mem_singleton] at h'
            subst h'
            exact stable_renOp hR hko)
        hok hrun
      refine ⟨env₁, hwon, hrun₁, ?_, hstab⟩
      simpa [H.Val.leavesAll, H.Val.leaves_scalar hsc] using hops
    · simp only [hval, ↓reduceIte] at h
      have hvf : Ty.value T = false := by simpa using hval
      cases o with
      | imm bits n => simp at h
      | var x =>
        cases hls : expandTy X.structs T with
        | none => simp [hls] at h
        | some ls =>
          simp only [hls] at h
          rcases hl : leafOps X b B'.body (.var (S11a.renId ren x)) T ls k with _ | ⟨k', ops'⟩
          · rw [hl] at h; cases h
          rw [hl] at h
          simp only at h
          have hlf0 : aggLeaves X.structs sizeFuel T = some ls := expandTy_agg hls hvf
          have hlf : aggLeaves c.structs sizeFuel T = some ls := by rw [← O.structs]; exact hlf0
          have hsrc : H.evalOp env (.var (S11a.renId ren x)) = some v := by
            rw [show H.evalOp env (.var (S11a.renId ren x)) = env[S11a.renId ren x]? from rfl,
              hre x (hko x rfl)]
            exact hov
          have hstabsrc : Stable X f' b k (.var (S11a.renId ren x)) :=
            stable_renOp (o := .var x) hR (fun y hy => by cases hy; exact hko x rfl)
          obtain ⟨env₁, ws, hwon, hrun₁, hmap, hops', hstab'⟩ := leafOps_exec O C (.var (S11a.renId ren x)) T
            ls k [] k' ops' env st bo v [] hl
            (aggLeaves_path_ne hvf hlf0) hsrc hstabsrc rfl (fun _ h => by cases h) hok hrun
          have hws : ws = v.leaves := by
            have := leaves_valAtPath c.structs sizeFuel T v ls hv hlf
            rw [hmap] at this
            exact Option.some.inj this
          subst hws
          have hre₁ := hwon.renv hR hre (fun _ _ => by simp)
          obtain ⟨env₂, hwon₂, hrun₂, hops₂, hstab₂⟩ := expandOps_exec O C decls ren keys hR e os Ts k'
            (acc ++ ops') k₁ ops env₁ st bo vs' (ws₀ ++ v.leaves) h hos' hfit' hkeys' hre₁
            (mapM_append_some _ _ _ (by rw [hwon.mapM_eval hst]; exact hacc) (by simpa using hops'))
            (fun o' ho' => by
              rcases List.mem_append.mp ho' with h' | h'
              · exact hwon.stable (hst o' h')
              · exact hstab' o' h')
            hwon.agg hrun₁
          refine ⟨env₂, hwon.trans hwon₂, hrun₂, ?_, hstab₂⟩
          simpa [H.Val.leavesAll, List.append_assoc] using hops₂

theorem mapM_map_fst {α : Type} (g : Nat → Option α) :
    ∀ (l : List (Nat × Ty)), (l.map (·.1)).mapM g = l.mapM (fun p => g p.1)
  | [] => rfl
  | p :: l => by simp [List.mapM_cons, mapM_map_fst g l]

/-- The entry block of a function starts with no `agg.make` in scope. -/
theorem aggOk_entry {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {b : Nat}
    (hroot : f.dom.idom.find? b = none) {env : HEnv} : AggOk c f b 0 env := by
  intro d ty args hmk hdom
  obtain ⟨bd, kd, blkd, sd, hbd, hsd, hdsts, hinst, hops⟩ := hmk
  have hSd : StmtAt f.skel bd kd d := stmtAt_of_hblock hbd hsd (by simp [hdsts])
  rcases (domAt_stmt (uniqueDefs_of hP) hSd).mp hdom with ⟨-, h2⟩ | ⟨h1, h2⟩
  · omega
  · cases h2 with
    | refl => exact absurd rfl h1
    | step hs _ => rw [hroot] at hs; cases hs

/-- The results of a call, from the statement `k`: each scalar is the new call's, each aggregate is
    rebuilt from the leaves that follow. -/
theorem resultWin_exec {c : H.Ctx} {I : ExecutionEnv} {f' : HFunc} {X : Out} {b : Nat} {B' : HBlock}
    (O : OutCtx c f' X b B') (C : CallRel (HLang c I)) (ren : List (Nat × Nat)) :
    ∀ (ds dsts' : List (Nat × Ty)) (k k₁ n : Nat) (env : HEnv) (st : H.State)
      (bo : (HLang c I).BO) (vals : List H.Val),
      resultWin X ren B'.body k ds dsts' = .ok (k₁, n) →
      List.Forall₂ (fun p v => v.fitsIn c.structs p.2 = true) ds vals →
      dsts'.mapM (fun p => env[p.1]?) = some (H.Val.leavesAll vals) →
      (∀ p ∈ dsts', DomAt f'.skel f'.dom b k p.1) → AggOk c f' b k env →
      ExecBodyO (HLang c I) C env (B'.body.drop k) st bo →
      ∃ (env₁ : HEnv), Won c f' X b (ds.map fun p => S11a.renId ren p.1) env k env₁ k₁ ∧
        ExecBodyO (HLang c I) C env₁ (B'.body.drop k₁) st bo ∧
        List.Forall₂ (fun p v => env₁[S11a.renId ren p.1]? = some v) ds vals ∧
        ∀ p ∈ ds, DomAt f'.skel f'.dom b k₁ (S11a.renId ren p.1)
  | [], dsts', k, k₁, n, env, st, bo, vals, h, hfit, hleaf, hdom, hok, hrun => by
    cases hfit
    cases dsts' with
    | nil =>
      simp only [resultWin, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨env, Won.refl hok, hrun, .nil, fun p hp => by simp at hp⟩
    | cons q qs => simp [resultWin] at h
  | (d, T) :: ds, dsts', k, k₁, n, env, st, bo, vals, h, hfit, hleaf, hdom, hok, hrun => by
    cases hfit with
    | cons hv hfit' =>
    rename_i v vs
    have hv : v.fitsIn c.structs T = true := hv
    by_cases hval : Ty.value T = true
    · -- a scalar result
      have hsc : v.isScalar = true := ConvTests.isScalar_of_fitsIn hval hv
      cases dsts' with
      | nil => simp [resultWin, hval] at h
      | cons q qs =>
        obtain ⟨d', T'⟩ := q
        simp only [resultWin, hval, ↓reduceIte] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨-, hl⟩ := hc
          rcases hr : resultWin X ren B'.body k ds qs with e | ⟨k', n'⟩
          · simp [hr] at h
          simp only [hr, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨w, ws, hw, hqs, hws⟩ := (MemLeg.mapM_cons_some _ _ _ _).mp hleaf
          rw [show H.Val.leavesAll (v :: vs) = v :: H.Val.leavesAll vs by
            simp [H.Val.leavesAll, H.Val.leaves_scalar hsc]] at hws
          obtain ⟨rfl, rfl⟩ := List.cons.inj hws
          obtain ⟨env₁, hwon, hrun₁, hrel, hdoms⟩ := resultWin_exec O C ren ds qs k k' n' env st bo vs
            hr hfit' hqs (fun p hp => hdom p (List.mem_cons_of_mem _ hp)) hok hrun
          have hrd : S11a.renId ren d = d' := S11a.renId_some (by simpa using hl)
          have hd' : DomAt f'.skel f'.dom b k d' := hdom (d', T') (List.mem_cons_self ..)
          refine ⟨env₁, hwon.excl (fun x hx => List.mem_cons_of_mem _ hx), hrun₁, .cons ?_ hrel, ?_⟩
          · rw [hrd, hwon.frame d' hd']; exact hw
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · rw [hrd]; exact hwon.scope d' hd'
            · exact hdoms p hp
        · cases h
    · -- an aggregate result, rebuilt from its leaves
      have hvf : Ty.value T = false := by simpa using hval
      simp only [resultWin, hval, ↓reduceIte] at h
      cases hls : expandTy X.structs T with
      | none => simp [hls] at h
      | some ls =>
        simp only [hls] at h
        have hlf0 : aggLeaves X.structs sizeFuel T = some ls := expandTy_agg hls hvf
        have hlf : aggLeaves c.structs sizeFuel T = some ls := by rw [← O.structs]; exact hlf0
        have hT : Ty.hType c.structs sizeFuel T = true := by
          rw [← O.structs]; exact expandTy_hType hls hvf
        have hmap := leaves_valAtPath c.structs sizeFuel T v ls hv hlf
        have hlen : v.leaves.length = ls.length := (mapM_some_getElem hmap).1
        by_cases hc : (((dsts'.take ls.length).length == ls.length &&
              (dsts'.take ls.length).map (·.2) == ls.map (·.ty) &&
              (dsts'.take ls.length).all fun p => (X.imgs.find? p.1).isNone) = true)
        swap
        · simp only [hc, ↓reduceIte] at h; cases h
        simp only [hc, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hlenT, -⟩, himg⟩ := hc
        rcases hrb : matchRebuild X.structs X.imgs B'.body sizeFuel T
            (k, (dsts'.take ls.length).map (·.1)) with _ | ⟨k', _ | ⟨i, is⟩, root⟩
        · rw [hrb] at h; first | cases h | simp at h
        swap
        · rw [hrb] at h; first | cases h | simp at h
        rw [hrb] at h
        by_cases hl : (List.lookup d ren == some root) = true
        swap
        · simp only [hl, ↓reduceIte] at h; cases h
        simp only [hl, ↓reduceIte] at h
        rcases hr : resultWin X ren B'.body k' ds (dsts'.drop ls.length) with e | ⟨k'', n'⟩
        · simp [hr] at h
        simp only [hr, Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hsplit : H.Val.leavesAll (v :: vs) = v.leaves ++ H.Val.leavesAll vs := by
          simp [H.Val.leavesAll]
        rw [hsplit] at hleaf
        have hpre : (dsts'.take ls.length).mapM (fun p => env[p.1]?) = some v.leaves := by
          have := mapM_take (n := ls.length) hleaf
          rwa [List.take_left' hlen] at this
        have hrest : (dsts'.drop ls.length).mapM (fun p => env[p.1]?) = some (H.Val.leavesAll vs) := by
          have := mapM_drop (n := ls.length) hleaf
          rwa [List.drop_left' hlen] at this
        have hws : ((dsts'.take ls.length).map (·.1)).mapM (fun x => env[x]?) = some v.leaves := by
          rw [mapM_map_fst]; exact hpre
        have hin : ∀ x ∈ (dsts'.take ls.length).map (·.1), DomAt f'.skel f'.dom b k x := by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact hdom p (List.mem_of_mem_take hp)
        rw [O.structs] at hrb
        obtain ⟨env₁, v₁, m', hids, hrun₁, hwon, hvr, hfit₁, hleaf₁, hdomr⟩ :=
          rebuildExec_all O C sizeFuel T k ((dsts'.take ls.length).map (·.1)) k' [] root env st bo
            v.leaves hrb hin hws (Val.leaves_scalar_all v) hok hrun
        have hlen'' : v.leaves.length ≤ m' := by
          have h1 := congrArg List.length hids
          simp only [List.length_nil, List.length_drop, List.length_map] at h1
          omega
        have hveq : v₁ = v :=
          leaves_inj' c.structs hT hfit₁ hv (by rw [hleaf₁, List.take_of_length_le hlen''])
        subst hveq
        have hrd : S11a.renId ren d = root := S11a.renId_some (by simpa using hl)
        obtain ⟨env₂, hwon₂, hrun₂, hrel, hdoms⟩ := resultWin_exec O C ren ds
          (dsts'.drop ls.length) k' k'' n' env₁ st bo vs hr hfit'
          (by
            rw [mapM_congr_some (g := fun p => env[p.1]?) (fun p hp =>
              hwon.frame p.1 (hdom p (List.mem_of_mem_drop hp)))]
            exact hrest)
          (fun p hp => hwon.scope p.1 (hdom p (List.mem_of_mem_drop hp))) hwon.agg hrun₁
        have hw1 := hwon.excl (excl' := ((d, T) :: ds).map fun p => S11a.renId ren p.1) (by
          intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp [hrd])
        refine ⟨env₂, hw1.trans (hwon₂.excl (fun x hx => List.mem_cons_of_mem _ hx)), hrun₂,
          .cons ?_ hrel, ?_⟩
        · rw [hrd, hwon₂.frame root hdomr]; exact hvr
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · rw [hrd]; exact hwon₂.scope root hdomr
          · exact hdoms p hp


/-- The parameters of a function, from the statement `k` of its entry block: each scalar is kept, each
    aggregate is rebuilt from the leaf parameters. -/
theorem checkParams_exec {c : H.Ctx} {I : ExecutionEnv} {f' : HFunc} {X : Out} {b : Nat} {B' : HBlock}
    (O : OutCtx c f' X b B') (C : CallRel (HLang c I)) (ren : List (Nat × Nat)) :
    ∀ (ps ps' : List (Nat × Ty)) (k k₁ n : Nat) (env : HEnv) (st : H.State)
      (bo : (HLang c I).BO) (vals : List H.Val),
      checkParams X ren B'.body k ps ps' = .ok (k₁, n) →
      List.Forall₂ (fun p v => v.fitsIn c.structs p.2 = true) ps vals →
      ps'.mapM (fun p => env[p.1]?) = some (H.Val.leavesAll vals) →
      (∀ p ∈ ps', DomAt f'.skel f'.dom b k p.1) → AggOk c f' b k env →
      ExecBodyO (HLang c I) C env (B'.body.drop k) st bo →
      ∃ (env₁ : HEnv), Won c f' X b (ps.map fun p => S11a.renId ren p.1) env k env₁ k₁ ∧
        ExecBodyO (HLang c I) C env₁ (B'.body.drop k₁) st bo ∧
        List.Forall₂ (fun p v => env₁[S11a.renId ren p.1]? = some v) ps vals ∧
        ∀ p ∈ ps, DomAt f'.skel f'.dom b k₁ (S11a.renId ren p.1)
  | [], ps', k, k₁, n, env, st, bo, vals, h, hfit, hleaf, hdom, hok, hrun => by
    cases hfit
    cases ps' with
    | nil =>
      simp only [checkParams, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨env, Won.refl hok, hrun, .nil, fun p hp => by simp at hp⟩
    | cons q qs => simp [checkParams] at h
  | (u, T) :: ps, ps', k, k₁, n, env, st, bo, vals, h, hfit, hleaf, hdom, hok, hrun => by
    cases hfit with
    | cons hv hfit' =>
    rename_i v vs
    have hv : v.fitsIn c.structs T = true := hv
    by_cases hval : Ty.value T = true
    · -- a scalar result
      have hsc : v.isScalar = true := ConvTests.isScalar_of_fitsIn hval hv
      cases ps' with
      | nil => simp [checkParams, hval] at h
      | cons q qs =>
        obtain ⟨u', T'⟩ := q
        simp only [checkParams, hval, ↓reduceIte] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨hpu, -⟩, hnone⟩ := hc
          subst hpu
          rcases hr : checkParams X ren B'.body k ps qs with e | ⟨k', n'⟩
          · simp [hr] at h
          simp only [hr, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨w, ws, hw, hqs, hws⟩ := (MemLeg.mapM_cons_some _ _ _ _).mp hleaf
          rw [show H.Val.leavesAll (v :: vs) = v :: H.Val.leavesAll vs by
            simp [H.Val.leavesAll, H.Val.leaves_scalar hsc]] at hws
          obtain ⟨rfl, rfl⟩ := List.cons.inj hws
          obtain ⟨env₁, hwon, hrun₁, hrel, hdoms⟩ := checkParams_exec O C ren ps qs k k' n' env st bo vs
            hr hfit' hqs (fun p hp => hdom p (List.mem_cons_of_mem _ hp)) hok hrun
          have hrd : S11a.renId ren u' = u' := S11a.renId_none (Option.isNone_iff_eq_none.mp hnone)
          have hd' : DomAt f'.skel f'.dom b k u' := hdom (u', T') (List.mem_cons_self ..)
          refine ⟨env₁, hwon.excl (fun x hx => List.mem_cons_of_mem _ hx), hrun₁, .cons ?_ hrel, ?_⟩
          · rw [hrd, hwon.frame u' hd']; exact hw
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · rw [hrd]; exact hwon.scope u' hd'
            · exact hdoms p hp
        · cases h
    · -- an aggregate result, rebuilt from its leaves
      have hvf : Ty.value T = false := by simpa using hval
      simp only [checkParams, hval, ↓reduceIte] at h
      cases hls : expandTy X.structs T with
      | none => simp [hls] at h
      | some ls =>
        simp only [hls] at h
        have hlf0 : aggLeaves X.structs sizeFuel T = some ls := expandTy_agg hls hvf
        have hlf : aggLeaves c.structs sizeFuel T = some ls := by rw [← O.structs]; exact hlf0
        have hT : Ty.hType c.structs sizeFuel T = true := by
          rw [← O.structs]; exact expandTy_hType hls hvf
        have hmap := leaves_valAtPath c.structs sizeFuel T v ls hv hlf
        have hlen : v.leaves.length = ls.length := (mapM_some_getElem hmap).1
        by_cases hc : (((ps'.take ls.length).length == ls.length &&
              (ps'.take ls.length).map (·.2) == ls.map (·.ty) &&
              (ps'.take ls.length).all fun p => (X.imgs.find? p.1).isNone) = true)
        swap
        · simp only [hc, ↓reduceIte] at h; cases h
        simp only [hc, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hlenT, -⟩, himg⟩ := hc
        rcases hrb : matchRebuild X.structs X.imgs B'.body sizeFuel T
            (k, (ps'.take ls.length).map (·.1)) with _ | ⟨k', _ | ⟨i, is⟩, root⟩
        · rw [hrb] at h; first | cases h | simp at h
        swap
        · rw [hrb] at h; first | cases h | simp at h
        rw [hrb] at h
        by_cases hl : (List.lookup u ren == some root) = true
        swap
        · simp only [hl, ↓reduceIte] at h; cases h
        simp only [hl, ↓reduceIte] at h
        rcases hr : checkParams X ren B'.body k' ps (ps'.drop ls.length) with e | ⟨k'', n'⟩
        · simp [hr] at h
        simp only [hr, Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hsplit : H.Val.leavesAll (v :: vs) = v.leaves ++ H.Val.leavesAll vs := by
          simp [H.Val.leavesAll]
        rw [hsplit] at hleaf
        have hpre : (ps'.take ls.length).mapM (fun p => env[p.1]?) = some v.leaves := by
          have := mapM_take (n := ls.length) hleaf
          rwa [List.take_left' hlen] at this
        have hrest : (ps'.drop ls.length).mapM (fun p => env[p.1]?) = some (H.Val.leavesAll vs) := by
          have := mapM_drop (n := ls.length) hleaf
          rwa [List.drop_left' hlen] at this
        have hws : ((ps'.take ls.length).map (·.1)).mapM (fun x => env[x]?) = some v.leaves := by
          rw [mapM_map_fst]; exact hpre
        have hin : ∀ x ∈ (ps'.take ls.length).map (·.1), DomAt f'.skel f'.dom b k x := by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact hdom p (List.mem_of_mem_take hp)
        rw [O.structs] at hrb
        obtain ⟨env₁, v₁, m', hids, hrun₁, hwon, hvr, hfit₁, hleaf₁, hdomr⟩ :=
          rebuildExec_all O C sizeFuel T k ((ps'.take ls.length).map (·.1)) k' [] root env st bo
            v.leaves hrb hin hws (Val.leaves_scalar_all v) hok hrun
        have hlen'' : v.leaves.length ≤ m' := by
          have h1 := congrArg List.length hids
          simp only [List.length_nil, List.length_drop, List.length_map] at h1
          omega
        have hveq : v₁ = v :=
          leaves_inj' c.structs hT hfit₁ hv (by rw [hleaf₁, List.take_of_length_le hlen''])
        subst hveq
        have hrd : S11a.renId ren u = root := S11a.renId_some (by simpa using hl)
        obtain ⟨env₂, hwon₂, hrun₂, hrel, hdoms⟩ := checkParams_exec O C ren ps
          (ps'.drop ls.length) k' k'' n' env₁ st bo vs hr hfit'
          (by
            rw [mapM_congr_some (g := fun p => env[p.1]?) (fun p hp =>
              hwon.frame p.1 (hdom p (List.mem_of_mem_drop hp)))]
            exact hrest)
          (fun p hp => hwon.scope p.1 (hdom p (List.mem_of_mem_drop hp))) hwon.agg hrun₁
        have hw1 := hwon.excl (excl' := ((u, T) :: ps).map fun p => S11a.renId ren p.1) (by
          intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp [hrd])
        refine ⟨env₂, hw1.trans (hwon₂.excl (fun x hx => List.mem_cons_of_mem _ hx)), hrun₂,
          .cons ?_ hrel, ?_⟩
        · rw [hrd, hwon₂.frame root hdomr]; exact hvr
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · rw [hrd]; exact hwon₂.scope root hdomr
          · exact hdoms p hp

end Fe.Sonatina.Stage3.Place.ExpandAbi
