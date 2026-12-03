import Fe.Sonatina.Stage3.Steps.ObjByvalSim

namespace Fe.Sonatina.H

open Ethereum Fe Fe.Sonatina

/-- The fields loaded one after the other span the sum of their sizes. -/
theorem foldl_loadTy_size (structs : List (String × List Ty)) (fuel : Nat) (st : H.State) (b o : Nat)
    (ih : ∀ (ty : Ty) (o' : Nat) (v : Val) (n n₀ : Nat), st.loadTy structs b fuel o' ty = some (v, n) →
      sizeOf structs fuel ty = some n₀ → n = n₀) :
    ∀ (tys : List Ty) (done : List Val) (a : Nat) (res : List Val × Nat) (n₀ : Nat),
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let r ← st.loadTy structs b fuel (o + acc.2) t
        return (acc.1 ++ [r.1], acc.2 + r.2)) (done, a) = some res →
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some n₀ → res.2 = n₀
  | [], done, a, res, n₀, h, hs => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h hs
    subst h
    exact hs
  | t :: tys, done, a, res, n₀, h, hs => by
    simp only [List.foldlM_cons] at h hs
    cases hl : st.loadTy structs b fuel (o + a) t with
    | none => simp [hl] at h
    | some r =>
      cases hso : sizeOf structs fuel t with
      | none => simp [hso] at hs
      | some s =>
        simp only [hl, some_bind', Option.pure_def] at h
        have e : ((fun x => a + x) <$> some s : Option Nat) = some (a + s) := rfl
        simp only [hso, e, some_bind'] at hs
        have hrs : r.2 = s := ih t (o + a) r.1 r.2 s hl hso
        exact foldl_loadTy_size structs fuel st b o ih tys (done ++ [r.1]) (a + r.2) res n₀ h
          (by rw [hrs]; exact hs)

/-- A typed load spans the size of the type. -/
theorem State.loadTy_size (structs : List (String × List Ty)) (st : H.State) (b : Nat) :
    ∀ (fuel : Nat) (ty : Ty) (o : Nat) (v : Val) (n n₀ : Nat),
      st.loadTy structs b fuel o ty = some (v, n) → sizeOf structs fuel ty = some n₀ → n = n₀
  | fuel, ty, o, v, n, n₀, h, hs => by
    cases ty with
    | int k =>
      simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', -, rfl⟩ := h
      simp only [sizeOf, Option.some.injEq] at hs
      omega
    | ptr p =>
      simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', -, rfl⟩ := h
      simp only [sizeOf, Option.some.injEq] at hs
      omega
    | objRef p =>
      simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', -, rfl⟩ := h
      simp only [sizeOf, Option.some.injEq] at hs
      omega
    | unit | constRef _ | enum _ =>
      cases fuel <;> simp [State.loadTy, Ty.fieldTys] at h
    | struct name =>
      cases fuel with
      | zero => simp [State.loadTy] at h
      | succ fuel =>
        have ih := fun ty o v n n₀ h hs => State.loadTy_size structs st b fuel ty o v n n₀ h hs
        simp only [State.loadTy, Ty.fieldTys] at h
        cases hl : structs.lookup name with
        | none => simp [hl] at h
        | some tys =>
          simp only [hl, some_bind'] at h
          obtain ⟨res, hres, hv⟩ := Option.bind_eq_some_iff.mp h
          have hv' : Val.agg res.1 = v ∧ res.2 = n := by simpa using hv
          obtain ⟨-, rfl⟩ := hv'
          simp only [sizeOf, hl, some_bind'] at hs
          exact foldl_loadTy_size structs fuel st b o ih tys [] 0 res n₀ hres hs
    | array elem len =>
      cases fuel with
      | zero => simp [State.loadTy] at h
      | succ fuel =>
        have ih := fun ty o v n n₀ h hs => State.loadTy_size structs st b fuel ty o v n n₀ h hs
        simp only [State.loadTy, Ty.fieldTys, some_bind'] at h
        obtain ⟨res, hres, hv⟩ := Option.bind_eq_some_iff.mp h
        have hv' : Val.agg res.1 = v ∧ res.2 = n := by simpa using hv
        obtain ⟨-, rfl⟩ := hv'
        simp only [sizeOf] at hs
        cases hso : sizeOf structs fuel elem with
        | none => simp [hso] at hs
        | some s =>
          simp only [hso, Option.map_some, Option.some.injEq] at hs
          have hsz := foldlM_sizeOf_replicate structs fuel hso len 0
          rw [Nat.zero_add] at hsz
          have := foldl_loadTy_size structs fuel st b o ih (List.replicate len elem) [] 0 res (len * s) hres hsz
          omega

end Fe.Sonatina.H

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- `obj.load` of the block `b` at type `T` succeeds in `st`, with the value `v`. -/
def Loadable (structs : List (String × List Ty)) (st : H.State) (b : Nat) (T : Ty) (v : H.Val) : Prop :=
  ∃ n blk, H.sizeOf structs sizeFuel T = some n ∧ 0 < n ∧ Ty.hType structs sizeFuel T = true ∧
    st.blocks[b]? = some blk ∧ n ≤ blk.size ∧ n < 2 ^ 256 ∧ (st.cellsAt b 0 n).all MByte.written = true ∧
    st.loadTy structs b sizeFuel 0 T = some (v, n)

/-- A load that gives values: the one value read, at the pointer the operand holds; if the pointer is to the start
    of a block, the block is loadable with that value; and the state is as it was. -/
theorem load_inv {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st st₁ : H.State} {l o : Nat} {T : Ty}
    {vs : List H.Val}
    (hn0 : (∀ n, H.sizeOf c.structs sizeFuel T = some n → 0 < n) ∧ Ty.hType c.structs sizeFuel T = true)
    (h : HStep c I env st (loadStmt l T o) (.ok vs st₁)) :
    ∃ (val : H.Val) (b₀ o₀ : Nat), vs = [val] ∧ env[o]? = some (.ptr b₀ o₀) ∧ st₁ = st ∧
      (o₀ = 0 → Loadable c.structs st b₀ T val) := by
  obtain ⟨hpos₀, hht⟩ := hn0
  cases h with
  | ok hi =>
    simp only [loadStmt, H.stepInst, H.evalOp, hht, if_true] at hi
    cases hx : env[o]? with
    | none => rw [hx] at hi; cases hi
    | some x =>
      rw [hx] at hi
      cases x with
      | agg fs => simp [H.Val.isScalar] at hi
      | cref t g p => simp [H.Val.isScalar] at hi
      | int bits v =>
        simp only [H.Val.isScalar, if_true] at hi
        split at hi
        · rename_i n hn
          have hpos := hpos₀ n hn
          simp [H.State.range, show n ≠ 0 by omega] at hi
        · cases hi
      | ptr b₀ o₀ =>
        simp only [H.Val.isScalar, if_true] at hi
        split at hi
        · rename_i n hn
          split at hi
          · rename_i b₂ o₂ hrange
            split at hi
            · rename_i hw
              split at hi
              · rename_i v₂ n₂ hload
                simp only [H.IRes.ok.injEq] at hi
                obtain ⟨rfl, rfl⟩ := hi
                have hpos := hpos₀ n hn
                unfold H.State.range at hrange
                rw [if_neg (by omega)] at hrange
                simp only at hrange
                cases hbl : st.blocks[b₀]? with
                | none => rw [hbl] at hrange; cases hrange
                | some blk =>
                  rw [hbl] at hrange
                  simp only at hrange
                  split at hrange
                  · rename_i hlim
                    simp only [Option.some.injEq, H.Range.at.injEq] at hrange
                    obtain ⟨rfl, rfl⟩ := hrange
                    refine ⟨v₂, b₀, o₀, rfl, rfl, rfl, fun ho0 => ?_⟩
                    subst ho0
                    have hfst : n₂ = n := H.State.loadTy_size c.structs st b₀ sizeFuel T 0 v₂ n₂ n hload hn
                    subst hfst
                    exact ⟨n₂, blk, hn, hpos, hht, hbl, by omega, by omega, hw, hload⟩
                  · cases hrange
              · cases hi
            · cases hi
          · rename_i hrange
            exfalso
            have hpos := hpos₀ n hn
            unfold H.State.range at hrange
            rw [if_neg (by omega)] at hrange
            simp only at hrange
            cases hbl : st.blocks[b₀]? with
            | none => rw [hbl] at hrange; cases hrange
            | some blk =>
              rw [hbl] at hrange
              simp only at hrange
              split at hrange <;> cases hrange
          · cases hi
        · cases hi
  | alloca hs => simp [loadStmt] at hs
  | objAlloc hs => simp [loadStmt] at hs
  | objStoreEnum hs => simp [loadStmt] at hs
  | malloc hs => simp [loadStmt] at hs

/-- The output's block paired with a loadable input block is loadable, with a related value. -/
theorem objLoadable_of_loadable {structs : List (String × List Ty)} {inj : Inj} {st' st : H.State} {b' b : Nat}
    {T : Ty} {v : H.Val} (hs : StRel inj st' st) (hm : inj.map b' = some b) (h : Loadable structs st b T v) :
    ObjLoadable structs inj st' b' T v := by
  obtain ⟨n, blk, hn, hpos, hht, hblk, hsz, hlt, hw, hload⟩ := h
  obtain ⟨blk', blk₂, hb', hb₂, hbr⟩ := hs.blocks hm
  rw [hblk] at hb₂
  obtain rfl := Option.some.inj hb₂
  have hcells := hs.cellsAt_rel hm 0 n
  have hrel := hs.loadTy_rel structs hm sizeFuel 0 T
  rw [hload] at hrel
  generalize hr' : st'.loadTy structs b' sizeFuel 0 T = r' at hrel
  cases hrel with
  | some hr =>
    rename_i x
    obtain ⟨hv, hn'⟩ := hr
    obtain ⟨v', n'⟩ := x
    simp only at hv hn'
    subst hn'
    exact ⟨n', blk', v', hn, hpos, hht, hb', by rw [hbr.size]; exact hsz, hlt,
      by rw [forall₂_all_written hcells]; exact hw, hr', hv⟩

section tail

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

/-- The first statement of a run that ends in a block's end. -/
theorem exec_cons_gen {env env₂ : (HLang c I).Env} {st st₂ : (HLang c I).St} {s : HStmt} {rest : List HStmt}
    (h : ExecBodyO (HLang c I) C env (s :: rest) st (.cont env₂ st₂)) :
    (∃ (vs : List H.Val) (st₁ : H.State) (env₁ : HEnv), HStep c I env st s (.ok vs st₁) ∧
        H.bindVals c.structs env s.dsts vs = some env₁ ∧ ExecBodyO (HLang c I) C env₁ rest st₁ (.cont env₂ st₂)) ∨
    (∃ (g : String) (args : List Operand) (vs rs : List H.Val) (st₁ : H.State) (env₁ : HEnv),
        hSyn.call? s = some (g, args) ∧ args.mapM (H.evalOp env) = some vs ∧ C g vs st (.ret rs st₁) ∧
        H.bindVals c.structs env s.dsts rs = some env₁ ∧ ExecBodyO (HLang c I) C env₁ rest st₁ (.cont env₂ st₂)) := by
  generalize hbo : (BOut.cont env₂ st₂ : (HLang c I).BO) = bo at h
  cases h with
  | step hs hb hr => subst hbo; exact .inl ⟨_, _, _, hs, hb, hr⟩
  | halt hs => cases hbo
  | call hs ha hc hb hr => subst hbo; exact .inr ⟨_, _, _, _, _, _, hs, ha, hc, hb, hr⟩
  | callHalt hs ha hc => cases hbo

/-- A run of `ss₁ ++ ss₂` is a run of `ss₁` and then of `ss₂`. -/
theorem ExecBodyO.split_cont :
    ∀ (ss₁ ss₂ : List HStmt) {env env₂ : HEnv} {st st₂ : H.State},
      ExecBodyO (HLang c I) C env (ss₁ ++ ss₂) st (.cont env₂ st₂) →
      ∃ (env₁ : HEnv) (st₁ : H.State), ExecBodyO (HLang c I) C env ss₁ st (.cont env₁ st₁) ∧
        ExecBodyO (HLang c I) C env₁ ss₂ st₁ (.cont env₂ st₂)
  | [], ss₂, env, env₂, st, st₂, h => ⟨env, st, .nil, by simpa using h⟩
  | s :: ss₁, ss₂, env, env₂, st, st₂, h => by
    have h' : ExecBodyO (HLang c I) C env (s :: (ss₁ ++ ss₂)) st (.cont env₂ st₂) := h
    rcases exec_cons_gen h' with ⟨vs, st₁, env₁, hs, hb, hr⟩ | ⟨g, args, vs, rs, st₁, env₁, hs, ha, hc, hb, hr⟩
    · obtain ⟨e₁, s₁, h1, h2⟩ := ExecBodyO.split_cont ss₁ ss₂ hr
      exact ⟨e₁, s₁, .step hs hb h1, h2⟩
    · obtain ⟨e₁, s₁, h1, h2⟩ := ExecBodyO.split_cont ss₁ ss₂ hr
      exact ⟨e₁, s₁, .call hs ha hc hb h1, h2⟩

/-- The input's trailing loads: the state is as it was, the loads bind their results, and each reads from the
    block its root points to. -/
theorem exec_rloads :
    ∀ (lds : List (Nat × Ty × Nat)) {env env₂ : HEnv} {st st₂ : H.State},
      (∀ l ∈ lds, (∀ n, H.sizeOf c.structs sizeFuel l.2.1 = some n → 0 < n) ∧
        Ty.hType c.structs sizeFuel l.2.1 = true) → (lds.map (·.1)).Nodup →
      (∀ l ∈ lds, ∀ l' ∈ lds, l.1 ≠ l'.2.2) →
      ExecBodyO (HLang c I) C env (lds.map fun l => loadStmt l.1 l.2.1 l.2.2) st (.cont env₂ st₂) →
      st₂ = st ∧ (∀ x, x ∉ lds.map (·.1) → env₂[x]? = env[x]?) ∧
        ∀ l ∈ lds, ∃ (val : H.Val) (b₀ o₀ : Nat), env₂[l.1]? = some val ∧ env[l.2.2]? = some (.ptr b₀ o₀) ∧
          (o₀ = 0 → Loadable c.structs st b₀ l.2.1 val)
  | [], env, env₂, st, st₂, _, _, _, h => by
    have h3 := ConvTests.execBodyO_nil.mp (by simpa using h)
    injection h3 with e1 e2
    exact ⟨e2, fun _ _ => by rw [e1], fun l hl => by simp at hl⟩
  | l :: lds, env, env₂, st, st₂, hn0, hnd, hdis, h => by
    simp only [List.map_cons] at h
    rcases exec_cons_nocall (loadStmt_nocall l.1 l.2.1 l.2.2) h with
      ⟨vs, st₁, env₁, hst, hbind, hrest⟩ | ⟨x, hst, hbo⟩
    · obtain ⟨val, b₀, o₀, rfl, hroot, rfl, hL⟩ := load_inv (hn0 l (List.mem_cons_self ..)) hst
      obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbind
      simp only [loadStmt, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil] at hrest
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hst₂, henv, hld⟩ := exec_rloads lds (fun l' hl' => hn0 l' (List.mem_cons_of_mem _ hl')) hnd.2
        (fun l₁ h₁ l₂ h₂ => hdis l₁ (List.mem_cons_of_mem _ h₁) l₂ (List.mem_cons_of_mem _ h₂)) hrest
      refine ⟨hst₂, fun x hx => ?_, fun l' hl' => ?_⟩
      · simp only [List.map_cons, List.mem_cons, not_or] at hx
        rw [henv x hx.2, insert_get, if_neg (fun e => hx.1 e.symm)]
      · rcases List.mem_cons.mp hl' with rfl | hl'
        · refine ⟨val, b₀, o₀, ?_, hroot, hL⟩
          rw [henv _ hnd.1, insert_get, if_pos rfl]
        · obtain ⟨val', b', o', h1, h2, h3⟩ := hld l' hl'
          rw [insert_get, if_neg (hdis l (List.mem_cons_self ..) l' (List.mem_cons_of_mem _ hl'))] at h2
          exact ⟨val', b', o', h1, h2, h3⟩
    · cases hbo


/-- The loads a return's split reads off are the loads of return folds' roots. -/
theorem retSplit_loads (cx : Cx) :
    ∀ (l : List (RetMode × Operand)) (hs : List Nat) (stores loads : List HStmt) (ds : List Operand),
      cx.retSplit l hs = .ok (stores, loads, ds) → ∀ s ∈ loads, ∃ R ∈ cx.hints.rfolds, ∃ v, s = loadStmt v R.T R.r
  | [], hs, stores, loads, ds, h, s, hs' => by
    simp only [Cx.retSplit, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp at hs'
  | (.direct _, o) :: l, hs, stores, loads, ds, h, s, hs' => by
    simp only [Cx.retSplit] at h
    cases hrs : cx.retSplit l hs with
    | error e => rw [hrs] at h; cases h
    | ok r =>
      obtain ⟨st₀, ld₀, ds₀⟩ := r
      rw [hrs] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact retSplit_loads cx l hs st₀ ld₀ ds₀ hrs s hs'
  | (.out T, o) :: l, [], stores, loads, ds, h, s, hs' => by simp [Cx.retSplit] at h
  | (.out T, o) :: l, h₀ :: hs, stores, loads, ds, h, s, hs' => by
    simp only [Cx.retSplit] at h
    cases hrs : cx.retSplit l hs with
    | error e => rw [hrs] at h; cases h
    | ok r =>
      obtain ⟨st₀, ld₀, ds₀⟩ := r
      rw [hrs] at h
      cases hrf : cx.hints.rfolds.find? (·.h == h₀) with
      | none =>
        simp only [hrf, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact retSplit_loads cx l hs st₀ ld₀ ds₀ hrs s hs'
      | some R =>
        simp only [hrf] at h
        cases o with
        | imm n x => cases h
        | var v =>
          simp only at h
          split at h
          · rename_i hT
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            rcases List.mem_cons.mp hs' with rfl | hs'
            · have hTT : R.T = T := by simpa using hT
              exact ⟨R, List.mem_of_find?_eq_some hrf, v, by rw [hTT]; rfl⟩
            · exact retSplit_loads cx l hs st₀ ld₀ ds₀ hrs s hs'
          · cases h


theorem loads_triples {loads : List HStmt} {rfs : List RFold}
    (hsl : ∀ s ∈ loads, ∃ R ∈ rfs, ∃ v, s = loadStmt v R.T R.r) :
    ∃ lds : List (Nat × Ty × Nat), loads = lds.map (fun l => loadStmt l.1 l.2.1 l.2.2) ∧
      ∀ l ∈ lds, ∃ R ∈ rfs, l.2.1 = R.T ∧ l.2.2 = R.r := by
  induction loads with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons s loads ih =>
    obtain ⟨R, hR, v, rfl⟩ := hsl s (List.mem_cons_self ..)
    obtain ⟨lds, hl, hr⟩ := ih (fun s' hs' => hsl s' (List.mem_cons_of_mem _ hs'))
    refine ⟨(v, R.T, R.r) :: lds, by simp [hl], fun l hl' => ?_⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact ⟨R, hR, rfl, rfl⟩
    · exact hr l hl'

/-- The block body defines each value once. -/
theorem body_dsts_nodup {f : HFunc} (hP : hPre f = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) :
    (blk.body.flatMap (fun s => s.dsts.map (·.1))).Nodup := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have h : (f.decls.map (·.1)).Nodup := by
    unfold H.HFunc.decls
    rw [declTypes_keys]
    exact Steps.UniqueDefs.of_ssa (hPre_ssa hP)
  unfold H.HFunc.decls H.Parse.declTypes at h
  rw [List.map_append] at h
  have h2 := (List.nodup_append.mp h).2.1
  refine List.Nodup.sublist ?_ h2
  rw [List.map_flatMap]
  have hsub : List.Sublist (blk.body.flatMap (fun s => s.dsts.map (·.1))) ((f.blocks.flatMap fun b' =>
      (b'.phis.map fun p => (p.dst, p.ty)) ++ b'.body.flatMap (·.dsts)).map (·.1)) := by
    rw [List.map_flatMap]
    refine List.Sublist.trans ?_ (Steps.sublist_flatMap (g := fun b' : HBlock => (((b'.phis.map fun p => (p.dst, p.ty)) ++
      b'.body.flatMap (·.dsts)).map (·.1))) hmem)
    rw [List.map_append, List.map_flatMap]
    exact List.sublist_append_right _ _
  simpa [List.map_flatMap] using hsub

end tail

theorem flatMap_single_fst (lds : List (Nat × Ty × Nat)) : lds.flatMap (fun a => [a.1]) = lds.map (·.1) := by
  induction lds with
  | nil => rfl
  | cons x xs ih => simp [ih]

section tailfacts

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {sigMap : List (String × SigPlan)}
  {f f' : HFunc} {cx : Cx} {a : Nat} {zs us : List Nat}

/-- What the input's trailing loads say at the end of the block: each value they bound is what the root's block
    holds at its start, loadable, in the state at the end. -/
def TailFacts (c : H.Ctx) (env : HEnv) (st : H.State) (loads : List HStmt) : Prop :=
  ∀ (R : RFold) (v : Nat) (val : H.Val), loadStmt v R.T R.r ∈ loads → env[v]? = some val →
    ∃ b₀ o₀, env[R.r]? = some (.ptr b₀ o₀) ∧ (o₀ = 0 → Loadable c.structs st b₀ R.T val)

theorem tail_facts (F : FnFacts c.structs sigMap f f' cx a zs us) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) {loads : List HStmt}
    (hsl : ∀ s ∈ loads, ∃ R ∈ cx.hints.rfolds, ∃ v, s = loadStmt v R.T R.r)
    (hdrop : blk.body.drop (blk.body.length - loads.length) = loads)
    (hpos : ∀ R ∈ cx.hints.rfolds, (∀ n, H.sizeOf c.structs sizeFuel R.T = some n → 0 < n) ∧
      Ty.hType c.structs sizeFuel R.T = true)
    {env₁ env₂ : HEnv} {st st₂ : H.State}
    (hex : ExecBodyO (HLang c I) C env₁ blk.body st (.cont env₂ st₂)) :
    TailFacts c env₂ st₂ loads := by
  obtain ⟨lds, hlds, hlr⟩ := loads_triples hsl
  have hsplit : blk.body = blk.body.take (blk.body.length - loads.length) ++ loads := by
    have := List.take_append_drop (blk.body.length - loads.length) blk.body
    rw [hdrop] at this
    exact this.symm
  rw [hsplit] at hex
  obtain ⟨envm, stm, hpre, htail⟩ := ExecBodyO.split_cont _ _ hex
  rw [hlds] at htail
  have hn0 : ∀ l ∈ lds, (∀ n, H.sizeOf c.structs sizeFuel l.2.1 = some n → 0 < n) ∧
      Ty.hType c.structs sizeFuel l.2.1 = true := fun l hl => by
    obtain ⟨R, hR, h1, -⟩ := hlr l hl
    rw [h1]
    exact hpos R hR
  have hnd : (lds.map (·.1)).Nodup := by
    have h1 := body_dsts_nodup F.hP hb
    have h2 : List.Sublist ((blk.body.drop (blk.body.length - loads.length)).flatMap (fun s => s.dsts.map (·.1)))
        (blk.body.flatMap (fun s => s.dsts.map (·.1))) :=
      (List.drop_sublist _ _).flatMap _
    rw [hdrop, hlds] at h2
    have h3 := h2.nodup h1
    simpa [loadStmt, List.flatMap_map, flatMap_single_fst] using h3
  have hdis : ∀ l ∈ lds, ∀ l' ∈ lds, l.1 ≠ l'.2.2 := by
    intro l hl l' hl' he
    obtain ⟨R', hR', -, hr'⟩ := hlr l' hl'
    have hmem : loadStmt l.1 l.2.1 l.2.2 ∈ blk.body.drop (blk.body.length - loads.length) := by
      rw [hdrop, hlds]
      exact List.mem_map.mpr ⟨l, hl, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    rw [List.getElem?_drop] at hi
    obtain ⟨hbR, hkR⟩ := F.dst_eq_r hR' hb hi (d := (l.1, l.2.1)) (by simp [loadStmt])
      (by rw [← hr']; exact he)
    obtain ⟨blkR, hbR', haR⟩ := (F.rfolds R' hR').site
    have : blkR = blk := by
      rw [hbR] at hb
      rw [hbR'] at hb
      exact Option.some.inj hb
    subst this
    rw [← hkR] at haR
    rw [haR] at hi
    have := Option.some.inj hi
    simp [loadStmt, allocStmt] at this
  obtain ⟨hst, henv, hld⟩ := exec_rloads lds hn0 hnd hdis htail
  intro R v val hmem hval
  rw [hlds] at hmem
  obtain ⟨l, hl, hll⟩ := List.mem_map.mp hmem
  simp only [loadStmt, HStmt.mk.injEq, List.cons.injEq, Prod.mk.injEq, HInst.objLoad.injEq, Operand.var.injEq,
    and_true] at hll
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hll
  obtain ⟨val', b₀, o₀, hv', hroot, hL⟩ := hld l hl
  have hroot' : env₂[R.r]? = envm[R.r]? := henv R.r (fun hm => by
    obtain ⟨l₂, hl₂, he⟩ := List.mem_map.mp hm
    exact hdis l₂ hl₂ l hl (by rw [h4]; exact he))
  rw [h1] at hv'
  rw [hval] at hv'
  obtain rfl := Option.some.inj hv'
  refine ⟨b₀, o₀, by rw [hroot', ← h4]; exact hroot, fun ho => ?_⟩
  have := hL ho
  rw [h2, ← hst] at this
  exact this

end tailfacts

section outs

variable {c : H.Ctx}

/-- The folded hidden outputs' blocks are loadable, with the values the input returns. -/
theorem outsLoad_rf (cx : Cx) {env' env₂ : HEnv} {w : InjW} {st₁' st₂ : H.State} (hs : StRelW w st₁' st₂)
    (hRP : ∀ R ∈ cx.hints.rfolds, ∀ v, env₂[R.r]? = some v →
      ∃ bh br, v = .ptr br 0 ∧ env'[R.h]? = some (.ptr bh 0) ∧ w.inj.map bh = some br) :
    ∀ (l : List (RetMode × Operand)) (hs' : List Nat) (stores loads : List HStmt) (ds : List Operand)
      (outBs : List Nat) (vs : List H.Val),
      cx.retSplit l hs' = .ok (stores, loads, ds) →
      List.Forall₂ (fun mo val => H.evalOp env₂ mo.2 = some val) l vs →
      List.Forall₂ (fun h b => env'[h]? = some (H.Val.ptr b 0)) hs' outBs →
      TailFacts c env₂ st₂ loads →
      OutsLoad c.structs w.inj st₁' cx.isRf (l.map (·.1)) hs' outBs vs
  | [], hs', stores, loads, ds, outBs, vs, hsp, hv, hh, hT => by simp [OutsLoad]
  | (.direct T, o) :: l, hs', stores, loads, ds, outBs, vs, hsp, hv, hh, hT => by
    simp only [Cx.retSplit] at hsp
    cases hrs : cx.retSplit l hs' with
    | error e => rw [hrs] at hsp; cases hsp
    | ok r =>
      obtain ⟨st₀, ld₀, ds₀⟩ := r
      rw [hrs] at hsp
      simp only [Except.ok.injEq, Prod.mk.injEq] at hsp
      obtain ⟨-, rfl, -⟩ := hsp
      cases vs with
      | nil => cases hv
      | cons v vs₀ =>
        obtain ⟨hvv, hv₀⟩ := List.forall₂_cons.mp hv
        simpa [OutsLoad] using outsLoad_rf cx hs hRP l hs' st₀ ld₀ ds₀ outBs vs₀ hrs hv₀ hh hT
  | (.out T, o) :: l, hs', stores, loads, ds, outBs, vs, hsp, hv, hh, hT => by
    cases hs' with
    | nil => simp [Cx.retSplit] at hsp
    | cons h hs₀ =>
    simp only [Cx.retSplit] at hsp
    cases hrs : cx.retSplit l hs₀ with
    | error e => rw [hrs] at hsp; cases hsp
    | ok r =>
      obtain ⟨st₀, ld₀, ds₀⟩ := r
      rw [hrs] at hsp
      cases vs with
      | nil => cases hv
      | cons val vs₀ =>
      obtain ⟨hvv, hv₀⟩ := List.forall₂_cons.mp hv
      cases outBs with
      | nil => cases hh
      | cons b outBs₀ =>
      obtain ⟨hhb, hh₀⟩ := List.forall₂_cons.mp hh
      cases hrfs : cx.hints.rfolds.find? (·.h == h) with
      | none =>
        simp only [hrfs, Except.ok.injEq, Prod.mk.injEq] at hsp
        obtain ⟨-, rfl, -⟩ := hsp
        refine ⟨fun hrf => ?_, ?_⟩
        · simp [Cx.isRf, hrfs] at hrf
        · simpa [OutsLoad] using outsLoad_rf cx hs hRP l hs₀ st₀ ld₀ ds₀ outBs₀ vs₀ hrs hv₀ hh₀ hT
      | some R =>
        simp only [hrfs] at hsp
        cases o with
        | imm n x => cases hsp
        | var v₁ =>
          simp only at hsp
          split at hsp
          · rename_i hTT
            simp only [Except.ok.injEq, Prod.mk.injEq] at hsp
            obtain ⟨-, rfl, -⟩ := hsp
            have hTT' : R.T = T := by simpa using hTT
            refine ⟨fun _ => ?_, ?_⟩
            · have hR := List.mem_of_find?_eq_some hrfs
              have hRh : R.h = h := by simpa using List.find?_some hrfs
              have hmem : loadStmt v₁ R.T R.r ∈ loadStmt v₁ T R.r :: ld₀ := by
                rw [hTT']
                exact List.mem_cons_self ..
              obtain ⟨b₀, o₀, hroot, hL⟩ := hT R v₁ val hmem hvv
              obtain ⟨bh, br, hv', hq, hmap⟩ := hRP R hR _ hroot
              injection hv' with e1 e2
              subst e1
              rw [hRh] at hq
              have hbb : bh = b := ptr_inj (Option.some.inj (hq.symm.trans hhb))
              subst hbb
              have hL' := hL e2
              rw [hTT'] at hL'
              exact objLoadable_of_loadable hs.base hmap hL'
            · simpa [OutsLoad] using outsLoad_rf cx hs hRP l hs₀ st₀ ld₀ ds₀ outBs₀ vs₀ hrs hv₀ hh₀
                (fun R' v' val' hm => hT R' v' val' (List.mem_cons_of_mem _ hm))
          · cases hsp

theorem isRf_iff (cx : Cx) (h : Nat) : cx.isRf h = (cx.hints.rfolds.map (·.h)).contains h := by
  unfold Cx.isRf
  cases hh : (cx.hints.rfolds.map (·.h)).contains h with
  | true =>
    obtain ⟨R, hR, hRh⟩ := List.mem_map.mp (List.contains_iff_mem.mp hh)
    have := (List.find?_isSome (p := fun R : RFold => R.h == h)).mpr ⟨R, hR, by simpa using hRh⟩
    exact this
  | false =>
    cases hf : cx.hints.rfolds.find? (·.h == h) with
    | none => rfl
    | some R =>
      exfalso
      have hR := List.mem_of_find?_eq_some hf
      have hRh : R.h = h := by simpa using List.find?_some hf
      have : h ∈ cx.hints.rfolds.map (·.h) := List.mem_map.mpr ⟨R, hR, hRh⟩
      have h2 := List.contains_iff_mem.mpr this
      rw [hh] at h2
      cases h2

theorem forall₂_imp_mem2 {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {ys : List β}, List.Forall₂ R l ys → (∀ a ∈ l, ∀ b ∈ ys, R a b → S a b) → List.Forall₂ S l ys
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hm => .cons (hm _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) h)
      (forall₂_imp_mem2 hs fun a ha b hb hr => hm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hr)

theorem forall₂_zip_mem {α β : Type} {R : α → β → Prop} :
    ∀ {hs : List α} {bs : List β}, List.Forall₂ R hs bs → ∀ p ∈ hs.zip bs, R p.1 p.2
  | _, _, .nil, p, hp => by simp at hp
  | _, _, .cons h hs, p, hp => by
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h
    · exact forall₂_zip_mem hs p hp

theorem fresh_zip {pd : List Nat} {rf : Nat → Bool} {P : Nat → Ty → Prop} :
    ∀ {hs bs : List Nat} {Ts : List Ty}, List.Forall₂ (fun b T => b ∈ pd ∨ P b T) bs Ts →
      hs.length = bs.length → (∀ p ∈ hs.zip bs, rf p.1 = false → p.2 ∉ pd) →
      List.Forall₂ (fun (hb : Nat × Nat) T => rf hb.1 = false → P hb.2 T) (hs.zip bs) Ts
  | hs, _, _, .nil, _, _ => by cases hs <;> simp
  | hs, _, _, @List.Forall₂.cons _ _ _ b T bs Ts hbT hrest, hlen, hnp => by
    cases hs with
    | nil => simp at hlen
    | cons h hs₀ =>
      simp only [List.zip_cons_cons]
      refine .cons (fun hrf => ?_) (fresh_zip hrest (by simpa using hlen) fun p hp => hnp p (List.mem_cons_of_mem _ hp))
      rcases hbT with hp | hp
      · exact absurd hp (hnp (h, b) (List.mem_cons_self ..) hrf)
      · exact hp

/-- The hidden outputs a return fold does not name are fresh, unmapped and not frozen. -/
theorem ret_hid_facts {cx : Cx} {outBs : List Nat} {outTys : List Ty} {w : InjW} {st' : H.State} {env' : HEnv}
    (hid : HidInv c.structs (rfBlocks cx outBs) outBs outTys w st')
    (hhid : List.Forall₂ (fun h b => env'[h]? = some (H.Val.ptr b 0)) cx.hid outBs) (hnd : outBs.Nodup) :
    List.Forall₂ (fun (hb : Nat × Nat) T => cx.isRf hb.1 = false →
      ∃ blk, st'.blocks[hb.2]? = some blk ∧ FreshBlk c.structs T blk) (cx.hid.zip outBs) outTys ∧
    List.Forall₂ (fun h b => cx.isRf h = false → w.inj.map b = none ∧ w.priv b = none) cx.hid outBs := by
  have hnp : ∀ h ∈ cx.hid, ∀ b ∈ outBs, env'[h]? = some (H.Val.ptr b 0) → cx.isRf h = false →
      b ∉ rfBlocks cx outBs := by
    intro h hh b hb hq hrf hm
    have := (rfBlocksOf_iff (cx.hints.rfolds.map fun R' : RFold => R'.h) hhid hnd h hh b hq).mp hm
    rw [isRf_iff] at hrf
    rw [hrf] at this
    cases this
  refine ⟨?_, forall₂_imp_mem2 hhid fun h hh b hb hq hrf => hid.unm b hb (hnp h hh b hb hq hrf)⟩
  refine fresh_zip hid.fresh hhid.length_eq fun p hp hrf => ?_
  obtain ⟨hh, hb⟩ := List.of_mem_zip hp
  exact hnp p.1 hh p.2 hb (forall₂_zip_mem hhid p hp) hrf



theorem mapM_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM f = some vs → List.Forall₂ (fun a y => f a = some y) l vs
  | [], vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .nil
  | a :: l, vs, h => by
    simp only [List.mapM_cons] at h
    cases hf : f a with
    | none => simp [hf] at h
    | some y =>
      cases hl : l.mapM f with
      | none => simp [hf, hl] at h
      | some ys =>
        obtain rfl : y :: ys = vs := by simpa [hf, hl] using h
        exact .cons hf (mapM_forall₂ hl)

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ (i : Nat) (a : α), l₁[i]? = some a →
      ∃ b, l₂[i]? = some b ∧ R a b
  | _, _, .nil, i, a, h => by simp at h
  | _, _, .cons hr hs, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hr⟩
  | _, _, .cons hr hs, i + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨b, hb, hrb⟩ := forall₂_getElem? hs i a h
    exact ⟨b, by simpa using hb, hrb⟩

/-- Two hidden outputs with one block are one. -/
theorem hid_inj {env' : HEnv} {hs bs : List Nat} (hA : List.Forall₂ (fun h b => env'[h]? = some (H.Val.ptr b 0)) hs bs) :
    bs.Nodup → ∀ h ∈ hs, ∀ h' ∈ hs, ∀ b, env'[h]? = some (H.Val.ptr b 0) → env'[h']? = some (H.Val.ptr b 0) → h = h' := by
  induction hA with
  | nil => intro _ h hh; simp at hh
  | @cons h₀ b₀ hs₀ bs₀ hh₀ hrest ih =>
    intro hnd h hh h' hh' b hb hb'
    have hnd' := List.nodup_cons.mp hnd
    have key : ∀ x, x ∈ h₀ :: hs₀ → env'[x]? = some (H.Val.ptr b 0) → x = h₀ ∨ (x ∈ hs₀ ∧ b ∈ bs₀) := by
      intro x hx hxb
      by_cases hxh : x = h₀
      · exact Or.inl hxh
      · have hx' : x ∈ hs₀ := by
          rcases List.mem_cons.mp hx with h1 | h1
          · exact absurd h1 hxh
          · exact h1
        obtain ⟨b', hb'm, hb''⟩ := forall₂_exists_mem hrest x hx'
        have := ptr_inj (Option.some.inj (hxb.symm.trans hb''))
        subst this
        exact Or.inr ⟨hx', hb'm⟩
    rcases key h hh hb with h1 | ⟨h1, hbm⟩ <;> rcases key h' hh' hb' with h2 | ⟨h2, hbm'⟩
    · rw [h1, h2]
    · subst h1
      have := ptr_inj (Option.some.inj (hb.symm.trans hh₀))
      subst this
      exact absurd hbm' hnd'.1
    · subst h2
      have := ptr_inj (Option.some.inj (hb'.symm.trans hh₀))
      subst this
      exact absurd hbm hnd'.1
    · exact ih hnd'.2 h h1 h' h2 b hb hb'



end outs

end Fe.Sonatina.Stage3.Place.ObjByval
