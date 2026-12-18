import Fe.Sonatina.Stage3.Steps.SccpIntParamCheck
import Fe.Sonatina.Stage3.Steps.SccpAlias
import Fe.Sonatina.Cfg.Conv

/-!
# Soundness of `SccpIntParam`: interprocedural integer-parameter & phi class (`sccp_fold`)

Proves `SccpIntParam.secCheckWithIP_sound`, `secCheckWitness_sound`, `secCheckUpdate_sound`, and
`checkUpdate_sound` via `secRefinesH_of_conv`:

- Each function `g` has convention `convOf IP c I g`: equal arguments/states, and every parameter
  index `i` with `ipAt IP g i = true` holds `.int 256 _` (`IntArgs`).
- `intRefl_conv`: any function `f` with `intOkP` and `callsOkP` simulates itself under `convOf IP`
  (no `hPre` needed on unchanged callers!).
- `intAlias_conv`: `mapFunc L f` simulates `f` under `convOf IP` via `AliasGen.execBlocks_mapVW`
  (with `SccpAlias.obl_int` and `StoFwd.IntEnv C`) followed by `intRefl_conv`.
- `comp_funcSim_left`: any single-function `FuncSim (Rel.eqSub)` (`AdceH`, `GepFold`, `SccpAlias`)
  composes on the left with `FuncSimConv (convOf IP)`.
-/

namespace Fe.Sonatina.Stage3.Place.SccpIntParam

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AliasGen (AliasPointW DefLocatedW LocatedDefW same_stmtW mem_of_idx
  completes_of_idxW stmt_dsts_nodupW)
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_memW uniqueDefs_ofW)

/-! ## `IntArgs` and `IntEnv` preservation under `intOkP` -/

/-- Every argument at an index accepted by `ip` is a 256-bit integer (never a pointer). -/
def IntArgs (ip : Nat → Bool) (args : List H.Val) : Prop :=
  ∀ i, ip i = true → ∃ n, args[i]? = some (.int 256 n)

theorem intEnv_bind_params {structs : List (String × List Ty)} {ip : Nat → Bool} {C : Nat → Bool} :
    ∀ (k : Nat) (ds : List (Nat × Ty)) (args : List H.Val) (e e₁ : HEnv),
      (ds.zipIdx k).all (fun (p, i) => !C p.1 || (ip i && decide (p.2 = .int 256))) = true →
      (∀ j, ip (k + j) = true → ∃ n, args[j]? = some (.int 256 n)) →
      StoFwd.IntEnv C e →
      H.bindVals structs e ds args = some e₁ →
      StoFwd.IntEnv C e₁
  | _, [], [], e, e₁, _, _, hI, hbv => by
    simp [H.bindVals] at hbv; subst hbv; exact hI
  | _, [], _ :: _, _, _, _, _, _, hbv => by simp [H.bindVals] at hbv
  | _, _ :: _, [], _, _, _, _, _, hbv => by simp [H.bindVals] at hbv
  | k, (x, ty) :: ds, v :: args, e, e₁, hall, hargs, hI, hbv => by
    simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hall
    obtain ⟨hhead, htail⟩ := hall
    obtain ⟨hfit, hrest⟩ := MemLeg.bindVals_cons hbv
    have hI' : StoFwd.IntEnv C (e.insert x v) := by
      intro y hy w hw
      rw [insert_get] at hw
      by_cases hyx : y = x
      · subst hyx
        simp only [ite_true, Option.some.injEq] at hw
        subst hw
        rcases hhead with hcx | ⟨hipk, rfl⟩
        · rw [hcx] at hy; cases hy
        · obtain ⟨n, hn⟩ := hargs 0 (by rw [Nat.add_zero]; exact hipk)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
          subst hn
          exact StoFwd.fitsIn_int256 hfit rfl
      · simp only [Ne.symm hyx, ↓reduceIte] at hw
        exact hI y hy w hw
    exact intEnv_bind_params (k + 1) ds args (e.insert x v) e₁ htail
      (fun j hj => by
        obtain ⟨n, hn⟩ := hargs (j + 1) (by rwa [show k + (j + 1) = k + 1 + j by omega])
        exact ⟨n, by simpa using hn⟩)
      hI' hrest

theorem intEnv_initP {structs : List (String × List Ty)} {ip : Nat → Bool} {C : Nat → Bool} {f : HFunc}
    (hC : intOkP ip C f = true) {args : List H.Val} {e : HEnv} (ha : IntArgs ip args)
    (hbv : H.bindVals structs {} f.params args = some e) : StoFwd.IntEnv C e := by
  simp only [intOkP, Bool.and_eq_true] at hC
  exact intEnv_bind_params 0 f.params args {} e hC.1 (fun j hj => ha j (by simpa using hj))
    (fun _ _ _ h => by cases h) hbv

theorem intEnv_bind_phis {structs : List (String × List Ty)} {C : Nat → Bool} {p0 : Nat} {e0 : HEnv}
    (hI0 : StoFwd.IntEnv C e0) :
    ∀ (ps : List Phi) (vals : List H.Val) (e e₁ : HEnv),
      ps.all (fun φ => !C φ.dst || intPhiOk C φ) = true →
      ps.mapM (fun φ => (φ.incoming.find? (·.2 == p0)).bind fun (o, _) => H.evalOp e0 o) = some vals →
      StoFwd.IntEnv C e →
      H.bindVals structs e (ps.map fun φ => (φ.dst, φ.ty)) vals = some e₁ →
      StoFwd.IntEnv C e₁
  | [], [], e, e₁, _, _, hI, hbv => by
    simp [H.bindVals] at hbv; subst hbv; exact hI
  | [], _ :: _, _, _, _, hm, _, _ => by simp at hm
  | _ :: _, [], _, _, _, _, _, hbv => by simp [H.bindVals] at hbv
  | φ :: ps, v :: vals, e, e₁, hall, hm, hI, hbv => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
    obtain ⟨hφ, hrest_all⟩ := hall
    rw [List.mapM_cons] at hm
    cases hv : ((φ.incoming.find? (·.2 == p0)).bind fun (o, _) => H.evalOp e0 o) with
    | none => rw [hv] at hm; simp at hm
    | some v' =>
      rw [hv] at hm
      cases hms : ps.mapM (fun φ => (φ.incoming.find? (·.2 == p0)).bind fun (o, _) => H.evalOp e0 o) with
      | none => rw [hms] at hm; simp at hm
      | some vals' =>
        rw [hms] at hm
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
          List.cons.injEq] at hm
        obtain ⟨hvEq, hvalsEq⟩ := hm; subst hvEq; subst hvalsEq
        simp only [List.map_cons] at hbv
        obtain ⟨hfit, hrest_bv⟩ := MemLeg.bindVals_cons hbv
        have hI' : StoFwd.IntEnv C (e.insert φ.dst v') := by
          intro y hy w hw
          rw [insert_get] at hw
          by_cases hyx : y = φ.dst
          · subst hyx
            simp only [ite_true, Option.some.injEq] at hw
            subst hw
            rcases hφ with hcf | hphi
            · rw [hcf] at hy; cases hy
            · simp only [intPhiOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hphi
              obtain ⟨hty, hinc⟩ := hphi
              rw [hty] at hfit
              cases hf : φ.incoming.find? (·.2 == p0) with
              | none => rw [hf] at hv; simp at hv
              | some pr =>
                rw [hf] at hv
                have hmem := List.mem_of_find?_eq_some hf
                have hop : StoFwd.intOp C pr.1 = true := hinc pr hmem
                have hnp : v'.isPtr = false := StoFwd.intOp_spec hI0 hop hv
                exact StoFwd.fitsIn_int256 hfit hnp
          · simp only [Ne.symm hyx, ↓reduceIte] at hw
            exact hI y hy w hw
        exact intEnv_bind_phis hI0 ps vals' (e.insert φ.dst v') e₁ hrest_all hms hI' hrest_bv

theorem intEnv_enterP {structs : List (String × List Ty)} {ip : Nat → Bool} {C : Nat → Bool} {f : HFunc}
    (hC : intOkP ip C f = true) {blk : HBlock} (hb : blk ∈ f.blocks)
    {e e₁ : HEnv} {prev : Option Nat} (he : H.enter structs e prev blk = some e₁)
    (hI : StoFwd.IntEnv C e) : StoFwd.IntEnv C e₁ := by
  cases prev with
  | none =>
    cases hphis : blk.phis with
    | nil => simp [H.enter, hphis, H.bindVals] at he; subst he; exact hI
    | cons φ ps => simp [H.enter, hphis] at he
  | some p0 =>
    simp only [intOkP, Bool.and_eq_true, List.all_eq_true] at hC
    have hblk := (hC.2 blk hb).1
    obtain ⟨vals, hm, hbv⟩ := Fe.Sonatina.Cfg.RangeH.enter_vals he
    exact intEnv_bind_phis hI blk.phis vals e e₁ (List.all_eq_true.mpr hblk) hm hI hbv

theorem intOkP_stmt {ip : Nat → Bool} {C : Nat → Bool} {f : HFunc} (hC : intOkP ip C f = true)
    {blk : HBlock} (hb : blk ∈ f.blocks) {s : HStmt} (hs : s ∈ blk.body) :
    (∀ d ∈ s.dsts, C d.1 = false) ∨
      ((∃ x, s.dsts = [(x, .int 256)]) ∧ StoFwd.intInst C s.inst = true) := by
  simp only [intOkP, Bool.and_eq_true, List.all_eq_true] at hC
  have h := (hC.2 blk hb).2 s hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with hn | ⟨⟨hlen, htys⟩, hi⟩
  · exact .inl hn
  · refine .inr ⟨?_, hi⟩
    match hd : s.dsts, hlen with
    | [(x, ty)], _ =>
      have hty : ty = .int 256 := htys (x, ty) (by simp [hd])
      exact ⟨x, by rw [hty]⟩
    | [], hl => simp at hl
    | _ :: _ :: _, hl => simp at hl

theorem intEnv_stepP {c : H.Ctx} {I : ExecutionEnv} {ip : Nat → Bool} {C : Nat → Bool} {f : HFunc}
    (hC : intOkP ip C f = true) {blk : HBlock} (hb : blk ∈ f.blocks) {s : HStmt} (hs : s ∈ blk.body)
    {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hI : StoFwd.IntEnv C e)
    (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    StoFwd.IntEnv C e₁ := by
  rcases intOkP_stmt hC hb hs with hn | ⟨⟨x, hd⟩, hi⟩
  · exact StoFwd.intEnv_bind_out hn hbv hI
  have hvals : ∀ v ∈ vals, v.isPtr = false := by
    cases h with
    | ok hi' =>
      have hR := StoFwd.stepInst_int hI hi (c := c) (I := I) (st := st)
      rw [hi'] at hR
      exact hR
    | alloca hs' => rw [hs'] at hi; simp [StoFwd.intInst] at hi
    | objAlloc hs' => rw [hs'] at hi; simp [StoFwd.intInst] at hi
    | malloc hs' => rw [hs'] at hi; simp [StoFwd.intInst] at hi
  have hframe := (DefinedH.bindVals_get hbv).1
  rw [hd] at hbv hframe
  match vals, hbv, hvals with
  | [v], hbv, hvals =>
    obtain ⟨hfit, hrest⟩ := MemLeg.bindVals_cons hbv
    have he₁ : e₁ = e.insert x v := by simpa [H.bindVals] using hrest.symm
    intro y hy w hw
    by_cases hxy : y = x
    · subst hxy
      rw [he₁, insert_get] at hw
      simp only [ite_true, Option.some.injEq] at hw
      subst hw
      exact StoFwd.fitsIn_int256 hfit (hvals _ (List.mem_singleton_self _))
    · rw [hframe y (by simpa using hxy)] at hw
      exact hI y hy w hw
  | [], hbv, _ => simp [H.bindVals] at hbv
  | _ :: _ :: _, hbv, _ => simp [H.bindVals] at hbv

theorem intEnv_callP {structs : List (String × List Ty)} {ip : Nat → Bool} {C : Nat → Bool} {f : HFunc}
    (hC : intOkP ip C f = true) {blk : HBlock} (hb : blk ∈ f.blocks) {s : HStmt} (hs : s ∈ blk.body)
    {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    {e e₁ : HEnv} {vals : List H.Val} (hI : StoFwd.IntEnv C e)
    (hbv : H.bindVals structs e s.dsts vals = some e₁) : StoFwd.IntEnv C e₁ := by
  rcases intOkP_stmt hC hb hs with hn | ⟨-, hi⟩
  · exact StoFwd.intEnv_bind_out hn hbv hI
  · rw [hsi] at hi; simp [StoFwd.intInst] at hi

theorem intOp256_eval {C : Nat → Bool} {e : HEnv} (hI : StoFwd.IntEnv C e) {o : Operand}
    (ho : intOp256 C o = true) {v : H.Val} (hev : H.evalOp e o = some v) :
    ∃ n, v = .int 256 n := by
  cases o with
  | var x =>
    simp only [intOp256] at ho
    obtain ⟨n, hn, -⟩ := hI x ho v hev
    exact ⟨n, hn⟩
  | imm w n =>
    cases w with
    | zero => simp [intOp256] at ho
    | succ w' =>
      by_cases hw : w' + 1 = 256
      · rw [hw] at hev
        simp only [H.evalOp, Option.some.injEq] at hev
        exact ⟨n, hev.symm⟩
      · simp [intOp256] at ho

theorem intArgs_of_callsOkP {IP : IntParamTable} {C : Nat → Bool} {f : HFunc}
    (hCalls : callsOkP IP C f = true) {blk : HBlock} (hb : blk ∈ f.blocks) {s : HStmt} (hs : s ∈ blk.body)
    {callee : String} {as : List Operand} (hsi : s.inst = .base (.call callee as))
    {e : HEnv} (hI : StoFwd.IntEnv C e) {vs : List H.Val} (ha : as.mapM (H.evalOp e) = some vs) :
    IntArgs (ipAt IP callee) vs := by
  simp only [callsOkP, List.all_eq_true] at hCalls
  have hst := hCalls blk hb s hs
  rw [hsi] at hst
  dsimp only at hst
  intro i hi
  unfold ipAt at hi
  cases hlk : IP.lookup callee with
  | none => rw [hlk] at hi; cases hi
  | some bs =>
    rw [hlk] at hi hst
    dsimp only at hi hst
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hst
    cases hbi : bs[i]? with
    | none => rw [hbi] at hi; cases hi
    | some req =>
      rw [hbi] at hi
      simp only [Option.getD_some] at hi
      subst hi
      have hmem : (true, i) ∈ bs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hbi
      have h1 := hst (true, i) hmem
      simp only [Bool.true_eq_false, false_or, Option.any_eq_true] at h1
      obtain ⟨a, ha_get, ha_int⟩ := h1
      obtain ⟨v, hv_get, hev⟩ := AggAlias.mapM_getElem? _ ha ha_get
      obtain ⟨n, rfl⟩ := intOp256_eval hI ha_int hev
      exact ⟨n, hv_get⟩

/-! ## The calling convention `convOf IP` and combinators -/

/-- Calling convention for `IP`: equal arguments and states, with `IntArgs (ipAt IP g)` on calls,
    and equal return values. -/
def convOf (IP : IntParamTable) (c : H.Ctx) (I : ExecutionEnv) (g : String) :
    Conv (Rel2.eqH c c I) where
  pre _ call := call.args' = call.args ∧ call.st' = call.st ∧ IntArgs (ipAt IP g) call.args
  rv _ _ _ r := r.vals' = r.vals

theorem convOf_post_iff {IP : IntParamTable} {c : H.Ctx} {I : ExecutionEnv} {g : String}
    {call : Call (HLang c I) (HLang c I)} {o' o : (HLang c I).FO} :
    (convOf IP c I g).post () call o' o ↔ o' = o := by
  cases o' <;> cases o <;> simp [Conv.post, convOf, Rel2.eqH, and_comm]

theorem convOf_ref_of_eqSub {IP : IntParamTable} {c : H.Ctx} {I : ExecutionEnv} {g : String}
    {call : Call (HLang c I) (HLang c I)} {o' o : (HLang c I).FO}
    (h : (Rel.eqSub (HLang c I)).ref () o' o) : (convOf IP c I g).ref () call o' o := by
  rcases h with ⟨x, hx, he⟩ | hp
  · exact .inl ⟨x, hx, he⟩
  · refine .inr (convOf_post_iff.mpr ?_)
    cases o' <;> cases o <;> simp [Rel.fres, Rel.eqSub, Rel.eqWith] at hp
    · obtain ⟨hvs, hst⟩ := hp
      rw [hvs, hst]
    · rw [hp]

theorem callLe_eqSub_refl (c : H.Ctx) (I : ExecutionEnv) (C : CallRel (HLang c I)) :
    CallLe (Rel.eqSub (HLang c I)) C C := by
  intro ρ g vs' vs st' st o' hv hs hc
  obtain rfl := Rel.eqWith_vals hv
  obtain rfl : st' = st := hs
  exact ⟨o', hc, .inr (Rel.eqWith_fres_refl o')⟩

/-- Any single-function `FuncSim (Rel.eqSub)` composes on the left with `FuncSimConv (convOf IP)`. -/
theorem comp_funcSim_left {IP : IntParamTable} {c : H.Ctx} {I : ExecutionEnv} {g : String}
    {C : CallRel (HLang c I)} {f' f_mid f : HFunc}
    (h1 : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f_mid)
    (h2 : FuncSimConv (convOf IP c I) g C f_mid f) :
    FuncSimConv (convOf IP c I) g C f' f := by
  intro C' hC ρ call o' hpre hx'
  obtain ⟨hargs, hst, hint⟩ : call.args' = call.args ∧ call.st' = call.st ∧ IntArgs (ipAt IP g) call.args := hpre
  obtain ⟨o₁, ho₁, hr₁⟩ := h1 C' C' (callLe_eqSub_refl c I C') () call.args' call.args' call.st' call.st' o'
    (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => rfl⟩) rfl hx'
  obtain ⟨o, ho, hr₂⟩ := h2 C' hC () call o₁ ⟨hargs, hst, hint⟩ ho₁
  refine ⟨o, ho, ?_⟩
  rcases hr₂ with ⟨x, rfl, he⟩ | hp₂
  · exact .inl ⟨x, rfl, he⟩
  · have hEq2 : o₁ = o := convOf_post_iff.mp hp₂
    subst hEq2
    exact convOf_ref_of_eqSub hr₁

/-! ## Self-simulation under `convOf IP` (`intRefl_conv`) -/

theorem body_intRefl {IP : IntParamTable} {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {C : Nat → Bool}
    (hC : intOkP (ipAt IP f.name) C f = true) (hCalls : callsOkP IP C f = true)
    {C' C_call : CallRel (HLang c I)} (hCC : CallLeConv (convOf IP c I) C' C_call)
    {blk : HBlock} (hb : blk ∈ f.blocks) :
    ∀ {l : List HStmt} {e : HEnv} {st : H.State} {o' : BOut H.Val H.State H.Outcome},
      (∀ s ∈ l, s ∈ blk.body) → StoFwd.IntEnv C e →
      ExecBodyO (HLang c I) C' e l st o' →
      ∃ o, ExecBodyO (HLang c I) C_call e l st o ∧
        ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨
          (o' = o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ → StoFwd.IntEnv C e₂))
  | [], e, st, o', _, hI, h => by
    obtain rfl := S11a.execBody_nil h
    exact ⟨.cont e st, .nil, .inr ⟨rfl, fun _ _ h' => by cases h'; exact hI⟩⟩
  | s :: rest, e, st, o', hsub, hI, h => by
    have hsm : s ∈ blk.body := hsub s (List.mem_cons_self ..)
    have hsub' : ∀ s' ∈ rest, s' ∈ blk.body := fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs')
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
    · have hI₁ := intEnv_stepP hC hb hsm hI hs hbv
      obtain ⟨o, ho, hr⟩ := body_intRefl hC hCalls hCC hb hsub' hI₁ hrr
      exact ⟨o, .step hs hbv ho, hr⟩
    · exact ⟨.halt x, .halt hs, .inr ⟨rfl, fun _ _ h' => by cases h'⟩⟩
    · have hint := intArgs_of_callsOkP hCalls hb hsm hi hI ha
      obtain ⟨co, hco, hcr⟩ := hCC g () ⟨vs, st, vs, st⟩ (FOut.ret rs st₁) (by exact ⟨rfl, rfl, hint⟩) hc
      rcases hcr with ⟨x, rfl, he⟩ | hp
      · exact ⟨.halt x, .callHalt (hSyn_call.mpr hi) ha hco, .inl ⟨x, rfl, he⟩⟩
      · have hceq : (FOut.ret rs st₁ : (HLang c I).FO) = co := convOf_post_iff.mp hp
        subst hceq
        have hI₁ := intEnv_callP hC hb hsm hi hI hbv
        obtain ⟨o, ho, hr⟩ := body_intRefl hC hCalls hCC hb hsub' hI₁ hrr
        exact ⟨o, .call (hSyn_call.mpr hi) ha hco hbv ho, hr⟩
    · have hint := intArgs_of_callsOkP hCalls hb hsm hi hI ha
      obtain ⟨co, hco, hcr⟩ := hCC g () ⟨vs, st, vs, st⟩ (FOut.halt x) (by exact ⟨rfl, rfl, hint⟩) hc
      rcases hcr with ⟨x₀, rfl, he⟩ | hp
      · exact ⟨.halt x₀, .callHalt (hSyn_call.mpr hi) ha hco, .inl ⟨x₀, rfl, he⟩⟩
      · have hceq : (FOut.halt x : (HLang c I).FO) = co := convOf_post_iff.mp hp
        subst hceq
        exact ⟨.halt x, .callHalt (hSyn_call.mpr hi) ha hco, .inr ⟨rfl, fun _ _ h' => by cases h'⟩⟩

theorem execBlocks_intRefl {IP : IntParamTable} {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {C : Nat → Bool}
    (hC : intOkP (ipAt IP f.name) C f = true) (hCalls : callsOkP IP C f = true)
    {C' C_call : CallRel (HLang c I)} (hCC : CallLeConv (convOf IP c I) C' C_call)
    {s : (HLang c I).BState} {o' : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C' f s o') :
    StoFwd.IntEnv C s.1 →
      ∃ o, ExecBlocksO (HLang c I) C_call f s o ∧
        ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ o' = o) := by
  induction h with
  | @next s t o' h₁ hrest ih =>
    intro hI
    cases h₁ with
    | goto hb he hbody ht =>
      have hb' : f.block? _ = some _ := hb
      have hbm := List.mem_of_find?_eq_some hb'
      have hI₁ := intEnv_enterP hC hbm (by rw [← enter_eq c I] at he; exact he) hI
      obtain ⟨bo, hbo, hbr⟩ := body_intRefl hC hCalls hCC hbm (fun _ hm => hm) hI₁ hbody
      rcases hbr with ⟨x, rfl, hex⟩ | ⟨heq, hI₂⟩
      · exact ⟨.halt x, .done (.bodyHalt hb he hbo), .inl ⟨x, rfl, hex⟩⟩
      · subst heq
        obtain ⟨o, ho, hor⟩ := ih (hI₂ _ _ rfl)
        exact ⟨o, .next (.goto hb he hbo ht) ho, hor⟩
  | @done s o' h₁ =>
    intro hI
    cases h₁ with
    | ret hb he hbody ht =>
      have hb' : f.block? _ = some _ := hb
      have hbm := List.mem_of_find?_eq_some hb'
      have hI₁ := intEnv_enterP hC hbm (by rw [← enter_eq c I] at he; exact he) hI
      obtain ⟨bo, hbo, hbr⟩ := body_intRefl hC hCalls hCC hbm (fun _ hm => hm) hI₁ hbody
      rcases hbr with ⟨x, rfl, hex⟩ | ⟨heq, -⟩
      · exact ⟨.halt x, .done (.bodyHalt hb he hbo), .inl ⟨x, rfl, hex⟩⟩
      · subst heq; exact ⟨_, .done (.ret hb he hbo ht), .inr rfl⟩
    | halt hb he hbody ht =>
      have hb' : f.block? _ = some _ := hb
      have hbm := List.mem_of_find?_eq_some hb'
      have hI₁ := intEnv_enterP hC hbm (by rw [← enter_eq c I] at he; exact he) hI
      obtain ⟨bo, hbo, hbr⟩ := body_intRefl hC hCalls hCC hbm (fun _ hm => hm) hI₁ hbody
      rcases hbr with ⟨x₀, rfl, hex⟩ | ⟨heq, -⟩
      · exact ⟨.halt x₀, .done (.bodyHalt hb he hbo), .inl ⟨x₀, rfl, hex⟩⟩
      · subst heq; exact ⟨_, .done (.halt hb he hbo ht), .inr rfl⟩
    | bodyHalt hb he hbody =>
      have hb' : f.block? _ = some _ := hb
      have hbm := List.mem_of_find?_eq_some hb'
      have hI₁ := intEnv_enterP hC hbm (by rw [← enter_eq c I] at he; exact he) hI
      obtain ⟨bo, hbo, hbr⟩ := body_intRefl hC hCalls hCC hbm (fun _ hm => hm) hI₁ hbody
      rcases hbr with ⟨x₀, rfl, hex⟩ | ⟨heq, -⟩
      · exact ⟨.halt x₀, .done (.bodyHalt hb he hbo), .inl ⟨x₀, rfl, hex⟩⟩
      · subst heq; exact ⟨_, .done (.bodyHalt hb he hbo), .inr rfl⟩

/-- Any function `f` satisfying `intOkP` and `callsOkP` simulates itself under `convOf IP`. -/
theorem intRefl_conv {IP : IntParamTable} {c : H.Ctx} {I : ExecutionEnv}
    {C_call : CallRel (HLang c I)} {f : HFunc} {C : Nat → Bool}
    (hC : intOkP (ipAt IP f.name) C f = true) (hCalls : callsOkP IP C f = true) :
    FuncSimConv (convOf IP c I) f.name C_call f f := by
  intro C' hCC ρ call o' hpre ⟨e₀, env, he₀, hp, hr⟩
  obtain ⟨hargs, hst, hint⟩ : call.args' = call.args ∧ call.st' = call.st ∧ IntArgs (ipAt IP f.name) call.args := hpre
  rcases call with ⟨args', st', args, st⟩; dsimp only at hargs hst hint hp hr ⊢; subst hargs; subst hst
  have hI₀ := intEnv_initP hC hint hp
  obtain ⟨o, ho, hor⟩ := execBlocks_intRefl hC hCalls hCC hr hI₀
  refine ⟨o, ⟨e₀, env, he₀, hp, ho⟩, ?_⟩
  rcases hor with ⟨x, rfl, hex⟩ | rfl
  · exact .inl ⟨x, rfl, hex⟩
  · exact .inr (convOf_post_iff.mpr rfl)

/-! ## Alias simulation for `identityInt C` under `convOf IP` (`intAlias_conv`) -/

/-- Semantics of an `intEntryOk` entry: `v = bin op a b` at `(b, k)` with `identityInt C`. -/
def IntEntryW (f : HFunc) (Tr : Steps.DomTree) (C : Nat → Bool) (L : List (Nat × Operand))
    (v : Nat) (o : Operand) : Prop :=
  ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (ty : Ty) (op : BinOp) (a bOp : Operand),
    f.block? b = some blk ∧ blk.body[k]? = some s ∧
    s.dsts = [(v, ty)] ∧ s.inst = .base (.bin op a bOp) ∧
    SccpAlias.identityInt C op (aliasOp L a) (aliasOp L bOp) = some o ∧
    ∀ x, o = .var x → DomAt f.skel Tr b k x

theorem intEntryW_of_ok {f : HFunc} {Tr : Steps.DomTree} {C : Nat → Bool} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel Tr = true) {v : Nat} {o : Operand}
    (h : intEntryOk f (Steps.defsOf f.skel) Tr C L v o = true) : IntEntryW f Tr C L v o := by
  obtain ⟨blk, hbm, hk⟩ := List.any_eq_true.mp h
  obtain ⟨⟨s, k⟩, hsk, hm⟩ := List.any_eq_true.mp hk
  have hs : blk.body[k]? = some s := List.mem_zipIdx_iff_getElem?.mp hsk
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
  · simp at hm
  · cases i with
    | base bi =>
      cases bi with
      | bin op a bOp =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨rfl, hid⟩, hu⟩ := hm
        exact ⟨blk.id, k, blk, ⟨[(v', ty)], .base (.bin op a bOp)⟩, ty, op, a, bOp,
          hblock?_of_memW hP hbm, hs, rfl, rfl, hid, AggAlias.useOk_domW hP hu⟩
      | _ => simp at hm
    | _ => simp at hm
  · simp at hm

def WfIntW (f : HFunc) (Tr : Steps.DomTree) (C : Nat → Bool) (L : List (Nat × Operand)) : Prop :=
  ∀ v o, L.lookup v = some o → IntEntryW f Tr C L v o

theorem WfIntW.locatedDefW {f : HFunc} {Tr : Steps.DomTree} {C : Nat → Bool} {L : List (Nat × Operand)}
    (hW : WfIntW f Tr C L) : LocatedDefW f Tr L := fun v o hl => by
  obtain ⟨b, k, blk, s, ty, op, a, bOp, hb, hs, hds, -, -, hdo⟩ := hW v o hl
  exact ⟨b, k, blk, s, hb, hs, by simp [hds], fun _ => hdo⟩

/-- `BodyClientVW` carrying `StoFwd.IntEnv C e` (no `init` field needed!). -/
def intBodyClientVW {c : H.Ctx} {I : ExecutionEnv} {ip : Nat → Bool} {C : Nat → Bool} {f : HFunc}
    {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel Tr = true) (hC : intOkP ip C f = true) (hW : WfIntW f Tr C L) :
    AliasGen.BodyClientVW f Tr L c I (AliasGen.SimInv.eqSub c I) where
  P _ _ e _ := StoFwd.IntEnv C e
  stepOk hb _ hs _ _ hI hst hbv _ _ :=
    intEnv_stepP hC (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hI hst hbv
  stepCall hb _ hs _ _ hI hsi hbv _ _ _ :=
    intEnv_callP hC (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hsi hI hbv
  hidStep hb hr hs hα _ hI hst hbv :=
    completes_of_idxW hP hW.locatedDefW.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, ty, op, a, bOp, hb₀, hs₀, hds₀, hi₀, hid, -⟩ := hW v o hl
      obtain ⟨rfl, rfl, rfl, hsEq⟩ := same_stmtW hP hb₀ hs₀ (by simp [hds₀]) hb hs (mem_of_idx hj)
      rw [hsEq] at hst hj
      have hrec : SccpAlias.intIdR C L s₀ = some (v, o) := by
        simp [SccpAlias.intIdR, hds₀, hi₀, hid]
      exact SccpAlias.obl_int hI (AliasGen.stmt_agreeW hP (hW.locatedDefW.covered hP) hb hr (hsEq ▸ hs) hα)
        hst hrec j hj
  hidCall hb hr hs _ _ _ hsi hbv :=
    completes_of_idxW hP hW.locatedDefW.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, ty, op, a, bOp, hb₀, hs₀, hds₀, hi₀, -, -⟩ := hW v o hl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmtW hP hb₀ hs₀ (by simp [hds₀]) hb hs (mem_of_idx hj)
      rw [hi₀] at hsi; cases hsi

theorem oneBlock_intMap {c : H.Ctx} {I : ExecutionEnv} {ip : Nat → Bool} {C : Nat → Bool} {f : HFunc}
    {Tr : Steps.DomTree} {L : List (Nat × Operand)} {C' : CallRel (HLang c I)}
    (hP : hPreWith f.skel Tr = true) (hC : intOkP ip C f = true) (hW : WfIntW f Tr C L)
    {s : (HLang c I).BState} {n : Next (HLang c I)}
    (hinv : BlockInvW f Tr c.structs s.1 s.2.1 s.2.2.1 ∧ AliasGen.AliasBlkW f Tr L s.1 s.2.1 ∧ StoFwd.IntEnv C s.1)
    (h : OneBlock (HLang c I) C' (mapFunc L f) s n) :
    OneBlock (HLang c I) C' f s n ∧
      ∀ t, n = .next t →
        BlockInvW f Tr c.structs t.1 t.2.1 t.2.2.1 ∧ AliasGen.AliasBlkW f Tr L t.1 t.2.1 ∧ StoFwd.IntEnv C t.1 := by
  obtain ⟨env, prev, id, st⟩ := s
  obtain ⟨hbi, hab, hI⟩ := hinv
  have hCov := hW.locatedDefW.covered hP
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? (mapFunc L f) id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C' env₁ b'.body st o →
      ∃ b, f.block? id = some b ∧ b' = ImmFold.mapBlock L b ∧
        (HLang c I).enter env prev b = some env₁ ∧ ExecBodyO (HLang c I) C' env₁ b.body st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ →
          PointInvW f Tr c.structs id b.body.length e₂ ∧
          AliasPointW f Tr L id b.body.length e₂ ∧ StoFwd.IntEnv C e₂ := by
    intro b' env₁ o hb he hbody
    have hb'' : (f.blocks.map (ImmFold.mapBlock L)).find? (·.id == id) = some b' := hb
    have hfm : (f.blocks.map (ImmFold.mapBlock L)).find? (·.id == id) =
        (f.blocks.find? (·.id == id)).map (ImmFold.mapBlock L) := by
      induction f.blocks with
      | nil => rfl
      | cons x xs ih =>
        rw [List.map_cons, List.find?_cons, List.find?_cons]
        dsimp only [ImmFold.mapBlock]
        cases (x.id == id)
        · exact ih
        · rfl
    rw [hfm] at hb''
    obtain ⟨b, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb''
    have he₀ : H.enter c.structs env prev b = some env₁ :=
      (AliasGen.enter_mapW hP hCov hb₀ hbi hab).symm.trans (by rw [← enter_eq c I] at he; exact he)
    have hα₀ := AliasGen.alias_zeroW hP hW.locatedDefW.located hb₀ hbi hab he₀
    have hI₁ := intEnv_enterP hC (List.mem_of_find?_eq_some hb₀) he₀ hI
    have hpi₀ := point_zeroW (I := I) hP hbi hb₀ (by rw [← enter_eq c I]; exact he₀)
    obtain ⟨hbody₀, hend⟩ := AliasGen.body_mapVW hP hCov (intBodyClientVW hP hC hW) trivial hb₀ hbi.reach
      b.body (k := 0) (post := []) (by simp) hα₀ trivial hI₁ hbody
    refine ⟨b, hb₀, rfl, by rw [← enter_eq c I]; exact he₀, hbody₀, fun e₂ st₂ ho => ?_⟩
    obtain ⟨hα₂, -, hI₂⟩ := hend e₂ st₂ ho
    subst ho
    exact ⟨prefix_invW hP hb₀ (post := []) (List.append_nil _).symm hbody₀ hpi₀,
      by simpa using hα₂, hI₂⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hpi₂, hα₂, hI₂⟩ := hend _ _ rfl
    have hag := AliasGen.term_agreeW hP hCov hb₀ hbi.reach hα₂
    have ht₀ := ht
    change hTRes _ (H.stepTerm I _ _ (b.term.mapOps (ImmFold.aliasOp L))) = _ at ht₀
    rw [Fe.Sonatina.Cfg.stepTerm_mapOps I _ _ b.term hag] at ht₀
    have hst_g := (hTRes_goto ht₀).1
    refine ⟨.goto hb₀ he₀ hbody₀ ht₀, fun t ht' => by
      cases ht'
      exact ⟨blockInv_of_pointW hP hb₀ hbi.reach hpi₂ (stepTerm_goto hst_g),
        AliasGen.alias_edgeW hb₀ hα₂, hI₂⟩⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨-, hα₂, -⟩ := hend _ _ rfl
    have hag := AliasGen.term_agreeW hP hCov hb₀ hbi.reach hα₂
    have ht₀ := ht
    change hTRes _ (H.stepTerm I _ _ (b.term.mapOps (ImmFold.aliasOp L))) = _ at ht₀
    rw [Fe.Sonatina.Cfg.stepTerm_mapOps I _ _ b.term hag] at ht₀
    exact ⟨.ret hb₀ he₀ hbody₀ ht₀, fun _ ht' => by cases ht'⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨-, hα₂, -⟩ := hend _ _ rfl
    have hag := AliasGen.term_agreeW hP hCov hb₀ hbi.reach hα₂
    have ht₀ := ht
    change hTRes _ (H.stepTerm I _ _ (b.term.mapOps (ImmFold.aliasOp L))) = _ at ht₀
    rw [Fe.Sonatina.Cfg.stepTerm_mapOps I _ _ b.term hag] at ht₀
    exact ⟨.halt hb₀ he₀ hbody₀ ht₀, fun _ ht' => by cases ht'⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he₀ hbody₀, fun _ ht' => by cases ht'⟩

theorem execBlocks_intMap {c : H.Ctx} {I : ExecutionEnv} {ip : Nat → Bool} {C : Nat → Bool} {f : HFunc}
    {Tr : Steps.DomTree} {L : List (Nat × Operand)} {C' : CallRel (HLang c I)}
    (hP : hPreWith f.skel Tr = true) (hC : intOkP ip C f = true) (hW : WfIntW f Tr C L)
    {s : (HLang c I).BState} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C' (mapFunc L f) s o) :
    (BlockInvW f Tr c.structs s.1 s.2.1 s.2.2.1 ∧ AliasGen.AliasBlkW f Tr L s.1 s.2.1 ∧ StoFwd.IntEnv C s.1) →
      ExecBlocksO (HLang c I) C' f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hinv
    obtain ⟨h₁', hnext⟩ := oneBlock_intMap hP hC hW hinv h₁
    exact .next h₁' (ih (hnext _ rfl))
  | done h₁ =>
    intro hinv
    exact .done (oneBlock_intMap hP hC hW hinv h₁).1

/-- `mapFunc L f` simulates `f` under `convOf IP`: first `execBlocks_intMap` at `C'`, then `intRefl_conv`. -/
theorem intAlias_conv {IP : IntParamTable} {c : H.Ctx} {I : ExecutionEnv}
    {C_call : CallRel (HLang c I)} {f : HFunc} {Tr : Steps.DomTree} {C : Nat → Bool}
    {L : List (Nat × Operand)}
    (hP : hPreWith f.skel Tr = true)
    (hC : intOkP (ipAt IP f.name) C f = true)
    (hCalls : callsOkP IP C f = true)
    (hW : WfIntW f Tr C L) :
    FuncSimConv (convOf IP c I) f.name C_call (mapFunc L f) f := by
  intro C' hCC ρ call o' hpre ⟨e, env, he, hp, hr⟩
  have he' : (f.blocks.map (ImmFold.mapBlock L)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = ImmFold.mapBlock L b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  obtain ⟨hargs, hst, hint⟩ : call.args' = call.args ∧ call.st' = call.st ∧ IntArgs (ipAt IP f.name) call.args := hpre
  have hp' : H.bindVals c.structs {} f.params call.args = some env := by
    rw [← hargs]; exact hp
  have hI₀ := intEnv_initP hC hint hp'
  have hrun_f : ExecBlocksO (HLang c I) C' f (env, none, b.id, call.st') o' :=
    execBlocks_intMap hP hC hW hr ⟨entry_invW hP hb hp', (fun _ h => by cases h), hI₀⟩
  exact intRefl_conv hC hCalls C' hCC ρ call o' ⟨hargs, hst, hint⟩ ⟨b, env, hb, hp, hrun_f⟩

/-! ## Checker soundness -/

/-- Full non-witness check for one function pair `f → f'` under integer class `C`, inferring `L` and
    falling back to `GepFold` or `SccpAlias.checkFunc`. -/
def checkFuncInt (structs : List (String × List Ty)) (globals : List HGlobal)
    (C : Nat → Bool) (f f' : HFunc) : Bool :=
  let L := inferIntL f f' C
  if L.isEmpty then
    decide (f' = f) || GepFold.checkFunc structs f f' || SccpAlias.checkFunc structs globals f f'
  else
    let sk := f.skel
    let Tr := f.dom
    if !hPreWith sk Tr then false
    else
      let D := Steps.defsOf sk
      let dm := f.defMap
      let LM := Steps.NatMap.ofList L
      let f₁ := ImmFold.mapFuncM L f
      let f₂ := SccpAlias.dropLost f₁ f'
      L.all (fun (v, o) => intEntryOkM dm D Tr C LM v o) &&
      AdceH.checkFuncNoPre structs globals f₁ f₂ &&
      (decide (f' = f₂) || GepFold.checkFunc structs f₂ f' || SccpAlias.checkFunc structs globals f₂ f')

/-- Section-level check with an explicit `IP`. -/
def secCheckWithIP (IP : IntParamTable) (S' : HSection) (pre : List HFunc) : Bool :=
  entryOk IP S'.entry &&
  let S := S'.update pre
  (S.module.funcs.all (callsOkAny IP)) &&
  (pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' =>
      decide (f' = f) ||
      checkFuncInt S'.module.structs S'.module.globals (classOfP (ipAt IP f.name) f) f f')

/-- Section-level check inferring `IP`. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  secCheckWithIP (inferIP S' pre) S' pre

/-- Object-level check on both sections. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  let IP := inferIP S' pre
  if !entryOk IP S'.entry then some "intparam: entry has integer-param requirements"
  else
    let S := S'.update pre
    match S.module.funcs.find? fun f => !callsOkAny IP f with
    | some f => some s!"intparam: {f.name}: call site fails callsOkAny"
    | none =>
      pre.findSome? fun f => match S'.module.func? f.name with
        | none => some s!"intparam: {f.name}: missing from output"
        | some f' =>
          if decide (f' = f) || checkFuncInt S'.module.structs S'.module.globals (classOfP (ipAt IP f.name) f) f f' then none
          else some s!"intparam: {f.name}: checkFuncInt refused"

def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map ("init", ·)) <|> ((whySec h'.runtime runtime).map ("runtime", ·))

theorem checkTailWit_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {c : H.Ctx} {I : ExecutionEnv} {g f' : HFunc} {tw : TailWit}
    (hc : c.structs = structs) (hg : c.globals = globals)
    (h : checkTailWit structs globals g f' tw = true) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' g := by
  cases tw with
  | eq =>
    simp only [checkTailWit, decide_eq_true_eq] at h
    subst h; exact FuncSim.refl (fundH c I) f'
  | gepFold => exact GepFold.checkFunc_sound h c I hc
  | sccpW useInt L dom? =>
    cases dom? with
    | none => exact SccpAlias.checkWitness_sound h c I hc hg
    | some TD => exact SccpAlias.checkWitnessWithDom_sound h c I hc hg

theorem checkFuncIntWith_sound {IP : IntParamTable} {structs : List (String × List Ty)} {globals : List HGlobal}
    {c : H.Ctx} {I : ExecutionEnv} {C_call : CallRel (HLang c I)}
    {C : Nat → Bool} {Tr : Steps.DomTree} {f f' : HFunc} {L : List (Nat × Operand)} {tw : TailWit}
    (hc : c.structs = structs) (hg : c.globals = globals)
    (hC : intOkP (ipAt IP f.name) C f = true) (hCalls : callsOkP IP C f = true)
    (h : checkFuncIntWith structs globals C Tr f f' L tw = true) :
    FuncSimConv (convOf IP c I) f.name C_call f' f := by
  unfold checkFuncIntWith at h
  by_cases hL : L.isEmpty = true
  · simp only [hL, ↓reduceIte] at h
    exact comp_funcSim_left (checkTailWit_sound hc hg h) (intRefl_conv hC hCalls)
  · simp only [hL, Bool.false_eq_true, ↓reduceIte] at h
    split at h; · cases h
    rename_i hP0
    have hP : hPreWith f.skel Tr = true := by simpa using hP0
    simp only [Bool.and_eq_true, ImmFold.mapFuncM_eq] at h
    obtain ⟨⟨hE, hA⟩, hTail⟩ := h
    have hW : WfIntW f Tr C L := fun v o hl =>
      intEntryW_of_ok hP (intEntryOk_of_M (List.all_eq_true.mp hE (v, o) (Steps.mem_of_lookup hl)))
    have hP' := MapFuncPre.hPreWith_mapFunc hP (hW.locatedDefW.covered hP)
    have hLeft : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' (mapFunc L f) :=
      FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
        (E₃ := Rel.subEnv (HLang c I))
        (checkTailWit_sound hc hg hTail)
        (AdceH.checkFuncNoPre_sound hP' hA c I hc hg)
    exact comp_funcSim_left hLeft (intAlias_conv hP hC hCalls hW)

theorem checkFuncInt_sound {IP : IntParamTable} {structs : List (String × List Ty)} {globals : List HGlobal}
    {c : H.Ctx} {I : ExecutionEnv} {C_call : CallRel (HLang c I)}
    {C : Nat → Bool} {f f' : HFunc}
    (hc : c.structs = structs) (hg : c.globals = globals)
    (hC : intOkP (ipAt IP f.name) C f = true) (hCalls : callsOkP IP C f = true)
    (h : checkFuncInt structs globals C f f' = true) :
    FuncSimConv (convOf IP c I) f.name C_call f' f := by
  unfold checkFuncInt at h
  have tailSim : ∀ {g : HFunc},
      (decide (f' = g) || GepFold.checkFunc structs g f' || SccpAlias.checkFunc structs globals g f') = true →
      FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' g := by
    intro g ht
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
    rcases ht with (rfl | hG) | hS
    · exact FuncSim.refl (fundH c I) f'
    · exact GepFold.checkFunc_sound hG c I hc
    · exact SccpAlias.checkFunc_sound hS c I hc hg
  by_cases hL : (inferIntL f f' C).isEmpty = true
  · simp only [hL, ↓reduceIte] at h
    exact comp_funcSim_left (tailSim h) (intRefl_conv hC hCalls)
  · simp only [hL, Bool.false_eq_true, ↓reduceIte] at h
    split at h; · cases h
    rename_i hP0
    have hP : hPreWith f.skel f.dom = true := by simpa using hP0
    simp only [Bool.and_eq_true, ImmFold.mapFuncM_eq] at h
    obtain ⟨⟨hE, hA⟩, hTail⟩ := h
    have hW : WfIntW f f.dom C (inferIntL f f' C) := fun v o hl =>
      intEntryW_of_ok hP (intEntryOk_of_M (List.all_eq_true.mp hE (v, o) (Steps.mem_of_lookup hl)))
    have hP' := MapFuncPre.hPreWith_mapFunc hP (hW.locatedDefW.covered hP)
    have hLeft : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' (mapFunc (inferIntL f f' C) f) :=
      FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
        (E₃ := Rel.subEnv (HLang c I))
        (tailSim hTail)
        (AdceH.checkFuncNoPre_sound hP' hA c I hc hg)
    exact comp_funcSim_left hLeft (intAlias_conv hP hC hCalls hW)

theorem entryOk_intArgs {IP : IntParamTable} {entry : String} (h : entryOk IP entry = true) :
    IntArgs (ipAt IP entry) [] := by
  intro i hi
  unfold entryOk at h
  unfold ipAt at hi
  cases hlk : IP.lookup entry with
  | none => rw [hlk] at hi; cases hi
  | some bs =>
    rw [hlk] at h hi
    dsimp only at h hi
    cases hbi : bs[i]? with
    | none => rw [hbi] at hi; cases hi
    | some b =>
      rw [hbi] at hi
      simp only [Option.getD_some] at hi
      subst hi
      have h1 := List.all_eq_true.mp h true (List.mem_of_getElem? hbi)
      simp at h1

theorem callsOkP_mono {IP : IntParamTable} {C₁ C₂ : Nat → Bool} {f : HFunc}
    (hmono : ∀ x, C₁ x = true → C₂ x = true) (h : callsOkP IP C₁ f = true) : callsOkP IP C₂ f = true := by
  simp only [callsOkP, List.all_eq_true] at h ⊢
  intro b hb s hs
  have hst := h b hb s hs
  cases hi : s.inst with
  | base bi =>
    cases bi with
    | call callee args =>
      rw [hi] at hst
      dsimp only at hst ⊢
      cases hlk : IP.lookup callee with
      | none => simp
      | some bs =>
        rw [hlk] at hst
        dsimp only at hst ⊢
        rw [List.all_eq_true] at hst ⊢
        intro p hp
        have hp' := hst p hp
        simp only [Bool.or_eq_true, Bool.not_eq_true', Option.any_eq_true] at hp' ⊢
        rcases hp' with h1 | ⟨a, ha, hop⟩
        · exact .inl h1
        · refine .inr ⟨a, ha, ?_⟩
          cases a with
          | var x => exact hmono x hop
          | imm w n => by_cases hw : w = 256 <;> simp [intOp256, hw] at hop ⊢
    | _ => simp
  | _ => simp

theorem callsOkP_classOfP {IP : IntParamTable} {f : HFunc} (h : callsOkAny IP f = true) :
    callsOkP IP (classOfP (ipAt IP f.name) f) f = true := by
  unfold callsOkAny at h
  rcases Bool.or_eq_true_iff.mp h with h0 | h1
  · exact callsOkP_mono (fun _ hx => by cases hx) h0
  · exact h1

theorem secCheckWithIP_sound {IP : IntParamTable} {S' : HSection} {pre : List HFunc}
    (h : secCheckWithIP IP S' pre = true) : H.SecRefines (S'.update pre) S' := by
  unfold secCheckWithIP at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hEnt, hCalls, hPre⟩ := h
  rw [List.all_eq_true] at hCalls hPre
  refine secRefinesH_of_conv (S := S'.update pre) (S' := S') (c' := S'.ctx) (c := (S'.update pre).ctx) rfl rfl
    (R := fun I => Rel2.eqH S'.ctx (S'.update pre).ctx I)
    (fun I => convOf IP S'.ctx I) (fun _ _ => ())
    (fun I w => ⟨rfl, rfl, entryOk_intArgs hEnt⟩)
    (fun I out out₀ hh => by have : out = out₀ := hh; subst this; exact H.OutRefines.refl _)
    rfl fun g f' hg => .inr ?_
  have hname : f'.name = g := by simpa using List.find?_some hg
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    simp only [hf, Option.getD_none] at hup
    refine ⟨f', hup, fun I => ?_⟩
    have hmem : f' ∈ (S'.update pre).module.funcs := List.mem_of_find?_eq_some hup
    have hcf := callsOkP_classOfP (hCalls f' hmem)
    rw [← hname]
    exact intRefl_conv (intOkP_classOfP _ f') hcf
  | some f =>
    simp only [hf, Option.getD_some] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmemS : f ∈ (S'.update pre).module.funcs := List.mem_of_find?_eq_some hup
    have hmemP : f ∈ pre := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hcf := callsOkP_classOfP (hCalls f hmemS)
    have hok := hPre f hmemP
    simp only [hfn, hg, Bool.or_eq_true, decide_eq_true_eq] at hok
    rw [← hfn]
    rcases hok with hfeq | hci
    · rw [hfeq]; exact intRefl_conv (intOkP_classOfP _ f) hcf
    · rw [← hfn] at hci
      exact checkFuncInt_sound rfl rfl (intOkP_classOfP _ f) hcf hci

theorem secCheckWitness_sound {IP : IntParamTable} {wits : List FuncWit} {S' : HSection} {pre : List HFunc}
    (h : secCheckWitness IP wits S' pre = true) : H.SecRefines (S'.update pre) S' := by
  unfold secCheckWitness at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hEnt, hCalls, hPre⟩ := h
  rw [List.all_eq_true] at hCalls hPre
  refine secRefinesH_of_conv (S := S'.update pre) (S' := S') (c' := S'.ctx) (c := (S'.update pre).ctx) rfl rfl
    (R := fun I => Rel2.eqH S'.ctx (S'.update pre).ctx I)
    (fun I => convOf IP S'.ctx I) (fun _ _ => ())
    (fun I w => ⟨rfl, rfl, entryOk_intArgs hEnt⟩)
    (fun I out out₀ hh => by have : out = out₀ := hh; subst this; exact H.OutRefines.refl _)
    rfl fun g f' hg => .inr ?_
  have hname : f'.name = g := by simpa using List.find?_some hg
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    simp only [hf, Option.getD_none] at hup
    refine ⟨f', hup, fun I => ?_⟩
    have hmem : f' ∈ (S'.update pre).module.funcs := List.mem_of_find?_eq_some hup
    have hcf := callsOkP_classOfP (hCalls f' hmem)
    rw [← hname]
    exact intRefl_conv (intOkP_classOfP _ f') hcf
  | some f =>
    simp only [hf, Option.getD_some] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmemS : f ∈ (S'.update pre).module.funcs := List.mem_of_find?_eq_some hup
    have hmemP : f ∈ pre := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hcf := callsOkP_classOfP (hCalls f hmemS)
    have hok := hPre f hmemP
    simp only [hfn, hg, Bool.or_eq_true, decide_eq_true_eq] at hok
    rw [← hfn]
    rcases hok with hfeq | hci
    · rw [hfeq]; exact intRefl_conv (intOkP_classOfP _ f) hcf
    · rw [← hfn] at hci
      cases hw : wits.find? (·.name == f.name) with
      | none => rw [hw] at hci; cases hci
      | some w =>
        rw [hw] at hci
        exact checkFuncIntWith_sound rfl rfl (intOkP_classOfP _ f) hcf hci

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' :=
  secCheckWithIP_sound h

theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

end Fe.Sonatina.Stage3.Place.SccpIntParam
