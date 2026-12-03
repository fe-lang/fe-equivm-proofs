import Fe.Sonatina.Stage3.Steps.ObjByvalCall
import Fe.Sonatina.Cfg.InjWFrame2

/-!
# The windows of the other statements (`s3/s4b`)

A statement the pass keeps (`win_kept`), a call of a function it does not plan (`win_ucall`), and what
a block that holds a value reads as (`objLoadable_of_holds`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

theorem mapOps_ne_call' {g : Operand → Operand} {i : HInst}
    (h : ∀ n as, i ≠ .base (.call n as)) : ∀ n as, i.mapOps g ≠ .base (.call n as) := by
  intro n as hh
  cases i with
  | base i =>
    cases i <;> simp_all [HInst.mapOps, Inst.mapOps]
  | _ => simp [HInst.mapOps] at hh

/-- A statement the pass leaves, with its operands renamed: the output's run is the input's. -/
theorem win_kept {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c I)} {s : HStmt} (rid : Nat → Nat)
    (hnc : ∀ g as, s.inst ≠ .base (.call g as)) (hnv : ∀ ty o v, s.inst ≠ .objStoreV ty o v)
    {rest : List HStmt} {bo : (HLang c I).BO}
    {env' env : HEnv} {st' st : H.State} {w : InjW} (hs : StRelW w st' st)
    (hops : ∀ o ∈ s.inst.ops, ∃ v v', H.evalOp env o = some v ∧ H.evalOp env' (renOp rid o) = some v' ∧
      ValRel w.inj v' v)
    (hrun : ExecBodyO (HLang c I) C' env' (s.mapOps (renOp rid) :: rest) st' bo) :
    (∃ x, bo = .halt x ∧ HStep c I env st s (.halt x)) ∨
    ∃ (vs vs' : List H.Val) (st₁ st₁' : H.State) (env₁' : HEnv) (w₁ : InjW),
      HStep c I env st s (.ok vs st₁) ∧ InjW.le w w₁ ∧ w₁.priv = w.priv ∧ w₁.nL = w.nL ∧ w₁.nR = w.nR ∧
      List.Forall₂ (ValRel w₁.inj) vs' vs ∧ StRelW w₁ st₁' st₁ ∧
      (∀ b', b' < st'.blocks.size → w.inj.map b' = none →
        st₁'.blocks[b']? = st'.blocks[b']? ∧ w₁.inj.map b' = none) ∧
      (∀ b, b < st.blocks.size → (∀ x', w.inj.map x' ≠ some b) →
        st₁.blocks[b]? = st.blocks[b]? ∧ ∀ x', w₁.inj.map x' ≠ some b) ∧
      H.bindVals c.structs env' s.dsts vs' = some env₁' ∧ ExecBodyO (HLang c I) C' env₁' rest st₁' bo := by
  set keys := s.inst.ops.flatMap Operand.ids with hkeys
  have hE : EnvM keys rid w.inj env' env := by
    intro k hk v' hv'
    obtain ⟨o, ho, hko⟩ := List.mem_flatMap.mp hk
    obtain ⟨v, v₂, hv, hv₂, hrel⟩ := hops o ho
    cases o with
    | imm _ _ => simp [Operand.ids] at hko
    | var x =>
      simp only [Operand.ids, List.mem_singleton] at hko
      subst hko
      simp only [H.evalOp, renOp] at hv hv₂
      rw [hv₂] at hv'
      obtain rfl := Option.some.inj hv'
      exact ⟨v, hv, hrel⟩
  have hag : ∀ o ∈ s.inst.ops, H.evalOp env' (renOp rid o) = H.evalOp (pullEnv keys rid env') o := by
    intro o ho
    rw [evalOp_pull (fun x hx => List.mem_flatMap.mpr ⟨o, ho, hx⟩)]
  have heR : ∀ o ∈ s.inst.ops, ∀ a, H.evalOp env o = some a →
      ∃ a', H.evalOp (pullEnv keys rid env') o = some a' ∧ ValRel w.inj a' a := by
    intro o ho a ha
    obtain ⟨v, v₂, hv, hv₂, hrel⟩ := hops o ho
    rw [hv] at ha
    obtain rfl := Option.some.inj ha
    exact ⟨v₂, by rw [← hag o ho]; exact hv₂, hrel⟩
  rcases exec_cons_nocall (mapOps_ne_call' hnc) hrun with ⟨vs', st₁', env₁', hst', hbind', hrest⟩ | ⟨x, hst', rfl⟩
  · obtain ⟨r, hr, hfr⟩ := hstep_relW_frame2 hs hE.pull heR hnv (hstep_mapOps (fun o ho => hag o ho) hst')
    cases r with
    | halt x => exact hfr.elim
    | ok vs st₁ =>
      obtain ⟨w₁, hle, hpr, hnL, hnR, hv, hs₁, hfr₁, hfr₂⟩ := hfr
      exact Or.inr ⟨vs, vs', st₁, st₁', env₁', w₁, hr, hle, hpr, hnL, hnR, hv, hs₁, hfr₁, hfr₂, hbind', hrest⟩
  · obtain ⟨r, hr, hfr⟩ := hstep_relW_frame2 hs hE.pull heR hnv (hstep_mapOps (fun o ho => hag o ho) hst')
    cases r with
    | halt x₂ =>
      have : x = x₂ := hfr
      subst this
      exact Or.inl ⟨x, rfl, hr⟩
    | ok vs st₁ => exact hfr.elim


theorem mapM_rel_of_ops {env' env : HEnv} {inj : Inj} (rn : Operand → Operand) :
    ∀ (l : List Operand),
      (∀ o ∈ l, ∃ v v', H.evalOp env o = some v ∧ H.evalOp env' (rn o) = some v' ∧ ValRel inj v' v) →
      ∃ vs vs', l.mapM (H.evalOp env) = some vs ∧ (l.map rn).mapM (H.evalOp env') = some vs' ∧
        List.Forall₂ (ValRel inj) vs' vs
  | [], _ => ⟨[], [], rfl, rfl, .nil⟩
  | o :: l, h => by
    obtain ⟨v, v', hv, hv', hr⟩ := h o (List.mem_cons_self ..)
    obtain ⟨vs, vs', h1, h2, h3⟩ := mapM_rel_of_ops rn l (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    refine ⟨v :: vs, v' :: vs', ?_, ?_, .cons hr h3⟩
    · simp only [List.mapM_cons, hv, h1]; rfl
    · simp only [List.map_cons, List.mapM_cons, hv', h2]; rfl

/-- The input binds the values the output binds, related. -/
theorem bindVals_rel_in {structs : List (String × List Ty)} {inj : Inj} {env' env env₁' : HEnv}
    {ds : List (Nat × Ty)} {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel inj) vs' vs)
    (h : H.bindVals structs env' ds vs' = some env₁') :
    H.bindVals structs env ds vs = some ((ds.zip vs).foldl (fun e x => e.insert x.1.1 x.2) env) := by
  obtain ⟨hl, hf⟩ := bindVals_fitsEach h
  have hl' : vs.length = ds.length := by rw [← hv.length_eq, hl]
  refine bindVals_of_fitsEach hl' ?_
  rw [← ValsRel.fitsEach_eq structs (ValsRel.ofForall₂ hv)]
  exact hf

/-- A call of a function the pass leaves alone, with its operands renamed. -/
theorem win_ucall {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)}
    {sigMap : List (String × SigPlan)} (hC : CallLeConv (kOf sigMap c I) C' C)
    {s : HStmt} {g : String} {args : List Operand} (hs : s.inst = .base (.call g args))
    (hg : sigMap.lookup g = none) (rid : Nat → Nat) {rest : List HStmt} {bo : (HLang c I).BO}
    {env' env : HEnv} {st' st : H.State} {w : InjW} (hs₀ : StRelW w st' st) {S : List Nat}
    (hSb : ∀ b ∈ S, b < st'.blocks.size ∧ w.inj.map b = none ∧ w.priv b = none)
    (hops : ∀ o ∈ args, ∃ v v', H.evalOp env o = some v ∧ H.evalOp env' (renOp rid o) = some v' ∧
      ValRel w.inj v' v)
    (hrun : ExecBodyO (HLang c I) C' env' (s.mapOps (renOp rid) :: rest) st' bo) :
    (∃ (vs : List H.Val) (x : Outcome), (HLang c I).Excuse x ∧ args.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
    (∃ (vs : List H.Val) (x : Outcome), bo = .halt x ∧ args.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
    ∃ (vs rs rs' : List H.Val) (st₁ st₁' : H.State) (env₁' : HEnv) (w₁ : InjW),
      args.mapM (H.evalOp env) = some vs ∧ C g vs st (.ret rs st₁) ∧ InjW.le w w₁ ∧ w₁.priv = w.priv ∧
      StRelW w₁ st₁' st₁ ∧ (∀ b ∈ S, st₁'.blocks[b]? = st'.blocks[b]? ∧ w₁.inj.map b = none) ∧
      List.Forall₂ (ValRel w₁.inj) rs' rs ∧ H.bindVals c.structs env' s.dsts rs' = some env₁' ∧
      ExecBodyO (HLang c I) C' env₁' rest st₁' bo := by
  obtain ⟨vs, vs', hvs, hvs', hrel⟩ := mapM_rel_of_ops (env' := env') (env := env) (inj := w.inj) (renOp rid) args hops
  obtain ⟨d, i⟩ := s
  simp only at hs
  subst hs
  simp only [HStmt.mapOps, HInst.mapOps, Inst.mapOps] at hrun
  obtain ⟨vs'', hvs'', hres⟩ := ConvTests.execBodyO_call.mp hrun
  rw [hvs'] at hvs''
  obtain rfl := Option.some.inj hvs''
  have hpre : (kOf sigMap c I g).pre (w.freeze st' st S) ⟨vs', st', vs, st⟩ := by
    simp only [kOf, hg, Conv.id]
    exact ⟨hrel, (hs₀.freeze hSb).2.1⟩
  rcases hres with ⟨rs', st₁', env₁', hc', hbind, hrest⟩ | ⟨x, hc', rfl⟩
  · obtain ⟨o, hCo, hres'⟩ := injW_call_conv_before hC hs₀ hSb hpre hc'
    rcases hres' with ⟨x, rfl, hx⟩ | hconv
    · exact Or.inl ⟨vs, x, hx, hvs, hCo⟩
    · cases o with
      | halt x => exact hconv.elim
      | ret rs st₄ =>
        obtain ⟨ρ₁, hle₁, hrv, hle₂, hpr, hs₄, hf1, hf2, hfin⟩ := hconv
        simp only [kOf, hg, Conv.id] at hrv
        exact Or.inr (Or.inr ⟨vs, rs, rs', st₄, st₁', env₁', ρ₁.unfreeze w, hvs, hCo, hle₂, hpr, hs₄,
          fun b hb => hfin b hb, hrv, hbind, hrest⟩)
  · obtain ⟨o, hCo, hres'⟩ := injW_call_conv_before hC hs₀ hSb hpre hc'
    rcases hres' with ⟨x₁, rfl, hx⟩ | hconv
    · exact Or.inl ⟨vs, x₁, hx, hvs, hCo⟩
    · cases o with
      | ret rs st₄ => exact hconv.elim
      | halt x₂ =>
        have : x = x₂ := hconv
        subst this
        exact Or.inr (Or.inl ⟨vs, x, rfl, hvs, hCo⟩)


mutual
theorem Val.cells_written : ∀ v : H.Val, ∀ c ∈ v.cells, c.written = true
  | .int _ x, c, hc => by
    simp only [H.Val.cells, List.mem_map] at hc
    obtain ⟨b, -, rfl⟩ := hc
    rfl
  | .ptr b o, c, hc => by
    simp only [H.Val.cells, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    rfl
  | .agg fs, c, hc => by
    simp only [H.Val.cells] at hc
    exact Val.cellsAll_written fs c hc

theorem Val.cellsAll_written : ∀ fs : List H.Val, ∀ c ∈ H.Val.cellsAll fs, c.written = true
  | [], c, hc => by simp [H.Val.cellsAll] at hc
  | v :: vs, c, hc => by
    simp only [H.Val.cellsAll, List.mem_append] at hc
    rcases hc with hc | hc
    · exact Val.cells_written v c hc
    · exact Val.cellsAll_written vs c hc
end

theorem cellsAt_eq_of_getD {st : H.State} {b n : Nat} {blk : H.MemBlock} (hb : st.blocks[b]? = some blk)
    (cs : List MByte) (hl : cs.length = n)
    (hg : ∀ i, i < n → blk.bytes.getD i (.byte 0) = cs.getD i (.byte 0)) : st.cellsAt b 0 n = cs := by
  simp only [State.cellsAt, hb]
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    have := hg i (by simpa using h1)
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

/-- A block that holds a value can be loaded: it reads as the value. -/
theorem objLoadable_of_holds {structs : List (String × List Ty)} {inj : Inj} {st' : H.State} {b : Nat}
    {blk : H.MemBlock} {T : Ty} {a : H.Val} (hb : st'.blocks[b]? = some blk)
    (h : HoldsBlk structs inj T a blk) (hn0 : ∀ n, H.sizeOf structs sizeFuel T = some n → 0 < n) :
    ObjLoadable structs inj st' b T a := by
  obtain ⟨n, a', hn, hht, hsz, hbs, hk, hA, hfit, hv, hbytes⟩ := h
  have hlen := Val.fitsIn_cells_length structs sizeFuel T a' n hht hn hfit
  have hcell := cellsAt_eq_of_getD hb a'.cells hlen hbytes
  refine ⟨n, blk, a', hn, hn0 n hn, hht, hb, by omega, by have := hA.2; omega, ?_, ?_, hv⟩
  · rw [hcell]
    exact List.all_eq_true.mpr fun c hc => Val.cells_written a' c hc
  · exact State.loadTy_of_cells structs st' b sizeFuel T a' n 0 hht hn hfit hcell

end Fe.Sonatina.Stage3.Place.ObjByval
