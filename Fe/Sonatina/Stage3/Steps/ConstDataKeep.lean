import Fe.Sonatina.Stage3.Steps.ConstDataBind
import Fe.Sonatina.Cfg.Rename

/-!
# A statement the pass kept (`s3/constdata`, stage 3)

A statement the walk matched to the input's statement with its operands renamed (`keep`) steps in the output as the input's does, in
the input's context: `stepInst_ctx_eq` (the two contexts have the same struct types, and the symbols of the names it reads agree),
the operands' values through the renaming (`vEnv`), and the relation of the two runs (`hstep_relW`).
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

theorem stepInst_ctx_eq {c' c : H.Ctx} (hs : c'.structs = c.structs) (I : ExecutionEnv) (env : HEnv) (st : H.State)
    {i : H.HInst} (hi : i.isConst = false)
    (hsym : ∀ n, (i = .base (.symAddr n) ∨ i = .base (.symSize n)) → c'.symbol n = c.symbol n) :
    H.stepInst c' I env st i = H.stepInst c I env st i := by
  obtain ⟨sy', stc', gl'⟩ := c'
  obtain ⟨sy, stc, gl⟩ := c
  simp only at hs
  subst hs
  cases i with
  | base i =>
    cases i <;> first | rfl | skip
    case symAddr n =>
      have := hsym n (.inl rfl)
      simp only at this
      simp [H.stepInst, this]
    case symSize n =>
      have := hsym n (.inr rfl)
      simp only at this
      simp [H.stepInst, this]
  | constRef _ _ => simp [H.HInst.isConst] at hi
  | constProj _ _ _ => simp [H.HInst.isConst] at hi
  | constIndex _ _ _ => simp [H.HInst.isConst] at hi
  | constLoad _ _ => simp [H.HInst.isConst] at hi
  | _ => rfl


theorem hstep_ctx_eq {c' c : H.Ctx} (hs : c'.structs = c.structs) {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt}
    {r : SRes H.Val H.State H.Outcome} (hi : s.inst.isConst = false)
    (hsym : ∀ n, (s.inst = .base (.symAddr n) ∨ s.inst = .base (.symSize n)) → c'.symbol n = c.symbol n)
    (h : HStep c' I env st s r) : HStep c I env st s r := by
  cases h with
  | ok hi' => exact .ok ((stepInst_ctx_eq hs I env st hi hsym).symm.trans hi')
  | exit hi' => exact .exit ((stepInst_ctx_eq hs I env st hi hsym).symm.trans hi')
  | ub hi' => exact .ub ((stepInst_ctx_eq hs I env st hi hsym).symm.trans hi')
  | alloca hs' hn ha hf => exact .alloca hs' (by rw [← hs]; exact hn) ha hf
  | objAlloc hs' hn ha hf => exact .objAlloc hs' (by rw [← hs]; exact hn) ha hf
  | malloc hs' hv hsc hbud ha hf => exact .malloc hs' hv hsc hbud ha hf
  | exhausted hs' hv hsc hbud => exact .exhausted hs' hv hsc hbud

/-! ## The values of the renamed operands -/

/-- The environment that holds, for each variable among `ops`, the value of its renaming `g` in `e'`. -/
def vEnv (g : Operand → Operand) (e' : HEnv) (ops : List Operand) : HEnv :=
  ops.foldl (fun acc o => match o with
    | .var x => match H.evalOp e' (g o) with
      | some v => acc.insert x v
      | none => acc
    | .imm _ _ => acc) {}

theorem foldl_vEnv (g : Operand → Operand) (e' : HEnv) (x : Nat) :
    ∀ (ops : List Operand) (acc : HEnv), (ops.foldl (fun acc o => match o with
      | .var x => match H.evalOp e' (g o) with
        | some v => acc.insert x v
        | none => acc
      | .imm _ _ => acc) acc)[x]? =
      if Operand.var x ∈ ops then (match H.evalOp e' (g (.var x)) with | some v => some v | none => acc[x]?) else acc[x]?
  | [], acc => by simp
  | o :: rest, acc => by
    simp only [List.foldl_cons]
    cases o with
    | imm b n =>
      rw [foldl_vEnv g e' x rest acc]
      simp
    | var y =>
      cases hy : H.evalOp e' (g (.var y)) with
      | none =>
        simp only [hy]
        rw [foldl_vEnv g e' x rest acc]
        by_cases hxy : x = y
        · subst hxy; simp [hy]
        · simp [hxy, Ne.symm hxy]
      | some v =>
        simp only [hy]
        rw [foldl_vEnv g e' x rest (acc.insert y v)]
        by_cases hxy : x = y
        · subst hxy
          simp [hy, insert_get]
        · have : Operand.var x ≠ Operand.var y := fun h => hxy (Operand.var.inj h)
          simp [this, hxy, insert_get, Ne.symm hxy]

theorem vEnv_eval {g : Operand → Operand} (hg : ∀ b n, g (.imm b n) = .imm b n) (e' : HEnv) {ops : List Operand} {o : Operand}
    (ho : o ∈ ops) : H.evalOp (vEnv g e' ops) o = H.evalOp e' (g o) := by
  cases o with
  | imm b n => simp [hg, H.evalOp]
  | var x =>
    have h1 : H.evalOp (vEnv g e' ops) (.var x) = (vEnv g e' ops)[x]? := rfl
    rw [h1]
    show (List.foldl _ ∅ ops)[x]? = _
    rw [foldl_vEnv g e' x ops ∅, if_pos ho]
    cases H.evalOp e' (g (.var x)) <;> simp


/-! ## What the tables of the partial state and of the final one share -/

/-- The partial state `st` of the walk is a stage of the final state `S`: what it finds, `S` finds. -/
structure WalkOk (fx : Fx) (S st : St) : Prop where
  final : Final fx S
  dyn : FinalDyn fx S
  orgExt : ∀ k o, st.org.lookup k = some o → S.org.lookup k = some o
  subExt : ∀ k op, st.sub.lookup k = some op → S.sub.lookup k = some op
  aggExt : ∀ k a, st.agg.lookup k = some a → S.agg.lookup k = some a
  subNew : ∀ k op, S.sub.lookup k = some op → st.sub.lookup k = some op ∨ st.newKey k = true
  aggNew : ∀ k a, S.agg.lookup k = some a → st.agg.lookup k = some a ∨ st.newKey k = true
  linOwned : ∀ k, (st.lin.lookup k).isSome = true → k ∈ st.ids
  paramsOrg : ∀ p ∈ fx.refParams, (st.org.lookup p).isSome = true
  ownedExt : ∀ q ∈ st.owned, q ∈ S.owned
  fzFresh : ∀ q ∈ st.fz, fx.fresh q = false

theorem St.newKey_iff {st : St} {k : Nat} :
    st.newKey k = true ↔ st.org.lookup k = none ∧ st.sub.lookup k = none ∧ st.agg.lookup k = none := by
  simp [St.newKey, Option.isNone_iff_eq_none, and_assoc]

/-- A key the walk has taken into `sub` and not into `agg` is in no `agg` of a later state: only a rebuilt aggregate is in both. -/
theorem WalkOk.aggNone {fx : Fx} {S st : St} (h : WalkOk fx S st) {d : Nat} {op : Operand} (hs : st.sub.lookup d = some op)
    (ha : st.agg.lookup d = none) : S.agg.lookup d = none := by
  cases hS : S.agg.lookup d with
  | none => rfl
  | some a =>
    rcases h.aggNew d a hS with h1 | h1
    · rw [ha] at h1; cases h1
    · rw [St.newKey_iff] at h1; rw [hs] at h1; cases h1.2.1

theorem WalkOk.aggNone' {fx : Fx} {S st st' : St} (h : WalkOk fx S st') {d : Nat} {op : Operand} (hs : st'.sub.lookup d = some op)
    (hnk : st.newKey d = true) (hag : st'.agg = st.agg) : S.agg.lookup d = none :=
  h.aggNone hs (by rw [hag]; exact (St.newKey_iff.mp hnk).2.2)

/-- A key the walk has taken into `agg` and not into `sub` is in no `sub` of a later state. -/
theorem WalkOk.subNone {fx : Fx} {S st : St} (h : WalkOk fx S st) {d : Nat} {a : Ty × COrigin} (ha : st.agg.lookup d = some a)
    (hs : st.sub.lookup d = none) : S.sub.lookup d = none := by
  cases hS : S.sub.lookup d with
  | none => rfl
  | some op =>
    rcases h.subNew d op hS with h1 | h1
    · rw [hs] at h1; cases h1
    · rw [St.newKey_iff] at h1; rw [ha] at h1; cases h1.2.2

theorem WalkOk.idsExt {fx : Fx} {S st : St} (h : WalkOk fx S st) {x : Nat} (hx : x ∈ st.ids) : x ∈ S.ids := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map_of_mem (h.ownedExt q hq)

theorem WalkOk.linKeys {fx : Fx} {S st : St} (h : WalkOk fx S st) {k : Nat} (hk : (st.lin.lookup k).isSome = true) :
    k ∈ S.ids := h.idsExt (h.linOwned k hk)

/-- How a statement ends in the two runs, from the same point: the input halts with an excuse, or the two halt alike, or the input's
    step is `ok` and the output goes on, related, from what follows. -/
def StepOut (fx : Fx) (c' c : H.Ctx) (I : ExecutionEnv) (C' : CallRel (HLang c' I)) (S st : St) (e : HEnv) (σ : H.State)
    (s : HStmt) (ρ : InjW) (bo₁ : List HStmt) (o' : BOut H.Val H.State H.Outcome) : Prop :=
  (∃ x, (HLang c I).Excuse x ∧ HStep c I e σ s (.halt x)) ∨ (∃ x, HStep c I e σ s (.halt x) ∧ o' = .halt x) ∨
  ∃ (vals : List H.Val) (σ₁ : H.State) (e₁ e'₂ : HEnv) (ρ' : InjW) (σ'₂ : H.State),
    HStep c I e σ s (.ok vals σ₁) ∧ H.bindVals c.structs e s.dsts vals = some e₁ ∧ InjW.le ρ ρ' ∧
    Inv fx c' c S st ρ' e'₂ e₁ σ'₂ σ₁ ∧ ExecBodyO (HLang c' I) C' e'₂ bo₁ σ'₂ o'

theorem mapOps_ne_call {σ : Operand → Operand} {i : H.HInst} (h : ∀ g as, i ≠ .base (.call g as)) :
    ∀ g as, i.mapOps σ ≠ .base (.call g as) := by
  intro g as hc
  cases i with
  | base i =>
    cases i <;> simp [H.HInst.mapOps, Inst.mapOps] at hc
    case call g' as' => exact h g' as' rfl
  | _ => simp [H.HInst.mapOps] at hc


theorem vEnv_some {g : Operand → Operand} {e' : HEnv} {ops : List Operand} {k : Nat} {v' : H.Val}
    (h : (vEnv g e' ops)[k]? = some v') : Operand.var k ∈ ops ∧ H.evalOp e' (g (.var k)) = some v' := by
  have h1 : (vEnv g e' ops)[k]? = (List.foldl _ ∅ ops : HEnv)[k]? := rfl
  rw [h1, foldl_vEnv g e' k ops ∅] at h
  by_cases hm : Operand.var k ∈ ops
  · rw [if_pos hm] at h
    refine ⟨hm, ?_⟩
    cases hv : H.evalOp e' (g (.var k)) with
    | none => rw [hv] at h; simp at h
    | some w => rw [hv] at h; simpa using h
  · rw [if_neg hm] at h
    simp at h

section keep

variable {fx : Fx} {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {S st : St}

/-- A kept statement of the input, which the output has with its operands renamed. -/
theorem keep_sim {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {s : HStmt} {bo₁ : List HStmt}
    {o' : BOut H.Val H.State H.Outcome} (hinv : Inv fx c' c S st ρ e' e σ' σ) (hok : WalkOk fx S st)
    (hstruct : c'.structs = c.structs) (hnc : s.inst.isConst = false) (hna : ∀ g as, s.inst ≠ .base (.call g as))
    (hsym : ∀ n, (s.inst = .base (.symAddr n) ∨ s.inst = .base (.symSize n)) → c'.symbol n = c.symbol n)
    (hrefs : readsRef st s = none) (hops : ∀ o ∈ s.inst.ops, ∀ x, o = .var x → fx.fresh x = false)
    (hds : ∀ d ∈ s.dsts, fx.fresh d.1 = false ∧ ¬ S.erased d.1) (hfzds : ∀ q ∈ st.fz, q ∉ s.dsts.map (·.1))
    (h : ExecBodyO (HLang c' I) C' e' (s.mapOps st.subOp :: bo₁) σ' o') :
    StepOut fx c' c I C' S st e σ s ρ bo₁ o' := by
  have hna' := mapOps_ne_call (σ := st.subOp) hna
  have hg : ∀ b n, st.subOp (.imm b n) = .imm b n := fun _ _ => rfl
  have hev : ∀ o ∈ s.inst.ops, H.evalOp e' (st.subOp o) = H.evalOp (vEnv st.subOp e' s.inst.ops) o :=
    fun o ho => (vEnv_eval hg e' ho).symm
  have hrel : Fe.Sonatina.Cfg.EnvRel ρ.inj (vEnv st.subOp e' s.inst.ops) e := by
    intro k v' hk
    obtain ⟨hmem, hval⟩ := vEnv_some hk
    simp only [St.subOp] at hval
    cases hl : st.sub.lookup k with
    | some op =>
      rw [hl] at hval
      exact hinv.sub k op (hok.subExt k op hl) v' hval
    | none =>
      rw [hl] at hval
      have hk' : e'[k]? = some v' := hval
      have hnp : k ∉ fx.refParams := by
        intro hp
        have h1 := hok.paramsOrg k hp
        have h2 := List.findSome?_eq_none_iff.mp hrefs (.var k) hmem
        simp only [Bool.or_eq_true, ite_eq_right_iff] at h2
        have := h2 (Or.inl h1)
        cases this
      exact hinv.kept k v' hk' (hops _ hmem k rfl) hnp
  have hmap : ∀ o ∈ s.inst.ops, H.evalOp e' (st.subOp o) = H.evalOp (vEnv st.subOp e' s.inst.ops) o := hev
  rcases execBody_cons (c := c') (I := I) hna' h with ⟨vals', σ'₁, e'₁, hs', hb', hr'⟩ | ⟨x, hs', rfl⟩
  · have hs1 : HStep c' I (vEnv st.subOp e' s.inst.ops) σ' s (.ok vals' σ'₁) := hstep_mapOps hmap hs'
    have hs2 : HStep c I (vEnv st.subOp e' s.inst.ops) σ' s (.ok vals' σ'₁) := hstep_ctx_eq hstruct hnc hsym hs1
    obtain ⟨r, hr, hsres⟩ := hstep_relW (env := fun _ _ _ => True) hinv.rel hrel hs2
    cases r with
    | halt x => exact .inl ⟨x, hsres, hr⟩
    | ok vals σ₁ =>
      obtain ⟨ρ', hle, hv, hst⟩ := hsres
      obtain ⟨e₁, hb1, -⟩ := bindVals_relOn (structs := c'.structs) (P := fun _ => False) (ρ := ρ'.inj) (e' := e') (e := e)
        (fun _ _ _ h => h.elim) hv hb'
      rw [hstruct] at hb1
      exact .inr (.inr ⟨vals, σ₁, e₁, e'₁, ρ', σ'₁, hr, hb1, hle,
        hinv.bind_both hok.final (fun k hk => hok.linKeys hk) hstruct hle hst hv hb' hb1 hds hok.fzFresh
          (Fe.Sonatina.Cfg.HStep.ext hs') hfzds, hr'⟩)
  · have hs1 : HStep c' I (vEnv st.subOp e' s.inst.ops) σ' s (.halt x) := hstep_mapOps hmap hs'
    have hs2 : HStep c I (vEnv st.subOp e' s.inst.ops) σ' s (.halt x) := hstep_ctx_eq hstruct hnc hsym hs1
    obtain ⟨r, hr, hsres⟩ := hstep_relW (env := fun _ _ _ => True) hinv.rel hrel hs2
    cases r with
    | ok vals σ₁ => simp [Rel.sres] at hsres
    | halt y =>
      have : x = y := hsres
      subst this
      exact .inr (.inl ⟨x, hr, rfl⟩)

end keep

end Fe.Sonatina.Stage3.Place.ConstData
