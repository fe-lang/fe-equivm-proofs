import Fe.Sonatina.Stage3.Steps.EvmLegCall

/-!
# EVM legalization, core tier: statements in place (`s3/s7a`)
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem plainGen_cases {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    (h : plainGen structs D s = true) :
    (∀ d ∈ s.dsts, plainTy structs d.2) ∧ embOk s.inst = true ∧
      (tblFree s.inst = true ∨ stabLoad structs s.inst = true) ∧
      ∀ o ∈ s.inst.ops, plainOp structs D o = true := by
  unfold plainGen at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  refine ⟨fun d hd => plainTy_of_B (h.1.2 d hd), ?_, h.1.1.1, h.1.1.2⟩
  have h2 := h.2
  unfold embOk
  split
  · next ty => simpa [*] using h2
  · next ty => simpa [*] using h2
  · next ty => simpa [*] using h2
  · rfl

/-- `evm_mstore8` reads its value by its word: the output's widened value stores the same byte. -/
theorem stepInst_evm_mstore8_norm (c' c : H.Ctx) (I : ExecutionEnv) (e' e : HEnv) (st : H.State)
    (a' x' a x : Operand) (ha : evalOp e' a' = evalOp e a)
    (hx : evalOp e' x' = (evalOp e x).map norm) :
    H.stepInst c' I e' st (.base (.evm .mstore8 [a', x'])) =
      H.stepInst c I e st (.base (.evm .mstore8 [a, x])) := by
  simp only [H.stepInst, List.mapM_cons, List.mapM_nil, ha, hx]
  cases hva : evalOp e a <;> cases hvx : evalOp e x <;>
    simp [norm_isScalar, H.evmH, norm_stWord, EvmOp.memFree, EvmOp.arity]

theorem narrowStore_cases {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    (h : narrowStore structs D s = true) :
    (∃ a x n, s.inst = .base (.mstore a x (.int n)) ∧ narrow n = true ∧
      plainOp structs D a = true ∧ valOp D x = true ∧ opBits D x = some n ∧ s.dsts = []) ∨
    (∃ a x n, s.inst = .base (.evm .mstore8 [a, x]) ∧ narrow n = true ∧
      plainOp structs D a = true ∧ valOp D x = true ∧ opBits D x = some n ∧ s.dsts = []) := by
  unfold narrowStore at h
  split at h
  · next a x ty hi =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨hn, hpa⟩, hvx⟩, hb⟩, hd⟩ := h
    cases ty with
    | int n =>
      exact .inl ⟨a, x, n, hi, by simpa [narrowTy] using hn, hpa, hvx, by simpa [Ty.bits] using hb, hd⟩
    | _ => simp [narrowTy] at hn
  · next a x hi =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨⟨hpa, hvx⟩, hn⟩, hd⟩ := h
    cases hk : opBits D x with
    | none => simp [hk] at hn
    | some k => exact .inr ⟨a, x, k, hi, by simpa [hk] using hn, hpa, hvx, hk, hd⟩
  · simp at h

/-- The cases of an in-place statement: a `gep`, a store of an aggregate variable, a load of a
    stable aggregate, a store of a narrow integer, or a statement that reads nothing of the
    table and whose operands the output has as the input's. -/
theorem plainShape_cases {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    (h : plainShape structs D s = true) (hnc : ∀ g as, s.inst ≠ .base (.call g as)) :
    (∀ d ∈ s.dsts, plainTy structs d.2) ∧
    ((∃ ty b idxs, s.inst = .gep ty b idxs ∧ plainOp structs D b = true ∧
        ∀ o ∈ idxs, valOp D o = true) ∨
     (∃ a y ty, s.inst = .base (.mstore a (.var y) ty) ∧ Ty.value ty = false ∧
        plainOp structs D a = true ∧ D.lookup y = some ty ∧ Ty.hType structs sizeFuel ty = true) ∨
     (∃ a ty, s.inst = .base (.mload a ty) ∧ Ty.value ty = false ∧
        stableTy structs sizeFuel ty = true ∧ plainOp structs D a = true) ∨
     ((∃ a x n, s.inst = .base (.mstore a x (.int n)) ∧ narrow n = true ∧
        plainOp structs D a = true ∧ valOp D x = true ∧ opBits D x = some n ∧ s.dsts = []) ∨
      (∃ a x n, s.inst = .base (.evm .mstore8 [a, x]) ∧ narrow n = true ∧
        plainOp structs D a = true ∧ valOp D x = true ∧ opBits D x = some n ∧ s.dsts = [])) ∨
     ((∀ ty b idxs, s.inst ≠ .gep ty b idxs) ∧ tblFree s.inst = true ∧ embOk s.inst = true ∧
        ∀ o ∈ s.inst.ops, plainOp structs D o = true)) := by
  -- the statements `plainGen` or `narrowStore` accepts
  have gen : (plainGen structs D s || narrowStore structs D s) = true →
      (∀ d ∈ s.dsts, plainTy structs d.2) ∧
      ((∃ a ty, s.inst = .base (.mload a ty) ∧ Ty.value ty = false ∧
          stableTy structs sizeFuel ty = true ∧ plainOp structs D a = true) ∨
       ((∃ a x n, s.inst = .base (.mstore a x (.int n)) ∧ narrow n = true ∧
          plainOp structs D a = true ∧ valOp D x = true ∧ opBits D x = some n ∧ s.dsts = []) ∨
        (∃ a x n, s.inst = .base (.evm .mstore8 [a, x]) ∧ narrow n = true ∧
          plainOp structs D a = true ∧ valOp D x = true ∧ opBits D x = some n ∧ s.dsts = [])) ∨
       (tblFree s.inst = true ∧ embOk s.inst = true ∧
          ∀ o ∈ s.inst.ops, plainOp structs D o = true)) := by
    intro hg
    rcases Bool.or_eq_true_iff.mp hg with hg | hg
    · obtain ⟨hd, he, hc, hops⟩ := plainGen_cases hg
      refine ⟨hd, ?_⟩
      rcases hc with hc | hc
      · exact .inr (.inr ⟨hc, he, hops⟩)
      · cases hi : s.inst with
        | base j =>
          cases j with
          | mload a ty =>
            simp only [stabLoad, hi, Bool.and_eq_true, Bool.not_eq_true'] at hc
            exact .inl ⟨a, ty, rfl, hc.1, hc.2, hops a (by simp [hi, HInst.ops, Inst.args])⟩
          | _ => simp [stabLoad, hi] at hc
        | _ => simp [stabLoad, hi] at hc
    · rcases narrowStore_cases hg with ⟨a, x, n, hi, hn, hpa, hvx, hb, hd⟩ |
        ⟨a, x, n, hi, hn, hpa, hvx, hb, hd⟩
      · exact ⟨fun d hd' => by simp [hd] at hd', .inr (.inl (.inl ⟨a, x, n, hi, hn, hpa, hvx, hb, hd⟩))⟩
      · exact ⟨fun d hd' => by simp [hd] at hd', .inr (.inl (.inr ⟨a, x, n, hi, hn, hpa, hvx, hb, hd⟩))⟩
  unfold plainShape at h
  split at h
  · next g as hi => exact absurd hi (hnc g as)
  · next ty b idxs hi =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨fun d hd => plainTy_of_B (h.2 d hd), .inl ⟨ty, b, idxs, hi, h.1.1, h.1.2⟩⟩
  · next a y ty hi =>
    by_cases hv : Ty.value ty = true
    · rw [if_pos hv] at h
      obtain ⟨hd, hc⟩ := gen h
      refine ⟨hd, ?_⟩
      rcases hc with hc | hc | hc
      · exact .inr (.inr (.inl hc))
      · exact .inr (.inr (.inr (.inl hc)))
      · obtain ⟨ht, he, hops⟩ := hc
        exact .inr (.inr (.inr (.inr ⟨(fun ty' b idxs hi' => by rw [hi] at hi'; cases hi'), ht, he, hops⟩)))
    · have hv' : Ty.value ty = false := by simpa using hv
      rw [if_neg hv] at h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨⟨⟨hpa, hl⟩, hh⟩, hdE⟩ := h
      have hl' : D.lookup y = some ty := of_decide_eq_true hl
      exact ⟨fun d hd => by simp [hdE] at hd, .inr (.inl ⟨a, y, ty, hi, hv', hpa, hl', hh⟩)⟩
  · next hn1 hn2 hn3 =>
    obtain ⟨hd, hc⟩ := gen h
    refine ⟨hd, ?_⟩
    rcases hc with hc | hc | hc
    · exact .inr (.inr (.inl hc))
    · exact .inr (.inr (.inr (.inl hc)))
    · obtain ⟨ht, he, hops⟩ := hc
      exact .inr (.inr (.inr (.inr ⟨fun ty b idxs hi => hn2 ty b idxs hi, ht, he, hops⟩)))

theorem inplace_sim {c' c : H.Ctx} (hcc : CtxRel c' c) {I : ExecutionEnv}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    (hnc : ∀ g as, s.inst ≠ .base (.call g as)) (hp : plainShape c.structs D s = true)
    (hdst : ∀ d ∈ s.dsts, D.lookup d.1 = some d.2 ∧ ρ d.1 = d.1 ∧ d.1 ∈ D.map (·.1))
    (hDN : ∀ p ∈ D, tyIn c'.structs c.structs sizeFuel p.2 = true)
    (hnamed : ∀ t ∈ s.inst.namedTys, tyIn c'.structs c.structs sizeFuel t = true)
    (hgi : ∀ ty b idxs, s.inst = .gep ty b idxs → gepIn c'.structs c.structs ty idxs = true)
    {e' e : HEnv} {st : H.State} {rest' : List HStmt} {b' : (HLang c' I).BO} {bnd : List (Nat × Nat)}
    (hE : EnvT c.structs D ρ e' e)
    (hBnew : ∀ vs st' e₁, HStep c I e st s (.ok vs st') →
      H.bindVals c.structs e s.dsts vs = some e₁ → BoundsOk D e₁ (updBounds D bnd s))
    (h : ExecBodyO (HLang c' I) C' e' (legalStmt ρ s :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨hnn, hcase⟩ := plainShape_cases hp hnc
  have hEq : H.stepInst c' I e' st (legalStmt ρ s).inst = H.stepInst c I e st s.inst := by
    rcases hcase with ⟨ty, b, idxs, hi, hb, hix⟩ | ⟨a, y, ty, hi, hv, hpa, hly, hh⟩ |
      ⟨a, ty, hi, hv, hs, hpa⟩ | (⟨a, x, n, hi, hn, hpa, hvx, hbx, hdE⟩ | ⟨a, x, n, hi, hn, hpa, hvx, hbx, hdE⟩) |
      ⟨hng, hcf, hemb, hops⟩
    · rw [show (legalStmt ρ s).inst = .gep (legalTy ty) (wop ρ b) (idxs.map (wop ρ)) by
        simp [legalStmt, hi, HInst.legalize], hi]
      exact stepInst_gep_wide hcc (evalOp_plain hE hb) (fun o ho => evalOp_wide hE (hix o ho))
        (hgi ty b idxs hi)
    · rw [show (legalStmt ρ s).inst = .base (.mstore (wop ρ a) (wop ρ (.var y)) (legalTy ty)) by
        simp [legalStmt, hi, HInst.legalize], hi]
      refine stepInst_mstore_agg hv hh (hnamed ty (by simp [hi, HInst.namedTys])) (evalOp_plain hE hpa)
        (evalOp_wide_ty hE (by simp [opTy, hly])) (fun v hx => ?_)
      obtain ⟨-, h2⟩ := hE y (mem_decls_of_lookup hly)
      obtain ⟨τ, hτ, hf⟩ := h2 v (by simpa [H.evalOp] using hx)
      rw [hly] at hτ
      obtain rfl := Option.some.inj hτ
      exact hf
    · rw [show (legalStmt ρ s).inst = .base (.mload (wop ρ a) (legalTy ty)) by
        simp [legalStmt, hi, HInst.legalize], hi]
      exact stepInst_mload_agg hv hs (hnamed ty (by simp [hi, HInst.namedTys])) (evalOp_plain hE hpa)
    · rw [show (legalStmt ρ s).inst = .base (.mstore (wop ρ a) (wop ρ x) (legalTy (.int n))) by
        simp [legalStmt, hi, HInst.legalize], hi]
      refine stepInst_mstore_narrow hn (evalOp_plain hE hpa) (evalOp_wide hE hvx) (fun v hx => ?_)
      have hn256 : n < 256 := by
        simp only [narrow, Bool.or_eq_true, beq_iff_eq] at hn; omega
      obtain ⟨y, rfl, hy⟩ := operand_narrow hE hbx hn256 hx
      simp [H.Val.fits, hy]
    · rw [show (legalStmt ρ s).inst = .base (.evm .mstore8 [wop ρ a, wop ρ x]) by
        simp [legalStmt, hi, HInst.legalize, HInst.mapOps, Inst.mapOps], hi]
      exact stepInst_evm_mstore8_norm c' c I e' e st _ _ _ _ (evalOp_plain hE hpa) (evalOp_wide hE hvx)
    · exact stepInst_eq_plain hcc hemb hcf (fun o ho => evalOp_plain hE (hops o ho))
  have hno : ∀ ty, s.inst ≠ .objAlloc ty := fun ty h => by
    simp [plainShape, plainGen, narrowStore, tblFree, stabLoad, h] at hp
  have hnos : ∀ ty o v, s.inst ≠ .objStoreV ty o v := fun ty o v h => by
    simp [plainShape, plainGen, narrowStore, tblFree, stabLoad, h] at hp
  have hmal : ∀ a, s.inst = .base (.malloc a) → evalOp e' (wop ρ a) = evalOp e a := by
    intro a ha
    rcases hcase with ⟨ty, b, idxs, hi, _⟩ | ⟨a', y, ty, hi, _⟩ | ⟨a', ty, hi, _⟩ |
      (⟨a', x, n, hi, _⟩ | ⟨a', x, n, hi, _⟩) | ⟨_, _, _, hops⟩
    · rw [hi] at ha; cases ha
    · rw [hi] at ha; cases ha
    · rw [hi] at ha; cases ha
    · rw [hi] at ha; cases ha
    · rw [hi] at ha; cases ha
    · exact evalOp_plain hE (hops a (by simp [ha, HInst.ops, Inst.args]))
  have hal : ∀ ty, s.inst = .base (.alloca ty) → tyIn c'.structs c.structs sizeFuel ty = true :=
    fun ty hi => hnamed ty (by simp [hi, HInst.namedTys])
  have hti : ∀ d ∈ s.dsts, tyIn c'.structs c.structs sizeFuel d.2 = true := fun d hd =>
    hDN d (Steps.mem_of_lookup (hdst d hd).1)
  rcases ExecBodyO.cons_inv h with ⟨vs, st₁, e'₁, hst, hb, hr⟩ | ⟨x, hst, rfl⟩ |
      ⟨g', as', vs', rs', st', e'', hs, _⟩ | ⟨g', as', vs', x, hs, _⟩
  · have hst' := hstep_inplace hcc hno hnos hEq hmal hal hst
    obtain ⟨e₁, hbind, hE₁⟩ := bindVals_plain hinj hE hnn hti hdst hb
    exact .inr (.inr ⟨e'₁, e₁, st₁, hE₁, hBnew vs st₁ e₁ hst' hbind,
      fun rest b hr' => ExecBodyO.step hst' hbind hr', hr⟩)
  · exact .inr (.inl ⟨x, rfl, fun rest => ExecBodyO.halt (hstep_inplace hcc hno hnos hEq hmal hal hst)⟩)
  · obtain ⟨as, hsi, _⟩ := legalize_eq_call (hSyn_call.mp hs)
    exact absurd hsi (hnc g' as)
  · obtain ⟨as, hsi, _⟩ := legalize_eq_call (hSyn_call.mp hs)
    exact absurd hsi (hnc g' as)

theorem not_halt {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst}
    {ds : List (Nat × Ty)} (hnm : ∀ a, i ≠ .base (.malloc a))
    (hpure : (∀ x, H.stepInst c I e st i ≠ .exit x) ∧ H.stepInst c I e st i ≠ .ub) {x : H.Outcome} :
    ¬ HStep c I e st ⟨ds, i⟩ (.halt x) := by
  intro hst
  cases hst with
  | exit h => exact hpure.1 _ h
  | ub h => exact hpure.2 h
  | exhausted hs => exact hnm _ hs

/-- One output statement that computes a value (never exits, halts, allocates or calls) for one input
    statement that gives the value it widens: whenever the output's instruction gives a value, the
    input's gives the value it widens. -/
theorem win1_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {d w : Nat} {τ τ' : Ty}
    (hsd : s.dsts = [(d, τ)]) (hdl : D.lookup d = some τ) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = w)
    {i' : HInst} (hna : ∀ ty, i' ≠ .base (.alloca ty) ∧ i' ≠ .objAlloc ty) (hnm : ∀ a, i' ≠ .base (.malloc a))
    (hnc : ∀ g as, i' ≠ .base (.call g as))
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)}
    (hpure : (∀ x, H.stepInst c' I e' st i' ≠ .exit x) ∧ H.stepInst c' I e' st i' ≠ .ub)
    (hsim : ∀ vs st₁, H.stepInst c' I e' st i' = .ok vs st₁ →
      ∃ v v', vs = [v'] ∧ st₁ = st ∧ H.stepInst c I e st s.inst = .ok [v] st ∧ v' = norm v ∧
        v.fitsIn c.structs τ = true ∧ v'.fitsIn c'.structs τ' = true ∧
        BoundsOk D (e.insert d v) (updBounds D bnd s))
    {rest' : List HStmt} {b' : (HLang c' I).BO}
    (hE : EnvT c.structs D ρ e' e)
    (h : ExecBodyO (HLang c' I) C' e' (⟨[(w, τ')], i'⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  have hnh : ∀ x, ¬ HStep c' I e' st ⟨[(w, τ')], i'⟩ (.halt x) := by
    intro x hst
    cases hst with
    | exit h => exact hpure.1 _ h
    | ub h => exact hpure.2 h
    | exhausted hs => exact absurd hs (hnm _)
  rcases ExecBodyO.cons_inv h with ⟨vs, st₁, e'₁, hst, hb, hr⟩ | ⟨x, hst, rfl⟩ |
      ⟨g', as', vs', rs', st', e'', hs, _⟩ | ⟨g', as', vs', x, hs, _⟩
  · have hok : H.stepInst c' I e' st i' = .ok vs st₁ := by
      cases hst with
      | ok h => exact h
      | alloca hs => exact absurd hs (hna _).1
      | malloc hs => exact absurd hs (hnm _)
      | objAlloc hs => exact absurd hs (hna _).2
      | objStoreEnum hs' =>
        simp only [Lang.bindV, hSyn, HLang] at hb
        rw [AdceH.bindVals_iff] at hb
        obtain ⟨hl, -⟩ := hb
        simp at hl
    obtain ⟨v, v', rfl, hst₁, hin, hv, hfit, hfit', hB⟩ := hsim _ _ hok
    rw [hst₁] at hr
    have hb' := hb
    simp only [Lang.bindV, hSyn, HLang] at hb'
    rw [AdceH.bindVals_iff] at hb'
    obtain ⟨-, -, rfl⟩ := hb'
    have hstep : HStep c I e st s (.ok [v] st) := HStep.ok hin
    have hbind : H.bindVals c.structs e s.dsts [v] = some (e.insert d v) := by
      rw [AdceH.bindVals_iff]
      refine ⟨by simp [hsd], ?_, by simp [hsd]⟩
      intro z hz; simp [hsd] at hz; subst hz; exact hfit
    refine .inr (.inr ⟨e'.insert w v', e.insert d v, st, ?_, hB, fun rest b hr' => ExecBodyO.step hstep hbind hr', ?_⟩)
    · have := hE.insert hinj hdl hfit hρ hdk
      simpa [hv, List.zip, List.foldl] using this
    · simpa [List.zip, List.foldl] using hr
  · exact absurd hst (hnh x)
  · exact absurd (hSyn_call.mp hs) (fun h' => hnc _ _ h')
  · exact absurd (hSyn_call.mp hs) (fun h' => hnc _ _ h')

/-- Two output statements, the first a temporary, for one input statement. -/
theorem win2t_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {d w₁ w₂ : Nat} {τ τ₁ τ₂ : Ty}
    (hsd : s.dsts = [(d, τ)]) (hdl : D.lookup d = some τ) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = w₂)
    (hw₁ : ∀ x ∈ D.map (·.1), ρ x ≠ w₁) {i₁ i₂ : HInst}
    (hna₁ : ∀ ty, i₁ ≠ .base (.alloca ty) ∧ i₁ ≠ .objAlloc ty) (hnm₁ : ∀ a, i₁ ≠ .base (.malloc a))
    (hnc₁ : ∀ g as, i₁ ≠ .base (.call g as))
    (hna₂ : ∀ ty, i₂ ≠ .base (.alloca ty) ∧ i₂ ≠ .objAlloc ty) (hnm₂ : ∀ a, i₂ ≠ .base (.malloc a))
    (hnc₂ : ∀ g as, i₂ ≠ .base (.call g as))
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)}
    (hpure₁ : (∀ x, H.stepInst c' I e' st i₁ ≠ .exit x) ∧ H.stepInst c' I e' st i₁ ≠ .ub)
    (hpure₂ : ∀ v₁, (∀ x, H.stepInst c' I (e'.insert w₁ v₁) st i₂ ≠ .exit x) ∧
      H.stepInst c' I (e'.insert w₁ v₁) st i₂ ≠ .ub)
    (hsim : ∀ vs₁ st₁, H.stepInst c' I e' st i₁ = .ok vs₁ st₁ →
      ∃ v₁, vs₁ = [v₁] ∧ st₁ = st ∧ v₁.fitsIn c'.structs τ₁ = true ∧
        ∀ vs₂ st₂, H.stepInst c' I (e'.insert w₁ v₁) st i₂ = .ok vs₂ st₂ →
          ∃ v v', vs₂ = [v'] ∧ st₂ = st ∧ H.stepInst c I e st s.inst = .ok [v] st ∧ v' = norm v ∧
            v.fitsIn c.structs τ = true ∧ v'.fitsIn c'.structs τ₂ = true ∧
            BoundsOk D (e.insert d v) (updBounds D bnd s))
    {rest' : List HStmt} {b' : (HLang c' I).BO} (hE : EnvT c.structs D ρ e' e)
    (h : ExecBodyO (HLang c' I) C' e' (⟨[(w₁, τ₁)], i₁⟩ :: ⟨[(w₂, τ₂)], i₂⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  rcases ExecBodyO.cons_inv h with ⟨vs₁, st₁, e'₁, hst₁, hb₁, hr₁⟩ | ⟨x, hst₁, rfl⟩ |
      ⟨g', as', vs', rs', st', e'', hs, _⟩ | ⟨g', as', vs', x, hs, _⟩
  · have hok₁ : H.stepInst c' I e' st i₁ = .ok vs₁ st₁ := by
      cases hst₁ with
      | ok h => exact h
      | alloca hs => exact absurd hs (hna₁ _).1
      | malloc hs => exact absurd hs (hnm₁ _)
      | objAlloc hs => exact absurd hs (hna₁ _).2
      | objStoreEnum hs' =>
        simp only [Lang.bindV, hSyn, HLang] at hb₁
        rw [AdceH.bindVals_iff] at hb₁
        obtain ⟨hl, -⟩ := hb₁
        simp at hl
    obtain ⟨v₁, rfl, hst₁', hfit₁, hrest⟩ := hsim _ _ hok₁
    have hb₁' := hb₁
    simp only [Lang.bindV, hSyn, HLang] at hb₁'
    rw [AdceH.bindVals_iff] at hb₁'
    obtain ⟨-, -, rfl⟩ := hb₁'
    rw [hst₁'] at hr₁
    have hr₁' : ExecBodyO (HLang c' I) C' (e'.insert w₁ v₁) (⟨[(w₂, τ₂)], i₂⟩ :: rest') st b' := by
      simpa [List.zip, List.foldl] using hr₁
    rcases ExecBodyO.cons_inv hr₁' with ⟨vs₂, st₂, e'₂, hst₂, hb₂, hr₂⟩ | ⟨x, hst₂, rfl⟩ |
        ⟨g', as', vs', rs', st', e'', hs, _⟩ | ⟨g', as', vs', x, hs, _⟩
    · have hok₂ : H.stepInst c' I (e'.insert w₁ v₁) st i₂ = .ok vs₂ st₂ := by
        cases hst₂ with
        | ok h => exact h
        | alloca hs => exact absurd hs (hna₂ _).1
        | malloc hs => exact absurd hs (hnm₂ _)
        | objAlloc hs => exact absurd hs (hna₂ _).2
        | objStoreEnum hs' =>
          simp only [Lang.bindV, hSyn, HLang] at hb₂
          rw [AdceH.bindVals_iff] at hb₂
          obtain ⟨hl, -⟩ := hb₂
          simp at hl
      obtain ⟨v, v', rfl, hst₂', hin, hv, hfit, hfit', hB⟩ := hrest _ _ hok₂
      rw [hst₂'] at hr₂
      have hb₂' := hb₂
      simp only [Lang.bindV, hSyn, HLang] at hb₂'
      rw [AdceH.bindVals_iff] at hb₂'
      obtain ⟨-, -, rfl⟩ := hb₂'
      have hstep : HStep c I e st s (.ok [v] st) := HStep.ok hin
      have hbind : H.bindVals c.structs e s.dsts [v] = some (e.insert d v) := by
        rw [AdceH.bindVals_iff]
        refine ⟨by simp [hsd], ?_, by simp [hsd]⟩
        intro z hz; simp [hsd] at hz; subst hz; exact hfit
      refine .inr (.inr ⟨(e'.insert w₁ v₁).insert w₂ v', e.insert d v, st, ?_, hB,
        fun rest b hr' => ExecBodyO.step hstep hbind hr', ?_⟩)
      · have := (hE.insert_tmp hw₁ v₁).insert hinj hdl hfit hρ hdk
        simpa [hv] using this
      · simpa [List.zip, List.foldl] using hr₂
    · exact absurd hst₂ (not_halt hnm₂ (hpure₂ v₁))
    · exact absurd (hSyn_call.mp hs) (fun h' => hnc₂ _ _ h')
    · exact absurd (hSyn_call.mp hs) (fun h' => hnc₂ _ _ h')
  · exact absurd hst₁ (not_halt hnm₁ hpure₁)
  · exact absurd (hSyn_call.mp hs) (fun h' => hnc₁ _ _ h')
  · exact absurd (hSyn_call.mp hs) (fun h' => hnc₁ _ _ h')

/-- Two output statements for an input statement of two results. -/
theorem win2d_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {d₁ d₂ w₁ w₂ : Nat}
    {τ₁ τ₂ τ₁' τ₂' : Ty} (hsd : s.dsts = [(d₁, τ₁), (d₂, τ₂)])
    (hdl₁ : D.lookup d₁ = some τ₁) (hdl₂ : D.lookup d₂ = some τ₂) (hdk₁ : d₁ ∈ D.map (·.1))
    (hdk₂ : d₂ ∈ D.map (·.1)) (hρ₁ : ρ d₁ = w₁) (hρ₂ : ρ d₂ = w₂) (hnb : newBound D s = none)
    {i₁ i₂ : HInst}
    (hna₁ : ∀ ty, i₁ ≠ .base (.alloca ty) ∧ i₁ ≠ .objAlloc ty) (hnm₁ : ∀ a, i₁ ≠ .base (.malloc a))
    (hnc₁ : ∀ g as, i₁ ≠ .base (.call g as))
    (hna₂ : ∀ ty, i₂ ≠ .base (.alloca ty) ∧ i₂ ≠ .objAlloc ty) (hnm₂ : ∀ a, i₂ ≠ .base (.malloc a))
    (hnc₂ : ∀ g as, i₂ ≠ .base (.call g as))
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)}
    (hpure₁ : (∀ x, H.stepInst c' I e' st i₁ ≠ .exit x) ∧ H.stepInst c' I e' st i₁ ≠ .ub)
    (hpure₂ : ∀ v₁, (∀ x, H.stepInst c' I (e'.insert w₁ v₁) st i₂ ≠ .exit x) ∧
      H.stepInst c' I (e'.insert w₁ v₁) st i₂ ≠ .ub)
    (hsim : ∀ vs₁ st₁, H.stepInst c' I e' st i₁ = .ok vs₁ st₁ →
      ∃ v₁', vs₁ = [v₁'] ∧ st₁ = st ∧
        ∀ vs₂ st₂, H.stepInst c' I (e'.insert w₁ v₁') st i₂ = .ok vs₂ st₂ →
          ∃ v₁ v₂ v₂', vs₂ = [v₂'] ∧ st₂ = st ∧ H.stepInst c I e st s.inst = .ok [v₁, v₂] st ∧
            v₁' = norm v₁ ∧ v₂' = norm v₂ ∧ v₁.fitsIn c.structs τ₁ = true ∧
            v₂.fitsIn c.structs τ₂ = true ∧ v₁'.fitsIn c'.structs τ₁' = true ∧
            v₂'.fitsIn c'.structs τ₂' = true)
    {rest' : List HStmt} {b' : (HLang c' I).BO} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd)
    (h : ExecBodyO (HLang c' I) C' e' (⟨[(w₁, τ₁')], i₁⟩ :: ⟨[(w₂, τ₂')], i₂⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  rcases ExecBodyO.cons_inv h with ⟨vs₁, st₁, e'₁, hst₁, hb₁, hr₁⟩ | ⟨x, hst₁, rfl⟩ |
      ⟨g', as', vs', rs', st', e'', hs, _⟩ | ⟨g', as', vs', x, hs, _⟩
  · have hok₁ : H.stepInst c' I e' st i₁ = .ok vs₁ st₁ := by
      cases hst₁ with
      | ok h => exact h
      | alloca hs => exact absurd hs (hna₁ _).1
      | malloc hs => exact absurd hs (hnm₁ _)
      | objAlloc hs => exact absurd hs (hna₁ _).2
      | objStoreEnum hs' =>
        simp only [Lang.bindV, hSyn, HLang] at hb₁
        rw [AdceH.bindVals_iff] at hb₁
        obtain ⟨hl, -⟩ := hb₁
        simp at hl
    obtain ⟨v₁', rfl, hst₁', hrest⟩ := hsim _ _ hok₁
    have hb₁' := hb₁
    simp only [Lang.bindV, hSyn, HLang] at hb₁'
    rw [AdceH.bindVals_iff] at hb₁'
    obtain ⟨-, -, rfl⟩ := hb₁'
    rw [hst₁'] at hr₁
    have hr₁' : ExecBodyO (HLang c' I) C' (e'.insert w₁ v₁') (⟨[(w₂, τ₂')], i₂⟩ :: rest') st b' := by
      simpa [List.zip, List.foldl] using hr₁
    rcases ExecBodyO.cons_inv hr₁' with ⟨vs₂, st₂, e'₂, hst₂, hb₂, hr₂⟩ | ⟨x, hst₂, rfl⟩ |
        ⟨g', as', vs', rs', st', e'', hs, _⟩ | ⟨g', as', vs', x, hs, _⟩
    · have hok₂ : H.stepInst c' I (e'.insert w₁ v₁') st i₂ = .ok vs₂ st₂ := by
        cases hst₂ with
        | ok h => exact h
        | alloca hs => exact absurd hs (hna₂ _).1
        | malloc hs => exact absurd hs (hnm₂ _)
        | objAlloc hs => exact absurd hs (hna₂ _).2
        | objStoreEnum hs' =>
          simp only [Lang.bindV, hSyn, HLang] at hb₂
          rw [AdceH.bindVals_iff] at hb₂
          obtain ⟨hl, -⟩ := hb₂
          simp at hl
      obtain ⟨v₁, v₂, v₂', rfl, hst₂', hin, h1, h2, hf1, hf2, hf1', hf2'⟩ := hrest _ _ hok₂
      rw [hst₂'] at hr₂
      have hb₂' := hb₂
      simp only [Lang.bindV, hSyn, HLang] at hb₂'
      rw [AdceH.bindVals_iff] at hb₂'
      obtain ⟨-, -, rfl⟩ := hb₂'
      have hstep : HStep c I e st s (.ok [v₁, v₂] st) := HStep.ok hin
      have hbind : H.bindVals c.structs e s.dsts [v₁, v₂] = some ((e.insert d₁ v₁).insert d₂ v₂) := by
        rw [AdceH.bindVals_iff]
        refine ⟨by simp [hsd], ?_, by simp [hsd, List.zip, List.foldl]⟩
        intro z hz
        simp only [hsd, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hf1
        · exact hf2
      refine .inr (.inr ⟨(e'.insert w₁ v₁').insert w₂ v₂', (e.insert d₁ v₁).insert d₂ v₂, st, ?_, ?_,
        fun rest b hr' => ExecBodyO.step hstep hbind hr', ?_⟩)
      · have := (hE.insert hinj hdl₁ hf1 hρ₁ hdk₁).insert hinj hdl₂ hf2 hρ₂ hdk₂
        rw [← h1, ← h2] at this
        exact this
      · simpa [updBounds, hnb] using hB.bind hbind
      · simpa [List.zip, List.foldl] using hr₂
    · exact absurd hst₂ (not_halt hnm₂ (hpure₂ v₁'))
    · exact absurd (hSyn_call.mp hs) (fun h' => hnc₂ _ _ h')
    · exact absurd (hSyn_call.mp hs) (fun h' => hnc₂ _ _ h')
  · exact absurd hst₁ (not_halt hnm₁ hpure₁)
  · exact absurd (hSyn_call.mp hs) (fun h' => hnc₁ _ _ h')
  · exact absurd (hSyn_call.mp hs) (fun h' => hnc₁ _ _ h')

end Fe.Sonatina.Stage3.Place.EvmLeg
