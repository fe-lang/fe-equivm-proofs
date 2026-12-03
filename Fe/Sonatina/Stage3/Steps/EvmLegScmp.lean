import Fe.Sonatina.Stage3.Steps.EvmLegBswap

/-!
# EVM legalization: signed comparison of narrow operands (`s3/s7b`)

`d.i1 = slt/sgt/sle/sge a b` of two `K`-bit operands is, in the output, the sign extension of each
(`shl (256 - K)`, `sar (256 - K)`: `sextWin`) and then `slt` or `sgt` of the two 256-bit words;
`sle` and `sge` are the `is_zero` of the opposite comparison.  A 256-bit word that is the sign extension
of a `K`-bit one reads back as its signed value, so the comparison of the words is the input's.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem scmpOk_cases {D : List (Nat × Ty)} {τ : Ty} {op : CmpOp} {a b : Operand} {k : Nat}
    (h : scmpOk D τ op a b = some k) :
    (op = .slt ∨ op = .sgt ∨ op = .sle ∨ op = .sge) ∧ opBits D a = some k ∧ opBits D b = some k ∧
      narrow k = true ∧ τ = .int 1 := by
  have hop : op = .slt ∨ op = .sgt ∨ op = .sle ∨ op = .sge := by
    cases op <;> simp [scmpOk] at h ⊢
  refine ⟨hop, ?_⟩
  rcases hop with rfl | rfl | rfl | rfl <;>
  · cases hk : opBits D a with
    | none => simp [scmpOk, hk] at h
    | some k' =>
      simp only [scmpOk, hk, if_true] at h
      split at h
      · next hc =>
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        exact ⟨rfl, hc.1.2, hc.1.1, hc.2⟩
      · simp at h

/-- The signed comparison of the words of two sign extensions is the input's. -/
theorem scmp_eval_wide {k x y : Nat} (hk : narrow k = true) (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    {op : CmpOp} (hop : op = .slt ∨ op = .sgt ∨ op = .sle ∨ op = .sge) :
    op.eval 256 (wrap 256 (signed k x)) (wrap 256 (signed k y)) = op.eval k x y := by
  obtain ⟨hx1, hx2⟩ := signed_range hk hx
  obtain ⟨hy1, hy2⟩ := signed_range hk hy
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp only [CmpOp.eval, signed_wrap256 hx1 hx2, signed_wrap256 hy1 hy2]

/-- The first four statements of a signed comparison's window read both operands. -/
theorem sext2_ops {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {k t₁ u₁ t₂ u₂ : Nat} {A B : Operand}
    {e e₄ : HEnv} (hr : WinRun c I (sextWin k A t₁ u₁ ++ sextWin k B t₂ u₂) e st e₄) :
    (∃ v, evalOp e A = some v) ∧ ∃ v₁ v₂ w, evalOp ((e.insert t₁ v₁).insert u₁ v₂) B = some w := by
  simp only [sextWin, List.cons_append, List.nil_append] at hr
  obtain ⟨v₁, v₂, v₃, v₄, s1, -, s2, -, s3, -, s4, -, rfl⟩ := WinRun.four_inv hr
  obtain ⟨-, y, -, hy⟩ := stepInst_bin_ok_ops s1
  obtain ⟨-, w, -, hw⟩ := stepInst_bin_ok_ops s3
  exact ⟨⟨y, hy⟩, v₁, v₂, w, hw⟩

/-- The four statements of the two sign extensions run to the two sign-extended words. -/
theorem sext2_run {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {k t₁ u₁ t₂ u₂ x y : Nat}
    {A B : Operand} {e e₄ : HEnv} (hk : narrow k = true) (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (hA : evalOp e A = some (.int 256 x))
    (hB : ∀ v₁ v₂, evalOp ((e.insert t₁ v₁).insert u₁ v₂) B = some (.int 256 y))
    (hr : WinRun c I (sextWin k A t₁ u₁ ++ sextWin k B t₂ u₂) e st e₄) :
    e₄ = (((e.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
      (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
      (.int 256 (wrap 256 (signed k y))) := by
  simp only [sextWin, List.cons_append, List.nil_append] at hr
  obtain ⟨v₁, v₂, v₃, v₄, s1, -, s2, -, s3, -, s4, -, rfl⟩ := WinRun.four_inv hr
  rw [step_bin_words (by rfl) (evalOp_imm e 256 _) hA, shl_top hk hx] at s1
  simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s1
  subst s1
  have hw1 : evalOp (e.insert t₁ (.int 256 (x * 2 ^ (256 - k)))) (.var t₁) =
      some (.int 256 (x * 2 ^ (256 - k))) := evalOp_var_insert rfl
  rw [step_bin_words (by rfl) (evalOp_imm _ 256 _) hw1, sar_top hk hx] at s2
  simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s2
  subst s2
  rw [step_bin_words (by rfl) (evalOp_imm _ 256 _) (hB _ _), shl_top hk hy] at s3
  simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s3
  subst s3
  have hw3 : evalOp (((e.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
      (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))) (.var t₂) =
      some (.int 256 (y * 2 ^ (256 - k))) := evalOp_var_insert rfl
  rw [step_bin_words (by rfl) (evalOp_imm _ 256 _) hw3, sar_top hk hy] at s4
  simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s4
  subst s4
  rfl

/-- The operands of a signed comparison, from the window of the two sign extensions. -/
theorem scmp_pre {c' c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {k t₁ u₁ t₂ u₂ : Nat} {a b : Operand} {e' e e'₄ : HEnv} {st : H.State}
    (hE : EnvT c.structs D ρ e' e) (ha : opBits D a = some k) (hb : opBits D b = some k)
    (hk : narrow k = true) (ht1 : ∀ x ∈ D.map (·.1), ρ x ≠ t₁) (hu1 : ∀ x ∈ D.map (·.1), ρ x ≠ u₁)
    (hr : WinRun c' I (sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂) e' st e'₄) :
    ∃ x y, evalOp e a = some (.int k x) ∧ evalOp e b = some (.int k y) ∧ x < 2 ^ k ∧ y < 2 ^ k ∧
      e'₄ = (((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y))) := by
  obtain ⟨-, -, -, -, hva⟩ := opBits_value ha
  obtain ⟨-, -, -, -, hvb⟩ := opBits_value hb
  obtain ⟨⟨v, hv⟩, v₁, v₂, w, hw⟩ := sext2_ops hr
  rw [evalOp_wop_insert_tmp hvb hu1, evalOp_wop_insert_tmp hvb ht1] at hw
  cases hxa : evalOp e a with
  | none => rw [evalOp_wide hE hva, hxa] at hv; simp at hv
  | some va =>
    cases hxb : evalOp e b with
    | none => rw [evalOp_wide hE hvb, hxb] at hw; simp at hw
    | some vb =>
      obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hk hxa
      obtain ⟨y, rfl, hy, hwb⟩ := narrow_wide hE hb hk hxb
      refine ⟨x, y, rfl, rfl, hx, hy, sext2_run hk hx hy hwa (fun v₁ v₂ => ?_) hr⟩
      rw [evalOp_wop_insert_tmp hvb hu1, evalOp_wop_insert_tmp hvb ht1]
      exact hwb

theorem winStmt_isZero (c : H.Ctx) (I : ExecutionEnv) (x : Nat) (τ : Ty) (a : Operand) :
    WinStmt c I ⟨[(x, τ)], .base (.isZero a)⟩ := by
  refine ⟨x, τ, _, rfl, by simp, by simp, by simp, fun e st => ?_, fun e st vs st' h => ?_⟩
  · refine ⟨fun y h => ?_, fun h => ?_⟩ <;>
    · simp only [H.stepInst] at h
      repeat' split at h
      all_goals simp at h
  · simp only [H.stepInst] at h
    repeat' split at h
    all_goals simp_all

/-- `d.i1 = slt/sgt a b` of two `K`-bit operands: the two sign extensions, then the comparison. -/
theorem scmp_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d k t₁ u₁ t₂ u₂ d' : Nat} {op : CmpOp} {a b : Operand} (hsd : s.dsts = [(d, .int 1)])
    (hsi : s.inst = .base (.cmp op a b)) (hop : op = .slt ∨ op = .sgt)
    (ha : opBits D a = some k) (hb : opBits D b = some k) (hk : narrow k = true)
    (hdl : D.lookup d = some (.int 1)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d')
    (hnd : [t₁, u₁, t₂, u₂, d'].Nodup)
    (ht1 : ∀ x ∈ D.map (·.1), ρ x ≠ t₁) (hu1 : ∀ x ∈ D.map (·.1), ρ x ≠ u₁)
    (ht2 : ∀ x ∈ D.map (·.1), ρ x ≠ t₂) (hu2 : ∀ x ∈ D.map (·.1), ρ x ≠ u₂)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      ((sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(d', .int 1)], .base (.cmp op (.var u₁) (.var u₂))⟩]) ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45⟩ := hnd
  have hop' : op = .slt ∨ op = .sgt ∨ op = .sle ∨ op = .sge := by tauto
  refine winN_sim1 hsd (newBound_ne256 (by decide) hsd) ?_ hB ?_ h
  · intro w hw
    simp only [sextWin, List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> first
      | exact winStmt_bin c' I _ _ _ _ _
      | exact winStmt_cmp c' I _ _ _ _ _
  · intro e'₂ hrun
    obtain ⟨e'₁, hr1, hr2⟩ := WinRun.append_inv hrun
    obtain ⟨x, y, hxa, hxb, hx, hy, he₁⟩ := scmp_pre (c' := c') (I := I) hE ha hb hk ht1 hu1 hr1
    subst he₁
    obtain ⟨v, hs, hf, rfl⟩ := WinRun.single_inv hr2
    have hu1v : evalOp ((((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y)))) (.var u₁) = some (.int 256 (wrap 256 (signed k x))) := by
      rw [evalOp_var_insert_ne n24, evalOp_var_insert_ne n23]
      exact evalOp_var_insert rfl
    have hu2v : evalOp ((((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y)))) (.var u₂) = some (.int 256 (wrap 256 (signed k y))) :=
      evalOp_var_insert rfl
    rw [cmp_gen hu1v hu2v rfl rfl rfl] at hs
    simp only [H.Val.bits, H.State.word, H.Val.word, scmp_eval_wide hk hx hy hop', IRes.ok.injEq,
      List.cons.injEq, and_true] at hs
    subst hs
    have hin : H.stepInst c I e st s.inst = .ok [.int 1 (if op.eval k x y then 1 else 0)] st := by
      rw [hsi, cmp_gen hxa hxb rfl rfl rfl]
      simp only [H.Val.bits, H.State.word, H.Val.word]
      try rfl
    refine ⟨.int 1 (if op.eval k x y then 1 else 0), hin, fits_flag _, _, rfl, ?_⟩
    exact ((((hE.insert_tmp ht1 _).insert_tmp hu1 _).insert_tmp ht2 _).insert_tmp hu2 _).insert_eq
      hinj hdl (fits_flag _) hρ hdk (norm_flag _).symm

theorem scmp_flip {k x y : Nat} {op op' : CmpOp}
    (hop : (op = .sge ∧ op' = .slt) ∨ (op = .sle ∧ op' = .sgt)) :
    (if ((if op'.eval k x y = true then 1 else 0 : Nat) == 0) = true then 1 else 0 : Nat) =
      if op.eval k x y = true then 1 else 0 := by
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · by_cases h : signed k x < signed k y <;> by_cases h' : signed k y < signed k x <;>
      simp [CmpOp.eval, h, h'] <;> omega

/-- `d.i1 = sge/sle a b` of two `K`-bit operands: the two sign extensions, the opposite comparison and
    its `is_zero`. -/
theorem scmpz_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d k t₁ u₁ t₂ u₂ z d' : Nat} {op op' : CmpOp} {a b : Operand} (hsd : s.dsts = [(d, .int 1)])
    (hsi : s.inst = .base (.cmp op a b)) (hop : (op = .sge ∧ op' = .slt) ∨ (op = .sle ∧ op' = .sgt))
    (ha : opBits D a = some k) (hb : opBits D b = some k) (hk : narrow k = true)
    (hdl : D.lookup d = some (.int 1)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d')
    (hnd : [t₁, u₁, t₂, u₂, z, d'].Nodup)
    (ht1 : ∀ x ∈ D.map (·.1), ρ x ≠ t₁) (hu1 : ∀ x ∈ D.map (·.1), ρ x ≠ u₁)
    (ht2 : ∀ x ∈ D.map (·.1), ρ x ≠ t₂) (hu2 : ∀ x ∈ D.map (·.1), ρ x ≠ u₂)
    (hz : ∀ x ∈ D.map (·.1), ρ x ≠ z)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      ((sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(z, .int 1)], .base (.cmp op' (.var u₁) (.var u₂))⟩,
         ⟨[(d', .int 1)], .base (.isZero (.var z))⟩]) ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hnd
  have hop' : op = .slt ∨ op = .sgt ∨ op = .sle ∨ op = .sge := by tauto
  have hop'' : op' = .slt ∨ op' = .sgt ∨ op' = .sle ∨ op' = .sge := by tauto
  refine winN_sim1 hsd (newBound_ne256 (by decide) hsd) ?_ hB ?_ h
  · intro w hw
    simp only [sextWin, List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact winStmt_bin c' I _ _ _ _ _
      | exact winStmt_cmp c' I _ _ _ _ _
      | exact winStmt_isZero c' I _ _ _
  · intro e'₂ hrun
    obtain ⟨e'₁, hr1, hr2⟩ := WinRun.append_inv hrun
    obtain ⟨x, y, hxa, hxb, hx, hy, he₁⟩ := scmp_pre (c' := c') (I := I) hE ha hb hk ht1 hu1 hr1
    subst he₁
    obtain ⟨v₁, v₂, s1, -, s2, -, rfl⟩ := WinRun.two_inv hr2
    have hu1v : evalOp ((((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y)))) (.var u₁) = some (.int 256 (wrap 256 (signed k x))) := by
      rw [evalOp_var_insert_ne n24, evalOp_var_insert_ne n23]
      exact evalOp_var_insert rfl
    have hu2v : evalOp ((((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y)))) (.var u₂) = some (.int 256 (wrap 256 (signed k y))) :=
      evalOp_var_insert rfl
    rw [cmp_gen hu1v hu2v rfl rfl rfl] at s1
    simp only [H.Val.bits, H.State.word, H.Val.word, scmp_eval_wide hk hx hy hop'', IRes.ok.injEq,
      List.cons.injEq, and_true] at s1
    subst s1
    have hzv : evalOp (((((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y)))).insert z
        (.int 1 (if op'.eval k x y then 1 else 0))) (.var z) =
        some (.int 1 (if op'.eval k x y then 1 else 0)) := evalOp_var_insert rfl
    simp only [H.stepInst, hzv, H.Val.isScalar, ite_true, H.State.word, H.Val.word, IRes.ok.injEq,
      List.cons.injEq, and_true] at s2
    have hv₂ : v₂ = .int 1 (if op.eval k x y then 1 else 0) := by
      rw [← s2]; congr 1; exact scmp_flip hop
    subst hv₂
    have hin : H.stepInst c I e st s.inst = .ok [.int 1 (if op.eval k x y then 1 else 0)] st := by
      rw [hsi, cmp_gen hxa hxb rfl rfl rfl]
      simp only [H.Val.bits, H.State.word, H.Val.word]
      try rfl
    refine ⟨.int 1 (if op.eval k x y then 1 else 0), hin, fits_flag _, _, rfl, ?_⟩
    exact (((((hE.insert_tmp ht1 _).insert_tmp hu1 _).insert_tmp ht2 _).insert_tmp hu2 _).insert_tmp hz _).insert_eq
      hinj hdl (fits_flag _) hρ hdk (norm_flag _).symm

end Fe.Sonatina.Stage3.Place.EvmLeg
