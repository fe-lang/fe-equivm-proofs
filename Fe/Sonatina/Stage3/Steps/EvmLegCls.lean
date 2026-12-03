import Fe.Sonatina.Stage3.Steps.EvmLegBound

/-!
# EVM legalization, core tier: what `classify` says (`s3/s7a`)

Inversions of `classify`: the statement a `zext`, `trunc` or overflow classification is of.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem classifyOvf_eq {D : List (Nat × Ty)} {d f : Nat} {op : OvfOp} {a b : Operand} {k : RK}
    (h : classifyOvf D d f op a b = .ok k) :
    ovfOk D d a b = true ∧ ((op = .uaddo ∧ k = .ovf true d f a b) ∨
      (op = .usubo ∧ k = .ovf false d f a b) ∨ (op = .umulo ∧ k = mulRK d f a b)) := by
  unfold classifyOvf at h
  by_cases hc : ovfOk D d a b = true
  · rw [if_pos hc] at h
    refine ⟨hc, ?_⟩
    cases op with
    | uaddo => exact .inl ⟨rfl, (Except.ok.inj h).symm⟩
    | usubo => exact .inr (.inl ⟨rfl, (Except.ok.inj h).symm⟩)
    | umulo => exact .inr (.inr ⟨rfl, (Except.ok.inj h).symm⟩)
    | saddo | ssubo | smulo => simp at h
  · simp [hc] at h

theorem mulRK_cases (d f : Nat) (a b : Operand) :
    (∃ x k, mulRK d f a b = .mulp d f x k) ∨ mulRK d f a b = .mulo d f a b := by
  unfold mulRK
  split
  · exact .inl ⟨_, _, rfl⟩
  · split
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr rfl

/-- What `classifyMk` says of an operand of a field of type `F`. -/
def ArgOk (D : List (Nat × Ty)) (a : AggArg) (F : Ty) : Prop :=
  match a with
  | .op o => if Ty.value F then valOp D o = true ∧ opBits D o = some F.bits else
      ∃ y, o = .var y ∧ D.lookup y = some F
  | .zero zT => zT = F ∧ Ty.value zT = false

/-- What an accepted `agg.make` says. -/
theorem classifyMk_ok {structs : List (String × List Ty)} {D : List (Nat × Ty)} {d : Nat}
    {dty ty : Ty} {args : List AggArg} {k : RK} (h : classifyMk structs D d dty ty args = .ok k) :
    ∃ fs, k = .mkAgg d ty args fs ∧ ty.fieldTys structs = some fs ∧ dty = ty ∧
      Ty.value ty = false ∧ Ty.hType structs sizeFuel ty = true ∧ args.length = fs.length ∧
      ∀ a ∈ args.zip fs, ArgOk D a.1 a.2 := by
  unfold classifyMk at h
  cases hf : ty.fieldTys structs with
  | none => simp [hf] at h
  | some fs =>
    simp only [hf] at h
    split at h
    · next hc =>
      simp only [Except.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
        decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hd, hv⟩, hh⟩, hl⟩, hall⟩ := hc
      refine ⟨fs, rfl, rfl, hd, hv, hh, hl, fun a ha => ?_⟩
      have := hall a ha
      obtain ⟨a1, a2⟩ := a
      cases a1 with
      | op o =>
        by_cases hvF : Ty.value a2 = true
        · simp only [ArgOk, hvF, ite_true, Bool.and_eq_true, beq_iff_eq] at this ⊢
          exact this
        · have hvF' : Ty.value a2 = false := by simpa using hvF
          simp only [ArgOk, hvF', Bool.false_eq_true, ite_false] at this ⊢
          cases o with
          | var y => exact ⟨y, rfl, of_decide_eq_true this⟩
          | imm n c => simp at this
      | zero zT =>
        simp only [ArgOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this ⊢
        exact this
    · simp at h

/-- What an accepted `extract_value` says. -/
theorem classifyExt_ok {structs : List (String × List Ty)} {D : List (Nat × Ty)} {d : Nat} {F : Ty}
    {a j : Nat} {k : RK} (h : classifyExt structs D d F a j = .ok k) :
    ∃ A fs F', D.lookup a = some A ∧ A.fieldTys structs = some fs ∧ Ty.value A = false ∧
      Ty.hType structs sizeFuel A = true ∧ fs[j]? = some F' ∧ compat structs F F' = true ∧
      ((F' = .int 1 ∧ k = .extB d (.var a) j) ∨ (F' ≠ .int 1 ∧ k = .ext d F (.var a) j)) := by
  unfold classifyExt at h
  cases hl : D.lookup a with
  | none => simp [hl] at h
  | some A =>
    simp only [hl] at h
    cases hf : A.fieldTys structs with
    | none => simp [hf] at h
    | some fs =>
      simp only [hf] at h
      split at h
      · simp at h
      · next hc =>
        cases hj : fs[j]? with
        | none => simp [hj] at h
        | some F' =>
          simp only [hj] at h
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false'] at hc
          split at h
          · simp at h
          · next hcm =>
            have hcm' : compat structs F F' = true := by simpa using hcm
            split at h
            · next h1 =>
              simp only [Except.ok.injEq] at h
              exact ⟨A, fs, F', rfl, hf, by simpa using hc.1, by simpa using hc.2, hj, hcm', .inl ⟨by simpa using h1, h.symm⟩⟩
            · next h1 =>
              simp only [Except.ok.injEq] at h
              exact ⟨A, fs, F', rfl, hf, by simpa using hc.1, by simpa using hc.2, hj, hcm', .inr ⟨by simpa using h1, h.symm⟩⟩

theorem classifySame_ok {D : List (Nat × Ty)} {d d' : Nat} {τ τ' : Ty} {i i' : HInst}
    (h : classifySame D d τ i = .same d' τ' i') :
    sameOk D τ i = true ∧ d' = d ∧ τ' = τ ∧ i' = i := by
  unfold classifySame at h
  split at h
  · next hc =>
    simp only [RK.same.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hc, rfl, rfl, rfl⟩
  · simp at h

theorem classifyNot_ok {D : List (Nat × Ty)} {d d' n : Nat} {τ : Ty} {a a' : Operand}
    (h : classifyNot D d τ a = .notN d' n a') :
    d' = d ∧ a' = a ∧ notOk D τ a = some n := by
  unfold classifyNot at h
  split at h
  · next m hm =>
    simp only [RK.notN.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, hm⟩
  · simp at h

theorem classifySame_cases {D : List (Nat × Ty)} {d : Nat} {τ : Ty} {i : HInst} {k : RK}
    (h : classifySame D d τ i = k) : k = .inPlace ∨ ∃ d' τ' i', k = .same d' τ' i' := by
  unfold classifySame at h
  split at h
  · exact .inr ⟨_, _, _, h.symm⟩
  · exact .inl h.symm

theorem classifyLoad_cases {structs : List (String × List Ty)} {D : List (Nat × Ty)} {d : Nat} {τ : Ty}
    {a : Operand} {ty : Ty} {k : RK} (h : classifyLoad structs D d τ a ty = k) :
    k = .inPlace ∨ (∃ d' τ' i', k = .same d' τ' i') ∨ (∃ d' a', k = .loadB d' a') ∨
      ∃ d' ty' a', k = .loadAgg d' ty' a' := by
  unfold classifyLoad at h
  split at h
  · exact .inr (.inl ⟨_, _, _, h.symm⟩)
  · split at h
    · exact .inr (.inr (.inl ⟨_, _, h.symm⟩))
    · split at h
      · exact .inr (.inr (.inr ⟨_, _, _, h.symm⟩))
      · exact .inl h.symm

theorem classifyLoad_same {structs : List (String × List Ty)} {D : List (Nat × Ty)} {d d' : Nat}
    {τ τ' : Ty} {a : Operand} {ty : Ty} {i' : HInst}
    (h : classifyLoad structs D d τ a ty = .same d' τ' i') :
    sameOk D τ (.base (.mload a ty)) = true ∧ d' = d ∧ τ' = τ ∧ i' = .base (.mload a ty) := by
  unfold classifyLoad at h
  split at h
  · next hc =>
    simp only [RK.same.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hc, rfl, rfl, rfl⟩
  · split at h
    · simp at h
    · split at h <;> simp at h

theorem classifyLoad_agg {structs : List (String × List Ty)} {D : List (Nat × Ty)} {d d' : Nat}
    {τ ty' : Ty} {a a' : Operand} {ty : Ty}
    (h : classifyLoad structs D d τ a ty = .loadAgg d' ty' a') :
    d' = d ∧ ty' = ty ∧ a' = a ∧ τ = ty ∧ Ty.value ty = false ∧ opBits D a = some 256 ∧
      Ty.hType structs sizeFuel ty = true := by
  unfold classifyLoad at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · next hc =>
        simp only [RK.loadAgg.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc
        exact ⟨rfl, rfl, rfl, hc.1.1.1.2, hc.1.1.1.1, hc.1.1.2, hc.1.2⟩
      · simp at h

theorem classifyLoad_loadB {structs : List (String × List Ty)} {D : List (Nat × Ty)} {d d' : Nat}
    {τ : Ty} {a a' : Operand} {ty : Ty} (h : classifyLoad structs D d τ a ty = .loadB d' a') :
    d' = d ∧ a' = a ∧ ty = .int 1 ∧ τ = .int 1 ∧ opBits D a = some 256 := by
  unfold classifyLoad at h
  split at h
  · simp at h
  · split at h
    · next hc =>
      simp only [RK.loadB.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact ⟨rfl, rfl, hc.1.1, hc.1.2, hc.2⟩
    · split at h <;> simp at h

theorem classifyScmp_cases {D : List (Nat × Ty)} {d : Nat} {τ : Ty} {op : CmpOp} {a b : Operand} {k : RK}
    (h : classifyScmp D d τ op a b = k) :
    k = .inPlace ∨ (∃ d' τ' i', k = .same d' τ' i') ∨ ∃ d' k' op' a' b', k = .scmpN d' k' op' a' b' := by
  unfold classifyScmp at h
  split at h
  · exact .inr (.inr ⟨_, _, _, _, _, h.symm⟩)
  · rcases classifySame_cases h with h1 | ⟨d', τ', i', h1⟩
    · exact .inl h1
    · exact .inr (.inl ⟨d', τ', i', h1⟩)

theorem classifyScmp_same {D : List (Nat × Ty)} {d d' : Nat} {τ τ' : Ty} {op : CmpOp} {a b : Operand}
    {i' : HInst} (h : classifyScmp D d τ op a b = .same d' τ' i') :
    sameOk D τ (.base (.cmp op a b)) = true ∧ d' = d ∧ τ' = τ ∧ i' = .base (.cmp op a b) := by
  unfold classifyScmp at h
  split at h
  · simp at h
  · exact classifySame_ok h

theorem classifyScmp_ok {D : List (Nat × Ty)} {d d' k : Nat} {τ : Ty} {op op' : CmpOp} {a b a' b' : Operand}
    (h : classifyScmp D d τ op a b = .scmpN d' k op' a' b') :
    d' = d ∧ op' = op ∧ a' = a ∧ b' = b ∧ scmpOk D τ op a b = some k := by
  unfold classifyScmp at h
  split at h
  · next m hm =>
    simp only [RK.scmpN.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, hm⟩
  · unfold classifySame at h
    split at h <;> simp at h

theorem classifyCtz_cases {D : List (Nat × Ty)} {d : Nat} {τ : Ty} {a : Operand} {k : RK}
    (h : classifyCtz D d τ a = k) : k = .inPlace ∨ ∃ d' k' a', k = .ctzW d' k' a' := by
  unfold classifyCtz at h
  split at h
  · split at h
    · exact .inr ⟨_, _, _, h.symm⟩
    · exact .inl h.symm
  · exact .inl h.symm

theorem classifyCtz_ok {D : List (Nat × Ty)} {d d' k' : Nat} {τ : Ty} {a a' : Operand}
    (h : classifyCtz D d τ a = .ctzW d' k' a') :
    d' = d ∧ a' = a ∧ τ = .int k' ∧ opBits D a = some k' ∧ (narrow k' = true ∨ k' = 256) ∧ a ≠ .var d := by
  unfold classifyCtz at h
  split at h
  · next k hk =>
    split at h
    · next hc =>
      simp only [RK.ctzW.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨hk', hτ⟩, hne⟩ := hc
      exact ⟨rfl, rfl, hτ, hk, hk', hne⟩
    · simp at h
  · simp at h

theorem classifyBswap_cases {D : List (Nat × Ty)} {d : Nat} {τ : Ty} {a : Operand} {k : RK}
    (h : classifyBswap D d τ a = k) : k = .inPlace ∨ ∃ d' k' a', k = .bswapN d' k' a' := by
  unfold classifyBswap at h
  split at h
  · split at h
    · exact .inr ⟨_, _, _, h.symm⟩
    · exact .inl h.symm
  · exact .inl h.symm

theorem classifyBswap_ok {D : List (Nat × Ty)} {d d' k' : Nat} {τ : Ty} {a a' : Operand}
    (h : classifyBswap D d τ a = .bswapN d' k' a') :
    d' = d ∧ a' = a ∧ τ = .int k' ∧ opBits D a = some k' ∧
      (k' = 16 ∨ k' = 32 ∨ k' = 64 ∨ k' = 128) ∧ a ≠ .var d := by
  unfold classifyBswap at h
  split at h
  · next k hk =>
    split at h
    · next hc =>
      simp only [RK.bswapN.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨hk', hτ⟩, hne⟩ := hc
      refine ⟨rfl, rfl, hτ, hk, ?_, hne⟩
      rcases hk' with ((h | h) | h) | h <;> simp [h]
    · simp at h
  · simp at h

theorem classifyStoreB_cases {D : List (Nat × Ty)} {a x : Operand} {k : RK}
    (h : classifyStoreB D a x = k) : k = .inPlace ∨ ∃ a' x', k = .storeB a' x' := by
  unfold classifyStoreB at h
  split at h
  · exact .inr ⟨_, _, h.symm⟩
  · exact .inl h.symm

theorem classifyStoreB_ok {D : List (Nat × Ty)} {a x a' x' : Operand}
    (h : classifyStoreB D a x = .storeB a' x') :
    a' = a ∧ x' = x ∧ opBits D a = some 256 ∧ opBits D x = some 1 := by
  unfold classifyStoreB at h
  split at h
  · next hc =>
    simp only [RK.storeB.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨rfl, rfl, hc.1, hc.2⟩
  · simp at h

theorem classifyTN_cases {D : List (Nat × Ty)} {d : Nat} {τ ty : Ty} {x : Operand} {k : RK}
    (h : classifyTN D d τ x ty = k) : k = .inPlace ∨ ∃ d' n x', k = .truncNuw d' n x' := by
  unfold classifyTN at h
  split at h
  · split at h
    · exact .inr ⟨_, _, _, h.symm⟩
    · exact .inl h.symm
  · exact .inl h.symm

theorem classifyTN_ok {D : List (Nat × Ty)} {d d' n'' : Nat} {τ ty : Ty} {x x' : Operand}
    (h : classifyTN D d τ x ty = .truncNuw d' n'' x') :
    d' = d ∧ x' = x ∧ τ = .int n'' ∧ ty = .int n'' ∧ narrow n'' = true ∧ opBits D x = some 256 := by
  unfold classifyTN at h
  split at h
  · next n n' =>
    split at h
    · next hc =>
      simp only [RK.truncNuw.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, hn⟩, hx⟩ := hc
      exact ⟨rfl, rfl, rfl, rfl, hn, hx⟩
    · simp at h
  · simp at h

theorem classifyNot_cases {D : List (Nat × Ty)} {d : Nat} {τ : Ty} {a : Operand} {k : RK}
    (h : classifyNot D d τ a = k) : k = .inPlace ∨ ∃ d' n a', k = .notN d' n a' := by
  unfold classifyNot at h
  split at h
  · exact .inr ⟨_, _, _, h.symm⟩
  · exact .inl h.symm

theorem classifyDiv_ok {D : List (Nat × Ty)} {ds : List (Nat × Ty)} {op : DivOvfOp} {a b : Operand}
    {r : RK} (h : classifyDiv D ds op a b = .ok r) :
    ∃ d f k, ds = [(d, .int k), (f, .int 1)] ∧ op = .udivo ∧ r = .udivo d f k a b ∧
      (k = 256 ∨ narrow k = true) ∧ opBits D a = some k ∧ opBits D b = some k ∧
        a ≠ .var d ∧ b ≠ .var d := by
  unfold classifyDiv at h
  split at h
  · next d k f =>
    split at h
    · next hc =>
      simp only [Except.ok.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hk, ha⟩, hb⟩, hd⟩ := hc
      exact ⟨d, f, k, rfl, rfl, h.symm, hk, ha, hb, hd.1, hd.2⟩
    · simp at h
  · simp at h

theorem classifyOvfN_ok {D : List (Nat × Ty)} {d f k : Nat} {op : OvfOp} {a b : Operand} {r : RK}
    (h : classifyOvfN D d f k op a b = .ok r) :
    r = .ovfN op d f k a b ∧ narrow k = true ∧ opBits D a = some k ∧ opBits D b = some k ∧
      a ≠ .var d ∧ b ≠ .var d ∧ (op = .uaddo ∨ op = .usubo ∨ op = .umulo) := by
  unfold classifyOvfN at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    cases op <;> simp at h
    · exact ⟨h.symm, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2.1, hc.2.2, by simp⟩
    · exact ⟨h.symm, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2.1, hc.2.2, by simp⟩
    · exact ⟨h.symm, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2.1, hc.2.2, by simp⟩
  · simp at h

theorem classifyBin_cases {D : List (Nat × Ty)} {d : Nat} {τ : Ty} {op : BinOp} {a b : Operand}
    {k : RK} (h : classifyBin D d τ op a b = k) :
    k = .inPlace ∨ (∃ d' τ' i', k = .same d' τ' i') ∨ ∃ d' k' op' a' b', k = .arithN d' k' op' a' b' := by
  unfold classifyBin at h
  split at h
  · exact .inr (.inr ⟨_, _, _, _, _, h.symm⟩)
  · rcases classifySame_cases h with h1 | ⟨d', τ', i', h1⟩
    · exact .inl h1
    · exact .inr (.inl ⟨d', τ', i', h1⟩)

theorem classifyBin_same {D : List (Nat × Ty)} {d d' : Nat} {τ τ' : Ty} {op : BinOp} {a b : Operand}
    {i' : HInst} (h : classifyBin D d τ op a b = .same d' τ' i') :
    sameOk D τ (.base (.bin op a b)) = true ∧ d' = d ∧ τ' = τ ∧ i' = .base (.bin op a b) := by
  unfold classifyBin at h
  split at h
  · simp at h
  · exact classifySame_ok h

theorem classifyBin_arithN {D : List (Nat × Ty)} {d d' k : Nat} {τ : Ty} {op op' : BinOp}
    {a b a' b' : Operand} (h : classifyBin D d τ op a b = .arithN d' k op' a' b') :
    d' = d ∧ op' = op ∧ a' = a ∧ b' = b ∧ arithOk D τ op a b = some k := by
  unfold classifyBin at h
  split at h
  · next m hm =>
    simp only [RK.arithN.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, hm⟩
  · unfold classifySame at h
    split at h <;> simp at h

theorem classifySovf_ok {D : List (Nat × Ty)} {d f k : Nat} {add : Bool} {a b : Operand} {r : RK}
    (h : classifySovf D d f k add a b = .ok r) :
    opBits D a = some k ∧ opBits D b = some k ∧
      ((k = 256 ∧ a ≠ .var d ∧ b ≠ .var d ∧ r = .sovf add d f a b) ∨
        (narrow k = true ∧ r = .sovfN add d f k a b)) := by
  unfold classifySovf at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨hc.1, hc.2, ?_⟩
    split at h
    · next hk =>
      simp only [beq_iff_eq] at hk
      split at h
      · next hd =>
        simp only [decide_eq_true_eq] at hd
        simp only [Except.ok.injEq] at h
        exact .inl ⟨hk, hd.1, hd.2, h.symm⟩
      · simp at h
    · split at h
      · next hn =>
        simp only [Except.ok.injEq] at h
        exact .inr ⟨hn, h.symm⟩
      · simp at h
  · simp at h

theorem classifyDivS_ok {D : List (Nat × Ty)} {ds : List (Nat × Ty)} {a b : Operand} {r : RK}
    (h : classifyDivS D ds a b = .ok r) :
    ∃ d f k, ds = [(d, .int k), (f, .int 1)] ∧ r = .sdivoN d f k a b ∧ narrow k = true ∧
      opBits D a = some k ∧ opBits D b = some k ∧ a ≠ .var d ∧ b ≠ .var d := by
  unfold classifyDivS at h
  split at h
  · next d k f =>
    split at h
    · next hc =>
      simp only [Except.ok.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hk, ha⟩, hb⟩, hd⟩ := hc
      exact ⟨d, f, k, rfl, h.symm, hk, ha, hb, hd.1, hd.2⟩
    · simp at h
  · simp at h

set_option hygiene false in
/-- Closes a `classify` equation that names another arm. -/
local macro "cls_close" : tactic =>
  `(tactic| first | contradiction | (simp at h; done) |
    (obtain ⟨-, -, hk₀⟩ := classifySovf_ok h; rcases hk₀ with ⟨-, -, -, hk₀⟩ | ⟨-, hk₀⟩ <;> simp at hk₀; done) |
    (obtain ⟨_, _, _, _, hk₀, _⟩ := classifyDivS_ok h; simp at hk₀; done) |
    (rcases classifySame_cases (Except.ok.inj h) with hk₁ | ⟨_, _, _, hk₁⟩ <;> simp at hk₁; done) |
    (rcases classifyNot_cases (Except.ok.inj h) with hk₁ | ⟨_, _, _, hk₁⟩ <;> simp at hk₁; done) |
    (rcases classifyBin_cases (Except.ok.inj h) with hk₁ | ⟨_, _, _, hk₁⟩ | ⟨_, _, _, _, _, hk₁⟩ <;>
      simp at hk₁; done) |
    (obtain ⟨hk₂, -⟩ := classifyOvfN_ok h; simp at hk₂; done) | (rcases classifyLoad_cases (Except.ok.inj h) with hk₄ | ⟨_, _, _, hk₄⟩ | ⟨_, _, hk₄⟩ | ⟨_, _, _, hk₄⟩ <;> simp at hk₄; done) | (rcases classifyTN_cases (Except.ok.inj h) with hk₅ | ⟨_, _, _, hk₅⟩ <;> simp at hk₅; done) | (rcases classifyStoreB_cases (Except.ok.inj h) with hk₆ | ⟨_, _, hk₆⟩ <;> simp at hk₆; done) | (rcases classifyBswap_cases (Except.ok.inj h) with hk₇ | ⟨_, _, _, hk₇⟩ <;> simp at hk₇; done) | (rcases classifyCtz_cases (Except.ok.inj h) with hk₈ | ⟨_, _, _, hk₈⟩ <;> simp at hk₈; done) | (rcases classifyScmp_cases (Except.ok.inj h) with hk₉ | ⟨_, _, _, hk₉⟩ | ⟨_, _, _, _, _, hk₉⟩ <;> simp at hk₉; done) | (obtain ⟨_, _, _, _, _, hk₃, _⟩ := classifyDiv_ok h; simp at hk₃; done) | (split at h <;> first | (simp at h; done) | (split at h <;> simp at h)) |
    (obtain ⟨fs₀, hk₀, -⟩ := classifyMk_ok h; simp at hk₀; done) |
    (obtain ⟨A₀, fs₀, F₀, -, -, -, -, -, -, hk₀⟩ := classifyExt_ok h
     rcases hk₀ with ⟨-, hk₀⟩ | ⟨-, hk₀⟩ <;> simp at hk₀; done) |
    (obtain ⟨-, hh⟩ := classifyOvf_eq h
     rcases hh with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ <;>
       first | (simp at h'; done) |
         (unfold mulRK at h'; split at h' <;> first | (simp at h'; done) | (split at h' <;> simp at h'))))

theorem classify_zext {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt} {d k : Nat} {x : Operand}
    (h : classify structs D s = .ok (.zext d k x)) :
    ∃ m, s.dsts = [(d, .int m)] ∧ s.inst = .base (.cast .zext x (.int m)) ∧ opBits D x = some k ∧
      (k = 1 ∨ narrow k = true) ∧ k < m ∧ (narrow m = true ∨ m = 256) := by
  unfold classify at h
  split at h
  · next d₀ m x₀ m' h1 h2 =>
    split at h
    · next k₀ hk =>
      split at h
      · next hc =>
        simp only [Except.ok.injEq, RK.zext.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hm, hk1⟩, hkm⟩, hm2⟩ := hc
        subst hm
        exact ⟨m, h1, h2, hk, hk1, hkm, hm2⟩
      · cls_close
    · cls_close
  all_goals cls_close

theorem classify_trunc {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt} {d n k : Nat} {x : Operand}
    (h : classify structs D s = .ok (.trunc d n k x)) :
    s.dsts = [(d, .int n)] ∧ s.inst = .base (.cast .trunc x (.int n)) ∧ opBits D x = some k ∧
      narrow n = true ∧ (narrow k = true ∨ k = 256) ∧ n < k := by
  unfold classify at h
  split at h
  · next d₀ m x₀ m' h1 h2 =>
    split at h
    · cls_close
    · cls_close
  · next d₀ n₀ x₀ n' h1 h2 =>
    split at h
    · next k₀ hk =>
      split at h
      · next hc =>
        simp only [Except.ok.injEq, RK.trunc.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨⟨hn, hn2⟩, hk1⟩, hlt⟩ := hc
        subst hn
        exact ⟨h1, h2, hk, hn2, hk1, hlt⟩
      · cls_close
    · cls_close
  all_goals cls_close

theorem classifyOvf_ne_inPlace {D : List (Nat × Ty)} {d f : Nat} {op : OvfOp} {a b : Operand}
    (h : classifyOvf D d f op a b = .ok .inPlace) : False := by
  obtain ⟨-, hh⟩ := classifyOvf_eq h
  rcases hh with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ <;> first | (simp at h'; done) |
    (unfold mulRK at h'; split at h' <;> first | (simp at h'; done) | (split at h' <;> simp at h'))

theorem classifyOvf_facts {D : List (Nat × Ty)} {d f : Nat} {op : OvfOp} {a b : Operand} {k : RK}
    (h : classifyOvf D d f op a b = .ok k) :
    opBits D a = some 256 ∧ opBits D b = some 256 ∧ a ≠ .var d ∧ b ≠ .var d := by
  have hc := (classifyOvf_eq h).1
  simp only [ovfOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2.1, hc.2.2⟩

theorem classifyOvf_ovf {D : List (Nat × Ty)} {d f : Nat} {op : OvfOp} {a b : Operand} {add : Bool}
    {d' f' : Nat} {a' b' : Operand} (h : classifyOvf D d f op a b = .ok (.ovf add d' f' a' b')) :
    d' = d ∧ f' = f ∧ a' = a ∧ b' = b ∧
      ((op = .uaddo ∧ add = true) ∨ (op = .usubo ∧ add = false)) := by
  obtain ⟨-, hh⟩ := classifyOvf_eq h
  rcases hh with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · simp only [RK.ovf.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
    exact ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · simp only [RK.ovf.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
    exact ⟨rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  · rcases mulRK_cases d f a b with ⟨_, _, h''⟩ | h'' <;> simp [h''] at h'

theorem classifyOvf_mulo {D : List (Nat × Ty)} {d f : Nat} {op : OvfOp} {a b : Operand}
    {d' f' : Nat} {a' b' : Operand} (h : classifyOvf D d f op a b = .ok (.mulo d' f' a' b')) :
    d' = d ∧ f' = f ∧ a' = a ∧ b' = b ∧ op = .umulo := by
  obtain ⟨-, hh⟩ := classifyOvf_eq h
  rcases hh with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · simp at h'
  · simp at h'
  · rcases mulRK_cases d f a b with ⟨_, _, h''⟩ | h''
    · simp [h''] at h'
    · rw [h''] at h'
      simp only [RK.mulo.injEq] at h'
      exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2, rfl⟩

theorem classifyOvf_mulp {D : List (Nat × Ty)} {d f : Nat} {op : OvfOp} {a b : Operand}
    {d' f' : Nat} {x : Operand} {k : Nat} (h : classifyOvf D d f op a b = .ok (.mulp d' f' x k)) :
    d' = d ∧ f' = f ∧ op = .umulo ∧
      ((pow2Imm b = some k ∧ x = a) ∨ (pow2Imm b = none ∧ pow2Imm a = some k ∧ x = b)) := by
  obtain ⟨-, hh⟩ := classifyOvf_eq h
  rcases hh with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · simp at h'
  · simp at h'
  · refine ⟨?_, ?_, rfl, ?_⟩
    · unfold mulRK at h'; rcases hb : pow2Imm b <;> simp only [hb] at h' <;>
        rcases ha : pow2Imm a <;> simp_all
    · unfold mulRK at h'; rcases hb : pow2Imm b <;> simp only [hb] at h' <;>
        rcases ha : pow2Imm a <;> simp_all
    · unfold mulRK at h'
      rcases hb : pow2Imm b with _ | kb <;> simp only [hb] at h'
      · rcases ha : pow2Imm a with _ | ka <;> simp only [ha] at h'
        · simp at h'
        · simp only [RK.mulp.injEq] at h'
          obtain ⟨-, -, rfl, rfl⟩ := h'
          exact .inr ⟨rfl, rfl, rfl⟩
      · simp only [RK.mulp.injEq] at h'
        obtain ⟨-, -, rfl, rfl⟩ := h'
        exact .inl ⟨rfl, rfl⟩

theorem classify_ovf_arm {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt} {k : RK} (h : classify structs D s = .ok k)
    (hk : (∃ add d f a b, k = .ovf add d f a b) ∨ (∃ d f a b, k = .mulo d f a b) ∨
      ∃ d f x j, k = .mulp d f x j) :
    ∃ d f op a b, s.dsts = [(d, .int 256), (f, .int 1)] ∧ s.inst = .base (.ovf op a b) ∧
      classifyOvf D d f op a b = .ok k := by
  rcases hk with ⟨add, d, f, a, b, rfl⟩ | ⟨d, f, a, b, rfl⟩ | ⟨d, f, x, j, rfl⟩ <;>
  · unfold classify at h
    split at h
    · next d₀ m x₀ m' h1 h2 =>
      split at h
      · cls_close
      · cls_close
    · next d₀ n₀ x₀ n' h1 h2 =>
      split at h
      · cls_close
      · cls_close
    · cls_close
    · cls_close
    · next d₀ f₀ op a₀ b₀ _ _ h1 h2 => exact ⟨d₀, f₀, op, a₀, b₀, h1, h2, h⟩
    all_goals cls_close

theorem classify_ovf {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt} {add : Bool} {d f : Nat} {a b : Operand}
    (h : classify structs D s = .ok (.ovf add d f a b)) :
    ∃ op, s.dsts = [(d, .int 256), (f, .int 1)] ∧ s.inst = .base (.ovf op a b) ∧
      ((op = .uaddo ∧ add = true) ∨ (op = .usubo ∧ add = false)) ∧ opBits D a = some 256 ∧
      opBits D b = some 256 ∧ a ≠ .var d ∧ b ≠ .var d := by
  obtain ⟨d₀, f₀, op, a₀, b₀, h1, h2, hc⟩ := classify_ovf_arm h (.inl ⟨_, _, _, _, _, rfl⟩)
  obtain ⟨rfl, rfl, rfl, rfl, hop⟩ := classifyOvf_ovf hc
  obtain ⟨ha, hb, had, hbd⟩ := classifyOvf_facts hc
  exact ⟨op, h1, h2, hop, ha, hb, had, hbd⟩

theorem classify_mulo {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt} {d f : Nat} {a b : Operand}
    (h : classify structs D s = .ok (.mulo d f a b)) :
    s.dsts = [(d, .int 256), (f, .int 1)] ∧ s.inst = .base (.ovf .umulo a b) ∧
      opBits D a = some 256 ∧ opBits D b = some 256 ∧ a ≠ .var d ∧ b ≠ .var d := by
  obtain ⟨d₀, f₀, op, a₀, b₀, h1, h2, hc⟩ := classify_ovf_arm h (.inr (.inl ⟨_, _, _, _, rfl⟩))
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := classifyOvf_mulo hc
  obtain ⟨ha, hb, had, hbd⟩ := classifyOvf_facts hc
  exact ⟨h1, h2, ha, hb, had, hbd⟩

theorem classify_mulp {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt} {d f : Nat} {x : Operand} {k : Nat}
    (h : classify structs D s = .ok (.mulp d f x k)) :
    ∃ a b, s.dsts = [(d, .int 256), (f, .int 1)] ∧ s.inst = .base (.ovf .umulo a b) ∧
      opBits D a = some 256 ∧ opBits D b = some 256 ∧ a ≠ .var d ∧ b ≠ .var d ∧
      ((pow2Imm b = some k ∧ x = a) ∨ (pow2Imm b = none ∧ pow2Imm a = some k ∧ x = b)) := by
  obtain ⟨d₀, f₀, op, a₀, b₀, h1, h2, hc⟩ := classify_ovf_arm h (.inr (.inr ⟨_, _, _, _, rfl⟩))
  obtain ⟨rfl, rfl, rfl, hx⟩ := classifyOvf_mulp hc
  obtain ⟨ha, hb, had, hbd⟩ := classifyOvf_facts hc
  exact ⟨a₀, b₀, h1, h2, ha, hb, had, hbd, hx⟩

/-- `classify` never gives `mulpZ`: the fold of `bodyOk` does. -/
theorem classify_ne_mulpZ {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d f k : Nat} {x : Operand} (h : classify structs D s = .ok (.mulpZ d f x k)) : False := by
  unfold classify at h
  split at h <;> first | cls_close | (simp at h; done)

theorem classify_divOvf_cases {structs : List (String × List Ty)} {D : List (Nat × Ty)} {ds : List (Nat × Ty)}
    {op : DivOvfOp} {a b : Operand} {k : RK} (h : classify structs D ⟨ds, .divOvf op a b⟩ = .ok k) :
    (∃ d f kk, k = .udivo d f kk a b) ∨ ∃ d f kk, k = .sdivoN d f kk a b := by
  cases op with
  | udivo =>
    have : classify structs D ⟨ds, .divOvf .udivo a b⟩ = classifyDiv D ds .udivo a b := by simp [classify]
    rw [this] at h
    obtain ⟨d, f, kk, -, -, hr, -⟩ := classifyDiv_ok h
    exact .inl ⟨d, f, kk, hr⟩
  | sdivo =>
    have : classify structs D ⟨ds, .divOvf .sdivo a b⟩ = classifyDivS D ds a b := by simp [classify]
    rw [this] at h
    obtain ⟨d, f, kk, -, hr, -⟩ := classifyDivS_ok h
    exact .inr ⟨d, f, kk, hr⟩

theorem classify_udivo {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d f k : Nat} {a b : Operand} (h : classify structs D s = .ok (.udivo d f k a b)) :
    s.dsts = [(d, .int k), (f, .int 1)] ∧ s.inst = .divOvf .udivo a b ∧ (k = 256 ∨ narrow k = true) ∧
      opBits D a = some k ∧ opBits D b = some k ∧ a ≠ .var d ∧ b ≠ .var d := by
  obtain ⟨ds, inst⟩ := s
  cases inst with
  | divOvf op a₀ b₀ =>
    rcases classify_divOvf_cases h with ⟨d₀, f₀, k₀, hr⟩ | ⟨_, _, _, hr⟩
    · have : classify structs D ⟨ds, .divOvf op a₀ b₀⟩ = classifyDiv D ds op a₀ b₀ ∨ op = .sdivo := by
        cases op <;> simp [classify]
      rcases this with this | rfl
      · rw [this] at h
        obtain ⟨d₁, f₁, k₁, rfl, hop, hr₁, hk, ha, hb, had, hbd⟩ := classifyDiv_ok h
        subst hop
        simp only [RK.udivo.injEq] at hr₁
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr₁
        exact ⟨rfl, rfl, hk, ha, hb, had, hbd⟩
      · have : classify structs D ⟨ds, .divOvf .sdivo a₀ b₀⟩ = classifyDivS D ds a₀ b₀ := by simp [classify]
        rw [this] at h
        obtain ⟨_, _, _, _, hr₂, _⟩ := classifyDivS_ok h
        simp at hr₂
    · simp at hr
  | base j =>
    unfold classify at h
    split at h <;> cls_close
  | gep _ _ _ => rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
  | mloadBytes _ _ => rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
  | truncNuw x₀ ty₀ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
    rcases classifyTN_cases h with h' | ⟨_, _, _, h'⟩ <;> simp at h'
  | aggMake ty₀ args₀ =>
    rcases ds with _ | ⟨⟨d₀, dty⟩, _ | ⟨_, _⟩⟩
    · simp [classify] at h
    · have : classify structs D ⟨[(d₀, dty)], .aggMake ty₀ args₀⟩ =
          classifyMk structs D d₀ dty ty₀ args₀ := by simp [classify]
      rw [this] at h
      obtain ⟨fs', hk, -⟩ := classifyMk_ok h
      simp at hk
    · simp [classify] at h
  | extractConst a₀ k₀ =>
    rcases ds with _ | ⟨⟨d₀, F₀⟩, _ | ⟨_, _⟩⟩
    · simp [classify] at h
    · cases a₀ with
      | var x =>
        have : classify structs D ⟨[(d₀, F₀)], .extractConst (.var x) k₀⟩ =
            classifyExt structs D d₀ F₀ x k₀ := by simp [classify]
        rw [this] at h
        obtain ⟨A₀, fs₀, F₁, -, -, -, -, -, -, hk⟩ := classifyExt_ok h
        rcases hk with ⟨-, hk⟩ | ⟨-, hk⟩ <;> simp at hk
      | imm n c => simp [classify] at h
    · simp [classify] at h
  | bswap a₀ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
    rcases classifyBswap_cases h with h' | ⟨_, _, _, h'⟩ <;> simp at h'
  | objAlloc _ | objProj _ _ _ | objIndex _ _ _ | objLoad _ _ | objStore _ _ _ | objStoreV _ _ _
  | objMaterializeStack _ _
  | enumMake _ _ _ | enumTag _ | enumIsVariant _ _ | enumAssertVariant _ _ | enumExtract _ _ _
  | enumGetTag _ _ | enumAssertVariantRef _ _ _ | enumProj _ _ _ _
  | constRef _ _ | constProj _ _ _ | constIndex _ _ _ | constLoad _ _ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h

theorem classify_mkAgg {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d : Nat} {ty : Ty} {args : List AggArg} {fs : List Ty}
    (h : classify structs D s = .ok (.mkAgg d ty args fs)) :
    s.dsts = [(d, ty)] ∧ s.inst = .aggMake ty args ∧ ty.fieldTys structs = some fs ∧
      Ty.value ty = false ∧ Ty.hType structs sizeFuel ty = true ∧ args.length = fs.length ∧
      ∀ a ∈ args.zip fs, ArgOk D a.1 a.2 := by
  obtain ⟨ds, inst⟩ := s
  cases inst with
  | aggMake ty₀ args₀ =>
    rcases ds with _ | ⟨⟨d₀, dty⟩, _ | ⟨_, _⟩⟩
    · simp [classify] at h
    · have : classify structs D ⟨[(d₀, dty)], .aggMake ty₀ args₀⟩ =
          classifyMk structs D d₀ dty ty₀ args₀ := by simp [classify]
      rw [this] at h
      obtain ⟨fs', hk, hfs, hd, hv, hh, hl, hall⟩ := classifyMk_ok h
      simp only [RK.mkAgg.injEq] at hk
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
      subst hd
      exact ⟨rfl, rfl, hfs, hv, hh, hl, hall⟩
    · simp [classify] at h
  | base j =>
    unfold classify at h
    split at h <;> cls_close
  | gep _ _ _ => rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
  | mloadBytes _ _ => rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
  | truncNuw x₀ ty₀ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
    rcases classifyTN_cases h with h' | ⟨_, _, _, h'⟩ <;> simp at h'
  | divOvf op a b =>
    rcases classify_divOvf_cases h with ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩ <;> simp at hr
  | bswap a₀ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
    rcases classifyBswap_cases h with h' | ⟨_, _, _, h'⟩ <;> simp at h'
  | objAlloc _ | objProj _ _ _ | objIndex _ _ _ | objLoad _ _ | objStore _ _ _ | objStoreV _ _ _
  | objMaterializeStack _ _
  | enumMake _ _ _ | enumTag _ | enumIsVariant _ _ | enumAssertVariant _ _ | enumExtract _ _ _
  | enumGetTag _ _ | enumAssertVariantRef _ _ _ | enumProj _ _ _ _
  | constRef _ _ | constProj _ _ _ | constIndex _ _ _ | constLoad _ _ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
  | extractConst a k =>
    rcases ds with _ | ⟨⟨d₀, F₀⟩, _ | ⟨_, _⟩⟩
    · simp [classify] at h
    · cases a with
      | var x =>
        have : classify structs D ⟨[(d₀, F₀)], .extractConst (.var x) k⟩ =
            classifyExt structs D d₀ F₀ x k := by simp [classify]
        rw [this] at h
        obtain ⟨A₀, fs₀, F₁, -, -, -, -, -, -, hk⟩ := classifyExt_ok h
        rcases hk with ⟨-, hk⟩ | ⟨-, hk⟩ <;> simp at hk
      | imm n c => simp [classify] at h
    · simp [classify] at h

theorem classify_ext {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d j : Nat} {F : Ty} {a : Operand} (h : classify structs D s = .ok (.ext d F a j)) :
    ∃ x, a = .var x ∧ s.dsts = [(d, F)] ∧ s.inst = .extractConst (.var x) j ∧
      ∃ A fs F', D.lookup x = some A ∧ A.fieldTys structs = some fs ∧ fs[j]? = some F' ∧
        compat structs F F' = true ∧ F' ≠ .int 1 := by
  obtain ⟨ds, inst⟩ := s
  cases inst with
  | extractConst a₀ k =>
    rcases ds with _ | ⟨⟨d₀, F₀⟩, _ | ⟨_, _⟩⟩
    · simp [classify] at h
    · cases a₀ with
      | var x =>
        have : classify structs D ⟨[(d₀, F₀)], .extractConst (.var x) k⟩ =
            classifyExt structs D d₀ F₀ x k := by simp [classify]
        rw [this] at h
        obtain ⟨A₀, fs₀, F₁, hl, hfs, -, -, hj, hc, hk⟩ := classifyExt_ok h
        rcases hk with ⟨-, hk⟩ | ⟨hn, hk⟩
        · simp at hk
        · simp only [RK.ext.injEq] at hk
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
          exact ⟨x, rfl, rfl, rfl, A₀, fs₀, F₁, hl, hfs, hj, hc, hn⟩
      | imm n c => simp [classify] at h
    · simp [classify] at h
  | base j =>
    unfold classify at h
    split at h <;> cls_close
  | gep _ _ _ => rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
  | mloadBytes _ _ => rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
  | truncNuw x₀ ty₀ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
    rcases classifyTN_cases h with h' | ⟨_, _, _, h'⟩ <;> simp at h'
  | divOvf op a b =>
    rcases classify_divOvf_cases h with ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩ <;> simp at hr
  | bswap a₀ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
    rcases classifyBswap_cases h with h' | ⟨_, _, _, h'⟩ <;> simp at h'
  | objAlloc _ | objProj _ _ _ | objIndex _ _ _ | objLoad _ _ | objStore _ _ _ | objStoreV _ _ _
  | objMaterializeStack _ _
  | enumMake _ _ _ | enumTag _ | enumIsVariant _ _ | enumAssertVariant _ _ | enumExtract _ _ _
  | enumGetTag _ _ | enumAssertVariantRef _ _ _ | enumProj _ _ _ _
  | constRef _ _ | constProj _ _ _ | constIndex _ _ _ | constLoad _ _ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
  | aggMake ty₀ args₀ =>
    rcases ds with _ | ⟨⟨d₀, dty⟩, _ | ⟨_, _⟩⟩
    · simp [classify] at h
    · have : classify structs D ⟨[(d₀, dty)], .aggMake ty₀ args₀⟩ =
          classifyMk structs D d₀ dty ty₀ args₀ := by simp [classify]
      rw [this] at h
      obtain ⟨fs', hk, -⟩ := classifyMk_ok h
      simp at hk
    · simp [classify] at h

theorem classify_extB {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d j : Nat} {a : Operand} (h : classify structs D s = .ok (.extB d a j)) :
    ∃ x, a = .var x ∧ s.dsts = [(d, .int 1)] ∧ s.inst = .extractConst (.var x) j ∧
      ∃ A fs, D.lookup x = some A ∧ A.fieldTys structs = some fs ∧ fs[j]? = some (.int 1) := by
  obtain ⟨ds, inst⟩ := s
  cases inst with
  | extractConst a₀ k =>
    rcases ds with _ | ⟨⟨d₀, F₀⟩, _ | ⟨_, _⟩⟩
    · simp [classify] at h
    · cases a₀ with
      | var x =>
        have : classify structs D ⟨[(d₀, F₀)], .extractConst (.var x) k⟩ =
            classifyExt structs D d₀ F₀ x k := by simp [classify]
        rw [this] at h
        obtain ⟨A₀, fs₀, F₁, hl, hfs, -, -, hj, hc, hk⟩ := classifyExt_ok h
        rcases hk with ⟨h1, hk⟩ | ⟨-, hk⟩
        · simp only [RK.extB.injEq] at hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          subst h1
          have hF₀ : F₀ = .int 1 := by
            unfold compat at hc
            cases F₀ with
            | int n =>
              by_cases hn : n ∈ widths
              · simp [Ty.value, Ty.bits, hn] at hc
                rw [hc.2]
              · simp [Ty.value, hn] at hc
                rw [hc.1]
            | ptr _ => simp [Ty.value, Ty.bits] at hc
            | _ => simp [Ty.value] at hc
          subst hF₀
          exact ⟨x, rfl, rfl, rfl, A₀, fs₀, hl, hfs, hj⟩
        · simp at hk
      | imm n c => simp [classify] at h
    · simp [classify] at h
  | base j =>
    unfold classify at h
    split at h <;> cls_close
  | gep _ _ _ => rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
  | mloadBytes _ _ => rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
  | truncNuw x₀ ty₀ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
    rcases classifyTN_cases h with h' | ⟨_, _, _, h'⟩ <;> simp at h'
  | divOvf op a b =>
    rcases classify_divOvf_cases h with ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩ <;> simp at hr
  | bswap a₀ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
    rcases classifyBswap_cases h with h' | ⟨_, _, _, h'⟩ <;> simp at h'
  | objAlloc _ | objProj _ _ _ | objIndex _ _ _ | objLoad _ _ | objStore _ _ _ | objStoreV _ _ _
  | objMaterializeStack _ _
  | enumMake _ _ _ | enumTag _ | enumIsVariant _ _ | enumAssertVariant _ _ | enumExtract _ _ _
  | enumGetTag _ _ | enumAssertVariantRef _ _ _ | enumProj _ _ _ _
  | constRef _ _ | constProj _ _ _ | constIndex _ _ _ | constLoad _ _ =>
    rcases ds with _ | ⟨⟨d₀, τ₀⟩, _ | ⟨_, _⟩⟩ <;> simp [classify, classifySame, sameOk] at h
  | aggMake ty₀ args₀ =>
    rcases ds with _ | ⟨⟨d₀, dty⟩, _ | ⟨_, _⟩⟩
    · simp [classify] at h
    · have : classify structs D ⟨[(d₀, dty)], .aggMake ty₀ args₀⟩ =
          classifyMk structs D d₀ dty ty₀ args₀ := by simp [classify]
      rw [this] at h
      obtain ⟨fs', hk, -⟩ := classifyMk_ok h
      simp at hk
    · simp [classify] at h

theorem classify_same {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d : Nat} {τ : Ty} {i : HInst} (h : classify structs D s = .ok (.same d τ i)) :
    s.dsts = [(d, τ)] ∧ s.inst = i ∧ sameOk D τ i = true := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (obtain ⟨hs, h1, h2, h3⟩ := classifySame_ok (Except.ok.inj h)
       subst h1 h2 h3
       simp_all)
    | (obtain ⟨hs, h1, h2, h3⟩ := classifyBin_same (Except.ok.inj h)
       subst h1 h2 h3
       simp_all)
    | (obtain ⟨hs, h1, h2, h3⟩ := classifyLoad_same (Except.ok.inj h)
       subst h1 h2 h3
       simp_all)
    | (obtain ⟨hs, h1, h2, h3⟩ := classifyScmp_same (Except.ok.inj h)
       subst h1 h2 h3
       simp_all)
    | (simp at h; done)

theorem classify_scmpN {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d k : Nat} {op : CmpOp} {a b : Operand} (h : classify structs D s = .ok (.scmpN d k op a b)) :
    ∃ τ, s.dsts = [(d, τ)] ∧ s.inst = .base (.cmp op a b) ∧ scmpOk D τ op a b = some k := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (obtain ⟨h1, h2, h3, h4, h5⟩ := classifyScmp_ok (Except.ok.inj h)
       subst h1 h2 h3 h4
       simp_all)
    | (simp at h; done)

theorem classify_codeLoad {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d : Nat} {off : Operand} (h : classify structs D s = .ok (.codeLoad d off)) :
    s.dsts = [(d, .int 256)] ∧ s.inst = .base (.evm .codeLoad [off]) ∧ opBits D off = some 256 := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (rename_i d₀ off₀ h1 h2
       split at h
       · next hc =>
         simp only [Except.ok.injEq, RK.codeLoad.injEq] at h
         obtain ⟨rfl, rfl⟩ := h
         simp only [beq_iff_eq] at hc
         exact ⟨h1, h2, hc⟩
       · simp at h)
    | (simp at h; done)

theorem classify_ctzW {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d k : Nat} {a : Operand} (h : classify structs D s = .ok (.ctzW d k a)) :
    s.dsts = [(d, .int k)] ∧ s.inst = .base (.ctz a) ∧ opBits D a = some k ∧
      (narrow k = true ∨ k = 256) ∧ a ≠ .var d := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (obtain ⟨h1, h2, h3, h4, h5, h6⟩ := classifyCtz_ok (Except.ok.inj h)
       subst h1 h2 h3
       simp_all)
    | (simp at h; done)

theorem classify_bswapN {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d k : Nat} {a : Operand} (h : classify structs D s = .ok (.bswapN d k a)) :
    s.dsts = [(d, .int k)] ∧ s.inst = .bswap a ∧ opBits D a = some k ∧
      (k = 16 ∨ k = 32 ∨ k = 64 ∨ k = 128) ∧ a ≠ .var d := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (obtain ⟨h1, h2, h3, h4, h5, h6⟩ := classifyBswap_ok (Except.ok.inj h)
       subst h1 h2 h3
       simp_all)
    | (simp at h; done)

theorem classify_storeB {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {a x : Operand} (h : classify structs D s = .ok (.storeB a x)) :
    s.dsts = [] ∧ s.inst = .base (.mstore a x (.int 1)) ∧ opBits D a = some 256 ∧
      opBits D x = some 1 := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (obtain ⟨h1, h2, h3, h4⟩ := classifyStoreB_ok (Except.ok.inj h)
       subst h1 h2
       simp_all)
    | (simp at h; done)

theorem classify_loadB {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d : Nat} {a : Operand} (h : classify structs D s = .ok (.loadB d a)) :
    s.dsts = [(d, .int 1)] ∧ s.inst = .base (.mload a (.int 1)) ∧ opBits D a = some 256 := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (obtain ⟨h1, h2, h3, h4, h5⟩ := classifyLoad_loadB (Except.ok.inj h)
       subst h1 h2 h3 h4
       simp_all)
    | (simp at h; done)

theorem classify_loadAgg {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d : Nat} {ty : Ty} {a : Operand} (h : classify structs D s = .ok (.loadAgg d ty a)) :
    s.dsts = [(d, ty)] ∧ s.inst = .base (.mload a ty) ∧ Ty.value ty = false ∧
      opBits D a = some 256 ∧ Ty.hType structs sizeFuel ty = true := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := classifyLoad_agg (Except.ok.inj h)
       subst h1 h2 h3 h4
       simp_all)
    | (simp at h; done)

theorem classify_truncNuw {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d n : Nat} {x : Operand} (h : classify structs D s = .ok (.truncNuw d n x)) :
    s.dsts = [(d, .int n)] ∧ s.inst = .truncNuw x (.int n) ∧ narrow n = true ∧
      opBits D x = some 256 := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (obtain ⟨h1, h2, h3, h4, h5, h6⟩ := classifyTN_ok (Except.ok.inj h)
       subst h1 h2 h3 h4
       simp_all)
    | (simp at h; done)

theorem classify_notN {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d n : Nat} {a : Operand} (h : classify structs D s = .ok (.notN d n a)) :
    ∃ τ, s.dsts = [(d, τ)] ∧ s.inst = .base (.not a) ∧ notOk D τ a = some n := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (obtain ⟨h1, h2, h3⟩ := classifyNot_ok (Except.ok.inj h)
       subst h1 h2
       simp_all)
    | (simp at h; done)

theorem classify_arithN {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d k : Nat} {op : BinOp} {a b : Operand} (h : classify structs D s = .ok (.arithN d k op a b)) :
    ∃ τ, s.dsts = [(d, τ)] ∧ s.inst = .base (.bin op a b) ∧ arithOk D τ op a b = some k := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (obtain ⟨h1, h2, h3, h4, h5⟩ := classifyBin_arithN (Except.ok.inj h)
       subst h1 h2 h3 h4
       simp_all)
    | (simp at h; done)

theorem classify_sext {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d k m : Nat} {a : Operand} (h : classify structs D s = .ok (.sext d k m a)) :
    s.dsts = [(d, .int m)] ∧ s.inst = .base (.cast .sext a (.int m)) ∧ opBits D a = some k ∧
      narrow k = true ∧ (narrow m = true ∨ m = 256) ∧ k < m := by
  unfold classify at h
  split at h
  all_goals (first | (cls_close; done) | skip)
  next d₀ m₀ x₀ m' h1 h2 =>
    split at h
    · next k₀ hk =>
      split at h
      · next hc =>
        simp only [Except.ok.injEq, RK.sext.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hm, hkn⟩, hm2⟩, hkm⟩ := hc
        subst hm
        exact ⟨h1, h2, hk, hkn, hm2, hkm⟩
      · simp at h
    · simp at h

theorem classify_ovfN {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {op : OvfOp} {d f k : Nat} {a b : Operand} (h : classify structs D s = .ok (.ovfN op d f k a b)) :
    s.dsts = [(d, .int k), (f, .int 1)] ∧ s.inst = .base (.ovf op a b) ∧ narrow k = true ∧
      opBits D a = some k ∧ opBits D b = some k ∧ a ≠ .var d ∧ b ≠ .var d ∧
      (op = .uaddo ∨ op = .usubo ∨ op = .umulo) := by
  unfold classify at h
  split at h
  all_goals (first | (cls_close; done) | skip)
  rename_i h1 h2
  · obtain ⟨hr, rest⟩ := classifyOvfN_ok h
    simp only [RK.ovfN.injEq] at hr
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr
    exact ⟨h1, h2, rest⟩

theorem classify_sovfN {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {add : Bool} {d f k : Nat} {a b : Operand} (h : classify structs D s = .ok (.sovfN add d f k a b)) :
    ∃ op, s.dsts = [(d, .int k), (f, .int 1)] ∧ s.inst = .base (.ovf op a b) ∧
      ((op = .saddo ∧ add = true) ∨ (op = .ssubo ∧ add = false)) ∧ narrow k = true ∧
      opBits D a = some k ∧ opBits D b = some k := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (rename_i d₀ k₀ f₀ a₀ b₀ h1 h2
       obtain ⟨ha, hb, hh⟩ := classifySovf_ok h
       rcases hh with ⟨-, -, -, hr⟩ | ⟨hn, hr⟩
       · simp at hr
       · simp only [RK.sovfN.injEq] at hr
         obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr
         first
           | exact ⟨.saddo, h1, h2, .inl ⟨rfl, rfl⟩, hn, ha, hb⟩
           | exact ⟨.ssubo, h1, h2, .inr ⟨rfl, rfl⟩, hn, ha, hb⟩)
    | (simp at h; done)

theorem classify_sovf {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {add : Bool} {d f : Nat} {a b : Operand} (h : classify structs D s = .ok (.sovf add d f a b)) :
    ∃ op, s.dsts = [(d, .int 256), (f, .int 1)] ∧ s.inst = .base (.ovf op a b) ∧
      ((op = .saddo ∧ add = true) ∨ (op = .ssubo ∧ add = false)) ∧ opBits D a = some 256 ∧
      opBits D b = some 256 ∧ a ≠ .var d ∧ b ≠ .var d := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (rename_i d₀ k₀ f₀ a₀ b₀ h1 h2
       obtain ⟨ha, hb, hh⟩ := classifySovf_ok h
       rcases hh with ⟨hk, had, hbd, hr⟩ | ⟨-, hr⟩
       · simp only [RK.sovf.injEq] at hr
         obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr
         subst hk
         first
           | exact ⟨.saddo, h1, h2, .inl ⟨rfl, rfl⟩, ha, hb, had, hbd⟩
           | exact ⟨.ssubo, h1, h2, .inr ⟨rfl, rfl⟩, ha, hb, had, hbd⟩
       · simp at hr)
    | (simp at h; done)

theorem classify_sdivoN {structs : List (String × List Ty)} {D : List (Nat × Ty)} {s : HStmt}
    {d f k : Nat} {a b : Operand} (h : classify structs D s = .ok (.sdivoN d f k a b)) :
    s.dsts = [(d, .int k), (f, .int 1)] ∧ s.inst = .divOvf .sdivo a b ∧ narrow k = true ∧
      opBits D a = some k ∧ opBits D b = some k ∧ a ≠ .var d ∧ b ≠ .var d := by
  unfold classify at h
  split at h <;> first
    | cls_close
    | (rename_i a₀ b₀ h2
       obtain ⟨d₁, f₁, k₁, hds, hr, hn, ha, hb, had, hbd⟩ := classifyDivS_ok h
       simp only [RK.sdivoN.injEq] at hr
       obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr
       exact ⟨hds, h2, hn, ha, hb, had, hbd⟩)
    | (simp at h; done)

end Fe.Sonatina.Stage3.Place.EvmLeg
