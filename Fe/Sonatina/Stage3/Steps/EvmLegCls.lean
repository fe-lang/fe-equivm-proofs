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

set_option hygiene false in
/-- Closes a `classify` equation that names another arm. -/
local macro "cls_close" : tactic =>
  `(tactic| first | (simp at h; done) | (split at h <;> first | (simp at h; done) | (split at h <;> simp at h)) |
    (obtain ⟨-, hh⟩ := classifyOvf_eq h
     rcases hh with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ <;>
       first | (simp at h'; done) |
         (unfold mulRK at h'; split at h' <;> first | (simp at h'; done) | (split at h' <;> simp at h'))))

theorem classify_zext {D : List (Nat × Ty)} {s : HStmt} {d k : Nat} {x : Operand}
    (h : classify D s = .ok (.zext d k x)) :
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

theorem classify_trunc {D : List (Nat × Ty)} {s : HStmt} {d n k : Nat} {x : Operand}
    (h : classify D s = .ok (.trunc d n k x)) :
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

theorem classify_ovf_arm {D : List (Nat × Ty)} {s : HStmt} {k : RK} (h : classify D s = .ok k)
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
    · next d₀ f₀ op a₀ b₀ h1 h2 => exact ⟨d₀, f₀, op, a₀, b₀, h1, h2, h⟩
    all_goals cls_close

theorem classify_ovf {D : List (Nat × Ty)} {s : HStmt} {add : Bool} {d f : Nat} {a b : Operand}
    (h : classify D s = .ok (.ovf add d f a b)) :
    ∃ op, s.dsts = [(d, .int 256), (f, .int 1)] ∧ s.inst = .base (.ovf op a b) ∧
      ((op = .uaddo ∧ add = true) ∨ (op = .usubo ∧ add = false)) ∧ opBits D a = some 256 ∧
      opBits D b = some 256 ∧ a ≠ .var d ∧ b ≠ .var d := by
  obtain ⟨d₀, f₀, op, a₀, b₀, h1, h2, hc⟩ := classify_ovf_arm h (.inl ⟨_, _, _, _, _, rfl⟩)
  obtain ⟨rfl, rfl, rfl, rfl, hop⟩ := classifyOvf_ovf hc
  obtain ⟨ha, hb, had, hbd⟩ := classifyOvf_facts hc
  exact ⟨op, h1, h2, hop, ha, hb, had, hbd⟩

theorem classify_mulo {D : List (Nat × Ty)} {s : HStmt} {d f : Nat} {a b : Operand}
    (h : classify D s = .ok (.mulo d f a b)) :
    s.dsts = [(d, .int 256), (f, .int 1)] ∧ s.inst = .base (.ovf .umulo a b) ∧
      opBits D a = some 256 ∧ opBits D b = some 256 ∧ a ≠ .var d ∧ b ≠ .var d := by
  obtain ⟨d₀, f₀, op, a₀, b₀, h1, h2, hc⟩ := classify_ovf_arm h (.inr (.inl ⟨_, _, _, _, rfl⟩))
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := classifyOvf_mulo hc
  obtain ⟨ha, hb, had, hbd⟩ := classifyOvf_facts hc
  exact ⟨h1, h2, ha, hb, had, hbd⟩

theorem classify_mulp {D : List (Nat × Ty)} {s : HStmt} {d f : Nat} {x : Operand} {k : Nat}
    (h : classify D s = .ok (.mulp d f x k)) :
    ∃ a b, s.dsts = [(d, .int 256), (f, .int 1)] ∧ s.inst = .base (.ovf .umulo a b) ∧
      opBits D a = some 256 ∧ opBits D b = some 256 ∧ a ≠ .var d ∧ b ≠ .var d ∧
      ((pow2Imm b = some k ∧ x = a) ∨ (pow2Imm b = none ∧ pow2Imm a = some k ∧ x = b)) := by
  obtain ⟨d₀, f₀, op, a₀, b₀, h1, h2, hc⟩ := classify_ovf_arm h (.inr (.inr ⟨_, _, _, _, rfl⟩))
  obtain ⟨rfl, rfl, rfl, hx⟩ := classifyOvf_mulp hc
  obtain ⟨ha, hb, had, hbd⟩ := classifyOvf_facts hc
  exact ⟨a₀, b₀, h1, h2, ha, hb, had, hbd, hx⟩

theorem classify_inplace_cases {D : List (Nat × Ty)} {s : HStmt} (h : classify D s = .ok .inPlace) :
    (∀ x t, s.inst ≠ .base (.cast .zext x t)) ∧ (∀ x t, s.inst ≠ .base (.cast .trunc x t)) ∧
      ∀ op a b, s.inst ≠ .base (.ovf op a b) := by
  obtain ⟨ds, i⟩ := s
  refine ⟨fun x t hi => ?_, fun x t hi => ?_, fun op a b hi => ?_⟩ <;> simp only at hi <;> subst hi <;>
    unfold classify at h <;> split at h <;>
    first | (exact (classifyOvf_ne_inPlace h).elim) | (simp at h; done) |
      (split at h <;> first | (simp at h; done) | (split at h <;> simp at h)) |
      (rename_i _ _ h1 _ _ _ _ _; exact h1 _ _ rfl) | (rename_i _ _ _ h2 _ _ _ _; exact h2 _ _ rfl) |
      (rename_i _ _ _ _ h3 _ _ _; exact h3 _ _ _ rfl)

end Fe.Sonatina.Stage3.Place.EvmLeg
