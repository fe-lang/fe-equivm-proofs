import Fe.Sonatina.Steps.Oracle

/-!
# Runs that leave the world as they found it

`QuietM x`: every result of `x` is an `ok` in the world it started from (operand evaluation, `bind`,
`enter`).  `OkQ x P`: every `ok` result of `x` is in the world it started from and satisfies `P`
(terminators, whose exits change the world).
-/

namespace Fe.Sonatina

open Ethereum Fe Fe.EVM Fe.Sonatina.Steps

/-! ## Computations that only bind -/

/-- `x` ends only by returning, in the world it started from. -/
def QuietM {α : Type} (x : FeM α) : Prop := ∀ I w r, x.exec I w = some r → ∃ a, r = .ok (a, w)

theorem QuietM.world {α : Type} {x : FeM α} (hx : QuietM x) {I : ExecutionEnv} {w w' : World}
    {a : α} (h : x.exec I w = some (.ok (a, w'))) : w' = w := by
  obtain ⟨b, hb⟩ := hx I w _ h
  simp only [Except.ok.injEq, Prod.mk.injEq] at hb
  exact hb.2

theorem QuietM.pure {α : Type} (a : α) : QuietM (Pure.pure a : FeM α) := fun _ _ _ h => by
  simp only [Fe.M.exec_pure, Option.some.injEq] at h; exact ⟨a, h.symm⟩

theorem QuietM.stuck {α : Type} : QuietM (stuck : FeM α) := fun _ _ _ h => by cases h

theorem QuietM.bind {α β : Type} {x : FeM α} {k : α → FeM β} (hx : QuietM x)
    (hk : ∀ a, QuietM (k a)) : QuietM (x >>= k) := by
  intro I w r h
  simp only [Fe.M.exec_bind] at h
  cases hx0 : x.exec I w with
  | none => rw [hx0] at h; cases h
  | some r0 =>
    rw [hx0] at h
    obtain ⟨a, rfl⟩ := hx I w r0 hx0
    exact hk a I w r h

theorem QuietM.evalOperand (env : Env) (o : Operand) : QuietM (evalOperand env o) := by
  unfold Fe.Sonatina.evalOperand
  split
  · split
    · exact QuietM.pure _
    · exact QuietM.stuck
  · exact QuietM.pure _

theorem QuietM.evalInt (env : Env) (o : Operand) : QuietM (evalInt env o) := by
  unfold Fe.Sonatina.evalInt
  refine QuietM.bind (QuietM.evalOperand env o) fun v => ?_
  cases v
  · exact QuietM.pure _
  · exact QuietM.stuck

theorem QuietM.evalWord (env : Env) (o : Operand) : QuietM (evalWord env o) := by
  unfold Fe.Sonatina.evalWord
  exact QuietM.bind (QuietM.evalInt env o) fun _ => QuietM.pure _

theorem QuietM.mapM {α β : Type} {f : α → FeM β} (hf : ∀ a, QuietM (f a)) :
    ∀ l : List α, QuietM (l.mapM f)
  | [] => by simp only [List.mapM_nil]; exact QuietM.pure _
  | a :: l => by
    simp only [List.mapM_cons]
    exact QuietM.bind (hf a) fun b => QuietM.bind (QuietM.mapM hf l) fun bs => QuietM.pure _

theorem QuietM.bindEnv (env : Env) (dsts : List (Nat × Ty)) (vals : List Val) :
    QuietM (Fe.Sonatina.bind env dsts vals) := by
  unfold Fe.Sonatina.bind
  split
  · exact QuietM.pure _
  · exact QuietM.stuck

theorem QuietM.enter (env : Env) (prev : Option Nat) (b : Block) :
    QuietM (Fe.Sonatina.enter env prev b) := by
  unfold Fe.Sonatina.enter
  refine QuietM.bind (QuietM.mapM (fun phi => ?_) _) fun vals => QuietM.bindEnv _ _ _
  split
  · split
    · exact QuietM.evalOperand _ _
    · exact QuietM.stuck
  · exact QuietM.stuck

/-- A run whose result is `ok` leaves the world as it was, and the result satisfies `P`. -/
def OkQ {α : Type} (x : FeM α) (P : α → Prop) : Prop :=
  ∀ I w a w', x.exec I w = some (.ok (a, w')) → w' = w ∧ P a

theorem OkQ.pure {α : Type} {P : α → Prop} {a : α} (h : P a) : OkQ (Pure.pure a : FeM α) P := by
  intro I w a' w' hx
  simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hx
  exact ⟨hx.2.symm, hx.1 ▸ h⟩

theorem OkQ.stuck {α : Type} (P : α → Prop) : OkQ (stuck : FeM α) P := fun _ _ _ _ h => by
  cases h

theorem OkQ.empty (x : FeM Empty) (P : Empty → Prop) : OkQ x P := fun _ _ a _ _ => nomatch a

theorem OkQ.quiet {α : Type} {x : FeM α} (hx : QuietM x) : OkQ x fun _ => True := by
  intro I w a w' h
  obtain ⟨a', h'⟩ := hx I w _ h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h'
  exact ⟨h'.2, trivial⟩

theorem OkQ.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : FeM α} {k : α → FeM β}
    (hx : OkQ x P) (hk : ∀ a, P a → OkQ (k a) Q) : OkQ (x >>= k) Q := by
  intro I w b w' h
  rw [Fe.M.exec_bind] at h
  rcases hx' : x.exec I w with _ | (e | ⟨a, w₁⟩) <;> rw [hx'] at h
  · simp at h
  · simp at h
  · obtain ⟨rfl, ha⟩ := hx I w a w₁ hx'
    exact hk a ha I w₁ b w' h

theorem runTerm_okQ (env : Env) (t : Term) :
    OkQ (runTerm env t) fun n => ∀ env' d, n = .goto env' d → env' = env := by
  have hq := fun o => OkQ.quiet (QuietM.evalWord env o)
  cases t with
  | jump d => exact OkQ.pure fun _ _ h => by cases h; rfl
  | br c nz z =>
    exact OkQ.bind (OkQ.quiet (QuietM.evalInt env c)) fun x _ =>
      OkQ.pure fun _ _ h => by cases h; rfl
  | brTable s d cs =>
    exact OkQ.bind (OkQ.quiet (QuietM.evalInt env s)) fun x _ =>
      OkQ.bind (OkQ.quiet (QuietM.mapM (fun p => QuietM.bind (QuietM.evalInt env p.1)
        fun _ => QuietM.pure _) cs)) fun vals _ => by
        split
        · exact OkQ.pure fun _ _ h => by cases h; rfl
        · exact OkQ.stuck _
  | ret vs =>
    exact OkQ.bind (OkQ.quiet (QuietM.mapM (QuietM.evalOperand env) vs)) fun vals _ =>
      OkQ.pure fun _ _ h => by cases h
  | evmReturn a l =>
    exact OkQ.bind (hq a) fun _ _ => OkQ.bind (hq l) fun _ _ =>
      OkQ.bind (OkQ.empty _ fun _ => True) fun e _ => nomatch e
  | evmRevert a l =>
    exact OkQ.bind (hq a) fun _ _ => OkQ.bind (hq l) fun _ _ =>
      OkQ.bind (OkQ.empty _ fun _ => True) fun e _ => nomatch e
  | evmStop => exact OkQ.bind (OkQ.empty _ fun _ => True) fun e _ => nomatch e
  | evmInvalid => exact OkQ.bind (OkQ.empty _ fun _ => True) fun e _ => nomatch e
  | evmSelfDestruct a =>
    exact OkQ.bind (hq a) fun _ _ => OkQ.bind (OkQ.empty _ fun _ => True) fun e _ => nomatch e
  | unreachable => exact OkQ.bind (OkQ.empty _ fun _ => True) fun e _ => nomatch e

end Fe.Sonatina
