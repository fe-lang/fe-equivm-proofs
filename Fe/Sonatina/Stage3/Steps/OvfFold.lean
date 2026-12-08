import Fe.Sonatina.Stage3.Steps.ImmFold

/-!
# An overflow operation on immediates (`DESIGN-EXT-CONTROL.md` §4.4 P1 and §4.2 SF4, tips C8 and C9)

`(v, o) = ovf op a b` with `a` and `b` immediates of one width `w` gives two constants (`ovfOf`): `v` the integer of `w` bits `stepInst`
gives (for the additions and subtractions `binVal`'s sum or difference, `BinOp.eval`; for the multiplications the wrapped product of
`OvfOp.eval`), and `o` the `i1` flag of `OvfOp.eval`.  `stepInst_ovf` and `hstep_ovf` are that the statement gives exactly these.
Operands of different widths are stuck in H, and not folded.  `ImmFold.foldOf` is about statements of one result; this is its
counterpart for the one instruction of two.
-/

namespace Fe.Sonatina.Stage3.Place.ImmFold

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The integer an overflow operation gives on the words `a` and `b` of `w` bits, as `stepInst` computes it. -/
def ovfVal (op : OvfOp) (w a b : Nat) : Nat :=
  match op with
  | .uaddo | .saddo => BinOp.add.eval w a b
  | .usubo | .ssubo => BinOp.sub.eval w a b
  | .umulo | .smulo => (op.eval w a b).1

/-- `(v, o) = ovf op (imm w a) (imm w b)`: `((v, w, value), (o, 1, flag))`. -/
def ovfOf (s : HStmt) : Option ((Nat × Nat × Nat) × (Nat × Nat × Nat)) :=
  match s.dsts, s.inst with
  | [(v, _), (o, _)], .base (.ovf op (.imm w a) (.imm w' b)) =>
    if w == w' then some ((v, w, ovfVal op w a b), (o, 1, if (op.eval w a b).2 then 1 else 0)) else none
  | _, _ => none

theorem ovfOf_dsts {s : HStmt} {r₁ r₂ : Nat × Nat × Nat} (h : ovfOf s = some (r₁, r₂)) :
    ∃ t₁ t₂, s.dsts = [(r₁.1, t₁), (r₂.1, t₂)] := by
  rcases s with ⟨ds, i⟩
  unfold ovfOf at h
  simp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl⟩
    · cases h
  · cases h

/-- A statement of another instruction is no overflow fold, whatever its operands are. -/
theorem ovfOf_eq_none {s : HStmt} (h : ∀ op a b, s.inst ≠ .base (.ovf op a b)) : ovfOf s = none := by
  rcases s with ⟨ds, i⟩
  unfold ovfOf
  simp only at h ⊢
  split
  · exact absurd rfl (h _ _ _)
  · rfl

/-- The substitution of operands keeps the instruction. -/
theorem ovfOf_mapOps_eq_none {g : Operand → Operand} {s : HStmt} (h : ∀ op a b, s.inst ≠ .base (.ovf op a b)) :
    ovfOf (s.mapOps g) = none := by
  refine ovfOf_eq_none fun op a b he => ?_
  rcases s with ⟨ds, i⟩
  cases i with
  | base i =>
    cases i <;> simp only [HStmt.mapOps, HInst.mapOps, Inst.mapOps, HInst.base.injEq, reduceCtorEq] at he
    exact h _ _ _ rfl
  | _ => simp [HStmt.mapOps, HInst.mapOps] at he

/-- An overflow operation on immediates of one width gives its two constants, and keeps the state. -/
theorem stepInst_ovf {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt} {r₁ r₂ : Nat × Nat × Nat}
    (hf : ovfOf s = some (r₁, r₂)) {vals : List H.Val} {st' : H.State} (h : H.stepInst c I e st s.inst = .ok vals st') :
    vals = [.int r₁.2.1 r₁.2.2, .int r₂.2.1 r₂.2.2] ∧ st' = st := by
  rcases s with ⟨ds, i⟩
  simp only at h
  unfold ovfOf at hf
  simp only at hf
  split at hf
  · rename_i v t₁ o t₂ op w a w' b
    split at hf
    · rename_i hw
      obtain rfl : w = w' := beq_iff_eq.mp hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      -- by the definitions only, as `stepInst_fold` does: `binVal` on two integers of one width, for an operation that is not generic
      have hb : ∀ bop : BinOp, bop.generic = false → H.binVal st bop (.int w a) (.int w b) = some (.int w (bop.eval w a b)) :=
        fun bop hg => by
          show (if bop.generic || (w != w) then (none : Option H.Val) else some (H.Val.int w (bop.eval w a b))) = _
          simp only [hg, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hs : H.stepInst c I e st (.base (.ovf op (.imm w a) (.imm w b))) =
          .ok [.int w (ovfVal op w a b), .int 1 (if (op.eval w a b).2 then 1 else 0)] st := by
        show (if (w == w) = true then
            (match (match op with
              | .uaddo | .saddo => H.binVal st .add (.int w a) (.int w b)
              | .usubo | .ssubo => H.binVal st .sub (.int w a) (.int w b)
              | _ => some (H.Val.int w (op.eval w a b).1)) with
              | some s => IRes.ok [s, .int 1 (if (op.eval w a b).2 then 1 else 0)] st
              | none => .stuck "ill-typed operands")
          else .stuck "ill-typed operands") = _
        simp only [beq_self_eq_true, ↓reduceIte]
        cases op <;> simp only [hb .add rfl, hb .sub rfl, ovfVal]
      rw [hs] at h
      injection h with h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · cases hf
  · cases hf

/-- An overflow fold that gives values gives its two constants, and keeps the state. -/
theorem hstep_ovf {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    {r₁ r₂ : Nat × Nat × Nat} (h : HStep c I e st s (.ok vals st')) (hf : ovfOf s = some (r₁, r₂)) :
    vals = [.int r₁.2.1 r₁.2.2, .int r₂.2.1 r₂.2.2] ∧ st' = st := by
  cases h with
  | ok hi => exact stepInst_ovf hf hi
  | alloca hs _ _ _ => rw [ovfOf_eq_none (fun _ _ _ h => by rw [hs] at h; cases h)] at hf; cases hf
  | objAlloc hs _ _ _ => rw [ovfOf_eq_none (fun _ _ _ h => by rw [hs] at h; cases h)] at hf; cases hf
  | malloc hs _ _ _ _ _ => rw [ovfOf_eq_none (fun _ _ _ h => by rw [hs] at h; cases h)] at hf; cases hf

end Fe.Sonatina.Stage3.Place.ImmFold
