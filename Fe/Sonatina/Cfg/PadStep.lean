import Fe.Sonatina.Cfg.PadTrunc
import Fe.Sonatina.Cfg.AggFacts

/-!
# Truncation commutes with `stepInst` up to `ub` (`s3/relvalid/PLAN-promote.md`)

`stepInst_trunc`: for a state `X` whose blocks the sizes `sz` fit, an instruction run on `X.trunc sz` is
`ub`, or gives what it gives on `X` with the state cut (`IRes.trunc`).  The cases: an instruction that
touches no block (`HInst.blockFree`) reads the state through `State.word` and `State.world` only, which
`trunc` keeps; the others resolve their ranges with `State.range`, so an access that fits the cut is the
original access (`Cfg/PadTrunc.lean`) and any other is `ub` on the cut state.
-/

namespace Fe.Sonatina.H

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- The result of an instruction with the state it ends in cut to `sz`. -/
def IRes.trunc (sz : Nat → Nat) : IRes → IRes
  | .ok vals st => .ok vals (st.trunc sz)
  | r => r

/-- The instruction reads no block: it reads the state through its words and its world only. -/
def HInst.blockFree : HInst → Bool
  | .base (.mload ..) | .base (.mstore ..) | .base (.memzero ..) | .mloadBytes .. | .enumGetTag ..
  | .enumAssertVariantRef .. | .objLoad .. | .objStore .. | .objStoreV .. => false
  | .base (.evm eop _) => eop.memFree
  | _ => true

section free

variable {c : Ctx} {I : ExecutionEnv} {e : HEnv} {X : State} {sz : Nat → Nat}

theorem binVal_trunc (op : BinOp) (x y : Val) : binVal (X.trunc sz) op x y = binVal X op x y := by
  unfold binVal
  simp only [trunc_word]

theorem castVal_trunc (op : CastOp) (x : Val) (ty : Ty) : castVal (X.trunc sz) op x ty = castVal X op x ty := by
  unfold castVal
  simp only [trunc_word]

theorem liftFe_trunc {α : Type} (m : FeM α) (k k' : α → State → IRes)
    (hk : ∀ a w, k a { X.trunc sz with world := w } = (k' a { X with world := w }).trunc sz) :
    liftFe I (X.trunc sz) m k = (liftFe I X m k').trunc sz := by
  unfold liftFe
  simp only [trunc_world]
  cases hm : m.exec I X.world with
  | none => rfl
  | some r =>
    cases r with
    | error e => rfl
    | ok p => exact hk p.1 p.2

theorem evmH_trunc_free (hf : eop.memFree = true) (vs : List Val) :
    evmH I (X.trunc sz) eop vs = (evmH I X eop vs).trunc sz := by
  unfold evmH
  simp only [trunc_word, trunc_uword]
  split
  · rfl
  · apply liftFe_trunc
    intro a w
    split <;> rfl

theorem stepInst_trunc_free {i : HInst} (hi : i.blockFree = true) :
    stepInst c I e (X.trunc sz) i = (stepInst c I e X i).trunc sz := by
  cases i with
  | base i =>
    cases i with
    | evm eop args =>
      simp only [HInst.blockFree] at hi
      unfold stepInst
      cases hm : args.mapM (evalOp e) with
      | none => simp only [hm, IRes.trunc]
      | some vs =>
        simp only [hm]
        by_cases hs : vs.all Val.isScalar = true
        · simp only [hs, ite_true, evmH_trunc_free hi]
        · simp [hs, IRes.trunc]
    | mload _ _ => simp [HInst.blockFree] at hi
    | mstore _ _ _ => simp [HInst.blockFree] at hi
    | memzero _ _ => simp [HInst.blockFree] at hi
    | _ =>
      unfold stepInst
      simp only [trunc_word, trunc_uword, binVal_trunc, castVal_trunc]
      repeat' split
      all_goals simp_all [IRes.trunc]
  | _ =>
    unfold stepInst
    simp only [trunc_word, trunc_uword, binVal_trunc, castVal_trunc]
    repeat' split
    all_goals simp_all [IRes.trunc, HInst.blockFree]

/-- A result, or `ub`: the cut state's result is `ub` or the original's, cut. -/
def IRes.TruncOrUb (sz : Nat → Nat) (r r' : IRes) : Prop := r = .ub ∨ r = r'.trunc sz

theorem trunc_write_range (hfit : X.Fits sz) {r : Range} {len : Nat} {cs : List MByte}
    (hw : r.Within sz len) (hl : cs.length ≤ len) : (X.trunc sz).write r cs = (X.write r cs).trunc sz := by
  cases r with
  | empty => rfl
  | «at» b o => exact trunc_write hfit (by simp only [Range.Within] at hw; omega)

theorem fits_isScalar {y : Val} {ty : Ty} (h : y.fits ty = true) : y.isScalar = true := by
  cases y <;> simp_all [Val.fits, Val.isScalar]

theorem stepInst_trunc_mstore (hfit : X.Fits sz) (a v : Operand) (ty : Ty) :
    IRes.TruncOrUb sz (stepInst c I e (X.trunc sz) (.base (.mstore a v ty)))
      (stepInst c I e X (.base (.mstore a v ty))) := by
  unfold stepInst IRes.TruncOrUb
  simp only []
  cases ha : evalOp e a with
  | none => right; rfl
  | some x =>
    by_cases hx : x.isScalar = true
    · simp only [hx, ↓reduceIte]
      cases hv : evalOp e v with
      | none => right; rfl
      | some y =>
        simp only []
        by_cases h1 : (Ty.value ty && y.fits ty) = true
        · simp only [h1, ↓reduceIte]
          rcases trunc_range hfit x 32 with hr | hr
          · left; rw [hr]
          · right
            rw [hr]
            cases hX : X.range x 32 with
            | none => rfl
            | some r =>
              have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
              simp only [IRes.trunc]
              rw [trunc_write_range hfit hw
                (by rw [cells_length y (fits_isScalar (Bool.and_eq_true_iff.mp h1).2)])]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (!Ty.value ty && Ty.hType c.structs sizeFuel ty && Val.fitsIn c.structs y ty) = true
          · simp only [h2, ↓reduceIte]
            cases hs : sizeOf c.structs sizeFuel ty with
            | none => right; rfl
            | some n =>
              simp only []
              rcases trunc_range hfit x n with hr | hr
              · left; rw [hr]
              · right
                rw [hr]
                cases hX : X.range x n with
                | none => rfl
                | some r =>
                  have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
                  have hh : Ty.hType c.structs sizeFuel ty = true := by
                    simp only [Bool.and_eq_true] at h2; exact h2.1.2
                  have hf : Val.fitsIn c.structs y ty = true := by
                    simp only [Bool.and_eq_true] at h2; exact h2.2
                  simp only [IRes.trunc]
                  rw [trunc_write_range hfit hw
                    (Nat.le_of_eq (Val.fitsIn_cells_length c.structs sizeFuel ty y n hh hs hf))]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            right; rfl
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      right; rfl

theorem stepInst_trunc_mload (hfit : X.Fits sz) (a : Operand) (ty : Ty) :
    IRes.TruncOrUb sz (stepInst c I e (X.trunc sz) (.base (.mload a ty)))
      (stepInst c I e X (.base (.mload a ty))) := by
  unfold stepInst IRes.TruncOrUb
  simp only []
  cases ha : evalOp e a with
  | none => right; rfl
  | some x =>
    by_cases hx : x.isScalar = true
    · simp only [hx, ↓reduceIte]
      by_cases h1 : Ty.value ty = true
      · simp only [h1, ↓reduceIte]
        rcases trunc_range hfit x 32 with hr | hr
        · left; rw [hr]
        · right
          rw [hr]
          cases hX : X.range x 32 with
          | none => rfl
          | some r =>
            cases r with
            | empty => rfl
            | «at» b o =>
              have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
              simp only [Range.Within] at hw
              simp only [IRes.trunc, trunc_load ty hw]
              cases X.load b o ty <;> rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : Ty.hType c.structs sizeFuel ty = true
        · simp only [h2, ↓reduceIte]
          cases hs : sizeOf c.structs sizeFuel ty with
          | none => right; rfl
          | some n =>
            simp only []
            rcases trunc_range hfit x n with hr | hr
            · left; rw [hr]
            · right
              rw [hr]
              cases hX : X.range x n with
              | none => rfl
              | some r =>
                cases r with
                | empty => cases Val.zeroOf c.structs sizeFuel ty <;> rfl
                | «at» b o =>
                  have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
                  simp only [Range.Within] at hw
                  have hl := (State.loadTy_agree c.structs (Agree.trunc (sz := sz) b X) sizeFuel ty o n hs hw).1
                  simp only [IRes.trunc, hl]
                  cases X.loadTy c.structs b sizeFuel o ty with
                  | none => rfl
                  | some p => rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          right; rfl
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      right; rfl

end free

end Fe.Sonatina.H
