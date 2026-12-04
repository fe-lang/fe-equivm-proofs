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

/-! ### The shapes the memory arms share -/

/-- `ub` if the access fails, else `k` of its range: the shape of every memory arm. -/
def rangeK (st : State) (a : Val) (len : Nat) (k : Range → IRes) : IRes :=
  match st.range a len with
  | some r => k r
  | none => .ub

theorem rangeK_trunc (hfit : X.Fits sz) (a : Val) (len : Nat) {k k' : Range → IRes}
    (hk : ∀ r, r.Within sz len → IRes.TruncOrUb sz (k r) (k' r)) :
    IRes.TruncOrUb sz (rangeK (X.trunc sz) a len k) (rangeK X a len k') := by
  unfold rangeK
  rcases trunc_range hfit a len with h | h
  · left; rw [h]
  · rw [h]
    cases hX : X.range a len with
    | none => left; rfl
    | some r => exact hk r (trunc_range_within (st := X) (sz := sz) (by rw [h]; exact hX))

/-- `ub` if a byte read of the range fails (a poison cell), else `k` of the bytes. -/
def readK (st : State) (r : Range) (len : Nat) (k : ByteArray → IRes) : IRes :=
  match st.readBytes r len with
  | some bs => k bs
  | none => .ub

theorem readK_trunc {r : Range} {len : Nat} (hw : r.Within sz len) {k k' : ByteArray → IRes}
    (hk : ∀ bs, IRes.TruncOrUb sz (k bs) (k' bs)) :
    IRes.TruncOrUb sz (readK (X.trunc sz) r len k) (readK X r len k') := by
  unfold readK
  rw [trunc_readBytes hw]
  cases X.readBytes r len with
  | none => left; rfl
  | some bs => exact hk bs

/-- A write inside the cut: the result of the cut state is the original's, cut. -/
theorem ok_write_trunc (hfit : X.Fits sz) {r : Range} {len : Nat} {cs : List MByte} (vals : List Val)
    (hw : r.Within sz len) (hl : cs.length ≤ len) :
    IRes.TruncOrUb sz (.ok vals ((X.trunc sz).write r cs)) (.ok vals (X.write r cs)) := by
  right
  simp only [IRes.trunc, trunc_write_range hfit hw hl]

theorem ok_writeBytes_trunc (hfit : X.Fits sz) {r : Range} {len : Nat} {bs : ByteArray} (vals : List Val)
    (hw : r.Within sz len) (hl : bs.size ≤ len) :
    IRes.TruncOrUb sz (.ok vals ((X.trunc sz).writeBytes r bs)) (.ok vals (X.writeBytes r bs)) :=
  ok_write_trunc hfit vals hw (by simpa [toList_length] using hl)

theorem liftFe_truncOrUb {α : Type} (m : FeM α) {k k' : α → State → IRes}
    (hk : ∀ a w, IRes.TruncOrUb sz (k a { X.trunc sz with world := w }) (k' a { X with world := w })) :
    IRes.TruncOrUb sz (liftFe I (X.trunc sz) m k) (liftFe I X m k') := by
  unfold liftFe
  simp only [trunc_world]
  cases hm : m.exec I X.world with
  | none => right; rfl
  | some r =>
    cases r with
    | error e => right; rfl
    | ok p => exact hk p.1 p.2

/-! ### The arms that read or write a range -/

theorem stepInst_trunc_memzero (hfit : X.Fits sz) (d l : Operand) :
    IRes.TruncOrUb sz (stepInst c I e (X.trunc sz) (.base (.memzero d l)))
      (stepInst c I e X (.base (.memzero d l))) := by
  unfold stepInst
  simp only [trunc_word]
  cases hd : evalOp e d with
  | none => exact Or.inr rfl
  | some x =>
    by_cases hx : x.isScalar = true
    · simp only [hx, ↓reduceIte]
      cases hl : evalOp e l with
      | none => exact Or.inr rfl
      | some n =>
        by_cases hn : n.isScalar = true
        · simp only [hn, ↓reduceIte]
          exact rangeK_trunc hfit x (X.word n) fun r hw => ok_writeBytes_trunc hfit [] hw (by show (Array.replicate (X.word n) 0).size ≤ _; simp)
        · simp only [hn, Bool.false_eq_true, ↓reduceIte]
          exact Or.inr rfl
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr rfl

theorem stepInst_trunc_mloadBytes (hfit : X.Fits sz) (a l : Operand) :
    IRes.TruncOrUb sz (stepInst c I e (X.trunc sz) (.mloadBytes a l))
      (stepInst c I e X (.mloadBytes a l)) := by
  unfold stepInst
  simp only [trunc_word]
  cases ha : evalOp e a with
  | none => exact Or.inr rfl
  | some x =>
    cases hl : evalOp e l with
    | none => exact Or.inr rfl
    | some n =>
      by_cases hs : (x.isScalar && n.isScalar) = true
      · simp only [hs, ↓reduceIte]
        by_cases h32 : X.word n > 32
        · simp only [h32, ↓reduceIte]
          exact Or.inl rfl
        · simp only [h32, ↓reduceIte]
          by_cases h0 : X.word n = 0
          · simp only [h0, ↓reduceIte]
            exact Or.inr rfl
          · simp only [h0, ↓reduceIte]
            exact rangeK_trunc hfit x (X.word n) fun r hw =>
              readK_trunc hw fun bs => Or.inr rfl
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr rfl

theorem trunc_enumTagAt (hfit : X.Fits sz) (tb n : Nat) (x : Val) :
    (X.trunc sz).enumTagAt tb n x = none ∨ (X.trunc sz).enumTagAt tb n x = X.enumTagAt tb n x := by
  unfold State.enumTagAt
  rcases trunc_range hfit x 32 with h | h
  · left; rw [h]
  · right
    rw [h]
    cases hX : X.range x 32 with
    | none => rfl
    | some r =>
      cases r with
      | empty => rfl
      | «at» b o =>
        have hw := trunc_range_within (st := X) (sz := sz) (by rw [h]; exact hX)
        simp only [Range.Within] at hw
        simp only [trunc_cellsAt hw, trunc_load (.int tb) hw]

theorem stepInst_trunc_enumGetTag (hfit : X.Fits sz) (name : String) (obj : Operand) :
    IRes.TruncOrUb sz (stepInst c I e (X.trunc sz) (.enumGetTag name obj))
      (stepInst c I e X (.enumGetTag name obj)) := by
  unfold stepInst
  simp only []
  cases he : enumEntry c.structs name with
  | none => exact Or.inr rfl
  | some p =>
    obtain ⟨tb, vs⟩ := p
    simp only []
    cases ho : evalOp e obj with
    | none => exact Or.inr rfl
    | some x =>
      by_cases hx : x.isScalar = true
      · simp only [hx, ↓reduceIte]
        rcases trunc_enumTagAt hfit tb vs.length x with h | h
        · left; rw [h]
        · right
          rw [h]
          cases X.enumTagAt tb vs.length x <;> rfl
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr rfl

theorem stepInst_trunc_enumAssertVariantRef (hfit : X.Fits sz) (name : String) (obj : Operand) (variant : Nat) :
    IRes.TruncOrUb sz (stepInst c I e (X.trunc sz) (.enumAssertVariantRef name obj variant))
      (stepInst c I e X (.enumAssertVariantRef name obj variant)) := by
  unfold stepInst
  simp only []
  cases he : enumEntry c.structs name with
  | none => exact Or.inr rfl
  | some p =>
    obtain ⟨tb, vs⟩ := p
    simp only []
    cases ho : evalOp e obj with
    | none => exact Or.inr rfl
    | some x =>
      by_cases hx : x.isScalar = true
      · simp only [hx, ↓reduceIte]
        rcases trunc_enumTagAt hfit tb vs.length x with h | h
        · left; rw [h]
        · right
          rw [h]
          cases X.enumTagAt tb vs.length x with
          | none => rfl
          | some t => by_cases ht : (t == variant) = true <;> simp [ht, IRes.trunc]
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr rfl

theorem stepInst_trunc_objStore (hfit : X.Fits sz) (ty : Ty) (obj val : Operand) :
    IRes.TruncOrUb sz (stepInst c I e (X.trunc sz) (.objStore ty obj val))
      (stepInst c I e X (.objStore ty obj val)) := by
  unfold stepInst
  simp only []
  cases ho : evalOp e obj with
  | none => exact Or.inr rfl
  | some x =>
    by_cases hx : x.isScalar = true
    · simp only [hx, ↓reduceIte]
      cases hv : evalOp e val with
      | none => exact Or.inr rfl
      | some y =>
        simp only []
        by_cases h1 : (Ty.hType c.structs sizeFuel ty && y.fitsIn c.structs ty) = true
        · simp only [h1, ↓reduceIte]
          cases hs : sizeOf c.structs sizeFuel ty with
          | none => exact Or.inr rfl
          | some n =>
            simp only []
            have hh : Ty.hType c.structs sizeFuel ty = true := (Bool.and_eq_true_iff.mp h1).1
            have hf : y.fitsIn c.structs ty = true := (Bool.and_eq_true_iff.mp h1).2
            exact rangeK_trunc hfit x n fun r hw => ok_write_trunc hfit [] hw
              (Nat.le_of_eq (Val.fitsIn_cells_length c.structs sizeFuel ty y n hh hs hf))
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          exact Or.inr rfl
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr rfl

theorem stepInst_trunc_objStoreV (hfit : X.Fits sz) (ty : Ty) (obj val : Operand) :
    IRes.TruncOrUb sz (stepInst c I e (X.trunc sz) (.objStoreV ty obj val))
      (stepInst c I e X (.objStoreV ty obj val)) := by
  unfold stepInst
  simp only []
  cases ho : evalOp e obj with
  | none => exact Or.inr rfl
  | some x =>
    by_cases hx : x.isScalar = true
    · simp only [hx, ↓reduceIte]
      cases hv : evalOp e val with
      | none => exact Or.inr rfl
      | some y =>
        simp only []
        by_cases h1 : (!Ty.hType c.structs sizeFuel ty && Ty.vType c.structs sizeFuel ty &&
            y.fitsIn c.structs ty) = true
        · simp only [h1, ↓reduceIte]
          cases hs : sizeOf c.structs sizeFuel ty with
          | none => exact Or.inr rfl
          | some n =>
            simp only []
            have hvt : Ty.vType c.structs sizeFuel ty = true := by
              simp only [Bool.and_eq_true] at h1; exact h1.1.2
            have hf : y.fitsIn c.structs ty = true := by
              simp only [Bool.and_eq_true] at h1; exact h1.2
            obtain ⟨cs, hcs, hlen⟩ := Val.cellsOf_length c.structs sizeFuel ty y n hvt hs hf
            exact rangeK_trunc hfit x n fun r hw => by
              simp only [hcs]
              exact ok_write_trunc hfit [] hw (Nat.le_of_eq hlen)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          exact Or.inr rfl
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr rfl

theorem stepInst_trunc_objLoad (hfit : X.Fits sz) (ty : Ty) (obj : Operand) :
    IRes.TruncOrUb sz (stepInst c I e (X.trunc sz) (.objLoad ty obj))
      (stepInst c I e X (.objLoad ty obj)) := by
  unfold stepInst
  simp only []
  cases ho : evalOp e obj with
  | none => exact Or.inr rfl
  | some x =>
    by_cases hx : x.isScalar = true
    · simp only [hx, ↓reduceIte]
      by_cases h1 : Ty.hType c.structs sizeFuel ty = true
      · simp only [h1, ↓reduceIte]
        cases hs : sizeOf c.structs sizeFuel ty with
        | none => exact Or.inr rfl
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
                simp only [IRes.trunc, trunc_cellsAt hw, hl]
                by_cases hwr : (X.cellsAt b o n).all MByte.written = true
                · simp only [hwr, ↓reduceIte]
                  cases X.loadTy c.structs b sizeFuel o ty with
                  | none => rfl
                  | some p => rfl
                · simp only [hwr, Bool.false_eq_true, ↓reduceIte]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : Ty.vType c.structs sizeFuel ty = true
        · simp only [h2, ↓reduceIte]
          cases hs : sizeOf c.structs sizeFuel ty with
          | none => exact Or.inr rfl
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
                | empty => rfl
                | «at» b o =>
                  have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
                  simp only [Range.Within] at hw
                  have hl := State.loadV_agree c.structs (Agree.trunc (sz := sz) b X) sizeFuel ty o n h2 hs hw
                  simp only [IRes.trunc, hl]
                  cases X.loadV c.structs b sizeFuel o ty with
                  | none => rfl
                  | some p => rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          exact Or.inr rfl
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr rfl

/-! ### The EVM operations that touch memory -/

theorem cells_length_le (st : State) (r : Range) (len : Nat) : (st.cells r len).length ≤ len := by
  cases r with
  | empty => simp [State.cells]
  | «at» b o =>
    simp only [State.cells, State.cellsAt]
    cases st.blocks[b]? <;> simp

theorem retCount_le (rl : UInt256) (o : ByteArray) : retCount rl o ≤ rl.toNat := by
  unfold retCount
  simp only [min]
  split
  · exact Nat.le_refl _
  · next h => exact Nat.le_of_lt (Nat.lt_of_not_ge h)

theorem callH_trunc (hfit : X.Fits sz) {ar rr : Range} {al len : Nat} {rl : UInt256}
    (hwa : ar.Within sz al) (hwr : rr.Within sz len) (hlen : rl.toNat ≤ len)
    (fe : ByteArray → FeM (UInt256 × ByteArray)) :
    IRes.TruncOrUb sz (callH I (X.trunc sz) ar al rr rl fe) (callH I X ar al rr rl fe) := by
  unfold callH
  rw [trunc_readBytes hwa]
  cases X.readBytes ar al with
  | none => exact Or.inl rfl
  | some input =>
    refine liftFe_truncOrUb _ fun p w => ?_
    obtain ⟨z, o⟩ := p
    refine ok_writeBytes_trunc (X := { X with world := w }) hfit _ hwr ?_
    have := retCount_le rl o
    simp only [ByteArray.size_extract]
    omega

theorem uword_toNat_le (X : State) (v : Val) : (X.uword v).toNat ≤ X.word v := by
  simp only [State.uword]
  exact UInt256.toNat_ofNat_le _

theorem evmH_trunc (hfit : X.Fits sz) (eop : EvmOp) (vs : List Val) (hsc : ∀ v ∈ vs, v.isScalar = true) :
    IRes.TruncOrUb sz (evmH I (X.trunc sz) eop vs) (evmH I X eop vs) := by
  by_cases hf : eop.memFree = true
  · exact Or.inr (evmH_trunc_free hf vs)
  · unfold evmH
    simp only [trunc_word, trunc_uword]
    split
    · exact Or.inr rfl
    · split
      · rename_i _ _ a _
        rcases trunc_range hfit a 32 with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range a 32 with _ | r
        · exact Or.inl rfl
        have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        cases r with
        | empty => exact Or.inl rfl
        | «at» b o =>
          simp only [Range.Within] at hw
          simp only [trunc_load (.int 256) hw]
          cases X.load b o (.int 256) with
          | none => exact Or.inl rfl
          | some v => exact Or.inr rfl
      · rename_i _ _ a v _
        rcases trunc_range hfit a 32 with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range a 32 with _ | r
        · exact Or.inl rfl
        have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        exact ok_write_trunc hfit [] hw (Nat.le_of_eq (cells_length v (hsc v (by simp))))
      · rename_i _ _ p v _
        rcases trunc_range hfit p 1 with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range p 1 with _ | r
        · exact Or.inl rfl
        have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        exact ok_writeBytes_trunc hfit [] hw (by show (#[UInt8.ofNat (X.word v)] : Array UInt8).size ≤ 1; simp)
      · rename_i _ _ p l _
        rcases trunc_range hfit p (X.word l) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range p (X.word l) with _ | r
        · exact Or.inl rfl
        have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        simp only [trunc_readBytes hw]
        rcases X.readBytes r (X.word l) with _ | bs
        · exact Or.inl rfl
        exact Or.inr rfl
      · rename_i _ _ d s l _
        rcases trunc_range hfit d (X.word l) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range d (X.word l) with _ | rd
        · exact Or.inl rfl
        have hwd := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        rcases trunc_range hfit s (X.word l) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range s (X.word l) with _ | rs
        · exact Or.inl rfl
        have hws := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        simp only [trunc_cells hws]
        exact ok_write_trunc hfit [] hwd (by simpa using cells_length_le X rs (X.word l))
      · rename_i _ _ p l topics _
        by_cases hp : I.perm = false
        · rw [ite_eq_left hp, ite_eq_left hp]; exact Or.inr rfl
        · rw [ite_eq_right hp, ite_eq_right hp]
          rcases trunc_range hfit p (X.word l) with hr | hr
          · left; rw [hr]
          rw [hr]
          rcases hX : X.range p (X.word l) with _ | r
          · exact Or.inl rfl
          have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
          simp only [trunc_readBytes hw]
          rcases X.readBytes r (X.word l) with _ | bs
          · exact Or.inl rfl
          exact liftFe_truncOrUb _ fun _ w => Or.inr rfl
      · rename_i _ _ d o l _
        rcases trunc_range hfit d (X.word l) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range d (X.word l) with _ | r
        · exact Or.inl rfl
        have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        exact ok_writeBytes_trunc hfit [] hw (Nat.le_of_eq (readWithPadding_size _ _ _))
      · rename_i _ _ d o l _
        rcases trunc_range hfit d (X.word l) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range d (X.word l) with _ | r
        · exact Or.inl rfl
        have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        exact ok_writeBytes_trunc hfit [] hw (Nat.le_of_eq (readWithPadding_size _ _ _))
      · rename_i _ _ a d o l _
        simp only [trunc_world]
        rcases trunc_range hfit d (X.word l) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range d (X.word l) with _ | r
        · exact Or.inl rfl
        have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        exact ok_writeBytes_trunc hfit [] hw (Nat.le_of_eq (readWithPadding_size _ _ _))
      · rename_i _ _ d o l _
        simp only [trunc_world]
        by_cases hg : X.word o + X.word l > X.world.returnData.size
        · simp only [hg, ↓reduceIte]; exact Or.inr rfl
        · simp only [hg, ↓reduceIte]
          rcases trunc_range hfit d (X.word l) with hr | hr
          · left; rw [hr]
          rw [hr]
          rcases hX : X.range d (X.word l) with _ | r
          · exact Or.inl rfl
          have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
          exact ok_writeBytes_trunc hfit [] hw (Nat.le_of_eq (readWithPadding_size _ _ _))
      · rename_i _ _ v p l _
        by_cases hp : I.perm = false
        · rw [ite_eq_left hp, ite_eq_left hp]; exact Or.inr rfl
        · rw [ite_eq_right hp, ite_eq_right hp]
          by_cases hl : X.word l > 49152
          · simp only [hl, ↓reduceIte]; exact Or.inr rfl
          · simp only [hl, ↓reduceIte]
            rcases trunc_range hfit p (X.word l) with hr | hr
            · left; rw [hr]
            rw [hr]
            rcases hX : X.range p (X.word l) with _ | r
            · exact Or.inl rfl
            have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
            simp only [trunc_readBytes hw]
            rcases X.readBytes r (X.word l) with _ | bs
            · exact Or.inl rfl
            exact liftFe_truncOrUb _ fun _ w => Or.inr rfl
      · rename_i _ _ v p l s _
        by_cases hp : I.perm = false
        · rw [ite_eq_left hp, ite_eq_left hp]; exact Or.inr rfl
        · rw [ite_eq_right hp, ite_eq_right hp]
          by_cases hl : X.word l > 49152
          · simp only [hl, ↓reduceIte]; exact Or.inr rfl
          · simp only [hl, ↓reduceIte]
            rcases trunc_range hfit p (X.word l) with hr | hr
            · left; rw [hr]
            rw [hr]
            rcases hX : X.range p (X.word l) with _ | r
            · exact Or.inl rfl
            have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
            simp only [trunc_readBytes hw]
            rcases X.readBytes r (X.word l) with _ | bs
            · exact Or.inl rfl
            exact liftFe_truncOrUb _ fun _ w => Or.inr rfl
      · rename_i _ _ g a v ap al rp rl _
        by_cases hg : I.perm = false ∧ X.uword v ≠ { val := 0 }
        · rw [ite_eq_left hg, ite_eq_left hg]; exact Or.inr rfl
        · rw [ite_eq_right hg, ite_eq_right hg]
          rcases trunc_range hfit ap (X.word al) with hr | hr
          · left; rw [hr]
          rw [hr]
          rcases hX : X.range ap (X.word al) with _ | ar
          · exact Or.inl rfl
          have hwa := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
          rcases trunc_range hfit rp (X.word rl) with hr | hr
          · left; rw [hr]
          rw [hr]
          rcases hX : X.range rp (X.word rl) with _ | rr
          · exact Or.inl rfl
          have hwr := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
          exact callH_trunc hfit hwa hwr (uword_toNat_le X rl) _
      · rename_i _ _ g a ap al rp rl _
        rcases trunc_range hfit ap (X.word al) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range ap (X.word al) with _ | ar
        · exact Or.inl rfl
        have hwa := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        rcases trunc_range hfit rp (X.word rl) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range rp (X.word rl) with _ | rr
        · exact Or.inl rfl
        have hwr := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        exact callH_trunc hfit hwa hwr (uword_toNat_le X rl) _
      · rename_i _ _ g a ap al rp rl _
        rcases trunc_range hfit ap (X.word al) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range ap (X.word al) with _ | ar
        · exact Or.inl rfl
        have hwa := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        rcases trunc_range hfit rp (X.word rl) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range rp (X.word rl) with _ | rr
        · exact Or.inl rfl
        have hwr := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        exact callH_trunc hfit hwa hwr (uword_toNat_le X rl) _
      · rename_i _ _ g a v ap al rp rl _
        rcases trunc_range hfit ap (X.word al) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range ap (X.word al) with _ | ar
        · exact Or.inl rfl
        have hwa := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        rcases trunc_range hfit rp (X.word rl) with hr | hr
        · left; rw [hr]
        rw [hr]
        rcases hX : X.range rp (X.word rl) with _ | rr
        · exact Or.inl rfl
        have hwr := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
        exact callH_trunc hfit hwa hwr (uword_toNat_le X rl) _
      · exact Or.inr rfl
      · exact Or.inr rfl

/-- The whole key lemma for instructions: the cut state's result is `ub`, or the original's, cut. -/
theorem stepInst_trunc (hfit : X.Fits sz) (i : HInst) :
    IRes.TruncOrUb sz (stepInst c I e (X.trunc sz) i) (stepInst c I e X i) := by
  by_cases hi : i.blockFree = true
  · exact Or.inr (stepInst_trunc_free hi)
  · cases i with
    | base i =>
      cases i with
      | mload a ty => exact stepInst_trunc_mload hfit a ty
      | mstore a v ty => exact stepInst_trunc_mstore hfit a v ty
      | memzero d l => exact stepInst_trunc_memzero hfit d l
      | evm eop args =>
        unfold stepInst
        simp only []
        cases hm : args.mapM (evalOp e) with
        | none => exact Or.inr rfl
        | some vs =>
          by_cases hs : vs.all Val.isScalar = true
          · simp only [hs, ↓reduceIte]
            exact evmH_trunc hfit eop vs (List.all_eq_true.mp hs)
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]
            exact Or.inr rfl
      | _ => simp [HInst.blockFree] at hi
    | mloadBytes a l => exact stepInst_trunc_mloadBytes hfit a l
    | enumGetTag name obj => exact stepInst_trunc_enumGetTag hfit name obj
    | enumAssertVariantRef name obj variant => exact stepInst_trunc_enumAssertVariantRef hfit name obj variant
    | objLoad ty obj => exact stepInst_trunc_objLoad hfit ty obj
    | objStore ty obj val => exact stepInst_trunc_objStore hfit ty obj val
    | objStoreV ty obj val => exact stepInst_trunc_objStoreV hfit ty obj val
    | _ => simp [HInst.blockFree] at hi

/-! ### Terminators -/

/-- The cut state's terminator is `halt ub` where the original halts, or the original's. -/
def TRes.TruncOrUb (r r' : TRes) : Prop := (r = .halt .ub ∧ ∃ o, r' = .halt o) ∨ r = r'

theorem stepTerm_trunc (hfit : X.Fits sz) (t : HTerm) :
    TRes.TruncOrUb (stepTerm I e (X.trunc sz) t) (stepTerm I e X t) := by
  cases t with
  | base t =>
    cases t with
    | evmReturn a l | evmRevert a l =>
      all_goals
        unfold stepTerm
        simp only []
        cases ha : evalOp e a with
        | none => exact Or.inr rfl
        | some x =>
          cases hl : evalOp e l with
          | none => exact Or.inr rfl
          | some n =>
            by_cases hs : (x.isScalar && n.isScalar) = true
            · simp only [hs, ↓reduceIte, trunc_word]
              rcases hX : X.range x (X.word n) with _ | r
              · have h := trunc_range hfit x (X.word n)
                rw [hX] at h
                have hT : (X.trunc sz).range x (X.word n) = none := by rcases h with h | h <;> exact h
                simp only [hT]
                exact Or.inr rfl
              · rcases trunc_range hfit x (X.word n) with hr | hr
                · simp only [hr]
                  left
                  refine ⟨rfl, ?_⟩
                  rcases X.readBytes r (X.word n) with _ | bs <;> exact ⟨_, rfl⟩
                · have hw := trunc_range_within (st := X) (sz := sz) (by rw [hr]; exact hX)
                  rw [hr, hX]
                  simp only [trunc_readBytes hw]
                  rcases X.readBytes r (X.word n) with _ | bs <;> exact Or.inr rfl
            · simp only [hs, Bool.false_eq_true, ↓reduceIte]
              exact Or.inr rfl
    | _ =>
      right
      unfold stepTerm
      simp only [trunc_word, trunc_uword, trunc_world]
      repeat' split
      all_goals simp_all
  | _ =>
    right
    unfold stepTerm
    simp only [trunc_word, trunc_uword, trunc_world]
    repeat' split
    all_goals simp_all

/-! ### No instruction adds a block -/

/-- An instruction's result has the blocks of the state it started from, as many of them. -/
def IRes.SizeEq : IRes → Nat → Prop
  | .ok _ st₁, n => st₁.blocks.size = n
  | _, _ => True

theorem write_size (st : State) (r : Range) (cs : List MByte) : (st.write r cs).blocks.size = st.blocks.size := by
  cases r with
  | empty => rfl
  | «at» b o => exact write_blocks_size st b o cs

theorem liftFe_size {α : Type} (I : ExecutionEnv) (st : State) (m : FeM α) (k : α → State → IRes)
    (hk : ∀ a w, (k a { st with world := w }).SizeEq st.blocks.size) :
    (liftFe I st m k).SizeEq st.blocks.size := by
  unfold liftFe
  split
  · trivial
  · trivial
  · next a w h => exact hk a w

macro "size_leaf" : tactic => `(tactic| first
  | exact trivial
  | (simp only [IRes.SizeEq]; done)
  | exact rfl
  | exact write_size _ _ _)

theorem callH_size (I : ExecutionEnv) (st : State) (ar : Range) (al : Nat) (rr : Range) (rl : UInt256)
    (fe : ByteArray → FeM (UInt256 × ByteArray)) : (callH I st ar al rr rl fe).SizeEq st.blocks.size := by
  unfold callH
  split
  · trivial
  · refine liftFe_size _ _ _ _ fun a w => ?_
    rcases a with ⟨z, o⟩
    exact write_size _ _ _

theorem evmH_size (I : ExecutionEnv) (st : State) (op : EvmOp) (args : List Val) :
    (evmH I st op args).SizeEq st.blocks.size := by
  unfold evmH
  dsimp only
  repeat' first
    | size_leaf
    | exact callH_size _ _ _ _ _ _ _
    | refine liftFe_size _ _ _ _ fun _ _ => ?_
    | split

theorem stepInst_blocks_size (c : Ctx) (I : ExecutionEnv) (e : HEnv) (st : State) (i : HInst) :
    (stepInst c I e st i).SizeEq st.blocks.size := by
  cases i with
  | base i =>
    cases i with
    | evm eop args =>
      unfold stepInst
      dsimp only
      repeat' first
        | exact evmH_size _ _ _ _
        | size_leaf
        | split
    | _ =>
      unfold stepInst
      dsimp only
      repeat' first
        | size_leaf
        | split
  | _ =>
    unfold stepInst
    dsimp only
    repeat' first
      | size_leaf
      | split

end free

end Fe.Sonatina.H
