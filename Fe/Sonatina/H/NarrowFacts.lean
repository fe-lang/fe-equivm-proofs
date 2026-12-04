import Fe.Sonatina.H.Inst
import Fe.Sonatina.H.Memory

/-!
# Facts about the narrow rules of H that the EVM legalization (S7a) relies on

* `State.load_narrow` (**NarrowLoad**): a narrow typed load (`n < 256`, also `n = 1`) is `ub`, or
  gives an integer `w < 2 ^ n` that the full-width load of the same 32 cells gives as `i256`.  When
  the 32 cells are the fragments of one pointer the narrow load is `ub`; a cell sequence that is
  only partly fragments, or fragments of two pointers, or at another index, is read as the bytes
  it holds (`fragsOf` is `none`), the same word at every width.
* `stepInst_truncNuw_ptr` (**TruncNuwPtr**): `trunc_nuw` of a pointer to a narrow integer value
  type (`n < 256`, `Ty.value (.int n)`: `i1`, `i8`, `i16`, `i32`, `i64`, `i128`) is `ub`.  At a
  width that is no value type the instruction is stuck, as it is for every operand.
* `stepInst_ctz_nonOsaka`, `stepInst_ctz_osaka`: `ctz` is `clz` before Osaka (the same trap, and
  the same stuck run for an operand that has no value or is an aggregate), and the count on Osaka.
-/

namespace Fe.Sonatina.H

open Ethereum Fe.EVM Fe.Sonatina

private theorem word_lt (arr : ByteArray) : (uInt256OfByteArray arr).toNat < 2 ^ 256 :=
  (uInt256OfByteArray arr).val.isLt

theorem State.load_narrow (st : State) (b o : Nat) {n : Nat} (hn : n < 256) :
    st.load b o (.int n) = none ∨
      ∃ w, w < 2 ^ n ∧ st.load b o (.int n) = some (.int n w) ∧
        st.load b o (.int 256) = some (.int 256 w) := by
  have hne : n ≠ 256 := by omega
  cases hm : (st.cellsAt b o 32).mapM (·.val? st.addrOf) with
  | none => left; simp [State.load, hm]
  | some bs =>
    have hw := word_lt ⟨bs.toArray⟩
    cases hf : fragsOf (st.cellsAt b o 32) with
    | some p =>
      left
      simp [State.load, hm, hf, hne]
    | none =>
      by_cases hlt : (uInt256OfByteArray ⟨bs.toArray⟩).toNat < 2 ^ n
      · right
        exact ⟨_, hlt, by simp [State.load, hm, hf, hlt], by simpa [State.load, hm, hf] using hw⟩
      · left
        simp [State.load, hm, hf, hlt]

theorem stepInst_truncNuw_ptr {c : Ctx} {I : ExecutionEnv} {env : HEnv} {st : State}
    {a : Operand} {b o n : Nat} (hx : evalOp env a = some (.ptr b o)) (hn : n < 256)
    (hv : Ty.value (.int n) = true) : stepInst c I env st (.truncNuw a (.int n)) = .ub := by
  rw [stepInst_truncNuw hx rfl hv, ite_eq_left ⟨rfl, hn⟩]

theorem stepInst_ctz_nonOsaka {c : Ctx} {I : ExecutionEnv} {env : HEnv} {st : State}
    {a : Operand} (hf : I.header.fork ≠ .Osaka) :
    stepInst c I env st (.base (.ctz a)) = stepInst c I env st (.base (.clz a)) := by
  simp [stepInst, hf]

theorem stepInst_ctz_osaka {c : Ctx} {I : ExecutionEnv} {env : HEnv} {st : State}
    {a : Operand} {x : Val} (hf : I.header.fork = .Osaka) (hx : evalOp env a = some x)
    (hsc : x.isScalar = true) :
    stepInst c I env st (.base (.ctz a)) =
      .ok [.int x.bits (((List.range x.bits).find? (st.word x).testBit).getD x.bits)] st := by
  simp [stepInst, hf, hx, hsc]

end Fe.Sonatina.H
