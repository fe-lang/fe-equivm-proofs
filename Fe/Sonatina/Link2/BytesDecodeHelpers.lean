import Fe.Sonatina.Link2.DynStringCheck
import Fe.Sonatina.Link2.DynStringMem
import Fe.Sonatina.Link2.DynStringStoreHelpers
import Fe.Sonatina.Link2.DynStringStoreHelpers2
import Fe.Sonatina.Link2.DynStringLoadHelpers
import Fe.Sonatina.Link2.EventsBodyHelpers
import Fe.Sonatina.Link2.EventsEncode
import Fe.Sonatina.Link2.HeapSteps
import Fe.Sonatina.Link2.Blocks

/-!
# Helpers for `core::abi::{Bytes,DynString}::decode_from[_bounded]<CallData>`

Paired U/N recognizers and soundness lemmas for the calldata dynamic payload decoding helpers:
- `decodeErrorOk` (`<Sol as Abi>::decode_error`)
- `callDataWordAtOk` (`<CallData as ByteSource>::word_at`)
- `checkedFrameEndOk` (`checked_frame_end<Sol>`)
- `checkedDynPayloadAfterHeadOk` (`checked_dynamic_payload_after_head<Sol, CallData>`)
- `checkedDynPayloadWithInputLenOk` (`checked_dynamic_payload_with_input_len`)
- `allocBytesUncheckedOk` (`core::ptr::alloc_bytes_unchecked`)
- `copyToMemoryUncheckedOk` (`<CallData as ByteSource>::copy_to_memory_unchecked`)
- `copyPaddedPayloadOk` (`copy_padded_payload<CallData>`)
- `copyDynamicBytesOk` (`copy_dynamic_bytes<CallData>`)
- `copyDynPayloadWithInputLenOk` (`copy_dynamic_payload_from_with_input_len<Sol, CallData>`)
-/

namespace Fe.Link2.BytesDecode

open Ethereum Ethereum.EVM Fe Fe.IR Fe.Sem Fe.EVM Fe.Link2 Fe.Link2.Events Fe.Link2.DynString
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HSection HModule HFunc HBlock BOut FOut MByte
  ExecBody ExecBlocks ExecFunc stepInst stepTerm evalOp bindVals)

/-! ## Section 1: Small Shared Utilities -/

def maxDynLen : Nat := 18446744073709551552 -- 2^64 - 64
def maxPayloadLen : Nat := 18446744073709551584 -- 2^64 - 32
def mask32 : Nat := 2 ^ 256 - 32

theorem and_mask32_eq {x : Nat} (hx : x < 2 ^ 256) : x &&& mask32 = (x / 32) * 32 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hmul : (x / 32) * 32 = (x >>> 5) <<< 5 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hmul, Nat.testBit_shiftLeft]
  by_cases hi5 : 5 ≤ i
  · by_cases hi256 : i < 256
    · have hmask : mask32.testBit i = true := by
        unfold mask32
        have h1 : (2 ^ 256 - 32) = (2 ^ 251 - 1) <<< 5 := by decide
        rw [h1, Nat.testBit_shiftLeft]
        have hi' : i - 5 < 251 := by omega
        simp only [ge_iff_le, hi5, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one, hi']
      rw [hmask, Bool.and_true]
      simp [hi5, Nat.testBit_shiftRight, Nat.add_sub_cancel' hi5]
    · have hxF : x.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      have hxF2 : (x >>> 5).testBit (i - 5) = false := by
        rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' hi5]; exact hxF
      simp [hxF, hxF2]
  · have hmask : mask32.testBit i = false := by
      unfold mask32
      have h1 : (2 ^ 256 - 32) = (2 ^ 251 - 1) <<< 5 := by decide
      rw [h1, Nat.testBit_shiftLeft]
      simp [hi5]
    simp [hmask, hi5]

theorem encSize_eq {len : Nat} (hlen : len ≤ maxDynLen) :
    (len + 63) &&& mask32 = 32 + ((len + 31) / 32) * 32 := by
  have hx : len + 63 < 2 ^ 256 := by unfold maxDynLen at hlen; omega
  rw [and_mask32_eq hx]
  have : (len + 63) / 32 = 1 + (len + 31) / 32 := by omega
  omega

theorem hbody_nil_eq {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State} {bo : BOut}
    (h : ExecBody S I env [] st bo) : bo = .cont env st := by
  cases h; rfl

theorem bindVals_nil_eq {structs : List (String × List Fe.Sonatina.Ty)} {env env1 : HEnv}
    (h : bindVals structs env [] [] = some env1) : env1 = env := by
  simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
    Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at h
  exact h.symm

theorem bindVals_one_eq {structs : List (String × List Fe.Sonatina.Ty)} {env env1 : HEnv}
    {z : Nat} {ty : Fe.Sonatina.Ty} {v : Fe.Sonatina.H.Val}
    (h : bindVals structs env [(z, ty)] [v] = some env1) : env1 = env.insert z v := by
  simp only [bindVals, List.length_singleton, beq_self_eq_true, List.zip_cons_cons, List.zip_nil_left,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and] at h
  split at h
  · simp only [List.foldl_cons, List.foldl_nil, Option.some.injEq] at h; exact h.symm
  · cases h

theorem bindVals_two_eq {structs : List (String × List Fe.Sonatina.Ty)} {env env1 : HEnv}
    {z0 z1 : Nat} {t0 t1 : Fe.Sonatina.Ty} {v0 v1 : Fe.Sonatina.H.Val}
    (h : bindVals structs env [(z0, t0), (z1, t1)] [v0, v1] = some env1) :
    env1 = (env.insert z0 v0).insert z1 v1 := by
  simp only [bindVals, List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
    List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and] at h
  split at h
  · simp only [List.foldl_cons, List.foldl_nil, Option.some.injEq] at h; exact h.symm
  · cases h

theorem block?_of_head? {f : HFunc} {b0 : HBlock} (h : f.blocks.head? = some b0) :
    f.block? b0.id = some b0 := by
  cases hbs : f.blocks with
  | nil => rw [hbs] at h; cases h
  | cons hd tl => rw [hbs] at h; cases h; simp [Fe.Sonatina.H.HFunc.block?, hbs]

theorem execFunc_enter_0 {S : HSection} {I : ExecutionEnv} {g : String}
    {st : Fe.Sonatina.H.State} {o : FOut} {f : HFunc} {b0 : HBlock}
    (hf : S.module.func? g = some f) (hp : f.params = []) (hb0 : f.blocks.head? = some b0)
    (hrun : ExecFunc S I g [] st o) : ExecBlocks S I f ({} : HEnv) none b0.id st o := by
  cases hrun with
  | mk hf' hb0' hbv hblks =>
    rw [hf] at hf'; cases hf'; rw [hb0] at hb0'; cases hb0'; rw [hp] at hbv
    have he := bindVals_nil_eq hbv; subst he; exact hblks

theorem execFunc_enter_1 {S : HSection} {I : ExecutionEnv} {g : String} {v0 : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {f : HFunc} {p0 : Nat} {t0 : Fe.Sonatina.Ty} {b0 : HBlock}
    (hf : S.module.func? g = some f) (hp : f.params = [(p0, t0)]) (hb0 : f.blocks.head? = some b0)
    (hrun : ExecFunc S I g [v0] st o) :
    ∃ env0, env0[p0]? = some v0 ∧ ExecBlocks S I f env0 none b0.id st o := by
  cases hrun with
  | mk hf' hb0' hbv hblks =>
    rw [hf] at hf'; cases hf'; rw [hb0] at hb0'; cases hb0'; rw [hp] at hbv
    have he := bindVals_one_eq hbv; subst he
    exact ⟨_, Std.TreeMap.getElem?_insert_self, hblks⟩

theorem execFunc_enter_2 {S : HSection} {I : ExecutionEnv} {g : String} {v0 v1 : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {f : HFunc} {p0 p1 : Nat} {t0 t1 : Fe.Sonatina.Ty} {b0 : HBlock}
    (hf : S.module.func? g = some f) (hp : f.params = [(p0, t0), (p1, t1)]) (hne : p0 ≠ p1)
    (hb0 : f.blocks.head? = some b0) (hrun : ExecFunc S I g [v0, v1] st o) :
    ∃ env0, env0[p0]? = some v0 ∧ env0[p1]? = some v1 ∧ ExecBlocks S I f env0 none b0.id st o := by
  cases hrun with
  | mk hf' hb0' hbv hblks =>
    rw [hf] at hf'; cases hf'; rw [hb0] at hb0'; cases hb0'; rw [hp] at hbv
    have he := bindVals_two_eq hbv; subst he
    refine ⟨_, ?_, Std.TreeMap.getElem?_insert_self, hblks⟩
    rw [insert_ne (Ne.symm hne), Std.TreeMap.getElem?_insert_self]

theorem execFunc_enter_3 {S : HSection} {I : ExecutionEnv} {g : String} {v0 v1 v2 : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {f : HFunc} {p0 p1 p2 : Nat} {t0 t1 t2 : Fe.Sonatina.Ty} {b0 : HBlock}
    (hf : S.module.func? g = some f) (hp : f.params = [(p0, t0), (p1, t1), (p2, t2)])
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (hb0 : f.blocks.head? = some b0) (hrun : ExecFunc S I g [v0, v1, v2] st o) :
    ∃ env0, env0[p0]? = some v0 ∧ env0[p1]? = some v1 ∧ env0[p2]? = some v2 ∧
      ExecBlocks S I f env0 none b0.id st o := by
  cases hrun with
  | mk hf' hb0' hbv hblks =>
    rw [hf] at hf'; cases hf'; rw [hb0] at hb0'; cases hb0'; rw [hp] at hbv
    simp only [bindVals, List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
      List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and] at hbv
    split at hbv; swap; · cases hbv
    simp only [List.foldl_cons, List.foldl_nil, Option.some.injEq] at hbv; subst hbv
    refine ⟨_, ?_, ?_, Std.TreeMap.getElem?_insert_self, hblks⟩
    · rw [insert_ne (Ne.symm h02), insert_ne (Ne.symm h01), Std.TreeMap.getElem?_insert_self]
    · rw [insert_ne (Ne.symm h12), Std.TreeMap.getElem?_insert_self]

theorem execFunc_enter_4 {S : HSection} {I : ExecutionEnv} {g : String} {v0 v1 v2 v3 : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {f : HFunc} {p0 p1 p2 p3 : Nat} {t0 t1 t2 t3 : Fe.Sonatina.Ty} {b0 : HBlock}
    (hf : S.module.func? g = some f) (hp : f.params = [(p0, t0), (p1, t1), (p2, t2), (p3, t3)])
    (hnd : [p0, p1, p2, p3].Nodup)
    (hb0 : f.blocks.head? = some b0) (hrun : ExecFunc S I g [v0, v1, v2, v3] st o) :
    ∃ env0, env0[p0]? = some v0 ∧ env0[p1]? = some v1 ∧ env0[p2]? = some v2 ∧ env0[p3]? = some v3 ∧
      ExecBlocks S I f env0 none b0.id st o := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩ := hnd
  cases hrun with
  | mk hf' hb0' hbv hblks =>
    rw [hf] at hf'; cases hf'; rw [hb0] at hb0'; cases hb0'; rw [hp] at hbv
    simp only [bindVals, List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
      List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and] at hbv
    split at hbv; swap; · cases hbv
    simp only [List.foldl_cons, List.foldl_nil, Option.some.injEq] at hbv; subst hbv
    refine ⟨_, ?_, ?_, ?_, Std.TreeMap.getElem?_insert_self, hblks⟩
    · rw [insert_ne (Ne.symm h03), insert_ne (Ne.symm h02), insert_ne (Ne.symm h01), Std.TreeMap.getElem?_insert_self]
    · rw [insert_ne (Ne.symm h13), insert_ne (Ne.symm h12), Std.TreeMap.getElem?_insert_self]
    · rw [insert_ne (Ne.symm h23), Std.TreeMap.getElem?_insert_self]

theorem execFunc_enter_5 {S : HSection} {I : ExecutionEnv} {g : String} {v0 v1 v2 v3 v4 : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {f : HFunc} {p0 p1 p2 p3 p4 : Nat} {t0 t1 t2 t3 t4 : Fe.Sonatina.Ty} {b0 : HBlock}
    (hf : S.module.func? g = some f) (hp : f.params = [(p0, t0), (p1, t1), (p2, t2), (p3, t3), (p4, t4)])
    (hnd : [p0, p1, p2, p3, p4].Nodup)
    (hb0 : f.blocks.head? = some b0) (hrun : ExecFunc S I g [v0, v1, v2, v3, v4] st o) :
    ∃ env0, env0[p0]? = some v0 ∧ env0[p1]? = some v1 ∧ env0[p2]? = some v2 ∧ env0[p3]? = some v3 ∧
      env0[p4]? = some v4 ∧ ExecBlocks S I f env0 none b0.id st o := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩ := hnd
  cases hrun with
  | mk hf' hb0' hbv hblks =>
    rw [hf] at hf'; cases hf'; rw [hb0] at hb0'; cases hb0'; rw [hp] at hbv
    simp only [bindVals, List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
      List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and] at hbv
    split at hbv; swap; · cases hbv
    simp only [List.foldl_cons, List.foldl_nil, Option.some.injEq] at hbv; subst hbv
    refine ⟨_, ?_, ?_, ?_, ?_, Std.TreeMap.getElem?_insert_self, hblks⟩
    · rw [insert_ne (Ne.symm h04), insert_ne (Ne.symm h03), insert_ne (Ne.symm h02), insert_ne (Ne.symm h01), Std.TreeMap.getElem?_insert_self]
    · rw [insert_ne (Ne.symm h14), insert_ne (Ne.symm h13), insert_ne (Ne.symm h12), Std.TreeMap.getElem?_insert_self]
    · rw [insert_ne (Ne.symm h24), insert_ne (Ne.symm h23), Std.TreeMap.getElem?_insert_self]
    · rw [insert_ne (Ne.symm h34), Std.TreeMap.getElem?_insert_self]

theorem setVal_env_self {fr : Frame} {v : ValueId} {x : Value} (h : v < fr.env.size) :
    (fr.setVal v x).env[v]? = some (some x) := by simp [Frame.setVal, h]

theorem setVal_env_ne {fr : Frame} {v w : ValueId} {x : Value} (h : v ≠ w) :
    (fr.setVal v x).env[w]? = fr.env[w]? := by simp [Frame.setVal, h]

theorem simpleBody_noFlags {P : Program} {b : Body} {n : Nat} {caps : List Nat}
    (h : simpleBody P b n caps = true) : NoFlags b := by
  unfold simpleBody at h; simp only [Bool.and_eq_true] at h; exact simpleNoFlags_noFlags h.1.1.2

theorem simpleBody_entry {P : Program} {b : Body} {n : Nat} {caps : List Nat}
    (h : simpleBody P b n caps = true) : b.entry = 0 := by
  unfold simpleBody at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1

theorem simpleBody_valLe {P : Program} {b : Body} {n : Nat} {caps : List Nat}
    (h : simpleBody P b n caps = true) : n ≤ b.values.size := by
  unfold simpleBody at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

theorem bodyOf_nBodyOf_isSome {P : Program} {g : FuncId} {b : Body}
    (h : bodyOf P g = some b) : (nBodyOf P g).isSome = true := by
  obtain ⟨fn, o, p, d, r, hfn, hfk⟩ := bodyOf_func_kind h; simp [nBodyOf, hfn, hfk]

theorem mapM_args_3_ds {fr : Frame} {args : Array Fe.IR.Operand} {effs : Array Fe.IR.EffectArg}
    {v0 v1 v2 : ValueId} {x0 x1 x2 : Value}
    (hc : callArgsIs args effs [v0, v1, v2] = true)
    (h0 : fr.env[v0]? = some (some x0)) (h1 : fr.env[v1]? = some (some x1)) (h2 : fr.env[v2]? = some (some x2)) :
    effs = #[] ∧
    (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[x0, x1, x2] := by
  unfold callArgsIs argVals at hc; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hc
  obtain ⟨he, ha⟩ := hc
  cases h : args.toList with
  | nil => rw [h] at ha; cases ha
  | cons a0 r1 => cases r1 with
    | nil => rw [h] at ha; cases ha
    | cons a1 r2 => cases r2 with
      | nil => rw [h] at ha; cases ha
      | cons a2 r3 => cases r3 with
        | cons _ _ => rw [h] at ha; cases ha
        | nil =>
          rw [h] at ha; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
          obtain ⟨ha0, ha1, ha2⟩ := ha
          have heq : args = #[a0, a1, a2] := Array.toList_inj.mp (by simpa using h)
          subst heq
          refine ⟨he, ?_⟩
          rw [Array.mapM_eq_mapM_toList]
          simp [List.mapM_cons, List.mapM_nil, Frame.value, ha0, ha1, ha2, h0, h1, h2]

theorem mapM_args_4_ds {fr : Frame} {args : Array Fe.IR.Operand} {effs : Array Fe.IR.EffectArg}
    {v0 v1 v2 v3 : ValueId} {x0 x1 x2 x3 : Value}
    (hc : callArgsIs args effs [v0, v1, v2, v3] = true)
    (h0 : fr.env[v0]? = some (some x0)) (h1 : fr.env[v1]? = some (some x1))
    (h2 : fr.env[v2]? = some (some x2)) (h3 : fr.env[v3]? = some (some x3)) :
    effs = #[] ∧
    (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[x0, x1, x2, x3] := by
  unfold callArgsIs argVals at hc; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hc
  obtain ⟨he, ha⟩ := hc
  cases h : args.toList with
  | nil => rw [h] at ha; cases ha
  | cons a0 r1 => cases r1 with
    | nil => rw [h] at ha; cases ha
    | cons a1 r2 => cases r2 with
      | nil => rw [h] at ha; cases ha
      | cons a2 r3 => cases r3 with
        | nil => rw [h] at ha; cases ha
        | cons a3 r4 => cases r4 with
          | cons _ _ => rw [h] at ha; cases ha
          | nil =>
            rw [h] at ha; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
            obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
            have heq : args = #[a0, a1, a2, a3] := Array.toList_inj.mp (by simpa using h)
            subst heq
            refine ⟨he, ?_⟩
            rw [Array.mapM_eq_mapM_toList]
            simp [List.mapM_cons, List.mapM_nil, Frame.value, ha0, ha1, ha2, ha3, h0, h1, h2, h3]

theorem mapM_args_5_ds {fr : Frame} {args : Array Fe.IR.Operand} {effs : Array Fe.IR.EffectArg}
    {v0 v1 v2 v3 v4 : ValueId} {x0 x1 x2 x3 x4 : Value}
    (hc : callArgsIs args effs [v0, v1, v2, v3, v4] = true)
    (h0 : fr.env[v0]? = some (some x0)) (h1 : fr.env[v1]? = some (some x1))
    (h2 : fr.env[v2]? = some (some x2)) (h3 : fr.env[v3]? = some (some x3))
    (h4 : fr.env[v4]? = some (some x4)) :
    effs = #[] ∧
    (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[x0, x1, x2, x3, x4] := by
  unfold callArgsIs argVals at hc; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hc
  obtain ⟨he, ha⟩ := hc
  cases h : args.toList with
  | nil => rw [h] at ha; cases ha
  | cons a0 r1 => cases r1 with
    | nil => rw [h] at ha; cases ha
    | cons a1 r2 => cases r2 with
      | nil => rw [h] at ha; cases ha
      | cons a2 r3 => cases r3 with
        | nil => rw [h] at ha; cases ha
        | cons a3 r4 => cases r4 with
          | nil => rw [h] at ha; cases ha
          | cons a4 r5 => cases r5 with
            | cons _ _ => rw [h] at ha; cases ha
            | nil =>
              rw [h] at ha; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
              obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha
              have heq : args = #[a0, a1, a2, a3, a4] := Array.toList_inj.mp (by simpa using h)
              subst heq
              refine ⟨he, ?_⟩
              rw [Array.mapM_eq_mapM_toList]
              simp [List.mapM_cons, List.mapM_nil, Frame.value, ha0, ha1, ha2, ha3, ha4, h0, h1, h2, h3, h4]

theorem binaryValue_u256_addChecked {P : Program} {ty : TypeId} {a b : Nat}
    (ht : isIntTy P ty 256 false = true) (hsum : a + b < 2 ^ 256) :
    (binaryValue P ty (.add .checked) (.int a) (.int b) : InterpM Env World Value) =
      pure (.int ((a + b : Nat) : Int)) := by
  have hint := intTyOf_u256 ht
  have hchk : (Fe.Sem.IntTy.mk 256 false).checked ((a : Int) + (b : Int)) = .ok ((a + b : Nat) : Int) := by
    unfold Fe.Sem.IntTy.checked
    have hfit : (Fe.Sem.IntTy.mk 256 false).fits ((a : Int) + (b : Int)) = true := by
      simp only [Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max, Bool.false_eq_true,
        ↓reduceIte, decide_eq_true_eq]; omega
    simp only [hfit]; rfl
  simp only [binaryValue, hint, pure_bind, Fe.Sem.IntTy.arith, hchk, Fe.Sem.liftOp, map_pure]

theorem binaryValue_u256_subChecked {P : Program} {ty : TypeId} {a b : Nat}
    (ht : isIntTy P ty 256 false = true) (ha : a < 2 ^ 256) (hle : b ≤ a) :
    (binaryValue P ty (.sub .checked) (.int a) (.int b) : InterpM Env World Value) =
      pure (.int ((a - b : Nat) : Int)) := by
  have hint := intTyOf_u256 ht
  have hchk : (Fe.Sem.IntTy.mk 256 false).checked ((a : Int) - (b : Int)) = .ok ((a - b : Nat) : Int) := by
    unfold Fe.Sem.IntTy.checked
    have hfit : (Fe.Sem.IntTy.mk 256 false).fits ((a : Int) - (b : Int)) = true := by
      simp only [Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max, Bool.false_eq_true,
        ↓reduceIte, decide_eq_true_eq]; omega
    simp only [hfit]
    have : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    rw [this]; rfl
  simp only [binaryValue, hint, pure_bind, Fe.Sem.IntTy.arith, hchk, Fe.Sem.liftOp, map_pure]

theorem stepTerm_evmRevert_0 (I : ExecutionEnv) (env : HEnv) (st : Fe.Sonatina.H.State) :
    stepTerm I env st (.base (.evmRevert (.imm 256 0) (.imm 256 0))) =
      .halt (.ends (.error (.revert ByteArray.empty))) := rfl

private theorem step_beq_field_bdh {s : Fe.IR.Step} {idx : Nat}
    (h : (s == Fe.IR.Step.field idx) = true) : s = .field idx := by
  cases s with
  | field j =>
    have hj : (j == idx) = true := h
    rw [beq_iff_eq.mp hj]
  | variantField _ _ => cases h
  | index _ => cases h
  | entry _ => cases h

theorem stepArr_field_eq {a : Array Fe.IR.Step} {k : Nat}
    (h : (a == #[Fe.IR.Step.field k]) = true) : a = #[Fe.IR.Step.field k] := by
  rcases a with ⟨l⟩
  rcases l with _ | ⟨s0, _ | _⟩
  · cases h
  · have hs0 : (s0 == Fe.IR.Step.field k) = true := by
      simpa [BEq.beq, Array.isEqv, Array.isEqvAux] using h
    rw [step_beq_field_bdh hs0]
  · cases h

theorem stepInst_add_u256 {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv}
    {st : Fe.Sonatina.H.State} {op1 op2 : Fe.Sonatina.Operand} {a b : Nat}
    (h1 : evalOp env op1 = some (.int 256 a)) (h2 : evalOp env op2 = some (.int 256 b)) :
    stepInst c I env st (.base (.bin .add op1 op2)) =
      .ok [.int 256 ((a + b) % 2 ^ 256)] st := by
  simp only [stepInst, h1, h2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
    Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval,
    Fe.Sonatina.wrap, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hm : (((a : Int) + (b : Int)) % (2 ^ 256 : Int)).toNat = (a + b) % 2 ^ 256 := by omega
  rw [hm]

theorem stepInst_uaddo_u256_ok {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv}
    {st : Fe.Sonatina.H.State} {op1 op2 : Fe.Sonatina.Operand} {a b : Nat}
    (h1 : evalOp env op1 = some (.int 256 a)) (h2 : evalOp env op2 = some (.int 256 b))
    (hsum : a + b < 2 ^ 256) :
    stepInst c I env st (.base (.ovf .uaddo op1 op2)) =
      .ok [.int 256 (a + b), .int 1 0] st := by
  simp only [stepInst, h1, h2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
    beq_self_eq_true, ↓reduceIte, Fe.Sonatina.OvfOp.eval, Fe.Sonatina.H.State.word,
    Fe.Sonatina.H.Val.word, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
    Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, bne_self_eq_false, Bool.false_or,
    Bool.false_eq_true]
  have hm : (((a : Int) + (b : Int)) % (2 ^ 256 : Int)).toNat = a + b := by omega
  have hf : ¬(a + b ≥ 2 ^ 256) := by omega
  simp only [hm, decide_eq_true_eq, hf, ↓reduceIte]

theorem stepInst_usubo_u256_ok {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv}
    {st : Fe.Sonatina.H.State} {op1 op2 : Fe.Sonatina.Operand} {a b : Nat}
    (h1 : evalOp env op1 = some (.int 256 a)) (h2 : evalOp env op2 = some (.int 256 b))
    (ha : a < 2 ^ 256) (hle : b ≤ a) :
    stepInst c I env st (.base (.ovf .usubo op1 op2)) =
      .ok [.int 256 (a - b), .int 1 0] st := by
  simp only [stepInst, h1, h2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
    beq_self_eq_true, ↓reduceIte, Fe.Sonatina.OvfOp.eval, Fe.Sonatina.H.State.word,
    Fe.Sonatina.H.Val.word, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
    Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, bne_self_eq_false, Bool.false_or,
    Bool.false_eq_true]
  have hm : (((a : Int) - (b : Int)) % (2 ^ 256 : Int)).toNat = a - b := by omega
  have hf : ¬(a < b) := by omega
  simp only [hm, decide_eq_true_eq, hf, ↓reduceIte]

theorem stepInst_sub_u256 {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv}
    {st : Fe.Sonatina.H.State} {op1 op2 : Fe.Sonatina.Operand} {a b : Nat}
    (h1 : evalOp env op1 = some (.int 256 a)) (h2 : evalOp env op2 = some (.int 256 b))
    (ha : a < 2 ^ 256) (hle : b ≤ a) :
    stepInst c I env st (.base (.bin .sub op1 op2)) =
      .ok [.int 256 (a - b)] st := by
  simp only [stepInst, h1, h2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
    Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval,
    Fe.Sonatina.wrap, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hm : (((a : Int) - (b : Int)) % (2 ^ 256 : Int)).toNat = a - b := by omega
  rw [hm]

theorem stepInst_gt_u256 {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv}
    {st : Fe.Sonatina.H.State} {op1 op2 : Fe.Sonatina.Operand} {a b : Nat}
    (h1 : evalOp env op1 = some (.int 256 a)) (h2 : evalOp env op2 = some (.int 256 b)) :
    stepInst c I env st (.base (.cmp .gt op1 op2)) =
      .ok [.int 1 (if a > b then 1 else 0)] st := by
  simp only [stepInst, h1, h2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
    beq_self_eq_true, ↓reduceIte, Fe.Sonatina.CmpOp.eval, Fe.Sonatina.H.State.word,
    Fe.Sonatina.H.Val.word]
  by_cases h : a > b
  · simp [h]
  · simp [h]

theorem stepInst_and_u256 {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv}
    {st : Fe.Sonatina.H.State} {op1 op2 : Fe.Sonatina.Operand} {a b : Nat}
    (h1 : evalOp env op1 = some (.int 256 a)) (h2 : evalOp env op2 = some (.int 256 b)) :
    stepInst c I env st (.base (.bin .and op1 op2)) =
      .ok [.int 256 (a &&& b)] st := by
  simp only [stepInst, h1, h2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
    Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval,
    bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]



theorem placeBase_capTarget_eq {pb : PlaceBase} {n : Nat}
    (h : (pb == PlaceBase.capabilityTarget n) = true) : pb = PlaceBase.capabilityTarget n := by
  cases pb with
  | capabilityTarget m => have hm : m = n := beq_iff_eq.mp h; rw [hm]
  | _ => cases h

@[simp] theorem jumpArgs_nil_env (fr : Frame) (b : BlockId) : (fr.jumpArgs b [] []).env = fr.env := rfl
@[simp] theorem jumpArgs_nil_body (fr : Frame) (b : BlockId) : (fr.jumpArgs b [] []).body = fr.body := rfl
@[simp] theorem jumpArgs_nil_block (fr : Frame) (b : BlockId) : (fr.jumpArgs b [] []).block = b := rfl
@[simp] theorem jumpArgs_nil_stmt (fr : Frame) (b : BlockId) : (fr.jumpArgs b [] []).stmt = 0 := rfl
@[simp] theorem jumpArgs_nil_work (fr : Frame) (b : BlockId) : (fr.jumpArgs b [] []).work = [] := rfl
@[simp] theorem jumpArgs_nil_sessions (fr : Frame) (b : BlockId) : (fr.jumpArgs b [] []).sessions = fr.sessions := rfl
@[simp] theorem jumpArgs_nil_borrows (fr : Frame) (b : BlockId) : (fr.jumpArgs b [] []).borrows = fr.borrows := rfl
@[simp] theorem jumpArgs_nil_pending (fr : Frame) (b : BlockId) : (fr.jumpArgs b [] []).pending = fr.pending := rfl

theorem step_load_capField0 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World}
    {sid v car : Nat} {pl : Fe.IR.Place} {md : ReadMode} {c : Nat} {path : List CellStep}
    {x : Value} {fs : Array Value} {fv : Value}
    (hat : AtStmt fr blk ⟨sid, .define v (.load pl md)⟩)
    (hplB : pl.base = .capabilityTarget car) (hplP : pl.path = #[.field 0])
    (hcar : fr.env[car]? = some (some (.ref (.cell c path))))
    (hcap : hasCapFieldDS P fr.body car 0 = true)
    (hcell : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg fs))
    (hfv : fs[0]? = some fv) (hvlt : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v fv).succ :: rest⟩ s w := by
  unfold hasCapFieldDS at hcap
  cases hvi : fr.body.values[car]? with
  | none => rw [hvi] at hcap; cases hcap
  | some vi =>
    rw [hvi] at hcap; dsimp only at hcap
    cases hti : P.types[vi.ty]? with
    | none => rw [hti] at hcap; cases hcap
    | some ti =>
      rw [hti] at hcap; dsimp only at hcap
      cases htk : ti.kind with
      | capability acc sty =>
        rw [htk] at hcap; dsimp only at hcap
        cases hsi : P.types[sty]? with
        | none => rw [hsi] at hcap; cases hcap
        | some si =>
          rw [hsi] at hcap; dsimp only at hcap
          cases hsk : si.kind with
          | struct sfs =>
            rw [hsk] at hcap
            have hflt : 0 < sfs.size := by simpa using hcap
            have hplEq : pl = ⟨.capabilityTarget car, #[.field 0], pl.ty⟩ := by
              cases pl; dsimp only at hplB hplP; subst hplB; subst hplP; rfl
            have hvt : (fr.valueTy car : InterpM Fe.EVM.Env World TypeId) = pure vi.ty := by
              simp [Frame.valueTy, hvi, expectSome_some]
            have hfs : Fe.Sem.fieldTys si = some (sfs.map (·.ty)) := by simp [Fe.Sem.fieldTys, hsk]
            have hft : (sfs.map (·.ty))[0]? = some (sfs[0]).ty := by simp [Array.getElem?_eq_getElem hflt]
            have hstep1 : StepTo P host I ⟨fr :: rest⟩ s w
                ⟨{ fr with work := [.walk (.cell c path) sty [.field 0] (.load v pl.ty)] } :: rest⟩ s w := by
              unfold StepTo; rw [step_atStmt P host hat, hplEq]
              simp only [execStatement, statementWork, placeBase, Frame.value, hcar, hvt, expectSome_some, pure_bind,
                selectAccess, typeInfo, hti, htk, pinRef]
              rfl
            have hgetApp : x.get (path ++ [CellStep.field 0]) = .ok fv := by
              rw [Fe.Sem.Value.get_append, hget]; dsimp only [bind, Except.bind]; simp [Value.get, hfv]
            have hstTy : (stepTy P sty (.field 0) : InterpM Fe.EVM.Env World TypeId) = pure (sfs[0]).ty :=
              stepTy_field hsi (by rw [hfs]; simp [hft])
            have hstep2 : StepTo P host I
                ⟨{ fr with work := [.walk (.cell c path) sty [.field 0] (.load v pl.ty)] } :: rest⟩ s w
                ⟨{ fr with work := [.define v fv] } :: rest⟩ s w := by
              unfold StepTo
              simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep,
                hstTy, typeInfo, hsi, pinRef, afterPlace, loadRef,
                StateT.run_map, StateT.run_bind, readCell_run hcell hgetApp, pure_bind]
              rfl
            have hstep3 : StepTo P host I ⟨{ fr with work := [.define v fv] } :: rest⟩ s w
                ⟨(fr.setVal v fv).succ :: rest⟩ s w :=
              stepTo_define P host I hat.flags hat.block hat.stmt rfl hvlt
            exact .step hstep1 (.step hstep2 (.single hstep3))
          | _ => rw [hsk] at hcap; cases hcap
      | _ => rw [htk] at hcap; cases hcap

theorem step_define_projectField {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid v k : Nat} {op : Operand} {fs : Array Value} {fk : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.projectValue op #[.field k])⟩)
    (hx : fr.env[op.value]? = some (some (.agg fs))) (hfk : fs[k]? = some fk) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v fk).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P host hat]
  have hfold : ((#[Step.field k].foldlM (projectValue fr) (.agg fs) : InterpM Env World Value)) = pure fk := by
    rw [← Array.foldlM_toList]
    simp only [List.foldlM_cons, List.foldlM_nil, projectValue, hfk, expectSome_some, pure_bind]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hx, pure_bind, hfold, define_eq hv,
    next_eq (fr := fr.setVal v fk) hat.flags hat.block hat.stmt]
  rfl

theorem step_define_aggMake2 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid v : Nat} {ty : TypeId} {o0 o1 : Operand} {x0 x1 : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.aggregateMake ty #[o0, o1])⟩)
    (h0 : fr.env[o0.value]? = some (some x0)) (h1 : fr.env[o1.value]? = some (some x1))
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.agg #[x0, x1])).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Array.mapM_eq_mapM_toList, List.mapM_cons,
    List.mapM_nil, Frame.value, h0, h1, pure_bind, map_pure, define_eq hv,
    next_eq (fr := fr.setVal v (.agg #[x0, x1])) hat.flags hat.block hat.stmt]
  rfl

theorem step_define_aggMake3 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid v : Nat} {ty : TypeId} {o0 o1 o2 : Operand} {x0 x1 x2 : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.aggregateMake ty #[o0, o1, o2])⟩)
    (h0 : fr.env[o0.value]? = some (some x0)) (h1 : fr.env[o1.value]? = some (some x1))
    (h2 : fr.env[o2.value]? = some (some x2)) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.agg #[x0, x1, x2])).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Array.mapM_eq_mapM_toList, List.mapM_cons,
    List.mapM_nil, Frame.value, h0, h1, h2, pure_bind, map_pure, define_eq hv,
    next_eq (fr := fr.setVal v (.agg #[x0, x1, x2])) hat.flags hat.block hat.stmt]
  rfl

theorem atReturn_none_ds {fr : Frame} {blk : Block}
    (hf : NoFlags fr.body) (hb : fr.body.blocks[fr.block]? = some blk)
    (hs : blk.statements[fr.stmt]? = none) (ht : blk.terminator = .return none)
    (hw : fr.work = []) (hss : fr.sessions = #[]) (hbr : fr.borrows = #[]) :
    AtReturn fr unitValue :=
  atReturn_of hf hb hs ht hw hss hbr (by simp [RetVal])

/-! ## Section 2: Low-Level Paired Recognizers & Soundness -/

/-- `<std::abi::sol::Sol as core::abi::Abi>::decode_error`: `evm_revert 0 0` / `RevertEmpty`. -/
def decodeErrorOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  (match U.func? gU with
   | some f =>
     match f.params, f.blocks.head? with
     | [], some b0 =>
       b0.phis.isEmpty && b0.body.isEmpty &&
       match b0.term with
       | .base (.jump bid1) =>
         match f.block? bid1 with
         | some b1 =>
           b1.phis.isEmpty && b1.body.isEmpty &&
           b1.term == .base (.evmRevert (.imm 256 0) (.imm 256 0))
         | none => false
       | _ => false
     | _, _ => false
   | none => false) &&
  (match bodyOf P gN with
   | some b =>
     simpleBody P b 0 [] && b.blocks.size == 1 &&
     match b.blocks[0]? with
     | some blk =>
       blk.params.isEmpty &&
       match blk.statements.toList, blk.terminator with
       | [⟨_, .define _ (.call _ revN args effs)⟩], .unreachable =>
         args.isEmpty && effs.isEmpty &&
         builtinIs P revN .RevertEmpty (fun ps => ps.isEmpty)
       | _, _ => false
     | none => false
   | none => false)

theorem decodeError_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {st : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : decodeErrorOk P S.module gU gN = true)
    (hrun : ExecFunc S I gU [] st o) :
    o = .halt (.ends (.error (.revert .empty))) ∧
    ExitsWith P (specHost regionLen creations) I gN #[] #[] rest s w (.revert .empty) := by
  unfold decodeErrorOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hu, hn⟩ := hok
  constructor
  · cases hf : S.module.func? gU with
    | none => rw [hf] at hu; cases hu
    | some f =>
      rw [hf] at hu; dsimp only at hu
      generalize hp : f.params = ps at hu; generalize hb0 : f.blocks.head? = mh at hu
      split at hu; swap; · cases hu
      rename_i b0
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hu
      obtain ⟨⟨hb0p, hb0b⟩, hrest⟩ := hu
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hrest
            obtain ⟨⟨hb1p, hb1b⟩, ht1⟩ := hrest
            have hblks0 := execFunc_enter_0 hf hp hb0 hrun
            obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
            rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
            have hblks1 := hblocks_jump_next_ds ht0 hres0
            obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
            rw [hb1b] at hbm1; have h1eq := hbody_nil_eq hbm1; subst h1eq
            rw [ht1] at hres1
            rcases hres1 with ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨out, ht, ho⟩
            · rw [stepTerm_evmRevert_0] at ht; cases ht
            · rw [stepTerm_evmRevert_0] at ht; cases ht
            · rw [stepTerm_evmRevert_0] at ht; cases ht; exact ho
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest
  · cases hb : bodyOf P gN with
    | none => rw [hb] at hn; cases hn
    | some b =>
      rw [hb] at hn; simp only [Bool.and_eq_true, beq_iff_eq] at hn
      obtain ⟨⟨hsb, _⟩, hblk0⟩ := hn
      cases h0 : b.blocks[0]? with
      | none => rw [h0] at hblk0; cases hblk0
      | some blk0 =>
        rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
        obtain ⟨_, hst⟩ := hblk0
        split at hst; swap; · cases hst
        rename_i sid0 v0 sp0 revN args effs hs0 ht0
        simp only [Bool.and_eq_true, Array.isEmpty_iff] at hst
        obtain ⟨⟨haE, heE⟩, hbi⟩ := hst
        subst haE; subst heE
        have hnf := simpleBody_noFlags hsb
        have hent0 := simpleBody_entry hsb
        have hent := enterSimpleBody0 (host := specHost regionLen creations) (I := I) (s := s) (w := w) hb hsb
        let fr0 := frame0 gN b #[] s.cells.size
        obtain ⟨fn, ps, res, tyArgs, hfn, hfk, hpsE⟩ := builtinIs_spec hbi
        have hpsNil : ps = #[] := Array.isEmpty_iff.mp hpsE
        subst hpsNil
        have hex := stepExits_revertEmpty (P := P) (host := specHost regionLen creations) (I := I)
          (fr := fr0) (blk := blk0) (rest := rest) (s := s) (w := w)
          ⟨hnf, by simp [fr0, frame0, hent0, h0], by rw [← Array.getElem?_toList, hs0]; rfl, rfl⟩
          hfn hfk
        exact .inr ⟨fr0, s, w, _, s, w, hent, .refl _ _ _, hex⟩

/-- `<std::evm::calldata::CallData as core::abi::ByteSource>::word_at`. -/
def callDataWordAtOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  (match U.func? gU with
   | some f =>
     match f.params, f.blocks.head? with
     | [(p0, t0), (p1, .int 256)], some b0 =>
       isSingleI256Struct U t0 && p0 != p1 && b0.phis.isEmpty && b0.body.isEmpty &&
       match b0.term with
       | .base (.jump bid1) =>
         match f.block? bid1 with
         | some b1 =>
           b1.phis.isEmpty &&
           match b1.body, b1.term with
           | [⟨[(vBase, .int 256)], .extractConst (.var p0') 0⟩,
              ⟨[(vOff, .int 256)], .base (.bin .add (.var vBase') (.var p1'))⟩,
              ⟨[(vWord, .int 256)], .base (.evm .calldataLoad [.var vOff'])⟩],
             .base (.ret [.var vWord']) =>
             p0' == p0 && vBase != p1 && vBase' == vBase && p1' == p1 && vOff' == vOff && vWord' == vWord
           | _, _ => false
         | none => false
       | _ => false
     | _, _ => false
   | none => false) &&
  (match bodyOf P gN with
   | some b =>
     simpleBody P b 2 [0] && b.blocks.size == 1 &&
     match b.blocks[0]? with
     | some blk =>
       blk.params.isEmpty &&
       match blk.statements.toList, blk.terminator with
       | [⟨_, .define vBase (.load pl0 _)⟩,
          ⟨_, .define vPos (.forward f1)⟩,
          ⟨_, .define vOff (.binary (.add .wrapping) lhs rhs)⟩,
          ⟨_, .define vWord (.call _ cdlN argsC effsC)⟩],
         .return (some ro) =>
         vBase < b.values.size && vPos < b.values.size && vOff < b.values.size && vWord < b.values.size &&
         vBase != 1 && vPos != vBase &&
         hasCapFieldDS P b 0 0 && pl0.base == .capabilityTarget 0 && projFieldIs pl0.path 0 &&
         f1.value == 1 && lhs.value == vBase && rhs.value == vPos && isU256Val P b vBase &&
         callArgsIs argsC effsC [vOff] &&
         builtinIs P cdlN .CallDataLoad (fun ps => match ps.toList with
           | [pty] => P.types[pty]?.isSome && isIntTy P (unwrapViewTy P pty) 256 false
           | _ => false) &&
         (match P.funcs[cdlN]? with
          | some fn => match fn.kind with | .intrinsic _ _ res _ => isIntTy P res 256 false | _ => false
          | none => false) &&
         ro.value == vWord
       | _, _ => false
     | none => false
   | none => false)

theorem callDataWordAt_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {c : Nat} {path : List CellStep} {x : Value}
    {base pos : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : callDataWordAtOk P S.module gU gN = true)
    (hwrel : WorldRel w st)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.int base]))
    (_hbase : base < 2 ^ 256) (_hpos : pos < 2 ^ 256)
    (hrun : ExecFunc S I gU [.agg [.int 256 base], .int 256 pos] st o) :
    ∃ (u : UInt256),
      o = .ret [.int 256 u.toNat] st ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c path), .int pos] #[] rest s w
        (.int u.toNat) s w := by
  unfold callDataWordAtOk at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨hu, hn⟩ := hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hu; cases hu
  | some f =>
    rw [hf] at hu; dsimp only at hu
    generalize hp : f.params = ps at hu; generalize hb0 : f.blocks.head? = mh at hu
    split at hu; swap; · cases hu
    rename_i p0 t0 p1 b0
    simp only [Bool.and_eq_true, bne_iff_ne, List.isEmpty_iff] at hu
    obtain ⟨⟨⟨⟨_, hne⟩, hb0p⟩, hb0b⟩, hrest⟩ := hu
    cases ht0 : b0.term with
    | base bt0 =>
      cases bt0 with
      | jump bid1 =>
        rw [ht0] at hrest; dsimp only at hrest
        cases hb1 : f.block? bid1 with
        | none => rw [hb1] at hrest; cases hrest
        | some b1 =>
          rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
          obtain ⟨hb1p, hb1s⟩ := hrest
          split at hb1s; swap; · cases hb1s
          rename_i vBase p0' vOff vBase' p1' vWord vOff' vWord' h1b h1t
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb1s
          obtain ⟨rfl, hvBase1, rfl, rfl, rfl, rfl⟩ := hb1s
          obtain ⟨env0, hp0, hp1, hblks0⟩ := execFunc_enter_2 hf hp hne hb0 hrun
          obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
          rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
          have hblks1 := hblocks_jump_next_ds ht0 hres0
          obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
          rw [h1b] at hbm1
          obtain ⟨env1, hbv1, hbm1_1⟩ := hbody_step_ok_ds hbm1 (by simp [stepInst, evalOp, hp0]; exact ⟨rfl, rfl⟩)
          have he1 := bindVals_one_eq hbv1; subst he1
          obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1
            (stepInst_add_u256 (a := base) (b := pos) (by simp [evalOp]) (by simp [evalOp, insert_ne hvBase1, hp1]))
          have he2 := bindVals_one_eq hbv2; subst he2
          have hqLt : (base + pos) % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
          obtain ⟨u, hstepU, hspecN⟩ := stepInst_word1 (c := S.ctx) (I := I)
            (env := (env0.insert vBase' (.int 256 base)).insert vOff' (.int 256 ((base + pos) % 2 ^ 256)))
            (st := st) (name := .CallDataLoad) (eop := .calldataLoad) (o := .var vOff')
            (q := (base + pos) % 2 ^ 256) rfl hqLt (by simp [evalOp])
          obtain ⟨env3, hbv3, hbm1_3⟩ := hbody_step_ok_ds hbm1_2 hstepU
          have he3 := bindVals_one_eq hbv3; subst he3
          have h1eq := hbody_nil_eq hbm1_3; subst h1eq
          have hoU := hblocks_ret_vals_ds h1t (by simp [evalOp]; rfl) hres1
          refine ⟨u, hoU, ?_⟩
          -- N-side
          cases hb : bodyOf P gN with
          | none => rw [hb] at hn; cases hn
          | some b =>
            rw [hb] at hn; simp only [Bool.and_eq_true, beq_iff_eq] at hn
            obtain ⟨⟨hsb, _⟩, hblk0⟩ := hn
            cases h0 : b.blocks[0]? with
            | none => rw [h0] at hblk0; cases hblk0
            | some blk0 =>
              rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
              obtain ⟨_, hst⟩ := hblk0
              split at hst; swap; · cases hst
              rename_i sid0 vBaseN pl0 md0 sid1 vPosN f1 sid2 vOffN lhs rhs sid3 vWordN sp3 cdlN argsC effsC ro hs0 htN
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, and_assoc] at hst
              obtain ⟨hvBaseLt, hvPosLt, hvOffLt, hvWordLt, hvBase1N, hvPosB, hcap0, hplB, hplP, hf1, hlhs, hrhs, htyBase, haC, hbi, hresInt, hro⟩ := hst
              have hnf := simpleBody_noFlags hsb
              have hent0 := simpleBody_entry hsb
              have hvalLe := simpleBody_valLe hsb
              have hplPEq := projFieldIs_eq hplP
              have hent := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
                (v0 := .ref (.cell c path)) (v1 := .int pos) (s := s) (w := w) hb hsb
                (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
              let fr0 := ((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c path))).setVal 1 (.int pos)
              have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
              have hSt : ∀ (k : Nat) st_k, (([⟨sid0, .define vBaseN (.load pl0 md0)⟩,
                  ⟨sid1, .define vPosN (.forward f1)⟩,
                  ⟨sid2, .define vOffN (.binary (.add .wrapping) lhs rhs)⟩,
                  ⟨sid3, .define vWordN (.call sp3 cdlN argsC effsC)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
                  blk0.statements[k]? = some st_k := by
                intro k st_k hk; rw [← Array.getElem?_toList, hs0]; exact hk
              have hst0 := step_load_capField0 (host := specHost regionLen creations) (I := I)
                (fr := fr0) (blk := blk0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr0, frame0, hent0, h0], hSt 0 _ rfl, rfl⟩
                (placeBase_capTarget_eq hplB) hplPEq (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega])
                hcap0 hc hget rfl (by rw [h0sz]; exact hvBaseLt)
              let fr1 := (fr0.setVal vBaseN (.int base)).succ
              have hst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr1) (blk := blk0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr1, fr0, frame0, hent0, h0], hSt 1 _ rfl, rfl⟩
                (by rw [hf1, show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hvBase1N.symm]; simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                (by simp [fr1, h0sz, hvPosLt])
              let fr2 := (fr1.setVal vPosN (.int pos)).succ
              have hviB : isIntTy P (b.values[vBaseN]!.ty) 256 false = true := by
                obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec htyBase
                have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                have hEq : b.values[vBaseN]! = vi := by rw [getElem!_pos b.values vBaseN hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                rw [hEq]; simp [isIntTy, hty, hti]
              have hst2 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr2) (blk := blk0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, h0], hSt 2 _ rfl, rfl⟩
                (by rw [hlhs, show fr2.env[vBaseN]? = fr1.env[vBaseN]? from succ_setVal_env_ne hvPosB.symm]; exact succ_setVal_env_self (by rw [h0sz]; exact hvBaseLt))
                (by rw [hrhs]; exact succ_setVal_env_self (by simp [fr1, h0sz, hvPosLt]))
                (by rw [hlhs]; exact htyBase)
                (by rw [hlhs]; exact binaryValue_u256_addWrap hviB)
                (by simp [fr2, fr1, h0sz, hvOffLt])
              let fr3 := (fr2.setVal vOffN (.int ((base + pos) % 2 ^ 256 : Nat))).succ
              obtain ⟨heC, hmaC⟩ := mapM_args_1_ds (fr := fr3) haC
                (by exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hvOffLt]))
              subst heC
              obtain ⟨fn, ps, res, tyArgs, hfn, hfk, hps⟩ := builtinIs_spec hbi
              rw [hfn] at hresInt; dsimp only at hresInt; rw [hfk] at hresInt
              split at hps; swap; · cases hps
              rename_i pty hpl
              simp only [Bool.and_eq_true] at hps
              obtain ⟨hptySome, hptyInt⟩ := hps
              have hpsEq : ps = #[pty] := Array.toList_inj.mp (by simpa using hpl)
              subst hpsEq
              have hsc := scalarArgs_single_nonref (P := P) (host := specHost regionLen creations)
                (keepViews := false) (p0 := pty) (v0 := .int ((base + pos) % 2 ^ 256 : Nat))
                hptySome (fun _ h => by cases h)
              have hspecW := hspecN (regionLen := regionLen) (creations := creations) hwrel
              have huLt : u.toNat < 2 ^ 256 := u.val.isLt
              have hwt : wordTy? P pty = some (unwrapViewTy P pty) := by
                unfold isIntTy unwrapViewTy at hptyInt
                unfold wordTy? scalarTy? unwrapViewTy
                cases h1 : P.types[pty]? with
                | none => simp [h1] at hptySome
                | some ti =>
                  simp only [h1, Option.map_some] at hptyInt ⊢
                  cases hk1 : ti.kind with
                  | capability _ inner =>
                    simp only [hk1] at hptyInt ⊢
                    cases h2 : P.types[inner]? with
                    | none => simp [h2] at hptyInt
                    | some ti2 =>
                      simp only [h2, beq_iff_eq] at hptyInt
                      simp [Option.filter, h2, hptyInt]
                  | _ =>
                    simp only [hk1] at hptyInt ⊢
                    simp only [h1, beq_iff_eq] at hptyInt
                    simp [Option.filter, h1, hptyInt]
              have hresTy : intTy? P res = some (.mk 256 false) := by
                dsimp only at hresInt; unfold isIntTy at hresInt; unfold intTy?
                cases h1 : P.types[res]? with
                | none => simp [h1] at hresInt
                | some ti =>
                  simp only [h1, beq_iff_eq] at hresInt
                  cases ti with
                  | mk name kind mem stor pin =>
                    dsimp only at hresInt ⊢; subst hresInt; rfl
              have hhint : ((intrinsic P (specHost regionLen creations) (.builtin .CallDataLoad) #[pty] res tyArgs
                  #[.int ((base + pos) % 2 ^ 256 : Nat)]).run s).run.exec I w =
                  some (.ok (.ok (.int u.toNat, s), w)) := by
                rw [intrinsic_word1 (eop := .calldataLoad) rfl hwt hresTy]
                have hqMod : ((((base + pos) % 2 ^ 256 : Nat) : Int) % (wordMod : Int)).toNat = (base + pos) % 2 ^ 256 := by
                  unfold wordMod; omega
                have hcd : ((specHost regionLen creations).callDataRead ((base + pos) % 2 ^ 256) 32).exec I w =
                    some (.ok (I.calldata.readWithPadding ((base + pos) % 2 ^ 256) 32, w)) := rfl
                dsimp only at hspecW
                simp only [hqMod, Fe.M.exec_bind, go_liftHost, hcd, StateT.run_bind, ExceptT.run_bind,
                  StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure] at hspecW ⊢
                have hm' : bytesNat (I.calldata.readWithPadding ((base + pos) % 2 ^ 256) 32) % 2 ^ 256 = u.toNat := by
                  simpa using hspecW
                simp only [Fe.Sem.IntTy.ofPattern, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  hm']
              have hst3 := step_call_builtin_define (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr3) (blk := blk0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hent0, h0], hSt 3 _ rfl, rfl⟩
                hmaC hfn hfk ⟨by decide, by decide, by decide, by decide, by decide⟩ hsc hhint
                (by simp [fr3, fr2, fr1, h0sz, hvWordLt])
              let fr4 := (fr3.setVal vWordN (.int u.toNat)).succ
              have hret : AtReturn fr4 (.int u.toNat) :=
                atReturn_some_ds hnf (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hent0, h0])
                  (by rw [← Array.getElem?_toList, hs0]; rfl) htN rfl
                  (by simp [fr4, fr3, fr2, fr1, fr0, frame0]) (by simp [fr4, fr3, fr2, fr1, fr0, frame0])
                  (by rw [hro]; exact succ_setVal_env_self (by simp [fr3, fr2, fr1, h0sz, hvWordLt]))
              exact ⟨fr0, s, w, fr4, hent, hst0.trans ((Steps.single hst1).trans ((Steps.single hst2).trans (.single hst3))), hret⟩
      | _ => rw [ht0] at hrest; cases hrest
    | _ => rw [ht0] at hrest; cases hrest


/-- `core::abi::checked_frame_end<Sol>`: validates `pos + size ≤ input_len`, else calls `decode_error`. -/
def checkedFrameEndOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 3 [] && b.blocks.size == 5 &&
    (match f.params, f.blocks.head? with
     | [(p0, .int 256), (p1, .int 256), (p2, .int 256)], some b0 =>
       [p0, p1, p2].Nodup && b0.phis.isEmpty && b0.body.isEmpty &&
       match b0.term with
       | .base (.jump bid1) =>
         match f.block? bid1 with
         | some b1 =>
           b1.phis.isEmpty &&
           match b1.body, b1.term with
           | [⟨[(vGt1, .int 1)], .base (.cmp .gt (.var p0a) (.var p2a))⟩],
             .base (.br (.var vGt1') bidErr bid5) =>
             p0a == p0 && p2a == p2 && vGt1' == vGt1 && vGt1 != p0 && vGt1 != p1 && vGt1 != p2 &&
             match f.block? bidErr, f.block? bid5 with
             | some bErr, some b5 =>
               bErr.phis.isEmpty && b5.phis.isEmpty &&
               match bErr.body, bErr.term, b5.body, b5.term with
               | [⟨[], .base (.call gErrU [])⟩], .base .unreachable,
                 [⟨[(vRem, .int 256)], .base (.bin .sub (.var p2b) (.var p0b))⟩,
                  ⟨[(vGt2, .int 1)], .base (.cmp .gt (.var p1a) (.var vRem'))⟩],
                 .base (.br (.var vGt2') bidErr2 bid3) =>
                 p2b == p2 && p0b == p0 && p1a == p1 && vRem != p0 && vRem != p1 && vRem' == vRem &&
                 vGt2 != p0 && vGt2 != p1 && vGt2' == vGt2 && bidErr2 == bidErr &&
                 match f.block? bid3 with
                 | some b3 =>
                   b3.phis.isEmpty && b3.body.isEmpty &&
                   match b3.term with
                   | .base (.jump bid4) =>
                     match f.block? bid4 with
                     | some b4 =>
                       b4.phis.isEmpty &&
                       match b4.body, b4.term with
                       | [⟨[(vSum, .int 256)], .base (.bin .add (.var p0c) (.var p1b))⟩],
                         .base (.ret [.var vSum']) =>
                         p0c == p0 && p1b == p1 && vSum' == vSum &&
                         match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]?, b.blocks[4]? with
                         | some nb0, some nb1, some nb2, some nb3, some nb4 =>
                           nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty &&
                           nb3.params.isEmpty && nb4.params.isEmpty &&
                           (match nb0.statements.toList, nb0.terminator with
                            | [⟨_, .define nP0 (.forward f0)⟩,
                               ⟨_, .define nP2 (.forward f2)⟩,
                               ⟨_, .define nC1 (.binary (.comp .gt) l1 r1)⟩],
                              .branch c1 t1 e1 =>
                              nP0 < b.values.size && nP2 < b.values.size && nC1 < b.values.size &&
                              nP0 != 0 && nP0 != 1 && nP0 != 2 &&
                              nP2 != 0 && nP2 != 1 && nP2 != 2 && nP2 != nP0 &&
                              nC1 != 0 && nC1 != 1 && nC1 != 2 &&
                              f0.value == 0 && f2.value == 2 && l1.value == nP0 && r1.value == nP2 &&
                              isU256Val P b nP0 && c1.value == nC1 &&
                              t1.block == 1 && t1.args.isEmpty && e1.block == 4 && e1.args.isEmpty
                            | _, _ => false) &&
                           (match nb1.statements.toList, nb1.terminator with
                            | [⟨_, .define _ (.call _ gErrN aE eE)⟩], .unreachable =>
                              aE.isEmpty && eE.isEmpty && decodeErrorOk P U gErrU gErrN
                            | _, _ => false) &&
                           (match nb2.statements.toList, nb2.terminator with
                            | [⟨_, .define nU1 (.const cU1)⟩, ⟨_, .define nU2 (.forward fU)⟩], .goto t2 =>
                              nU1 < b.values.size && nU2 < b.values.size &&
                              nU1 != 0 && nU1 != 1 && nU2 != 0 && nU2 != 1 &&
                              sconstUnitIs cU1 && fU.value == nU1 && t2.block == 3 && t2.args.isEmpty
                            | _, _ => false) &&
                           (match nb3.statements.toList, nb3.terminator with
                            | [⟨_, .define nA0 (.forward fa0)⟩,
                               ⟨_, .define nA1 (.forward fa1)⟩,
                               ⟨_, .define nSum (.binary (.add .wrapping) la ra)⟩],
                              .return (some ro) =>
                              nA0 < b.values.size && nA1 < b.values.size && nSum < b.values.size &&
                              nA0 != 1 && nA1 != nA0 &&
                              fa0.value == 0 && fa1.value == 1 && la.value == nA0 && ra.value == nA1 &&
                              isU256Val P b nA0 && ro.value == nSum
                            | _, _ => false) &&
                           (match nb4.statements.toList, nb4.terminator with
                            | [⟨_, .define nS1 (.forward fs1)⟩,
                               ⟨_, .define nS2 (.forward fs2)⟩,
                               ⟨_, .define nS0 (.forward fs0)⟩,
                               ⟨_, .define nRem (.binary (.sub .wrapping) ls rs)⟩,
                               ⟨_, .define nC2 (.binary (.comp .gt) lc rc)⟩],
                              .branch c2 t2 e2 =>
                              nS1 < b.values.size && nS2 < b.values.size && nS0 < b.values.size &&
                              nRem < b.values.size && nC2 < b.values.size &&
                              nS1 != 0 && nS1 != 1 && nS1 != 2 &&
                              nS2 != 0 && nS2 != 1 && nS2 != nS1 &&
                              nS0 != 0 && nS0 != 1 && nS0 != nS1 && nS0 != nS2 &&
                              nRem != 0 && nRem != 1 && nRem != nS1 &&
                              nC2 != 0 && nC2 != 1 &&
                              fs1.value == 1 && fs2.value == 2 && fs0.value == 0 &&
                              ls.value == nS2 && rs.value == nS0 && isU256Val P b nS2 &&
                              lc.value == nS1 && rc.value == nRem && isU256Val P b nS1 &&
                              c2.value == nC2 &&
                              t2.block == 1 && t2.args.isEmpty && e2.block == 2 && e2.args.isEmpty
                            | _, _ => false)
                         | _, _, _, _, _ => false
                       | _, _ => false
                     | none => false
                   | _ => false
                 | none => false
               | _, _, _, _ => false
             | _, _ => false
           | _, _ => false
         | none => false
       | _ => false
     | _, _ => false)
  | _, _ => false

theorem checkedFrameEnd_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {pos sz inputLen : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : checkedFrameEndOk P S.module gU gN = true)
    (_hpos : pos < 2 ^ 256) (hsz : sz < 2 ^ 256) (hin : inputLen < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 pos, .int 256 sz, .int 256 inputLen] st o) :
    (pos + sz ≤ inputLen →
      o = .ret [.int 256 (pos + sz)] st ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.int pos, .int sz, .int inputLen] #[] rest s w
        (.int (pos + sz)) s w) ∧
    (inputLen < pos + sz →
      o = .halt (.ends (.error (.revert .empty))) ∧
      ExitsWith P (specHost regionLen creations) I gN #[.int pos, .int sz, .int inputLen] #[] rest s w
        (.revert .empty)) := by
  unfold checkedFrameEndOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 p1 p2 b0
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hrest
      obtain ⟨⟨⟨hnd, hb0p⟩, hb0b⟩, hrest⟩ := hrest
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hnd
      obtain ⟨⟨h01, h02⟩, h12, _⟩ := hnd
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            rename_i vGt1 p0a p2a vGt1' bidErr bid5 h1b h1t
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb1s
            obtain ⟨rfl, rfl, rfl, hg10, hg11, hg12, hrest2⟩ := hb1s
            cases hbE : f.block? bidErr with
            | none => rw [hbE] at hrest2; cases hrest2
            | some bErr =>
              cases hb5 : f.block? bid5 with
              | none => rw [hbE, hb5] at hrest2; cases hrest2
              | some b5 =>
                rw [hbE, hb5] at hrest2; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest2
                obtain ⟨⟨hbEp, hb5p⟩, hrest3⟩ := hrest2
                split at hrest3; swap; · cases hrest3
                rename_i gErrU vRem p2b p0b vGt2 p1a vRem' vGt2' bidErr2 bid3 hEb hEt h5b h5t
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hrest3
                obtain ⟨rfl, rfl, rfl, hr0, hr1U, rfl, hg20, hg21, rfl, rfl, hrest4⟩ := hrest3
                cases hb3 : f.block? bid3 with
                | none => rw [hb3] at hrest4; cases hrest4
                | some b3 =>
                  rw [hb3] at hrest4; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest4
                  obtain ⟨⟨hb3p, hb3b⟩, hrest4t⟩ := hrest4
                  cases ht3 : b3.term with
                  | base bt3 =>
                    cases bt3 with
                    | jump bid4 =>
                      rw [ht3] at hrest4t; dsimp only at hrest4t
                      cases hb4 : f.block? bid4 with
                      | none => rw [hb4] at hrest4t; cases hrest4t
                      | some b4 =>
                        rw [hb4] at hrest4t; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest4t
                        obtain ⟨hb4p, hb4s⟩ := hrest4t
                        split at hb4s; swap; · cases hb4s
                        rename_i vSum p0c p1b vSum' h4b h4t
                        simp only [Bool.and_eq_true, beq_iff_eq] at hb4s
                        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hnBlks⟩ := hb4s
                        cases hn0 : b.blocks[0]? with
                        | none => rw [hn0] at hnBlks; cases hnBlks
                        | some nb0 =>
                        cases hn1 : b.blocks[1]? with
                        | none => rw [hn0, hn1] at hnBlks; cases hnBlks
                        | some nb1 =>
                        cases hn2 : b.blocks[2]? with
                        | none => rw [hn0, hn1, hn2] at hnBlks; cases hnBlks
                        | some nb2 =>
                        cases hn3 : b.blocks[3]? with
                        | none => rw [hn0, hn1, hn2, hn3] at hnBlks; cases hnBlks
                        | some nb3 =>
                        cases hn4 : b.blocks[4]? with
                        | none => rw [hn0, hn1, hn2, hn3, hn4] at hnBlks; cases hnBlks
                        | some nb4 =>
                          rw [hn0, hn1, hn2, hn3, hn4] at hnBlks
                          simp only [Bool.and_eq_true, Array.isEmpty_iff, and_assoc] at hnBlks
                          obtain ⟨_, hp1, hp2, hp3, hp4, hnb0, hnb1, hnb2, hnb3, hnb4⟩ := hnBlks
                          split at hnb0; swap; · cases hnb0
                          rename_i s00 nP0 f0 s01 nP2 f2 s02 nC1 l1 r1 c1 t1 e1 hns0 hnt0
                          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb0
                          obtain ⟨hnP0Lt, hnP2Lt, hnC1Lt, hnP00, hnP01, hnP02,
                              hnP20, hnP21, hnP22, hnP2P0, hnC10, hnC11, hnC12, hf0, hf2, hl1, hr1,
                              htyP0, hc1, ht1B, ht1A, he1B, he1A⟩ := hnb0
                          split at hnb1; swap; · cases hnb1
                          rename_i s10 vE spE gErrN aE eE hns1 hnt1
                          simp only [Bool.and_eq_true, Array.isEmpty_iff] at hnb1
                          obtain ⟨⟨haEE, heEE⟩, herrOk⟩ := hnb1
                          subst haEE; subst heEE
                          -- Common U prefix (b0 -> b1)
                          obtain ⟨env0, hp0, hp1U, hp2U, hblks0⟩ := execFunc_enter_3 hf hp h01 h02 h12 hb0 hrun
                          obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                          rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
                          have hblks1 := hblocks_jump_next_ds ht0 hres0
                          obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                          rw [h1b] at hbm1
                          -- Common N prefix (nb0)
                          have hnf := simpleBody_noFlags hsb
                          have hent0 := simpleBody_entry hsb
                          have hvalLe := simpleBody_valLe hsb
                          have hent := enterSimpleBody3 (host := specHost regionLen creations) (I := I)
                            (v0 := .int pos) (v1 := .int sz) (v2 := .int inputLen) (s := s) (w := w) hb hsb
                            (fun _ _ hc => by simp at hc)
                          let fr0 := (((frame0 gN b #[] s.cells.size).setVal 0 (.int pos)).setVal 1 (.int sz)).setVal 2 (.int inputLen)
                          have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
                          have hSt0 : ∀ (k : Nat) st_k, (([⟨s00, .define nP0 (.forward f0)⟩, ⟨s01, .define nP2 (.forward f2)⟩,
                              ⟨s02, .define nC1 (.binary (.comp .gt) l1 r1)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb0.statements[k]? = some st_k := by
                            intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
                          have hfr0_0 : fr0.env[0]? = some (some (.int pos)) := by
                            simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]
                          have hfr0_1 : fr0.env[1]? = some (some (.int sz)) := by
                            simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]
                          have hfr0_2 : fr0.env[2]? = some (some (.int inputLen)) := by
                            simp [fr0, Frame.setVal, frame0, show 2 < b.values.size by omega]
                          have hnst0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                            (fr := fr0) (blk := nb0) (rest := rest) (s := s) (w := w)
                            ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
                            (by rw [hf0]; exact hfr0_0) (by rw [h0sz]; exact hnP0Lt)
                          let fr1 := (fr0.setVal nP0 (.int pos)).succ
                          have hnst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                            (fr := fr1) (blk := nb0) (rest := rest) (s := s) (w := w)
                            ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
                            (by rw [hf2, show fr1.env[2]? = fr0.env[2]? from succ_setVal_env_ne hnP02.symm]; exact hfr0_2) (by simp [fr1, h0sz, hnP2Lt])
                          let fr2 := (fr1.setVal nP2 (.int inputLen)).succ
                          have hnst2 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
                            (fr := fr2) (blk := nb0) (rest := rest) (s := s) (w := w)
                            ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                            (by rw [hl1, show fr2.env[nP0]? = fr1.env[nP0]? from succ_setVal_env_ne hnP2P0.symm]; exact succ_setVal_env_self (by rw [h0sz]; exact hnP0Lt))
                            (by rw [hr1]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnP2Lt]))
                            (by rw [hl1]; exact htyP0) (by simp [fr2, fr1, h0sz, hnC1Lt])
                          have herrBody : (nBodyOf P gErrN).isSome = true := by
                            unfold decodeErrorOk at herrOk; simp only [Bool.and_eq_true] at herrOk
                            cases hbe : bodyOf P gErrN with | none => rw [hbe] at herrOk; cases herrOk.2 | some _ => exact bodyOf_nBodyOf_isSome hbe
                          have hSt1 : nb1.statements[0]? = some ⟨s10, .define vE (.call spE gErrN #[] #[])⟩ := by
                            rw [← Array.getElem?_toList, hns1]; rfl
                          -- Helper for U/N when `pos ≤ inputLen` (enters b5 / nb4)
                          have hCaseLe : pos ≤ inputLen →
                              (pos + sz ≤ inputLen →
                                o = .ret [.int 256 (pos + sz)] st ∧
                                ReturnsTo P (specHost regionLen creations) I gN #[.int pos, .int sz, .int inputLen] #[] rest s w (.int (pos + sz)) s w) ∧
                              (inputLen < pos + sz →
                                o = .halt (.ends (.error (.revert .empty))) ∧
                                ExitsWith P (specHost regionLen creations) I gN #[.int pos, .int sz, .int inputLen] #[] rest s w (.revert .empty)) := by
                            intro hle
                            have hnotgt1 : ¬(pos > inputLen) := by omega
                            -- U: b1 -> b5
                            obtain ⟨env1, hbv1, hbm1_1⟩ := hbody_step_ok_ds hbm1 (by
                              refine Eq.trans (stepInst_gt_u256 (a := pos) (b := inputLen) (by simp [evalOp, hp0]) (by simp [evalOp, hp2U])) (by simp only [hnotgt1, ↓reduceIte]; rfl))
                            have he1 := bindVals_one_eq hbv1; subst he1
                            have h1eq := hbody_nil_eq hbm1_1; subst h1eq
                            have hblks5 := hblocks_br_next_ds (cond := false) h1t (by simp [evalOp]) hres1
                            simp only [Bool.false_eq_true, ↓reduceIte] at hblks5
                            obtain ⟨bo5, hbm5, hres5⟩ := hblocks_step_body hb5 hb5p hblks5
                            rw [h5b] at hbm5
                            obtain ⟨env2, hbv2, hbm5_1⟩ := hbody_step_ok_ds hbm5
                              (stepInst_sub_u256 (by simp [evalOp, insert_ne hg12, hp2U]) (by simp [evalOp, insert_ne hg10, hp0]) hin hle)
                            have he2 := bindVals_one_eq hbv2; subst he2
                            -- N: nb0 -> nb4
                            have hcmp1F : Fe.Sem.IntTy.compare .gt (pos : Int) (inputLen : Int) = false := by
                              simp [Fe.Sem.IntTy.compare]; omega
                            rw [hcmp1F] at hnst2
                            let fr3 := (fr2.setVal nC1 (.bool false)).succ
                            have hnbr0 := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := fr3) (blk := nb0) (tgtBlk := nb4) (cond := false) (rest := rest) (s := s) (w := w)
                              hnf (by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0]) (by rw [← Array.getElem?_toList, hns0]; rfl) rfl
                              hnt0 (by rw [hc1]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnC1Lt]))
                              (by simp [fr3, fr2, fr1, fr0, frame0, he1B, hn4]) hp4 (by simp [he1A])
                            simp only [Bool.false_eq_true, ↓reduceIte, he1B] at hnbr0
                            let frB4 := fr3.jumpArgs 4 [] []
                            split at hnb4; swap; · cases hnb4
                            rename_i s40 nS1 fs1 s41 nS2 fs2 s42 nS0 fs0 s43 nRem ls rs s44 nC2 lc rc c2 t2 e2 hns4 hnt4
                            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb4
                            obtain ⟨hnS1Lt, hnS2Lt, hnS0Lt, hnRemLt, hnC2Lt, hnS10, hnS11, hnS12, hnS20, hnS21, hnS2S1, hnS00, hnS01, hnS0S1, hnS0S2, hnRem0, hnRem1, hnRemS1, hnC20, hnC21, hfs1, hfs2, hfs0, hls, hrs, htyS2, hlc, hrc, htyS1, hc2, ht2B, ht2A, he2B, he2A⟩ := hnb4
                            have hSt4 : ∀ (k : Nat) st_k, (([⟨s40, .define nS1 (.forward fs1)⟩, ⟨s41, .define nS2 (.forward fs2)⟩,
                                ⟨s42, .define nS0 (.forward fs0)⟩, ⟨s43, .define nRem (.binary (.sub .wrapping) ls rs)⟩,
                                ⟨s44, .define nC2 (.binary (.comp .gt) lc rc)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb4.statements[k]? = some st_k := by
                              intro k st_k hk; rw [← Array.getElem?_toList, hns4]; exact hk
                            have hB4_0 : frB4.env[0]? = some (some (.int pos)) := by
                              simp only [jumpArgs_nil_env, frB4, fr3, fr2, fr1, succ_setVal_env_ne hnC10.symm,
                                succ_setVal_env_ne hnP20.symm, succ_setVal_env_ne hnP00.symm, hfr0_0]
                            have hB4_1 : frB4.env[1]? = some (some (.int sz)) := by
                              simp only [jumpArgs_nil_env, frB4, fr3, fr2, fr1, succ_setVal_env_ne hnC11.symm,
                                succ_setVal_env_ne hnP21.symm, succ_setVal_env_ne hnP01.symm, hfr0_1]
                            have hB4_2 : frB4.env[2]? = some (some (.int inputLen)) := by
                              simp only [jumpArgs_nil_env, frB4, fr3, fr2, fr1, succ_setVal_env_ne hnC12.symm,
                                succ_setVal_env_ne hnP22.symm, succ_setVal_env_ne hnP02.symm, hfr0_2]
                            have hnst40 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := frB4) (blk := nb4) (rest := rest) (s := s) (w := w)
                              ⟨hnf, by simp [frB4, fr3, fr2, fr1, fr0, frame0, hn4], hSt4 0 _ rfl, rfl⟩
                              (by rw [hfs1]; exact hB4_1) (by simp [frB4, fr3, fr2, fr1, h0sz, hnS1Lt])
                            let frB4_1 := (frB4.setVal nS1 (.int sz)).succ
                            have hnst41 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := frB4_1) (blk := nb4) (rest := rest) (s := s) (w := w)
                              ⟨hnf, by simp [frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn4], hSt4 1 _ rfl, rfl⟩
                              (by rw [hfs2]; simp only [frB4_1, succ_setVal_env_ne hnS12.symm, hB4_2]; rfl) (by simp [frB4_1, frB4, fr3, fr2, fr1, h0sz, hnS2Lt])
                            let frB4_2 := (frB4_1.setVal nS2 (.int inputLen)).succ
                            have hnst42 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := frB4_2) (blk := nb4) (rest := rest) (s := s) (w := w)
                              ⟨hnf, by simp [frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn4], hSt4 2 _ rfl, rfl⟩
                              (by rw [hfs0]; simp only [frB4_2, succ_setVal_env_ne hnS20.symm, frB4_1, succ_setVal_env_ne hnS10.symm, hB4_0]; rfl)
                              (by simp [frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnS0Lt])
                            let frB4_3 := (frB4_2.setVal nS0 (.int pos)).succ
                            have hviS2 : isIntTy P (b.values[nS2]!.ty) 256 false = true := by
                              obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec htyS2
                              have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                              have hEq : b.values[nS2]! = vi := by rw [getElem!_pos b.values nS2 hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                              rw [hEq]; simp [isIntTy, hty, hti]
                            have hnst43 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := frB4_3) (blk := nb4) (rest := rest) (s := s) (w := w)
                              ⟨hnf, by simp [frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn4], hSt4 3 _ rfl, rfl⟩
                              (by rw [hls]; simp only [frB4_3, succ_setVal_env_ne hnS0S2.symm]; exact succ_setVal_env_self (by simp [frB4_1, frB4, fr3, fr2, fr1, h0sz, hnS2Lt]))
                              (by rw [hrs]; exact succ_setVal_env_self (by simp [frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnS0Lt]))
                              (by rw [hls]; exact htyS2)
                              (by rw [hls]; exact binaryValue_u256_subWrap_le hviS2 hin hle)
                              (by simp [frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnRemLt])
                            let frB4_4 := (frB4_3.setVal nRem (.int ((inputLen - pos : Nat) : Int))).succ
                            have hnst44 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := frB4_4) (blk := nb4) (rest := rest) (s := s) (w := w)
                              ⟨hnf, by simp [frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn4], hSt4 4 _ rfl, rfl⟩
                              (by rw [hlc]; simp only [frB4_4, succ_setVal_env_ne hnRemS1.symm, frB4_3, succ_setVal_env_ne hnS0S1.symm,
                                  frB4_2, succ_setVal_env_ne hnS2S1.symm]; exact succ_setVal_env_self (by simp [frB4, fr3, fr2, fr1, h0sz, hnS1Lt]))
                              (by rw [hrc]; exact succ_setVal_env_self (by simp [frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnRemLt]))
                              (by rw [hlc]; exact htyS1) (by simp [frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnC2Lt])
                            have hPre4 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
                                ⟨frB4_4 :: rest⟩ s w :=
                              ((Steps.single hnst0).trans (.single hnst1)).trans
                                ((Steps.single hnst2).trans ((Steps.single hnbr0).trans
                                  ((Steps.single hnst40).trans ((Steps.single hnst41).trans
                                    ((Steps.single hnst42).trans (.single hnst43))))))
                            constructor
                            · intro hfit
                              have hnotgt2 : ¬(sz > inputLen - pos) := by omega
                              obtain ⟨env3, hbv3, hbm5_2⟩ := hbody_step_ok_ds hbm5_1 (by
                                refine Eq.trans (stepInst_gt_u256 (a := sz) (b := inputLen - pos) (by simp [evalOp, insert_ne hr1U, insert_ne hg11, hp1U]) (by simp [evalOp])) (by simp only [hnotgt2, ↓reduceIte]; rfl))
                              have he3 := bindVals_one_eq hbv3; subst he3
                              have h5eq := hbody_nil_eq hbm5_2; subst h5eq
                              have hblks3 := hblocks_br_next_ds (cond := false) h5t (by simp [evalOp]) hres5
                              simp only [Bool.false_eq_true, ↓reduceIte] at hblks3
                              obtain ⟨bo3, hbm3, hres3⟩ := hblocks_step_body hb3 hb3p hblks3
                              rw [hb3b] at hbm3; have h3eq := hbody_nil_eq hbm3; subst h3eq
                              have hblks4 := hblocks_jump_next_ds ht3 hres3
                              obtain ⟨bo4, hbm4, hres4⟩ := hblocks_step_body hb4 hb4p hblks4
                              rw [h4b] at hbm4
                              have hsumLt : pos + sz < 2 ^ 256 := by omega
                              obtain ⟨env4, hbv4, hbm4_1⟩ := hbody_step_ok_ds hbm4 (by
                                rw [stepInst_add_u256 (a := pos) (b := sz)
                                  (by simp [evalOp, insert_ne hg20, insert_ne hr0, insert_ne hg10, hp0])
                                  (by simp [evalOp, insert_ne hg21, insert_ne hr1U, insert_ne hg11, hp1U]),
                                  Nat.mod_eq_of_lt hsumLt])
                              have he4 := bindVals_one_eq hbv4; subst he4
                              have h4eq := hbody_nil_eq hbm4_1; subst h4eq
                              refine ⟨hblocks_ret_vals_ds h4t (by simp [evalOp]) hres4, ?_⟩
                              -- N: nb4 -> nb2 -> nb3 -> ret
                              have hcmp2F : Fe.Sem.IntTy.compare .gt (sz : Int) ((inputLen - pos : Nat) : Int) = false := by
                                simp [Fe.Sem.IntTy.compare]; omega
                              rw [hcmp2F] at hnst44
                              let frB4_5 := (frB4_4.setVal nC2 (.bool false)).succ
                              have hnbr4 := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := frB4_5) (blk := nb4) (tgtBlk := nb2) (cond := false) (rest := rest) (s := s) (w := w)
                                hnf (by simp [frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn4])
                                (by rw [← Array.getElem?_toList, hns4]; rfl) rfl
                                hnt4 (by rw [hc2]; exact succ_setVal_env_self (by simp [frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnC2Lt]))
                                (by simp [frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, he2B, hn2]) hp2 (by simp [he2A])
                              simp only [Bool.false_eq_true, ↓reduceIte, he2B] at hnbr4
                              let frB2 := frB4_5.jumpArgs 2 [] []
                              split at hnb2; swap; · cases hnb2
                              rename_i s20 nU1 cU1 s21 nU2 fU t2g hns2 hnt2
                              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb2
                              obtain ⟨hnU1Lt, hnU2Lt, hnU10, hnU11, hnU20, hnU21, hcU1, hfU, ht2gB, ht2gA⟩ := hnb2
                              have hSt2 : ∀ (k : Nat) st_k, (([⟨s20, .define nU1 (.const cU1)⟩, ⟨s21, .define nU2 (.forward fU)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb2.statements[k]? = some st_k := by
                                intro k st_k hk; rw [← Array.getElem?_toList, hns2]; exact hk
                              have hnst20 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := frB2) (blk := nb2) (rest := rest) (s := s) (w := w)
                                ⟨hnf, by simp [frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 0 _ rfl, rfl⟩
                                hcU1 (by simp [frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnU1Lt])
                              let frB2_1 := (frB2.setVal nU1 unitValue).succ
                              have hnst21 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := frB2_1) (blk := nb2) (rest := rest) (s := s) (w := w)
                                ⟨hnf, by simp [frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 1 _ rfl, rfl⟩
                                (by rw [hfU]; exact succ_setVal_env_self (by simp [frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnU1Lt]))
                                (by simp [frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnU2Lt])
                              let frB2_2 := (frB2_1.setVal nU2 unitValue).succ
                              have hngt3 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := frB2_2) (blk := nb2) (tgtBlk := nb3) (rest := rest) (s := s) (w := w)
                                hnf (by simp [frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn2])
                                (by rw [← Array.getElem?_toList, hns2]; rfl) rfl
                                hnt2 (by simp [frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, ht2gB, hn3]) hp3 ht2gA
                              rw [ht2gB] at hngt3
                              let frB3 := frB2_2.jumpArgs 3 [] []
                              split at hnb3; swap; · cases hnb3
                              rename_i s30 nA0 fa0 s31 nA1 fa1 s32 nSum la ra ro hns3 hnt3
                              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, and_assoc] at hnb3
                              obtain ⟨hnA0Lt, hnA1Lt, hnSumLt, hnA01, hnA1A0, hfa0, hfa1, hla, hra, htyA0, hro⟩ := hnb3
                              have hSt3 : ∀ (k : Nat) st_k, (([⟨s30, .define nA0 (.forward fa0)⟩, ⟨s31, .define nA1 (.forward fa1)⟩,
                                  ⟨s32, .define nSum (.binary (.add .wrapping) la ra)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb3.statements[k]? = some st_k := by
                                intro k st_k hk; rw [← Array.getElem?_toList, hns3]; exact hk
                              have hB3_0 : frB3.env[0]? = some (some (.int pos)) := by
                                simp only [jumpArgs_nil_env, frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1,
                                  succ_setVal_env_ne hnU20.symm, succ_setVal_env_ne hnU10.symm, succ_setVal_env_ne hnC20.symm,
                                  succ_setVal_env_ne hnRem0.symm, succ_setVal_env_ne hnS00.symm, succ_setVal_env_ne hnS20.symm,
                                  succ_setVal_env_ne hnS10.symm, hB4_0]
                              have hB3_1 : frB3.env[1]? = some (some (.int sz)) := by
                                simp only [jumpArgs_nil_env, frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1,
                                  succ_setVal_env_ne hnU21.symm, succ_setVal_env_ne hnU11.symm, succ_setVal_env_ne hnC21.symm,
                                  succ_setVal_env_ne hnRem1.symm, succ_setVal_env_ne hnS01.symm, succ_setVal_env_ne hnS21.symm,
                                  succ_setVal_env_ne hnS11.symm, hB4_1]
                              have hnst30 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := frB3) (blk := nb3) (rest := rest) (s := s) (w := w)
                                ⟨hnf, by simp [frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn3], hSt3 0 _ rfl, rfl⟩
                                (by rw [hfa0]; exact hB3_0) (by simp [frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnA0Lt])
                              let frB3_1 := (frB3.setVal nA0 (.int pos)).succ
                              have hnst31 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := frB3_1) (blk := nb3) (rest := rest) (s := s) (w := w)
                                ⟨hnf, by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn3], hSt3 1 _ rfl, rfl⟩
                                (by rw [hfa1]; simp only [frB3_1, succ_setVal_env_ne hnA01.symm, hB3_1]; rfl) (by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnA1Lt])
                              let frB3_2 := (frB3_1.setVal nA1 (.int sz)).succ
                              have hviA0 : isIntTy P (b.values[nA0]!.ty) 256 false = true := by
                                obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec htyA0
                                have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                                have hEq : b.values[nA0]! = vi := by rw [getElem!_pos b.values nA0 hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                                rw [hEq]; simp [isIntTy, hty, hti]
                              have hnst32 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := frB3_2) (blk := nb3) (rest := rest) (s := s) (w := w)
                                ⟨hnf, by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn3], hSt3 2 _ rfl, rfl⟩
                                (by rw [hla]; simp only [frB3_2, succ_setVal_env_ne hnA1A0.symm]; exact succ_setVal_env_self (by simp [frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnA0Lt]))
                                (by rw [hra]; exact succ_setVal_env_self (by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnA1Lt]))
                                (by rw [hla]; exact htyA0)
                                (by rw [hla]; exact binaryValue_u256_addWrap hviA0)
                                (by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnSumLt])
                              rw [Nat.mod_eq_of_lt hsumLt] at hnst32
                              let frB3_3 := (frB3_2.setVal nSum (.int (pos + sz))).succ
                              have hret : AtReturn frB3_3 (.int (pos + sz)) :=
                                atReturn_some_ds hnf (by simp [frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn3])
                                  (by rw [← Array.getElem?_toList, hns3]; rfl) hnt3 rfl
                                  (by simp [frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0])
                                  (by simp [frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0])
                                  (by rw [hro]; exact succ_setVal_env_self (by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnSumLt]))
                              exact ⟨fr0, s, w, frB3_3, hent,
                                hPre4.trans ((Steps.single hnst44).trans ((Steps.single hnbr4).trans
                                  ((Steps.single hnst20).trans ((Steps.single hnst21).trans
                                    ((Steps.single hngt3).trans ((Steps.single hnst30).trans
                                      ((Steps.single hnst31).trans (.single hnst32)))))))), hret⟩
                            · intro hgt2
                              have hgt2' : sz > inputLen - pos := by omega
                              obtain ⟨env3, hbv3, hbm5_2⟩ := hbody_step_ok_ds hbm5_1 (by
                                rw [stepInst_gt_u256 (a := sz) (b := inputLen - pos) (by simp [evalOp, insert_ne hr1U, insert_ne hg11, hp1U]) (by simp [evalOp]), ite_eq_left hgt2'])
                              have he3 := bindVals_one_eq hbv3; subst he3
                              have h5eq := hbody_nil_eq hbm5_2; subst h5eq
                              have hblksE := hblocks_br_next_ds (cond := true) h5t (by simp [evalOp]) hres5
                              simp only [↓reduceIte] at hblksE
                              obtain ⟨boE, hbmE, hresE⟩ := hblocks_step_body hbE hbEp hblksE
                              rw [hEb] at hbmE
                              obtain ⟨oE, hce, hcontE⟩ := hbody_call_out_ds (vs := []) hbmE (by simp)
                              have hcmp2T : Fe.Sem.IntTy.compare .gt (sz : Int) ((inputLen - pos : Nat) : Int) = true := by
                                simp [Fe.Sem.IntTy.compare]; omega
                              rw [hcmp2T] at hnst44
                              let frB4_5 := (frB4_4.setVal nC2 (.bool true)).succ
                              have hnbr4 := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := frB4_5) (blk := nb4) (tgtBlk := nb1) (cond := true) (rest := rest) (s := s) (w := w)
                                hnf (by simp [frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn4])
                                (by rw [← Array.getElem?_toList, hns4]; rfl) rfl
                                hnt4 (by rw [hc2]; exact succ_setVal_env_self (by simp [frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, h0sz, hnC2Lt]))
                                (by simp [frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, ht2B, hn1]) hp1 (by simp [ht2A])
                              simp only [↓reduceIte, ht2B] at hnbr4
                              let frB1 := frB4_5.jumpArgs 1 [] []
                              obtain ⟨hoE, hexE⟩ := decodeError_sound (regionLen := regionLen) (creations := creations)
                                (rest := { frB1 with work := [], pending := some ⟨.define vE, #[]⟩ } :: rest)
                                (s := s) (w := w) herrOk hce
                              subst hoE; subst hcontE
                              obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                                ⟨hnf, by simp [frB1, frB4_5, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr3, fr2, fr1, fr0, frame0, hn1], hSt1, rfl⟩
                                (by simp) herrBody hexE
                              exact ⟨hresE, .inr ⟨fr0, s, w, mE, sE, wE, hent,
                                hPre4.trans ((Steps.single hnst44).trans ((Steps.single hnbr4).trans hstE)), hexitE⟩⟩
                          constructor
                          · intro hfit
                            exact (hCaseLe (by omega)).1 hfit
                          · intro hgt
                            by_cases hle : pos ≤ inputLen
                            · exact (hCaseLe hle).2 hgt
                            · have hgt1 : pos > inputLen := by omega
                              obtain ⟨env1, hbv1, hbm1_1⟩ := hbody_step_ok_ds hbm1 (by
                                rw [stepInst_gt_u256 (a := pos) (b := inputLen) (by simp [evalOp, hp0]) (by simp [evalOp, hp2U]), ite_eq_left hgt1])
                              have he1 := bindVals_one_eq hbv1; subst he1
                              have h1eq := hbody_nil_eq hbm1_1; subst h1eq
                              have hblksE := hblocks_br_next_ds (cond := true) h1t (by simp [evalOp]) hres1
                              simp only [↓reduceIte] at hblksE
                              obtain ⟨boE, hbmE, hresE⟩ := hblocks_step_body hbE hbEp hblksE
                              rw [hEb] at hbmE
                              obtain ⟨oE, hce, hcontE⟩ := hbody_call_out_ds (vs := []) hbmE (by simp)
                              have hcmp1T : Fe.Sem.IntTy.compare .gt (pos : Int) (inputLen : Int) = true := by
                                simp [Fe.Sem.IntTy.compare]; omega
                              rw [hcmp1T] at hnst2
                              let fr3 := (fr2.setVal nC1 (.bool true)).succ
                              have hnbr0 := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := fr3) (blk := nb0) (tgtBlk := nb1) (cond := true) (rest := rest) (s := s) (w := w)
                                hnf (by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0]) (by rw [← Array.getElem?_toList, hns0]; rfl) rfl
                                hnt0 (by rw [hc1]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnC1Lt]))
                                (by simp [fr3, fr2, fr1, fr0, frame0, ht1B, hn1]) hp1 (by simp [ht1A])
                              simp only [↓reduceIte, ht1B] at hnbr0
                              let frB1 := fr3.jumpArgs 1 [] []
                              obtain ⟨hoE, hexE⟩ := decodeError_sound (regionLen := regionLen) (creations := creations)
                                (rest := { frB1 with work := [], pending := some ⟨.define vE, #[]⟩ } :: rest)
                                (s := s) (w := w) herrOk hce
                              subst hoE; subst hcontE
                              obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                                ⟨hnf, by simp [frB1, fr3, fr2, fr1, fr0, frame0, hn1], hSt1, rfl⟩
                                (by simp) herrBody hexE
                              exact ⟨hresE, .inr ⟨fr0, s, w, mE, sE, wE, hent,
                                ((Steps.single hnst0).trans (.single hnst1)).trans
                                  ((Steps.single hnst2).trans ((Steps.single hnbr0).trans hstE)), hexitE⟩⟩
                    | _ => rw [ht3] at hrest4t; cases hrest4t
                  | _ => rw [ht3] at hrest4t; cases hrest4t
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `core::abi::checked_dynamic_payload_after_head<Sol, CallData>`. -/
def checkedDynPayloadAfterHeadOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 3 [0] && b.blocks.size == 5 &&
    (match f.params, f.blocks.head? with
     | [(p0, t0), (p1, .int 256), (p2, .int 256)], some b0 =>
       isSingleI256Struct U t0 && [p0, p1, p2].Nodup && b0.phis.isEmpty && b0.body.isEmpty &&
       match b0.term with
       | .base (.jump bid1) =>
         match f.block? bid1 with
         | some b1 =>
           b1.phis.isEmpty &&
           match b1.body, b1.term with
           | [⟨[(vLen, .int 256)], .base (.call gWordU [.var p0a, .var p1a])⟩,
              ⟨[(vP32, .int 256), (vO1, .int 1)], .base (.ovf .uaddo (.var p1b) (.imm 256 32))⟩],
             .base (.br (.var vO1') _ bid7) =>
             p0a == p0 && p1a == p1 && p1b == p1 && vLen != p1 && vLen != p2 &&
             vP32 != p2 && vP32 != vLen && vO1 != p2 && vO1 != vLen && vO1 != vP32 && vO1' == vO1 &&
             match f.block? bid7 with
             | some b7 =>
               b7.phis.isEmpty &&
               match b7.body, b7.term with
               | [⟨[(vRem, .int 256), (vO2, .int 1)], .base (.ovf .usubo (.var p2a) (.var vP32'))⟩],
                 .base (.br (.var vO2') _ bid8) =>
                 p2a == p2 && vP32' == vP32 && vRem != vLen && vO2 != vLen && vO2 != vRem && vO2' == vO2 &&
                 match f.block? bid8 with
                 | some b8 =>
                   b8.phis.isEmpty &&
                   match b8.body, b8.term with
                   | [⟨[(vGt1, .int 1)], .base (.cmp .gt (.var vLen1) (.var vRem'))⟩],
                     .base (.br (.var vGt1') bidErr bid5) =>
                     vLen1 == vLen && vRem' == vRem && vGt1 != vLen && vGt1' == vGt1 &&
                     match f.block? bidErr, f.block? bid5 with
                     | some bErr, some b5 =>
                       bErr.phis.isEmpty && b5.phis.isEmpty &&
                       match bErr.body, bErr.term, b5.body, b5.term with
                       | [⟨[], .base (.call gErrU [])⟩], .base .unreachable,
                         [⟨[(vGt2, .int 1)], .base (.cmp .gt (.var vLen2) (.imm 256 cMaxDyn))⟩],
                         .base (.br (.var vGt2') bidErr2 bid3) =>
                         vLen2 == vLen && cMaxDyn == maxDynLen && vGt2 != vLen && vGt2' == vGt2 && bidErr2 == bidErr &&
                         match f.block? bid3 with
                         | some b3 =>
                           b3.phis.isEmpty && b3.body.isEmpty &&
                           match b3.term with
                           | .base (.jump bid4) =>
                             match f.block? bid4 with
                             | some b4 =>
                               b4.phis.isEmpty &&
                               match b4.body, b4.term with
                               | [⟨[(vL63, .int 256), (vO3, .int 1)], .base (.ovf .uaddo (.var vLen3) (.imm 256 63))⟩],
                                 .base (.br (.var vO3') _ bid9) =>
                                 vLen3 == vLen && vL63 != vLen && vO3 != vLen && vO3 != vL63 && vO3' == vO3 &&
                                 match f.block? bid9 with
                                 | some b9 =>
                                   b9.phis.isEmpty &&
                                   match b9.body, b9.term with
                                   | [⟨[(vEnc, .int 256)], .base (.bin .and (.var vL63') (.imm 256 cMask))⟩,
                                      ⟨[(vPair, tyPair)], .aggMake tyPair2 [.op (.var vLen4), .op (.var vEnc')]⟩],
                                     .base (.ret [.var vPair']) =>
                                     vL63' == vL63 && cMask == mask32 && vEnc != vLen &&
                                     isPairI256Struct U tyPair && tyPair2 == tyPair &&
                                     vLen4 == vLen && vEnc' == vEnc && vPair' == vPair &&
                                     match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]?, b.blocks[4]? with
                                     | some nb0, some nb1, some nb2, some nb3, some nb4 =>
                                       nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty &&
                                       nb3.params.isEmpty && nb4.params.isEmpty &&
                                       (match nb0.statements.toList, nb0.terminator with
                                        | [⟨_, .define nW (.call _ gWordN aW eW)⟩,
                                           ⟨_, .define nLen (.forward fW)⟩,
                                           ⟨_, .define nIn (.forward fIn)⟩,
                                           ⟨_, .define nPos (.forward fPos)⟩,
                                           ⟨_, .define n32 (.const c32)⟩,
                                           ⟨_, .define nP32 (.binary (.add .checked) lP rP)⟩,
                                           ⟨_, .define nRem (.binary (.sub .checked) lR rR)⟩,
                                           ⟨_, .define nC1 (.binary (.comp .gt) lC1 rC1)⟩],
                                          .branch c1 t1 e1 =>
                                          nW < b.values.size && nLen < b.values.size && nIn < b.values.size &&
                                          nPos < b.values.size && n32 < b.values.size && nP32 < b.values.size &&
                                          nRem < b.values.size && nC1 < b.values.size &&
                                          nW != 1 && nW != 2 &&
                                          nLen != 1 && nLen != 2 &&
                                          nIn != 1 && nIn != nLen &&
                                          nPos != nLen && nPos != nIn &&
                                          n32 != nLen && n32 != nIn && n32 != nPos &&
                                          nP32 != nLen && nP32 != nIn &&
                                          nRem != nLen && nC1 != nLen &&
                                          callDataWordAtOk P U gWordU gWordN && callArgsIs aW eW [0, 1] &&
                                          fW.value == nW && fIn.value == 2 && fPos.value == 1 &&
                                          sconstIntIs P c32 32 &&
                                          lP.value == nPos && rP.value == n32 && isU256Val P b nPos &&
                                          lR.value == nIn && rR.value == nP32 && isU256Val P b nIn &&
                                          lC1.value == nLen && rC1.value == nRem && isU256Val P b nLen &&
                                          c1.value == nC1 && t1.block == 1 && t1.args.isEmpty &&
                                          e1.block == 4 && e1.args.isEmpty &&
                                          (match nb4.statements.toList, nb4.terminator with
                                           | [⟨_, .define nMax (.const cMax)⟩,
                                              ⟨_, .define n32b (.const c32b)⟩,
                                              ⟨_, .define nLim (.binary (.sub .checked) lM rM)⟩,
                                              ⟨_, .define nC2 (.binary (.comp .gt) lC2 rC2)⟩],
                                             .branch c2 t2 e2 =>
                                             nMax < b.values.size && n32b < b.values.size &&
                                             nLim < b.values.size && nC2 < b.values.size &&
                                             nMax != nLen && n32b != nLen && n32b != nMax &&
                                             nLim != nLen && nC2 != nLen &&
                                             sconstIntIs P cMax maxPayloadLen && sconstIntIs P c32b 32 &&
                                             lM.value == nMax && rM.value == n32b && isU256Val P b nMax &&
                                             lC2.value == nLen && rC2.value == nLim &&
                                             c2.value == nC2 && t2.block == 1 && t2.args.isEmpty &&
                                             e2.block == 2 && e2.args.isEmpty
                                           | _, _ => false) &&
                                          (match nb2.statements.toList, nb2.terminator with
                                           | [⟨_, .define nU1 (.const cU1)⟩, ⟨_, .define nU2 (.forward fU)⟩], .goto t2g =>
                                             nU1 < b.values.size && nU2 < b.values.size &&
                                             nU1 != nLen && nU2 != nLen &&
                                             sconstUnitIs cU1 && fU.value == nU1 && t2g.block == 3 && t2g.args.isEmpty
                                           | _, _ => false) &&
                                          (match nb3.statements.toList, nb3.terminator with
                                           | [⟨_, .define n63 (.const c63)⟩,
                                              ⟨_, .define nL63 (.binary (.add .checked) lA rA)⟩,
                                              ⟨_, .define nMsk (.const cMsk)⟩,
                                              ⟨_, .define nEnc0 (.binary .bitAnd lB rB)⟩,
                                              ⟨_, .define nEnc (.forward fEnc)⟩,
                                              ⟨_, .define nPair (.aggregateMake _ fsP)⟩],
                                             .return (some ro) =>
                                             n63 < b.values.size && nL63 < b.values.size && nMsk < b.values.size &&
                                             nEnc0 < b.values.size && nEnc < b.values.size && nPair < b.values.size &&
                                             n63 != nLen && nL63 != nLen && nMsk != nLen && nMsk != nL63 &&
                                             nEnc0 != nLen && nEnc != nLen &&
                                             sconstIntIs P c63 63 && lA.value == nLen && rA.value == n63 &&
                                             sconstIntIs P cMsk mask32 && lB.value == nL63 && rB.value == nMsk &&
                                             isU256Val P b nL63 && fEnc.value == nEnc0 &&
                                             (match fsP.toList with | [fp0, fp1] => fp0.value == nLen && fp1.value == nEnc | _ => false) &&
                                             ro.value == nPair
                                           | _, _ => false)
                                        | _, _ => false) &&
                                       (match nb1.statements.toList, nb1.terminator with
                                        | [⟨_, .define _ (.call _ gErrN aE eE)⟩], .unreachable =>
                                          aE.isEmpty && eE.isEmpty && decodeErrorOk P U gErrU gErrN
                                        | _, _ => false)
                                     | _, _, _, _, _ => false
                                   | _, _ => false
                                 | none => false
                               | _, _ => false
                             | none => false
                           | _ => false
                         | none => false
                       | _, _, _, _ => false
                     | _, _ => false
                   | _, _ => false
                 | none => false
               | _, _ => false
             | none => false
           | _, _ => false
         | none => false
       | _ => false
     | _, _ => false)
  | _, _ => false

theorem checkedDynPayloadAfterHead_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {c : Nat} {path : List CellStep} {x : Value}
    {base pos inputLen : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : checkedDynPayloadAfterHeadOk P S.module gU gN = true)
    (hwrel : WorldRel w st)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.int base]))
    (hbase : base < 2 ^ 256) (hfit : pos + 32 ≤ inputLen) (hin : inputLen < 2 ^ 256)
    (hrun : ExecFunc S I gU [.agg [.int 256 base], .int 256 pos, .int 256 inputLen] st o) :
    ∃ (len : Nat), len < 2 ^ 256 ∧
      (len ≤ inputLen - (pos + 32) ∧ len ≤ maxDynLen →
        let enc := 32 + ((len + 31) / 32) * 32
        o = .ret [.agg [.int 256 len, .int 256 enc]] st ∧
        ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c path), .int pos, .int inputLen] #[] rest s w
          (.agg #[.int len, .int enc]) s w) ∧
      (¬(len ≤ inputLen - (pos + 32) ∧ len ≤ maxDynLen) →
        o = .halt (.ends (.error (.revert .empty))) ∧
        ExitsWith P (specHost regionLen creations) I gN #[.ref (.cell c path), .int pos, .int inputLen] #[] rest s w
          (.revert .empty)) := by
  have hposLt : pos < 2 ^ 256 := by omega
  have hp32Lt : pos + 32 < 2 ^ 256 := by omega
  unfold checkedDynPayloadAfterHeadOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 t0 p1 p2 b0
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hrest
      obtain ⟨⟨⟨⟨_, hnd⟩, hb0p⟩, hb0b⟩, hrest⟩ := hrest
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hnd
      obtain ⟨⟨h01, h02⟩, h12, _⟩ := hnd
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            rename_i vLen gWordU p0a p1a vP32 vO1 p1b vO1' _ bid7 h1b h1t
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb1s
            obtain ⟨rfl, rfl, rfl, hL1, hL2, hP2, hPL, hO12, hO1L, hO1P, rfl, hrest7⟩ := hb1s
            cases hb7 : f.block? bid7 with
            | none => rw [hb7] at hrest7; cases hrest7
            | some b7 =>
              rw [hb7] at hrest7; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest7
              obtain ⟨hb7p, hb7s⟩ := hrest7
              split at hb7s; swap; · cases hb7s
              rename_i vRem vO2 p2a vP32' vO2' _ bid8 h7b h7t
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb7s
              obtain ⟨rfl, rfl, hRL, hO2L, hO2R, rfl, hrest8⟩ := hb7s
              cases hb8 : f.block? bid8 with
              | none => rw [hb8] at hrest8; cases hrest8
              | some b8 =>
                rw [hb8] at hrest8; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest8
                obtain ⟨hb8p, hb8s⟩ := hrest8
                split at hb8s; swap; · cases hb8s
                rename_i vGt1 vLen1 vRem' vGt1' bidErr bid5 h8b h8t
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb8s
                obtain ⟨⟨⟨⟨rfl, rfl⟩, hG1L⟩, rfl⟩, hrestE⟩ := hb8s
                cases hbE : f.block? bidErr with
                | none => rw [hbE] at hrestE; cases hrestE
                | some bErr =>
                  cases hb5 : f.block? bid5 with
                  | none => rw [hbE, hb5] at hrestE; cases hrestE
                  | some b5 =>
                    rw [hbE, hb5] at hrestE; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrestE
                    obtain ⟨⟨hbEp, hb5p⟩, hrest5⟩ := hrestE
                    split at hrest5; swap; · cases hrest5
                    rename_i gErrU vGt2 vLen2 cMaxDyn vGt2' bidErr2 bid3 hEb hEt h5b h5t
                    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hrest5
                    obtain ⟨rfl, rfl, hG2L, rfl, rfl, hrest3⟩ := hrest5
                    cases hb3 : f.block? bid3 with
                    | none => rw [hb3] at hrest3; cases hrest3
                    | some b3 =>
                      rw [hb3] at hrest3; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest3
                      obtain ⟨⟨hb3p, hb3b⟩, hrest3t⟩ := hrest3
                      cases ht3 : b3.term with
                      | base bt3 =>
                        cases bt3 with
                        | jump bid4 =>
                          rw [ht3] at hrest3t; dsimp only at hrest3t
                          cases hb4 : f.block? bid4 with
                          | none => rw [hb4] at hrest3t; cases hrest3t
                          | some b4 =>
                            rw [hb4] at hrest3t; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest3t
                            obtain ⟨hb4p, hb4s⟩ := hrest3t
                            split at hb4s; swap; · cases hb4s
                            rename_i vL63 vO3 vLen3 vO3' _ bid9 h4b h4t
                            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb4s
                            obtain ⟨rfl, hL63L, hO3L, hO363, rfl, hrest9⟩ := hb4s
                            cases hb9 : f.block? bid9 with
                            | none => rw [hb9] at hrest9; cases hrest9
                            | some b9 =>
                              rw [hb9] at hrest9; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest9
                              obtain ⟨hb9p, hb9s⟩ := hrest9
                              split at hb9s; swap; · cases hb9s
                              rename_i vEnc vL63' cMask vPair tyPair tyPair2 vLen4 vEnc' vPair' h9b h9t
                              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb9s
                              obtain ⟨rfl, rfl, hEncL, hPairTy, rfl, rfl, rfl, rfl, hnBlks⟩ := hb9s
                              cases hn0 : b.blocks[0]? with
                              | none => rw [hn0] at hnBlks; cases hnBlks
                              | some nb0 =>
                              cases hn1 : b.blocks[1]? with
                              | none => rw [hn0, hn1] at hnBlks; cases hnBlks
                              | some nb1 =>
                              cases hn2 : b.blocks[2]? with
                              | none => rw [hn0, hn1, hn2] at hnBlks; cases hnBlks
                              | some nb2 =>
                              cases hn3 : b.blocks[3]? with
                              | none => rw [hn0, hn1, hn2, hn3] at hnBlks; cases hnBlks
                              | some nb3 =>
                              cases hn4 : b.blocks[4]? with
                              | none => rw [hn0, hn1, hn2, hn3, hn4] at hnBlks; cases hnBlks
                              | some nb4 =>
                                rw [hn0, hn1, hn2, hn3, hn4] at hnBlks
                                simp only [Bool.and_eq_true, Array.isEmpty_iff, and_assoc] at hnBlks
                                obtain ⟨_, hp1, hp2, hp3, hp4, hnb0, hnb1⟩ := hnBlks
                                split at hnb0; swap; · cases hnb0
                                next s00 nW spW gWordN aW eW s01 nLen fW s02 nIn fIn s03 nPos fPos s04 n32 c32
                                    s05 nP32 lP rP s06 nRem lR rR s07 nC1 lC1 rC1 c1 t1 e1 hns0 hnt0 =>
                                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb0
                                obtain ⟨hnWLt, hnLenLt, hnInLt, hnPosLt, hn32Lt, hnP32Lt, hnRemLt, hnC1Lt, hnW1, hnW2, hnLen1, hnLen2, hnIn1, hnInL, hnPosL, hnPosIn, hn32L, hn32In, hn32Pos, hnP32L, hnP32In, hnRemL, hnC1L, hwordOk, haW, hfW, hfIn, hfPos, hc32, hlP, hrP, htyPos, hlR, hrR, htyIn, hlC1, hrC1, htyLen, hc1, ht1B, ht1A, he1B, he1A, hnb4, hnb2, hnb3⟩ := hnb0
                                split at hnb1; swap; · cases hnb1
                                rename_i s10 vE spE gErrN aE eE hns1 hnt1
                                simp only [Bool.and_eq_true, Array.isEmpty_iff] at hnb1
                                obtain ⟨⟨haEE, heEE⟩, herrOk⟩ := hnb1
                                subst haEE; subst heEE
                                -- U common prefix: b0 -> b1 (word_at, uaddo pos 32) -> b7 (usubo inputLen (pos+32)) -> b8
                                obtain ⟨env0, hp0, hp1U, hp2U, hblks0⟩ := execFunc_enter_3 hf hp h01 h02 h12 hb0 hrun
                                obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                                rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
                                have hblks1 := hblocks_jump_next_ds ht0 hres0
                                obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                                rw [h1b] at hbm1
                                obtain ⟨oW, hcw, hcontW⟩ := hbody_call_out_ds hbm1 (by simp [evalOp, hp0, hp1U]; rfl)
                                -- Prepare N entry so we can run `callDataWordAt_sound` once
                                have hnf := simpleBody_noFlags hsb
                                have hent0 := simpleBody_entry hsb
                                have hvalLe := simpleBody_valLe hsb
                                have hent := enterSimpleBody3 (host := specHost regionLen creations) (I := I)
                                  (v0 := .ref (.cell c path)) (v1 := .int pos) (v2 := .int inputLen) (s := s) (w := w) hb hsb
                                  (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
                                let fr0 := (((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c path))).setVal 1 (.int pos)).setVal 2 (.int inputLen)
                                have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
                                have hSt0 : ∀ (k : Nat) st_k, (([⟨s00, .define nW (.call spW gWordN aW eW)⟩,
                                    ⟨s01, .define nLen (.forward fW)⟩, ⟨s02, .define nIn (.forward fIn)⟩,
                                    ⟨s03, .define nPos (.forward fPos)⟩, ⟨s04, .define n32 (.const c32)⟩,
                                    ⟨s05, .define nP32 (.binary (.add .checked) lP rP)⟩,
                                    ⟨s06, .define nRem (.binary (.sub .checked) lR rR)⟩,
                                    ⟨s07, .define nC1 (.binary (.comp .gt) lC1 rC1)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb0.statements[k]? = some st_k := by
                                  intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
                                obtain ⟨uLen, hcwEq, hwordRet⟩ := callDataWordAt_sound (regionLen := regionLen) (creations := creations)
                                  (rest := { fr0 with work := [], pending := some ⟨.define nW, #[]⟩ } :: rest)
                                  hwordOk hwrel hc hget hbase hposLt hcw
                                subst hcwEq
                                let len := uLen.toNat
                                have hlenLt : len < 2 ^ 256 := uLen.val.isLt
                                refine ⟨len, hlenLt, ?_⟩
                                -- Continue U through b1 -> b7 -> b8
                                obtain ⟨env1, hbv1, hbm1_1⟩ := hcontW
                                have he1 := bindVals_one_eq hbv1; subst he1
                                obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1
                                  (stepInst_uaddo_u256_ok (by simp [evalOp, insert_ne hL1, hp1U]) (by simp [evalOp]) hp32Lt)
                                have he2 := bindVals_two_eq hbv2; subst he2
                                have h1eq := hbody_nil_eq hbm1_2; subst h1eq
                                have hblks7 := hblocks_br_next_ds (cond := false) h1t (by simp [evalOp]) hres1
                                simp only [Bool.false_eq_true, ↓reduceIte] at hblks7
                                obtain ⟨bo7, hbm7, hres7⟩ := hblocks_step_body hb7 hb7p hblks7
                                rw [h7b] at hbm7
                                obtain ⟨env3, hbv3, hbm7_1⟩ := hbody_step_ok_ds hbm7
                                  (stepInst_usubo_u256_ok
                                    (by simp only [evalOp]; rw [insert_ne hO12, insert_ne hP2, insert_ne hL2, hp2U])
                                    (by simp only [evalOp]; rw [insert_ne hO1P, Std.TreeMap.getElem?_insert_self])
                                    hin hfit)
                                have he3 := bindVals_two_eq hbv3; subst he3
                                have h7eq := hbody_nil_eq hbm7_1; subst h7eq
                                have hblks8 := hblocks_br_next_ds (cond := false) h7t (by simp [evalOp]) hres7
                                simp only [Bool.false_eq_true, ↓reduceIte] at hblks8
                                obtain ⟨bo8, hbm8, hres8⟩ := hblocks_step_body hb8 hb8p hblks8
                                rw [h8b] at hbm8
                                -- N common prefix through nb0 statements 0..6
                                obtain ⟨heW, hmaW⟩ := mapM_args_2_ds (fr := fr0) haW
                                  (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                                  (by simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                                subst heW
                                have hwordBody : (nBodyOf P gWordN).isSome = true := by
                                  unfold callDataWordAtOk at hwordOk; simp only [Bool.and_eq_true] at hwordOk
                                  cases hbw : bodyOf P gWordN with | none => rw [hbw] at hwordOk; cases hwordOk.2 | some _ => exact bodyOf_nBodyOf_isSome hbw
                                have hnst0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                                  ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
                                  hmaW hwordBody (by rw [h0sz]; exact hnWLt) (by simp [fr0, frame0]) hwordRet
                                let fr1 := (fr0.setVal nW (.int len)).succ
                                have hnst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                  (fr := fr1) (blk := nb0) (rest := rest) (s := s) (w := w)
                                  ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
                                  (by rw [hfW]; exact succ_setVal_env_self (by rw [h0sz]; exact hnWLt))
                                  (by simp [fr1, h0sz, hnLenLt])
                                let fr2 := (fr1.setVal nLen (.int len)).succ
                                have hnst2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                  (fr := fr2) (blk := nb0) (rest := rest) (s := s) (w := w)
                                  ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                                  (by rw [hfIn, show fr2.env[2]? = fr1.env[2]? from succ_setVal_env_ne hnLen2.symm,
                                          show fr1.env[2]? = fr0.env[2]? from succ_setVal_env_ne hnW2.symm]
                                      simp [fr0, Frame.setVal, frame0, show 2 < b.values.size by omega]; rfl)
                                  (by simp [fr2, fr1, h0sz, hnInLt])
                                let fr3 := (fr2.setVal nIn (.int inputLen)).succ
                                have hnst3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                  (fr := fr3) (blk := nb0) (rest := rest) (s := s) (w := w)
                                  ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 3 _ rfl, rfl⟩
                                  (by rw [hfPos, show fr3.env[1]? = fr2.env[1]? from succ_setVal_env_ne hnIn1.symm,
                                          show fr2.env[1]? = fr1.env[1]? from succ_setVal_env_ne hnLen1.symm,
                                          show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hnW1.symm]
                                      simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                                  (by simp [fr3, fr2, fr1, h0sz, hnPosLt])
                                let fr4 := (fr3.setVal nPos (.int pos)).succ
                                have hnst4 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                                  (fr := fr4) (blk := nb0) (rest := rest) (s := s) (w := w)
                                  ⟨hnf, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 4 _ rfl, rfl⟩
                                  (evalExpr_sconstInt (by decide) hc32) (by simp [fr4, fr3, fr2, fr1, h0sz, hn32Lt])
                                let fr5 := (fr4.setVal n32 (.int 32)).succ
                                have hviPos : isIntTy P (b.values[nPos]!.ty) 256 false = true := by
                                  obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec htyPos
                                  have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                                  have hEq : b.values[nPos]! = vi := by rw [getElem!_pos b.values nPos hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                                  rw [hEq]; simp [isIntTy, hty, hti]
                                have hnst5 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                                  (fr := fr5) (blk := nb0) (rest := rest) (s := s) (w := w)
                                  ⟨hnf, by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 5 _ rfl, rfl⟩
                                  (by rw [hlP]; simp only [fr5, succ_setVal_env_ne hn32Pos.symm]; exact succ_setVal_env_self (by simp [fr3, fr2, fr1, h0sz, hnPosLt]))
                                  (by rw [hrP]; exact succ_setVal_env_self (by simp [fr4, fr3, fr2, fr1, h0sz, hn32Lt]))
                                  (by rw [hlP]; exact htyPos)
                                  (by rw [hlP]; exact binaryValue_u256_addChecked hviPos hp32Lt)
                                  (by simp [fr5, fr4, fr3, fr2, fr1, h0sz, hnP32Lt])
                                let fr6 := (fr5.setVal nP32 (.int (pos + 32))).succ
                                have hviIn : isIntTy P (b.values[nIn]!.ty) 256 false = true := by
                                  obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec htyIn
                                  have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                                  have hEq : b.values[nIn]! = vi := by rw [getElem!_pos b.values nIn hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                                  rw [hEq]; simp [isIntTy, hty, hti]
                                have hnst6 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                                  (fr := fr6) (blk := nb0) (rest := rest) (s := s) (w := w)
                                  ⟨hnf, by simp [fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 6 _ rfl, rfl⟩
                                  (by rw [hlR]; simp only [fr6, succ_setVal_env_ne hnP32In.symm, fr5, succ_setVal_env_ne hn32In.symm, fr4, succ_setVal_env_ne hnPosIn.symm]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnInLt]))
                                  (by rw [hrR]; exact succ_setVal_env_self (by simp [fr5, fr4, fr3, fr2, fr1, h0sz, hnP32Lt]))
                                  (by rw [hlR]; exact htyIn)
                                  (by rw [hlR]; exact binaryValue_u256_subChecked hviIn hin hfit)
                                  (by simp [fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnRemLt])
                                let fr7 := (fr6.setVal nRem (.int ((inputLen - (pos + 32) : Nat) : Int))).succ
                                have hfr7Len : fr7.env[nLen]? = some (some (.int len)) := by
                                  simp only [fr7, succ_setVal_env_ne hnRemL.symm, fr6, succ_setVal_env_ne hnP32L.symm,
                                    fr5, succ_setVal_env_ne hn32L.symm, fr4, succ_setVal_env_ne hnPosL.symm,
                                    fr3, succ_setVal_env_ne hnInL.symm]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnLenLt])
                                have hnst7 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
                                  (fr := fr7) (blk := nb0) (rest := rest) (s := s) (w := w)
                                  ⟨hnf, by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 7 _ rfl, rfl⟩
                                  (by rw [hlC1]; exact hfr7Len)
                                  (by rw [hrC1]; exact succ_setVal_env_self (by simp [fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnRemLt]))
                                  (by rw [hlC1]; exact htyLen)
                                  (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnC1Lt])
                                have hPre7 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr7 :: rest⟩ s w :=
                                  hnst0.trans ((Steps.single hnst1).trans ((Steps.single hnst2).trans
                                    ((Steps.single hnst3).trans ((Steps.single hnst4).trans
                                      ((Steps.single hnst5).trans (.single hnst6))))))
                                have herrBody : (nBodyOf P gErrN).isSome = true := by
                                  unfold decodeErrorOk at herrOk; simp only [Bool.and_eq_true] at herrOk
                                  cases hbe : bodyOf P gErrN with | none => rw [hbe] at herrOk; cases herrOk.2 | some _ => exact bodyOf_nBodyOf_isSome hbe
                                have hSt1 : nb1.statements[0]? = some ⟨s10, .define vE (.call spE gErrN #[] #[])⟩ := by
                                  rw [← Array.getElem?_toList, hns1]; rfl
                                -- Case split on `len ≤ inputLen - (pos + 32)`
                                have hCase1 : len ≤ inputLen - (pos + 32) →
                                    (len ≤ maxDynLen →
                                      let enc := 32 + ((len + 31) / 32) * 32
                                      o = .ret [.agg [.int 256 len, .int 256 enc]] st ∧
                                      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c path), .int pos, .int inputLen] #[] rest s w
                                        (.agg #[.int len, .int enc]) s w) ∧
                                    (maxDynLen < len →
                                      o = .halt (.ends (.error (.revert .empty))) ∧
                                      ExitsWith P (specHost regionLen creations) I gN #[.ref (.cell c path), .int pos, .int inputLen] #[] rest s w
                                        (.revert .empty)) := by
                                  intro hle1
                                  have hnotgt1 : ¬(len > inputLen - (pos + 32)) := by omega
                                  obtain ⟨env4, hbv4, hbm8_1⟩ := hbody_step_ok_ds hbm8 (by
                                    refine Eq.trans (stepInst_gt_u256 (a := len) (b := inputLen - (pos + 32))
                                      (by simp only [evalOp]; rw [insert_ne hO2L, insert_ne hRL, insert_ne hO1L, insert_ne hPL, Std.TreeMap.getElem?_insert_self])
                                      (by simp only [evalOp]; rw [insert_ne hO2R, Std.TreeMap.getElem?_insert_self])) (by simp only [hnotgt1, ↓reduceIte]; rfl))
                                  have he4 := bindVals_one_eq hbv4; subst he4
                                  have h8eq := hbody_nil_eq hbm8_1; subst h8eq
                                  have hblks5 := hblocks_br_next_ds (cond := false) h8t (by simp [evalOp]) hres8
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hblks5
                                  obtain ⟨bo5, hbm5, hres5⟩ := hblocks_step_body hb5 hb5p hblks5
                                  rw [h5b] at hbm5
                                  -- hvLen5 inlined below
                                  -- N: nb0 -> nb4
                                  have hcmp1F : Fe.Sem.IntTy.compare .gt (len : Int) ((inputLen - (pos + 32) : Nat) : Int) = false := by
                                    simp [Fe.Sem.IntTy.compare]; omega
                                  rw [hcmp1F] at hnst7
                                  let fr8 := (fr7.setVal nC1 (.bool false)).succ
                                  have hnbr0 := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                                    (fr := fr8) (blk := nb0) (tgtBlk := nb4) (cond := false) (rest := rest) (s := s) (w := w)
                                    hnf (by simp [fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                                    (by rw [← Array.getElem?_toList, hns0]; rfl) rfl
                                    hnt0 (by rw [hc1]; exact succ_setVal_env_self (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnC1Lt]))
                                    (by simp [fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, he1B, hn4]) hp4 (by simp [he1A])
                                  simp only [Bool.false_eq_true, ↓reduceIte, he1B] at hnbr0
                                  let frB4 := fr8.jumpArgs 4 [] []
                                  have hB4Len : frB4.env[nLen]? = some (some (.int len)) := by
                                    simp only [jumpArgs_nil_env, frB4, fr8, succ_setVal_env_ne hnC1L.symm, hfr7Len]
                                  split at hnb4; swap; · cases hnb4
                                  rename_i s40 nMax cMax s41 n32b c32b s42 nLim lM rM s43 nC2 lC2 rC2 c2 t2 e2 hns4 hnt4
                                  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb4
                                  obtain ⟨hnMaxLt, hn32bLt, hnLimLt, hnC2Lt, hnMaxL, hn32bL, hn32bM, hnLimL, hnC2L, hcMax, hc32b, hlM, hrM, htyMax, hlC2, hrC2, hc2, ht2B, ht2A, he2B, he2A⟩ := hnb4
                                  have hSt4 : ∀ (k : Nat) st_k, (([⟨s40, .define nMax (.const cMax)⟩, ⟨s41, .define n32b (.const c32b)⟩,
                                      ⟨s42, .define nLim (.binary (.sub .checked) lM rM)⟩,
                                      ⟨s43, .define nC2 (.binary (.comp .gt) lC2 rC2)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb4.statements[k]? = some st_k := by
                                    intro k st_k hk; rw [← Array.getElem?_toList, hns4]; exact hk
                                  have hnst40 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                                    (fr := frB4) (blk := nb4) (rest := rest) (s := s) (w := w)
                                    ⟨hnf, by simp [frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn4], hSt4 0 _ rfl, rfl⟩
                                    (evalExpr_sconstInt (by decide) hcMax) (by simp [frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnMaxLt])
                                  let frB4_1 := (frB4.setVal nMax (.int maxPayloadLen)).succ
                                  have hnst41 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                                    (fr := frB4_1) (blk := nb4) (rest := rest) (s := s) (w := w)
                                    ⟨hnf, by simp [frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn4], hSt4 1 _ rfl, rfl⟩
                                    (evalExpr_sconstInt (by decide) hc32b) (by simp [frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hn32bLt])
                                  let frB4_2 := (frB4_1.setVal n32b (.int 32)).succ
                                  have hviMax : isIntTy P (b.values[nMax]!.ty) 256 false = true := by
                                    obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec htyMax
                                    have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                                    have hEq : b.values[nMax]! = vi := by rw [getElem!_pos b.values nMax hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                                    rw [hEq]; simp [isIntTy, hty, hti]
                                  have hnst42 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                                    (fr := frB4_2) (blk := nb4) (rest := rest) (s := s) (w := w)
                                    ⟨hnf, by simp [frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn4], hSt4 2 _ rfl, rfl⟩
                                    (by rw [hlM]; simp only [frB4_2, succ_setVal_env_ne hn32bM.symm]; exact succ_setVal_env_self (by simp [frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnMaxLt]))
                                    (by rw [hrM]; exact succ_setVal_env_self (by simp [frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hn32bLt]))
                                    (by rw [hlM]; exact htyMax)
                                    (by rw [hlM]; exact binaryValue_u256_subChecked hviMax (by decide) (by decide))
                                    (by simp [frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnLimLt])
                                  have hmaxDiff : maxPayloadLen - 32 = maxDynLen := by decide
                                  rw [hmaxDiff] at hnst42
                                  let frB4_3 := (frB4_2.setVal nLim (.int maxDynLen)).succ
                                  have hB4_3Len : frB4_3.env[nLen]? = some (some (.int len)) := by
                                    simp only [frB4_3, succ_setVal_env_ne hnLimL.symm, frB4_2, succ_setVal_env_ne hn32bL.symm,
                                      frB4_1, succ_setVal_env_ne hnMaxL.symm, hB4Len]
                                  have hnst43 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
                                    (fr := frB4_3) (blk := nb4) (rest := rest) (s := s) (w := w)
                                    ⟨hnf, by simp [frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn4], hSt4 3 _ rfl, rfl⟩
                                    (by rw [hlC2]; exact hB4_3Len)
                                    (by rw [hrC2]; exact succ_setVal_env_self (by simp [frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnLimLt]))
                                    (by rw [hlC2]; exact htyLen)
                                    (by simp [frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnC2Lt])
                                  have hPre4 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨frB4_3 :: rest⟩ s w :=
                                    hPre7.trans ((Steps.single hnst7).trans ((Steps.single hnbr0).trans
                                      ((Steps.single hnst40).trans ((Steps.single hnst41).trans (.single hnst42)))))
                                  constructor
                                  · intro hle2
                                    have hnotgt2 : ¬(len > maxDynLen) := by omega
                                    have hl63Lt : len + 63 < 2 ^ 256 := by unfold maxDynLen at hle2; omega
                                    have hencEq := encSize_eq hle2
                                    have hencLt : 32 + ((len + 31) / 32) * 32 < 2 ^ 256 := by unfold maxDynLen at hle2; omega
                                    -- U: b5 -> b3 -> b4 -> b9 -> ret
                                    obtain ⟨env5, hbv5, hbm5_1⟩ := hbody_step_ok_ds hbm5 (by
                                      refine Eq.trans (stepInst_gt_u256 (a := len) (b := maxDynLen)
                                        (by simp only [evalOp]; rw [insert_ne hG1L, insert_ne hO2L, insert_ne hRL, insert_ne hO1L, insert_ne hPL, Std.TreeMap.getElem?_insert_self])
                                        (by simp [evalOp])) (by simp only [hnotgt2, ↓reduceIte]; rfl))
                                    have he5 := bindVals_one_eq hbv5; subst he5
                                    have h5eq := hbody_nil_eq hbm5_1; subst h5eq
                                    have hblks3 := hblocks_br_next_ds (cond := false) h5t (by simp [evalOp]) hres5
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hblks3
                                    obtain ⟨bo3, hbm3, hres3⟩ := hblocks_step_body hb3 hb3p hblks3
                                    rw [hb3b] at hbm3; have h3eq := hbody_nil_eq hbm3; subst h3eq
                                    have hblks4 := hblocks_jump_next_ds ht3 hres3
                                    obtain ⟨bo4, hbm4, hres4⟩ := hblocks_step_body hb4 hb4p hblks4
                                    rw [h4b] at hbm4
                                    obtain ⟨env6, hbv6, hbm4_1⟩ := hbody_step_ok_ds hbm4
                                      (stepInst_uaddo_u256_ok
                                        (by simp only [evalOp]; rw [insert_ne hG2L, insert_ne hG1L, insert_ne hO2L, insert_ne hRL, insert_ne hO1L, insert_ne hPL, Std.TreeMap.getElem?_insert_self])
                                        (by simp [evalOp]) hl63Lt)
                                    have he6 := bindVals_two_eq hbv6; subst he6
                                    have h4eq := hbody_nil_eq hbm4_1; subst h4eq
                                    have hblks9 := hblocks_br_next_ds (cond := false) h4t (by simp [evalOp]) hres4
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hblks9
                                    obtain ⟨bo9, hbm9, hres9⟩ := hblocks_step_body hb9 hb9p hblks9
                                    rw [h9b] at hbm9
                                    obtain ⟨env7, hbv7, hbm9_1⟩ := hbody_step_ok_ds hbm9 (by
                                      rw [stepInst_and_u256 (a := len + 63) (b := mask32)
                                        (by simp only [evalOp]; rw [insert_ne hO363, Std.TreeMap.getElem?_insert_self])
                                        (by simp [evalOp, mask32]), hencEq])
                                    have he7 := bindVals_one_eq hbv7; subst he7
                                    have hpairStruct : ∃ sN, tyPair2 = .struct sN ∧ S.module.structs.lookup sN = some [.int 256, .int 256] := by
                                      cases tyPair2 with
                                      | struct sN => exact ⟨sN, rfl, beq_iff_eq.mp hPairTy⟩
                                      | _ => simp [isPairI256Struct] at hPairTy
                                    obtain ⟨sN, rfl, hsN⟩ := hpairStruct
                                    have hsNHT : Fe.Sonatina.H.Ty.hType S.module.structs Fe.Sonatina.H.sizeFuel (.struct sN) = true := by
                                      simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, hsN, Fe.Sonatina.H.widths]
                                    obtain ⟨env8, hbv8, hbm9_2⟩ := hbody_step_ok_ds hbm9_1 (by
                                      simp only [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, List.mapM_cons, List.mapM_nil,
                                        Option.pure_def, Option.bind_eq_bind, Option.bind_some]
                                      rw [insert_ne hEncL, insert_ne hO3L, insert_ne hL63L, insert_ne hG2L, insert_ne hG1L,
                                        insert_ne hO2L, insert_ne hRL, insert_ne hO1L, insert_ne hPL,
                                        Std.TreeMap.getElem?_insert_self, Std.TreeMap.getElem?_insert_self]
                                      simp only [Option.bind_some, Fe.Sonatina.H.HSection.ctx, hsNHT, ↓reduceIte,
                                        Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.Ty.fieldTys,
                                        hsN, decide_eq_true_eq, Bool.and_eq_true,
                                        Bool.true_and, Bool.and_true, beq_self_eq_true,
                                        show uLen.toNat = len from rfl, hlenLt, hencLt, and_self]; rfl)
                                    have he8 := bindVals_one_eq hbv8; subst he8
                                    have h9eq := hbody_nil_eq hbm9_2; subst h9eq
                                    refine ⟨hblocks_ret_vals_ds h9t (by simp [evalOp]) hres9, ?_⟩
                                    -- N: nb4 -> nb2 -> nb3 -> ret
                                    have hcmp2F : Fe.Sem.IntTy.compare .gt (len : Int) (maxDynLen : Int) = false := by
                                      simp [Fe.Sem.IntTy.compare]; omega
                                    rw [hcmp2F] at hnst43
                                    let frB4_4 := (frB4_3.setVal nC2 (.bool false)).succ
                                    have hnbr4 := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := frB4_4) (blk := nb4) (tgtBlk := nb2) (cond := false) (rest := rest) (s := s) (w := w)
                                      hnf (by simp [frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn4])
                                      (by rw [← Array.getElem?_toList, hns4]; rfl) rfl
                                      hnt4 (by rw [hc2]; exact succ_setVal_env_self (by simp [frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnC2Lt]))
                                      (by simp [frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, he2B, hn2]) hp2 (by simp [he2A])
                                    simp only [Bool.false_eq_true, ↓reduceIte, he2B] at hnbr4
                                    let frB2 := frB4_4.jumpArgs 2 [] []
                                    split at hnb2; swap; · cases hnb2
                                    rename_i s20 nU1 cU1 s21 nU2 fU t2g hns2 hnt2
                                    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb2
                                    obtain ⟨hnU1Lt, hnU2Lt, hnU1L, hnU2L, hcU1, hfU, ht2gB, ht2gA⟩ := hnb2
                                    have hSt2 : ∀ (k : Nat) st_k, (([⟨s20, .define nU1 (.const cU1)⟩, ⟨s21, .define nU2 (.forward fU)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb2.statements[k]? = some st_k := by
                                      intro k st_k hk; rw [← Array.getElem?_toList, hns2]; exact hk
                                    have hnst20 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := frB2) (blk := nb2) (rest := rest) (s := s) (w := w)
                                      ⟨hnf, by simp [frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 0 _ rfl, rfl⟩
                                      hcU1 (by simp [frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnU1Lt])
                                    let frB2_1 := (frB2.setVal nU1 unitValue).succ
                                    have hnst21 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := frB2_1) (blk := nb2) (rest := rest) (s := s) (w := w)
                                      ⟨hnf, by simp [frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 1 _ rfl, rfl⟩
                                      (by rw [hfU]; exact succ_setVal_env_self (by simp [frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnU1Lt]))
                                      (by simp [frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnU2Lt])
                                    let frB2_2 := (frB2_1.setVal nU2 unitValue).succ
                                    have hngt3 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := frB2_2) (blk := nb2) (tgtBlk := nb3) (rest := rest) (s := s) (w := w)
                                      hnf (by simp [frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn2])
                                      (by rw [← Array.getElem?_toList, hns2]; rfl) rfl
                                      hnt2 (by simp [frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, ht2gB, hn3]) hp3 ht2gA
                                    rw [ht2gB] at hngt3
                                    let frB3 := frB2_2.jumpArgs 3 [] []
                                    have hB3Len : frB3.env[nLen]? = some (some (.int len)) := by
                                      simp only [jumpArgs_nil_env, frB3, frB2_2, succ_setVal_env_ne hnU2L.symm, frB2_1, succ_setVal_env_ne hnU1L.symm,
                                        frB2, frB4_4, succ_setVal_env_ne hnC2L.symm, hB4_3Len]
                                    split at hnb3; swap; · cases hnb3
                                    rename_i s30 n63 c63 s31 nL63 lA rA s32 nMsk cMsk s33 nEnc0 lB rB s34 nEnc fEnc s35 nPair aggTy fsP ro hns3 hnt3
                                    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, and_assoc] at hnb3
                                    obtain ⟨hn63Lt, hnL63Lt, hnMskLt, hnEnc0Lt, hnEncLt, hnPairLt, hn63L, hnL63L, hnMskL, hnMsk63, hnEnc0L, hnEncL, hc63, hlA, hrA, hcMsk, hlB, hrB, htyL63, hfEnc, hfsP, hro⟩ := hnb3
                                    have hSt3 : ∀ (k : Nat) st_k, (([⟨s30, .define n63 (.const c63)⟩, ⟨s31, .define nL63 (.binary (.add .checked) lA rA)⟩,
                                        ⟨s32, .define nMsk (.const cMsk)⟩, ⟨s33, .define nEnc0 (.binary .bitAnd lB rB)⟩,
                                        ⟨s34, .define nEnc (.forward fEnc)⟩, ⟨s35, .define nPair (.aggregateMake aggTy fsP)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb3.statements[k]? = some st_k := by
                                      intro k st_k hk; rw [← Array.getElem?_toList, hns3]; exact hk
                                    have hnst30 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := frB3) (blk := nb3) (rest := rest) (s := s) (w := w)
                                      ⟨hnf, by simp [frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn3], hSt3 0 _ rfl, rfl⟩
                                      (evalExpr_sconstInt (by decide) hc63) (by simp [frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hn63Lt])
                                    let frB3_1 := (frB3.setVal n63 (.int 63)).succ
                                    have hviLen : isIntTy P (b.values[nLen]!.ty) 256 false = true := by
                                      obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec htyLen
                                      have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                                      have hEq : b.values[nLen]! = vi := by rw [getElem!_pos b.values nLen hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                                      rw [hEq]; simp [isIntTy, hty, hti]
                                    have hnst31 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := frB3_1) (blk := nb3) (rest := rest) (s := s) (w := w)
                                      ⟨hnf, by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn3], hSt3 1 _ rfl, rfl⟩
                                      (by rw [hlA]; simp only [frB3_1, succ_setVal_env_ne hn63L.symm, hB3Len]; rfl)
                                      (by rw [hrA]; exact succ_setVal_env_self (by simp [frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hn63Lt]))
                                      (by rw [hlA]; exact htyLen)
                                      (by rw [hlA]; exact binaryValue_u256_addChecked hviLen hl63Lt)
                                      (by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnL63Lt])
                                    let frB3_2 := (frB3_1.setVal nL63 (.int (len + 63))).succ
                                    have hnst32 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := frB3_2) (blk := nb3) (rest := rest) (s := s) (w := w)
                                      ⟨hnf, by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn3], hSt3 2 _ rfl, rfl⟩
                                      (evalExpr_sconstInt (by decide) hcMsk) (by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnMskLt])
                                    let frB3_3 := (frB3_2.setVal nMsk (.int mask32)).succ
                                    have hviL63 : isIntTy P (b.values[nL63]!.ty) 256 false = true := by
                                      obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec htyL63
                                      have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                                      have hEq : b.values[nL63]! = vi := by rw [getElem!_pos b.values nL63 hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                                      rw [hEq]; simp [isIntTy, hty, hti]
                                    have hnst33 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := frB3_3) (blk := nb3) (rest := rest) (s := s) (w := w)
                                      ⟨hnf, by simp [frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn3], hSt3 3 _ rfl, rfl⟩
                                      (by rw [hlB]; simp only [frB3_3, succ_setVal_env_ne hnMsk63.symm]; exact succ_setVal_env_self (by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnL63Lt]))
                                      (by rw [hrB]; exact succ_setVal_env_self (by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnMskLt]))
                                      (by rw [hlB]; exact htyL63)
                                      (by rw [hlB]; exact binaryValue_u256_bitAnd hviL63 hl63Lt (by decide))
                                      (by simp [frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnEnc0Lt])
                                    rw [hencEq] at hnst33
                                    let frB3_4 := (frB3_3.setVal nEnc0 (.int (32 + ((len + 31) / 32) * 32))).succ
                                    have hnst34 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := frB3_4) (blk := nb3) (rest := rest) (s := s) (w := w)
                                      ⟨hnf, by simp [frB3_4, frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn3], hSt3 4 _ rfl, rfl⟩
                                      (by rw [hfEnc]; exact succ_setVal_env_self (by simp [frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnEnc0Lt]))
                                      (by simp [frB3_4, frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnEncLt])
                                    let frB3_5 := (frB3_4.setVal nEnc (.int (32 + ((len + 31) / 32) * 32))).succ
                                    cases hfsL : fsP.toList with
                                    | nil => rw [hfsL] at hfsP; cases hfsP
                                    | cons fp0 r1 => cases r1 with
                                      | nil => rw [hfsL] at hfsP; cases hfsP
                                      | cons fp1 r2 => cases r2 with
                                        | cons _ _ => rw [hfsL] at hfsP; cases hfsP
                                        | nil =>
                                          rw [hfsL] at hfsP; simp only [Bool.and_eq_true, beq_iff_eq] at hfsP
                                          obtain ⟨hfp0, hfp1⟩ := hfsP
                                          have hfsEq : fsP = #[fp0, fp1] := Array.toList_inj.mp (by simpa using hfsL)
                                          subst hfsEq
                                          have hnst35 := step_define_aggMake2 (P := P) (host := specHost regionLen creations) (I := I)
                                            (fr := frB3_5) (blk := nb3) (rest := rest) (s := s) (w := w)
                                            ⟨hnf, by simp [frB3_5, frB3_4, frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn3], hSt3 5 _ rfl, rfl⟩
                                            (by rw [hfp0]; simp only [frB3_5, succ_setVal_env_ne hnEncL.symm, frB3_4, succ_setVal_env_ne hnEnc0L.symm,
                                                frB3_3, succ_setVal_env_ne hnMskL.symm, frB3_2, succ_setVal_env_ne hnL63L.symm,
                                                frB3_1, succ_setVal_env_ne hn63L.symm, hB3Len]; rfl)
                                            (by rw [hfp1]; exact succ_setVal_env_self (by simp [frB3_4, frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnEncLt]))
                                            (by simp [frB3_5, frB3_4, frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnPairLt])
                                          let frB3_6 := (frB3_5.setVal nPair (.agg #[.int len, .int (32 + ((len + 31) / 32) * 32)])).succ
                                          have hret : AtReturn frB3_6 (.agg #[.int len, .int (32 + ((len + 31) / 32) * 32)]) :=
                                            atReturn_some_ds hnf (by simp [frB3_6, frB3_5, frB3_4, frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn3])
                                              (by rw [← Array.getElem?_toList, hns3]; rfl) hnt3 rfl
                                              (by simp [frB3_6, frB3_5, frB3_4, frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0])
                                              (by simp [frB3_6, frB3_5, frB3_4, frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0])
                                              (by rw [hro]; exact succ_setVal_env_self (by simp [frB3_5, frB3_4, frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnPairLt]))
                                          exact ⟨fr0, s, w, frB3_6, hent,
                                            hPre4.trans ((Steps.single hnst43).trans ((Steps.single hnbr4).trans
                                              ((Steps.single hnst20).trans ((Steps.single hnst21).trans
                                                ((Steps.single hngt3).trans ((Steps.single hnst30).trans
                                                  ((Steps.single hnst31).trans ((Steps.single hnst32).trans
                                                    ((Steps.single hnst33).trans ((Steps.single hnst34).trans (.single hnst35))))))))))), hret⟩
                                  · intro hgt2
                                    obtain ⟨env5, hbv5, hbm5_1⟩ := hbody_step_ok_ds hbm5 (by
                                      rw [stepInst_gt_u256 (a := len) (b := maxDynLen)
                                        (by simp only [evalOp]; rw [insert_ne hG1L, insert_ne hO2L, insert_ne hRL, insert_ne hO1L, insert_ne hPL, Std.TreeMap.getElem?_insert_self])
                                        (by simp [evalOp]), ite_eq_left hgt2])
                                    have he5 := bindVals_one_eq hbv5; subst he5
                                    have h5eq := hbody_nil_eq hbm5_1; subst h5eq
                                    have hblksE := hblocks_br_next_ds (cond := true) h5t (by simp [evalOp]) hres5
                                    simp only [↓reduceIte] at hblksE
                                    obtain ⟨boE, hbmE, hresE⟩ := hblocks_step_body hbE hbEp hblksE
                                    rw [hEb] at hbmE
                                    obtain ⟨oE, hce, hcontE⟩ := hbody_call_out_ds (vs := []) hbmE (by simp)
                                    have hcmp2T : Fe.Sem.IntTy.compare .gt (len : Int) (maxDynLen : Int) = true := by
                                      simp [Fe.Sem.IntTy.compare]; omega
                                    rw [hcmp2T] at hnst43
                                    let frB4_4 := (frB4_3.setVal nC2 (.bool true)).succ
                                    have hnbr4 := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := frB4_4) (blk := nb4) (tgtBlk := nb1) (cond := true) (rest := rest) (s := s) (w := w)
                                      hnf (by simp [frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn4])
                                      (by rw [← Array.getElem?_toList, hns4]; rfl) rfl
                                      hnt4 (by rw [hc2]; exact succ_setVal_env_self (by simp [frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnC2Lt]))
                                      (by simp [frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, ht2B, hn1]) hp1 (by simp [ht2A])
                                    simp only [↓reduceIte, ht2B] at hnbr4
                                    let frB1 := frB4_4.jumpArgs 1 [] []
                                    obtain ⟨hoE, hexE⟩ := decodeError_sound (regionLen := regionLen) (creations := creations)
                                      (rest := { frB1 with work := [], pending := some ⟨.define vE, #[]⟩ } :: rest)
                                      (s := s) (w := w) herrOk hce
                                    subst hoE; subst hcontE
                                    obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                                      ⟨hnf, by simp [frB1, frB4_4, frB4_3, frB4_2, frB4_1, frB4, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn1], hSt1, rfl⟩
                                      (by simp) herrBody hexE
                                    exact ⟨hresE, .inr ⟨fr0, s, w, mE, sE, wE, hent,
                                      hPre4.trans ((Steps.single hnst43).trans ((Steps.single hnbr4).trans hstE)), hexitE⟩⟩
                                constructor
                                · intro ⟨hle1, hle2⟩; exact (hCase1 hle1).1 hle2
                                · intro hnot
                                  by_cases hle1 : len ≤ inputLen - (pos + 32)
                                  · exact (hCase1 hle1).2 (by omega)
                                  · have hgt1 : len > inputLen - (pos + 32) := by omega
                                    obtain ⟨env4, hbv4, hbm8_1⟩ := hbody_step_ok_ds hbm8 (by
                                      rw [stepInst_gt_u256 (a := len) (b := inputLen - (pos + 32))
                                        (by simp only [evalOp]; rw [insert_ne hO2L, insert_ne hRL, insert_ne hO1L, insert_ne hPL, Std.TreeMap.getElem?_insert_self])
                                        (by simp only [evalOp]; rw [insert_ne hO2R, Std.TreeMap.getElem?_insert_self]), ite_eq_left hgt1])
                                    have he4 := bindVals_one_eq hbv4; subst he4
                                    have h8eq := hbody_nil_eq hbm8_1; subst h8eq
                                    have hblksE := hblocks_br_next_ds (cond := true) h8t (by simp [evalOp]) hres8
                                    simp only [↓reduceIte] at hblksE
                                    obtain ⟨boE, hbmE, hresE⟩ := hblocks_step_body hbE hbEp hblksE
                                    rw [hEb] at hbmE
                                    obtain ⟨oE, hce, hcontE⟩ := hbody_call_out_ds (vs := []) hbmE (by simp)
                                    have hcmp1T : Fe.Sem.IntTy.compare .gt (len : Int) ((inputLen - (pos + 32) : Nat) : Int) = true := by
                                      simp [Fe.Sem.IntTy.compare]; omega
                                    rw [hcmp1T] at hnst7
                                    let fr8 := (fr7.setVal nC1 (.bool true)).succ
                                    have hnbr0 := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := fr8) (blk := nb0) (tgtBlk := nb1) (cond := true) (rest := rest) (s := s) (w := w)
                                      hnf (by simp [fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                                      (by rw [← Array.getElem?_toList, hns0]; rfl) rfl
                                      hnt0 (by rw [hc1]; exact succ_setVal_env_self (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnC1Lt]))
                                      (by simp [fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, ht1B, hn1]) hp1 (by simp [ht1A])
                                    simp only [↓reduceIte, ht1B] at hnbr0
                                    let frB1 := fr8.jumpArgs 1 [] []
                                    obtain ⟨hoE, hexE⟩ := decodeError_sound (regionLen := regionLen) (creations := creations)
                                      (rest := { frB1 with work := [], pending := some ⟨.define vE, #[]⟩ } :: rest)
                                      (s := s) (w := w) herrOk hce
                                    subst hoE; subst hcontE
                                    obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                                      ⟨hnf, by simp [frB1, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hn1], hSt1, rfl⟩
                                      (by simp) herrBody hexE
                                    exact ⟨hresE, .inr ⟨fr0, s, w, mE, sE, wE, hent,
                                      hPre7.trans ((Steps.single hnst7).trans ((Steps.single hnbr0).trans hstE)), hexitE⟩⟩
                        | _ => rw [ht3] at hrest3t; cases hrest3t
                      | _ => rw [ht3] at hrest3t; cases hrest3t
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `core::abi::checked_dynamic_payload_with_input_len<Sol, CallData>`. -/
def checkedDynPayloadWithInputLenOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 3 [0] && b.blocks.size == 1 &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, t0), (p1, .int 256), (p2, .int 256)], some b0, some nb0 =>
      isSingleI256Struct U t0 && [p0, p1, p2].Nodup && b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term, nb0.statements.toList, nb0.terminator with
          | [⟨[(vFe, .int 256)], .base (.call gFeU [.var p1a, .imm 256 32, .var p2a])⟩,
             ⟨[(vRes, _)], .base (.call gAfU [.var p0a, .var p1b, .var p2b])⟩],
            .base (.ret [.var vRes']),
            [⟨_, .define n32 (.const c32)⟩,
             ⟨_, .define nFe (.call _ gFeN aFe eFe)⟩,
             ⟨_, .define nRes (.call _ gAfN aAf eAf)⟩],
            .return (some ro) =>
            p1a == p1 && p2a == p2 && vFe != p0 && vFe != p1 && vFe != p2 &&
            p0a == p0 && p1b == p1 && p2b == p2 && vRes' == vRes &&
            n32 < b.values.size && nFe < b.values.size && nRes < b.values.size &&
            n32 != 0 && n32 != 1 && n32 != 2 && nFe != 0 && nFe != 1 && nFe != 2 &&
            sconstIntIs P c32 32 &&
            checkedFrameEndOk P U gFeU gFeN && callArgsIs aFe eFe [1, n32, 2] &&
            checkedDynPayloadAfterHeadOk P U gAfU gAfN && callArgsIs aAf eAf [0, 1, 2] &&
            ro.value == nRes
          | _, _, _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

theorem checkedDynPayloadWithInputLen_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {c : Nat} {path : List CellStep} {x : Value}
    {base pos inputLen : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : checkedDynPayloadWithInputLenOk P S.module gU gN = true)
    (hwrel : WorldRel w st)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.int base]))
    (hbase : base < 2 ^ 256) (hpos : pos < 2 ^ 256) (hin : inputLen < 2 ^ 256)
    (hrun : ExecFunc S I gU [.agg [.int 256 base], .int 256 pos, .int 256 inputLen] st o) :
    (∃ (len : Nat), len ≤ maxDynLen ∧
      let enc := 32 + ((len + 31) / 32) * 32
      o = .ret [.agg [.int 256 len, .int 256 enc]] st ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c path), .int pos, .int inputLen] #[] rest s w
        (.agg #[.int len, .int enc]) s w) ∨
    (o = .halt (.ends (.error (.revert .empty))) ∧
      ExitsWith P (specHost regionLen creations) I gN #[.ref (.cell c path), .int pos, .int inputLen] #[] rest s w
        (.revert .empty)) := by
  unfold checkedDynPayloadWithInputLenOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 t0 p1 p2 b0 nb0
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Array.isEmpty_iff, and_assoc] at hrest
      obtain ⟨_, hnd, hb0p, hb0b, _, hrest⟩ := hrest
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hnd
      obtain ⟨⟨h01, h02⟩, h12, _⟩ := hnd
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            next vFe gFeU p1a p2a vRes _ gAfU p0a p1b p2b vRes'
                s0 n32 c32 s1 nFe sp1 gFeN aFe eFe s2 nRes sp2 gAfN aAf eAf ro h1b h1t hns0 hnt0 =>
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hb1s
            obtain ⟨rfl, rfl, hFe0, hFe1, hFe2, rfl, rfl, rfl, rfl, hn32Lt, hnFeLt, hnResLt, hn320, hn321, hn322, hnFe0, hnFe1, hnFe2, hc32, hfeOk, haFe, hafOk, haAf, hro⟩ := hb1s
            obtain ⟨env0, hp0, hp1U, hp2U, hblks0⟩ := execFunc_enter_3 hf hp h01 h02 h12 hb0 hrun
            obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
            rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
            have hblks1 := hblocks_jump_next_ds ht0 hres0
            obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
            rw [h1b] at hbm1
            obtain ⟨oFe, hcfe, hcontFe⟩ := hbody_call_out_ds hbm1 (by simp [evalOp, hp1U, hp2U]; rfl)
            have hnf := simpleBody_noFlags hsb
            have hent0 := simpleBody_entry hsb
            have hvalLe := simpleBody_valLe hsb
            have hent := enterSimpleBody3 (host := specHost regionLen creations) (I := I)
              (v0 := .ref (.cell c path)) (v1 := .int pos) (v2 := .int inputLen) (s := s) (w := w) hb hsb
              (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
            let fr0 := (((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c path))).setVal 1 (.int pos)).setVal 2 (.int inputLen)
            have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
            have hSt0 : ∀ (k : Nat) st_k, (([⟨s0, .define n32 (.const c32)⟩,
                ⟨s1, .define nFe (.call sp1 gFeN aFe eFe)⟩,
                ⟨s2, .define nRes (.call sp2 gAfN aAf eAf)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb0.statements[k]? = some st_k := by
              intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
            have hnst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr0) (blk := nb0) (rest := rest) (s := s) (w := w)
              ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
              (evalExpr_sconstInt (by decide) hc32) (by rw [h0sz]; exact hn32Lt)
            let fr1 := (fr0.setVal n32 (.int 32)).succ
            obtain ⟨heFe, hmaFe⟩ := mapM_args_3_ds (fr := fr1) haFe
              (by rw [show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hn321.symm]; simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
              (by exact succ_setVal_env_self (by rw [h0sz]; exact hn32Lt))
              (by rw [show fr1.env[2]? = fr0.env[2]? from succ_setVal_env_ne hn322.symm]; simp [fr0, Frame.setVal, frame0, show 2 < b.values.size by omega]; rfl)
            subst heFe
            have hfeBody : (nBodyOf P gFeN).isSome = true := by
              unfold checkedFrameEndOk at hfeOk
              cases hbf : bodyOf P gFeN with | none => cases hfu : S.module.func? gFeU <;> simp [hbf, hfu] at hfeOk | some _ => exact bodyOf_nBodyOf_isSome hbf
            have hfeS := checkedFrameEnd_sound (regionLen := regionLen) (creations := creations)
              (rest := { fr1 with work := [], pending := some ⟨.define nFe, #[]⟩ } :: rest)
              (s := s) (w := w) hfeOk hpos (by decide) hin hcfe
            by_cases hfit : pos + 32 ≤ inputLen
            · obtain ⟨hfeU, hfeN⟩ := hfeS.1 hfit
              subst hfeU
              obtain ⟨env1, hbv1, hbm1_1⟩ := hcontFe
              have he1 := bindVals_one_eq hbv1; subst he1
              have hnst1 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
                hmaFe hfeBody (by simp [fr1, h0sz, hnFeLt]) (by simp [fr1, fr0, frame0]) hfeN
              let fr2 := (fr1.setVal nFe (.int (pos + 32))).succ
              obtain ⟨heAf, hmaAf⟩ := mapM_args_3_ds (fr := fr2) haAf
                (by rw [show fr2.env[0]? = fr1.env[0]? from succ_setVal_env_ne hnFe0.symm,
                        show fr1.env[0]? = fr0.env[0]? from succ_setVal_env_ne hn320.symm]; simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                (by rw [show fr2.env[1]? = fr1.env[1]? from succ_setVal_env_ne hnFe1.symm,
                        show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hn321.symm]; simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                (by rw [show fr2.env[2]? = fr1.env[2]? from succ_setVal_env_ne hnFe2.symm,
                        show fr1.env[2]? = fr0.env[2]? from succ_setVal_env_ne hn322.symm]; simp [fr0, Frame.setVal, frame0, show 2 < b.values.size by omega]; rfl)
              subst heAf
              have hafBody : (nBodyOf P gAfN).isSome = true := by
                unfold checkedDynPayloadAfterHeadOk at hafOk
                cases hba : bodyOf P gAfN with | none => cases hfu : S.module.func? gAfU <;> simp [hba, hfu] at hafOk | some _ => exact bodyOf_nBodyOf_isSome hba
              obtain ⟨oAf, hcaf, hcontAf⟩ := hbody_call_out_ds hbm1_1 (by
                simp [evalOp, insert_ne hFe0, insert_ne hFe1, insert_ne hFe2, hp0, hp1U, hp2U]; rfl)
              obtain ⟨len, hlenLt, hokAf, herrAf⟩ := checkedDynPayloadAfterHead_sound (regionLen := regionLen) (creations := creations)
                (rest := { fr2 with work := [], pending := some ⟨.define nRes, #[]⟩ } :: rest)
                hafOk hwrel hc hget hbase hfit hin hcaf
              by_cases hgood : len ≤ inputLen - (pos + 32) ∧ len ≤ maxDynLen
              · obtain ⟨hoAf, hretAf⟩ := hokAf hgood
                subst hoAf
                obtain ⟨env2, hbv2, hbm1_2⟩ := hcontAf
                have he2 := bindVals_one_eq hbv2; subst he2
                have h1eq := hbody_nil_eq hbm1_2; subst h1eq
                have hnst2 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                  ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                  hmaAf hafBody (by simp [fr2, fr1, h0sz, hnResLt]) (by simp [fr2, fr1, fr0, frame0]) hretAf
                let fr3 := (fr2.setVal nRes (.agg #[.int len, .int (32 + ((len + 31) / 32) * 32)])).succ
                have hret : AtReturn fr3 (.agg #[.int len, .int (32 + ((len + 31) / 32) * 32)]) :=
                  atReturn_some_ds hnf (by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                    (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl
                    (by simp [fr3, fr2, fr1, fr0, frame0]) (by simp [fr3, fr2, fr1, fr0, frame0])
                    (by rw [hro]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnResLt]))
                exact .inl ⟨len, hgood.2, hblocks_ret_vals_ds h1t (by simp [evalOp]) hres1,
                  ⟨fr0, s, w, fr3, hent, ((Steps.single hnst0).trans hnst1).trans hnst2, hret⟩⟩
              · obtain ⟨hoAf, hexAf⟩ := herrAf hgood
                subst hoAf; subst hcontAf
                obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                  ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                  hmaAf hafBody hexAf
                exact .inr ⟨hres1, .inr ⟨fr0, s, w, mE, sE, wE, hent, ((Steps.single hnst0).trans hnst1).trans hstE, hexitE⟩⟩
            · obtain ⟨hfeU, hfeN⟩ := hfeS.2 (by omega)
              subst hfeU; subst hcontFe
              obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
                hmaFe hfeBody hfeN
              exact .inr ⟨hres1, .inr ⟨fr0, s, w, mE, sE, wE, hent, (Steps.single hnst0).trans hstE, hexitE⟩⟩
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `core::ptr::alloc_bytes_unchecked`: `evm_malloc` + `ptr_to_int` / `Builtin.Malloc`. -/
def allocBytesUncheckedOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 1 [] && b.blocks.size == 1 &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, .int 256)], some b0, some nb0 =>
      b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term, nb0.statements.toList, nb0.terminator with
          | [⟨[(vRaw, .ptr (.int 8))], .base (.malloc (.var p0'))⟩,
             ⟨[(vPtr, .int 256)], .base (.cast .ptrToInt (.var vRaw') (.int 256))⟩],
            .base (.ret [.var vPtr']),
            [⟨_, .define nPtr (.call _ malN argsM effsM)⟩],
            .return (some ro) =>
            p0' == p0 && vRaw' == vRaw && vPtr' == vPtr &&
            nPtr < b.values.size && ro.value == nPtr && callArgsIs argsM effsM [0] &&
            match P.funcs[malN]? with
            | some fn => match fn.kind with
              | .intrinsic (.builtin .Malloc) ps res _ =>
                match ps.toList with
                | [pty] => P.types[pty]?.isSome && isIntTy P (unwrapViewTy P pty) 256 false && isPtrTy P res
                | _ => false
              | _ => false
            | none => false
          | _, _, _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

theorem allocBytesUnchecked_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {G : W} {s : InterpState} {w : World}
    {st : Fe.Sonatina.H.State} {o : FOut} {n : Nat} {rest : List Frame}
    (hok : allocBytesUncheckedOk P S.module gU gN = true)
    (hrel : StRel G s w st) (hn : n < 2 ^ 256)
    (hbud : st.heapReq + Fe.Sonatina.H.align32 n < Fe.Sonatina.H.heapBudget)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    ∃ (addr : Nat) (fresh : List UInt8),
      fresh.length = n ∧
      let w' : World := { w with memory := w.memory ++ ⟨Array.replicate n 0⟩ }
      let st' : Fe.Sonatina.H.State := { st.alloc .malloc n addr fresh with heapReq := st.heapReq + Fe.Sonatina.H.align32 n }
      let e : HeapEntry := ⟨w.memory.size, n, st.blocks.size⟩
      let G' : W := { G with heap := e :: G.heap, spent := G.spent + Fe.Sonatina.H.align32 n }
      o = .ret [.ptr st.blocks.size 0] st' ∧
      G ≤ G' ∧ StRel G' s w' st' ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.ptr w.memory.size) s w' := by
  unfold allocBytesUncheckedOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 b0 nb0
      simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff] at hrest
      obtain ⟨⟨⟨hb0p, hb0b⟩, _⟩, hrest⟩ := hrest
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            rename_i vRaw p0' vPtr vRaw' vPtr' s0 nPtr sp0 malN argsM effsM ro h1b h1t hns0 hnt0
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hb1s
            obtain ⟨rfl, rfl, rfl, hnPtrLt, hro, haM, hmal⟩ := hb1s
            cases hfn : P.funcs[malN]? with
            | none => rw [hfn] at hmal; cases hmal
            | some fn =>
              rw [hfn] at hmal; dsimp only at hmal
              cases hfk : fn.kind with
              | body _ _ _ _ _ => simp [hfk] at hmal
              | intrinsic ik ps res tyArgs =>
                rw [hfk] at hmal
                cases ik <;> try simp at hmal
                rename_i bi
                cases bi <;> try (simp at hmal; done)
                dsimp only at hmal
                obtain ⟨pty, hptySome, hptyInt, hresPtr, hpsEq⟩ :
                    ∃ pty, P.types[pty]?.isSome = true ∧ isIntTy P (unwrapViewTy P pty) 256 false = true ∧
                      isPtrTy P res = true ∧ ps = #[pty] := by
                  cases hpsL : ps.toList with
                  | nil => rw [hpsL] at hmal; cases hmal
                  | cons pty tl =>
                    cases tl with
                    | cons _ _ => rw [hpsL] at hmal; cases hmal
                    | nil =>
                      rw [hpsL] at hmal
                      simp only [Bool.and_eq_true] at hmal
                      exact ⟨pty, hmal.1.1, hmal.1.2, hmal.2, Array.toList_inj.mp (by simpa using hpsL)⟩
                subst hpsEq
                obtain ⟨env0, hp0, hblks0⟩ := execFunc_enter_1 hf hp hb0 hrun
                obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
                have hblks1 := hblocks_jump_next_ds ht0 hres0
                obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                rw [h1b] at hbm1
                cases hbm1 with
                | step hst _ _ => simp [stepInst] at hst
                | exit hst => simp [stepInst] at hst
                | ub hst => simp [stepInst] at hst
                | alloca ha _ _ _ _ _ => cases ha
                | objAlloc ha _ _ _ _ _ => cases ha
                | call ha _ _ _ _ => cases ha
                | callHalt ha _ _ => cases ha
                | exhausted ha hsz hsc hlt =>
                  cases ha; simp [evalOp, hp0] at hsz; subst hsz
                  simp [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at hlt
                  omega
                | malloc ha hsz hsc hlt haddr hfresh hbv1 hbm1_1 =>
                  cases ha; simp [evalOp, hp0] at hsz; subst hsz
                  have hwn : st.word (.int 256 n) = n := by
                    simp [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
                  simp only [hwn] at hlt haddr hfresh hbv1 hbm1_1
                  rename_i mAddr mFresh
                  have he1 := bindVals_one_eq hbv1; subst he1
                  let st' := { st.alloc .malloc n mAddr mFresh with heapReq := st.heapReq + Fe.Sonatina.H.align32 n }
                  obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1 (by
                    simp [stepInst, evalOp, Fe.Sonatina.H.castVal, Fe.Sonatina.H.Ty.value,
                      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.widths]; exact ⟨rfl, rfl⟩)
                  have he2 := bindVals_one_eq hbv2; subst he2
                  have h1eq := hbody_nil_eq hbm1_2; subst h1eq
                  have hoU := hblocks_ret_vals_ds h1t (by simp [evalOp]; rfl) hres1
                  obtain ⟨hmemLt, hGle, hrel', _⟩ := StRel.allocHeap hrel hbud hfresh
                  refine ⟨mAddr, mFresh, hfresh, hoU, hGle, hrel', ?_⟩
                  -- N-side
                  have hnf := simpleBody_noFlags hsb
                  have hent0 := simpleBody_entry hsb
                  have hvalLe := simpleBody_valLe hsb
                  have hent := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
                    (v0 := .int n) (s := s) (w := w) hb hsb (fun _ _ hc => by simp at hc)
                  let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
                  have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
                  obtain ⟨heM, hmaM⟩ := mapM_args_1_ds (fr := fr0) haM
                    (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                  subst heM
                  have hsc := scalarArgs_single_nonref (P := P) (host := specHost regionLen creations)
                    (keepViews := false) (p0 := pty) (v0 := .int n) hptySome (fun _ h => by cases h)
                  have hptyUnw : (P.types[unwrapViewTy P pty]?).isSome = true := by
                    unfold isIntTy at hptyInt
                    cases h1 : P.types[unwrapViewTy P pty]? with | none => simp [h1] at hptyInt | some _ => rfl
                  have hnMod : ((n : Int) % (wordMod : Int)).toNat = n := by unfold wordMod; omega
                  have hwa : WordArgs P #[pty] #[.int n] [n] :=
                    ⟨rfl, fun p hp => by simp at hp; subst hp; simp [wordParam, hptySome, hptyUnw],
                     by simp [wordVal?, hnMod]⟩
                  have hrunM := exec_malloc (P := P) (regionLen := regionLen) (creations := creations)
                    (ps := #[pty]) (res := res) (tyArgs := tyArgs) (args := #[.int n]) (I := I) (s := s) (w := w)
                    hwa hresPtr hmemLt
                  have hSt0 : nb0.statements[0]? = some ⟨s0, .define nPtr (.call sp0 malN argsM #[])⟩ := by
                    rw [← Array.getElem?_toList, hns0]; rfl
                  have hnst0 := step_call_builtin_define (P := P) (host := specHost regionLen creations) (I := I)
                    (fr := fr0) (blk := nb0) (rest := rest) (s := s) (w := w)
                    ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0, rfl⟩
                    hmaM hfn hfk ⟨by decide, by decide, by decide, by decide, by decide⟩ hsc hrunM
                    (by rw [h0sz]; exact hnPtrLt)
                  let fr1 := (fr0.setVal nPtr (.ptr w.memory.size)).succ
                  have hret : AtReturn fr1 (.ptr w.memory.size) :=
                    atReturn_some_ds hnf (by simp [fr1, fr0, frame0, hent0, hn0])
                      (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl
                      (by simp [fr1, fr0, frame0]) (by simp [fr1, fr0, frame0])
                      (by rw [hro]; exact succ_setVal_env_self (by rw [h0sz]; exact hnPtrLt))
                  exact ⟨fr0, s, w, fr1, hent, .single hnst0, hret⟩
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `<std::evm::calldata::CallData as core::abi::ByteSource>::copy_to_memory_unchecked`. -/
def copyToMemoryUncheckedOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 4 [0] && b.blocks.size == 1 &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, t0), (p1, .int 256), (p2, .int 256), (p3, .int 256)], some b0, some nb0 =>
      isSingleI256Struct U t0 && [p0, p1, p2, p3].Nodup && b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term, nb0.statements.toList, nb0.terminator with
          | [⟨[(vBase, .int 256)], .extractConst (.var p0') 0⟩,
             ⟨[(vSrc, .int 256)], .base (.bin .add (.var vBase') (.var p2'))⟩,
             ⟨[], .base (.evm .calldataCopy [.var p1', .var vSrc', .var p3'])⟩],
            .base (.ret []),
            [⟨_, .define nBase (.load pl0 _)⟩,
             ⟨_, .define nPos (.forward f2)⟩,
             ⟨_, .define nSrc (.binary (.add .wrapping) lS rS)⟩,
             ⟨_, .define nU (.call _ cdcN argsC effsC)⟩],
            .return none =>
            p0' == p0 && vBase != p1 && vBase != p2 && vBase != p3 && vBase' == vBase && p2' == p2 &&
            vSrc != p1 && vSrc != p3 && vSrc' == vSrc && p1' == p1 && p3' == p3 &&
            nBase < b.values.size && nPos < b.values.size && nSrc < b.values.size && nU < b.values.size &&
            nBase != 1 && nBase != 2 && nBase != 3 &&
            nPos != 1 && nPos != 3 && nPos != nBase &&
            nSrc != 1 && nSrc != 3 &&
            hasCapFieldDS P b 0 0 && pl0.base == .capabilityTarget 0 && projFieldIs pl0.path 0 &&
            f2.value == 2 && lS.value == nBase && rS.value == nPos && isU256Val P b nBase &&
            callArgsIs argsC effsC [1, nSrc, 3] &&
            match P.funcs[cdcN]? with
            | some fn => match fn.kind with
              | .intrinsic (.builtin .CallDataCopy) ps _ _ =>
                match ps.toList with
                | [tp0, tp1, tp2] =>
                  P.types[tp0]?.isSome && isPtrTy P (unwrapViewTy P tp0) &&
                  P.types[tp1]?.isSome && isIntTy P (unwrapViewTy P tp1) 256 false &&
                  P.types[tp2]?.isSome && isIntTy P (unwrapViewTy P tp2) 256 false
                | _ => false
              | _ => false
            | none => false
          | _, _, _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

theorem copyToMemoryUnchecked_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {G : W} {s : InterpState} {w : World}
    {st : Fe.Sonatina.H.State} {o : FOut} {c : Nat} {path : List CellStep} {x : Value}
    {e : HeapEntry} {base pos copyLen : Nat} {rest : List Frame}
    (hok : copyToMemoryUncheckedOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.int base]))
    (_hbase : base < 2 ^ 256) (_hpos : pos < 2 ^ 256) (hlenPos : 0 < copyLen)
    (hfit : copyLen ≤ e.len) (hcopyLt : copyLen < 2 ^ 256)
    (hrun : ExecFunc S I gU [.agg [.int 256 base], .ptr e.block 0, .int 256 pos, .int 256 copyLen] st o) :
    let bs := I.calldata.readWithPadding ((base + pos) % 2 ^ 256) copyLen
    let w' : World := { w with memory := bs.write 0 w.memory e.addr copyLen }
    let st' : Fe.Sonatina.H.State := st.write (.at e.block 0) (bs.data.toList.map MByte.byte)
    let G' : W := { G with written := (e.block, 0, copyLen) :: G.written }
    o = .ret [] st' ∧ G ≤ G' ∧ StRel G' s w' st' ∧
    (∀ j < copyLen, Written G' e.block j) ∧
    ReturnsTo P (specHost regionLen creations) I gN
      #[.ref (.cell c path), .ptr e.addr, .int pos, .int copyLen] #[] rest s w unitValue s w' := by
  unfold copyToMemoryUncheckedOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 t0 p1 p2 p3 b0 nb0
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Array.isEmpty_iff, and_assoc] at hrest
      obtain ⟨_, hnd, hb0p, hb0b, _, hrest⟩ := hrest
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            next vBase p0' vSrc vBase' p2' p1' vSrc' p3'
                s0 nBase pl0 md0 s1 nPos f2 s2 nSrc lS rS s3 nU sp3 cdcN argsC effsC h1b h1t hns0 hnt0 =>
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hb1s
            obtain ⟨rfl, hvB1, hvB2, hvB3, rfl, rfl, hvS1, hvS3, rfl, rfl, rfl,
                hnBaseLt, hnPosLt, hnSrcLt, hnULt, hnB1, hnB2, hnB3, hnP1, hnP3, hnPB, hnS1, hnS3,
                hcap0, hplB, hplP, hf2, hlS, hrS, htyBase, haC, hcdc⟩ := hb1s
            cases hfn : P.funcs[cdcN]? with
            | none => rw [hfn] at hcdc; cases hcdc
            | some fn =>
              rw [hfn] at hcdc; dsimp only at hcdc
              cases hfk : fn.kind with
              | body _ _ _ _ _ => simp [hfk] at hcdc
              | intrinsic ik ps res tyArgs =>
                rw [hfk] at hcdc
                cases ik <;> try simp at hcdc
                rename_i bi
                cases bi <;> try (simp at hcdc; done)
                dsimp only at hcdc
                obtain ⟨tp0, tp1, tp2, htp0S, htp0P, htp1S, htp1I, htp2S, htp2I, hpsEq⟩ :
                    ∃ tp0 tp1 tp2, P.types[tp0]?.isSome = true ∧ isPtrTy P (unwrapViewTy P tp0) = true ∧
                      P.types[tp1]?.isSome = true ∧ isIntTy P (unwrapViewTy P tp1) 256 false = true ∧
                      P.types[tp2]?.isSome = true ∧ isIntTy P (unwrapViewTy P tp2) 256 false = true ∧
                      ps = #[tp0, tp1, tp2] := by
                  cases hpsL : ps.toList with
                  | nil => rw [hpsL] at hcdc; cases hcdc
                  | cons tp0 tl1 =>
                    cases tl1 with
                    | nil => rw [hpsL] at hcdc; cases hcdc
                    | cons tp1 tl2 =>
                      cases tl2 with
                      | nil => rw [hpsL] at hcdc; cases hcdc
                      | cons tp2 tl3 =>
                        cases tl3 with
                        | cons _ _ => rw [hpsL] at hcdc; cases hcdc
                        | nil =>
                          rw [hpsL] at hcdc
                          simp only [Bool.and_eq_true, and_assoc] at hcdc
                          obtain ⟨a, b, c, d, e, f⟩ := hcdc
                          exact ⟨tp0, tp1, tp2, a, b, c, d, e, f, Array.toList_inj.mp (by simpa using hpsL)⟩
                subst hpsEq
                let bs := I.calldata.readWithPadding ((base + pos) % 2 ^ 256) copyLen
                have hbsSz : bs.size = copyLen := Fe.Sonatina.H.readWithPadding_size _ _ _
                have hwr := StRel.writeHeapBytes hrel he rfl (o := 0) (bs := bs) (by rw [hbsSz]; omega)
                have hcopyNe0 : copyLen ≠ 0 := by omega
                simp only [hbsSz, hcopyNe0, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hwr
                obtain ⟨hrange, _, hGle, hrel', hwrit⟩ := hwr
                -- U execution
                obtain ⟨env0, hp0, hp1U, hp2U, hp3U, hblks0⟩ := execFunc_enter_4 hf hp hnd hb0 hrun
                obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
                have hblks1 := hblocks_jump_next_ds ht0 hres0
                obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                rw [h1b] at hbm1
                obtain ⟨env1, hbv1, hbm1_1⟩ := hbody_step_ok_ds hbm1 (by simp [stepInst, evalOp, hp0]; exact ⟨rfl, rfl⟩)
                have he1 := bindVals_one_eq hbv1; subst he1
                obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1
                  (stepInst_add_u256 (a := base) (b := pos) (by simp [evalOp]) (by simp [evalOp, insert_ne hvB2, hp2U]))
                have he2 := bindVals_one_eq hbv2; subst he2
                obtain ⟨env3, hbv3, hbm1_3⟩ := hbody_step_ok_ds hbm1_2 (by
                  show stepInst S.ctx I _ st (.base (.evm .calldataCopy [.var p1', .var vSrc', .var p3'])) =
                    .ok [] (st.write (.at e.block 0) (bs.data.toList.map MByte.byte))
                  simp [stepInst, evalOp, insert_ne hvS1, insert_ne hvB1, hp1U, insert_ne hvS3, insert_ne hvB3, hp3U,
                    Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity, Fe.Sonatina.EvmOp.memFree,
                    Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hrange, Fe.Sonatina.H.State.writeBytes,
                    ba_toList_eq_data_toList, bs])
                have he3 := bindVals_nil_eq hbv3; subst he3
                have h1eq := hbody_nil_eq hbm1_3; subst h1eq
                have hoU := hblocks_ret_vals_ds h1t (by simp; rfl) hres1
                refine ⟨hoU, hGle, hrel', hwrit, ?_⟩
                -- N execution
                have hnf := simpleBody_noFlags hsb
                have hent0 := simpleBody_entry hsb
                have hvalLe := simpleBody_valLe hsb
                have hplPEq := projFieldIs_eq hplP
                have hent := enterSimpleBody (host := specHost regionLen creations) (I := I)
                  (args := #[.ref (.cell c path), .ptr e.addr, .int pos, .int copyLen]) (s := s) (w := w) hb hsb rfl
                  (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
                let fr0 := ((((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c path))).setVal 1 (.ptr e.addr)).setVal 2 (.int pos)).setVal 3 (.int copyLen)
                have hfr0Eq : (List.range 4).foldl (fun fr i => fr.setVal i ((#[.ref (.cell c path), .ptr e.addr, .int pos, .int copyLen] : Array Value)[i]?.getD default)) (frame0 gN b #[] s.cells.size) = fr0 := by
                  simp [fr0, List.range_succ, List.range_zero]
                rw [hfr0Eq] at hent
                have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
                have hSt0 : ∀ (k : Nat) st_k, (([⟨s0, .define nBase (.load pl0 md0)⟩, ⟨s1, .define nPos (.forward f2)⟩,
                    ⟨s2, .define nSrc (.binary (.add .wrapping) lS rS)⟩, ⟨s3, .define nU (.call sp3 cdcN argsC effsC)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb0.statements[k]? = some st_k := by
                  intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
                have hnst0 := step_load_capField0 (host := specHost regionLen creations) (I := I)
                  (fr := fr0) (blk := nb0) (rest := rest) (s := s) (w := w)
                  ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
                  (placeBase_capTarget_eq hplB) hplPEq (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega])
                  hcap0 hc hget rfl (by rw [h0sz]; exact hnBaseLt)
                let fr1 := (fr0.setVal nBase (.int base)).succ
                have hnst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                  (fr := fr1) (blk := nb0) (rest := rest) (s := s) (w := w)
                  ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
                  (by rw [hf2, show fr1.env[2]? = fr0.env[2]? from succ_setVal_env_ne hnB2.symm]; simp [fr0, Frame.setVal, frame0, show 2 < b.values.size by omega]; rfl)
                  (by simp [fr1, h0sz, hnPosLt])
                let fr2 := (fr1.setVal nPos (.int pos)).succ
                have hviB : isIntTy P (b.values[nBase]!.ty) 256 false = true := by
                  obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec htyBase
                  have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                  have hEq : b.values[nBase]! = vi := by rw [getElem!_pos b.values nBase hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                  rw [hEq]; simp [isIntTy, hty, hti]
                have hnst2 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                  (fr := fr2) (blk := nb0) (rest := rest) (s := s) (w := w)
                  ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                  (by rw [hlS, show fr2.env[nBase]? = fr1.env[nBase]? from succ_setVal_env_ne hnPB.symm]; exact succ_setVal_env_self (by rw [h0sz]; exact hnBaseLt))
                  (by rw [hrS]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnPosLt]))
                  (by rw [hlS]; exact htyBase)
                  (by rw [hlS]; exact binaryValue_u256_addWrap hviB)
                  (by simp [fr2, fr1, h0sz, hnSrcLt])
                let fr3 := (fr2.setVal nSrc (.int ((base + pos) % 2 ^ 256 : Nat))).succ
                obtain ⟨heC, hmaC⟩ := mapM_args_3_ds (fr := fr3) haC
                  (by rw [show fr3.env[1]? = fr2.env[1]? from succ_setVal_env_ne hnS1.symm,
                          show fr2.env[1]? = fr1.env[1]? from succ_setVal_env_ne hnP1.symm,
                          show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hnB1.symm]
                      simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                  (by exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnSrcLt]))
                  (by rw [show fr3.env[3]? = fr2.env[3]? from succ_setVal_env_ne hnS3.symm,
                          show fr2.env[3]? = fr1.env[3]? from succ_setVal_env_ne hnP3.symm,
                          show fr1.env[3]? = fr0.env[3]? from succ_setVal_env_ne hnB3.symm]
                      simp [fr0, Frame.setVal, frame0, show 3 < b.values.size by omega]; rfl)
                subst heC
                have htp0U : (P.types[unwrapViewTy P tp0]?).isSome = true := by
                  unfold isPtrTy at htp0P; cases h1 : P.types[unwrapViewTy P tp0]? with | none => simp [h1] at htp0P | some _ => rfl
                have htp1U : (P.types[unwrapViewTy P tp1]?).isSome = true := by
                  unfold isIntTy at htp1I; cases h1 : P.types[unwrapViewTy P tp1]? with | none => simp [h1] at htp1I | some _ => rfl
                have htp2U : (P.types[unwrapViewTy P tp2]?).isSome = true := by
                  unfold isIntTy at htp2I; cases h1 : P.types[unwrapViewTy P tp2]? with | none => simp [h1] at htp2I | some _ => rfl
                have hbpMod : ((((base + pos) % 2 ^ 256 : Nat) : Int) % (wordMod : Int)).toNat = (base + pos) % 2 ^ 256 := by
                  unfold wordMod; omega
                have hcpMod : ((copyLen : Int) % (wordMod : Int)).toNat = copyLen := by unfold wordMod; omega
                have hwa : WordArgs P #[tp0, tp1, tp2] #[.ptr e.addr, .int ((base + pos) % 2 ^ 256 : Nat), .int copyLen]
                    [e.addr, (base + pos) % 2 ^ 256, copyLen] :=
                  ⟨rfl,
                   fun p hp => by
                     simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                     rcases hp with rfl | rfl | rfl
                     · simp [wordParam, htp0S, htp0U]
                     · simp [wordParam, htp1S, htp1U]
                     · simp [wordParam, htp2S, htp2U],
                   by simp only [List.mapM_cons, List.mapM_nil, wordVal?, Option.pure_def,
                        Option.bind_eq_bind, Option.bind_some, hbpMod, hcpMod]⟩
                have hrunC := exec_callDataCopy (P := P) (regionLen := regionLen) (creations := creations)
                  (ps := #[tp0, tp1, tp2]) (res := res) (tyArgs := tyArgs)
                  (args := #[.ptr e.addr, .int ((base + pos) % 2 ^ 256 : Nat), .int copyLen]) (I := I) (s := s) (w := w) hwa
                have hscC := hwa.scalar (host := specHost regionLen creations)
                have heAddrU : (UInt256.ofNat e.addr).toNat = e.addr :=
                  UInt256.toNat_ofNat_of_lt (by
                    have h1 := (hrel.heap.inMem e he).2; have h2 : w.memory.size < 2 ^ 256 := hrel.heap.memLt
                    change e.addr < 2 ^ 256; omega)
                have hrunC' : BuiltinRuns P regionLen creations .CallDataCopy #[tp0, tp1, tp2] res tyArgs
                    #[.ptr e.addr, .int ((base + pos) % 2 ^ 256 : Nat), .int copyLen] I s w
                    (.ok (unitValue, { w with memory := bs.write 0 w.memory e.addr copyLen })) := by
                  have hmem : memPut w e.addr bs = { w with memory := bs.write 0 w.memory e.addr copyLen } := by
                    simp only [memPut, hbsSz, heAddrU]
                  rw [← hmem]; exact hrunC
                have hnst3 := step_call_builtin_define (P := P) (host := specHost regionLen creations) (I := I)
                  (fr := fr3) (blk := nb0) (rest := rest) (s := s) (w := w)
                  ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 3 _ rfl, rfl⟩
                  hmaC hfn hfk ⟨by decide, by decide, by decide, by decide, by decide⟩ hscC
                  hrunC'
                  (by simp [fr3, fr2, fr1, h0sz, hnULt])
                let fr4 := (fr3.setVal nU unitValue).succ
                have hret : AtReturn fr4 unitValue :=
                  atReturn_none_ds hnf (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                    (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl
                    (by simp [fr4, fr3, fr2, fr1, fr0, frame0]) (by simp [fr4, fr3, fr2, fr1, fr0, frame0])
                exact ⟨fr0, s, w, fr4, hent, hnst0.trans ((Steps.single hnst1).trans ((Steps.single hnst2).trans (.single hnst3))), hret⟩
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `core::abi::copy_padded_payload<CallData>`. -/
def copyPaddedPayloadOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 5 [0] && b.blocks.size == 1 &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, t0), (p1, .int 256), (p2, .int 256), (p3, .int 256), (p4, .int 256)], some b0, some nb0 =>
      isSingleI256Struct U t0 && [p0, p1, p2, p3, p4].Nodup && b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(vSub, .int 256), (vOvf, .int 1)], .base (.ovf .usubo (.var p4a) (.imm 256 32))⟩],
            .base (.br (.var vOvf') _ bid3) =>
            p4a == p4 && vSub != p0 && vSub != p1 && vSub != p2 && vSub != p3 &&
            vOvf != p0 && vOvf != p1 && vOvf != p2 && vOvf != p3 && vOvf != vSub && vOvf' == vOvf &&
            match f.block? bid3 with
            | some b3 =>
              b3.phis.isEmpty &&
              match b3.body, b3.term, nb0.statements.toList, nb0.terminator with
              | [⟨[(vOff, .int 256)], .base (.call gOffU [.var p2a, .var vSub'])⟩,
                 ⟨[], .base (.call gStU [.var vOff', .imm 256 0])⟩,
                 ⟨[], .base (.call gCpyU [.var p0a, .var p2b, .var p1a, .var p3a])⟩],
                .base (.ret []),
                [⟨_, .define n4 (.forward f4)⟩,
                 ⟨_, .define n32 (.const c32)⟩,
                 ⟨_, .define nSub (.binary (.sub .checked) lSub rSub)⟩,
                 ⟨_, .define nOff (.call _ gOffN aOff eOff)⟩,
                 ⟨_, .define n0 (.const c0)⟩,
                 ⟨_, .define nSt (.call _ gStN aSt eSt)⟩,
                 ⟨_, .define nCpy (.call _ gCpyN aCpy eCpy)⟩],
                .return none =>
                p2a == p2 && vSub' == vSub && vOff != p0 && vOff != p1 && vOff != p2 && vOff != p3 &&
                vOff' == vOff && p0a == p0 && p2b == p2 && p1a == p1 && p3a == p3 &&
                n4 < b.values.size && n32 < b.values.size && nSub < b.values.size && nOff < b.values.size &&
                n0 < b.values.size && nSt < b.values.size && nCpy < b.values.size &&
                n4 != 0 && n4 != 1 && n4 != 2 && n4 != 3 &&
                n32 != 0 && n32 != 1 && n32 != 2 && n32 != 3 && n32 != n4 &&
                nSub != 0 && nSub != 1 && nSub != 2 && nSub != 3 &&
                nOff != 0 && nOff != 1 && nOff != 2 && nOff != 3 &&
                n0 != 0 && n0 != 1 && n0 != 2 && n0 != 3 && n0 != nOff &&
                nSt != 0 && nSt != 1 && nSt != 2 && nSt != 3 &&
                f4.value == 4 && sconstIntIs P c32 32 &&
                lSub.value == n4 && rSub.value == n32 && isU256Val P b n4 &&
                ptrOffsetOk P U gOffU gOffN && callArgsIs aOff eOff [2, nSub] &&
                sconstIntIs P c0 0 && abiStoreWordOk P U gStU gStN && callArgsIs aSt eSt [nOff, n0] &&
                copyToMemoryUncheckedOk P U gCpyU gCpyN && callArgsIs aCpy eCpy [0, 2, 1, 3]
              | _, _, _, _ => false
            | none => false
          | _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

theorem copyPaddedPayload_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {G : W} {s : InterpState} {w : World}
    {st : Fe.Sonatina.H.State} {o : FOut} {c : Nat} {path : List CellStep} {x : Value}
    {e : HeapEntry} {base pos copyLen enc : Nat} {rest : List Frame}
    (hok : copyPaddedPayloadOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap) (heLen : e.len = enc)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.int base]))
    (hbase : base < 2 ^ 256) (hpos : pos < 2 ^ 256)
    (h32 : 32 ≤ enc) (hencLt : enc < 2 ^ 256)
    (hcopyPos : 0 < copyLen) (hcopyLe : copyLen ≤ enc) (hcover : enc - 32 ≤ copyLen)
    (hrun : ExecFunc S I gU [.agg [.int 256 base], .int 256 pos, .ptr e.block 0, .int 256 copyLen, .int 256 enc] st o) :
    ∃ G' w' st',
      o = .ret [] st' ∧ G ≤ G' ∧ G'.objs = G.objs ∧ G'.spent = G.spent ∧ StRel G' s w' st' ∧
      (∀ j < enc, Written G' e.block j) ∧
      ReturnsTo P (specHost regionLen creations) I gN
        #[.ref (.cell c path), .int pos, .ptr e.addr, .int copyLen, .int enc] #[] rest s w unitValue s w' := by
  unfold copyPaddedPayloadOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 t0 p1 p2 p3 p4 b0 nb0
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Array.isEmpty_iff, and_assoc] at hrest
      obtain ⟨_, hnd, hb0p, hb0b, _, hrest⟩ := hrest
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            rename_i vSub vOvf p4a vOvf' _ bid3 h1b h1t
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb1s
            obtain ⟨rfl, hvS0, hvS1, hvS2, hvS3, hvO0, hvO1, hvO2, hvO3, hvOS, rfl, hrest3⟩ := hb1s
            cases hb3 : f.block? bid3 with
            | none => rw [hb3] at hrest3; cases hrest3
            | some b3 =>
              rw [hb3] at hrest3; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest3
              obtain ⟨hb3p, hb3s⟩ := hrest3
              split at hb3s; swap; · cases hb3s
              next vOff gOffU p2a vSub' gStU vOff' gCpyU p0a p2b p1a p3a
                  s0 n4 f4 s1 n32 c32 s2 nSub lSub rSub s3 nOff sp3 gOffN aOff eOff s4 n0 c0
                  s5 nSt sp5 gStN aSt eSt s6 nCpy sp6 gCpyN aCpy eCpy h3b h3t hns0 hnt0 =>
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hb3s
              obtain ⟨rfl, rfl, hvOff0, hvOff1, hvOff2, hvOff3, rfl, rfl, rfl, rfl, rfl, hn4Lt, hn32Lt, hnSubLt, hnOffLt, hn0Lt, hnStLt, hnCpyLt, hn40, hn41, hn42, hn43, hn320, hn321, hn322, hn323, hn324, hnSub0, hnSub1, hnSub2, hnSub3, hnOff0, hnOff1, hnOff2, hnOff3, hn00, hn01, hn02, hn03, hn0Off, hnSt0, hnSt1, hnSt2, hnSt3, hf4, hc32, hlSub, hrSub, hty4, hoffOk, haOff, hc0, hstOk, haSt, hcpyOk, haCpy⟩ := hb3s
              have haddrLt : e.addr < 2 ^ 256 := by have h1 := (hrel.heap.inMem e he).2; have h2 : w.memory.size < 2 ^ 256 := hrel.heap.memLt; omega
              have haddrOffLt : e.addr + (enc - 32) < 2 ^ 256 := by have h1 := (hrel.heap.inMem e he).2; have h2 : w.memory.size < 2 ^ 256 := hrel.heap.memLt; omega
              -- U: b0 -> b1 (usubo enc 32) -> b3 (ptr_offset, store_word 0, copy_to_memory_unchecked) -> ret
              obtain ⟨env0, hp0, hp1U, hp2U, hp3U, hp4U, hblks0⟩ := execFunc_enter_5 hf hp hnd hb0 hrun
              obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
              rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
              have hblks1 := hblocks_jump_next_ds ht0 hres0
              obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
              rw [h1b] at hbm1
              obtain ⟨env1, hbv1, hbm1_1⟩ := hbody_step_ok_ds hbm1
                (stepInst_usubo_u256_ok (a := enc) (b := 32) (by simp [evalOp, hp4U]) (by simp [evalOp]) hencLt (by omega))
              have he1 := bindVals_two_eq hbv1; subst he1
              have h1eq := hbody_nil_eq hbm1_1; subst h1eq
              have hblks3 := hblocks_br_next_ds (cond := false) h1t (by simp [evalOp]) hres1
              simp only [Bool.false_eq_true, ↓reduceIte] at hblks3
              obtain ⟨bo3, hbm3, hres3⟩ := hblocks_step_body hb3 hb3p hblks3
              rw [h3b] at hbm3
              -- N entry
              have hnf := simpleBody_noFlags hsb
              have hent0 := simpleBody_entry hsb
              have hvalLe := simpleBody_valLe hsb
              have hent := enterSimpleBody (host := specHost regionLen creations) (I := I)
                (args := #[.ref (.cell c path), .int pos, .ptr e.addr, .int copyLen, .int enc]) (s := s) (w := w) hb hsb rfl
                (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
              let fr0 := (((((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c path))).setVal 1 (.int pos)).setVal 2 (.ptr e.addr)).setVal 3 (.int copyLen)).setVal 4 (.int enc)
              have hfr0Eq : (List.range 5).foldl (fun fr i => fr.setVal i ((#[.ref (.cell c path), .int pos, .ptr e.addr, .int copyLen, .int enc] : Array Value)[i]?.getD default)) (frame0 gN b #[] s.cells.size) = fr0 := by
                simp [fr0, List.range_succ, List.range_zero]
              rw [hfr0Eq] at hent
              have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
              have hSt0 : ∀ (k : Nat) st_k, (([⟨s0, .define n4 (.forward f4)⟩, ⟨s1, .define n32 (.const c32)⟩,
                  ⟨s2, .define nSub (.binary (.sub .checked) lSub rSub)⟩, ⟨s3, .define nOff (.call sp3 gOffN aOff eOff)⟩,
                  ⟨s4, .define n0 (.const c0)⟩, ⟨s5, .define nSt (.call sp5 gStN aSt eSt)⟩,
                  ⟨s6, .define nCpy (.call sp6 gCpyN aCpy eCpy)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb0.statements[k]? = some st_k := by
                intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
              have hblk0 : b.blocks[b.entry]? = some nb0 := by rw [hent0]; exact hn0
              have hnst0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr0) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, hblk0, hSt0 0 _ rfl, rfl⟩
                (by rw [hf4]; simp [fr0, Frame.setVal, frame0, show 4 < b.values.size by omega]; rfl) (by rw [h0sz]; exact hn4Lt)
              let fr1 := (fr0.setVal n4 (.int enc)).succ
              have hnst1 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr1) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, hblk0, hSt0 1 _ rfl, rfl⟩
                (evalExpr_sconstInt (by decide) hc32) (by simp [fr1, h0sz, hn32Lt])
              let fr2 := (fr1.setVal n32 (.int 32)).succ
              have hvi4 : isIntTy P (b.values[n4]!.ty) 256 false = true := by
                obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec hty4
                have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                have hEq : b.values[n4]! = vi := by rw [getElem!_pos b.values n4 hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                rw [hEq]; simp [isIntTy, hty, hti]
              have hnst2 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr2) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, hblk0, hSt0 2 _ rfl, rfl⟩
                (by rw [hlSub, show fr2.env[n4]? = fr1.env[n4]? from succ_setVal_env_ne hn324.symm]; exact succ_setVal_env_self (by rw [h0sz]; exact hn4Lt))
                (by rw [hrSub]; exact succ_setVal_env_self (by simp [fr1, h0sz, hn32Lt]))
                (by rw [hlSub]; exact hty4)
                (by rw [hlSub]; exact binaryValue_u256_subChecked hvi4 hencLt h32)
                (by simp [fr2, fr1, h0sz, hnSubLt])
              let fr3 := (fr2.setVal nSub (.int ((enc - 32 : Nat) : Int))).succ
              -- Call 1: ptr_offset(ptr, enc - 32)
              obtain ⟨oOff, hcoff, hcontOff⟩ := hbody_call_out_ds (vs := [.ptr e.block 0, .int 256 (enc - 32)]) hbm3 (by
                simp only [List.mapM_cons, List.mapM_nil, evalOp, Option.pure_def]
                rw [insert_ne hvO2, insert_ne hvS2, hp2U, insert_ne hvOS, Std.TreeMap.getElem?_insert_self]
                rfl)
              obtain ⟨heOff, hmaOff⟩ := mapM_args_2_ds (fr := fr3) haOff
                (by rw [show fr3.env[2]? = fr2.env[2]? from succ_setVal_env_ne hnSub2.symm,
                        show fr2.env[2]? = fr1.env[2]? from succ_setVal_env_ne hn322.symm,
                        show fr1.env[2]? = fr0.env[2]? from succ_setVal_env_ne hn42.symm]
                    simp [fr0, Frame.setVal, frame0, show 2 < b.values.size by omega]; rfl)
                (by exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnSubLt]))
              subst heOff
              have hoffBody : (nBodyOf P gOffN).isSome = true := by
                unfold ptrOffsetOk at hoffOk
                cases hbo : bodyOf P gOffN with
                | none => simp [hbo] at hoffOk
                | some _ => exact bodyOf_nBodyOf_isSome hbo
              obtain ⟨hcoffU, hcoffN⟩ := ptrOffset_sound (regionLen := regionLen) (creations := creations)
                (rest := { fr3 with work := [], pending := some ⟨.define nOff, #[]⟩ } :: rest)
                (s := s) (w := w) hoffOk (by omega) haddrLt hcoff
              have hmod1 : (0 + (enc - 32)) % 2 ^ 256 = enc - 32 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
              have hmod2 : (e.addr + (enc - 32)) % 2 ^ 256 = e.addr + (enc - 32) := Nat.mod_eq_of_lt haddrOffLt
              rw [hmod1] at hcoffU; rw [hmod2] at hcoffN
              subst hcoffU
              obtain ⟨env2, hbv2, hbm3_1⟩ := hcontOff
              have he2 := bindVals_one_eq hbv2; subst he2
              have hnst3 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                ⟨hnf, hblk0, hSt0 3 _ rfl, rfl⟩
                hmaOff hoffBody (by simp only [fr3, fr2, fr1, Frame.succ, Frame.setVal, Array.size_setIfInBounds, h0sz]; exact hnOffLt) rfl hcoffN
              let fr4 := (fr3.setVal nOff (.ptr (e.addr + (enc - 32)))).succ
              have hnst4 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr4) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, hblk0, hSt0 4 _ rfl, rfl⟩
                (evalExpr_sconstInt (by decide) hc0) (by simp [fr4, fr3, fr2, fr1, h0sz, hn0Lt])
              let fr5 := (fr4.setVal n0 (.int 0)).succ
              -- Call 2: abi_store_word(ptr + (enc - 32), 0)
              obtain ⟨oSt, hcst, hcontSt⟩ := hbody_call_out_ds (vs := [.ptr e.block (enc - 32), .int 256 0]) hbm3_1 (by simp [evalOp])
              obtain ⟨heSt, hmaSt⟩ := mapM_args_2_ds (fr := fr5) haSt
                (by simp only [fr5, succ_setVal_env_ne hn0Off.symm]; exact succ_setVal_env_self (by simp [fr3, fr2, fr1, h0sz, hnOffLt]))
                (by exact succ_setVal_env_self (by simp [fr4, fr3, fr2, fr1, h0sz, hn0Lt]))
              subst heSt
              have hstBody : (nBodyOf P gStN).isSome = true := by
                unfold abiStoreWordOk at hstOk
                cases hbs : bodyOf P gStN with
                | none => simp [hbs] at hstOk
                | some _ => exact bodyOf_nBodyOf_isSome hbs
              have hswRes := abiStoreWord_sound (regionLen := regionLen) (creations := creations) (I := I)
                (e := e) (b := e.block) (off := enc - 32) (val := 0)
                (rest := { fr5 with work := [], pending := some ⟨.define nSt, #[]⟩ } :: rest)
                hstOk hrel he rfl (by omega) (Nat.pow_pos (a := 2) (n := 256) Nat.zero_lt_two) hcst
              have hcstU := hswRes.1
              have hGle1 := hswRes.2.1
              have hrel1 := hswRes.2.2.1
              have hwr1 := hswRes.2.2.2.1
              have hcstN := hswRes.2.2.2.2
              subst hcstU
              obtain ⟨env3, hbv3, hbm3_2⟩ := hcontSt
              have he3 := bindVals_nil_eq hbv3; subst he3
              have hnst5 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                ⟨hnf, by change b.blocks[b.entry]? = some nb0; rw [hent0]; exact hn0, hSt0 5 _ rfl, rfl⟩
                hmaSt hstBody (by simp only [fr5, fr4, fr3, fr2, fr1, Frame.succ, Frame.setVal, Array.size_setIfInBounds, h0sz]; exact hnStLt) rfl hcstN
              let fr6 := (fr5.setVal nSt unitValue).succ
              -- Call 3: copy_to_memory_unchecked(input, ptr, pos, copyLen)
              obtain ⟨oCpy, hccpy, hcontCpy⟩ := hbody_call_out_ds
                (vs := [.agg [.int 256 base], .ptr e.block 0, .int 256 pos, .int 256 copyLen]) hbm3_2 (by
                simp [evalOp, insert_ne hvOff0, insert_ne hvO0, insert_ne hvS0, hp0,
                  insert_ne hvOff2, insert_ne hvO2, insert_ne hvS2, hp2U,
                  insert_ne hvOff1, insert_ne hvO1, insert_ne hvS1, hp1U,
                  insert_ne hvOff3, insert_ne hvO3, insert_ne hvS3, hp3U])
              obtain ⟨heCpy, hmaCpy⟩ := mapM_args_4_ds (fr := fr6) haCpy
                (by rw [show fr6.env[0]? = fr5.env[0]? from succ_setVal_env_ne hnSt0.symm,
                        show fr5.env[0]? = fr4.env[0]? from succ_setVal_env_ne hn00.symm,
                        show fr4.env[0]? = fr3.env[0]? from succ_setVal_env_ne hnOff0.symm,
                        show fr3.env[0]? = fr2.env[0]? from succ_setVal_env_ne hnSub0.symm,
                        show fr2.env[0]? = fr1.env[0]? from succ_setVal_env_ne hn320.symm,
                        show fr1.env[0]? = fr0.env[0]? from succ_setVal_env_ne hn40.symm]
                    simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                (by rw [show fr6.env[2]? = fr5.env[2]? from succ_setVal_env_ne hnSt2.symm,
                        show fr5.env[2]? = fr4.env[2]? from succ_setVal_env_ne hn02.symm,
                        show fr4.env[2]? = fr3.env[2]? from succ_setVal_env_ne hnOff2.symm,
                        show fr3.env[2]? = fr2.env[2]? from succ_setVal_env_ne hnSub2.symm,
                        show fr2.env[2]? = fr1.env[2]? from succ_setVal_env_ne hn322.symm,
                        show fr1.env[2]? = fr0.env[2]? from succ_setVal_env_ne hn42.symm]
                    simp [fr0, Frame.setVal, frame0, show 2 < b.values.size by omega]; rfl)
                (by rw [show fr6.env[1]? = fr5.env[1]? from succ_setVal_env_ne hnSt1.symm,
                        show fr5.env[1]? = fr4.env[1]? from succ_setVal_env_ne hn01.symm,
                        show fr4.env[1]? = fr3.env[1]? from succ_setVal_env_ne hnOff1.symm,
                        show fr3.env[1]? = fr2.env[1]? from succ_setVal_env_ne hnSub1.symm,
                        show fr2.env[1]? = fr1.env[1]? from succ_setVal_env_ne hn321.symm,
                        show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hn41.symm]
                    simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                (by rw [show fr6.env[3]? = fr5.env[3]? from succ_setVal_env_ne hnSt3.symm,
                        show fr5.env[3]? = fr4.env[3]? from succ_setVal_env_ne hn03.symm,
                        show fr4.env[3]? = fr3.env[3]? from succ_setVal_env_ne hnOff3.symm,
                        show fr3.env[3]? = fr2.env[3]? from succ_setVal_env_ne hnSub3.symm,
                        show fr2.env[3]? = fr1.env[3]? from succ_setVal_env_ne hn323.symm,
                        show fr1.env[3]? = fr0.env[3]? from succ_setVal_env_ne hn43.symm]
                    simp [fr0, Frame.setVal, frame0, show 3 < b.values.size by omega]; rfl)
              subst heCpy
              have hcpyBody : (nBodyOf P gCpyN).isSome = true := by
                unfold copyToMemoryUncheckedOk at hcpyOk
                cases hbc : bodyOf P gCpyN with | none => cases hfu : S.module.func? gCpyU <;> simp [hbc, hfu] at hcpyOk | some _ => exact bodyOf_nBodyOf_isSome hbc
              obtain ⟨hccpyU, hGle2, hrel2, hwr2, hccpyN⟩ := copyToMemoryUnchecked_sound (regionLen := regionLen) (creations := creations)
                (rest := { fr6 with work := [], pending := some ⟨.define nCpy, #[]⟩ } :: rest)
                hcpyOk hrel1 he hc hget hbase hpos hcopyPos (by omega) (by omega) hccpy
              subst hccpyU
              obtain ⟨env4, hbv4, hbm3_3⟩ := hcontCpy
              have he4 := bindVals_nil_eq hbv4; subst he4
              have h3eq := hbody_nil_eq hbm3_3; subst h3eq
              have hnst6 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                ⟨hnf, by change b.blocks[b.entry]? = some nb0; rw [hent0]; exact hn0, hSt0 6 _ rfl, rfl⟩
                hmaCpy hcpyBody (by simp only [fr6, fr5, fr4, fr3, fr2, fr1, Frame.succ, Frame.setVal, Array.size_setIfInBounds, h0sz]; exact hnCpyLt) rfl hccpyN
              let fr7 := (fr6.setVal nCpy unitValue).succ
              have hret : AtReturn fr7 unitValue :=
                atReturn_none_ds hnf (by change b.blocks[b.entry]? = some nb0; rw [hent0]; exact hn0)
                  (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl rfl rfl
              refine ⟨_, _, _, hblocks_ret_vals_ds h3t rfl hres3, W.le_trans hGle1 hGle2, rfl, rfl, hrel2, ?_,
                ⟨fr0, s, w, fr7, hent,
                  ((Steps.single hnst0).trans ((Steps.single hnst1).trans ((Steps.single hnst2).trans
                    (hnst3.trans ((Steps.single hnst4).trans (hnst5.trans hnst6)))))), hret⟩⟩
              intro j hj
              by_cases hjc : j < copyLen
              · exact hwr2 j hjc
              · have hge : enc - 32 ≤ j := Nat.le_trans hcover (Nat.le_of_not_lt hjc)
                have hlt : j < enc - 32 + 32 := by rw [Nat.sub_add_cancel h32]; exact hj
                exact Written.mono hGle2 (hwr1 j hge hlt)
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `core::abi::copy_dynamic_bytes<CallData>`. -/
def copyDynamicBytesOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 5 [0] && b.blocks.size == 1 &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, t0), (p1, .int 256), (p2, .int 256), (p3, .int 256), (p4, .int 256)], some b0, some nb0 =>
      isSingleI256Struct U t0 && [p0, p1, p2, p3, p4].Nodup && b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(vAdd, .int 256), (vOvf, .int 1)], .base (.ovf .uaddo (.imm 256 32) (.var p3a))⟩],
            .base (.br (.var vOvf') _ bid3) =>
            p3a == p3 && vAdd != p0 && vAdd != p1 && vAdd != p2 && vAdd != p4 &&
            vOvf != p0 && vOvf != p1 && vOvf != p2 && vOvf != p4 && vOvf != vAdd && vOvf' == vOvf &&
            match f.block? bid3 with
            | some b3 =>
              b3.phis.isEmpty &&
              match b3.body, b3.term, nb0.statements.toList, nb0.terminator with
              | [⟨[], .base (.call gPadU [.var p0a, .var p1a, .var p2a, .var vAdd', .var p4a])⟩],
                .base (.ret []),
                [⟨_, .define n32 (.const c32)⟩,
                 ⟨_, .define n3 (.forward f3)⟩,
                 ⟨_, .define nAdd (.binary (.add .checked) lA rA)⟩,
                 ⟨_, .define nPad (.call _ gPadN aPad ePad)⟩],
                .return none =>
                p0a == p0 && p1a == p1 && p2a == p2 && vAdd' == vAdd && p4a == p4 &&
                n32 < b.values.size && n3 < b.values.size && nAdd < b.values.size && nPad < b.values.size &&
                n32 != 0 && n32 != 1 && n32 != 2 && n32 != 3 && n32 != 4 &&
                n3 != 0 && n3 != 1 && n3 != 2 && n3 != 4 && n3 != n32 &&
                nAdd != 0 && nAdd != 1 && nAdd != 2 && nAdd != 4 &&
                sconstIntIs P c32 32 && f3.value == 3 && lA.value == n32 && rA.value == n3 && isU256Val P b n32 &&
                copyPaddedPayloadOk P U gPadU gPadN && callArgsIs aPad ePad [0, 1, 2, nAdd, 4]
              | _, _, _, _ => false
            | none => false
          | _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

theorem copyDynamicBytes_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {G : W} {s : InterpState} {w : World}
    {st : Fe.Sonatina.H.State} {o : FOut} {c : Nat} {path : List CellStep} {x : Value}
    {e : HeapEntry} {base pos len : Nat} {rest : List Frame}
    (hok : copyDynamicBytesOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hlenMax : len ≤ maxDynLen)
    (heLen : e.len = 32 + ((len + 31) / 32) * 32)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.int base]))
    (hbase : base < 2 ^ 256) (hpos : pos < 2 ^ 256)
    (hrun : ExecFunc S I gU [.agg [.int 256 base], .int 256 pos, .ptr e.block 0, .int 256 len,
      .int 256 (32 + ((len + 31) / 32) * 32)] st o) :
    let enc := 32 + ((len + 31) / 32) * 32
    ∃ G' w' st',
      o = .ret [] st' ∧ G ≤ G' ∧ G'.objs = G.objs ∧ G'.spent = G.spent ∧ StRel G' s w' st' ∧
      (∀ j < enc, Written G' e.block j) ∧
      ReturnsTo P (specHost regionLen creations) I gN
        #[.ref (.cell c path), .int pos, .ptr e.addr, .int len, .int enc] #[] rest s w unitValue s w' := by
  let enc := 32 + ((len + 31) / 32) * 32
  have h32lenLt : 32 + len < 2 ^ 256 := by unfold maxDynLen at hlenMax; omega
  have hencLt : enc < 2 ^ 256 := by unfold maxDynLen at hlenMax; omega
  unfold copyDynamicBytesOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 t0 p1 p2 p3 p4 b0 nb0
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Array.isEmpty_iff, and_assoc] at hrest
      obtain ⟨_, hnd, hb0p, hb0b, _, hrest⟩ := hrest
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            rename_i vAdd vOvf p3a vOvf' _ bid3 h1b h1t
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb1s
            obtain ⟨rfl, hvA0, hvA1, hvA2, hvA4, hvO0, hvO1, hvO2, hvO4, hvOA, rfl, hrest3⟩ := hb1s
            cases hb3 : f.block? bid3 with
            | none => rw [hb3] at hrest3; cases hrest3
            | some b3 =>
              rw [hb3] at hrest3; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest3
              obtain ⟨hb3p, hb3s⟩ := hrest3
              split at hb3s; swap; · cases hb3s
              rename_i gPadU p0a p1a p2a vAdd' p4a s0 n32 c32 s1 n3 f3 s2 nAdd lA rA s3 nPad sp3 gPadN aPad ePad h3b h3t hns0 hnt0
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hb3s
              obtain ⟨rfl, rfl, rfl, rfl, rfl, hn32Lt, hn3Lt, hnAddLt, hnPadLt, hn320, hn321, hn322, hn323, hn324, hn30, hn31, hn32', hn34, hn332, hnA0, hnA1, hnA2, hnA4, hc32, hf3, hlA, hrA, hty32, hpadOk, haPad⟩ := hb3s
              obtain ⟨env0, hp0, hp1U, hp2U, hp3U, hp4U, hblks0⟩ := execFunc_enter_5 hf hp hnd hb0 hrun
              obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
              rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
              have hblks1 := hblocks_jump_next_ds ht0 hres0
              obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
              rw [h1b] at hbm1
              obtain ⟨env1, hbv1, hbm1_1⟩ := hbody_step_ok_ds hbm1
                (stepInst_uaddo_u256_ok (by simp [evalOp]) (by simp [evalOp, hp3U]) h32lenLt)
              have he1 := bindVals_two_eq hbv1; subst he1
              have h1eq := hbody_nil_eq hbm1_1; subst h1eq
              have hblks3 := hblocks_br_next_ds (cond := false) h1t (by simp [evalOp]) hres1
              simp only [Bool.false_eq_true, ↓reduceIte] at hblks3
              obtain ⟨bo3, hbm3, hres3⟩ := hblocks_step_body hb3 hb3p hblks3
              rw [h3b] at hbm3
              have hvAddE : ((env0.insert vAdd' (.int 256 (32 + len))).insert vOvf' (.int 1 0))[vAdd']? = some (.int 256 (32 + len)) := by
                rw [insert_ne hvOA, Std.TreeMap.getElem?_insert_self]
              obtain ⟨oP, hcp, hcontP⟩ := hbody_call_out_ds
                (vs := [.agg [.int 256 base], .int 256 pos, .ptr e.block 0, .int 256 (32 + len), .int 256 enc]) hbm3 (by
                simp only [List.mapM_cons, List.mapM_nil, evalOp, Option.pure_def]
                rw [insert_ne hvO0, insert_ne hvA0, hp0, insert_ne hvO1, insert_ne hvA1, hp1U,
                  insert_ne hvO2, insert_ne hvA2, hp2U, hvAddE, insert_ne hvO4, insert_ne hvA4, hp4U]
                rfl)
              -- N execution
              have hnf := simpleBody_noFlags hsb
              have hent0 := simpleBody_entry hsb
              have hvalLe := simpleBody_valLe hsb
              have hent := enterSimpleBody (host := specHost regionLen creations) (I := I)
                (args := #[.ref (.cell c path), .int pos, .ptr e.addr, .int len, .int enc]) (s := s) (w := w) hb hsb rfl
                (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
              let fr0 := (((((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c path))).setVal 1 (.int pos)).setVal 2 (.ptr e.addr)).setVal 3 (.int len)).setVal 4 (.int enc)
              have hfr0Eq : (List.range 5).foldl (fun fr i => fr.setVal i ((#[.ref (.cell c path), .int pos, .ptr e.addr, .int len, .int enc] : Array Value)[i]?.getD default)) (frame0 gN b #[] s.cells.size) = fr0 := by
                simp [fr0, List.range_succ, List.range_zero]
              rw [hfr0Eq] at hent
              have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
              have hSt0 : ∀ (k : Nat) st_k, (([⟨s0, .define n32 (.const c32)⟩, ⟨s1, .define n3 (.forward f3)⟩,
                  ⟨s2, .define nAdd (.binary (.add .checked) lA rA)⟩, ⟨s3, .define nPad (.call sp3 gPadN aPad ePad)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb0.statements[k]? = some st_k := by
                intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
              have hnst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr0) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
                (evalExpr_sconstInt (by decide) hc32) (by rw [h0sz]; exact hn32Lt)
              let fr1 := (fr0.setVal n32 (.int 32)).succ
              have hnst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr1) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
                (by rw [hf3, show fr1.env[3]? = fr0.env[3]? from succ_setVal_env_ne hn323.symm]; simp [fr0, Frame.setVal, frame0, show 3 < b.values.size by omega]; rfl)
                (by simp [fr1, h0sz, hn3Lt])
              let fr2 := (fr1.setVal n3 (.int len)).succ
              have hvi32 : isIntTy P (b.values[n32]!.ty) 256 false = true := by
                obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec hty32
                have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                have hEq : b.values[n32]! = vi := by rw [getElem!_pos b.values n32 hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                rw [hEq]; simp [isIntTy, hty, hti]
              have hnst2 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr2) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                (by rw [hlA, show fr2.env[n32]? = fr1.env[n32]? from succ_setVal_env_ne hn332.symm]; exact succ_setVal_env_self (by rw [h0sz]; exact hn32Lt))
                (by rw [hrA]; exact succ_setVal_env_self (by simp [fr1, h0sz, hn3Lt]))
                (by rw [hlA]; exact hty32)
                (by rw [hlA]; exact binaryValue_u256_addChecked hvi32 h32lenLt)
                (by simp [fr2, fr1, h0sz, hnAddLt])
              let fr3 := (fr2.setVal nAdd (.int (32 + len))).succ
              obtain ⟨hePad, hmaPad⟩ := mapM_args_5_ds (fr := fr3) haPad
                (by rw [show fr3.env[0]? = fr2.env[0]? from succ_setVal_env_ne hnA0.symm,
                        show fr2.env[0]? = fr1.env[0]? from succ_setVal_env_ne hn30.symm,
                        show fr1.env[0]? = fr0.env[0]? from succ_setVal_env_ne hn320.symm]
                    simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                (by rw [show fr3.env[1]? = fr2.env[1]? from succ_setVal_env_ne hnA1.symm,
                        show fr2.env[1]? = fr1.env[1]? from succ_setVal_env_ne hn31.symm,
                        show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hn321.symm]
                    simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                (by rw [show fr3.env[2]? = fr2.env[2]? from succ_setVal_env_ne hnA2.symm,
                        show fr2.env[2]? = fr1.env[2]? from succ_setVal_env_ne hn32'.symm,
                        show fr1.env[2]? = fr0.env[2]? from succ_setVal_env_ne hn322.symm]
                    simp [fr0, Frame.setVal, frame0, show 2 < b.values.size by omega]; rfl)
                (by exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnAddLt]))
                (by rw [show fr3.env[4]? = fr2.env[4]? from succ_setVal_env_ne hnA4.symm,
                        show fr2.env[4]? = fr1.env[4]? from succ_setVal_env_ne hn34.symm,
                        show fr1.env[4]? = fr0.env[4]? from succ_setVal_env_ne hn324.symm]
                    simp [fr0, Frame.setVal, frame0, show 4 < b.values.size by omega]; rfl)
              subst hePad
              have hpadBody : (nBodyOf P gPadN).isSome = true := by
                unfold copyPaddedPayloadOk at hpadOk
                cases hbp : bodyOf P gPadN with | none => cases hfu : S.module.func? gPadU <;> simp [hbp, hfu] at hpadOk | some _ => exact bodyOf_nBodyOf_isSome hbp
              obtain ⟨G', w', st', hcpU, hGle, hobjs, hsp, hrel', hwr', hcpN⟩ :=
                copyPaddedPayload_sound (regionLen := regionLen) (creations := creations)
                  (copyLen := 32 + len) (enc := enc)
                  (rest := { fr3 with work := [], pending := some ⟨.define nPad, #[]⟩ } :: rest)
                  hpadOk hrel he heLen hc hget hbase hpos (by omega) hencLt (by omega) (by omega) (by omega) hcp
              subst hcpU
              obtain ⟨env2, hbv2, hbm3_1⟩ := hcontP
              have he2 := bindVals_nil_eq hbv2; subst he2
              have h3eq := hbody_nil_eq hbm3_1; subst h3eq
              have hnst3 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 3 _ rfl, rfl⟩
                hmaPad hpadBody (by simp [fr3, fr2, fr1, h0sz, hnPadLt]) (by simp [fr3, fr2, fr1, fr0, frame0]) hcpN
              let fr4 := (fr3.setVal nPad unitValue).succ
              have hret : AtReturn fr4 unitValue :=
                atReturn_none_ds hnf (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                  (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl
                  (by simp [fr4, fr3, fr2, fr1, fr0, frame0]) (by simp [fr4, fr3, fr2, fr1, fr0, frame0])
              exact ⟨G', w', st', hblocks_ret_vals_ds h3t rfl hres3, hGle, hobjs, hsp, hrel', hwr',
                ⟨fr0, s, w, fr4, hent, ((Steps.single hnst0).trans ((Steps.single hnst1).trans ((Steps.single hnst2).trans hnst3))), hret⟩⟩
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `core::abi::copy_dynamic_payload_from_with_input_len<Sol, CallData>`. -/
def copyDynPayloadWithInputLenOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 3 [0] && b.blocks.size == 1 &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, t0), (p1, .int 256), (p2, .int 256)], some b0, some nb0 =>
      isSingleI256Struct U t0 && [p0, p1, p2].Nodup && b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term, nb0.statements.toList, nb0.terminator with
          | [⟨[(vChk, _)], .base (.call gChkU [.var p0a, .var p1a, .var p2a])⟩,
             ⟨[(vLen, .int 256)], .extractConst (.var vChk1) 0⟩,
             ⟨[(vEnc, .int 256)], .extractConst (.var vChk2) 1⟩,
             ⟨[(vUsize, .int 256)], .base (.call gW2UU [.var vEnc1])⟩,
             ⟨[(vPtr, .int 256)], .base (.call gAlU [.var vUsize1])⟩,
             ⟨[], .base (.call gCpyU [.var p0b, .var p1b, .var vPtr1, .var vLen1, .var vEnc2])⟩,
             ⟨[(vRes, tyRes)], .aggMake tyRes2 [.op (.var vPtr2), .op (.var vLen2), .op (.var vEnc3)]⟩],
            .base (.ret [.var vRes']),
            [⟨_, .define nChk0 (.call _ gChkN aChk eChk)⟩,
             ⟨_, .define nChk (.forward fChk)⟩,
             ⟨_, .define nLen0 (.projectValue pLen0 pthLen)⟩,
             ⟨_, .define nLen (.forward fLen)⟩,
             ⟨_, .define nEnc0 (.projectValue pEnc0 pthEnc)⟩,
             ⟨_, .define nEnc (.forward fEnc)⟩,
             ⟨_, .define nUsize (.call _ gW2UN aW2U eW2U)⟩,
             ⟨_, .define nPtr0 (.call _ gAlN aAl eAl)⟩,
             ⟨_, .define nPtr (.forward fPtr)⟩,
             ⟨_, .define nCpy (.call _ gCpyN aCpy eCpy)⟩,
             ⟨_, .define nRes (.aggregateMake _ fsRes)⟩],
            .return (some ro) =>
            p0a == p0 && p1a == p1 && p2a == p2 &&
            [p0, p1, p2, vChk, vLen, vEnc, vUsize, vPtr, vRes].Nodup &&
            vChk1 == vChk && vChk2 == vChk && vEnc1 == vEnc && vUsize1 == vUsize &&
            p0b == p0 && p1b == p1 && vPtr1 == vPtr && vLen1 == vLen && vEnc2 == vEnc &&
            isTripleI256Struct U tyRes && tyRes2 == tyRes &&
            vPtr2 == vPtr && vLen2 == vLen && vEnc3 == vEnc && vRes' == vRes &&
            nChk0 < b.values.size && nChk < b.values.size && nLen0 < b.values.size && nLen < b.values.size &&
            nEnc0 < b.values.size && nEnc < b.values.size && nUsize < b.values.size &&
            nPtr0 < b.values.size && nPtr < b.values.size && nCpy < b.values.size && nRes < b.values.size &&
            [0, 1, 2, nChk0, nChk, nLen0, nLen, nEnc0, nEnc, nUsize, nPtr0, nPtr, nCpy, nRes].Nodup &&
            checkedDynPayloadWithInputLenOk P U gChkU gChkN && callArgsIs aChk eChk [0, 1, 2] &&
            fChk.value == nChk0 && pLen0.value == nChk && pthLen == #[.field 0] && fLen.value == nLen0 &&
            pEnc0.value == nChk && pthEnc == #[.field 1] && fEnc.value == nEnc0 &&
            wordToUsizeOk P U gW2UU gW2UN && callArgsIs aW2U eW2U [nEnc] &&
            allocBytesUncheckedOk P U gAlU gAlN && callArgsIs aAl eAl [nUsize] && fPtr.value == nPtr0 &&
            copyDynamicBytesOk P U gCpyU gCpyN && callArgsIs aCpy eCpy [0, 1, nPtr, nLen, nEnc] &&
            (match fsRes.toList with | [fr0, fr1, fr2] => fr0.value == nPtr && fr1.value == nLen && fr2.value == nEnc | _ => false) &&
            ro.value == nRes
          | _, _, _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

theorem copyDynPayloadWithInputLen_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {G : W} {s : InterpState} {w : World}
    {st : Fe.Sonatina.H.State} {o : FOut} {c : Nat} {path : List CellStep} {x : Value}
    {base pos inputLen : Nat} {rest : List Frame}
    (hok : copyDynPayloadWithInputLenOk P S.module gU gN = true)
    (hrel : StRel G s w st)
    (hbud : st.heapReq + 2 ^ 64 < Fe.Sonatina.H.heapBudget)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.int base]))
    (hbase : base < 2 ^ 256) (hpos : pos < 2 ^ 256) (hin : inputLen < 2 ^ 256)
    (hrun : ExecFunc S I gU [.agg [.int 256 base], .int 256 pos, .int 256 inputLen] st o) :
    (∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry) (len : Nat),
      let enc := 32 + ((len + 31) / 32) * 32
      len ≤ maxDynLen ∧ enc < 2 ^ 64 ∧ e ∈ G'.heap ∧ e.len = enc ∧
      G ≤ G' ∧ G'.objs = G.objs ∧ G'.spent ≤ G.spent + 2 ^ 64 ∧ StRel G' s w' st' ∧
      (∀ j < enc, Written G' e.block j) ∧
      o = .ret [.agg [.ptr e.block 0, .int 256 len, .int 256 enc]] st' ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c path), .int pos, .int inputLen] #[] rest s w
        (.agg #[.ptr e.addr, .int len, .int enc]) s w') ∨
    (o = .halt (.ends (.error (.revert .empty))) ∧
      ExitsWith P (specHost regionLen creations) I gN #[.ref (.cell c path), .int pos, .int inputLen] #[] rest s w
        (.revert .empty)) := by
  unfold copyDynPayloadWithInputLenOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 t0 p1 p2 b0 nb0
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Array.isEmpty_iff, and_assoc] at hrest
      obtain ⟨_, hndP, hb0p, hb0b, _, hrest⟩ := hrest
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            next vChk _ gChkU p0a p1a p2a vLen vChk1 vEnc vChk2 vUsize gW2UU vEnc1 vPtr gAlU vUsize1
                gCpyU p0b p1b vPtr1 vLen1 vEnc2 vRes tyRes tyRes2 vPtr2 vLen2 vEnc3 vRes'
                s0 nChk0 sp0 gChkN aChk eChk s1 nChk fChk s2 nLen0 pLen0 pthLen s3 nLen fLen
                s4 nEnc0 pEnc0 pthEnc s5 nEnc fEnc s6 nUsize sp6 gW2UN aW2U eW2U
                s7 nPtr0 sp7 gAlN aAl eAl s8 nPtr fPtr s9 nCpy sp9 gCpyN aCpy eCpy
                s10 nRes aggTy fsRes ro h1b h1t hns0 hnt0 =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hb1s
            obtain ⟨rfl, rfl, rfl, hndU, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hTri, rfl, rfl, rfl, rfl, rfl, hnChk0Lt, hnChkLt, hnLen0Lt, hnLenLt, hnEnc0Lt, hnEncLt, hnUsizeLt, hnPtr0Lt, hnPtrLt, hnCpyLt, hnResLt, hndN, hchkOk, haChk, hfChk, hpLen0, hpthLen, hfLen, hpEnc0, hpthEnc, hfEnc, hw2uOk, haW2U, halOk, haAl, hfPtr, hcpyOk, haCpy, hfsRes, hro⟩ := hb1s
            -- Unpack pairwise distinctness from Nodup
            simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hndP hndU hndN
            obtain ⟨⟨h01, h02⟩, h12, _⟩ := hndP
            obtain ⟨env0, hp0, hp1U, hp2U, hblks0⟩ := execFunc_enter_3 hf hp h01 h02 h12 hb0 hrun
            obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
            rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
            have hblks1 := hblocks_jump_next_ds ht0 hres0
            obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
            rw [h1b] at hbm1
            obtain ⟨oC, hcc, hcontC⟩ := hbody_call_out_ds hbm1 (by simp [evalOp, hp0, hp1U, hp2U]; rfl)
            -- N entry
            have hnf := simpleBody_noFlags hsb
            have hent0 := simpleBody_entry hsb
            have hvalLe := simpleBody_valLe hsb
            have hent := enterSimpleBody3 (host := specHost regionLen creations) (I := I)
              (v0 := .ref (.cell c path)) (v1 := .int pos) (v2 := .int inputLen) (s := s) (w := w) hb hsb
              (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
            let fr0 := (((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c path))).setVal 1 (.int pos)).setVal 2 (.int inputLen)
            have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
            have hSt0 : ∀ (k : Nat) st_k, (([⟨s0, .define nChk0 (.call sp0 gChkN aChk eChk)⟩,
                ⟨s1, .define nChk (.forward fChk)⟩, ⟨s2, .define nLen0 (.projectValue pLen0 pthLen)⟩,
                ⟨s3, .define nLen (.forward fLen)⟩, ⟨s4, .define nEnc0 (.projectValue pEnc0 pthEnc)⟩,
                ⟨s5, .define nEnc (.forward fEnc)⟩, ⟨s6, .define nUsize (.call sp6 gW2UN aW2U eW2U)⟩,
                ⟨s7, .define nPtr0 (.call sp7 gAlN aAl eAl)⟩, ⟨s8, .define nPtr (.forward fPtr)⟩,
                ⟨s9, .define nCpy (.call sp9 gCpyN aCpy eCpy)⟩, ⟨s10, .define nRes (.aggregateMake aggTy fsRes)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
                nb0.statements[k]? = some st_k := by
              intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
            obtain ⟨heChk, hmaChk⟩ := mapM_args_3_ds (fr := fr0) haChk
              (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
              (by simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
              (by simp [fr0, Frame.setVal, frame0, show 2 < b.values.size by omega]; rfl)
            subst heChk
            have hchkBody : (nBodyOf P gChkN).isSome = true := by
              unfold checkedDynPayloadWithInputLenOk at hchkOk
              cases hbc : bodyOf P gChkN with | none => cases hfu : S.module.func? gChkU <;> simp [hbc, hfu] at hchkOk | some _ => exact bodyOf_nBodyOf_isSome hbc
            rcases checkedDynPayloadWithInputLen_sound (regionLen := regionLen) (creations := creations)
                (rest := { fr0 with work := [], pending := some ⟨.define nChk0, #[]⟩ } :: rest)
                hchkOk hrel.world hc hget hbase hpos hin hcc with
              ⟨len, hlenMax, hccU, hccN⟩ | ⟨hccU, hccEx⟩
            · -- Success branch
              subst hccU
              let enc := 32 + ((len + 31) / 32) * 32
              have hlenLt : len < 2 ^ 256 := by unfold maxDynLen at hlenMax; omega
              have henc64 : enc < 2 ^ 64 := by unfold maxDynLen at hlenMax; omega
              have hencLt : enc < 2 ^ 256 := by omega
              have halignEnc : Fe.Sonatina.H.align32 enc = enc := by
                unfold Fe.Sonatina.H.align32; omega
              have hbudEnc : st.heapReq + Fe.Sonatina.H.align32 enc < Fe.Sonatina.H.heapBudget := by
                rw [halignEnc]; omega
              -- U: extract 0, extract 1, word_to_usize, alloc_bytes_unchecked, copy_dynamic_bytes, agg.make, ret
              obtain ⟨env1, hbv1, hbm1_1⟩ := hcontC
              have he1 := bindVals_one_eq hbv1; subst he1
              obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1 (by simp [stepInst, evalOp]; exact ⟨rfl, rfl⟩)
              have he2 := bindVals_one_eq hbv2; subst he2
              obtain ⟨env3, hbv3, hbm1_3⟩ := hbody_step_ok_ds hbm1_2 (by
                simp only [stepInst, evalOp]
                rw [insert_ne (Ne.symm hndU.2.2.2.1.1), Std.TreeMap.getElem?_insert_self]
                rfl)
              have he3 := bindVals_one_eq hbv3; subst he3
              obtain ⟨oW2U, hcw2u, hcontW2U⟩ := hbody_call_out_ds (vs := [.int 256 enc]) hbm1_3 (by simp [evalOp]; rfl)
              -- N steps 0..6
              have hnst0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
                hmaChk hchkBody (by rw [h0sz]; exact hnChk0Lt) (by simp [fr0, frame0]) hccN
              let fr1 := (fr0.setVal nChk0 (.agg #[.int len, .int enc])).succ
              have hnst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr1) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
                (by rw [hfChk]; exact succ_setVal_env_self (by rw [h0sz]; exact hnChk0Lt))
                (by simp [fr1, h0sz, hnChkLt])
              let fr2 := (fr1.setVal nChk (.agg #[.int len, .int enc])).succ
              have hpthLen' := stepArr_field_eq hpthLen; subst hpthLen'
              have hpthEnc' := stepArr_field_eq hpthEnc; subst hpthEnc'
              have hnst2 := step_define_projectField (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr2) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                (by rw [hpLen0]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnChkLt])) rfl
                (by simp [fr2, fr1, h0sz, hnLen0Lt])
              let fr3 := (fr2.setVal nLen0 (.int len)).succ
              have hnst3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr3) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 3 _ rfl, rfl⟩
                (by rw [hfLen]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnLen0Lt]))
                (by simp [fr3, fr2, fr1, h0sz, hnLenLt])
              let fr4 := (fr3.setVal nLen (.int len)).succ
              have hnst4 := step_define_projectField (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr4) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 4 _ rfl, rfl⟩
                (by rw [hpEnc0]; simp only [fr4, succ_setVal_env_ne hndN.2.2.2.2.1.2.1, fr3, succ_setVal_env_ne hndN.2.2.2.2.1.1]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnChkLt])) rfl
                (by simp [fr4, fr3, fr2, fr1, h0sz, hnEnc0Lt])
              let fr5 := (fr4.setVal nEnc0 (.int enc)).succ
              have hnst5 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr5) (blk := nb0) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 5 _ rfl, rfl⟩
                (by rw [hfEnc]; exact succ_setVal_env_self (by simp [fr4, fr3, fr2, fr1, h0sz, hnEnc0Lt]))
                (by simp [fr5, fr4, fr3, fr2, fr1, h0sz, hnEncLt])
              let fr6 := (fr5.setVal nEnc (.int enc)).succ
              obtain ⟨heW2U, hmaW2U⟩ := mapM_args_1_ds (fr := fr6) haW2U
                (by exact succ_setVal_env_self (by simp [fr5, fr4, fr3, fr2, fr1, h0sz, hnEncLt]))
              subst heW2U
              have hw2uBody : (nBodyOf P gW2UN).isSome = true := by
                unfold wordToUsizeOk at hw2uOk; simp only [Bool.and_eq_true] at hw2uOk
                cases hbw : bodyOf P gW2UN with | none => simp [hbw] at hw2uOk | some _ => exact bodyOf_nBodyOf_isSome hbw
              obtain ⟨hcw2uU, hcw2uN⟩ := wordToUsize_sound (regionLen := regionLen) (creations := creations)
                (rest := { fr6 with work := [], pending := some ⟨.define nUsize, #[]⟩ } :: rest)
                (s := s) (w := w) hw2uOk hencLt hcw2u
              subst hcw2uU
              obtain ⟨env4, hbv4, hbm1_4⟩ := hcontW2U
              have he4 := bindVals_one_eq hbv4; subst he4
              have hnst6 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                ⟨hnf, by simp [fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 6 _ rfl, rfl⟩
                hmaW2U hw2uBody (by simp [fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnUsizeLt])
                (by simp [fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0]) hcw2uN
              let fr7 := (fr6.setVal nUsize (.int enc)).succ
              -- Call alloc_bytes_unchecked
              obtain ⟨oAl, hcal, hcontAl⟩ := hbody_call_out_ds (vs := [.int 256 enc]) hbm1_4 (by simp [evalOp])
              obtain ⟨heAl, hmaAl⟩ := mapM_args_1_ds (fr := fr7) haAl
                (by exact succ_setVal_env_self (by simp [fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnUsizeLt]))
              subst heAl
              have halBody : (nBodyOf P gAlN).isSome = true := by
                unfold allocBytesUncheckedOk at halOk
                cases hba : bodyOf P gAlN with | none => cases hfu : S.module.func? gAlU <;> simp [hba, hfu] at halOk | some _ => exact bodyOf_nBodyOf_isSome hba
              obtain ⟨mAddr, mFresh, hfreshLen, hcalU, hGle1, hrel1, hcalN⟩ :=
                allocBytesUnchecked_sound (regionLen := regionLen) (creations := creations)
                  (rest := { fr7 with work := [], pending := some ⟨.define nPtr0, #[]⟩ } :: rest)
                  halOk hrel hencLt hbudEnc hcal
              subst hcalU
              let e : HeapEntry := ⟨w.memory.size, enc, st.blocks.size⟩
              let w1 : World := { w with memory := w.memory ++ ⟨Array.replicate enc 0⟩ }
              let st1 : Fe.Sonatina.H.State := { st.alloc .malloc enc mAddr mFresh with heapReq := st.heapReq + Fe.Sonatina.H.align32 enc }
              let G1 : W := { G with heap := e :: G.heap, spent := G.spent + Fe.Sonatina.H.align32 enc }
              obtain ⟨env5, hbv5, hbm1_5⟩ := hcontAl
              have he5 := bindVals_one_eq hbv5; subst he5
              have hnst7 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                ⟨hnf, by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 7 _ rfl, rfl⟩
                hmaAl halBody (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnPtr0Lt])
                (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0]) hcalN
              let fr8 := (fr7.setVal nPtr0 (.ptr e.addr)).succ
              have hnst8 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr8) (blk := nb0) (rest := rest) (s := s) (w := w1)
                ⟨hnf, by simp [fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 8 _ rfl, rfl⟩
                (by rw [hfPtr]; exact succ_setVal_env_self (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnPtr0Lt]))
                (by simp [fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnPtrLt])
              let fr9 := (fr8.setVal nPtr (.ptr e.addr)).succ
              -- Call copy_dynamic_bytes
              obtain ⟨oCpy, hccpy, hcontCpy⟩ := hbody_call_out_ds
                (vs := [.agg [.int 256 base], .int 256 pos, .ptr e.block 0, .int 256 len, .int 256 enc]) hbm1_5 (by
                simp only [List.mapM_cons, List.mapM_nil, evalOp, Option.pure_def]
                rw [insert_ne (Ne.symm hndU.1.2.2.2.2.2.2.1), insert_ne (Ne.symm hndU.1.2.2.2.2.2.1),
                  insert_ne (Ne.symm hndU.1.2.2.2.2.1), insert_ne (Ne.symm hndU.1.2.2.2.1),
                  insert_ne (Ne.symm hndU.1.2.2.1), hp0,
                  insert_ne (Ne.symm hndU.2.1.2.2.2.2.2.1), insert_ne (Ne.symm hndU.2.1.2.2.2.2.1),
                  insert_ne (Ne.symm hndU.2.1.2.2.2.1), insert_ne (Ne.symm hndU.2.1.2.2.1),
                  insert_ne (Ne.symm hndU.2.1.2.1), hp1U,
                  Std.TreeMap.getElem?_insert_self,
                  insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.1), insert_ne (Ne.symm hndU.2.2.2.2.1.2.1),
                  insert_ne (Ne.symm hndU.2.2.2.2.1.1), Std.TreeMap.getElem?_insert_self,
                  insert_ne (Ne.symm hndU.2.2.2.2.2.1.2.1), insert_ne (Ne.symm hndU.2.2.2.2.2.1.1),
                  Std.TreeMap.getElem?_insert_self]
                rfl)
              obtain ⟨heCpy, hmaCpy⟩ := mapM_args_5_ds (fr := fr9) haCpy
                (by simp only [fr9, succ_setVal_env_ne hndN.1.2.2.2.2.2.2.2.2.2.2.1,
                    fr8, succ_setVal_env_ne hndN.1.2.2.2.2.2.2.2.2.2.1,
                    fr7, succ_setVal_env_ne hndN.1.2.2.2.2.2.2.2.2.1,
                    fr6, succ_setVal_env_ne hndN.1.2.2.2.2.2.2.2.1,
                    fr5, succ_setVal_env_ne hndN.1.2.2.2.2.2.2.1,
                    fr4, succ_setVal_env_ne hndN.1.2.2.2.2.2.1,
                    fr3, succ_setVal_env_ne hndN.1.2.2.2.2.1,
                    fr2, succ_setVal_env_ne hndN.1.2.2.2.1,
                    fr1, succ_setVal_env_ne hndN.1.2.2.1]
                    simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                (by simp only [fr9, succ_setVal_env_ne hndN.2.1.2.2.2.2.2.2.2.2.2.1,
                    fr8, succ_setVal_env_ne hndN.2.1.2.2.2.2.2.2.2.2.1,
                    fr7, succ_setVal_env_ne hndN.2.1.2.2.2.2.2.2.2.1,
                    fr6, succ_setVal_env_ne hndN.2.1.2.2.2.2.2.2.1,
                    fr5, succ_setVal_env_ne hndN.2.1.2.2.2.2.2.1,
                    fr4, succ_setVal_env_ne hndN.2.1.2.2.2.2.1,
                    fr3, succ_setVal_env_ne hndN.2.1.2.2.2.1,
                    fr2, succ_setVal_env_ne hndN.2.1.2.2.1,
                    fr1, succ_setVal_env_ne hndN.2.1.2.1]
                    simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                (by exact succ_setVal_env_self (by simp [fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnPtrLt]))
                (by simp only [fr9, succ_setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.2.2.1,
                    fr8, succ_setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.2.1,
                    fr7, succ_setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.1,
                    fr6, succ_setVal_env_ne hndN.2.2.2.2.2.2.1.2.1,
                    fr5, succ_setVal_env_ne hndN.2.2.2.2.2.2.1.1]; exact succ_setVal_env_self (by simp [fr3, fr2, fr1, h0sz, hnLenLt]))
                (by simp only [fr9, succ_setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.2.2.1,
                    fr8, succ_setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.2.1,
                    fr7, succ_setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.1]; exact succ_setVal_env_self (by simp [fr5, fr4, fr3, fr2, fr1, h0sz, hnEncLt]))
              subst heCpy
              have hcpyBody : (nBodyOf P gCpyN).isSome = true := by
                unfold copyDynamicBytesOk at hcpyOk
                cases hbc : bodyOf P gCpyN with | none => cases hfu : S.module.func? gCpyU <;> simp [hbc, hfu] at hcpyOk | some _ => exact bodyOf_nBodyOf_isSome hbc
              obtain ⟨G2, w2, st2, hccpyU, hGle2, hobjs2, hsp2, hrel2, hwr2, hccpyN⟩ :=
                copyDynamicBytes_sound (regionLen := regionLen) (creations := creations)
                  (rest := { fr9 with work := [], pending := some ⟨.define nCpy, #[]⟩ } :: rest)
                  hcpyOk hrel1 (List.Mem.head _) hlenMax rfl hc hget hbase hpos hccpy
              subst hccpyU
              obtain ⟨env6, hbv6, hbm1_6⟩ := hcontCpy
              have he6 := bindVals_nil_eq hbv6; subst he6
              have htriStruct : ∃ sN, tyRes2 = .struct sN ∧ S.module.structs.lookup sN = some [.int 256, .int 256, .int 256] := by
                cases tyRes2 with
                | struct sN => exact ⟨sN, rfl, beq_iff_eq.mp hTri⟩
                | _ => simp [isTripleI256Struct] at hTri
              obtain ⟨sN, rfl, hsN⟩ := htriStruct
              have hsNHT : Fe.Sonatina.H.Ty.hType S.module.structs Fe.Sonatina.H.sizeFuel (.struct sN) = true := by
                simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, hsN, Fe.Sonatina.H.widths]
              obtain ⟨env7, hbv7, hbm1_7⟩ := hbody_step_ok_ds hbm1_6 (by
                simp only [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, List.mapM_cons, List.mapM_nil,
                  Option.pure_def, Option.bind_eq_bind, Option.bind_some]
                rw [Std.TreeMap.getElem?_insert_self,
                  insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.1), insert_ne (Ne.symm hndU.2.2.2.2.1.2.1),
                  insert_ne (Ne.symm hndU.2.2.2.2.1.1), Std.TreeMap.getElem?_insert_self,
                  insert_ne (Ne.symm hndU.2.2.2.2.2.1.2.1), insert_ne (Ne.symm hndU.2.2.2.2.2.1.1),
                  Std.TreeMap.getElem?_insert_self]
                simp only [Option.bind_some, Fe.Sonatina.H.HSection.ctx, hsNHT, ↓reduceIte,
                  Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.Ty.fieldTys, hsN,
                  decide_eq_true_eq, Bool.and_eq_true, Bool.true_and,
                  Bool.and_true, beq_self_eq_true,
                  Nat.pow_pos (a := 2) (n := 256) Nat.zero_lt_two,
                  hlenLt, show 32 + (len + 31) / 32 * 32 < 2 ^ 256 from hencLt, and_self]; rfl)
              have he7 := bindVals_one_eq hbv7; subst he7
              have h1eq := hbody_nil_eq hbm1_7; subst h1eq
              have hoU := hblocks_ret_vals_ds h1t (by simp [evalOp]; rfl) hres1
              have hnst9 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                ⟨hnf, by simp [fr9, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 9 _ rfl, rfl⟩
                hmaCpy hcpyBody (by simp [fr9, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnCpyLt])
                (by simp [fr9, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0]) hccpyN
              let fr10 := (fr9.setVal nCpy unitValue).succ
              cases hfsL : fsRes.toList with
              | nil => rw [hfsL] at hfsRes; cases hfsRes
              | cons rf0 r1 => cases r1 with
                | nil => rw [hfsL] at hfsRes; cases hfsRes
                | cons rf1 r2 => cases r2 with
                  | nil => rw [hfsL] at hfsRes; cases hfsRes
                  | cons rf2 r3 => cases r3 with
                    | cons _ _ => rw [hfsL] at hfsRes; cases hfsRes
                    | nil =>
                      rw [hfsL] at hfsRes; simp only [Bool.and_eq_true, beq_iff_eq] at hfsRes
                      obtain ⟨⟨hrf0, hrf1⟩, hrf2⟩ := hfsRes
                      have hfsEq : fsRes = #[rf0, rf1, rf2] := Array.toList_inj.mp (by simpa using hfsL)
                      subst hfsEq
                      have hnst10 := step_define_aggMake3 (P := P) (host := specHost regionLen creations) (I := I)
                        (fr := fr10) (blk := nb0) (rest := rest) (s := s) (w := w2)
                        ⟨hnf, by simp [fr10, fr9, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 10 _ rfl, rfl⟩
                        (by rw [hrf0]; simp only [fr10, succ_setVal_env_ne hndN.2.2.2.2.2.2.2.2.2.2.2.1.1]; exact succ_setVal_env_self (by simp [fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnPtrLt]))
                        (by rw [hrf1]; simp only [fr10, succ_setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.2.2.2.1,
                            fr9, succ_setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.2.2.1,
                            fr8, succ_setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.2.1,
                            fr7, succ_setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.1,
                            fr6, succ_setVal_env_ne hndN.2.2.2.2.2.2.1.2.1,
                            fr5, succ_setVal_env_ne hndN.2.2.2.2.2.2.1.1]; exact succ_setVal_env_self (by simp [fr3, fr2, fr1, h0sz, hnLenLt]))
                        (by rw [hrf2]; simp only [fr10, succ_setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.2.2.2.1,
                            fr9, succ_setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.2.2.1,
                            fr8, succ_setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.2.1,
                            fr7, succ_setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.1]; exact succ_setVal_env_self (by simp [fr5, fr4, fr3, fr2, fr1, h0sz, hnEncLt]))
                        (by simp [fr10, fr9, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnResLt])
                      let fr11 := (fr10.setVal nRes (.agg #[.ptr e.addr, .int len, .int enc])).succ
                      have hret : AtReturn fr11 (.agg #[.ptr e.addr, .int len, .int enc]) :=
                        atReturn_some_ds hnf (by simp [fr11, fr10, fr9, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                          (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl
                          (by simp [fr11, fr10, fr9, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0])
                          (by simp [fr11, fr10, fr9, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0])
                          (by rw [hro]; exact succ_setVal_env_self (by simp [fr10, fr9, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnResLt]))
                      exact .inl ⟨G2, w2, st2, e, len, hlenMax, henc64, hGle2.2.1 _ (List.Mem.head _), rfl,
                        W.le_trans hGle1 hGle2, hobjs2, by rw [hsp2]; dsimp [G1]; omega, hrel2, hwr2, hoU,
                        ⟨fr0, s, w, fr11, hent,
                          hnst0.trans ((Steps.single hnst1).trans ((Steps.single hnst2).trans
                            ((Steps.single hnst3).trans ((Steps.single hnst4).trans ((Steps.single hnst5).trans
                              (hnst6.trans (hnst7.trans ((Steps.single hnst8).trans (hnst9.trans (.single hnst10)))))))))), hret⟩⟩
            · -- Revert branch
              subst hccU; subst hcontC
              obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩ hmaChk hchkBody hccEx
              exact .inr ⟨hres1, .inr ⟨fr0, s, w, mE, sE, wE, hent, hstE, hexitE⟩⟩
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

end Fe.Link2.BytesDecode
