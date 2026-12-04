import Fe.Sonatina.Stage3.Steps.ConstDataChild
import Fe.Sonatina.Stage3.Steps.CodeLoadWin

/-!
# What running the windows of `const_data` does (`s3/constdata`, stage 2)

The output's side of the scalar load window `S3`: `alloca i256; evm_code_copy p a 32; mload p iN` is a run of what follows, in the
environment where `p` is the scratch block and `d` the word of the code at `a`, in the state with the block allocated and written
(`s3_run`).  It differs from `CodeLoadWin.window_run` (the window `evm_code_load` becomes) in the type of the `mload`: a word below
`2 ^ N`, else the run is `ub`.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a
  Fe.Sonatina.Stage3.Place.CodeLoad

section run

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

/-- A statement that is no allocation, whose `stepInst` is `ub`, halts with `ub` and in no other way. -/
theorem hstep_of_ub {e : HEnv} {st : H.State} {s : HStmt} {r : SRes H.Val H.State H.Outcome}
    (hu : H.stepInst c I e st s.inst = .ub) (hna : ∀ ty, s.inst ≠ .base (.alloca ty))
    (hnm : ∀ a, s.inst ≠ .base (.malloc a)) (hno : ∀ ty, s.inst ≠ .objAlloc ty)
    (hnos : ∀ ty o v, s.inst ≠ .objStoreV ty o v) (h : HStep c I e st s r) : r = .halt .ub := by
  cases h with
  | ok hi => rw [hu] at hi; cases hi
  | exit hi => rw [hu] at hi; cases hi
  | ub hi => rfl
  | alloca hs _ _ _ => exact absurd hs (hna _)
  | objAlloc hs _ _ _ => exact absurd hs (hno _)
  | objStoreEnum hs _ _ _ _ _ _ _ => exact absurd hs (hnos _ _ _)
  | malloc hs _ _ _ _ _ => exact absurd hs (hnm _)
  | exhausted hs _ _ _ => exact absurd hs (hnm _)

theorem stepInst_mloadN (e : HEnv) (st : H.State) {vP b bits : Nat} (he : e[vP]? = some (.ptr b 0))
    (hr : st.range (.ptr b 0) 32 = some (.at b 0)) (hv : H.Ty.value (.int bits) = true) :
    H.stepInst c I e st (.base (.mload (.var vP) (.int bits))) =
      match st.load b 0 (.int bits) with
      | some v => .ok [v] st
      | none => .ub := by
  simp only [H.stepInst, evalOp_var', he, hv, hr, H.Val.isScalar]
  cases st.load b 0 (.int bits) <;> simp

/-- The scratch block's load at a narrow type: the word of the bytes, if it fits. -/
theorem scratch_loadN (st : H.State) (addr : Nat) (fresh : List UInt8) (hf : fresh.length = 32)
    (bs : ByteArray) (hbs : bs.size = 32) (bits : Nat) :
    (scratchSt st addr fresh bs).load st.blocks.size 0 (.int bits) =
      if (uInt256OfByteArray bs).toNat < 2 ^ bits then some (.int bits (uInt256OfByteArray bs).toNat) else none := by
  have hfr : fragsOf (bs.toList.map MByte.byte) = none := by
    rcases bs.toList with _ | ⟨x, l⟩ <;> simp [fragsOf]
  unfold H.State.load
  simp only [scratch_cells st addr fresh hf bs hbs, hfr, List.map_map]
  have hv : ((MByte.val (scratchSt st addr fresh bs).addrOf) ∘ MByte.byte) = id := by
    funext x; rfl
  rw [hv, List.map_id]
  have : (⟨bs.toList.toArray⟩ : ByteArray) = bs := by
    apply ByteArray.ext
    simp [Reasoning.Theory.byteArray_toList_eq]
  rw [this]

/-- The window and what follows: the address evaluates, the allocation is 32 bytes, and either the code's word at the address
    fits the type and the run goes on from what follows, or the `mload` is `ub`. -/
theorem s3_run {e : HEnv} {p d bits : Nat} {a : Operand} {rest : List HStmt} {st : H.State}
    {o' : BOut H.Val H.State H.Outcome} (hb : H.Ty.value (.int bits) = true) (hpa : p ∉ a.ids)
    (h : ExecBodyO (HLang c I) C e
      (⟨[(p, .ptr (.int 256))], .base (.alloca (.int 256))⟩ ::
        ⟨[], .base (.evm .codeCopy [.var p, a, .imm 256 32])⟩ ::
        ⟨[(d, .int bits)], .base (.mload (.var p) (.int bits))⟩ :: rest) st o') :
    ∃ (v : H.Val) (addr : Nat) (fresh : List UInt8), H.evalOp e a = some v ∧ v.isScalar = true ∧
      fresh.length = 32 ∧ H.AddrOk addr 32 ∧
      ((uInt256OfByteArray (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32)).toNat < 2 ^ bits ∧
        ExecBodyO (HLang c I) C
          ((e.insert p (.ptr st.blocks.size 0)).insert d
            (.int bits (uInt256OfByteArray (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32)).toNat))
          rest (scratchSt st addr fresh (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32)) o' ∨
        2 ^ bits ≤ (uInt256OfByteArray (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32)).toNat ∧
          o' = .halt .ub) := by
  obtain ⟨n, addr, fresh, hn, ha, hf, h⟩ := exec_alloca h
  have hn32 : n = 32 := by
    have : H.sizeOf c.structs H.sizeFuel (.int 256) = some 32 := by
      simp [H.sizeOf, H.sizeFuel]
    rw [this] at hn
    exact (Option.some.inj hn).symm
  subst hn32
  have hb' : (st.alloc .alloca 32 addr fresh).blocks[st.blocks.size]? =
      some ⟨32, (fresh.map MByte.byte).toArray, addr, .alloca⟩ := by
    simp [alloc_get?]
  have hbsz : (⟨32, (fresh.map MByte.byte).toArray, addr, .alloca⟩ : H.MemBlock).size = 32 := rfl
  obtain ⟨v, hv, hs, h⟩ := exec_codeCopy (by simp) hb' hbsz h
  refine ⟨v, addr, fresh, ?_, hs, hf, ha, ?_⟩
  · rw [← hv]
    cases a with
    | var x =>
      have hx : x ≠ p := fun hh => hpa (by simp [Operand.ids, hh])
      simp [H.evalOp, insert_get, hx.symm]
    | imm b n => rfl
  · have hbs : (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32).size = 32 :=
      Fe.Sonatina.Check.readWithPadding_size' _ _ _
    have hr := scratch_range st addr fresh (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32)
    have hl := scratch_loadN st addr fresh hf (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32) hbs bits
    by_cases hw : (uInt256OfByteArray (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32)).toNat < 2 ^ bits
    · rw [if_pos hw] at hl
      left
      refine ⟨hw, ?_⟩
      have hinst : H.stepInst c I (e.insert p (.ptr st.blocks.size 0))
          ((st.alloc .alloca 32 addr fresh).writeBytes (.at st.blocks.size 0)
            (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32))
          (.base (.mload (.var p) (.int bits))) = .ok [.int bits (uInt256OfByteArray
            (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32)).toNat]
            ((st.alloc .alloca 32 addr fresh).writeBytes (.at st.blocks.size 0)
              (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32)) := by
        have := stepInst_mloadN (c := c) (I := I) (e.insert p (.ptr st.blocks.size 0))
          (scratchSt st addr fresh (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32))
          (vP := p) (b := st.blocks.size) (bits := bits) (by simp) hr hb
        rw [hl] at this
        exact this
      obtain ⟨vals, st₂, e₁, hi, hbd, hrest⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
        (by simp) (.inl ⟨_, _, hinst⟩) h
      have hi' := hinst.symm.trans hi
      simp only [IRes.ok.injEq] at hi'
      obtain ⟨rfl, rfl⟩ := hi'
      have hbd' : H.bindVals c.structs _ [(d, .int bits)] [.int bits _] = some e₁ := hbd
      rw [bindVals_single _ _ _ _ _ (by simpa [H.Val.fits] using hw)] at hbd'
      cases hbd'
      exact hrest
    · rw [if_neg hw] at hl
      right
      refine ⟨by omega, ?_⟩
      have hinst : H.stepInst c I (e.insert p (.ptr st.blocks.size 0))
          ((st.alloc .alloca 32 addr fresh).writeBytes (.at st.blocks.size 0)
            (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32))
          (.base (.mload (.var p) (.int bits))) = .ub := by
        have := stepInst_mloadN (c := c) (I := I) (e.insert p (.ptr st.blocks.size 0))
          (scratchSt st addr fresh (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32))
          (vP := p) (b := st.blocks.size) (bits := bits) (by simp) hr hb
        rw [hl] at this
        exact this
      rcases execBody_cons (c := c) (I := I) (by simp) h with ⟨vs, st₁, e₁, hs, hb2, hr2⟩ | ⟨x, hs, rfl⟩
      · have := hstep_of_ub hinst (by simp) (by simp) (by simp) (by simp) hs
        cases this
      · have := hstep_of_ub hinst (by simp) (by simp) (by simp) (by simp) hs
        cases this
        rfl

end run

end Fe.Sonatina.Stage3.Place.ConstData
