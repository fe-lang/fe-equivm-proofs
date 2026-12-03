import Fe.Sonatina.Stage3.Steps.EvmLegNarrow
import Fe.Sonatina.Stage3.Steps.EvmLegOvf

/-!
# EVM legalization: `evm_udivo` (`s3/s7b`)

`(d.iK, f.i1) = evm_udivo a b` is, in the output, `d' = evm_udiv a b; f' = eq b 0`: the quotient the
EVM gives (zero for a zero divisor) and the flag `b = 0`.  The operands are words (`K = 256`, a
pointer is its word) or narrow integers, which the output reads widened; the quotient of two words
below `2 ^ K` is below `2 ^ K`, so the output's `i256` result is the input's widened.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- An operand of a width the tier reads as a word: a scalar of that width, whose widening the
    output holds. -/
theorem operand_scalar {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {o : Operand}
    {k : Nat} (ho : opBits D o = some k) (hk : k = 256 ∨ narrow k = true) {v : H.Val}
    (hx : evalOp e o = some v) (st : H.State) :
    v.isScalar = true ∧ v.bits = k ∧ st.word v < 2 ^ k ∧ evalOp e' (wop ρ o) = some (norm v) ∧
      (norm v).bits = 256 := by
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value ho
  have hev : evalOp e' (wop ρ o) = some (norm v) := by rw [evalOp_wide hE hvo, hx]; rfl
  rcases hk with rfl | hkn
  · have hW := W256_of_fits hval hbits (operand_fits hE hvo ht hx)
    exact ⟨hW.isScalar, hW.bits, hW.lt (st := st), hev, by rw [hW.norm, hW.bits]⟩
  · have hk256 := narrow_lt hkn
    obtain ⟨y, rfl, hy⟩ := operand_narrow hE ho hk256 hx
    refine ⟨rfl, rfl, ?_, hev, ?_⟩
    · simpa [H.State.word, H.Val.word] using hy
    · simp [norm, narrow_wbits hkn, H.Val.bits]

/-- The quotient `binVal` gives of two 256-bit scalars: the EVM quotient of their words. -/
theorem binVal_evmUdiv {st : H.State} {x y : H.Val} (hx : x.bits = 256) (hy : y.bits = 256)
    (hxs : x.isScalar = true) (hys : y.isScalar = true) :
    H.binVal st .evmUdiv x y =
      some (.int 256 (BinOp.eval .evmUdiv 256 (st.word x) (st.word y))) := by
  cases x <;> cases y <;>
    simp_all [H.binVal, H.Val.bits, H.Val.isScalar, BinOp.generic, ptrBin, H.State.word, H.Val.word]

/-- `(d.iK, f.i1) = evm_udivo a b` and its window of two statements. -/
theorem udivo_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d f w₁ w₂ k : Nat} {a b : Operand} (hsd : s.dsts = [(d, .int k), (f, .int 1)])
    (hsi : s.inst = .divOvf .udivo a b) (ha : opBits D a = some k) (hb : opBits D b = some k)
    (hk : k = 256 ∨ narrow k = true) (had : a ≠ .var d) (hbd : b ≠ .var d)
    (hdl₁ : D.lookup d = some (.int k)) (hdl₂ : D.lookup f = some (.int 1))
    (hdk₁ : d ∈ D.map (·.1)) (hdk₂ : f ∈ D.map (·.1)) (hρ₁ : ρ d = w₁) (hρ₂ : ρ f = w₂)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      ((⟨[(w₁, .int 256)], .base (.bin .evmUdiv (wop ρ a) (wop ρ b))⟩ ::
        [⟨[(w₂, .int 1)], .base (.cmp .eq (wop ρ b) (.imm 256 0))⟩]) ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  refine winN_sim2 hinj hsd (newBound_two hsd) ?_ hE hB ?_ h
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact winStmt_bin c' I _ _ _ _ _
    · exact winStmt_cmp c' I _ _ _ _ _
  · intro e'₁ hrun
    obtain ⟨v₁, v₂, hs1, hf1, hs2, hf2, rfl⟩ := WinRun.two_inv hrun
    obtain ⟨-, -, -, -, hva⟩ := opBits_value ha
    obtain ⟨-, -, -, -, hvb⟩ := opBits_value hb
    cases hxa : evalOp e a with
    | none =>
      exfalso
      have : evalOp e' (wop ρ a) = none := by rw [evalOp_wide hE hva, hxa]; rfl
      simp [H.stepInst, this] at hs1
    | some va =>
      cases hxb : evalOp e b with
      | none =>
        exfalso
        have : evalOp e' (wop ρ b) = none := by rw [evalOp_wide hE hvb, hxb]; rfl
        obtain ⟨hsa, -, -, hwa, -⟩ := operand_scalar hE ha hk hxa st
        simp [H.stepInst, hwa, this, norm_isScalar, hsa] at hs1
      | some vb =>
        obtain ⟨hsa, hba, hla, hwa, hna⟩ := operand_scalar hE ha hk hxa st
        obtain ⟨hsb, hbb, hlb, hwb, hnb⟩ := operand_scalar hE hb hk hxb st
        have hnsa : (norm va).isScalar = true := by rw [norm_isScalar]; exact hsa
        have hnsb : (norm vb).isScalar = true := by rw [norm_isScalar]; exact hsb
        have hbin := binVal_evmUdiv (st := st) hna hnb hnsa hnsb
        simp only [norm_stWord] at hbin
        simp only [H.stepInst, hwa, hwb, hnsa, hnsb, ite_true, hbin, IRes.ok.injEq,
          List.cons.injEq, and_true] at hs1
        subst hs1
        have hA : evalOp ((e'.insert w₁ (.int 256 (BinOp.eval .evmUdiv 256 (st.word va) (st.word vb))))) 
            (wop ρ b) = some (norm vb) := by
          rw [evalOp_wop_insert hinj hvb hbd hdk₁ hρ₁]; exact hwb
        have hz : evalOp (e'.insert w₁ (.int 256 (BinOp.eval .evmUdiv 256 (st.word va) (st.word vb))))
            (.imm 256 0) = some (.int 256 0) := rfl
        rw [cmp_gen hA hz hnsb rfl (by rw [hnb]; rfl)] at hs2
        simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs2
        subst hs2
        have hr : BinOp.eval .evmUdiv k (st.word va) (st.word vb) < 2 ^ k := by
          simp only [BinOp.eval]
          split
          · exact Nat.two_pow_pos k
          · exact lt_of_le_of_lt (Nat.div_le_self _ _) hla
        have hrr : BinOp.eval .evmUdiv 256 (st.word va) (st.word vb) =
            BinOp.eval .evmUdiv k (st.word va) (st.word vb) := by simp [BinOp.eval]
        have hfit : (H.Val.int k (BinOp.eval .evmUdiv k (st.word va) (st.word vb))).fitsIn
            c.structs (.int k) = true := by simp [H.Val.fitsIn, hr]
        have hnorm : (H.Val.int 256 (BinOp.eval .evmUdiv 256 (st.word va) (st.word vb))) =
            norm (H.Val.int k (BinOp.eval .evmUdiv k (st.word va) (st.word vb))) := by
          rw [hrr]
          rcases hk with rfl | hkn
          · simp [norm, wbits, narrow]
          · simp [norm, narrow_wbits hkn]
        refine ⟨.int k (BinOp.eval .evmUdiv k (st.word va) (st.word vb)),
          .int 1 (if (st.word vb == 0) = true then 1 else 0), ?_, hfit, fits_flag _, ?_⟩
        · rw [hsi]
          simp [H.stepInst, hxa, hxb, hsa, hsb, hba, hbb, DivOvfOp.eval]
        · refine (hE.insert_eq hinj hdl₁ hfit hρ₁ hdk₁ hnorm).insert_eq hinj hdl₂ (fits_flag _)
            hρ₂ hdk₂ ?_
          rw [norm_flag]
          have hw : st.word (norm vb) = st.word vb := norm_stWord st vb
          simp only [CmpOp.eval, hnb, hw]
          simp [H.State.word, H.Val.word]

end Fe.Sonatina.Stage3.Place.EvmLeg
