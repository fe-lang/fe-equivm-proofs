import Fe.Sonatina.Stage3.Steps.EvmLegBswap
import Fe.Sonatina.Cfg.AdceHEvm

/-!
# EVM legalization: `evm_code_load` (`s3/s7c`)

`d.i256 = evm_code_load off` is, in the output, `alloca`, `evm_code_copy`, `mload` (the pass's
`emit_const_load_from_addr`): the relation of `EvmLeg` reads it as one `evm_code_load` of the widened
operand, with the result renamed (`RK.codeLoad`); the step from that to the three statements is the hop
`CodeLoad` (`Stage3/Steps/CodeLoad.lean`).
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem newBound_evm {D : List (Nat × Ty)} {s : HStmt} {d : Nat} {τ : Ty} {eop : EvmOp}
    {args : List Operand} (hsd : s.dsts = [(d, τ)]) (hsi : s.inst = .base (.evm eop args)) :
    newBound D s = none := by
  unfold newBound
  rw [hsd, hsi]
  split <;> simp_all

/-- `evm_code_load` of a scalar operand is `H.evmH` of it. -/
theorem stepInst_codeLoad_eq {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {A : Operand}
    {x : H.Val} (hx : evalOp e A = some x) (hs : x.isScalar = true) :
    H.stepInst c I e st (.base (.evm .codeLoad [A])) = H.evmH I st .codeLoad [x] := by
  simp [H.stepInst, hx, hs]

theorem evmH_codeLoad (I : ExecutionEnv) (st : H.State) (x : H.Val) :
    ∃ v : UInt256, H.evmH I st .codeLoad [x] = .ok [.int 256 v.toNat] st :=
  AdceH.evmH_read (I := I) (st := st) (op := .codeLoad) (vs := [x]) rfl rfl

/-- `evm_code_load` of a word operand, and its one statement. -/
theorem codeLoad_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d w : Nat} {off : Operand} (hsd : s.dsts = [(d, .int 256)])
    (hsi : s.inst = .base (.evm .codeLoad [off])) (ho : opBits D off = some 256)
    (hdl : D.lookup d = some (.int 256)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = w)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(w, .int 256)], .base (.evm .codeLoad [wop ρ off])⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value ho
  have hw : evalOp e' (wop ρ off) = (evalOp e off).map norm := evalOp_wide hE hvo
  have h256 : ∀ x, evalOp e off = some x → x.isScalar = true ∧ norm x = x := by
    intro x hx
    rcases operand_256 hE ho hx with ⟨b, rfl, -⟩ | ⟨blk, o, rfl⟩ <;> simp [H.Val.isScalar, norm, wbits, narrow]
  refine win1_sim hinj hsd hdl hdk hρ (i' := .base (.evm .codeLoad [wop ρ off])) (by simp) (by simp)
    (by simp) ?_ ?_ hE h
  · cases hx : evalOp e off with
    | none =>
      have hn : evalOp e' (wop ρ off) = none := by rw [hw, hx]; rfl
      refine ⟨fun y hy => ?_, fun hy => ?_⟩ <;> simp [H.stepInst, hn] at hy
    | some x =>
      obtain ⟨hsc, hnx⟩ := h256 x hx
      have hx' : evalOp e' (wop ρ off) = some x := by rw [hw, hx]; simp [hnx]
      obtain ⟨v, hv⟩ := evmH_codeLoad I st x
      rw [stepInst_codeLoad_eq hx' hsc, hv]
      exact ⟨fun y hy => by simp at hy, fun hy => by simp at hy⟩
  · intro vs st₁ hok
    cases hx : evalOp e off with
    | none =>
      have hn : evalOp e' (wop ρ off) = none := by rw [hw, hx]; rfl
      simp [H.stepInst, hn] at hok
    | some x =>
      obtain ⟨hsc, hnx⟩ := h256 x hx
      have hx' : evalOp e' (wop ρ off) = some x := by rw [hw, hx]; simp [hnx]
      obtain ⟨v, hv⟩ := evmH_codeLoad I st x
      rw [stepInst_codeLoad_eq hx' hsc, hv] at hok
      simp only [IRes.ok.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      have hlt : v.toNat < 2 ^ 256 := AdceH.uint256_toNat_lt v
      have hlt' : v.toNat < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
        simpa using hlt
      have hfit : (H.Val.int 256 v.toNat).fitsIn c.structs (.int 256) = true := by
        simp [H.Val.fitsIn, hlt']
      refine ⟨.int 256 v.toNat, .int 256 v.toNat, rfl, rfl, ?_, by simp [norm, wbits, narrow], hfit, ?_, ?_⟩
      · rw [hsi, stepInst_codeLoad_eq hx hsc, hv]
      · simpa [H.Val.fitsIn] using hlt'
      · refine hB.upd hdk ?_
        intro p hp
        simp only [updBounds, newBound_evm hsd hsi, Option.toList_none, List.nil_append] at hp
        exact .inl (filter_ext hsd p hp)

end Fe.Sonatina.Stage3.Place.EvmLeg
