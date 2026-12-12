import FeProofs.ScalarStore.Storage
import FeProofs.ScalarStore.CreationBlocks_001
import FeProofs.ScalarStore.CreationBlocks_002
import FeProofs.Common.CtorUInt256
import Reasoning.VyperCalls

/-!
# FeScalarStore constructor correctness

The initcode rejects call value, requires at least 127 bytes of code (the initcode alone), requires
at least one word of argument bytes, copies the argument word to memory address `0`, stores that
word in slot 0, and returns the 80-byte runtime.  Under the canonical deployment the argument bytes
are exactly the encoded `uint256`.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach Reasoning.VyperCalls

namespace FeProofs.ScalarStore

/-- The ABI-encoded constructor argument. -/
abbrev ctorTail (w : UInt256) : ByteArray := (EVM.Word.toBytesBE w).toByteArray

theorem feScalarStoreCreation_size : feScalarStoreCreationBytecode.size = 127 := by native_decide

theorem ctorCode_size (w : UInt256) : (feScalarStoreCreationBytecode ++ ctorTail w).size = 159 := by
  rw [ByteArray.size_append, feScalarStoreCreation_size, word_toBytesBE_toByteArray_size]

/-- Memory after `CODECOPY(0, 127, 32)`. -/
abbrev ctorArgMem (w : UInt256) : ByteArray :=
  (feScalarStoreCreationBytecode ++ ctorTail w).write (UInt256.ofNat 127).toNat ByteArray.empty
    (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat

theorem ctorArgMem_load (w : UInt256) : memLoad (⟨0⟩ : UInt256) (ctorArgMem w) = w := by
  simpa only [ctorArgMem, ctorTail, feScalarStoreCreation_size] using!
    ctorLoadWord feScalarStoreCreationBytecode ByteArray.empty 0 w (Nat.le_refl 0) (by decide)

theorem ctorRuntime_read (w : UInt256) :
    ((feScalarStoreCreationBytecode ++ ctorTail w).write (UInt256.ofNat 47).toNat (ctorArgMem w)
      (⟨0⟩ : UInt256).toNat (UInt256.ofNat 80).toNat).readWithPadding (⟨0⟩ : UInt256).toNat
      (UInt256.ofNat 80).toNat = feScalarStoreBytecode := by
  rw [show (UInt256.ofNat 47).toNat = 47 from rfl, show (⟨0⟩ : UInt256).toNat = 0 from rfl,
    show (UInt256.ofNat 80).toNat = 80 from rfl,
    write0_read_back_from_gen _ _ 47 80 (by decide) (by have := ctorCode_size w; omega) (by decide),
    extract_append_left _ _ _ _ (by rw [feScalarStoreCreation_size])]
  native_decide

theorem feScalarStoreCtorRet {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    (w : UInt256) (hcode : I.code = feScalarStoreCreationBytecode ++ ctorTail w)
    (hwv : I.weiValue = ⟨0⟩) (hperm : I.perm = true) :
    RDret (feScalarStoreCreationBytecode ++ ctorTail w) g (initState σ σ₀ g A I)
      (sstoreAccountMap I.codeOwner σ ⟨0⟩ w) feScalarStoreBytecode := by
  have rd0 := RD.initState (g := g) (σ := σ) (σ₀ := σ₀) (A := A) hcode
  rd_run rd0 using [hwv, ctorCode_size w, (by native_decide)]
  rwa [ctorArgMem_load, ctorRuntime_read] at rd0

theorem feScalarStoreCtorRev {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {tail : ByteArray} (hcode : I.code = feScalarStoreCreationBytecode ++ tail)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev (feScalarStoreCreationBytecode ++ tail) g (initState σ σ₀ g A I) := by
  have rd0 := RD.initState (g := g) (σ := σ) (σ₀ := σ₀) (A := A) hcode
  rd_run rd0 using [isZero_eq_zero_of_ne hwv]
  exact rd0

/-- The constructor's argument store. -/
abbrev ctorLocals (i : Int) : Store :=
  Std.HashMap.ofList (List.zip (contract.ctor.params.map Param.name) [.int i])

theorem ctorLocals_initial (i : Int) : (ctorLocals i).get? "initial" = some (.int i) := by
  simp [ctorLocals, contract, Syntax.contractSyntax]

theorem ctorLocals_stored (i : Int) : (ctorLocals i).get? "stored" = none := by
  simp [ctorLocals, contract, Syntax.contractSyntax]

theorem feScalarStoreCtorBody_ok (evm : EVM.State) (i : Int) (h0 : 0 ≤ i)
    (hlt : i < Int.ofNat (EVM.twoPow 256))
    (hwv : evm.executionEnv.weiValue = ⟨0⟩) (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody config contract evm (ctorLocals i) contract.ctor.body
      (.returned { contract := contract, locals := ctorLocals i }
        (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ (EVM.word i.toNat)) none) := by
  have hval : evalExpr? config { contract := contract, locals := ctorLocals i } evm (.var "initial") =
      .ok (.int (Int.ofNat (EVM.word i.toNat).toNat)) := by
    rw [evalExpr?]
    change EvalResult.ofOption EvalError.unboundVariable ((ctorLocals i).get? "initial") = _
    rw [ctorLocals_initial, constructorUInt256Word_toNat i h0 hlt]
    simp [EvalResult.ofOption, Int.toNat_of_nonneg h0]
  exact ExecFuncBody.execBlockOK (ExecBlock.consNormal (ExecStmt.requireTrue
    (evalCallvalueEq_true hwv)) (ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hperm)
      hval (stored_write (ctorLocals_stored i) _)) ExecBlock.nil))

theorem feScalarStoreConstructorCorrect :
    typedConstructorRefinement config feScalarStoreCreationBytecode contract
      (fun _ => feScalarStoreBytecode) := by
  intro σ σ₀ g A I args deployedInitcode hdeploy hcode _hcalldata hperm
  obtain ⟨i, rfl, h0, hlt, hd⟩ := FeProofs.uint256CtorDeployment_shape hdeploy
  rw [hd] at hcode
  have hexec : ∀ {res}, ExecTransitionBody config contract (initState σ σ₀ (Sat256.ofUInt256 g) A I)
      (ctorLocals i) contract.ctor.body res → steleCtorExec config contract [.int i] σ σ₀ g A I res :=
    fun hbody => steleCtorExec.intro (evmState := initState σ σ₀ (Sat256.ofUInt256 g) A I)
      (argsStore := ctorLocals i) rfl rfl rfl hbody
  by_cases hwv : I.weiValue = ⟨0⟩
  · rcases feScalarStoreCtorRet (g := Sat256.ofUInt256 g) (σ := σ) (σ₀ := σ₀) (A := A)
        (EVM.word i.toNat) hcode hwv hperm with hoog | ⟨s, hX, hacc⟩
    · exact typedConstructorRefinementFor.outOfGas (Xi_error_of_X (g := g) (by
        rw [← hcode] at hoog
        simpa [initState, Sat256.ofUInt256] using! hoog))
    · have hxi := Xi_success_of_X (g := g) (by
        rw [← hcode] at hX
        simpa [initState, Sat256.ofUInt256] using! hX)
      rw [hacc] at hxi
      exact typedConstructorRefinementFor.execution hxi
        (hexec (feScalarStoreCtorBody_ok _ i h0 hlt hwv hperm))
        (ctorResultEquiv.success rfl rfl (by rw [storageStore_accountMap]; rfl) rfl)
  · rcases (feScalarStoreCtorRev (g := Sat256.ofUInt256 g) (σ := σ) (σ₀ := σ₀) (A := A)
        hcode hwv).xiResult hcode with hoog | ⟨g', o, hrev⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa using! hoog)
    · exact typedConstructorRefinementFor.execution (by simpa using! hrev)
        (hexec (bodyReverts_nonPayable hwv)) (ctorResultEquiv.revert rfl rfl)

end FeProofs.ScalarStore
