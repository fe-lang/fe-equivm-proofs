import Fe.Sonatina.Cfg.AdceHOps

/-!
# Removable EVM operations (`s3/adce2`)

H runs an EVM operation by `H.evmH`: the operations that touch no memory are `liftFe` of the model
library's `EvmOp.run` (a computation of `FeM`), the memory ones by their own rules.  An operation
is removable when its result is unused if its run leaves the state alone, does not exit or diverge,
and is never stuck at scalar operands of the right number.  Going through the model's definitions
(`Fe/EVM/World.lean`, `Calls.lean`):

* a read of the call's context or the block's header (`address`, `origin`, `caller`, `callvalue`,
  `calldatasize`, `calldataload`, `codesize`, `codeLoad`, `gasprice`, `coinbase`, `timestamp`, `number`,
  `prevrandao`, `gaslimit`, `chainid`, `basefee`, `blobbasefee`, `blobhash`, `blockhash`) is `return f (← read)`;
* a read of the world (`balance`, `selfbalance`, `extcodesize`, `extcodehash`, `returndatasize`,
  `sload`, `tload`) is `return f (← get)` (and `read`): the world is returned unchanged.  The model
  counts no gas and keeps no access list or substate, so no read warms anything, and none depends on the
  fork or fails; `sload` of a slot of an account the world lacks is zero;
* `addmod` and `mulmod` are `pure`.

`gas` is not one of them: it takes the next entry of the feed (the world changes, and an empty feed
diverges).  The stores, copies, logs, calls and creations write or exit.  `mload` and `keccak256` read the
memory `H.evmH` resolves through `State.range` (`ub` out of a block, which excuses), and give a word.
-/

namespace Fe.Sonatina.Cfg.AdceH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.DefinedH

theorem uint256_toNat_lt (v : UInt256) : v.toNat < 2 ^ 256 := by
  have hs : UInt256.size = 2 ^ 256 := by norm_num [UInt256.size]
  exact hs ▸ v.val.isLt

/-- The word `blockhash` gives. -/
def blockhashVal (I : ExecutionEnv) (n : UInt256) : UInt256 :=
  if I.header.number ≤ n.toNat ∨ n.toNat + 256 < I.header.number then ⟨0⟩
  else (I.blocks.map ProcessedBlock.hash).getD n.toNat ⟨0⟩

theorem blockhash_exec (I : ExecutionEnv) (w : World) (n : UInt256) :
    (Fe.EVM.blockhash n).exec I w = some (.ok (blockhashVal I n, w)) := by
  by_cases h : I.header.number ≤ n.toNat ∨ n.toNat + 256 < I.header.number
  · simp [Fe.EVM.blockhash, blockhashVal, h]
  · simp [Fe.EVM.blockhash, blockhashVal, h]

/-- The model's run of a reading operation: one word, the world as it was. -/
theorem run_read {op : EvmOp} (hr : evmReadOp op = true) {as : List UInt256}
    (har : op.arity.map (·.1) = some as.length) (I : ExecutionEnv) (w : World) :
    ∃ v : UInt256, (op.run as).exec I w = some (.ok ([Fe.Sonatina.word v], w)) := by
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, as⟩⟩⟩ <;> cases op <;>
    simp_all [evmReadOp, EvmOp.arity, EvmOp.run, Fe.EVM.selfAddress, Fe.EVM.balance, Fe.EVM.origin,
      Fe.EVM.caller, Fe.EVM.callvalue, Fe.EVM.calldataload, Fe.EVM.calldatasize, Fe.EVM.codesize,
      Fe.EVM.gasprice, Fe.EVM.extcodesize, Fe.EVM.extcodehash, Fe.EVM.returndatasize,
      blockhash_exec, Fe.EVM.coinbase, Fe.EVM.timestamp, Fe.EVM.blockNumber, Fe.EVM.prevrandao,
      Fe.EVM.gaslimit, Fe.EVM.chainid, Fe.EVM.selfbalance, Fe.EVM.basefee, Fe.EVM.blobhash,
      Fe.EVM.blobbasefee, Fe.EVM.cload, Fe.EVM.sload, Fe.EVM.tload]

/-- H's run of a reading operation: one word, the state as it was. -/
theorem evmH_read {I : ExecutionEnv} {st : H.State} {op : EvmOp} {vs : List H.Val}
    (hr : evmReadOp op = true) (har : op.arity.map (·.1) = some vs.length) :
    ∃ v : UInt256, H.evmH I st op vs = .ok [.int 256 v.toNat] st := by
  have hmf : op.memFree = true := by cases op <;> simp_all [evmReadOp, EvmOp.memFree]
  obtain ⟨v, hv⟩ := run_read hr (as := vs.map st.uword) (by simpa using har) I st.world
  refine ⟨v, ?_⟩
  unfold H.evmH
  simp [har, hmf, H.liftFe, hv, Fe.Sonatina.word, H.ofSonatina]

theorem evmH_mload (I : ExecutionEnv) (st : H.State) (x : H.Val) :
    H.evmH I st .mload [x] = .ub ∨
      ∃ v, H.evmH I st .mload [x] = .ok [v] st ∧ v.fits (.int 256) = true := by
  unfold H.evmH
  simp only [EvmOp.arity, EvmOp.memFree]
  simp only [List.length_singleton, Option.map_some, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte]
  cases hr : st.range x 32 with
  | none => simp
  | some r =>
    cases r with
    | empty => simp
    | «at» b o =>
      cases hl : st.load b o (.int 256) with
      | none => simp [hl]
      | some v =>
        exact .inr ⟨v, by simp [hl], State.load_fits st (Or.inl ⟨256, rfl⟩) hl⟩

theorem evmH_keccak (I : ExecutionEnv) (st : H.State) (x y : H.Val) :
    H.evmH I st .keccak256 [x, y] = .ub ∨
      ∃ r, r < 2 ^ 256 ∧ H.evmH I st .keccak256 [x, y] = .ok [.int 256 r] st := by
  unfold H.evmH
  simp only [EvmOp.arity, EvmOp.memFree]
  simp only [List.length_cons, List.length_nil, Option.map_some, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  cases hr : st.range x (st.word y) with
  | none => simp
  | some r =>
    cases hrb : st.readBytes r (st.word y) with
    | none => exact .inl (by simp [hrb])
    | some bs =>
      exact .inr ⟨fromByteArrayBigEndian (KEC bs) % 2 ^ 256, Nat.mod_lt _ (by positivity), by simp [hrb]⟩

/-- Scalar operands `valOp` accepts evaluate to scalars. -/
theorem mapM_valOp {f : HFunc} {structs : List (String × List Ty)} {env : HEnv} :
    ∀ {args : List Operand}, (∀ o ∈ args, valOp f.decls o = true) →
      (∀ o ∈ args, OperandOk f structs env o) →
      ∃ vs, args.mapM (H.evalOp env) = some vs ∧ vs.all H.Val.isScalar = true ∧
        vs.length = args.length
  | [], _, _ => ⟨[], rfl, rfl, rfl⟩
  | o :: args, hv, hx => by
    obtain ⟨x, t, hxe, -, -, hf⟩ := valOp_eval (hv o (List.mem_cons_self ..)) (hx o (List.mem_cons_self ..))
    obtain ⟨vs, hvs, hsc, hl⟩ := mapM_valOp (fun o' ho' => hv o' (List.mem_cons_of_mem _ ho'))
      (fun o' ho' => hx o' (List.mem_cons_of_mem _ ho'))
    exact ⟨x :: vs, by rw [List.mapM_cons, hxe, hvs]; rfl,
      by simp [hsc, Val.isScalar_of_fits hf], by simp [hl]⟩

section dead

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State} {s : HStmt}
  {d : Nat} {τ : Ty}

theorem dead_evm {eop : EvmOp} {args : List Operand} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .base (.evm eop args)) (h : evmOk f.decls τ eop args = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [evmOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hop, har⟩, hargs⟩, hdst⟩ := h
  obtain ⟨vs, hvs, hsc, hlen⟩ := mapM_valOp (f := f) (structs := c.structs) (env := env) hargs
    (fun o ho => hx o (by rw [hinst]; exact ho))
  rcases hop with (hr | hm) | hk
  · obtain ⟨v, hv⟩ := evmH_read (I := I) (st := st) hr (by rw [har, hlen])
    exact DeadAt.ok1 (v := .int 256 v.toNat) hd
      (by rw [hinst]; simp [H.stepInst, hvs, hsc, hv])
      (fits_dstInt hdst (uint256_toNat_lt v))
  · subst hm
    simp only [EvmOp.arity, Option.map_some, Option.some.injEq] at har
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp har.symm
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans har.symm)
    rcases evmH_mload I st x with hu | ⟨v, hv, hf⟩
    · exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hvs, hsc, hu])
    · exact DeadAt.ok1 (v := v) hd (by rw [hinst]; simp [H.stepInst, hvs, hsc, hv])
        (fitsIn_dstInt hdst hf)
  · subst hk
    simp only [EvmOp.arity, Option.map_some, Option.some.injEq] at har
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp har.symm
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hlen.trans har.symm)
    rcases evmH_keccak I st x y with hu | ⟨r, hr, hv⟩
    · exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hvs, hsc, hu])
    · exact DeadAt.ok1 (v := .int 256 r) hd (by rw [hinst]; simp [H.stepInst, hvs, hsc, hv])
        (fits_dstInt hdst hr)

theorem dead_keccakWords {ws : List Operand} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .base (.keccakWords ws)) (h : keccakWordsOk f.decls τ ws = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [keccakWordsOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hargs, hdst⟩ := h
  obtain ⟨vs, hvs, hsc, -⟩ := mapM_valOp (f := f) (structs := c.structs) (env := env) hargs
    (fun o ho => hx o (by rw [hinst]; exact ho))
  exact DeadAt.ok1 (v := .int 256 (keccakOfWords (vs.map st.uword)).toNat) hd
    (by rw [hinst]; simp [H.stepInst, hvs, hsc])
    (fits_dstInt hdst (uint256_toNat_lt _))

end dead

end Fe.Sonatina.Cfg.AdceH
