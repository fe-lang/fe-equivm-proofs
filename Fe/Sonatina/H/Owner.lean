import Fe.Sonatina.H.Inst
import Fe.EVM.Keeps
import Fe.EVM.Refine

/-!
# H's instructions keep every account

Lemma K (`Fe/EVM/Keeps.lean`) on the model library and on H.  `FeKeeps m`: every run of `m` that
goes on keeps every account of the world it starts from (`KeepsKeys`).  The model library's
operations change the account map only by EVMLean's message calls and creations
(`FeKeeps.messageCore`, `FeKeeps.createCore`: `theta_keeps`, `lambda_keeps`) and by the storage
writes of the running account (`storeWord`, `tstoreWord`), which insert only where the account is
present; the rest only read it.  `fe_keeps` proves `FeKeeps` of a computation built from these, as
`no_panic` does `NoPanic` (`Spill.lean`).

So every instruction of H that goes on keeps every account of the state it starts from
(`stepInst_owner`): only `liftFe` sets the world, and only `evmH` calls it.  In particular the
code owner's account exists after the instruction if it did before (`OwnerExists.of_keeps`).

The transient storage has the lemma persistent storage has in `slotWord_storeWord`: a load after a
store to the same slot reads the stored word where the code owner's account exists
(`tslotWord_tstoreWord`), with the model library's `tload` and `tstore` as these words
(`tload_exec`, `tstore_exec`; `sload_exec`, `sstore_exec` for persistent storage).

An instruction H gains costs one line here (`keeps_inst`, as `ext_inst` in `RunFacts.lean`).
-/

namespace Fe.EVM

open Ethereum Ethereum.EVM.Invariant

/-- The code owner's account exists after a change of the account map that keeps every account. -/
theorem OwnerExists.of_keeps {σ σ' : AccountMap} {I : ExecutionEnv} (h : KeepsKeys σ σ')
    (ho : OwnerExists σ I) : OwnerExists σ' I :=
  h.get ho

/-- Every run of `m` that goes on keeps every account of the world it starts from. -/
def FeKeeps {α : Type} (m : FeM α) : Prop :=
  ∀ (I : ExecutionEnv) (w w' : World) (a : α), m.exec I w = some (.ok (a, w')) →
    KeepsKeys w.accounts w'.accounts

namespace FeKeeps

variable {α β : Type}

theorem pure (a : α) : FeKeeps (Pure.pure a : FeM α) := by
  intro I w w' b h
  simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact .refl _

theorem get : FeKeeps (MonadState.get : FeM World) := by
  intro I w w' b h
  simp only [Fe.M.exec_get, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact .refl _

theorem read : FeKeeps (read : FeM ExecutionEnv) := by
  intro I w w' b h
  simp only [Fe.M.exec_read, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact .refl _

theorem fail (f : Exit World) : FeKeeps (Fe.M.fail f : FeM α) := by intro I w w' b h; simp at h

theorem diverge : FeKeeps (Fe.M.diverge : FeM α) := by intro I w w' b h; simp at h

theorem bind {x : FeM α} {k : α → FeM β} (hx : FeKeeps x) (hk : ∀ a, FeKeeps (k a)) :
    FeKeeps (x >>= k) := by
  intro I w w' b h
  rw [Fe.M.exec_bind] at h
  cases hr : x.exec I w with
  | none => rw [hr] at h; cases h
  | some r =>
    cases r with
    | error f => rw [hr] at h; cases h
    | ok p => rw [hr] at h; exact (hx I w p.2 p.1 hr).trans (hk p.1 I p.2 w' b h)

theorem map {x : FeM α} {f : α → β} (hx : FeKeeps x) : FeKeeps (f <$> x) := by
  rw [map_eq_pure_bind]
  exact bind hx fun _ => pure _

/-- The instance is implicit, so that applying the lemma unifies with the instance a
    conditional carries. -/
theorem ite {c : Prop} {inst : Decidable c} {x y : FeM α} (hx : FeKeeps x) (hy : FeKeeps y) :
    FeKeeps (@_root_.ite _ c inst x y) := by
  split <;> assumption

theorem dite {c : Prop} {inst : Decidable c} {x : c → FeM α} {y : ¬ c → FeM α}
    (hx : ∀ h, FeKeeps (x h)) (hy : ∀ h, FeKeeps (y h)) :
    FeKeeps (@_root_.dite _ c inst x y) := by
  split
  · exact hx _
  · exact hy _

end FeKeeps

theorem keeps_option (σ : AccountMap) (o : AccountAddress) (f : Account → Account) :
    KeepsKeys σ (σ.get? o |>.option σ fun acc => σ.insert o (f acc)) := by
  cases σ.get? o with
  | none => exact .refl σ
  | some acc => exact .insert _ _ _

theorem storeWord_keeps (o : AccountAddress) (σ : AccountMap) (k v : UInt256) :
    KeepsKeys σ (storeWord o σ k v) :=
  keeps_option σ o _

/-- The word at `slot` of the transient storage of the contract `I` runs. -/
def tslotWord (I : Env) (σ : AccountMap) (slot : UInt256) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.tstorage.getD slot ⟨0⟩)

/-- The account map after the contract at `owner` stores `val` at `slot` of its transient
    storage, dropped where it has no account.  A zero erases the slot, as the EVM does. -/
def tstoreWord (owner : AccountAddress) (σ : AccountMap) (slot val : UInt256) : AccountMap :=
  σ.get? owner |>.option σ fun acc => σ.insert owner (acc.updateTransientStorage slot val)

theorem tstoreWord_keeps (o : AccountAddress) (σ : AccountMap) (k v : UInt256) :
    KeepsKeys σ (tstoreWord o σ k v) :=
  keeps_option σ o _

/-- A transient store keeps the account it stores into. -/
theorem tstoreWord_owner {o : AccountAddress} {σ : AccountMap} {k v : UInt256}
    (h : ∃ acc, σ.get? o = some acc) : ∃ acc, (tstoreWord o σ k v).get? o = some acc :=
  tstoreWord_keeps o σ k v |>.get h

/-- A transient load after a transient store to the same slot reads the stored word, when the
    account map has an account at the code owner.  Without the account the store is dropped and
    the load reads 0. -/
theorem tslotWord_tstoreWord {I : Env} {σ : AccountMap} {k v : UInt256}
    (h : ∃ acc, σ.get? I.codeOwner = some acc) :
    tslotWord I (tstoreWord I.codeOwner σ k v) k = v := by
  obtain ⟨acc, ha⟩ := h
  simp only [tslotWord, tstoreWord, ha, Option.option, Std.ExtTreeMap.get?_eq_getElem?,
    Std.ExtTreeMap.getElem?_insert_self, Account.updateTransientStorage]
  split
  · next hv =>
    rw [Std.ExtTreeMap.getD_erase_self]
    exact (beq_iff_eq.mp hv).symm
  · rw [Std.ExtTreeMap.getD_insert_self]

theorem sload_exec (I : Env) (w : World) (k : UInt256) :
    (sload k).exec I w = some (.ok (slotWord I w.accounts k, w)) := by
  simp [sload]

theorem sstore_exec {I : Env} (hp : I.perm = true) (w : World) (k v : UInt256) :
    (sstore k v).exec I w =
      some (.ok ((), { w with accounts := storeWord I.codeOwner w.accounts k v })) := by
  simp [sstore, hp]

theorem tload_exec (I : Env) (w : World) (k : UInt256) :
    (tload k).exec I w = some (.ok (tslotWord I w.accounts k, w)) := by
  simp [tload, tslotWord]

theorem tstore_exec {I : Env} (hp : I.perm = true) (w : World) (k v : UInt256) :
    (tstore k v).exec I w =
      some (.ok ((), { w with accounts := tstoreWord I.codeOwner w.accounts k v })) := by
  simp [tstore, tstoreWord, hp]

theorem FeKeeps.next : FeKeeps next := by
  intro I w w' s h
  cases hf : w.feed with
  | nil => simp [Fe.EVM.next, hf] at h
  | cons s₀ rest =>
    simp [Fe.EVM.next, hf] at h
    obtain ⟨-, rfl⟩ := h
    exact .refl _

theorem FeKeeps.sstore (k v : UInt256) : FeKeeps (sstore k v) := by
  unfold Fe.EVM.sstore
  refine FeKeeps.bind FeKeeps.read fun env => FeKeeps.ite ?_ (FeKeeps.fail _)
  intro I w w' u h
  simp only [Fe.M.exec_modify, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact storeWord_keeps _ _ _ _

theorem FeKeeps.tstore (k v : UInt256) : FeKeeps (tstore k v) := by
  unfold Fe.EVM.tstore
  refine FeKeeps.bind FeKeeps.read fun env => FeKeeps.ite ?_ (FeKeeps.fail _)
  intro I w w' u h
  simp only [Fe.M.exec_modify, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact keeps_option _ _ _

theorem FeKeeps.emit (topics : Array UInt256) (data : ByteArray) : FeKeeps (emit topics data) := by
  unfold Fe.EVM.emit
  refine FeKeeps.bind FeKeeps.read fun env => FeKeeps.ite ?_ (FeKeeps.fail _)
  intro I w w' u h
  simp only [Fe.M.exec_modify, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact .refl _

/-- Prove `FeKeeps` of a computation built from binds, conditionals, matches and the model
    library's operations, its definitions unfolded first. -/
macro "fe_keeps" : tactic =>
  `(tactic| repeat' first
    | with_reducible exact FeKeeps.pure _
    | with_reducible exact FeKeeps.get
    | with_reducible exact FeKeeps.read
    | with_reducible exact FeKeeps.diverge
    | with_reducible exact FeKeeps.fail _
    | with_reducible exact FeKeeps.next
    | with_reducible exact FeKeeps.sstore _ _
    | with_reducible exact FeKeeps.tstore _ _
    | with_reducible refine FeKeeps.bind ?_ fun _ => ?_
    | with_reducible refine FeKeeps.map ?_
    | with_reducible refine FeKeeps.ite ?_ ?_
    | with_reducible refine FeKeeps.dite (fun _ => ?_) (fun _ => ?_)
    | split)

end Fe.EVM

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Ethereum.EVM.Invariant Fe Fe.EVM Fe.Sonatina

/-- The model library's message call keeps every account: the account map after it is `Θ`'s,
    or the one it started from when the call is not made. -/
theorem FeKeeps.messageCore (gasArg : UInt256) (source recipient t : AccountAddress)
    (value value' : UInt256) (input : ByteArray) (perm : Bool) :
    FeKeeps (messageCore gasArg source recipient t value value' input perm) := by
  intro I w w' r h
  cases hf : w.feed with
  | nil => simp [H.messageCore, Fe.EVM.next, hf] at h
  | cons s rest =>
    simp only [H.messageCore, Fe.EVM.next, hf, Fe.M.exec_bind, Fe.M.exec_read, Fe.M.exec_get,
      Fe.M.exec_set, Fe.M.exec_pure] at h
    split at h
    · simp at h
      rw [← h.2]
      exact ThetaCall.keeps rfl
    · simp at h
      rw [← h.2]
      exact .refl _

/-- The model library's creation keeps every account: the creator's nonce is an insert, and the
    account map after it is `Lambda`'s. -/
theorem FeKeeps.createCore (salt : Option ByteArray) (value : UInt256) (init : ByteArray) :
    FeKeeps (createCore salt value init) := by
  intro I w w' r h
  unfold H.createCore at h
  simp only [Fe.M.exec_bind, Fe.M.exec_read] at h
  by_cases hp : I.perm = false
  · simp [hp] at h
  by_cases hl : init.size > 49152
  · simp [hp, hl] at h
  simp only [hp, hl, Bool.true_eq_false, ite_false] at h
  cases hf : w.feed with
  | nil => simp [Fe.EVM.next, hf] at h
  | cons s rest =>
    simp only [Fe.EVM.next, hf, Fe.M.exec_bind, Fe.M.exec_get, Fe.M.exec_set,
      Fe.M.exec_pure] at h
    split at h
    · simp at h
      rw [← h.2]
      exact (KeepsKeys.insert _ _ _).trans (LambdaCall.keeps rfl)
    · simp at h
      rw [← h.2]
      exact .refl _

/-- An EVM operation of the model library that touches no memory keeps every account: only
    `sstore` and `tstore` change the account map, by an insert where the account is present. -/
theorem FeKeeps.evmRun {op : EvmOp} (hm : op.memFree = true) (args : List UInt256) :
    FeKeeps (op.run args) := by
  revert hm
  unfold EvmOp.run
  split <;> intro hm <;> simp only [Fe.EVM.selfAddress, Fe.EVM.balance, Fe.EVM.origin,
    Fe.EVM.caller, Fe.EVM.callvalue, Fe.EVM.calldataload, Fe.EVM.calldatasize,
    Fe.EVM.calldatacopy, Fe.EVM.codesize, Fe.EVM.codecopy, Fe.EVM.gasprice, Fe.EVM.extcodesize,
    Fe.EVM.extcodehash, Fe.EVM.extcodecopy, Fe.EVM.returndatasize, Fe.EVM.returndatacopy,
    Fe.EVM.blockhash, Fe.EVM.coinbase, Fe.EVM.timestamp, Fe.EVM.blockNumber,
    Fe.EVM.prevrandao, Fe.EVM.gaslimit, Fe.EVM.chainid, Fe.EVM.selfbalance, Fe.EVM.basefee,
    Fe.EVM.blobhash, Fe.EVM.blobbasefee, Fe.EVM.gas, Fe.EVM.cload, Fe.EVM.mload,
    Fe.EVM.mstore, Fe.EVM.sload, Fe.EVM.tload, Fe.EVM.keccak256, mcopyIR, Fe.EVM.mcopy,
    Fe.EVM.mstore8, Fe.EVM.logData, Fe.EVM.create, Fe.EVM.create2, Fe.EVM.call,
    Fe.EVM.staticcall, Fe.EVM.delegatecall, callcode, stuck] <;> fe_keeps
  all_goals simp [EvmOp.memFree] at hm

/-- An instruction's result keeps every account: it is not a state, or the state's account map
    has every account of `st`'s. -/
def IRes.Keeps : IRes → State → Prop
  | .ok _ st₁, st => KeepsKeys st.world.accounts st₁.world.accounts
  | _, _ => True

theorem keeps_write (st : State) (r : Range) (cs : List MByte) :
    KeepsKeys st.world.accounts (st.write r cs).world.accounts :=
  .of_eq (by cases r <;> rfl)

theorem keeps_writeBytes (st : State) (r : Range) (bs : ByteArray) :
    KeepsKeys st.world.accounts (st.writeBytes r bs).world.accounts :=
  keeps_write st r _

theorem liftFe_keeps {α : Type} {I : ExecutionEnv} {st : State} {m : FeM α}
    {k : α → State → IRes} (hm : FeKeeps m)
    (hk : ∀ a w, KeepsKeys st.world.accounts w.accounts → (k a { st with world := w }).Keeps st) :
    (liftFe I st m k).Keeps st := by
  unfold liftFe
  split
  · trivial
  · trivial
  · next a w h => exact hk a w (hm I st.world w a h)

theorem callH_keeps {I : ExecutionEnv} {st : State} {ar : Range} {al : Nat} {rr : Range}
    {rl : UInt256} {fe : ByteArray → FeM (UInt256 × ByteArray)} (hfe : ∀ input, FeKeeps (fe input)) :
    (callH I st ar al rr rl fe).Keeps st := by
  unfold callH
  split
  · trivial
  · exact liftFe_keeps (hfe _) fun _ w hw => hw.trans (keeps_writeBytes { st with world := w } _ _)

/-- The leaves of `keeps_ires`: what closes a goal without splitting it. -/
macro "keeps_leaf" : tactic => `(tactic| first
  | exact trivial
  | (simp only [IRes.Keeps]; done)
  | exact KeepsKeys.refl _
  | exact keeps_write _ _ _
  | exact keeps_writeBytes _ _ _
  | assumption)

theorem evmH_keeps (I : ExecutionEnv) (st : State) (op : EvmOp) (args : List Val) :
    (evmH I st op args).Keeps st := by
  unfold evmH
  dsimp only
  repeat' first
    | keeps_leaf
    | exact callH_keeps fun _ => FeKeeps.bind FeKeeps.read fun _ => FeKeeps.messageCore _ _ _ _ _ _ _ _
    | refine liftFe_keeps (FeKeeps.evmRun (by assumption) _) fun _ _ _ => ?_
    | refine liftFe_keeps (FeKeeps.emit _ _) fun _ _ _ => ?_
    | refine liftFe_keeps (FeKeeps.createCore _ _ _) fun _ _ _ => ?_
    | split

/-- Prove `(stepInst ..).Keeps st`: split the matches and close each leaf. -/
macro "keeps_ires" : tactic => `(tactic| repeat' first
  | exact evmH_keeps _ _ _ _
  | keeps_leaf
  | split)

/-- Prove `(stepInst c I env st (constructor ..)).Keeps st`: unfold the match on the instruction,
    then `keeps_ires`.  One lemma per constructor keeps each under the default heartbeat limit. -/
macro "keeps_inst" : tactic => `(tactic| (unfold stepInst; dsimp only; keeps_ires))

theorem stepInst_keeps_bin (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (bop : BinOp) (a b : Operand) :
    (stepInst c I env st (.base (.bin bop a b))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_cmp (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (cop : CmpOp) (a b : Operand) :
    (stepInst c I env st (.base (.cmp cop a b))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_isZero (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.isZero a))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_not (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.not a))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_neg (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.neg a))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_clz (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.clz a))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_ctz (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.ctz a))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_ovf (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (oop : OvfOp) (a b : Operand) :
    (stepInst c I env st (.base (.ovf oop a b))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_sat (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (sop : SatOp) (a b : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.sat sop a b ty))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_cast (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (cop : CastOp) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.cast cop a ty))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_select (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (cnd a b : Operand) :
    (stepInst c I env st (.base (.select cnd a b))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_evm (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (eop : EvmOp) (args : List Operand) :
    (stepInst c I env st (.base (.evm eop args))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_mload (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.mload a ty))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_mstore (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a v : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.mstore a v ty))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_memzero (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (d l : Operand) :
    (stepInst c I env st (.base (.memzero d l))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_malloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.malloc a))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_alloca (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) :
    (stepInst c I env st (.base (.alloca ty))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_symAddr (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (s : String) :
    (stepInst c I env st (.base (.symAddr s))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_symSize (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (s : String) :
    (stepInst c I env st (.base (.symSize s))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_funcPtr (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (f : String) :
    (stepInst c I env st (.base (.funcPtr f))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_blackBox (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.blackBox a))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_insertValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a b d : Operand) :
    (stepInst c I env st (.base (.insertValue a b d))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_extractValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a b : Operand) :
    (stepInst c I env st (.base (.extractValue a b))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_keccakWords (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ws : List Operand) :
    (stepInst c I env st (.base (.keccakWords ws))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_call (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (g : String) (args : List Operand) :
    (stepInst c I env st (.base (.call g args))).Keeps st := by
  keeps_inst

theorem stepInst_keeps_gep (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.gep baseTy base idxs)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_mloadBytes (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a l : Operand) :
    (stepInst c I env st (.mloadBytes a l)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_truncNuw (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.truncNuw a ty)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_aggMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (args : List AggArg) :
    (stepInst c I env st (.aggMake ty args)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_extractConst (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) (idx : Nat) :
    (stepInst c I env st (.extractConst a idx)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_enumMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (name : String)
    (variant : Nat) (args : List AggArg) :
    (stepInst c I env st (.enumMake name variant args)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_enumTag (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.enumTag a)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_enumIsVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand)
    (variant : Nat) : (stepInst c I env st (.enumIsVariant a variant)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_enumAssertVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand)
    (variant : Nat) : (stepInst c I env st (.enumAssertVariant a variant)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_enumGetTag (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (name : String)
    (obj : Operand) : (stepInst c I env st (.enumGetTag name obj)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_enumAssertVariantRef (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State)
    (name : String) (obj : Operand) (variant : Nat) :
    (stepInst c I env st (.enumAssertVariantRef name obj variant)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_enumProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (name : String)
    (obj : Operand) (variant idx : Nat) : (stepInst c I env st (.enumProj name obj variant idx)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_enumExtract (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand)
    (variant idx : Nat) : (stepInst c I env st (.enumExtract a variant idx)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_divOvf (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (dop : DivOvfOp) (a b : Operand) :
    (stepInst c I env st (.divOvf dop a b)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_bswap (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.bswap a)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_objAlloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) :
    (stepInst c I env st (.objAlloc ty)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_objProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.objProj baseTy base idxs)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_objIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base idx : Operand) :
    (stepInst c I env st (.objIndex baseTy base idx)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_objLoad (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj : Operand) :
    (stepInst c I env st (.objLoad ty obj)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_objStore (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj val : Operand) :
    (stepInst c I env st (.objStore ty obj val)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_objStoreV (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj val : Operand) :
    (stepInst c I env st (.objStoreV ty obj val)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_objMaterializeStack (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj : Operand) :
    (stepInst c I env st (.objMaterializeStack ty obj)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_constRef (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (g : String) :
    (stepInst c I env st (.constRef ty g)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_constProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.constProj baseTy base idxs)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_constIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base idx : Operand) :
    (stepInst c I env st (.constIndex baseTy base idx)).Keeps st := by
  keeps_inst

theorem stepInst_keeps_constLoad (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (ref : Operand) :
    (stepInst c I env st (.constLoad ty ref)).Keeps st := by
  keeps_inst

theorem stepInst_keeps (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (i : HInst) :
    (stepInst c I env st i).Keeps st := by
  match i with
  | .base i =>
    match i with
    | .bin .. => exact stepInst_keeps_bin c I env st _ _ _
    | .cmp .. => exact stepInst_keeps_cmp c I env st _ _ _
    | .isZero .. => exact stepInst_keeps_isZero c I env st _
    | .not .. => exact stepInst_keeps_not c I env st _
    | .neg .. => exact stepInst_keeps_neg c I env st _
    | .clz .. => exact stepInst_keeps_clz c I env st _
    | .ctz .. => exact stepInst_keeps_ctz c I env st _
    | .ovf .. => exact stepInst_keeps_ovf c I env st _ _ _
    | .sat .. => exact stepInst_keeps_sat c I env st _ _ _ _
    | .cast .. => exact stepInst_keeps_cast c I env st _ _ _
    | .select .. => exact stepInst_keeps_select c I env st _ _ _
    | .evm .. => exact stepInst_keeps_evm c I env st _ _
    | .mload .. => exact stepInst_keeps_mload c I env st _ _
    | .mstore .. => exact stepInst_keeps_mstore c I env st _ _ _
    | .memzero .. => exact stepInst_keeps_memzero c I env st _ _
    | .malloc .. => exact stepInst_keeps_malloc c I env st _
    | .alloca .. => exact stepInst_keeps_alloca c I env st _
    | .symAddr .. => exact stepInst_keeps_symAddr c I env st _
    | .symSize .. => exact stepInst_keeps_symSize c I env st _
    | .funcPtr .. => exact stepInst_keeps_funcPtr c I env st _
    | .blackBox .. => exact stepInst_keeps_blackBox c I env st _
    | .insertValue .. => exact stepInst_keeps_insertValue c I env st _ _ _
    | .extractValue .. => exact stepInst_keeps_extractValue c I env st _ _
    | .keccakWords .. => exact stepInst_keeps_keccakWords c I env st _
    | .call .. => exact stepInst_keeps_call c I env st _ _
  | .gep .. => exact stepInst_keeps_gep c I env st _ _ _
  | .mloadBytes .. => exact stepInst_keeps_mloadBytes c I env st _ _
  | .truncNuw .. => exact stepInst_keeps_truncNuw c I env st _ _
  | .aggMake .. => exact stepInst_keeps_aggMake c I env st _ _
  | .extractConst .. => exact stepInst_keeps_extractConst c I env st _ _
  | .enumMake .. => exact stepInst_keeps_enumMake c I env st _ _ _
  | .enumTag .. => exact stepInst_keeps_enumTag c I env st _
  | .enumIsVariant .. => exact stepInst_keeps_enumIsVariant c I env st _ _
  | .enumAssertVariant .. => exact stepInst_keeps_enumAssertVariant c I env st _ _
  | .enumExtract .. => exact stepInst_keeps_enumExtract c I env st _ _ _
  | .enumGetTag .. => exact stepInst_keeps_enumGetTag c I env st _ _
  | .enumAssertVariantRef .. => exact stepInst_keeps_enumAssertVariantRef c I env st _ _ _
  | .enumProj .. => exact stepInst_keeps_enumProj c I env st _ _ _ _
  | .divOvf .. => exact stepInst_keeps_divOvf c I env st _ _ _
  | .bswap .. => exact stepInst_keeps_bswap c I env st _
  | .objAlloc .. => exact stepInst_keeps_objAlloc c I env st _
  | .objProj .. => exact stepInst_keeps_objProj c I env st _ _ _
  | .objIndex .. => exact stepInst_keeps_objIndex c I env st _ _ _
  | .objLoad .. => exact stepInst_keeps_objLoad c I env st _ _
  | .objStore .. => exact stepInst_keeps_objStore c I env st _ _ _
  | .objStoreV .. => exact stepInst_keeps_objStoreV c I env st _ _ _
  | .objMaterializeStack .. => exact stepInst_keeps_objMaterializeStack c I env st _ _
  | .constRef .. => exact stepInst_keeps_constRef c I env st _ _
  | .constProj .. => exact stepInst_keeps_constProj c I env st _ _ _
  | .constIndex .. => exact stepInst_keeps_constIndex c I env st _ _ _
  | .constLoad .. => exact stepInst_keeps_constLoad c I env st _ _


/-- An instruction of H that goes on keeps every account of the state it starts from. -/
theorem stepInst_owner {c : Ctx} {I : ExecutionEnv} {env : HEnv} {st st' : State} {i : HInst}
    {vals : List Val} (h : stepInst c I env st i = .ok vals st') :
    KeepsKeys st.world.accounts st'.world.accounts := by
  have := stepInst_keeps c I env st i
  rw [h] at this
  exact this

end Fe.Sonatina.H
