import Fe.Sem.Theory.HostCodec
import Fe.EVM.SpecHost
import Fe.Sonatina.H.Owner

/-!
# The EVM host has the storage laws

`specHost_storageLaws`: the host of the end-to-end theorems (`specHost`) satisfies fe-spec's
`StorageLaws` in every world where the running contract has an account, so the theorems of
`ProgramOk.lean` that assume the laws of a host hold of it.
-/

namespace Fe.Link2.ProgramOk

open Ethereum Fe.EVM Fe.Sem Fe.Sonatina.H

/-- The running contract has an account. -/
def HasAccount (I : Env) (w : World) : Prop := ∃ acc, w.accounts.get? I.codeOwner = some acc

theorem ofNat_toNat (a : Nat) : (UInt256.ofNat a).toNat = a % 2 ^ 256 := rfl

theorem ofNat_ne {a b : Nat} (h : a % 2 ^ 256 ≠ b % 2 ^ 256) : UInt256.ofNat a ≠ UInt256.ofNat b := by
  intro e
  have := congrArg UInt256.toNat e
  rw [ofNat_toNat, ofNat_toNat] at this
  exact h this

theorem slotWord_storeWord_ne {I : Env} {m : AccountMap} {k k' v : UInt256} (h : k' ≠ k) :
    slotWord I (storeWord I.codeOwner m k v) k' = slotWord I m k' := by
  unfold slotWord storeWord
  cases ha : m.get? I.codeOwner with
  | none => simp only [Option.option, ha]
  | some acc =>
    simp only [Option.option, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self]
    split
    · simp [Std.ExtTreeMap.getD_erase, Ne.symm h]
    · simp [Std.ExtTreeMap.getD_insert, Ne.symm h]

theorem tslotWord_tstoreWord_ne {I : Env} {m : AccountMap} {k k' v : UInt256} (h : k' ≠ k) :
    tslotWord I (tstoreWord I.codeOwner m k v) k' = tslotWord I m k' := by
  unfold tslotWord tstoreWord
  cases ha : m.get? I.codeOwner with
  | none => simp only [Option.option, ha]
  | some acc =>
    simp only [Option.option, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self,
      Account.updateTransientStorage]
    split
    · simp [Std.ExtTreeMap.getD_erase, Ne.symm h]
    · simp [Std.ExtTreeMap.getD_insert, Ne.symm h]

theorem tslotWord_storeWord {I : Env} {m : AccountMap} {k k' v : UInt256} :
    tslotWord I (storeWord I.codeOwner m k v) k' = tslotWord I m k' := by
  unfold tslotWord storeWord
  cases ha : m.get? I.codeOwner with
  | none => simp only [Option.option, ha]
  | some acc =>
    simp only [Option.option, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self]
    split <;> rfl

theorem slotWord_tstoreWord {I : Env} {m : AccountMap} {k k' v : UInt256} :
    slotWord I (tstoreWord I.codeOwner m k v) k' = slotWord I m k' := by
  unfold slotWord tstoreWord
  cases ha : m.get? I.codeOwner with
  | none => simp only [Option.option, ha]
  | some acc =>
    simp only [Option.option, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self,
      Account.updateTransientStorage]
    split <;> rfl

section
variable (n : Nat) (c : List (String × ByteArray)) (I : Env) (w w' : World)

theorem run_sload (k x : Nat) : runM ((specHost n c).sload k) I w = some (.ok (x, w')) ↔
    x = (slotWord I w.accounts (.ofNat k)).toNat ∧ w' = w := by
  have : runM ((specHost n c).sload k) I w = some (.ok ((slotWord I w.accounts (.ofNat k)).toNat, w)) := rfl
  rw [this]
  simp [eq_comm]

theorem run_tload (k x : Nat) : runM ((specHost n c).tload k) I w = some (.ok (x, w')) ↔
    x = (tslotWord I w.accounts (.ofNat k)).toNat ∧ w' = w := by
  have : runM ((specHost n c).tload k) I w = some (.ok ((tslotWord I w.accounts (.ofNat k)).toNat, w)) := rfl
  rw [this]
  simp [eq_comm]

theorem run_sstore (k v : Nat) (h : runM ((specHost n c).sstore k v) I w = some (.ok ((), w'))) :
    w' = { w with accounts := storeWord I.codeOwner w.accounts (.ofNat k) (.ofNat v) } := by
  change (sstore (.ofNat k) (.ofNat v)).exec I w = _ at h
  rw [exec_sstore] at h
  split at h <;> simp at h
  exact h.symm

theorem run_tstore (k v : Nat) (h : runM ((specHost n c).tstore k v) I w = some (.ok ((), w'))) :
    w' = { w with accounts := tstoreWord I.codeOwner w.accounts (.ofNat k) (.ofNat v) } := by
  change (tstore (.ofNat k) (.ofNat v)).exec I w = _ at h
  cases hp : I.perm with
  | true => rw [tstore_exec hp] at h; simp at h; exact h.symm
  | false => simp [tstore, hp] at h

end

/-- `specHost` has the storage laws in the worlds where the running contract has an account. -/
theorem specHost_storageLaws (n : Nat) (c : List (String × ByteArray)) :
    StorageLaws (specHost n c) HasAccount where
  sstore_valid k v I w w' hv h := by rw [run_sstore _ _ _ _ _ _ _ h]; exact storeWord_owner hv
  tstore_valid k v I w w' hv h := by rw [run_tstore _ _ _ _ _ _ _ h]; exact tstoreWord_owner hv
  sload_lt k I w x w' _ h := by rw [((run_sload ..).1 h).1]; exact (UInt256.val _).isLt
  tload_lt k I w x w' _ h := by rw [((run_tload ..).1 h).1]; exact (UInt256.val _).isLt
  sload_pure k I w x w' _ h := ((run_sload ..).1 h).2
  tload_pure k I w x w' _ h := ((run_tload ..).1 h).2
  sload_sstore k v I w w' hv h := by
    rw [run_sload, run_sstore _ _ _ _ _ _ _ h]
    exact ⟨by rw [slotWord_storeWord hv, ofNat_toNat], rfl⟩
  tload_tstore k v I w w' hv h := by
    rw [run_tload, run_tstore _ _ _ _ _ _ _ h]
    exact ⟨by rw [tslotWord_tstoreWord hv, ofNat_toNat], rfl⟩
  sload_sstore_ne k k' v I w w' x _ hne h hl := by
    rw [run_sload] at hl ⊢
    rw [run_sstore _ _ _ _ _ _ _ h]
    exact ⟨by rw [slotWord_storeWord_ne (ofNat_ne hne)]; exact hl.1, rfl⟩
  tload_tstore_ne k k' v I w w' x _ hne h hl := by
    rw [run_tload] at hl ⊢
    rw [run_tstore _ _ _ _ _ _ _ h]
    exact ⟨by rw [tslotWord_tstoreWord_ne (ofNat_ne hne)]; exact hl.1, rfl⟩
  tload_sstore k k' v I w w' x _ h hl := by
    rw [run_tload] at hl ⊢
    rw [run_sstore _ _ _ _ _ _ _ h]
    exact ⟨by rw [tslotWord_storeWord]; exact hl.1, rfl⟩
  sload_tstore k k' v I w w' x _ h hl := by
    rw [run_sload] at hl ⊢
    rw [run_tstore _ _ _ _ _ _ _ h]
    exact ⟨by rw [slotWord_tstoreWord]; exact hl.1, rfl⟩

end Fe.Link2.ProgramOk
