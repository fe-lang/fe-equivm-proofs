import Fe.Sonatina.Term.Words
import Fe.Sonatina.CheckEvent

/-!
# One step of the bytes, given its gas

`Goes` and `Halts` say what the step from a state does if it has the gas, one lemma for each kind of opcode
`Term.exec` follows, each from EVMLean's `step_*` lemma.  `exec_sound` (`Term/Sound.lean`) puts them together.
-/

namespace Fe.Sonatina.Term

open Ethereum Ethereum.EVM Fe.Sonatina.Check GasConstants

/-- An error that is neither out of gas nor out of stack. -/
def Own (e : ExecutionException) : Prop := e ≠ .OutOfGass ∧ e ≠ .StackOverflow

/-- Given the `c` gas of one instruction, the fee of growing active memory to `aw` words and room for one more word on
    the stack, the step from `s` goes on at `pc` with a stack that has `stk` and the memory `mem`, having spent no more
    than that, or ends with an error that is neither out of gas nor out of stack. -/
def Goes (s : State) (c : Nat) (pc : UInt256) (stk : List UInt256 → Prop) (mem : ByteArray) (aw : Nat) : Prop :=
  c + memCost aw ≤ s.machineState.gasAvailable.toNat + memCost s.machineState.activeWords.toNat →
  s.machineState.stack.length < 1024 →
  (∃ e, Xstep (D_J s.executionEnv.code 0) s = .error e ∧ Own e) ∨
  ∃ s', Xstep (D_J s.executionEnv.code 0) s = .ok (s', none) ∧ s'.executionEnv = s.executionEnv ∧
    s'.machineState.pc = pc ∧ stk s'.machineState.stack ∧ s'.machineState.memory = mem ∧
    s'.machineState.activeWords.toNat = aw ∧
    s.machineState.gasAvailable.toNat + memCost s.machineState.activeWords.toNat ≤
      s'.machineState.gasAvailable.toNat + memCost aw + c

theorem exp_log (b : UInt256) : Nat.log 256 b.toNat ≤ 31 := by
  have h : Nat.log 256 b.toNat < 32 := by
    apply Nat.log_lt_of_lt_pow'
    · decide
    · exact toNat_lt b
  omega

set_option hygiene false in
/-- `Goes` from the step lemma `l` of EVMLean, for an opcode that leaves memory alone, the stack given by `hs`. -/
local macro "goes_from " l:term:max : tactic => `(tactic| (
    intro hg hh
    have h := $l
    simp only [hs, List.length_cons, Gbase, Gverylow, Glow, Gmid, Ghigh, Gjumpdest, Gblockhash, Gexp,
      Gexpbyte, HASH_OPCODE_GAS, Ctload, Gwarmaccess] at h hh
    split_ifs at h <;> first
      | (exfalso; omega)
      | exact .inl ⟨_, h, nofun, nofun⟩
      | exact .inr ⟨_, h, rfl, rfl, by first | rfl | exact ⟨_, rfl⟩, rfl, rfl,
          by simp only [Sat256.subNat_toNat]; omega⟩))

/-- A pure opcode pushes the word `opEval` gives. -/
theorem pure_goes {s : State} {op : Operation} {n c : Nat} (hp : pureInfo op = some (n, c))
    (hdec : decode s.executionEnv.code s.machineState.pc = some (op, none))
    (hn : n ≤ s.machineState.stack.length) :
    ∃ r, opEval s.executionEnv op (s.machineState.stack.take n) = some r ∧
      Goes s c (s.machineState.pc + ⟨1⟩) (· = r :: s.machineState.stack.drop n) s.machineState.memory
        s.machineState.activeWords.toNat := by
  rcases hs : s.machineState.stack with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;>
  unfold pureInfo at hp <;> split at hp <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hp <;>
    obtain ⟨rfl, rfl⟩ := hp <;>
    simp only [hs, List.length_cons, List.length_nil, Nat.reduceLeDiff] at hn <;>
    try omega
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals first
    | goes_from (step_add s hdec)
    | goes_from (step_sub s hdec)
    | goes_from (step_mul s hdec)
    | goes_from (step_div s hdec)
    | goes_from (step_sdiv s hdec)
    | goes_from (step_mod s hdec)
    | goes_from (step_smod s hdec)
    | goes_from (step_addmod s hdec)
    | goes_from (step_mulmod s hdec)
    | goes_from (step_signextend s hdec)
    | goes_from (step_lt s hdec)
    | goes_from (step_gt s hdec)
    | goes_from (step_slt s hdec)
    | goes_from (step_sgt s hdec)
    | goes_from (step_eq s hdec)
    | goes_from (step_iszero s hdec)
    | goes_from (step_and s hdec)
    | goes_from (step_or s hdec)
    | goes_from (step_xor s hdec)
    | goes_from (step_not s hdec)
    | goes_from (step_byte s hdec)
    | goes_from (step_shl s hdec)
    | goes_from (step_shr s hdec)
    | goes_from (step_sar s hdec)
    | goes_from (step_address s hdec)
    | goes_from (step_origin s hdec)
    | goes_from (step_caller s hdec)
    | goes_from (step_callvalue s hdec)
    | goes_from (step_calldataload s hdec)
    | goes_from (step_calldatasize s hdec)
    | goes_from (step_chainid s hdec)
    | goes_from (step_timestamp s hdec)
    | goes_from (step_number s hdec)
    | goes_from (step_gaslimit s hdec)
    | goes_from (step_basefee s hdec)
    | goes_from (step_coinbase s hdec)
    | goes_from (step_prevrandao s hdec)
    | (have hx := exp_log y
       goes_from (step_exp s hdec))

/-! ## Reads -/

theorem caccess_le (a : AccountAddress) (A : Substate) : Caccess a A ≤ 2600 := by
  unfold Caccess; split_ifs <;> decide

theorem csload_le (stk : List UInt256) (A : Substate) (I : ExecutionEnv) : Csload stk A I ≤ 2100 := by
  unfold Csload; split_ifs <;> decide

theorem csstore_le (s : State) : Csstore s ≤ 22100 := by
  unfold Csstore
  dsimp only
  refine Nat.add_le_add (b := 2100) (d := 20000) ?_ ?_
  · split_ifs <;> decide
  · split_ifs <;> decide

/-- Before Osaka `CLZ` is an invalid instruction. -/
theorem clz_cancun {s : State} {a : UInt256} {t : List UInt256}
    (hdec : decode s.executionEnv.code s.machineState.pc = some (.CLZ, none))
    (hf : s.executionEnv.header.fork = .Cancun) (hs : s.machineState.stack = a :: t)
    (hg : 5 ≤ s.machineState.gasAvailable.toNat) (hh : t.length + 1 < 1024) :
    Xstep (D_J s.executionEnv.code 0) s = .error .InvalidInstruction := by
  have h1 : ¬ s.machineState.gasAvailable.toNat < Glow := by simp only [Glow]; omega
  have h2 : ¬ 1024 < t.length + 1 := by omega
  simp [Xstep, Z, δ, hdec, hs, memoryExpansionCost, memoryExpansionCost.μᵢ', C', InstructionGasGroups.Wcopy,
    InstructionGasGroups.Wextaccount, InstructionGasGroups.Wzero, InstructionGasGroups.Wbase,
    InstructionGasGroups.Wverylow, InstructionGasGroups.Wverylow.pushInstrsWithoutZero,
    InstructionGasGroups.Wverylow.dupInstrs, InstructionGasGroups.Wverylow.swapInstrs, InstructionGasGroups.Wlow,
    h1, h2, α, Operation.isCreate]
  unfold step
  simp [hf]
  rfl

/-- An opcode that reads the state, the gas or the block pushes some word. -/
theorem read_goes {s : State} {op : Operation} {n c : Nat} (hp : readInfo op = some (n, c))
    (hdec : decode s.executionEnv.code s.machineState.pc = some (op, none))
    (hn : n ≤ s.machineState.stack.length) :
    Goes s c (s.machineState.pc + ⟨1⟩) (fun l => ∃ r, l = r :: s.machineState.stack.drop n) s.machineState.memory
      s.machineState.activeWords.toNat := by
  rcases hs : s.machineState.stack with _ | ⟨x, t⟩ <;>
  unfold readInfo at hp <;> split at hp <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hp <;>
    obtain ⟨rfl, rfl⟩ := hp <;>
    simp only [hs, List.length_cons, List.length_nil, Nat.reduceLeDiff] at hn <;>
    try omega
  all_goals first
    | goes_from (step_gasprice s hdec)
    | goes_from (step_returndatasize s hdec)
    | goes_from (step_blobbasefee s hdec)
    | goes_from (step_pc s hdec)
    | goes_from (step_msize s hdec)
    | goes_from (step_gas s hdec)
    | goes_from (step_selfbalance s hdec)
    | goes_from (step_blobhash s hdec)
    | goes_from (step_blockhash s hdec)
    | goes_from (step_tload s hdec)
    | (have hx := caccess_le (AccountAddress.ofUInt256 x) s.substate
       first
       | goes_from (step_balance s hdec)
       | goes_from (step_extcodesize s hdec)
       | goes_from (step_extcodehash s hdec))
    | (have hx := csload_le (x :: t) s.substate s.executionEnv
       goes_from (step_sload s hdec))
    | (cases hf : s.executionEnv.header.fork with
       | Osaka => goes_from (step_clz s hdec hf)
       | Cancun =>
         intro hg hh
         rw [hs, List.length_cons] at hh
         exact .inl ⟨_, clz_cancun hdec hf hs (by omega) hh, nofun, nofun⟩)

/-! ## Memory -/

theorem memCost_mono {a b : Nat} (h : a ≤ b) : memCost a ≤ memCost b := by
  have := Nat.mul_le_mul h h
  have := Nat.div_le_div_right (c := 512) this
  unfold memCost; omega

/-- The fee of growing active memory to `w` words. -/
theorem memExp {s : State} {op : Operation} {w : Nat}
    (h : memoryExpansionCost.μᵢ' s op = UInt256.ofNat w) (hw : w < UInt256.size) :
    memoryExpansionCost s op = memCost w - memCost s.machineState.activeWords.toNat := by
  unfold memoryExpansionCost
  rw [h]
  show memCost (UInt256.ofNat w).toNat - _ = _
  rw [toNat_ofNat_lt hw]
  rfl

/-- `M` with the cap: no access within the cap passes it. -/
theorem M_le {aw off len w : Nat} (ha : aw ≤ w) (h : len = 0 ∨ off + len ≤ 32 * w) : MachineState.M aw off len ≤ w := by
  unfold MachineState.M
  split
  · exact ha
  · next h0 =>
    rcases h with h | h
    · exact absurd h h0
    · simp only [max_le_iff]; omega

theorem le_M (aw off len : Nat) : aw ≤ MachineState.M aw off len := by
  unfold MachineState.M
  split
  · exact le_rfl
  · exact le_max_left _ _

set_option hygiene false in
/-- `Goes` from the step lemma `l` of EVMLean, for an opcode that touches `len` bytes of memory at `off`, the stack
    given by `hs`, `hM` the bound on the active memory after it. -/
local macro "goes_mem " l:ident op:term:max off:term:max len:term:max : tactic => `(tactic| (
    intro hg hh
    have hle := memCost_mono (le_M s.machineState.activeWords.toNat $off $len)
    have hm : memoryExpansionCost s $op = _ := memExp (by simp only [memoryExpansionCost.μᵢ', hs]; rfl) hM
    have h := $l s hdec
    simp only [hs, hm, mloadValue, List.length_cons, Gverylow, Gcopy, Gkeccak256, Gkeccak256word, Glog, Glogdata,
      Glogtopic, Sat256.subNat_toNat] at h hh
    split_ifs at h <;> first
      | (exfalso; omega)
      | exact .inl ⟨_, h, nofun, nofun⟩
      | exact .inr ⟨_, h, rfl, rfl, by first | rfl | exact ⟨_, rfl⟩, rfl, toNat_ofNat_lt hM,
          by simp only [Sat256.subNat_toNat]; omega⟩))

section memory

variable {s : State} {a b c : UInt256} {t : List UInt256}

theorem mload_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.MLOAD, none))
    (hs : s.machineState.stack = a :: t)
    (hM : MachineState.M s.machineState.activeWords.toNat a.toNat 32 < UInt256.size) :
    Goes s 3 (s.machineState.pc + ⟨1⟩)
      (· = uInt256OfByteArray (s.machineState.memory.readWithPadding a.toNat 32) :: t) s.machineState.memory
      (MachineState.M s.machineState.activeWords.toNat a.toNat 32) := by
  goes_mem step_mload .MLOAD a.toNat 32

theorem mstore_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.MSTORE, none))
    (hs : s.machineState.stack = a :: b :: t)
    (hM : MachineState.M s.machineState.activeWords.toNat a.toNat 32 < UInt256.size) :
    Goes s 3 (s.machineState.pc + ⟨1⟩) (· = t) (b.toByteArray.write 0 s.machineState.memory a.toNat 32)
      (MachineState.M s.machineState.activeWords.toNat a.toNat 32) := by
  goes_mem step_mstore .MSTORE a.toNat 32

theorem mstore8_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.MSTORE8, none))
    (hs : s.machineState.stack = a :: b :: t)
    (hM : MachineState.M s.machineState.activeWords.toNat a.toNat 1 < UInt256.size) :
    Goes s 3 (s.machineState.pc + ⟨1⟩) (· = t)
      ((⟨#[UInt8.ofNat b.toNat]⟩ : ByteArray).write 0 s.machineState.memory a.toNat 1)
      (MachineState.M s.machineState.activeWords.toNat a.toNat 1) := by
  goes_mem step_mstore8 .MSTORE8 a.toNat 1

theorem keccak_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.KECCAK256, none))
    (hs : s.machineState.stack = a :: b :: t)
    (hM : MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat < UInt256.size) :
    Goes s (30 + 6 * ((b.toNat + 31) / 32)) (s.machineState.pc + ⟨1⟩) (fun l => ∃ r, l = r :: t)
      s.machineState.memory (MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat) := by
  goes_mem step_keccak .KECCAK256 a.toNat b.toNat

theorem calldatacopy_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.CALLDATACOPY, none))
    (hs : s.machineState.stack = a :: b :: c :: t)
    (hM : MachineState.M s.machineState.activeWords.toNat a.toNat c.toNat < UInt256.size) :
    Goes s (3 + 3 * ((c.toNat + 31) / 32)) (s.machineState.pc + ⟨1⟩) (· = t)
      (s.executionEnv.calldata.write b.toNat s.machineState.memory a.toNat c.toNat)
      (MachineState.M s.machineState.activeWords.toNat a.toNat c.toNat) := by
  goes_mem step_calldatacopy .CALLDATACOPY a.toNat c.toNat

theorem codecopy_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.CODECOPY, none))
    (hs : s.machineState.stack = a :: b :: c :: t)
    (hM : MachineState.M s.machineState.activeWords.toNat a.toNat c.toNat < UInt256.size) :
    Goes s (3 + 3 * ((c.toNat + 31) / 32)) (s.machineState.pc + ⟨1⟩) (· = t)
      (s.executionEnv.code.write b.toNat s.machineState.memory a.toNat c.toNat)
      (MachineState.M s.machineState.activeWords.toNat a.toNat c.toNat) := by
  goes_mem step_codecopy .CODECOPY a.toNat c.toNat

theorem returndatacopy_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.RETURNDATACOPY, none))
    (hs : s.machineState.stack = a :: b :: c :: t)
    (hM : MachineState.M s.machineState.activeWords.toNat a.toNat c.toNat < UInt256.size) :
    Goes s (3 + 3 * ((c.toNat + 31) / 32)) (s.machineState.pc + ⟨1⟩) (· = t)
      (s.machineState.returnData.write b.toNat s.machineState.memory a.toNat c.toNat)
      (MachineState.M s.machineState.activeWords.toNat a.toNat c.toNat) := by
  goes_mem step_returndatacopy .RETURNDATACOPY a.toNat c.toNat

theorem mcopy_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.MCOPY, none))
    (hs : s.machineState.stack = a :: b :: c :: t)
    (hM : MachineState.M s.machineState.activeWords.toNat (max a.toNat b.toNat) c.toNat < UInt256.size) :
    Goes s (3 + 3 * ((c.toNat + 31) / 32)) (s.machineState.pc + ⟨1⟩) (· = t)
      (s.machineState.memory.write b.toNat s.machineState.memory a.toNat c.toNat)
      (MachineState.M s.machineState.activeWords.toNat (max a.toNat b.toNat) c.toNat) := by
  goes_mem step_mcopy .MCOPY (max a.toNat b.toNat) c.toNat

theorem log_goes {op : Operation} {n : Nat} (hp : logTopics op = some n)
    (hdec : decode s.executionEnv.code s.machineState.pc = some (op, none))
    (hs : s.machineState.stack = a :: b :: t) (hn : n ≤ t.length)
    (hM : MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat < UInt256.size) :
    Goes s (375 * (n + 1) + 8 * b.toNat) (s.machineState.pc + ⟨1⟩) (· = t.drop n) s.machineState.memory
      (MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat) := by
  rcases t with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, t⟩⟩⟩⟩ <;>
  unfold logTopics at hp <;> split at hp <;>
    simp only [Option.some.injEq, reduceCtorEq] at hp <;> subst hp <;>
    simp only [List.length_cons, List.length_nil, Nat.reduceLeDiff] at hn <;>
    try omega
  all_goals first
    | goes_mem step_log0 .LOG0 a.toNat b.toNat
    | goes_mem step_log1 .LOG1 a.toNat b.toNat
    | goes_mem step_log2 .LOG2 a.toNat b.toNat
    | goes_mem step_log3 .LOG3 a.toNat b.toNat
    | goes_mem step_log4 .LOG4 a.toNat b.toNat

end memory

/-! ## Stack and control -/

section flow

variable {s : State} {a b : UInt256} {t : List UInt256}

theorem pop_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.POP, none))
    (hs : s.machineState.stack = a :: t) :
    Goes s 2 (s.machineState.pc + ⟨1⟩) (· = t) s.machineState.memory s.machineState.activeWords.toNat := by
  goes_from (step_pop s hdec)

theorem jumpdest_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.JUMPDEST, none)) :
    Goes s 1 (s.machineState.pc + ⟨1⟩) (· = s.machineState.stack) s.machineState.memory
      s.machineState.activeWords.toNat := by
  obtain ⟨l, hs⟩ : ∃ l, s.machineState.stack = l := ⟨_, rfl⟩
  rw [hs]
  goes_from (step_jumpdest s hdec)

theorem codesize_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.CODESIZE, none)) :
    Goes s 2 (s.machineState.pc + ⟨1⟩) (· = .ofNat s.executionEnv.code.size :: s.machineState.stack)
      s.machineState.memory s.machineState.activeWords.toNat := by
  obtain ⟨l, hs⟩ : ∃ l, s.machineState.stack = l := ⟨_, rfl⟩
  rw [hs]
  goes_from (step_codesize s hdec)

theorem push0_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.PUSH0, none)) :
    Goes s 3 (s.machineState.pc + ⟨1⟩) (· = ⟨0⟩ :: s.machineState.stack)
      s.machineState.memory s.machineState.activeWords.toNat := by
  obtain ⟨l, hs⟩ : ∃ l, s.machineState.stack = l := ⟨_, rfl⟩
  rw [hs]
  goes_from (step_push0 s hdec)

theorem push_goes {op : Operation.POp} {arg : UInt256} {w : Nat} (h0 : op ≠ .PUSH0)
    (hdec : decode s.executionEnv.code s.machineState.pc = some (.Push op, some (arg, w))) :
    Goes s 3 (s.machineState.pc + UInt256.ofNat w.succ) (· = arg :: s.machineState.stack)
      s.machineState.memory s.machineState.activeWords.toNat := by
  obtain ⟨l, hs⟩ : ∃ l, s.machineState.stack = l := ⟨_, rfl⟩
  rw [hs]
  goes_from (step_push s op arg w h0 hdec)

theorem sstore_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.SSTORE, none))
    (hs : s.machineState.stack = a :: b :: t) :
    Goes s 22100 (s.machineState.pc + ⟨1⟩) (· = t) s.machineState.memory s.machineState.activeWords.toNat := by
  intro hg hh
  have hc := csstore_le s
  have h := step_sstore s hdec
  simp only [hs, List.length_cons] at h hh
  rw [ite_eq_right (show ¬ s.machineState.gasAvailable.toNat < Csstore s by omega),
    ite_eq_right (show ¬ t.length + 1 + 1 - 2 + 0 > 1024 by omega)] at h
  by_cases hp : ¬ s.executionEnv.perm = true
  · rw [ite_eq_left hp] at h
    exact .inl ⟨_, h, nofun, nofun⟩
  · rw [ite_eq_right hp, ite_eq_right (show ¬ s.machineState.gasAvailable.toNat ≤ Gcallstipend by
      simp only [Gcallstipend]; omega)] at h
    exact .inr ⟨_, h, rfl, rfl, rfl, rfl, rfl, by simp only [Sat256.subNat_toNat]; omega⟩

theorem tstore_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.TSTORE, none))
    (hs : s.machineState.stack = a :: b :: t) :
    Goes s 100 (s.machineState.pc + ⟨1⟩) (· = t) s.machineState.memory s.machineState.activeWords.toNat := by
  intro hg hh
  have h := step_tstore s hdec
  simp only [hs, List.length_cons, Ctstore, Gwarmaccess] at h hh
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
  by_cases hp : ¬ s.executionEnv.perm = true
  · rw [ite_eq_left hp] at h
    exact .inl ⟨_, h, nofun, nofun⟩
  · rw [ite_eq_right hp] at h
    exact .inr ⟨_, h, rfl, rfl, rfl, rfl, rfl, by simp only [Sat256.subNat_toNat]; omega⟩

theorem jump_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.JUMP, none))
    (hs : s.machineState.stack = a :: t) :
    Goes s 8 a (· = t) s.machineState.memory s.machineState.activeWords.toNat := by
  goes_from (step_jump s hdec)

theorem jumpi_goes (hdec : decode s.executionEnv.code s.machineState.pc = some (.JUMPI, none))
    (hs : s.machineState.stack = a :: b :: t) :
    Goes s 10 (if b != ⟨0⟩ then a else s.machineState.pc + ⟨1⟩) (· = t) s.machineState.memory
      s.machineState.activeWords.toNat := by
  intro hg hh
  have h := step_jumpi s hdec
  simp only [hs, List.length_cons, Ghigh] at h hh
  rw [ite_eq_right (by omega)] at h
  split_ifs at h <;> first
    | (exfalso; omega)
    | exact .inl ⟨_, h, nofun, nofun⟩
    | exact .inr ⟨_, h, rfl, by simp [*], rfl, rfl, rfl, by simp only [Sat256.subNat_toNat]; omega⟩

/-- `DUPn` copies the `n`-th word. -/
theorem dup_goes {d : Operation.DOp} {n : Nat} (hn : dupN (.Dup d) = some n)
    (hdec : decode s.executionEnv.code s.machineState.pc = some (.Dup d, none))
    (ha : s.machineState.stack[n - 1]? = some a) :
    Goes s 3 (s.machineState.pc + ⟨1⟩) (· = a :: s.machineState.stack) s.machineState.memory
      s.machineState.activeWords.toNat := by
  have h1 : 1 ≤ n := by cases d <;> simp [dupN, serializeInstr, serializeDupInstr] at hn <;> omega
  have hle := (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨pre, t, hs, hlen⟩ := split_stack (l := s.machineState.stack) (n := n) (by omega)
  cases d <;> simp [dupN, serializeInstr, serializeDupInstr] at hn <;> subst hn
  all_goals
    repeat
      obtain ⟨_, pre, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      simp at hlen
    subst hlen
    simp only [List.cons_append, List.nil_append] at hs
    rw [hs] at ha ⊢
    simp at ha
    subst ha
    first
    | goes_from (step_dup1 s hdec)
    | goes_from (step_dup2 s hdec)
    | goes_from (step_dup3 s hdec)
    | goes_from (step_dup4 s hdec)
    | goes_from (step_dup5 s hdec)
    | goes_from (step_dup6 s hdec)
    | goes_from (step_dup7 s hdec)
    | goes_from (step_dup8 s hdec)
    | goes_from (step_dup9 s hdec)
    | goes_from (step_dup10 s hdec)
    | goes_from (step_dup11 s hdec)
    | goes_from (step_dup12 s hdec)
    | goes_from (step_dup13 s hdec)
    | goes_from (step_dup14 s hdec)
    | goes_from (step_dup15 s hdec)
    | goes_from (step_dup16 s hdec)

/-- `SWAPn` swaps the top word and the `n + 1`-th. -/
theorem swap_goes {x : Operation.ExOp} {n : Nat} {e : UInt256} (hn : swapN (.Exchange x) = some n)
    (hdec : decode s.executionEnv.code s.machineState.pc = some (.Exchange x, none))
    (ha : s.machineState.stack[0]? = some a) (he : s.machineState.stack[n]? = some e) :
    Goes s 3 (s.machineState.pc + ⟨1⟩) (· = (s.machineState.stack.set 0 e).set n a) s.machineState.memory
      s.machineState.activeWords.toNat := by
  have hle := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨pre, t, hs, hlen⟩ := split_stack (l := s.machineState.stack) (n := n + 1) (by omega)
  cases x <;> simp [swapN, serializeInstr, serializeSwapInstr] at hn <;> subst hn
  all_goals
    repeat
      obtain ⟨_, pre, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      simp at hlen
    subst hlen
    simp only [List.cons_append, List.nil_append] at hs
    rw [hs] at ha he ⊢
    simp at ha he
    subst ha he
    first
    | goes_from (step_swap1 s hdec)
    | goes_from (step_swap2 s hdec)
    | goes_from (step_swap3 s hdec)
    | goes_from (step_swap4 s hdec)
    | goes_from (step_swap5 s hdec)
    | goes_from (step_swap6 s hdec)
    | goes_from (step_swap7 s hdec)
    | goes_from (step_swap8 s hdec)
    | goes_from (step_swap9 s hdec)
    | goes_from (step_swap10 s hdec)
    | goes_from (step_swap11 s hdec)
    | goes_from (step_swap12 s hdec)
    | goes_from (step_swap13 s hdec)
    | goes_from (step_swap14 s hdec)
    | goes_from (step_swap15 s hdec)
    | goes_from (step_swap16 s hdec)

/-- With the fee of growing active memory to `aw` words the step from `s` ends the run, and not for want of gas or of
    stack. -/
def Halts (s : State) (aw : Nat) : Prop :=
  memCost aw ≤ s.machineState.gasAvailable.toNat + memCost s.machineState.activeWords.toNat →
  s.machineState.stack.length < 1024 →
  (∃ e, Xstep (D_J s.executionEnv.code 0) s = .error e ∧ Own e) ∨
  ∃ s' r, Xstep (D_J s.executionEnv.code 0) s = .ok (s', some r)

theorem stop_halts (hdec : decode s.executionEnv.code s.machineState.pc = some (.STOP, none)) (aw : Nat) :
    Halts s aw := by
  intro hg hh
  have h := step_stop s hdec
  rw [ite_eq_right (by omega)] at h
  exact .inr ⟨_, _, h⟩

theorem invalid_halts (hdec : decode s.executionEnv.code s.machineState.pc = some (.INVALID, none)) (aw : Nat) :
    Halts s aw :=
  fun _ _ => .inl ⟨_, step_invalid s hdec, nofun, nofun⟩

set_option hygiene false in
/-- `Halts` from the step lemma `l` of EVMLean, of `RETURN` or `REVERT`. -/
local macro "halts_mem " l:ident op:term:max off:term:max len:term:max : tactic => `(tactic| (
    intro hg hh
    have hle := memCost_mono (le_M s.machineState.activeWords.toNat $off $len)
    have hm : memoryExpansionCost s $op = _ := memExp (by simp only [memoryExpansionCost.μᵢ', hs]; rfl) hM
    have h := $l s hdec
    simp only [hs, hm, List.length_cons] at h hh
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
    exact .inr ⟨_, _, h⟩))

theorem return_halts (hdec : decode s.executionEnv.code s.machineState.pc = some (.RETURN, none))
    (hs : s.machineState.stack = a :: b :: t)
    (hM : MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat < UInt256.size) :
    Halts s (MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat) := by
  halts_mem step_return .RETURN a.toNat b.toNat

theorem revert_halts (hdec : decode s.executionEnv.code s.machineState.pc = some (.REVERT, none))
    (hs : s.machineState.stack = a :: b :: t)
    (hM : MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat < UInt256.size) :
    Halts s (MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat) := by
  halts_mem step_revert .REVERT a.toNat b.toNat

end flow

/-! ## What a write leaves alone -/

/-- A byte outside `[d, d + len)` is as it was after a write of `len` bytes at `d`, whatever the source has. -/
theorem write_outside (src base : ByteArray) (sa d len i : Nat) (h : i < d ∨ d + len ≤ i) :
    (src.write sa base d len).data.getD i 0 = base.data.getD i 0 := by
  unfold ByteArray.write
  simp only [Array.getD_eq_getD_getElem?]
  split_ifs with h0 h1
  · rfl
  · simp only [ByteArray.data_copySlice, ByteArray.zeroes, Array.getElem?_append, Array.size_append,
      Array.size_extract, Array.getElem?_extract, Array.size_replicate, Array.getElem?_replicate, ByteArray.size_data]
    split_ifs <;> first
      | omega
      | (congr 2; omega)
      | (rw [Array.getElem?_eq_none (by rw [ByteArray.size_data]; omega)])
  · simp only [ByteArray.data_copySlice, ByteArray.data_append, ByteArray.zeroes, Array.getElem?_append,
      Array.size_append, Array.size_extract, Array.getElem?_extract, Array.size_replicate, Array.getElem?_replicate,
      ByteArray.size_data]
    split_ifs <;> first
      | omega
      | (congr 2; omega)
      | (rw [Array.getElem?_eq_none (xs := base.data) (by rw [ByteArray.size_data]; omega)]; rfl)
      | (rw [Array.getElem?_eq_none (xs := base.data) (by rw [ByteArray.size_data]; omega)])

end Fe.Sonatina.Term
