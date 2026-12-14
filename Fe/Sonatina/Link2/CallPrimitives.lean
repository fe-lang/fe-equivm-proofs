import Fe.Sonatina.Link2.EventsLog

/-!
# Link 2 M5a: Heap-aware `evm_call`, `evm_return_data_size`, and `evm_revert` primitives

Reusable `StRel` primitives connecting `Fe.Sonatina.H` EVM operations to `Fe.EVM.specHost`:
- `StRel.evmCall0`: `evm_call` with zero-length input and return buffers (`al = 0`, `rl = 0`) against
  `Fe.EVM.call` (`specHost.messageCall .call`) via `Fe.Sonatina.H.message_eq_core`, handling static-call failure,
  exhausted feed divergence, and normal call return while preserving `StRel`.
- `StRel.returnDataSize`: `evm_return_data_size` against `specHost.ctx .returnDataSize`.
- `StRel.revertRange`: `evm_revert` terminator on a tracked heap buffer against `Fe.M.revert` via
  `StRel.readHeapRange`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Ethereum.EVM.Invariant Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HEnv HSection BOut stepInst stepTerm evmH callH messageCore retCount)

private theorem readWithPadding_zero (mem : ByteArray) (off : Nat) :
    mem.readWithPadding off 0 = ByteArray.empty := by
  simp [ByteArray.readWithPadding, ByteArray.readWithoutPadding, ByteArray.zeroes]
  rfl

private theorem write_zero (src dst : ByteArray) (srcAddr dstAddr : Nat) :
    src.write srcAddr dst dstAddr 0 = dst := by
  simp [ByteArray.write]

private theorem state_writeBytes_empty (st : Fe.Sonatina.H.State) (bs : ByteArray) :
    st.writeBytes .empty bs = st := by
  simp [Fe.Sonatina.H.State.writeBytes, Fe.Sonatina.H.State.write]

private theorem retCount_zero (o : ByteArray) : retCount ⟨0⟩ o = 0 := by
  change (if (⟨0⟩ : UInt256) ≤ UInt256.ofNat o.size then (⟨0⟩ : UInt256) else UInt256.ofNat o.size).toNat = 0
  have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat o.size := Nat.zero_le _
  simp [hle]

private theorem messageCore_worldEq {gasArg : UInt256} {source recipient t : AccountAddress}
    {value value' : UInt256} {input : ByteArray} {perm : Bool} {I : ExecutionEnv}
    {w1 w2 : World} (heq : WorldEq w1 w2) :
    match (messageCore gasArg source recipient t value value' input perm).exec I w1,
          (messageCore gasArg source recipient t value value' input perm).exec I w2 with
    | none, none => True
    | some (.ok ((z1, o1), w1')), some (.ok ((z2, o2), w2')) =>
      z1 = z2 ∧ o1 = o2 ∧ (z1 = ⟨0⟩ ∨ z1 = ⟨1⟩) ∧ WorldEq w1' w2' ∧
        w1'.memory = w1.memory ∧ w2'.memory = w2.memory
    | _, _ => False := by
  obtain ⟨hacc, hlogs, hrd, hfeed, hcalls⟩ := heq
  cases hf1 : w1.feed with
  | nil =>
    have hf2 : w2.feed = [] := by rw [← hfeed, hf1]
    simp [messageCore, Fe.EVM.next, hf1, hf2]
  | cons sup rest =>
    have hf2 : w2.feed = sup :: rest := by rw [← hfeed, hf1]
    simp only [messageCore, Fe.EVM.next, hf1, hf2, M.exec_bind, M.exec_read, M.exec_get, M.exec_set, M.exec_pure]
    have hmc :
        { messageCall I { w1 with feed := rest } sup gasArg source recipient t value value' ⟨0⟩ ⟨0⟩ perm with d := input } =
        { messageCall I { w2 with feed := rest } sup gasArg source recipient t value value' ⟨0⟩ ⟨0⟩ perm with d := input } := by
      simp [messageCall, hacc]
    rw [hmc, hacc]
    split
    · simp only [WorldEq, hlogs, hcalls, and_self, and_true, true_and]
      by_cases hz : (({ messageCall I { w2 with feed := rest } sup gasArg source recipient t value value' ⟨0⟩ ⟨0⟩ perm with d := input } : ThetaCall).run).2.2.2.1 <;>
        simp [hz]
    · simp [WorldEq, hlogs, hcalls]

private theorem specHost_call_eq (regionLen : Nat) (creations : List (String × ByteArray))
    (g a v apW alW rpW rlW : Nat) (I : ExecutionEnv) (w : World) :
    ((specHost regionLen creations).messageCall .call #[g, a, v, apW, alW, rpW, rlW]).exec I w =
      ((do
        let z ← Fe.EVM.call (UInt256.ofNat g) (UInt256.ofNat a) (UInt256.ofNat v)
          (UInt256.ofNat apW) (UInt256.ofNat alW) (UInt256.ofNat rpW) (UInt256.ofNat rlW)
        return some z.toNat : FeM (Option Nat))).exec I w := by
  dsimp only [specHost]
  have hmap : (#[g, a, v, apW, alW, rpW, rlW].map UInt256.ofNat) =
      #[UInt256.ofNat g, UInt256.ofNat a, UInt256.ofNat v, UInt256.ofNat apW,
        UInt256.ofNat alW, UInt256.ofNat rpW, UInt256.ofNat rlW] := by
    simp
  rw [hmap]
  rfl

/-- `evm_call` with zero-length input and return buffers (`al = 0`, `rl = 0`) against `specHost.messageCall .call`
    (`Fe.EVM.call`). Covers static-call failure (`.static`), exhausted feed (`.diverge`), and normal return (`z ∈ {0, 1}`),
    preserving `StRel`. -/
theorem StRel.evmCall0 {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {g a v apW rpW : Nat} {ap rp : Fe.Sonatina.H.Val}
    (hrel : StRel G s w st) :
    let hres := evmH I st .call [.int 256 g, .int 256 a, .int 256 v, ap, .int 256 0, rp, .int 256 0]
    let sres := ((specHost regionLen creations).messageCall .call #[g, a, v, apW, 0, rpW, 0]).exec I w
    (I.perm = false ∧ UInt256.ofNat v ≠ ⟨0⟩ ∧ hres = .exit .static ∧ sres = some (.error .static)) ∨
    (hres = .diverge ∧ sres = none) ∨
    (∃ (z : Nat) (w' w2' : World),
      (z = 0 ∨ z = 1) ∧
      hres = .ok [.int 256 z] { st with world := w2' } ∧
      sres = some (.ok (some z, w')) ∧
      StRel G s w' { st with world := w2' }) := by
  have hari : ((Fe.Sonatina.EvmOp.call).arity.map (·.1) != some 7) = false := rfl
  have hmf : (Fe.Sonatina.EvmOp.call).memFree = false := rfl
  have huw : ∀ x : Nat, st.uword (.int 256 x) = UInt256.ofNat x := fun _ => rfl
  have hw0 : st.word (.int 256 0) = 0 := rfl
  by_cases hstat : I.perm = false ∧ UInt256.ofNat v ≠ ⟨0⟩
  · refine .inl ⟨hstat.1, hstat.2, ?_, ?_⟩
    · unfold evmH
      simp [hari, hmf, huw, hstat.1, hstat.2]
    · rw [specHost_call_eq]
      simp [Fe.EVM.call, M.exec_bind, M.exec_read, hstat, M.exec_fail]
  · let t := AccountAddress.ofUInt256 (UInt256.ofNat a)
    have h0 : UInt256.ofNat 0 = ⟨0⟩ := rfl
    have hspec :
        ((specHost regionLen creations).messageCall .call #[g, a, v, apW, 0, rpW, 0]).exec I w =
        (do
          let (z, o) ← messageCore (UInt256.ofNat g) I.codeOwner t t (UInt256.ofNat v) (UInt256.ofNat v)
            ByteArray.empty I.perm
          modify fun w => { w with memory := o.write 0 w.memory (UInt256.ofNat rpW).toNat (retCount ⟨0⟩ o) }
          return some z.toNat : FeM (Option Nat)).exec I w := by
      have hm := Fe.Sonatina.H.message_eq_core (UInt256.ofNat g) I.codeOwner t t
        (UInt256.ofNat v) (UInt256.ofNat v) (UInt256.ofNat apW) ⟨0⟩ (UInt256.ofNat rpW) ⟨0⟩ I.perm I w
      have hrp : w.memory.readWithPadding (UInt256.ofNat apW).toNat (⟨0⟩ : UInt256).toNat = ByteArray.empty :=
        readWithPadding_zero w.memory _
      rw [specHost_call_eq, h0]
      simp only [Fe.EVM.call, M.exec_bind, M.exec_read, hstat, ↓reduceIte]
      rw [show AccountAddress.ofUInt256 (UInt256.ofNat a) = t from rfl, hm]
      simp only [M.exec_bind, M.exec_get, hrp]
      cases hmc : (messageCore (UInt256.ofNat g) I.codeOwner t t (UInt256.ofNat v) (UInt256.ofNat v)
          ByteArray.empty I.perm).exec I w with
      | none => rfl
      | some res =>
        cases res with
        | error e => rfl
        | ok p =>
          rcases p with ⟨⟨z, o⟩, w1⟩
          simp [M.exec_modify, M.exec_pure]
    have hh :
        evmH I st .call [.int 256 g, .int 256 a, .int 256 v, ap, .int 256 0, rp, .int 256 0] =
        match (messageCore (UInt256.ofNat g) I.codeOwner t t (UInt256.ofNat v) (UInt256.ofNat v)
            ByteArray.empty I.perm).exec I st.world with
        | none => .diverge
        | some (.error e) => .exit e
        | some (.ok ((z, _), w')) => .ok [.int 256 z.toNat] { st with world := w' } := by
      unfold evmH
      simp only [List.length_cons, List.length_nil, hari, hmf, Bool.false_eq_true, ↓reduceIte, huw, hw0, hstat,
        Fe.Sonatina.H.State.range, callH, Fe.Sonatina.H.State.readBytes, Fe.Sonatina.H.State.cells,
        List.mapM_nil, Option.pure_def, Option.map_some,
        Fe.Sonatina.H.liftFe, M.exec_bind, M.exec_read, state_writeBytes_empty]
      have hempty : (⟨#[]⟩ : ByteArray) = ByteArray.empty := rfl
      rw [show AccountAddress.ofUInt256 (UInt256.ofNat a) = t from rfl, hempty]
      cases hmc : (messageCore (UInt256.ofNat g) I.codeOwner t t (UInt256.ofNat v) (UInt256.ofNat v)
          ByteArray.empty I.perm).exec I st.world with
      | none => rfl
      | some res =>
        cases res with
        | error e => rfl
        | ok p =>
          rcases p with ⟨⟨z, o⟩, w'⟩
          rfl
    have hcore := messageCore_worldEq (gasArg := UInt256.ofNat g) (source := I.codeOwner) (recipient := t) (t := t)
      (value := UInt256.ofNat v) (value' := UInt256.ofNat v) (input := ByteArray.empty) (perm := I.perm)
      (I := I) hrel.world
    rw [hh, hspec]
    cases h1 : (messageCore (UInt256.ofNat g) I.codeOwner t t (UInt256.ofNat v) (UInt256.ofNat v)
        ByteArray.empty I.perm).exec I w <;>
    cases h2 : (messageCore (UInt256.ofNat g) I.codeOwner t t (UInt256.ofNat v) (UInt256.ofNat v)
        ByteArray.empty I.perm).exec I st.world <;>
    rw [h1, h2] at hcore
    · exact .inr (.inl ⟨rfl, by simp [M.exec_bind, h1]⟩)
    · simp at hcore
    · simp at hcore
    · next r1 r2 =>
      cases r1 with
      | error e1 => cases r2 <;> simp at hcore
      | ok p1 =>
        cases r2 with
        | error e2 => simp at hcore
        | ok p2 =>
          rcases p1 with ⟨⟨z1, o1⟩, w1'⟩
          rcases p2 with ⟨⟨z2, o2⟩, w2'⟩
          obtain ⟨rfl, rfl, hz01, hweq, hmem1, _⟩ := hcore
          refine .inr (.inr ⟨z1.toNat, w1', w2', ?_, rfl, ?_, ?_⟩)
          · rcases hz01 with rfl | rfl
            · exact .inl rfl
            · exact .inr rfl
          · simp only [M.exec_bind, h1, M.exec_modify, M.exec_pure, retCount_zero, write_zero]
          · exact hrel.setWorld hweq hmem1 rfl rfl

/-- `evm_return_data_size` against `specHost.ctx .returnDataSize`. -/
theorem StRel.returnDataSize {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    (hrel : StRel G s w st) :
    let n := (UInt256.ofNat w.returnData.size).toNat
    evmH I st .returnDataSize [] = .ok [.int 256 n] st ∧
    ((specHost regionLen creations).ctx .returnDataSize).exec I w = some (.ok (n, w)) ∧
    n < 2 ^ 256 := by
  have hrd : w.returnData = st.world.returnData := hrel.world.2.2.1
  have hlt : (UInt256.ofNat w.returnData.size).toNat < 2 ^ 256 := (UInt256.ofNat w.returnData.size).val.isLt
  refine ⟨?_, ?_, hlt⟩
  · unfold evmH
    simp [Fe.Sonatina.EvmOp.arity, Fe.Sonatina.EvmOp.memFree, Fe.Sonatina.H.liftFe,
      Fe.Sonatina.EvmOp.run, Fe.EVM.returndatasize, Fe.Sonatina.word, Fe.Sonatina.H.ofSonatina, hrd]
  · change ((do return (← Fe.EVM.returndatasize).toNat) : FeM Nat).exec I w = _
    simp [Fe.EVM.returndatasize]

/-- `evm_revert` terminator on a tracked heap buffer `e ∈ G.heap` (`off + n ≤ e.len`, written in `[off, off + n)`)
    matches `Fe.M.revert (w.memory.readWithPadding (e.addr + off) n)`. -/
theorem StRel.revertRange {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {regionLen : Nat} {creations : List (String × ByteArray)}
    {env : HEnv} {vp vl : Nat} {e : HeapEntry} {off n : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + n ≤ e.len) (hwrap : off + n < 2 ^ 256)
    (hwrit : ∀ i < n, Written G e.block (off + i))
    (hvp : env[vp]? = some (.ptr e.block off)) (hvl : env[vl]? = some (.int 256 n)) :
    let bs := w.memory.readWithPadding (e.addr + off) n
    stepTerm I env st (.base (.evmRevert (.var vp) (.var vl))) = .halt (.ends (.error (.revert bs))) ∧
    ((specHost regionLen creations).memRead (e.addr + off) n).exec I w = some (.ok (bs, w)) := by
  obtain ⟨r, hr, hrb⟩ := hrel.readHeapRange he hfit hwrap hwrit
  constructor
  · simp [stepTerm, Fe.Sonatina.H.evalOp, hvp, hvl, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
      Fe.Sonatina.H.Val.word, hr, hrb]
  · change ((do return (← get).memory.readWithPadding (e.addr + off) n) : FeM ByteArray).exec I w = _
    simp

end Fe.Link2
