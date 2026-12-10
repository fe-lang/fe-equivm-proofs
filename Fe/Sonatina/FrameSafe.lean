import Fe.Sonatina.Spill
import Fe.Sonatina.CheckSound

/-!
# The spill plan of a sidecar, and `FrameSafe`

`Sidecar.spillPlan s name` is the spill plan of section `name`: for each function with memory
spills, each spilled value, its word from the lowering record, and its reload points, which a
walk of the bytes finds as the checker walks them (`Check.run`), against the instrumented
machine IR (`Func.instrument`).  It is untrusted: nothing is proved of it but that it is empty
for a sidecar without spills.  A reload is a bytes `MLOAD` of a constant word that is not the
IR's next event and that the path's own stores (or the block's spilled live-in values and
phis) hold; its point is the position of the IR's next event or call in the block, or the
terminator's if none is left.

`FrameSafe s` says the machine IR with its spills under that plan ends as the machine IR does,
on every call and deployment `Sound` speaks of.  It is a statement about the machine IR and the
plan alone.  As the machine IR never panics (`machine_not_panic`), it says that no statement
changes a word whose value the bytes reload later.  `frameSafe_of_noSpills`: a sidecar without
spills is frame-safe.

`FrameSafeAt s I σ A feed` (and `FrameSafeDeployAt`) is the same of one call and one feed, both
runs under that feed: what the spilled soundness under the call's real feed needs, at that call
only.
-/

namespace Fe.Sonatina

open Ethereum Ethereum.EVM Fe Fe.EVM Check

/-! ## `FrameSafe` -/

/-- The memory spills of the sidecar change nothing the contract shows: on every message call
    `CalldataFits` admits and every deployment, the machine IR with its spills, under the
    sidecar's spill plan, ends as the machine IR does.  As the machine IR never panics, this
    also says no statement changes a word whose value the bytes reload later. -/
def FrameSafe (s : Sidecar) : Prop :=
  Implements (s.model .machine) (s.spilledModel s.spillPlan) CalldataFits ∧
    ImplementsDeploy (s.model .machine) (s.spilledModel s.spillPlan) (s.code "init") .empty
      .empty (fun _ => True)

/-- A run ends as itself. -/
theorem _root_.Fe.EVM.EndsAs.refl : ∀ r : Option (Except (Exit World) (ByteArray × World)),
    EndsAs r r
  | none => .diverge
  | some (.error f) => .exit f
  | some (.ok _) => .ok_ok rfl rfl rfl

/-- A sidecar without memory spills is frame-safe: its instrumented model is its machine
    IR's. -/
theorem frameSafe_of_noSpills {s : Sidecar} (h : s.noSpills = true) : FrameSafe s := by
  have hm : s.spilledModel s.spillPlan = s.model .machine := by
    rw [show s.spillPlan = fun _ => [] from funext (spillPlan_eq_nil h), spilledModel_nil]
  rw [FrameSafe, hm]
  exact ⟨fun I σ A feed _ _ => ⟨feed, EndsAs.refl _⟩,
    fun I σ A feed args _ _ _ _ => ⟨feed, EndsAs.refl _⟩⟩

/-! ## `FrameSafeAt`: one call, one feed

`FrameSafe` asks of every admitted call and every feed, and lets the machine IR's run take
another feed than the instrumented model's.  `FrameSafeAt s I σ A feed` asks of one call and one
feed, with both runs under that feed: the instrumented runtime under `feed` ends as the machine
IR's runtime under the same `feed`.  `FrameSafeDeployAt` is the same of one deployment.  The
spilled soundness theorems under the real feed (`checkSpills_sound_at`, `checkSpills_sound_fut`,
`CheckCert.lean`) need it only at the call in hand and under that call's real feed, which is
what a proof that rests on the source program's having no undefined behaviour on that call can
give.

`FrameSafeAt` at every admitted call and feed gives `FrameSafe` (`FrameSafe.of_at`).  The
converse does not follow: `FrameSafe` lets the machine IR's run that matches the instrumented
model's use another feed, and nothing proved of the instrumented model says that the same feed
would do. -/

/-- On this call and under this feed, the machine IR with its spills, under the sidecar's spill
    plan, ends as the machine IR does under the same feed. -/
def FrameSafeAt (s : Sidecar) (I : ExecutionEnv) (σ : AccountMap) (A : Substate)
    (feed : List Supply) : Prop :=
  EndsAs ((s.model .machine).runtime.exec I (World.init σ A feed))
    ((s.spilledModel s.spillPlan).runtime.exec I (World.init σ A feed))

/-- `FrameSafeAt` of one deployment, on argument bytes `args`. -/
def FrameSafeDeployAt (s : Sidecar) (args : ByteArray) (I : ExecutionEnv) (σ : AccountMap)
    (A : Substate) (feed : List Supply) : Prop :=
  EndsAs (((s.model .machine).init args >>= fun tail => pure (ByteArray.empty ++ tail)).exec I
      (World.init σ A feed))
    (((s.spilledModel s.spillPlan).init args >>= fun tail => pure (ByteArray.empty ++ tail)).exec I
      (World.init σ A feed))

/-- `FrameSafeAt` on every call `FrameSafe` speaks of, and under every feed, is `FrameSafe`. -/
theorem FrameSafe.of_at {s : Sidecar}
    (hr : ∀ I σ A feed, OwnerExists σ I → CalldataFits I → FrameSafeAt s I σ A feed)
    (hd : ∀ I σ A feed args, I.code = s.code "init" ++ args → OwnerExists σ I → I.perm = true →
      FrameSafeDeployAt s args I σ A feed) :
    FrameSafe s :=
  ⟨fun I σ A feed ho hc => ⟨feed, hr I σ A feed ho hc⟩,
    fun I σ A feed args _ hc ho hp => ⟨feed, hd I σ A feed args hc ho hp⟩⟩

/-- A sidecar without memory spills is frame-safe on every call and deployment, under every
    feed: its instrumented model is its machine IR's. -/
theorem frameSafeAt_of_noSpills {s : Sidecar} (h : s.noSpills = true) :
    (∀ I σ A feed, FrameSafeAt s I σ A feed) ∧ ∀ args I σ A feed, FrameSafeDeployAt s args I σ A feed := by
  have hm : s.spilledModel s.spillPlan = s.model .machine := by
    rw [show s.spillPlan = fun _ => [] from funext (spillPlan_eq_nil h), spilledModel_nil]
  simp only [FrameSafeAt, FrameSafeDeployAt, hm]
  exact ⟨fun _ _ _ _ => EndsAs.refl _, fun _ _ _ _ _ => EndsAs.refl _⟩

/-! ## Fixed-slot spills (a convenience check)

Sonatina may spill to the scratch words at `0x00` and `0x20`, which the IR uses too.  A spill
store over IR data that the IR reads later makes the bytes read the spilled value where the
machine IR reads its data: a miscompile, which `FrameSafe` excludes, since the two models then
end differently wherever that read shows.  `fixedSlotsSafe` rejects such a section outright, as
cheaply as it can be seen: from a spill store at `0x00` or `0x20`, no read of the IR at a
constant address may meet a byte of that word before the IR writes the byte, along the
function's blocks.  Soundness does not rest on it: `checkSpills_sound` needs `FrameSafe`, which
is false for such a section. -/

/-- The bytes `[a, a + len)` meets of the word at `w`, as a mask of its 32 bytes. -/
def wordMask (w a len : Nat) : Nat :=
  (List.range 32).foldl (fun m i => if a ≤ w + i && w + i < a + len then m ||| (1 <<< i) else m)
    0

/-- The constant-address reads and writes of an instruction, each as an address and a length. -/
def Inst.constAccesses : Inst → List (Nat × Nat) × List (Nat × Nat)
  | .mload (.imm _ a) _ => ([(a, 32)], [])
  | .mstore (.imm _ a) _ _ => ([], [(a, 32)])
  | .evm op args =>
    match op, args with
    | .mload, [.imm _ a] => ([(a, 32)], [])
    | .mstore, [.imm _ a, _] => ([], [(a, 32)])
    | .mstore8, [.imm _ a, _] => ([], [(a, 1)])
    | .keccak256, [.imm _ p, .imm _ l] => ([(p, l)], [])
    | .log _, .imm _ p :: .imm _ l :: _ => ([(p, l)], [])
    | .calldataCopy, [.imm _ d, _, .imm _ l] | .codeCopy, [.imm _ d, _, .imm _ l]
    | .returnDataCopy, [.imm _ d, _, .imm _ l] | .extCodeCopy, [_, .imm _ d, _, .imm _ l] =>
      ([], [(d, l)])
    | .mcopy, [.imm _ d, .imm _ s, .imm _ l] => ([(s, l)], [(d, l)])
    | .mcopy, [_, .imm _ s, .imm _ l] => ([(s, l)], [])
    | .create, [_, .imm _ p, .imm _ l] | .create2, [_, .imm _ p, .imm _ l, _] => ([(p, l)], [])
    | .call, [_, _, _, ap, al, rp, rl] | .callCode, [_, _, _, ap, al, rp, rl]
    | .staticCall, [_, _, ap, al, rp, rl]
    | .delegateCall, [_, _, ap, al, rp, rl] =>
      ((match ap, al with | .imm _ a, .imm _ l => [(a, l)] | _, _ => []),
        (match rp, rl with | .imm _ a, .imm _ l => [(a, l)] | _, _ => []))
    | _, _ => ([], [])
  | _ => ([], [])

/-- The constant-address reads of a terminator. -/
def Term.constReads : Term → List (Nat × Nat)
  | .evmReturn (.imm _ a) (.imm _ l) | .evmRevert (.imm _ a) (.imm _ l) => [(a, l)]
  | _ => []

/-- From statement `k` of block `b` of `f`, the bytes `mask` of the word at `w` still holding a
    spilled value: does no constant-address read of the IR meet one before the IR writes it?
    Each block is entered at most `fuel` times with bytes it was not entered with. -/
def fixedSlotFrom (f : Func) (words : List (Nat × Nat)) (w : Nat) :
    Nat → List (Nat × Nat × Nat) → List (Nat × Nat) → Bool
  | 0, _, _ => true
  | _, [], _ => true
  | fuel + 1, (b, k, mask) :: work, seen =>
    match f.block? b with
    | none => fixedSlotFrom f words w fuel work seen
    | some blk =>
      -- Run the block's statements from `k`.
      let step := (blk.body.drop k).foldl (fun (acc : Option Nat) s => acc.bind fun m =>
        if (storedValue f words blk s).isSome then some m else
        let (rs, ws) := s.inst.constAccesses
        if rs.any (fun (a, l) => m &&& wordMask w a l != 0) then none
        else some (ws.foldl (fun m (a, l) => m - (m &&& wordMask w a l)) m)) (some mask)
      match step with
      | none => false
      | some m =>
        if m == 0 then fixedSlotFrom f words w fuel work seen
        else if blk.term.constReads.any (fun (a, l) => m &&& wordMask w a l != 0) then false
        else
          let new := blk.term.succs.filter fun S =>
            ((seen.lookup S).getD 0) &&& m != m
          let seen := new.foldl (fun sn S => (S, ((sn.lookup S).getD 0) ||| m) :: sn) seen
          fixedSlotFrom f words w fuel (work ++ new.map (·, 0, m)) seen

/-- No spill store at `0x00` or `0x20` in a function of the plan is followed by a
    constant-address read of the IR of a byte of that word before the IR writes the byte. -/
def fixedSlotsSafe (s : Sidecar) (plan : String → SpillPlan) : Bool :=
  (entries s).all fun (name, _) =>
    ((s.section? name).bind (·.lowering)).all fun low =>
      (plan name).all fun (fname, p) =>
        match low.machine.func? fname with
        | none => true
        | some f =>
          let f := f.instrument p.words
          f.blocks.all fun b => b.body.zipIdx.all fun (s, k) =>
            match storedValue f p.words b s with
            | some (w, _) => !(w == 0 || w == 32) ||
                fixedSlotFrom f p.words w (33 * f.blocks.length + 1) [(b.id, k + 1, 2 ^ 32 - 1)] []
            | none => true

end Fe.Sonatina
