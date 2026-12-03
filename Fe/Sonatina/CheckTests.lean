import Fe.Sonatina.CheckCert
import Fe.Sonatina.Parse

/-!
# Tests of two limits of the byte checker

`Check.check` (`Check.checkSpills` of a sidecar without memory spills, the hypothesis `hc` of
`slice1_sound`) accepts

1. a call to a function that never returns, with result variables: `v = call %callee;` followed
   by `unreachable`, where `%callee` is declared `-> i256` but no path of it reaches `ret`.  The
   results are never bound, since the callee's run does not return, so the checker does not
   count them (`Ctx.segments`, `segments_call`, `segs_ends`);
2. a `br_table` on a constant scrutinee, whose comparisons with the cases the bytes fold to
   constants: each `JUMPI` goes to the successor the IR selects, or never (`Exit.way`,
   `Way.constant_sound`).

Hand-written sidecars (`CheckTests/*.sidecar.json`, version 11: the machine IR, the bytes and the
hints are written by hand, and the step records are empty since `check` reads none of them) and
their mutants, each refused for the reason it should be; and two sidecars the compiler of corpus
v16 wrote at `-O0` that `check` refused before these rules, `Aborter` (`never_returning_recv_returns`,
`contract_recv_abi_Aborter_1`, block 2) and `StorageLaneGrants` (`storage_lane_grants`,
`runtime:__C_recv_0_1`, blocks 4 and 12).  Every claim is decided by the kernel.

The hand-written sidecars:
- `NoRetCall`: `root` calls `aborts`, declared `-> i256`, whose only block reverts, and
  `v0 = call %aborts; unreachable`.  The bytes are `PUSH1 4 JUMP INVALID` and `aborts`:
  `JUMPDEST PUSH0 DUP1 REVERT`.
- `ConstTable1`: `br_table 1 block1 (0 block2)`.  The bytes compare as the backend does
  (`PUSH0 PUSH1 1 EQ PUSH1 block2 JUMPI`, then `PUSH1 block1 JUMP`), so the comparison is the
  constant 0: block 2 is never jumped to, and the code goes on to block 1.
- `ConstTable3`: `br_table 2 block1 (0 block2) (1 block3) (2 block4)`: three comparisons in a
  row, the first two constant 0 and the third constant 1, whose jump goes to block 4.
-/

namespace Fe.Sonatina.Check.Tests

open Fe.Sonatina

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

sonatina_sidecar noRetCall "Fe/Sonatina/CheckTests/NoRetCall.sidecar.json"
sonatina_sidecar constTable1 "Fe/Sonatina/CheckTests/ConstTable1.sidecar.json"
sonatina_sidecar constTable3 "Fe/Sonatina/CheckTests/ConstTable3.sidecar.json"
sonatina_sidecar aborter "Fe/Sonatina/Stage3/Steps/S13Tests/Aborter.O0.sidecar.json"
sonatina_sidecar laneGrants "Fe/Sonatina/CheckTests/StorageLaneGrants.O0.sidecar.json"

/-- The first reason `check` refuses the sidecar for, if it does. -/
def why (s : Sidecar) : String :=
  match checkAll (fun _ => []) s with
  | .ok () => "accepted"
  | .error e => e

/-- Block `id` of function `fn` in every section of the sidecar changed by `g`. -/
def mapBlock (fn : String) (id : Nat) (g : Block → Block) (s : Sidecar) : Sidecar :=
  { s with sections := s.sections.map fun c =>
    { c with lowering := c.lowering.map fun l => { l with machine := { l.machine with
      funcs := l.machine.funcs.map fun f => if f.name == fn then
        { f with blocks := f.blocks.map fun b => if b.id == id then g b else b } else f } } } }

/-- Bytes `is` of every section's code `v`. -/
def setBytes (is : List Nat) (v : UInt8) (s : Sidecar) : Sidecar :=
  { s with sections := s.sections.map fun c =>
    { c with bytecode := ⟨is.foldl (fun d i => d.set! i v) c.bytecode.data⟩ } }

/-- `vs = call %aborts args`. -/
def callAborts (vs : List Nat) (args : List Operand := []) : Stmt :=
  ⟨vs.map (·, .int 256), .call "aborts" args⟩

/-- The block of `root` with its body and terminator as given. -/
def root (body : List Stmt) (term : Term := .unreachable) : Block → Block :=
  fun b => { b with body, term }

/-! ## A call to a function that never returns -/

/-- `v0 = call %aborts; unreachable`: refused before, for the result. -/
theorem noRetCall_ok : Check.check noRetCall = true := by decide +kernel

/-- The same call with no result, which was accepted before. -/
example : why (mapBlock "root" 0 (root [callAborts []]) noRetCall) = "accepted" := by
  decide +kernel

/-- A tuple of results the callee does not declare: none is ever bound. -/
example : why (mapBlock "root" 0 (root [callAborts [0, 1, 2]]) noRetCall) = "accepted" := by
  decide +kernel

/-- Pure instructions after the call may name its result: they never run. -/
example : why (mapBlock "root" 0 (root [callAborts [0],
    ⟨[(1, .int 256)], .bin .add (.var 0) (.imm 256 1)⟩]) noRetCall) = "accepted" := by
  decide +kernel

/-- An event after the call that reads its result: the bytes do not go on after the call. -/
example : why (mapBlock "root" 0 (root [callAborts [0],
    ⟨[], .evm .sstore [.imm 256 0, .var 0]⟩]) noRetCall)
    = "init: block0 at 0 does not match its bytes" := by decide +kernel

/-- The same event before the call, which does not read the result. -/
example : why (mapBlock "root" 0 (root [⟨[], .evm .sstore [.imm 256 0, .imm 256 1]⟩,
    callAborts [0]]) noRetCall) = "init: block0 at 0 does not match its bytes" := by
  decide +kernel

/-- A terminator that reads the result: the bytes end at the call. -/
example : why (mapBlock "root" 0 (root [callAborts [0]] (.evmReturn (.var 0) (.imm 256 0)))
    noRetCall) = "init: block0 at 0 does not match its bytes" := by decide +kernel

/-- A second call after the one that never returns. -/
example : why (mapBlock "root" 0 (root [callAborts [0], callAborts [1]]) noRetCall)
    = "init: block0 at 0 does not match its bytes" := by decide +kernel

/-- A call with an argument the callee does not take. -/
example : why (mapBlock "root" 0 (root [callAborts [0] [.imm 256 1]]) noRetCall)
    = "init: block0: an instruction outside the class" := by decide +kernel

/-- Where the callee returns its value, a call with no results is outside the class as before,
    and one with the result needs the bytes of a call that returns (a return address). -/
example : why (mapBlock "aborts" 0 (fun b => { b with term := .ret [.imm 256 0] })
    (mapBlock "root" 0 (root [callAborts []]) noRetCall))
    = "init: block0: an instruction outside the class" := by decide +kernel

example : why (mapBlock "aborts" 0 (fun b => { b with term := .ret [.imm 256 0] }) noRetCall)
    = "init: block0 at 0 does not match its bytes" := by decide +kernel

/-! ## A `br_table` on a constant scrutinee -/

theorem constTable1_ok : Check.check constTable1 = true := by decide +kernel
theorem constTable3_ok : Check.check constTable3 = true := by decide +kernel

/-- Block 0 of `root` ends in `br_table scrutinee block1 cases`. -/
def table (scrutinee : Nat) (cases : List (Nat × Nat)) (default : Option Nat := some 1) :
    Block → Block :=
  let term := Term.brTable (.imm 256 scrutinee) default
    (cases.map fun (v, d) => (Operand.imm 256 v, d))
  fun b => { b with term }

/-- The IR's scrutinee is the case the bytes do not compare equal: they go to the default. -/
example : why (mapBlock "root" 0 (table 0 [(0, 2)]) constTable1)
    = "init: block0 at 0 does not match its bytes" := by decide +kernel

/-- The bytes' scrutinee is 0 where the IR's is 1: the comparison is constant 1, whose jump goes
    to block 2, not to the default block 1 the IR selects. -/
example : why (setBytes [2] 0 constTable1) = "init: block0 at 0 does not match its bytes" := by
  decide +kernel

/-- Both scrutinees 0: the comparison is constant 1, and its jump goes to block 2, as the IR
    selects. -/
example : why (setBytes [2] 0 (mapBlock "root" 0 (table 0 [(0, 2)]) constTable1)) = "accepted" := by
  decide +kernel

/-- The same, with the jump to block 1 where the IR selects block 2. -/
example : why (setBytes [5] 0x0a (setBytes [2] 0 (mapBlock "root" 0 (table 0 [(0, 2)])
    constTable1))) = "init: block0 at 0 does not match its bytes" := by decide +kernel

/-- Three comparisons: the scrutinee 7 matches no case, and the code goes on to the default,
    block 1, after three comparisons that are constant 0. -/
example : why (setBytes [2, 10, 18] 7 (mapBlock "root" 0
    (table 7 [(0, 2), (1, 3), (2, 4)]) constTable3)) = "accepted" := by decide +kernel

/-- The scrutinee 0 matches the first case, whose comparison is constant 1, then the others,
    which are never reached. -/
example : why (setBytes [2, 10, 18] 0 (mapBlock "root" 0
    (table 0 [(0, 2), (1, 3), (2, 4)]) constTable3)) = "accepted" := by decide +kernel

/-- The IR selects block 3 by the scrutinee 1, the bytes block 4 by 2. -/
example : why (mapBlock "root" 0 (table 1 [(0, 2), (1, 3), (2, 4)]) constTable3)
    = "init: block0 at 0 does not match its bytes" := by decide +kernel

/-- A `br_table` with no default is outside the class as before. -/
example : why (mapBlock "root" 0 (table 1 [(0, 2)] none) constTable1)
    = "init: block0: a terminator outside the class" := by decide +kernel

/-! ## What the compiler wrote -/

theorem aborter_ok : Check.check aborter = true := by decide +kernel
theorem laneGrants_ok : Check.check laneGrants = true := by decide +kernel

example : Sound aborter := check_sound aborter_ok
example : Sound laneGrants := check_sound laneGrants_ok

end Fe.Sonatina.Check.Tests
