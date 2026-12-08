import Fe.Sonatina.Link2.FuncSim
import Fe.Sonatina.Link2.FeConstant

/-!
# Slice S1: FeConstant's arm body, as a function (`s4/link2/POC-PLAN.md` §3.3, tip T2c)

`funcSim` for `__FeConstant_recv_0_0` (FeConstant's `answer` arm, `recv0::arm0`), kernel-checked, against the program
and module tip T0's deployment theorem uses (`Link2/FeConstant.lean`): `P`, the spec-ir of corpus v21's
`feproofs/O0/FeConstant` (`Tests/FeConstant.O0.spec-ir{,.library}.json`), and `irU`, the chain instance's module
`ir_unoptimized` (`Stage3/Steps/S13Tests/FeConstant.O0.sidecar.json`, corpus v21's).  The record `arm0Rec` is written
by hand.  A function-level theorem: nothing contract-level is claimed here.
-/

namespace Fe.Link2.FeConstant

/-- The plan of `__FeConstant_recv_0_0() -> i256 { jump 1; return 42.i256 }`: `define v0 = const 42` is nothing, `v0`
    held as the immediate `42.i256`, which the `return` returns. -/
def arm0Rec : FnRec where
  symbol := "__FeConstant_recv_0_0"
  origin := .body P.fn.«FeConstant::FeConstant::recv0::arm0».id [] false
  params := []
  ret := .word 256 false
  prologue := []
  blocks := [(0, [1])]
  helpers := []
  values := [(0, .imm 256 42)]
  roots := []
  stmts := [(0, [⟨1, 0, 0⟩])]
  phis := []

/-- FeConstant's `answer` arm, as a function: `__FeConstant_recv_0_0` simulates `recv0::arm0`. -/
theorem arm0_sim : FuncSim P irU.module arm0Rec := checkFn_sound (by decide +kernel)

end Fe.Link2.FeConstant
