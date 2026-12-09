import Fe.Sonatina.Link2.FuncSim
import Fe.Sonatina.Link2.FeConstant

/-!
# Slice S1: FeConstant's arm body, as a function (`s4/link2/POC-PLAN.md` §3.3, tip T2c)

`funcSim` for `__FeConstant_recv_0_0` (FeConstant's `answer` arm, `recv0::arm0`), kernel-checked, against the program
and module tip T0's deployment theorem uses (`Link2/FeConstant.lean`): `P`, the spec-ir of corpus v23-l2's
`feproofs/O0/FeConstant` (`Tests/FeConstant.O0.spec-ir{,.library}.json`), and `irU`, the chain instance's module
`ir_unoptimized` (`Stage3/Steps/S13Tests/FeConstant.O0.sidecar.json`, corpus v23's).  The record `arm0Rec` is the
compiler's, from the same compile's lowering record (`records`, `Link2/FeConstant.lean`).  A function-level theorem:
nothing contract-level is claimed here.
-/

namespace Fe.Link2.FeConstant

/-- The plan of `__FeConstant_recv_0_0() -> i256 { jump 1; return 42.i256 }`, the compiler's (`records`): `define v0 =
    const 42` is nothing, `v0` held as the immediate `42.i256`, which the `return` returns. -/
def arm0Rec : FnRec := records.«__FeConstant_recv_0_0»

/-- FeConstant's `answer` arm, as a function: `__FeConstant_recv_0_0` simulates `recv0::arm0`. -/
theorem arm0_sim : FuncSim P irU.module arm0Rec :=
  checkFn_sound (fs := [arm0Rec]) (by decide +kernel) (List.mem_singleton_self _)

end Fe.Link2.FeConstant
