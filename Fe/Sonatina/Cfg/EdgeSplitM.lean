import Fe.Sonatina.Cfg.EdgeSplit
import Fe.Sonatina.Cfg.MInst

/-!
# The machine IR's edge-split check (`s3/slice2/SHARED.md` §1.6, §1.8)

`edge_split` at the machine IR is the generic check (`Cfg/EdgeSplit.lean`) at its syntax (`mSyn`,
`Cfg/MInst.lean`), with `mPre` as the check of the input alone: its dominator tree and strict SSA.
A `br` or `br_table` the output turned into a `jump` evaluates operands the output does not, and
the definedness invariant (`Defined.lean`) of the input, which these give, says they are words.
`checkFunc` (`Steps/Validate.lean`) runs `checkEdgeSplit mSyn mPre`; the proof that it is sound
is `edgeSplit_stepSound` (`Cfg/EdgeSplitMSound.lean`).
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina Fe.Sonatina.Steps

/-- The machine IR's check of the input alone: its dominator tree valid, and strict SSA on it. -/
def mPre (f : Func) : Bool :=
  let T := domTree f
  T.valid f && ssa f T

end Fe.Sonatina.Cfg
