import Fe.Sonatina.Cfg.EdgeSplit
import Fe.Sonatina.Cfg.MInst

/-!
# The machine IR's edge-split check (`s3/slice2/SHARED.md` §1.6, §1.8)

`edge_split` at the machine IR is the generic check (`Cfg/EdgeSplit.lean`) at its syntax (`mSyn`,
`Cfg/MInst.lean`), with `mPre` as the check of the input alone: its dominator tree and strict SSA.
A `br` or `br_table` the output turned into a `jump` evaluates operands the output does not, and
the definedness invariant (`Defined.lean`) of the input, which these give, says they are words.
`checkFunc` (`Steps/Validate.lean`) runs `checkEdgeSplit mSyn mPre`; the proof that it is sound
is `edgeSplit_stepSp` (`Steps/SpillEdgeSplit.lean`).
-/

namespace Fe.Sonatina.Cfg

end Fe.Sonatina.Cfg
