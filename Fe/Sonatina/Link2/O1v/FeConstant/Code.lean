import Fe.Sonatina.Link2.O1v.FeConstant.Bin
import Fe.Sonatina.Link2.O1v.FeConstant.Slice1Data

namespace Fe.Link2.O1v.FeConstant

theorem code_runtime : s.code "runtime" = runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem code_init : s.code "init" = initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

end Fe.Link2.O1v.FeConstant
