import Fe.Sonatina.Link2.Plan
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Link2Plan_0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Link2Plan_1

namespace Fe.Link2.O1v.FeCodeScalar

noncomputable def records : List Fe.Link2.FnRec :=
  ([rec_0, rec_1, rec_2, rec_3, rec_4, rec_5, rec_6, rec_7, rec_8, rec_9, rec_10, rec_11, rec_12, rec_13, rec_14, rec_15] ++ ([rec_16, rec_17, rec_18, rec_19, rec_20, rec_21, rec_22, rec_23, rec_24, rec_25, rec_26, rec_27, rec_28, rec_29, rec_30, rec_31] ++ [rec_32, rec_33, rec_34]))

noncomputable def link2Plan : Fe.Link2.Plan := { fns := records, uncovered := [] }

end Fe.Link2.O1v.FeCodeScalar
