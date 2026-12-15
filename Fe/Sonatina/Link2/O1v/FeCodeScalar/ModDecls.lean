import Fe.Sonatina.H.Syntax

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H

noncomputable def mStructs : List (String × List Ty) :=
  [("layout_0", [Fe.Sonatina.Ty.int 256]), ("layout_1", [Fe.Sonatina.Ty.int 256]), ("layout_2", []), ("layout_3", [Fe.Sonatina.Ty.struct "layout_2"]), ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]), ("layout_5", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256])]

noncomputable def mGlobals : List HGlobal :=
  []

noncomputable def mLim : Option Nat := some 0

noncomputable def mSyms : List String :=
  ["."]

end Fe.Link2.O1v.FeCodeScalar
