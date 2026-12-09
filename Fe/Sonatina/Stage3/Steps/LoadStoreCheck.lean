import Fe.Sonatina.H.Layout

/-!
# Lightweight `LoadStore.locatedB` checker definition

Pure executable definition for `LoadStore.locatedB`, with no dependency on `H.Sem`, `EVMLean`,
or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.LoadStore

open Fe.Sonatina Fe.Sonatina.H

def locatedB (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let F := f.skel
  let D := Steps.defsOf F
  let T := Steps.domTree F
  L.all fun p => f.blocks.any fun b => b.body.zipIdx.any fun q =>
    q.1.dsts.any (·.1 == p.1) && Steps.useOk D T b.id q.2 p.2

end Fe.Sonatina.Stage3.Place.LoadStore
