import Fe.Sonatina.H.Layout

/-!
# Lightweight `LoadStore.locatedB` checker definition

Pure executable definition for `LoadStore.locatedB`, with no dependency on `H.Sem`, `EVMLean`,
or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.LoadStore

open Fe.Sonatina Fe.Sonatina.H

/-- `locatedB` using precomputed `defMap`, `defs`, and `domTree` with O(1) `useOkE`. -/
def locatedBM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (L : List (Nat × Operand)) : Bool :=
  L.all fun p => match dm.find? p.1 with
    | some (b, k, _) => Steps.useOkE D T b k p.2
    | none => false

/-- Each entry of `L` is the result of a statement of `f`, and its value, if it is one, is in scope there. -/
def locatedB (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let F := f.skel
  locatedBM f.defMap (Steps.defsOf F) (Steps.domTree F) L

end Fe.Sonatina.Stage3.Place.LoadStore
