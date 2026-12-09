import Fe.Sonatina.Cfg.DefinedH
import Fe.Sonatina.Cfg.EnvFacts
import Fe.Sonatina.Cfg.Rename

/-!
# Shared per-function scope and lookup maps

The pure executable definitions (`natSet`, `inSet`, `HFunc.idSet`, `HFunc.tyMap`,
`HFunc.blockMap`, `HFunc.defMap`, `hPreWith`, `DomScope`) live in `Fe.Sonatina.H.Skel` so
lightweight leaf checkers can import them without pulling in `H.Sem` or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

theorem HFunc.tyMap_find?_declsOf (f : HFunc) (x : Nat) : f.tyMap.find? x = (declsOf f).lookup x :=
  NatMap.find?_ofList f.decls x

end Fe.Sonatina.Cfg
