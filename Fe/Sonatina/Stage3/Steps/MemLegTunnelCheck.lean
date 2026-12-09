import Fe.Sonatina.Stage3.Steps.MemLeg
import Fe.Sonatina.Stage3.Steps.TunnelCheck

/-!
# MemLegTunnel checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/MemLegTunnel.lean` so
`MemCheck` runs without importing `MemLegSound` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.MemLegTunnel

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.MemLeg

/-- The intermediate function (untrusted): `f`'s blocks, in order, each with `f`'s value phis and
    terminator renamed by the map `infer` reads off the pair, and the statements of the output's
    block of that id, or none. -/
def mid (structs : List (String × List Ty)) (f f' : HFunc) : Option HFunc :=
  let g₀ : HFunc := { f' with blocks := f.blocks.map fun b =>
    { b with phis := b.phis.filter (fun φ => Ty.value φ.ty),
             body := ((f'.blocks.find? (·.id == b.id)).map (·.body)).getD [] } }
  (infer structs f g₀ true).map fun m =>
    { g₀ with blocks := g₀.blocks.map fun b =>
      { b with phis := b.phis.map (mapPhi (renOp m.rn)), term := b.term.mapOps (renOp m.rn) } }

/-- A pair is accepted by the legalization of the pair, or of the pair through the intermediate
    function. -/
def checkPair (structs : List (String × List Ty)) (f f' : HFunc) : Bool :=
  checkFunc structs f f' ||
    match mid structs f f' with
    | some g => checkFunc structs f g && checkTunnelH g f'
    | none => false

/-- The function the pair is checked through: the output's if it is accepted as it is (or is the
    input), else the intermediate one. -/
def gOf (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  if (decide (f' = f) || checkFunc structs f f') = true then f' else (mid structs f f').getD f'

/-- The check of a section's changed functions: each is the section's, or accepted as such, or
    through its intermediate function. -/
def secCheckT (S' : HSection) (pre : List HFunc) : Bool :=
  decide (pre.map (·.name)).Nodup &&
    pre.all fun f => match S'.module.func? f.name with
      | none => false
      | some f' => decide (f' = f) || checkPair S'.module.structs f f'

/-- Each function of `pre` is the function of its name in `S'`, accepted as the legalization of it,
    or accepted through the removal of empty blocks. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  MemLeg.secCheckUpdate S' pre || secCheckT S' pre

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.MemLegTunnel
