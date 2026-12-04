import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Cfg.MergeH

/-!
# Dead code elimination that also removes the blocks it empties (`s3/merge`)

`AdceH.checkFunc` checks a dead code step that keeps the blocks.  `mem_adce` and `evm_legalize_adce`
(`AdceSolver::run_dce` and the `CfgCleanup` that ends it) also remove blocks: the blocks whose
statements are all dead become lone `jump`s, and the cleanup removes them and retargets the edges into
them.  A pair that does both is checked in two hops through an inferred function (`Cfg.checkVia`):

- `infer f f'`: `f` with the dead statements and phis removed and the blocks kept, from the output: a
  block the output has gets the output's statements and the phis of the output's, by destination, with the
  input's operands; a block it lacks is emptied (no phi, no statement); every terminator is the input's.
- the first hop `AdceH.checkFunc structs f g` accepts the removal of statements and phis;
- the second hop `checkTunnelH g f'` accepts the removal of the empty blocks (`Cfg/Tunnel.lean`: the edges
  into a removed block retargeted, the phis' operands renamed).

`checkFunc_sound` says the pair is a `FuncSim` at `Rel.eqSub`: `FuncSim.trans_eqWith`.  What it does not
cover is what neither hop covers: a removed block with a statement that is not dead, a terminator that
changed its kind (`br` to `jump`), a branch with a dead condition.
-/

namespace Fe.Sonatina.Cfg.AdceVia

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- The function between the two hops, from the pair. -/
def infer (f f' : HFunc) : Option HFunc :=
  some { f with blocks := f.blocks.map fun b =>
    match f'.blocks.find? (·.id == b.id) with
    | some b' => { b with phis := b.phis.filter fun φ => b'.phis.any (·.dst == φ.dst), body := b'.body }
    | none => { b with phis := [], body := [] } }

/-- The check of a dead code step that also removes the blocks it empties. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  checkVia (AdceH.checkFunc structs globals) checkTunnelH infer f f'

/-- An accepted pair is a `FuncSim` at equality with the output's environment binding less, in every
    context whose struct types are `structs` and globals `globals`. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f :=
  checkVia_funcSim (E₁ := Rel.subEnv (HLang c I)) (E₂ := Eq) (E₃ := Rel.subEnv (HLang c I))
    (fun _ _ h' => AdceH.checkFunc_sound h' c I hc hg) (fun _ _ h' => tunnelH_funcSim h' c I) h

end Fe.Sonatina.Cfg.AdceVia
