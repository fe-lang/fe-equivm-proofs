import Fe.Sonatina.Stage3.Steps.MemLegTunnelCheck
import Fe.Sonatina.Stage3.Steps.PipeData
import Fe.Sonatina.Stage3.Steps.S13Check
import Fe.Sonatina.Stage3.Steps.TunnelCheck

/-!
# Memory legalization (`Mem`) pure core checker

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/Mem.lean`. When
`rawMemoryCleanup` is empty (as in `-O0` sidecars), `Mem.checkCore` checks all three
memory-legalization steps without importing `Group.lean` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Mem

open Fe.Sonatina Fe.Sonatina.H

/-- `legalize_edge_split` is accepted if each function it lists, as it was before the pass, is the
    function of its name in the object after the pass (the first argument) or that function is its
    edge split (`S13.checkUpdate`). -/
def checkLegalizeEdgeSplit (h : H.Object) (c : Pre.Changed) : Bool := S13.checkUpdate h c.init c.runtime

/-- The composite legalization (`mem_legalize` with the `dead_slots` and `mem_adce` steps of
    `mem_cleanup`) is accepted if each function it lists, as it was after `legalize_edge_split`, is the
    function of its name in the object after the last of those steps (the first argument) or that
    function is its legalization (`MemLeg.checkFunc`, tier 2b). -/
def checkMemLegalize (h : H.Object) (c : Pre.Changed) : Bool :=
  MemLegTunnel.checkUpdate h c.init c.runtime

/-- The `mem_cfg_cleanup` steps are accepted if each function they list, as it was before its first
    such step, is the function of its name in the object after them (the first argument) or that
    function is it with some empty `jump` blocks removed (`Tunnel.checkUpdate`). -/
def checkMemCfgCleanup (h : H.Object) (c : Pre.Changed) : Bool := Tunnel.checkUpdate h c.init c.runtime

/-- Pure core check of the three memory-legalization steps (`legalize_edge_split`, `mem_legalize`,
    `mem_cfg_cleanup`), omitting `Group.check Group.rawPasses` so leaf proof files do not import
    `Group.lean` when `rawMemoryCleanup` is empty. -/
def checkCore (m : Rec) (h₀ : H.Object) : Bool :=
  let h₃ := Group.before m.rawMemoryCleanup h₀
  let h₂ := m.memCfgCleanup.before h₃
  let h₁ := m.memLegalize.before h₂
  checkLegalizeEdgeSplit h₁ m.legalizeEdgeSplit && checkMemLegalize h₂ m.memLegalize &&
    checkMemCfgCleanup h₃ m.memCfgCleanup

end Fe.Sonatina.Stage3.Place.Mem
