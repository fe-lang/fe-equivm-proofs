import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Cfg.Scope
import Fe.Sonatina.Stage3.Steps.AliasGen
import Fe.Sonatina.Stage3.Steps.PairStep

/-!
# Trivial phis: `TrivPhi` (`s3/adcex`, `s3/cfgphi`)

`cfg_cleanup` (`CfgCleanup`'s trivial-phi elimination, `licm` and `sccp` run it) removes a phi `v = phi (o p₁) (o p₂) …` whose operands
are one operand `o`, an immediate or a variable (or `v` itself, or a phi that is aliased to `o`, on a back edge), and puts `o` where `v`
was used.  `checkFunc f f'` is two hops:

* `ImmFold.mapFunc L f` (**hop A**, `AliasGen.enterSim`): each removed phi `v` is aliased to its operand `o` (`L`, the entries `(v, o)`),
  and every use of `v`, wherever it is, reads `o`.  Each entry is located at the entry of the phi's block (`AliasGen.AtEnter`, checked
  by `AliasGen.atEnterB`): `o` is an immediate or a value in scope at the entry, and the operand of the phi from every real
  predecessor is `o` or aliased to it by `L` (the phi itself, or another removed phi: `L` justifies its entries around a loop).  The
  environments and the states are equal: a refinement at `Rel.eqSub`;
* the removal of the dead phis (**hop B**) is `AdceH.checkFunc` (`Rel.eqSub`): nothing names a phi after hop A, and the checker
  verifies it.

The entries are inferred from the pair (`infer`, untrusted: `atEnterB` and `AdceH` check them), the compiler's record is not read.
-/

namespace Fe.Sonatina.Stage3.Place.TrivPhi

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The check -/

/-- The phis of `f` that `f'` lacks. -/
def lostPhis (f f' : HFunc) : List Phi :=
  let ids := f'.idSet
  f.blocks.flatMap fun b => b.phis.filter fun φ => !inSet ids φ.dst

/-- Resolve an operand through an alias map `M`. -/
def aliasOpM (M : Steps.NatMap Operand) : Operand → Operand
  | .var x => (M.find? x).getD (.var x)
  | o => o

/-- The entries `(v, o)` of the lost phis whose operands, read through the entries `L` and apart from the phi itself, are one operand
    `o` (untrusted). -/
def inferStep (lost : List Phi) (L : List (Nat × Operand)) : List (Nat × Operand) :=
  let M := Steps.NatMap.ofList L
  lost.filterMap fun φ =>
    match (φ.incoming.map fun q => aliasOpM M q.1).filter (· != .var φ.dst) with
    | o :: rest => if rest.all (· == o) then some (φ.dst, o) else none
    | [] => none

/-- Fixpoint rounds of `inferStep`, stopping as soon as the list stabilizes. -/
def inferLoop (lost : List Phi) : Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let L' := inferStep lost L
    if L' == L then L else inferLoop lost n L'

/-- The entries, from rounds of `inferStep` (a phi that takes another's alias has it once that is known). -/
def infer (f f' : HFunc) : List (Nat × Operand) :=
  let lost := lostPhis f f'
  inferLoop lost (lost.length + 1) []

/-- `f'` is `f` with the trivial phis aliased to their operands, located at their blocks' entries, and removed. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  if f'.name != f.name || f'.blocks.length != f.blocks.length then false else
  let L := infer f f'
  let S := DomScope.of f
  hPreWith S.skel S.dom && L.all (fun p => AliasGen.atEnterB f S.defs S.dom L p.1 p.2) &&
    AdceH.checkFunc structs globals (ImmFold.mapFunc L f) f'

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  unfold checkFunc at h
  split at h
  · cases h
  · simp only [DomScope.hPreWith_of, DomScope.defs_of, DomScope.dom_of, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hP, hL⟩, hA⟩ := h
    exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
      (E₃ := Rel.subEnv (HLang c I)) (AdceH.checkFunc_sound hA c I hc hg)
      (AliasGen.enterSim hP fun v o hl => AliasGen.atEnter_of_B hP (hL (v, o) (Steps.mem_of_lookup hl)))

/-- Why a pair is refused (a diagnostic). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  let L := infer f f'
  match hWhy f with
  | some (r, w) => some s!"the input fails hPre: {r} ({w})"
  | none =>
    let S := DomScope.of f
    match L.find? fun p => !AliasGen.atEnterB f S.defs S.dom L p.1 p.2 with
    | some p =>
      some s!"phi v{p.1} is not aliased to an operand located at its block's entry (an immediate or a value in scope at the entry, and on every edge from a predecessor the phi's operand it or aliased to it)"
    | none => AdceH.whyFunc structs globals (ImmFold.mapFunc L f) f'

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its trivial phis substituted and
    removed (`checkFunc`). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  PairStep.secCheckUpdateWith (fun S => checkFunc S.module.structs S.module.globals) S' pre

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  PairStep.checkUpdateWith (fun S => checkFunc S.module.structs S.module.globals) h' init runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' :=
  PairStep.secCheckUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ hc I => checkFunc_sound hc _ I rfl rfl) h

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' :=
  PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ _ hc I => checkFunc_sound hc _ I rfl rfl) he

/-- Putting functions back keeps the globals, struct types and symbols that `GlobalsRead` reads. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic :=
  PairStep.checkUpdateWith_globalsRead hr

end Fe.Sonatina.Stage3.Place.TrivPhi
