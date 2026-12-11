import Fe.Sonatina.Cfg.EdgeSplitMCheck
import Fe.Sonatina.Steps.CfgCleanup
import Fe.Sonatina.Steps.BranchCanon
import Fe.Sonatina.Steps.Coalesce
import Fe.Sonatina.Steps.LowerSwitches
import Fe.Sonatina.Steps.Adce
import Fe.Sonatina.Steps.Record
import Fe.Sonatina.Steps.SchemasStep
import Fe.Sonatina.Steps.GvnRewrite
import Fe.Sonatina.Steps.GvnPrune
import Fe.Sonatina.Steps.SccpPrune
import Fe.Sonatina.Sidecar

/-!
# Executable validation of a record of machine steps (`Validate.lean` split)

Pure executable definitions for `validateWith`, `validate`, and `Sidecar.validate`, split out from
`Steps/Validate.lean` so kernel-checked `Validate` leaf modules do not import `Fe.Sonatina.Interp`,
`Steps.Oracle`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Steps

/-- The module with the functions `fs` in place of those of the same name. -/
def _root_.Fe.Sonatina.Module.update (M : Module) (fs : List Func) : Module :=
  { M with funcs := M.funcs.map fun g => (fs.find? (·.name == g.name)).getD g }

theorem Module.update_func? (M : Module) (fs : List Func) (name : String) :
    (M.update fs).func? name = (M.func? name).map fun g => (fs.find? (·.name == g.name)).getD g := by
  unfold Module.update Module.func?
  rw [List.find?_map]
  congr 2
  funext g
  simp only [Function.comp]
  cases h : fs.find? (·.name == g.name) with
  | none => rfl
  | some r =>
    have := List.find?_some h
    simp only [beq_iff_eq] at this
    simp [this]

/-- Each function's instruction ids, per block (`FuncSnap.insts`): the latest first. -/
abbrev IdTab := List (String × List (List Nat))

/-- The check of one function by a step kind, given the pass's summary table, the input
    function, its instruction ids, the output snapshot, and the step's facts on the function.
    A kind that reads no facts rejects a step with any. -/
def checkFunc : StepKind → Option (List Summary) → Func → Option (List (List Nat)) → FuncSnap →
    Schemas.StepFacts → Bool
  | .edgeSplit, _, f, _, s, F => noFacts F && Cfg.checkEdgeSplit Cfg.mSyn Cfg.mPre f s.func
  | .cfgCleanup, O, f, ids, s, F => noFacts F && checkCfgCleanup O f ids s
  | .branchCanonicalize, _, f, ids, s, F => noFacts F && checkBranchCanon f ids s
  | .branchConditions, _, f, ids, s, F => noFacts F && checkBranchCanon f ids s
  | .coalesceCopies, _, f, ids, s, F => noFacts F && checkCoalesce f ids s
  | .lowerSwitches, _, f, ids, s, F => noFacts F && checkLowerSwitches f ids s
  | .knownBitsSimplify, _, f, ids, s, F => Schemas.checkKnownBitsSimplify f ids s F
  | .sccpFold, _, f, ids, s, F => Schemas.checkSccpFold f ids s F
  | .sccpPrune, _, f, ids, s, F => Schemas.checkSccpPrune f ids s F
  | .scalarCanonicalize, _, f, ids, s, F => Schemas.checkScalarCanonicalize f ids s F
  | .adce, _, f, ids, s, F => checkAdce f ids s F
  | .gvnRewrite, _, f, ids, s, F => Schemas.checkGvnRewrite f ids s F
  | .gvnPrune, _, f, ids, s, F => Schemas.checkGvnPrune f ids s F

/-- `g` has the parameters and results of `f`. -/
def sameSig (f g : Func) : Bool := decide (g.params = f.params) && decide (g.rets = f.rets)

/-- A step: every function it lists exists in the input, is renamed to nothing, keeps its
    signature, is well formed in the input module (whose signatures it keeps) with its
    instruction ids, and passes its kind's check, which reads the step's facts on it. -/
def checkStep (k : StepKind) (syms : List String) (O : Option (List Summary)) (M : Module)
    (I : IdTab) (fs : List FuncStep) : Bool :=
  fs.all fun s => s.out.func.name == s.func && s.out.wf M.sig syms &&
    (M.func? s.func).any fun f =>
      sameSig f s.out.func && checkFunc k O f (I.lookup s.func) s.out s.facts

/-- A step's output module. -/
def stepOut (M : Module) (fs : List FuncStep) : Module := M.update (fs.map (·.out.func))

/-- A step's output instruction ids. -/
def stepIds (I : IdTab) (fs : List FuncStep) : IdTab := fs.map (fun s => (s.func, s.out.insts)) ++ I

/-! ## Replaying a record -/

/-- One step from a module and its instruction ids: checked, its output substituted. -/
def validateStep (p : Pass) (syms : List String) (MI : Module × IdTab) (st : Step) :
    Option (Module × IdTab) :=
  if checkStep st.kind syms p.funcBehavior MI.1 MI.2 st.funcs then
    some (stepOut MI.1 st.funcs, stepIds MI.2 st.funcs)
  else none

/-- One pass from a module and its instruction ids: its summary table checked against the
    module, then each step checked and its output substituted. -/
def validatePass (p : Pass) (syms : List String) (MI : Module × IdTab) : Option (Module × IdTab) :=
  if SummariesOk p.funcBehavior MI.1 then p.steps.foldlM (validateStep p syms) MI else none

/-- The instruction ids of the lowered functions. -/
def MachineSteps.ids (r : MachineSteps) : IdTab := r.lowered.map fun s => (s.func.name, s.insts)

/-- `F` has the functions of `M`, by name (the machine IR prints them in another order than
    the record lists them). -/
def sameFuncs (M F : Module) : Bool :=
  F.funcs.all (fun f => decide (M.func? f.name = some f)) &&
    M.funcs.all (fun g => decide (F.func? g.name = some g))

theorem sameFuncs_func? {M F : Module} (h : sameFuncs M F = true) (n : String) :
    F.func? n = M.func? n := by
  simp only [sameFuncs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  cases hF : F.func? n with
  | some f =>
    have hn : f.name = n := by simpa using List.find?_some hF
    rw [← hn, h.1 f (List.mem_of_find?_eq_some hF)]
  | none =>
    cases hM : M.func? n with
    | none => rfl
    | some g =>
      have hn : g.name = n := by simpa using List.find?_some hM
      have := h.2 g (List.mem_of_find?_eq_some hM)
      rw [hn, hF] at this; cases this

theorem sameFuncs_wf {syms : List String} {M F : Module} (h : sameFuncs M F = true)
    (hM : M.wf syms = true) : F.wf syms = true := by
  have hsig : F.sig = M.sig := funext fun n => by simp only [Module.sig, sameFuncs_func? h n]
  simp only [sameFuncs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  unfold Module.wf
  rw [hsig]
  exact List.all_eq_true.mpr fun f hf =>
    List.all_eq_true.mp hM f (List.mem_of_find?_eq_some (h.1 f hf))

/-- Validate a record against the final machine IR, with only the step kinds `allowed`, for a
    section with the symbol names `syms`. -/
def validateWith (allowed : List StepKind) (syms : List String) (r : MachineSteps)
    (final : Module) : Bool :=
  r.kinds.all allowed.contains && (r.module final.structs).wf syms && r.lowered.all FuncSnap.idsOk &&
    match r.passes.foldlM (fun MI p => validatePass p syms MI) (r.module final.structs, r.ids) with
    | some MI => sameFuncs MI.1 final
    | none => false

/-- The step kinds with a `StepSound` proof (`StepKind.proved_sound`), the only kinds `validate`
    accepts: every kind (`StepKind.all`), `known_bits_simplify` with its demand rounds switched
    off (`demandRounds`). -/
def StepKind.proved : List StepKind :=
  [.edgeSplit, .cfgCleanup, .branchCanonicalize, .branchConditions, .coalesceCopies, .sccpFold,
    .knownBitsSimplify, .lowerSwitches, .scalarCanonicalize, .adce, .gvnRewrite, .gvnPrune,
    .sccpPrune]

/-- Validate a record against the final machine IR, with the proved step kinds only. -/
def validate (syms : List String) (r : MachineSteps) (final : Module) : Bool :=
  validateWith StepKind.proved syms r final

/-- Both sections' own records (`Sidecar.stepsOf`) validate against their own machine IR, under
    their own symbols, with the proved kinds. -/
def _root_.Fe.Sonatina.Sidecar.validate (s : Sidecar) : Bool :=
  Fe.Sonatina.Steps.validate (s.symbolsOf "runtime") (s.stepsOf "runtime")
      (s.machineOf "runtime") &&
    Fe.Sonatina.Steps.validate (s.symbolsOf "init") (s.stepsOf "init") (s.machineOf "init")

end Fe.Sonatina.Steps
