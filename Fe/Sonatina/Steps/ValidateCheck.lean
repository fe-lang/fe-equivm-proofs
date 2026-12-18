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
import Fe.Sonatina.Steps.ConstCallArgsCheck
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
  | .constCallArgs, _, _, _, _, _ => false
  | .scheduleHashStores, _, f, _, s, F => noFacts F && decide (s.func = f)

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
    .sccpPrune, .scheduleHashStores]

/-- Validate a record against the final machine IR, with the proved step kinds only. -/
def validate (syms : List String) (r : MachineSteps) (final : Module) : Bool :=
  validateWith StepKind.proved syms r final

/-- Both sections' own records (`Sidecar.stepsOf`) validate against their own machine IR, under
    their own symbols, with the proved kinds. -/
def _root_.Fe.Sonatina.Sidecar.validate (s : Sidecar) : Bool :=
  Fe.Sonatina.Steps.validate (s.symbolsOf "runtime") (s.stepsOf "runtime")
      (s.machineOf "runtime") &&
    Fe.Sonatina.Steps.validate (s.symbolsOf "init") (s.stepsOf "init") (s.machineOf "init")

/-! ## Pass-range decomposition of `validate` -/

/-- Pure state transition of one pass (updating module and instruction ids without running checks). -/
def passOut (MI : Module × IdTab) (p : Pass) : Module × IdTab :=
  p.steps.foldl (fun mi st => (stepOut mi.1 st.funcs, stepIds mi.2 st.funcs)) MI

/-- Pure state after replaying the first `k` passes of `r`. -/
def stateAt (r : MachineSteps) (structs : List (String × List Ty)) (k : Nat) : Module × IdTab :=
  (r.passes.take k).foldl passOut (r.module structs, r.ids)

/-- Check passes `[lo, hi)` of `r` starting from `stateAt r structs lo`. -/
def validatePassRange (syms : List String) (r : MachineSteps) (structs : List (String × List Ty))
    (lo hi : Nat) : Bool :=
  (((r.passes.drop lo).take (hi - lo)).foldlM (fun MI p => validatePass p syms MI)
    (stateAt r structs lo)).isSome

/-- Header and final-module check for `validateWith` without running any pass checks. -/
def validateHeader (allowed : List StepKind) (syms : List String) (r : MachineSteps)
    (final : Module) : Bool :=
  r.kinds.all allowed.contains && (r.module final.structs).wf syms && r.lowered.all FuncSnap.idsOk &&
    sameFuncs (stateAt r final.structs r.passes.length).1 final

/-- Check that `rs` partitions `[0, r.passes.length)`. -/
def validatePassesCover (r : MachineSteps) (rs : List (Nat × Nat)) : Bool :=
  rs.foldl (fun acc (p : Nat × Nat) => if acc = some p.1 ∧ p.1 ≤ p.2 then some p.2 else none)
    (some 0) == some r.passes.length

private theorem foldlM_validateStep_eq (p : Pass) (syms : List String) :
    ∀ (ss : List Step) (MI MI' : Module × IdTab),
      ss.foldlM (validateStep p syms) MI = some MI' →
      MI' = ss.foldl (fun mi st => (stepOut mi.1 st.funcs, stepIds mi.2 st.funcs)) MI
  | [], MI, MI', h => by simp at h; exact h.symm
  | st :: ss, MI, MI', h => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hv : validateStep p syms MI st with
    | none => rw [hv] at h; cases h
    | some MI₁ =>
      rw [hv] at h
      unfold validateStep at hv
      split at hv
      · cases hv
        exact foldlM_validateStep_eq p syms ss _ MI' h
      · cases hv

private theorem validatePass_eq (p : Pass) (syms : List String) {MI MI' : Module × IdTab}
    (h : validatePass p syms MI = some MI') : MI' = passOut MI p := by
  unfold validatePass at h
  split at h
  · exact foldlM_validateStep_eq p syms p.steps MI MI' h
  · cases h

private theorem foldlM_validatePass_eq (syms : List String) :
    ∀ (ps : List Pass) (MI MI' : Module × IdTab),
      ps.foldlM (fun mi p => validatePass p syms mi) MI = some MI' →
      MI' = ps.foldl passOut MI
  | [], MI, MI', h => by simp at h; exact h.symm
  | p :: ps, MI, MI', h => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hv : validatePass p syms MI with
    | none => rw [hv] at h; cases h
    | some MI₁ =>
      rw [hv] at h
      have h1 := validatePass_eq p syms hv
      subst h1
      exact foldlM_validatePass_eq syms ps _ MI' h

private theorem foldlM_append_option {α β : Type} (f : β → α → Option β) :
    ∀ (xs ys : List α) (b : β),
      (xs ++ ys).foldlM f b = (xs.foldlM f b).bind (ys.foldlM f)
  | [], ys, b => rfl
  | x :: xs, ys, b => by
    simp only [List.cons_append, List.foldlM_cons, bind, Option.bind]
    cases f b x with
    | none => rfl
    | some b' => exact foldlM_append_option f xs ys b'

private theorem foldl_range_none (rs : List (Nat × Nat)) :
    rs.foldl (fun acc (p : Nat × Nat) => if acc = some p.1 ∧ p.1 ≤ p.2 then some p.2 else none)
      none = none := by
  induction rs with
  | nil => rfl
  | cons _ _ ih => simpa using ih

private theorem foldlM_validatePass_of_ranges (syms : List String) (ps : List Pass) (MI₀ : Module × IdTab) :
    ∀ (lo : Nat) (rs : List (Nat × Nat)),
      rs.foldl (fun acc (p : Nat × Nat) => if acc = some p.1 ∧ p.1 ≤ p.2 then some p.2 else none)
        (some lo) = some ps.length →
      (∀ r ∈ rs, (((ps.drop r.1).take (r.2 - r.1)).foldlM (fun mi p => validatePass p syms mi)
        ((ps.take r.1).foldl passOut MI₀)).isSome = true) →
      (ps.drop lo).foldlM (fun mi p => validatePass p syms mi) ((ps.take lo).foldl passOut MI₀) =
        some (ps.foldl passOut MI₀)
  | lo, [], hcov, _ => by
    simp only [List.foldl_nil, Option.some.injEq] at hcov
    rw [hcov, List.drop_length, List.take_length]; rfl
  | lo, (a, b) :: rs, hcov, hr => by
    simp only [List.foldl_cons] at hcov
    split at hcov
    · next hc =>
      obtain ⟨heq, hab⟩ := hc
      injection heq with hlo; subst hlo
      have hsplit : ps.drop lo = (ps.drop lo).take (b - lo) ++ ps.drop b := by
        have := (List.take_append_drop (b - lo) (ps.drop lo)).symm
        rwa [List.drop_drop, Nat.add_sub_of_le hab] at this
      have htake : ps.take b = ps.take lo ++ (ps.drop lo).take (b - lo) := by
        have h1 := List.take_append_drop lo (ps.take b)
        rw [List.take_take, Nat.min_eq_left hab, List.drop_take] at h1
        exact h1.symm
      have hchunk := hr (lo, b) (List.mem_cons_self ..)
      cases hck : ((ps.drop lo).take (b - lo)).foldlM (fun mi p => validatePass p syms mi)
          ((ps.take lo).foldl passOut MI₀) with
      | none => rw [hck] at hchunk; cases hchunk
      | some MI₁ =>
        have hMI₁ : MI₁ = (ps.take b).foldl passOut MI₀ := by
          rw [htake, List.foldl_append]
          exact foldlM_validatePass_eq syms _ _ _ hck
        rw [hsplit, foldlM_append_option, hck, Option.bind_some, hMI₁]
        exact foldlM_validatePass_of_ranges syms ps MI₀ b rs hcov
          (fun r hm => hr r (List.mem_cons_of_mem _ hm))
    · rw [foldl_range_none] at hcov; cases hcov

/-- Prove `validateWith allowed syms r final = true` from `validateHeader`, `validatePassesCover`,
    and per-chunk `validatePassRange` proofs. -/
theorem validateWith_of_ranges {allowed : List StepKind} {syms : List String} {r : MachineSteps}
    {final : Module} {rs : List (Nat × Nat)}
    (hh : validateHeader allowed syms r final = true)
    (hcov : validatePassesCover r rs = true)
    (hr : ∀ rng ∈ rs, validatePassRange syms r final.structs rng.1 rng.2 = true) :
    validateWith allowed syms r final = true := by
  simp only [validateHeader, Bool.and_eq_true] at hh
  obtain ⟨⟨⟨hk, hwf⟩, hids⟩, hsf⟩ := hh
  simp only [validatePassesCover, beq_iff_eq] at hcov
  have hfold := foldlM_validatePass_of_ranges syms r.passes (r.module final.structs, r.ids) 0 rs hcov
    (fun rng hm => hr rng hm)
  simp only [List.drop_zero, List.take_zero, List.foldl_nil] at hfold
  unfold validateWith
  rw [hfold]
  simp only [stateAt, List.take_length] at hsf
  simp [hk, hwf, hids, hsf]

/-- Prove `Steps.validate syms r final = true` from `validateHeader`, `validatePassesCover`,
    and per-chunk `validatePassRange` proofs. -/
theorem validate_of_ranges {syms : List String} {r : MachineSteps} {final : Module} {rs : List (Nat × Nat)}
    (hh : validateHeader StepKind.proved syms r final = true)
    (hcov : validatePassesCover r rs = true)
    (hr : ∀ rng ∈ rs, validatePassRange syms r final.structs rng.1 rng.2 = true) :
    validate syms r final = true :=
  validateWith_of_ranges hh hcov hr

/-! ## Root-preserving validation (allowing machine-stage `const_call_args`) -/

/-- The proved step kinds plus machine-stage `const_call_args` (sidecar version 17). -/
def StepKind.provedWithConstCallArgs : List StepKind :=
  .constCallArgs :: StepKind.proved

/-- One pass with protected `roots`: a non-empty pass of `const_call_args` steps is checked
    module-wide by `ConstCallArgs.checkStep`; every other pass is checked by `validatePass`. -/
def validatePassRoots (roots : List String) (p : Pass) (syms : List String)
    (MI : Module × IdTab) : Option (Module × IdTab) :=
  if p.steps.all (fun st => st.kind == .constCallArgs) && !p.steps.isEmpty then
    p.steps.foldlM (fun mi st =>
      if ConstCallArgs.checkStep roots syms mi.1 st.funcs then
        some (stepOut mi.1 st.funcs, stepIds mi.2 st.funcs)
      else none) MI
  else
    validatePass p syms MI

/-- Validate a record against the final machine IR, allowing `const_call_args` outside `roots`. -/
def validateWithRoots (roots : List String) (allowed : List StepKind) (syms : List String)
    (r : MachineSteps) (final : Module) : Bool :=
  r.kinds.all allowed.contains && (r.module final.structs).wf syms && r.lowered.all FuncSnap.idsOk &&
    match r.passes.foldlM (fun MI p => validatePassRoots roots p syms MI)
        (r.module final.structs, r.ids) with
    | some MI => sameFuncs MI.1 final
    | none => false

/-- Validate a record against the final machine IR with `StepKind.provedWithConstCallArgs`,
    protecting `roots` from signature changes. -/
def validateRoot (roots : List String) (syms : List String) (r : MachineSteps)
    (final : Module) : Bool :=
  validateWithRoots roots StepKind.provedWithConstCallArgs syms r final

/-- The entry function of section `name` in the sidecar's target object, if declared. -/
def _root_.Fe.Sonatina.Sidecar.entryOf (s : Sidecar) (name : String) : Option String :=
  (s.objects.find? (·.name == s.object)).bind fun obj =>
    (obj.sections.find? (·.name == name)).map (·.entry)

/-- Validate one section of a sidecar protecting its declared entry function (falling back to
    `validate` when no entry is declared). -/
def _root_.Fe.Sonatina.Sidecar.validateSecEntry (s : Sidecar) (name : String) : Bool :=
  match s.entryOf name with
  | some e => validateRoot [e] (s.symbolsOf name) (s.stepsOf name) (s.machineOf name)
  | none => Fe.Sonatina.Steps.validate (s.symbolsOf name) (s.stepsOf name) (s.machineOf name)

/-- Both sections' own records validate against their own machine IR, allowing machine-stage
    `const_call_args` on non-entry helpers. -/
def _root_.Fe.Sonatina.Sidecar.validateEntry (s : Sidecar) : Bool :=
  s.validateSecEntry "runtime" && s.validateSecEntry "init"

/-- Check passes `[lo, hi)` of `r` with protected `roots`, starting from `stateAt r structs lo`. -/
def validatePassRangeRoot (roots : List String) (syms : List String) (r : MachineSteps)
    (structs : List (String × List Ty)) (lo hi : Nat) : Bool :=
  (((r.passes.drop lo).take (hi - lo)).foldlM (fun MI p => validatePassRoots roots p syms MI)
    (stateAt r structs lo)).isSome

private theorem foldlM_constCallArgs_eq (roots syms : List String) :
    ∀ (ss : List Step) (MI MI' : Module × IdTab),
      ss.foldlM (fun mi st =>
        if ConstCallArgs.checkStep roots syms mi.1 st.funcs then
          some (stepOut mi.1 st.funcs, stepIds mi.2 st.funcs)
        else none) MI = some MI' →
      MI' = ss.foldl (fun mi st => (stepOut mi.1 st.funcs, stepIds mi.2 st.funcs)) MI
  | [], MI, MI', h => by simp at h; exact h.symm
  | st :: ss, MI, MI', h => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hc : ConstCallArgs.checkStep roots syms MI.1 st.funcs <;> simp [hc] at h
    exact foldlM_constCallArgs_eq roots syms ss _ MI' h

private theorem validatePassRoots_eq (roots : List String) (p : Pass) (syms : List String)
    {MI MI' : Module × IdTab} (h : validatePassRoots roots p syms MI = some MI') :
    MI' = passOut MI p := by
  unfold validatePassRoots at h
  split at h
  · exact foldlM_constCallArgs_eq roots syms p.steps MI MI' h
  · exact validatePass_eq p syms h

private theorem foldlM_validatePassRoots_eq (roots syms : List String) :
    ∀ (ps : List Pass) (MI MI' : Module × IdTab),
      ps.foldlM (fun mi p => validatePassRoots roots p syms mi) MI = some MI' →
      MI' = ps.foldl passOut MI
  | [], MI, MI', h => by simp at h; exact h.symm
  | p :: ps, MI, MI', h => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hv : validatePassRoots roots p syms MI with
    | none => rw [hv] at h; cases h
    | some MI₁ =>
      rw [hv] at h
      have h1 := validatePassRoots_eq roots p syms hv
      subst h1
      exact foldlM_validatePassRoots_eq roots syms ps _ MI' h

private theorem foldlM_validatePassRoots_of_ranges (roots syms : List String) (ps : List Pass)
    (MI₀ : Module × IdTab) :
    ∀ (lo : Nat) (rs : List (Nat × Nat)),
      rs.foldl (fun acc (p : Nat × Nat) => if acc = some p.1 ∧ p.1 ≤ p.2 then some p.2 else none)
        (some lo) = some ps.length →
      (∀ r ∈ rs, (((ps.drop r.1).take (r.2 - r.1)).foldlM
        (fun mi p => validatePassRoots roots p syms mi)
        ((ps.take r.1).foldl passOut MI₀)).isSome = true) →
      (ps.drop lo).foldlM (fun mi p => validatePassRoots roots p syms mi)
        ((ps.take lo).foldl passOut MI₀) = some (ps.foldl passOut MI₀)
  | lo, [], hcov, _ => by
    simp only [List.foldl_nil, Option.some.injEq] at hcov
    rw [hcov, List.drop_length, List.take_length]; rfl
  | lo, (a, b) :: rs, hcov, hr => by
    simp only [List.foldl_cons] at hcov
    split at hcov
    · next hc =>
      obtain ⟨heq, hab⟩ := hc
      injection heq with hlo; subst hlo
      have hsplit : ps.drop lo = (ps.drop lo).take (b - lo) ++ ps.drop b := by
        have := (List.take_append_drop (b - lo) (ps.drop lo)).symm
        rwa [List.drop_drop, Nat.add_sub_of_le hab] at this
      have htake : ps.take b = ps.take lo ++ (ps.drop lo).take (b - lo) := by
        have h1 := List.take_append_drop lo (ps.take b)
        rw [List.take_take, Nat.min_eq_left hab, List.drop_take] at h1
        exact h1.symm
      have hchunk := hr (lo, b) (List.mem_cons_self ..)
      cases hck : ((ps.drop lo).take (b - lo)).foldlM
          (fun mi p => validatePassRoots roots p syms mi)
          ((ps.take lo).foldl passOut MI₀) with
      | none => rw [hck] at hchunk; cases hchunk
      | some MI₁ =>
        have hMI₁ : MI₁ = (ps.take b).foldl passOut MI₀ := by
          rw [htake, List.foldl_append]
          exact foldlM_validatePassRoots_eq roots syms _ _ _ hck
        rw [hsplit, foldlM_append_option, hck, Option.bind_some, hMI₁]
        exact foldlM_validatePassRoots_of_ranges roots syms ps MI₀ b rs hcov
          (fun r hm => hr r (List.mem_cons_of_mem _ hm))
    · rw [foldl_range_none] at hcov; cases hcov

/-- Prove `validateWithRoots roots allowed syms r final = true` from `validateHeader`,
    `validatePassesCover`, and per-chunk `validatePassRangeRoot` proofs. -/
theorem validateWithRoots_of_ranges {roots : List String} {allowed : List StepKind}
    {syms : List String} {r : MachineSteps} {final : Module} {rs : List (Nat × Nat)}
    (hh : validateHeader allowed syms r final = true)
    (hcov : validatePassesCover r rs = true)
    (hr : ∀ rng ∈ rs, validatePassRangeRoot roots syms r final.structs rng.1 rng.2 = true) :
    validateWithRoots roots allowed syms r final = true := by
  simp only [validateHeader, Bool.and_eq_true] at hh
  obtain ⟨⟨⟨hk, hwf⟩, hids⟩, hsf⟩ := hh
  simp only [validatePassesCover, beq_iff_eq] at hcov
  have hfold := foldlM_validatePassRoots_of_ranges roots syms r.passes
    (r.module final.structs, r.ids) 0 rs hcov (fun rng hm => hr rng hm)
  simp only [List.drop_zero, List.take_zero, List.foldl_nil] at hfold
  unfold validateWithRoots
  rw [hfold]
  simp only [stateAt, List.take_length] at hsf
  simp [hk, hwf, hids, hsf]

/-- Prove `validateRoot roots syms r final = true` from `validateHeader`, `validatePassesCover`,
    and per-chunk `validatePassRangeRoot` proofs. -/
theorem validateRoot_of_ranges {roots : List String} {syms : List String} {r : MachineSteps}
    {final : Module} {rs : List (Nat × Nat)}
    (hh : validateHeader StepKind.provedWithConstCallArgs syms r final = true)
    (hcov : validatePassesCover r rs = true)
    (hr : ∀ rng ∈ rs, validatePassRangeRoot roots syms r final.structs rng.1 rng.2 = true) :
    validateRoot roots syms r final = true :=
  validateWithRoots_of_ranges hh hcov hr

end Fe.Sonatina.Steps
