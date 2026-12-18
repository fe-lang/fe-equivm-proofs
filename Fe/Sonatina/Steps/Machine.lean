import Fe.Sonatina.Steps.SpillStepSound
import Fe.Sonatina.Steps.SpillCfgCleanup
import Fe.Sonatina.Steps.SpillBranchCanon
import Fe.Sonatina.Steps.LowerSwitchesSound
import Fe.Sonatina.Steps.AdceSound
import Fe.Sonatina.Steps.SpillSchemas
import Fe.Sonatina.Steps.GvnRewriteSound
import Fe.Sonatina.Steps.GvnPruneSound
import Fe.Sonatina.Steps.SccpPruneSound
import Fe.Sonatina.Steps.SpillValidate
import Fe.Sonatina.CheckCert

/-!
# The machine stage end to end

`Sidecar.lowered s rr ri` is the sidecar with each section's machine IR replaced by the module
right after lowering that its record `rr` (runtime) or `ri` (init) starts from.  When both
records validate against the sidecar's machine IR, with the names of each section's symbols
(`Sidecar.symbolsOf`), the machine IR implements the lowered module in the sense of partial
correctness (`machine_implementsP`), and wherever the bytes refine the machine IR (`Sound s`) they
refine the lowered module (`machine_sound_of_sound`).  `Sound s` comes from `check_sound` for a
sidecar without memory spills (`machine_sound`, `machine_sound_proved`), or from
`checkSpills_sound` and `FrameSafe s` for one with spills (`machine_sound_spills_proved`).

In these the records `rr` and `ri` are arguments, tied to `s` only through `validate`, whose
composed module must be `s`'s machine IR, under `s`'s symbols.  The sidecar's own records are
those its sections' lowerings carry (`Lowering.machineSteps`, read with the sidecar from one
file): `Sidecar.validate s` validates both, `s.asLowered` is `s.lowered` at them, and
`machine_sound_sidecar` and `machine_sound_spills_sidecar` state the theorems of `s` alone.
-/

namespace Fe.Sonatina.Steps

open Ethereum Fe Fe.EVM Fe.Sonatina.Check

/-- A context that looks symbols up in a list has each of its names. -/
theorem lookup_has (heap : Nat) (structs : List (String × List Ty)) :
    ∀ l : List (String × Nat × Nat), Ctx.Has ⟨(l.lookup ·), heap, structs⟩ (l.map (·.1))
  | [] => fun _ h => nomatch h
  | (k, v) :: l => by
    intro s hs
    simp only [List.map_cons, List.mem_cons] at hs
    show (List.lookup s ((k, v) :: l)).isSome = true
    simp only [List.lookup]
    split
    · rfl
    · next he =>
      rcases hs with rfl | hs
      · simp at he
      · exact lookup_has heap structs l s hs

theorem withMachine_section? (s : Sidecar) (name : String) (m : Module) (n : String) :
    (s.withMachine name m).section? n = (s.section? n).map fun c =>
      if c.name == name then { c with lowering := c.lowering.map fun l => { l with machine := m } }
      else c := by
  unfold Sidecar.withMachine Sidecar.section?
  rw [List.find?_map]
  congr 2
  funext c
  simp only [Function.comp]
  split <;> rfl

/-- A diverging run, or one related to another, ends as it in the sense of partial
    correctness. -/
theorem endsAsP_of_resRel {r' r : Option (Except (Exit World) (ByteArray × World))}
    (h : ResRel Eq r' r) : EndsAsP r r' := by
  rcases r' with _ | (e' | ⟨v', w'⟩)
  · exact Or.inl rfl
  · rcases r with _ | (e | ⟨v, w⟩) <;> simp only [ResRel] at h
    right
    cases e' <;> cases e <;> simp only [ExitRel, reduceCtorEq] at h
    case stop.stop d' w₁' d w₁ =>
      obtain ⟨rfl, hw⟩ := h
      exact .stop_stop hw.1.symm hw.2.symm hw.6.symm
    all_goals first | (subst h; exact .exit _) | (cases h; exact .exit _)
  · rcases r with _ | (e | ⟨v, w⟩) <;> simp only [ResRel] at h
    obtain ⟨rfl, hw⟩ := h
    exact Or.inr (.ok_ok hw.1.symm hw.2.symm hw.6.symm)

/-- The run of a section approximates the run of the same section with its machine IR
    replaced by a module it refines. -/
theorem runSection_approx {s : Sidecar} {name : String} {m' : Module}
    (h : ∀ code low, s.section? name = some code → code.lowering = some low →
      low.machine.machine = true ∧ ModRefines (code.symbols.map (·.1)) low.machine m') :
    Approx Eq (s.runSection name .machine) ((s.withMachine name m').runSection name .machine) := by
  unfold Sidecar.runSection Sidecar.runSectionWith
  rw [withMachine_section?]
  simp only [Sidecar.withMachine]
  cases s.objects.find? (·.name == s.object) with
  | none => exact Approx.stuck _
  | some obj =>
  dsimp only
  cases obj.sections.find? (·.name == name) with
  | none => exact Approx.stuck _
  | some sec =>
  dsimp only
  cases hc : s.section? name with
  | none => exact Approx.stuck _
  | some code =>
  have hname : code.name = name := by simpa [Sidecar.section?] using List.find?_some hc
  simp only [Option.map_some, hname, beq_self_eq_true, ite_true, Sidecar.moduleAt]
  cases hl : code.lowering with
  | none => exact Approx.stuck _
  | some low =>
  obtain ⟨hm, href⟩ := h code low hc hl
  simp only [Option.map_some, Option.bind_some, show (Level.machine == Level.machine) = true from rfl,
    ite_true, runFuncG_none]
  have key : ∀ e, Approx Eq
      (runFunc low.machine ⟨(code.symbols.lookup ·), low.machine.fixedEnd, low.machine.structs⟩ e [])
      (runFunc m' ⟨(code.symbols.lookup ·), m'.fixedEnd, m'.structs⟩ e []) := fun e =>
    (runFunc_ctx (c' := ⟨(code.symbols.lookup ·), low.machine.fixedEnd, low.machine.structs⟩)
      (c := ⟨(code.symbols.lookup ·), m'.fixedEnd, m'.structs⟩) hm rfl e [] rfl).trans_eq
      (href _ (lookup_has _ _ code.symbols) e [] rfl)
  repeat' first
    | exact Approx.bind (R := Eq) (key _) fun _ _ _ => Approx.stuck _
    | refine Approx.bind (R := Eq) (approx_mstore _ _) fun _ _ _ => ?_
    | split

theorem withMachine_section?_ne (s : Sidecar) {name n : String} (m : Module) (hn : n ≠ name) :
    (s.withMachine name m).section? n = s.section? n := by
  rw [withMachine_section?]
  cases hc : s.section? n with
  | none => rfl
  | some code =>
    have : code.name = n := by simpa [Sidecar.section?] using List.find?_some hc
    simp [this, hn]

theorem runSection_withMachine_ne {s : Sidecar} {name n : String} (m : Module) (hn : n ≠ name)
    (level : Level) : (s.withMachine name m).runSection n level = s.runSection n level := by
  unfold Sidecar.runSection Sidecar.runSectionWith
  rw [withMachine_section?_ne s m hn]
  rfl

theorem withMachine_lowering (s : Sidecar) (name : String) (m : Module) :
    ((s.withMachine name m).section? name).bind (·.lowering) =
      ((s.section? name).bind (·.lowering)).map fun l => { l with machine := m } := by
  rw [withMachine_section?]
  cases hc : s.section? name with
  | none => rfl
  | some code =>
    have : code.name = name := by simpa [Sidecar.section?] using List.find?_some hc
    simp [this]

/-- The hypothesis of `runSection_approx` from a validated record. -/
theorem section_refines {allowed : List StepKind} {s : Sidecar} {name : String} {r : MachineSteps}
    (hk : ∀ k ∈ allowed, StepSound k)
    (h : validateWith allowed (s.symbolsOf name) r (s.machineOf name) = true) :
    ∀ code low, s.section? name = some code → code.lowering = some low →
      low.machine.machine = true ∧
        ModRefines (code.symbols.map (·.1)) low.machine (r.module (s.machineOf name).structs) := by
  intro code low hc hl
  have hm : s.machineOf name = low.machine := by simp [Sidecar.machineOf, hc, hl]
  have hsy : s.symbolsOf name = code.symbols.map (·.1) := by simp [Sidecar.symbolsOf, hc]
  obtain ⟨_, hfm, href⟩ := validate_sound hk h
  rw [hsy] at href
  rw [hm] at hfm href ⊢
  exact ⟨Module.wf_machine hfm, href⟩

/-- When both sections' records validate, the machine IR implements the lowered modules in the
    sense of partial correctness, on every call and every deployment, each run of the lowered
    modules under the same feed as the machine IR's: the step proofs relate runs by `Approx Eq`,
    which keeps the world, feed included. -/
theorem machine_implementsP_same {allowed : List StepKind} {s : Sidecar} {rr ri : MachineSteps}
    (hk : ∀ k ∈ allowed, StepSound k)
    (hr : validateWith allowed (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validateWith allowed (s.symbolsOf "init") ri (s.machineOf "init") = true) :
    ImplementsPSame ((s.lowered rr ri).model .machine) (s.model .machine) CalldataFits ∧
      ImplementsDeployPSame ((s.lowered rr ri).model .machine) (s.model .machine) (s.code "init")
        .empty .empty (fun _ => True) := by
  have hrt : Approx Eq (s.runSection "runtime" .machine)
      ((s.lowered rr ri).runSection "runtime" .machine) := by
    unfold Sidecar.lowered
    rw [runSection_withMachine_ne _ (by decide)]
    exact runSection_approx (section_refines hk hr)
  have hin : Approx Eq (s.runSection "init" .machine)
      ((s.lowered rr ri).runSection "init" .machine) := by
    unfold Sidecar.lowered
    have e := runSection_withMachine_ne (s := s) (name := "runtime") (n := "init")
      (rr.module (s.machineOf "runtime").structs) (by decide) .machine
    rw [← e]
    refine runSection_approx fun code low hc hl => ?_
    rw [withMachine_section?_ne s _ (by decide)] at hc
    have := section_refines hk hi code low hc hl
    simpa [Sidecar.machineOf, withMachine_section?_ne s _ (show "init" ≠ "runtime" by decide)]
      using this
  constructor
  · intro I σ A feed _ _
    exact endsAsP_of_resRel (hrt I _ _ (WRel.refl _))
  · intro I σ A feed args _ _ _ _
    exact endsAsP_of_resRel
      (Approx.bind (R := Eq) hin (fun _ _ e => e ▸ Approx.pure_eq _) I _ _ (WRel.refl _))

/-- When both sections' records validate, the machine IR implements the lowered modules in the
    sense of partial correctness, on every call and every deployment. -/
theorem machine_implementsP {allowed : List StepKind} {s : Sidecar} {rr ri : MachineSteps}
    (hk : ∀ k ∈ allowed, StepSound k)
    (hr : validateWith allowed (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validateWith allowed (s.symbolsOf "init") ri (s.machineOf "init") = true) :
    ImplementsP ((s.lowered rr ri).model .machine) (s.model .machine) CalldataFits ∧
      ImplementsDeployP ((s.lowered rr ri).model .machine) (s.model .machine) (s.code "init")
        .empty .empty (fun _ => True) :=
  (machine_implementsP_same hk hr hi).imp ImplementsPSame.toP ImplementsDeployPSame.toP

/-- `machine_sound_of_sound` under the real feed: wherever the bytes refine the machine IR under
    each call's real feed (`SoundFut s`), they refine the modules right after lowering under the
    same feed. -/
theorem machine_sound_of_sound_fut {allowed : List StepKind} {s : Sidecar} {rr ri : MachineSteps}
    (hk : ∀ k ∈ allowed, StepSound k)
    (hr : validateWith allowed (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validateWith allowed (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hs : SoundFut s) :
    RefinesOnFut .P1 (s.code "runtime") ((s.lowered rr ri).model .machine) CalldataFits ∧
      RefinesDeployFut .P1 (s.code "init") .empty ((s.lowered rr ri).model .machine)
        (fun _ => True) := by
  obtain ⟨hrun, hdep⟩ := hs
  obtain ⟨himp, hdimp⟩ := machine_implementsP_same hk hr hi
  exact ⟨RefinesOnFut.of_implementsPSame hrun himp rfl,
    RefinesDeployFut.of_implementsPSame hdep hdimp⟩

/-- Wherever the bytes refine the machine IR (`Sound s`), they refine the modules right after
    lowering: the validated records for the machine IR against the lowered modules, composed by
    `RefinesOn.of_implementsP`.  This is all `machine_sound` reads of `check s = true`. -/
theorem machine_sound_of_sound {allowed : List StepKind} {s : Sidecar} {rr ri : MachineSteps}
    (hk : ∀ k ∈ allowed, StepSound k)
    (hr : validateWith allowed (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validateWith allowed (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hs : Sound s) :
    RefinesOn .P1 (s.code "runtime") ((s.lowered rr ri).model .machine) CalldataFits ∧
      RefinesDeploy .P1 (s.code "init") .empty ((s.lowered rr ri).model .machine)
        (fun _ => True) := by
  obtain ⟨hrun, hdep⟩ := hs
  obtain ⟨himp, hdimp⟩ := machine_implementsP hk hr hi
  exact ⟨RefinesOn.of_implementsP hrun himp rfl, RefinesDeploy.of_implementsP hdep hdimp⟩

/-- The bytes of both sections refine the modules right after lowering: `check_sound` for the
    bytes against the machine IR, and `machine_sound_of_sound`. -/
theorem machine_sound {allowed : List StepKind} {s : Sidecar} {rr ri : MachineSteps}
    (hk : ∀ k ∈ allowed, StepSound k)
    (hr : validateWith allowed (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validateWith allowed (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hc : check s = true) :
    RefinesOn .P1 (s.code "runtime") ((s.lowered rr ri).model .machine) CalldataFits ∧
      RefinesDeploy .P1 (s.code "init") .empty ((s.lowered rr ri).model .machine)
        (fun _ => True) :=
  machine_sound_of_sound hk hr hi (check_sound hc)

/-- `machine_sound` for records that use only `edge_split`: no hypothesis. -/
theorem machine_sound_edgeSplit {s : Sidecar} {rr ri : MachineSteps}
    (hr : validateWith [.edgeSplit] (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validateWith [.edgeSplit] (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hc : check s = true) :
    RefinesOn .P1 (s.code "runtime") ((s.lowered rr ri).model .machine) CalldataFits ∧
      RefinesDeploy .P1 (s.code "init") .empty ((s.lowered rr ri).model .machine)
        (fun _ => True) :=
  machine_sound (fun k hk => by simp at hk; subst hk; exact edgeSplit_stepSound) hr hi hc

/-- Every kind `validate` accepts is sound. -/
private theorem scheduleHashStores_stepSound : StepSound .scheduleHashStores :=
  stepSound_of_stepSp <| StepSp.of_func fun _ _ _ _ f _ s F _ hwf hc _ => by
    simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [hc.2]
    exact ⟨_, fun _ _ hcl _ => FuncSimSp.refl hcl (Func.wf_machine hwf)⟩

theorem StepKind.proved_sound : ∀ k ∈ StepKind.proved, StepSound k := by
  intro k hk
  simp only [StepKind.proved, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact edgeSplit_stepSound
  · exact cfgCleanup_stepSound
  · exact branchCanon_stepSound
  · exact branchConditions_stepSound
  · exact coalesceCopies_stepSound
  · exact Schemas.sccpFold_stepSound
  · exact Schemas.knownBitsSimplify_stepSound
  · exact lowerSwitches_stepSound
  · exact Schemas.scalarCanonicalize_stepSound
  · exact adce_stepSound
  · exact Schemas.gvnRewrite_stepSound
  · exact Schemas.gvnPrune_stepSound
  · exact Schemas.sccpPrune_stepSound
  · exact scheduleHashStores_stepSound

/-- `machine_sound_of_sound` for records that `validate` accepts, which use only the proved
    kinds: wherever the bytes refine the machine IR, they refine the modules right after
    lowering. -/
theorem machine_sound_proved_of_sound {s : Sidecar} {rr ri : MachineSteps}
    (hr : validate (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validate (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hs : Sound s) :
    RefinesOn .P1 (s.code "runtime") ((s.lowered rr ri).model .machine) CalldataFits ∧
      RefinesDeploy .P1 (s.code "init") .empty ((s.lowered rr ri).model .machine)
        (fun _ => True) :=
  machine_sound_of_sound StepKind.proved_sound hr hi hs

/-- `machine_sound_proved_of_sound` under the real feed. -/
theorem machine_sound_proved_of_sound_fut {s : Sidecar} {rr ri : MachineSteps}
    (hr : validate (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validate (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hs : SoundFut s) :
    RefinesOnFut .P1 (s.code "runtime") ((s.lowered rr ri).model .machine) CalldataFits ∧
      RefinesDeployFut .P1 (s.code "init") .empty ((s.lowered rr ri).model .machine)
        (fun _ => True) :=
  machine_sound_of_sound_fut StepKind.proved_sound hr hi hs

/-- `machine_sound_proved` under the real feed: on every call and deployment, the bytes run out
    of gas or of stack, or the modules right after lowering end as the bytes do under the feed
    the bytes' run supplies (`RealFeed`), not merely under some feed.  A source semantics whose
    runs can be excused (undefined behaviour, heap exhaustion) composes with this, since its
    excuse is then taken under the call's real feed.  `machine_sound_proved` is it without the
    real feed. -/
theorem machine_sound_proved_fut {s : Sidecar} {rr ri : MachineSteps}
    (hr : validate (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validate (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hc : check s = true) :
    RefinesOnFut .P1 (s.code "runtime") ((s.lowered rr ri).model .machine) CalldataFits ∧
      RefinesDeployFut .P1 (s.code "init") .empty ((s.lowered rr ri).model .machine)
        (fun _ => True) :=
  machine_sound_proved_of_sound_fut hr hi (check_sound_fut hc)

/-- `machine_sound` for records that `validate` accepts, which use only the proved kinds
    (`StepKind.proved`: `edge_split`, `cfg_cleanup`, `branch_canonicalize`, `branch_conditions`,
    `coalesce_copies`, `sccp_fold`, `known_bits_simplify`, `lower_switches`,
    `scalar_canonicalize`, `adce`, `gvn_rewrite`, `gvn_prune` and `sccp_prune`: every kind):
    no hypothesis.

    It applies to sidecars without memory spills only (`check s = true` holds `s.noSpills`); a
    sidecar with spills has `machine_sound_spills_proved`.

    What ties the records `rr` (runtime) and `ri` (init) to `s`: `validate` composes each record
    from its lowered functions through its steps and requires the result to be the section's
    machine IR (`s.machineOf`), under the section's symbols (`s.symbolsOf`); the conclusion is
    about `s.lowered rr ri`, `s` with each section's machine IR replaced by the module its record
    starts from.  The statement holds for every pair of records `validate` accepts, not only for
    the sidecar's own; `machine_sound_sidecar` is it at the sidecar's own records
    (`Lowering.machineSteps`).  Nor does anything tie a record's lowered functions to the
    lowering of `s`'s source IR: they are what the record says lowering produced.  For a record
    with no passes, its lowered functions are the machine IR, `s.lowered rr ri` has `s`'s
    machine IR, and the theorem restates `check_sound`. -/
theorem machine_sound_proved {s : Sidecar} {rr ri : MachineSteps}
    (hr : validate (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validate (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hc : check s = true) :
    RefinesOn .P1 (s.code "runtime") ((s.lowered rr ri).model .machine) CalldataFits ∧
      RefinesDeploy .P1 (s.code "init") .empty ((s.lowered rr ri).model .machine)
        (fun _ => True) :=
  (machine_sound_proved_fut hr hi hc).imp RefinesOnFut.toRefinesOn
    RefinesDeployFut.toRefinesDeploy

/-- `machine_sound_proved` for a sidecar with memory spills: the spill-aware checker
    (`checkSpills`) in place of `check`, under `FrameSafe s` (the machine IR with its spills, under
    the sidecar's spill plan, ends as the machine IR does on every call and deployment), which
    `checkSpills_sound` needs and nothing here proves for a sidecar with spills.  The records are
    tied to `s` as in `machine_sound_proved`. -/
theorem machine_sound_spills_proved {s : Sidecar} {rr ri : MachineSteps}
    (hr : validate (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validate (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hc : checkSpills s = true) (hf : FrameSafe s) :
    RefinesOn .P1 (s.code "runtime") ((s.lowered rr ri).model .machine) CalldataFits ∧
      RefinesDeploy .P1 (s.code "init") .empty ((s.lowered rr ri).model .machine)
        (fun _ => True) :=
  machine_sound_proved_of_sound hr hi (checkSpills_sound hc hf)

/-- The spilled machine stage on one call, under its real feed: if the sidecar's spills change
    nothing on this call under the feed the bytes' run supplies (`FrameSafeAt`, at that feed
    only), the runtime bytes run out of gas or of stack, or the runtime of the modules right
    after lowering ends as they do under that feed. -/
theorem machine_sound_spills_at {s : Sidecar} {rr ri : MachineSteps}
    (hr : validate (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validate (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hc : checkSpills s = true) {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {tail : ByteArray} (hI : I.code = s.code "runtime" ++ tail)
    (hown : OwnerExists σ I) (hcf : CalldataFits I)
    (hf : ∀ feed, RealFeed σ σ₀ g A I feed → FrameSafeAt s I σ A feed) :
    RefinesForFut .P1 ((s.lowered rr ri).model .machine) σ σ₀ g A I :=
  (checkSpills_sound_at hc hI hf).of_endsAsP fun feed _ =>
    (machine_implementsP_same StepKind.proved_sound hr hi).1 I σ A feed hown hcf

/-- `machine_sound_spills_at` for one deployment, under `FrameSafeDeployAt` at its real feed. -/
theorem machine_deploy_spills_at {s : Sidecar} {rr ri : MachineSteps}
    (hr : validate (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validate (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hc : checkSpills s = true) {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = s.code "init" ++ args)
    (hown : OwnerExists σ I) (hperm : I.perm = true)
    (hf : ∀ feed, RealFeed σ σ₀ g A I feed → FrameSafeDeployAt s args I σ A feed) :
    RefinesDeployForFut .P1 .empty ((s.lowered rr ri).model .machine) args σ σ₀ g A I :=
  (checkSpills_deploy_at hc hI hf).of_endsAsP fun feed _ =>
    (machine_implementsP_same StepKind.proved_sound hr hi).2 I σ A feed args trivial hI hown hperm

/-- `machine_sound_spills_proved` under the real feed, with `FrameSafeAt` in place of
    `FrameSafe`: asked of each call and deployment the conclusion speaks of only under that
    call's real feed, and with both models under that feed.  `FrameSafe s` does not give these
    hypotheses (`FrameSafe.lean`), so `machine_sound_spills_proved` is not derived from this. -/
theorem machine_sound_spills_proved_fut {s : Sidecar} {rr ri : MachineSteps}
    (hr : validate (s.symbolsOf "runtime") rr (s.machineOf "runtime") = true)
    (hi : validate (s.symbolsOf "init") ri (s.machineOf "init") = true)
    (hc : checkSpills s = true)
    (hfr : ∀ σ σ₀ g A I tail feed, I.code = s.code "runtime" ++ tail → tail.size = 0 →
      OwnerExists σ I → CalldataFits I → RealFeed σ σ₀ g A I feed → FrameSafeAt s I σ A feed)
    (hfi : ∀ σ σ₀ g A I args feed, I.code = s.code "init" ++ args → OwnerExists σ I →
      I.perm = true → RealFeed σ σ₀ g A I feed → FrameSafeDeployAt s args I σ A feed) :
    RefinesOnFut .P1 (s.code "runtime") ((s.lowered rr ri).model .machine) CalldataFits ∧
      RefinesDeployFut .P1 (s.code "init") .empty ((s.lowered rr ri).model .machine)
        (fun _ => True) :=
  machine_sound_proved_of_sound_fut hr hi (checkSpills_sound_fut hc hfr hfi)

/-! ## The sidecar's own records -/

/-- `machine_sound_proved_fut` at the sidecar's own records: `machine_sound_sidecar` with the
    agreeing feed each call's real one. -/
theorem machine_sound_sidecar_fut {s : Sidecar} (hv : s.validate = true) (hc : check s = true) :
    RefinesOnFut .P1 (s.code "runtime") (s.asLowered.model .machine) CalldataFits ∧
      RefinesDeployFut .P1 (s.code "init") .empty (s.asLowered.model .machine)
        (fun _ => True) := by
  simp only [Sidecar.validate, Bool.and_eq_true] at hv
  exact machine_sound_proved_fut hv.1 hv.2 hc

/-- `machine_sound_proved` at the sidecar's own records: when both validate (`s.validate`) and
    the byte checker accepts the sidecar, which then has no memory spills (`check s`), the
    runtime bytes refine the runtime of the modules right after lowering on every message call
    whose calldata fits, and the init bytes their constructor on every deployment, at `P1`.

    The records are those of the sidecar's lowerings (`Lowering.machineSteps`), which
    `parseSidecar` reads with the rest of `s` from one file.  What lowering made of `s`'s source
    IR is what the records say it made: nothing here ties their lowered functions to the
    source IR. -/
theorem machine_sound_sidecar {s : Sidecar} (hv : s.validate = true) (hc : check s = true) :
    RefinesOn .P1 (s.code "runtime") (s.asLowered.model .machine) CalldataFits ∧
      RefinesDeploy .P1 (s.code "init") .empty (s.asLowered.model .machine) (fun _ => True) :=
  (machine_sound_sidecar_fut hv hc).imp RefinesOnFut.toRefinesOn RefinesDeployFut.toRefinesDeploy

/-- `machine_sound_spills_proved` at the sidecar's own records: `machine_sound_sidecar` for a
    sidecar with memory spills, under `FrameSafe s`, which nothing here proves for one. -/
theorem machine_sound_spills_sidecar {s : Sidecar} (hv : s.validate = true)
    (hc : checkSpills s = true) (hf : FrameSafe s) :
    RefinesOn .P1 (s.code "runtime") (s.asLowered.model .machine) CalldataFits ∧
      RefinesDeploy .P1 (s.code "init") .empty (s.asLowered.model .machine) (fun _ => True) := by
  simp only [Sidecar.validate, Bool.and_eq_true] at hv
  exact machine_sound_spills_proved hv.1 hv.2 hc hf

/-- `machine_sound_spills_proved_fut` at the sidecar's own records: `FrameSafeAt` at each call
    and deployment under its real feed, which nothing here proves for a sidecar with spills. -/
theorem machine_sound_spills_sidecar_fut {s : Sidecar} (hv : s.validate = true)
    (hc : checkSpills s = true)
    (hfr : ∀ σ σ₀ g A I tail feed, I.code = s.code "runtime" ++ tail → tail.size = 0 →
      OwnerExists σ I → CalldataFits I → RealFeed σ σ₀ g A I feed → FrameSafeAt s I σ A feed)
    (hfi : ∀ σ σ₀ g A I args feed, I.code = s.code "init" ++ args → OwnerExists σ I →
      I.perm = true → RealFeed σ σ₀ g A I feed → FrameSafeDeployAt s args I σ A feed) :
    RefinesOnFut .P1 (s.code "runtime") (s.asLowered.model .machine) CalldataFits ∧
      RefinesDeployFut .P1 (s.code "init") .empty (s.asLowered.model .machine)
        (fun _ => True) := by
  simp only [Sidecar.validate, Bool.and_eq_true] at hv
  exact machine_sound_spills_proved_fut hv.1 hv.2 hc hfr hfi

/-! ## Root-preserving validation (allowing machine-stage `const_call_args`) -/

/-- `runSection_approx` using `ModRefinesAt [sec.entry]`. -/
theorem runSection_approx_at {s : Sidecar} {name : String} {m' : Module}
    (h : ∀ obj sec code low,
      s.objects.find? (·.name == s.object) = some obj →
      obj.sections.find? (·.name == name) = some sec →
      s.section? name = some code → code.lowering = some low →
      low.machine.machine = true ∧
        ModRefinesAt [sec.entry] (code.symbols.map (·.1)) low.machine m') :
    Approx Eq (s.runSection name .machine) ((s.withMachine name m').runSection name .machine) := by
  unfold Sidecar.runSection Sidecar.runSectionWith
  rw [withMachine_section?]
  simp only [Sidecar.withMachine]
  cases hobj : s.objects.find? (·.name == s.object) with
  | none => exact Approx.stuck _
  | some obj =>
  dsimp only
  cases hsec : obj.sections.find? (·.name == name) with
  | none => exact Approx.stuck _
  | some sec =>
  dsimp only
  cases hc : s.section? name with
  | none => exact Approx.stuck _
  | some code =>
  have hname : code.name = name := by simpa [Sidecar.section?] using List.find?_some hc
  simp only [Option.map_some, hname, beq_self_eq_true, ite_true, Sidecar.moduleAt]
  cases hl : code.lowering with
  | none => exact Approx.stuck _
  | some low =>
  obtain ⟨hm, href⟩ := h obj sec code low hobj hsec hc hl
  simp only [Option.map_some, Option.bind_some, show (Level.machine == Level.machine) = true from rfl,
    ite_true, runFuncG_none]
  have key : Approx Eq
      (runFunc low.machine ⟨(code.symbols.lookup ·), low.machine.fixedEnd, low.machine.structs⟩ sec.entry [])
      (runFunc m' ⟨(code.symbols.lookup ·), m'.fixedEnd, m'.structs⟩ sec.entry []) :=
    (runFunc_ctx (c' := ⟨(code.symbols.lookup ·), low.machine.fixedEnd, low.machine.structs⟩)
      (c := ⟨(code.symbols.lookup ·), m'.fixedEnd, m'.structs⟩) hm rfl sec.entry [] rfl).trans_eq
      (href _ (lookup_has _ _ code.symbols) sec.entry (List.mem_cons_self ..) [] rfl)
  repeat' first
    | exact Approx.bind (R := Eq) key fun _ _ _ => Approx.stuck _
    | refine Approx.bind (R := Eq) (approx_mstore _ _) fun _ _ _ => ?_
    | split

/-- Section refinement from `Sidecar.validateSecEntry`. -/
theorem section_refines_entry {s : Sidecar} {name : String}
    (hv : s.validateSecEntry name = true) :
    ∀ obj sec code low,
      s.objects.find? (·.name == s.object) = some obj →
      obj.sections.find? (·.name == name) = some sec →
      s.section? name = some code → code.lowering = some low →
      low.machine.machine = true ∧
        ModRefinesAt [sec.entry] (code.symbols.map (·.1)) low.machine
          ((s.stepsOf name).module (s.machineOf name).structs) := by
  intro obj sec code low hobj hsec hc hl
  have hentry : s.entryOf name = some sec.entry := by
    simp [Sidecar.entryOf, hobj, hsec]
  simp only [Sidecar.validateSecEntry, hentry] at hv
  have hm : s.machineOf name = low.machine := by simp [Sidecar.machineOf, hc, hl]
  have hsy : s.symbolsOf name = code.symbols.map (·.1) := by simp [Sidecar.symbolsOf, hc]
  obtain ⟨_, hfm, href⟩ := validateWithRoots_sound (fun k _ => Or.inr (stepSp_all k)) hv
  rw [hsy] at href
  rw [hm] at hfm href ⊢
  exact ⟨Module.wf_machine hfm, href⟩

/-- `machine_implementsP_same` under `Sidecar.validateEntry`. -/
theorem machine_implementsP_same_entry {s : Sidecar} (hv : s.validateEntry = true) :
    ImplementsPSame (s.asLowered.model .machine) (s.model .machine) CalldataFits ∧
      ImplementsDeployPSame (s.asLowered.model .machine) (s.model .machine) (s.code "init")
        .empty .empty (fun _ => True) := by
  simp only [Sidecar.validateEntry, Bool.and_eq_true] at hv
  have hrt : Approx Eq (s.runSection "runtime" .machine)
      (s.asLowered.runSection "runtime" .machine) := by
    unfold Sidecar.asLowered Sidecar.lowered
    rw [runSection_withMachine_ne _ (by decide)]
    exact runSection_approx_at (section_refines_entry hv.1)
  have hit : Approx Eq (s.runSection "init" .machine)
      (s.asLowered.runSection "init" .machine) := by
    unfold Sidecar.asLowered Sidecar.lowered
    have h1 := runSection_approx_at (s := s.withMachine "runtime"
      ((s.stepsOf "runtime").module (s.machineOf "runtime").structs))
      (name := "init") (m' := (s.stepsOf "init").module (s.machineOf "init").structs)
      (fun obj sec code low hobj hsec hc hl => by
        rw [withMachine_section?_ne _ _ (by decide)] at hc
        exact section_refines_entry hv.2 obj sec code low hobj hsec hc hl)
    rwa [runSection_withMachine_ne _ (by decide)] at h1
  constructor
  · intro I σ A feed _ _
    exact endsAsP_of_resRel (hrt I _ _ (WRel.refl _))
  · intro I σ A feed args _ _ _ _
    exact endsAsP_of_resRel
      (Approx.bind (R := Eq) hit (fun _ _ e => e ▸ Approx.pure_eq _) I _ _ (WRel.refl _))

/-- `machine_sound_sidecar` allowing machine-stage `const_call_args` on non-entry helpers. -/
theorem machine_sound_sidecar_entry {s : Sidecar} (hv : s.validateEntry = true)
    (hc : check s = true) :
    RefinesOn .P1 (s.code "runtime") (s.asLowered.model .machine) CalldataFits ∧
      RefinesDeploy .P1 (s.code "init") .empty (s.asLowered.model .machine) (fun _ => True) := by
  obtain ⟨hR, hD⟩ := check_sound_fut hc
  obtain ⟨hPR, hPD⟩ := machine_implementsP_same_entry hv
  exact ⟨(RefinesOnFut.of_implementsPSame hR hPR rfl).toRefinesOn,
         (RefinesDeployFut.of_implementsPSame hD hPD).toRefinesDeploy⟩

/-- `machine_sound_spills_sidecar` allowing machine-stage `const_call_args` on non-entry helpers. -/
theorem machine_sound_spills_sidecar_entry {s : Sidecar} (hv : s.validateEntry = true)
    (hc : checkSpills s = true) (hf : FrameSafe s) :
    RefinesOn .P1 (s.code "runtime") (s.asLowered.model .machine) CalldataFits ∧
      RefinesDeploy .P1 (s.code "init") .empty (s.asLowered.model .machine) (fun _ => True) := by
  obtain ⟨hR, hD⟩ := checkSpills_sound hc hf
  obtain ⟨hPR, hPD⟩ := machine_implementsP_same_entry hv
  exact ⟨RefinesOn.of_implementsP hR hPR.toP rfl, RefinesDeploy.of_implementsP hD hPD.toP⟩

end Fe.Sonatina.Steps
