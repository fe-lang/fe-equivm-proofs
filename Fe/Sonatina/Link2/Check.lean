import Fe.Sonatina.Link2.EntryInitArgs
import Fe.Sonatina.Stage3.Steps.SelectRead

/-!
# Link 2's checker for a whole compile (`s4/link2/POC-PLAN.md` §1.6, §3.5, tip T3)

`check P U plan`: the entry functions of the handover module `U`'s two sections against the contract plan of the
program `P` (templates B1, B2: `initOk`; B4, B5: `runtimeOk`), and through them each body an entry calls against its
record (`checkFn`).  `checkFull P U plan` extends `check` with Template B3 (`CodeArgs` constructor argument decoding)
and `rootProvider` init effects (`initOkFull`).  Its soundness, into link 2's statements (`Link2/Statement.lean`):

- `check_deploy_sound`: the object `U` denotes refines the model of `P` on deployments (`HRefinesDeployFe`), for any
  init symbol table that places the runtime embed the init section returns (`initEmbed?`) where the creation code holds
  the runtime bytes.
- `check_runtime_sound`: the same on calls (`HRefinesFe`), on the calls that pick no arm the plan leaves out
  (`Plan.Covers`, decision D-B: a milestone, never the top claim).
- `checkFull_deploy_sound`, `checkFull_runtime_sound`, `checkFull_runtime_sound_all`: the same for `checkFull`
  (requiring `si.lookup "." = some (0, initLen)` when `P.contract.init.decode.isSome`).

The plan is a hint: `check` verifies what it reads of it, and no soundness proof depends on it being right.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem Fe.Sonatina.H Fe.Sonatina.Stage3.Place

/-- The checker: the init section's entry functions (B1, B2) and the runtime section's (B4, B5) of `U` against `P`'s
    contract plan, every arm the plan does not leave out included. -/
def check (P : Program) (U : Select.Handover) (plan : Plan) : Bool :=
  initOk P U.module U.initEntry plan.fns && runtimeOk P U.module U.runtimeEntry plan

/-- **The checker's soundness on deployments**: the object a handover module `U` denotes, under an init symbol table
    that places the embed the init section returns (`initEmbed?`) at `(off, size)`, deploying from creation code whose
    bytes there are `runtime`, refines the model of `P`: every run of its init section is neither `ub` nor
    `exhausted`, and ends as `P`'s `initEntry` does, its result put after `runtime`. -/
theorem check_deploy_sound {P : Program} {U : Select.Handover} {plan : Plan} (hc : check P U plan = true)
    {e : String} (he : initEmbed? U.module U.initEntry = some e) {si sr : List (String × Nat × Nat)} {off size : Nat}
    (hsym : si.lookup e = some (off, size)) {creation runtime : ByteArray}
    (hread : ∀ args, (creation ++ args).readWithPadding off size = runtime) (initLen runtimeLen : Nat)
    (creations : List (String × ByteArray)) (validArgs : ByteArray → Prop) (admits : ExecutionEnv → Prop) :
    HRefinesDeployFe (Object.ofModule U.module U.initEntry U.runtimeEntry si sr)
      (feModel P initLen runtimeLen creations) creation runtime validArgs admits := by
  simp only [check, Bool.and_eq_true] at hc
  exact initOk_deploy hc.1 he hsym hread initLen runtimeLen creations validArgs admits

/-- **The checker's soundness on calls**: every run of the runtime section of the object a handover module `U` denotes,
    on a call that picks no arm the plan leaves out, is neither `ub` nor `exhausted`, and ends as `P`'s `runtime`
    does. -/
theorem check_runtime_sound {P : Program} {U : Select.Handover} {plan : Plan} (hc : check P U plan = true)
    (si sr : List (String × Nat × Nat)) (initLen runtimeLen : Nat) (creations : List (String × ByteArray)) :
    HRefinesFe (Object.ofModule U.module U.initEntry U.runtimeEntry si sr) (feModel P initLen runtimeLen creations)
      (fun I => CalldataFits I ∧ plan.Covers P I) := by
  simp only [check, Bool.and_eq_true] at hc
  exact runtimeOk_sound hc.2 si sr initLen runtimeLen creations

/-- **The checker's soundness on all calls**: when no arm is left out (`uncovered := []`), every call admitting
    `CalldataFits` is covered and ends as `P`'s `runtime` does. -/
theorem check_runtime_sound_all {P : Program} {U : Select.Handover} {fns : List FnRec}
    (hc : check P U { fns, uncovered := [] } = true)
    (si sr : List (String × Nat × Nat)) (initLen runtimeLen : Nat) (creations : List (String × ByteArray)) :
    HRefinesFe (Object.ofModule U.module U.initEntry U.runtimeEntry si sr) (feModel P initLen runtimeLen creations)
      CalldataFits := by
  have h := check_runtime_sound hc si sr initLen runtimeLen creations
  intro I σ A feed out ho ha hout
  exact h I σ A feed out ho ⟨ha, fun _ _ hmem => nomatch hmem⟩ hout

/-- Full checker: init (B1, B2, B3 `CodeArgs` decoding, `rootProvider` init effects) + runtime (B4, B5). -/
def checkFull (P : Program) (U : Select.Handover) (plan : Plan) : Bool :=
  initOkFull P U.module U.initEntry plan.fns && runtimeOk P U.module U.runtimeEntry plan

/-- **Full checker soundness on deployments** (B1, B2, and B3 `CodeArgs` constructor argument decoding). -/
theorem checkFull_deploy_sound {P : Program} {U : Select.Handover} {plan : Plan} (hc : checkFull P U plan = true)
    {e : String} (he : initEmbed? U.module U.initEntry = some e) {si sr : List (String × Nat × Nat)} {off size : Nat}
    (hsym : si.lookup e = some (off, size)) {creation runtime : ByteArray}
    (hread : ∀ args, (creation ++ args).readWithPadding off size = runtime) (initLen runtimeLen : Nat)
    (hown : P.contract.init.decode.isSome → si.lookup "." = some (0, initLen)) (hinit : initLen < 2 ^ 256)
    (creations : List (String × ByteArray)) (validArgs : ByteArray → Prop) (admits : ExecutionEnv → Prop)
    (hadm : ∀ I, admits I → I.code.size < 2 ^ 256) :
    HRefinesDeployFe (Object.ofModule U.module U.initEntry U.runtimeEntry si sr)
      (feModel P initLen runtimeLen creations) creation runtime validArgs admits := by
  simp only [checkFull, Bool.and_eq_true] at hc
  exact initOkFull_deploy hc.1 he hsym hread initLen runtimeLen hown hinit creations validArgs admits hadm

/-- **Full checker soundness on calls** (same runtime guarantee as `check_runtime_sound`). -/
theorem checkFull_runtime_sound {P : Program} {U : Select.Handover} {plan : Plan} (hc : checkFull P U plan = true)
    (si sr : List (String × Nat × Nat)) (initLen runtimeLen : Nat) (creations : List (String × ByteArray)) :
    HRefinesFe (Object.ofModule U.module U.initEntry U.runtimeEntry si sr) (feModel P initLen runtimeLen creations)
      (fun I => CalldataFits I ∧ plan.Covers P I) := by
  simp only [checkFull, Bool.and_eq_true] at hc
  exact runtimeOk_sound hc.2 si sr initLen runtimeLen creations

/-- **Full checker soundness on all calls** (`uncovered := []`). -/
theorem checkFull_runtime_sound_all {P : Program} {U : Select.Handover} {fns : List FnRec}
    (hc : checkFull P U { fns, uncovered := [] } = true)
    (si sr : List (String × Nat × Nat)) (initLen runtimeLen : Nat) (creations : List (String × ByteArray)) :
    HRefinesFe (Object.ofModule U.module U.initEntry U.runtimeEntry si sr) (feModel P initLen runtimeLen creations)
      CalldataFits := by
  have h := checkFull_runtime_sound hc si sr initLen runtimeLen creations
  intro I σ A feed out ho ha hout
  exact h I σ A feed out ho ⟨ha, fun _ _ hmem => nomatch hmem⟩ hout

/-- `runtimeOk_sound` when the plan leaves no arm out. -/
theorem runtimeOk_sound_all {P : Program} {M : HModule} {ei er : String} {fns : List FnRec}
    (hok : runtimeOk P M er { fns, uncovered := [] } = true)
    (si sr : List (String × Nat × Nat)) (initLen runtimeLen : Nat) (creations : List (String × ByteArray)) :
    HRefinesFe (Object.ofModule M ei er si sr) (feModel P initLen runtimeLen creations) CalldataFits :=
  fun I σ A feed out ho ha hout => runtimeOk_sound hok si sr initLen runtimeLen creations I σ A feed out ho
    ⟨ha, fun _ _ hmem => nomatch hmem⟩ hout

end Fe.Link2
