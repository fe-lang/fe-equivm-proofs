import Fe.Sonatina.H.Compose
import Fe.Sonatina.FrameSafe

/-!
# Steps on H refine (design `s3/design.md` §3.1, §7.3)

How a step from a handover object `h` (the step's input) to `h'` (its output) is sound, and how
sound steps compose with the bytes' theorem.

- `OutRefines o₀ o`: the input's outcome `o₀` excuses the output's `o` (`ub`, `exhausted`) or ends
  as it does (`EndsAs`: the same exit, return data, accounts, logs and calls; §3.1).
- `ObjRefines h h'`: every run of `h'`'s runtime (constructor) from a world is matched by a run of
  `h`'s from the same world, feed included, whose outcome refines it.  It speaks of the section
  entries only, as `Object.Runtime` and `Object.Deploy` do, so a step that changes the calling
  convention of other functions (S4a, S4b, S5) can establish it too.  This is the relation the
  chain composes (`ObjRefines.trans`), and the one the bytes' theorem transfers along
  (`RefinesOnH.of_refines`, `RefinesDeployH.of_refines`, `ImplementsH.of_refines`).
- `StepRefines S S'`: the stronger, per-function form for a step that keeps every function's
  calling convention and the state exactly (S13, `edge_split`, `cfg_cleanup`, `adce` without
  allocation removal): every run of every function of `S'` from any arguments and state is
  matched by a run of the same function of `S` whose result is the same, or `ub` or
  `exhausted`.  It is what an induction over the output's derivation proves, calls included; it
  gives `ObjRefines` (`ObjRefines.of_steps`).
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM

/-! ## Outcomes -/

/-- The input's outcome `o₀` excuses the output's `o`, or ends as it does (§3.1). -/
def OutRefines (o₀ o : Outcome) : Prop :=
  o₀ = .ub ∨ o₀ = .exhausted ∨ ∃ r₀ r, o₀ = .ends r₀ ∧ o = .ends r ∧ EndsAs (some r₀) (some r)

theorem OutRefines.refl (o : Outcome) : OutRefines o o := by
  cases o with
  | ends r => exact .inr (.inr ⟨r, r, rfl, rfl, EndsAs.refl _⟩)
  | ub => exact .inl rfl
  | exhausted => exact .inr (.inl rfl)

theorem OutRefines.trans {o₁ o₂ o₃ : Outcome} (h₁ : OutRefines o₁ o₂) (h₂ : OutRefines o₂ o₃) :
    OutRefines o₁ o₃ := by
  rcases h₁ with h | h | ⟨r₁, r₂, rfl, rfl, e₁⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases h₂ with h | h | ⟨r₂', r₃, h₂', rfl, e₂⟩
    · cases h
    · cases h
    · cases h₂'
      exact .inr (.inr ⟨r₁, r₃, rfl, rfl, e₁.trans e₂⟩)

/-- An outcome that refines a matching one matches (§7.2). -/
theorem Matches.of_refines {o₀ o : Outcome} {r : Except (Exit World) (ByteArray × World)}
    (h : OutRefines o₀ o) (hm : Matches o r) : Matches o₀ r := by
  rcases h with h | h | ⟨r₀, r', rfl, rfl, e⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases hm with hm | hm | ⟨r'', hm, e'⟩
    · cases hm
    · cases hm
    · cases hm
      exact .inr (.inr ⟨r₀, rfl, e.trans e'⟩)

/-- An outcome that refines one that is an excuse or agrees with the bytes is one too. -/
theorem OutRefines.agrees {p : Profile} {evm : EvmResult} {o₀ o : Outcome} (h : OutRefines o₀ o)
    (ho : o = .ub ∨ o = .exhausted ∨ ∃ r, o = .ends r ∧ Agrees p evm (some r)) :
    o₀ = .ub ∨ o₀ = .exhausted ∨ ∃ r, o₀ = .ends r ∧ Agrees p evm (some r) := by
  rcases h with h | h | ⟨r₀, r', rfl, rfl, e⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases ho with ho | ho | ⟨r'', ho, hag⟩
    · cases ho
    · cases ho
    · cases ho
      exact .inr (.inr ⟨r₀, rfl, Agrees.of_endsAs e hag⟩)

/-! ## Objects -/

/-- A step from `h` to `h'` is sound: every run of `h'`'s runtime and constructor is matched by a
    run of `h`'s from the same world, feed included, whose outcome refines it. -/
def ObjRefines (h h' : Object) : Prop :=
  (∀ I w out, h'.Runtime I w out → ∃ out₀, h.Runtime I w out₀ ∧ OutRefines out₀ out) ∧
    ∀ args I w out, h'.Deploy args I w out → ∃ out₀, h.Deploy args I w out₀ ∧ OutRefines out₀ out

theorem ObjRefines.runtime {h h' : Object} (r : ObjRefines h h') {I : ExecutionEnv} {w : World}
    {out : Outcome} (hr : h'.Runtime I w out) : ∃ out₀, h.Runtime I w out₀ ∧ OutRefines out₀ out :=
  r.1 I w out hr

theorem ObjRefines.deploy {h h' : Object} (r : ObjRefines h h') {args : ByteArray}
    {I : ExecutionEnv} {w : World} {out : Outcome} (hr : h'.Deploy args I w out) :
    ∃ out₀, h.Deploy args I w out₀ ∧ OutRefines out₀ out :=
  r.2 args I w out hr

theorem ObjRefines.refl (h : Object) : ObjRefines h h :=
  ⟨fun _ _ out hr => ⟨out, hr, .refl out⟩, fun _ _ _ out hr => ⟨out, hr, .refl out⟩⟩

theorem ObjRefines.trans {h₁ h₂ h₃ : Object} (r₁ : ObjRefines h₁ h₂) (r₂ : ObjRefines h₂ h₃) :
    ObjRefines h₁ h₃ := by
  refine ⟨fun I w out hr => ?_, fun args I w out hr => ?_⟩
  · obtain ⟨o₂, h₂, e₂⟩ := r₂.runtime hr
    obtain ⟨o₁, h₁, e₁⟩ := r₁.runtime h₂
    exact ⟨o₁, h₁, e₁.trans e₂⟩
  · obtain ⟨o₂, h₂, e₂⟩ := r₂.deploy hr
    obtain ⟨o₁, h₁, e₁⟩ := r₁.deploy h₂
    exact ⟨o₁, h₁, e₁.trans e₂⟩

/-! ## Per-function steps -/

/-- The input's function result `o₀` is `ub` or `exhausted`, or the output's `o` itself. -/
def FOutRefines (o₀ o : FOut) : Prop := o₀ = .halt .ub ∨ o₀ = .halt .exhausted ∨ o₀ = o

theorem FOutRefines.refl (o : FOut) : FOutRefines o o := .inr (.inr rfl)

theorem FOutRefines.trans {o₁ o₂ o₃ : FOut} (h₁ : FOutRefines o₁ o₂) (h₂ : FOutRefines o₂ o₃) :
    FOutRefines o₁ o₃ := by
  rcases h₁ with h | h | rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact h₂

theorem FOutRefines.halt {o₀ : FOut} {out : Outcome} (h : FOutRefines o₀ (.halt out)) :
    ∃ out₀, o₀ = .halt out₀ ∧ OutRefines out₀ out := by
  rcases h with rfl | rfl | rfl
  · exact ⟨.ub, rfl, .inl rfl⟩
  · exact ⟨.exhausted, rfl, .inr (.inl rfl)⟩
  · exact ⟨out, rfl, .refl out⟩

/-- A step from section `S` to `S'` that keeps every function's calling convention and the state:
    the same entry, and every run of a function of `S'` is matched by a run of the same function
    of `S` from the same arguments and state, feed included, that ends the same, or is `ub` or
    `exhausted`. -/
def StepRefines (S S' : HSection) : Prop :=
  S'.entry = S.entry ∧
    ∀ I name args st o, ExecFunc S' I name args st o →
      ∃ o₀, ExecFunc S I name args st o₀ ∧ FOutRefines o₀ o

theorem StepRefines.refl (S : HSection) : StepRefines S S :=
  ⟨rfl, fun _ _ _ _ o h => ⟨o, h, .refl o⟩⟩

theorem StepRefines.trans {S₁ S₂ S₃ : HSection} (r₁ : StepRefines S₁ S₂) (r₂ : StepRefines S₂ S₃) :
    StepRefines S₁ S₃ := by
  refine ⟨r₂.1.trans r₁.1, fun I name args st o h => ?_⟩
  obtain ⟨o₂, h₂, e₂⟩ := r₂.2 I name args st o h
  obtain ⟨o₁, h₁, e₁⟩ := r₁.2 I name args st o₂ h₂
  exact ⟨o₁, h₁, e₁.trans e₂⟩

/-- A section entry's run refines along a per-function step. -/
theorem StepRefines.entry {S S' : HSection} (r : StepRefines S S') {I : ExecutionEnv}
    {st : State} {out : Outcome} (h : ExecFunc S' I S'.entry [] st (.halt out)) :
    ∃ out₀, ExecFunc S I S.entry [] st (.halt out₀) ∧ OutRefines out₀ out := by
  obtain ⟨o₀, h₀, e⟩ := r.2 I _ _ st _ h
  obtain ⟨out₀, rfl, e'⟩ := e.halt
  exact ⟨out₀, r.1 ▸ h₀, e'⟩

/-- Per-function steps of both sections give a step of the object. -/
theorem ObjRefines.of_steps {h h' : Object} (ri : StepRefines h.init h'.init)
    (rr : StepRefines h.runtime h'.runtime) : ObjRefines h h' :=
  ⟨fun _ _ _ hr => rr.entry hr, fun _ _ _ _ hr => ri.entry hr⟩

/-! ## Per-section steps -/

/-- A step from section `S` to `S'` at its entry: every halting run of `S'`'s entry from the
    initial state of a world `w` is matched by a run of `S`'s entry from the same state whose
    outcome refines it.  Unlike `StepRefines`, it compares nothing but what the section's entry
    run observes, so a step that adds or removes memory blocks (an `alloca`) in internal
    functions, or changes their calling convention, can establish it. -/
def SecRefines (S S' : HSection) : Prop :=
  ∀ I w out, ExecFunc S' I S'.entry [] (State.init w) (.halt out) →
    ∃ out₀, ExecFunc S I S.entry [] (State.init w) (.halt out₀) ∧ OutRefines out₀ out

theorem SecRefines.refl (S : HSection) : SecRefines S S :=
  fun _ _ out h => ⟨out, h, .refl out⟩

theorem SecRefines.trans {S₁ S₂ S₃ : HSection} (r₁ : SecRefines S₁ S₂) (r₂ : SecRefines S₂ S₃) :
    SecRefines S₁ S₃ := by
  intro I w out h
  obtain ⟨o₂, h₂, e₂⟩ := r₂ I w out h
  obtain ⟨o₁, h₁, e₁⟩ := r₁ I w o₂ h₂
  exact ⟨o₁, h₁, e₁.trans e₂⟩

theorem StepRefines.toSec {S S' : HSection} (r : StepRefines S S') : SecRefines S S' :=
  fun _ _ _ h => r.entry h

/-- Entry-level refinements of both sections give a step of the object. -/
theorem ObjRefines.of_secs {h h' : Object} (ri : SecRefines h.init h'.init)
    (rr : SecRefines h.runtime h'.runtime) : ObjRefines h h' :=
  ⟨fun I w out hr => rr I w out hr, fun _ I w out hr => ri I w out hr⟩

/-! ## The bytes' theorem along a step -/

/-- Partial correctness against `h'` (§7.2) gives it against `h`. -/
theorem ImplementsH.of_refines {h h' : Object} {ir : ContractModel} {admits : ExecutionEnv → Prop}
    (hm : ImplementsH h' ir admits) (r : ObjRefines h h') : ImplementsH h ir admits := by
  intro I σ A feed res ho ha hrun
  obtain ⟨out, hout, hmat⟩ := hm I σ A feed res ho ha hrun
  obtain ⟨out₀, h₀, e⟩ := r.runtime hout
  exact ⟨out₀, h₀, hmat.of_refines e⟩

theorem ImplementsDeployH.of_refines {h h' : Object} {ir : ContractModel}
    {creation irRuntime : ByteArray} {validArgs : ByteArray → Prop} {admits : ExecutionEnv → Prop}
    (hm : ImplementsDeployH h' ir creation irRuntime validArgs admits) (r : ObjRefines h h') :
    ImplementsDeployH h ir creation irRuntime validArgs admits := by
  intro I σ A feed args res hv hc ho hp ha hrun
  obtain ⟨out, hout, hmat⟩ := hm I σ A feed args res hv hc ho hp ha hrun
  obtain ⟨out₀, h₀, e⟩ := r.deploy hout
  exact ⟨out₀, h₀, hmat.of_refines e⟩

/-- The bytes refine `h'` on calls (§7.4), so they refine `h`. -/
theorem RefinesOnH.of_refines {p : Profile} {code : ByteArray} {h h' : Object}
    {admits : ExecutionEnv → Prop} (hb : RefinesOnH p code h' admits) (r : ObjRefines h h') :
    RefinesOnH p code h admits := by
  intro σ σ₀ g A I tail hc ht ho ha
  rcases hb σ σ₀ g A I tail hc ht ho ha with hx | ⟨feed, hreal, out, hout, hcase⟩
  · exact .inl hx
  · obtain ⟨out₀, h₀, e⟩ := r.runtime hout
    exact .inr ⟨feed, hreal, out₀, h₀, e.agrees hcase⟩

/-- The bytes refine `h'` on deployments (§7.4), so they refine `h`. -/
theorem RefinesDeployH.of_refines {p : Profile} {creation : ByteArray} {h h' : Object}
    {validArgs : ByteArray → Prop} {admits : ExecutionEnv → Prop}
    (hb : RefinesDeployH p creation h' validArgs admits) (r : ObjRefines h h') :
    RefinesDeployH p creation h validArgs admits := by
  intro σ σ₀ g A I args hv hc ho hp ha
  rcases hb σ σ₀ g A I args hv hc ho hp ha with hx | ⟨feed, hreal, out, hout, hcase⟩
  · exact .inl hx
  · obtain ⟨out₀, h₀, e⟩ := r.deploy hout
    exact .inr ⟨feed, hreal, out₀, h₀, e.agrees hcase⟩

/-- The excuse of `slice1_deploy_code` (`Stage3/Place/Deploy.lean`) along a step: where `h'`'s
    constructor has a `ub` or `exhausted` run from a world, so has `h`'s. -/
theorem ObjRefines.deploy_excuse {h h' : Object} (r : ObjRefines h h') {args : ByteArray}
    {I : ExecutionEnv} {w : World}
    (hx : h'.Deploy args I w .ub ∨ h'.Deploy args I w .exhausted) :
    h.Deploy args I w .ub ∨ h.Deploy args I w .exhausted := by
  have key : ∀ {o : Outcome}, (o = .ub ∨ o = .exhausted) → h'.Deploy args I w o →
      h.Deploy args I w .ub ∨ h.Deploy args I w .exhausted := by
    intro o ho hd
    obtain ⟨o₀, h₀, e⟩ := r.deploy hd
    rcases e with rfl | rfl | ⟨r₀, r', rfl, rfl, -⟩
    · exact .inl h₀
    · exact .inr h₀
    · rcases ho with ho | ho <;> cases ho
  rcases hx with hx | hx
  · exact key (.inl rfl) hx
  · exact key (.inr rfl) hx

/-! ## Refinement under a condition on the execution environment

A step may refine only for the runs whose execution environment satisfies a condition `Q`: `const_data` (S3) replaces a
`const.load` by a read of the running code, which it knows only where the code holds the globals' data (`GlobalsRead`), so `Q I`
is a condition on `I.code`; a pass that uses a bound on the length of the calldata (`CalldataFits`) has `Q` a condition on the
calldata.  `SecRefinesIf Q`, `ObjRefinesIf Qr Qi` (`Qr` of the runtime's environment, `Qi` of the constructor's).  `SecRefines`
and `ObjRefines` are the unconditional ones (`SecRefines.toIf`, `ObjRefines.toIf`); `ObjRefinesIf.mono` weakens the condition (two
steps with different conditions compose at the conjunction); the frame's condition adds the account of the code owner
(`ObjRefinesQ`, below). -/

/-- Every halting run of `S'`'s entry from the initial state of a world, in a call whose environment satisfies `Q`, is matched by
    a run of `S`'s entry from the same state whose outcome refines it. -/
def SecRefinesIf (Q : ExecutionEnv → Prop) (S S' : HSection) : Prop :=
  ∀ I w out, Q I → ExecFunc S' I S'.entry [] (State.init w) (.halt out) →
    ∃ out₀, ExecFunc S I S.entry [] (State.init w) (.halt out₀) ∧ OutRefines out₀ out

theorem SecRefines.toIf {Q : ExecutionEnv → Prop} {S S' : HSection} (r : SecRefines S S') : SecRefinesIf Q S S' :=
  fun I w out _ h => r I w out h

theorem SecRefines.ofIfTrue {S S' : HSection} (r : SecRefinesIf (fun _ => True) S S') : SecRefines S S' :=
  fun I w out h => r I w out trivial h

theorem SecRefinesIf.mono {Q Q' : ExecutionEnv → Prop} {S S' : HSection} (r : SecRefinesIf Q S S')
    (hq : ∀ I, Q' I → Q I) : SecRefinesIf Q' S S' :=
  fun I w out hQ h => r I w out (hq I hQ) h

theorem SecRefinesIf.trans {Q : ExecutionEnv → Prop} {S₁ S₂ S₃ : HSection}
    (r₁ : SecRefinesIf Q S₁ S₂) (r₂ : SecRefinesIf Q S₂ S₃) : SecRefinesIf Q S₁ S₃ := by
  intro I w out hQ h
  obtain ⟨o₂, h₂, e₂⟩ := r₂ I w out hQ h
  obtain ⟨o₁, h₁, e₁⟩ := r₁ I w o₂ hQ h₂
  exact ⟨o₁, h₁, e₁.trans e₂⟩

/-- `ObjRefines` for the calls whose environment satisfies `Qr` (the runtime's) and `Qi` (the constructor's). -/
def ObjRefinesIf (Qr Qi : ExecutionEnv → Prop) (h h' : Object) : Prop :=
  SecRefinesIf Qr h.runtime h'.runtime ∧
    ∀ args I w out, Qi I → h'.Deploy args I w out →
      ∃ out₀, h.Deploy args I w out₀ ∧ OutRefines out₀ out

theorem ObjRefines.toIf {Qr Qi : ExecutionEnv → Prop} {h h' : Object} (r : ObjRefines h h') : ObjRefinesIf Qr Qi h h' :=
  ⟨fun _ _ _ _ hr => r.runtime hr, fun _ _ _ _ _ hd => r.deploy hd⟩

theorem ObjRefinesIf.mono {Qr Qi Qr' Qi' : ExecutionEnv → Prop} {h h' : Object} (r : ObjRefinesIf Qr Qi h h')
    (hr : ∀ I, Qr' I → Qr I) (hi : ∀ I, Qi' I → Qi I) : ObjRefinesIf Qr' Qi' h h' :=
  ⟨r.1.mono hr, fun args I w out hQ hd => r.2 args I w out (hi I hQ) hd⟩

theorem ObjRefinesIf.trans {Qr Qi : ExecutionEnv → Prop} {h₁ h₂ h₃ : Object}
    (r₁ : ObjRefinesIf Qr Qi h₁ h₂) (r₂ : ObjRefinesIf Qr Qi h₂ h₃) : ObjRefinesIf Qr Qi h₁ h₃ := by
  refine ⟨r₁.1.trans r₂.1, fun args I w out hQ hd => ?_⟩
  obtain ⟨o₂, h₂, e₂⟩ := r₂.2 args I w out hQ hd
  obtain ⟨o₁, h₁, e₁⟩ := r₁.2 args I w o₂ hQ h₂
  exact ⟨o₁, h₁, e₁.trans e₂⟩

/-! ## The conditions of the frame

Every step of the frame (`Stage3/Steps`) refines under the conditions the bytes' theorem hands over (`RefinesOnH.of_frame`,
`RefinesDeployH.of_frame`): in a call of the runtime bytes `rc` followed by any bytes (the immutable fields a constructor
appends), whose calldata fits and whose code is shorter than `2 ^ 256` bytes (`QR rc`), and in a call of the creation bytes `ic`
followed by arguments whose calldata and code fit (`QI ic`: the arguments are unbounded otherwise), at an account that exists
(`OwnerExists`, of the world the run starts from).  A step that holds unconditionally is lifted by `ObjRefines.toQ`, one under
`QR rc` and `QI ic` alone by `ObjRefinesIf.toQ`; a step that needs the bound on the calldata (`known_bits_simplify`'s `and` masks
of a length), the bound on the code in the constructor (its masks of the arguments' length, `codesize` less the creation bytes')
or the code itself (`const_data`'s reads of the embedded data) uses the condition.  A step that forwards a stored word to a later
load of the same slot needs the account: without it `SSTORE` drops the write (`storeWord`).  The deployments the frame's
theorems speak of are those whose calldata and code fit; the bytes' theorem is for those whose calldata fits
(`RefinesDeployH.mono`). -/

/-- The calls of the runtime bytes `rc` followed by any bytes, whose calldata fits and whose code is shorter than `2 ^ 256`
    bytes. -/
def QR (rc : ByteArray) (I : ExecutionEnv) : Prop :=
  CalldataFits I ∧ (∃ tail, I.code = rc ++ tail) ∧ I.code.size < 2 ^ 256

/-- The calls of the creation bytes `ic` followed by arguments whose calldata and code fit. -/
def QI (ic : ByteArray) (I : ExecutionEnv) : Prop := CalldataFits I ∧ CodeFits I ∧ ∃ args, I.code = ic ++ args

/-- `SecRefinesIf Q` at an account that exists: every halting run of `S'`'s entry from the initial state of a world whose account
    map has the code owner's account, in a call whose environment satisfies `Q`, is matched by a run of `S`'s entry from the same
    state whose outcome refines it. -/
def SecRefinesQ (Q : ExecutionEnv → Prop) (S S' : HSection) : Prop :=
  ∀ I w out, Q I → OwnerExists w.accounts I → ExecFunc S' I S'.entry [] (State.init w) (.halt out) →
    ∃ out₀, ExecFunc S I S.entry [] (State.init w) (.halt out₀) ∧ OutRefines out₀ out

theorem SecRefinesIf.toQ {Q : ExecutionEnv → Prop} {S S' : HSection} (r : SecRefinesIf Q S S') : SecRefinesQ Q S S' :=
  fun I w out hQ _ h => r I w out hQ h

theorem SecRefinesQ.trans {Q : ExecutionEnv → Prop} {S₁ S₂ S₃ : HSection}
    (r₁ : SecRefinesQ Q S₁ S₂) (r₂ : SecRefinesQ Q S₂ S₃) : SecRefinesQ Q S₁ S₃ := by
  intro I w out hQ ho h
  obtain ⟨o₂, h₂, e₂⟩ := r₂ I w out hQ ho h
  obtain ⟨o₁, h₁, e₁⟩ := r₁ I w o₂ hQ ho h₂
  exact ⟨o₁, h₁, e₁.trans e₂⟩

/-- `h'` is refined by `h` under the conditions of the frame for the runtime bytes `rc` and the creation bytes `ic`, at an
    account that exists. -/
def ObjRefinesQ (rc ic : ByteArray) (h h' : Object) : Prop :=
  SecRefinesQ (QR rc) h.runtime h'.runtime ∧
    ∀ args I w out, QI ic I → OwnerExists w.accounts I → h'.Deploy args I w out →
      ∃ out₀, h.Deploy args I w out₀ ∧ OutRefines out₀ out

theorem ObjRefinesIf.toQ {rc ic : ByteArray} {h h' : Object} (r : ObjRefinesIf (QR rc) (QI ic) h h') :
    ObjRefinesQ rc ic h h' :=
  ⟨r.1.toQ, fun args I w out hQ _ hd => r.2 args I w out hQ hd⟩

theorem ObjRefines.toQ {rc ic : ByteArray} {h h' : Object} (r : ObjRefines h h') : ObjRefinesQ rc ic h h' :=
  r.toIf.toQ

theorem ObjRefinesQ.trans {rc ic : ByteArray} {h₁ h₂ h₃ : Object}
    (r₁ : ObjRefinesQ rc ic h₁ h₂) (r₂ : ObjRefinesQ rc ic h₂ h₃) : ObjRefinesQ rc ic h₁ h₃ := by
  refine ⟨r₁.1.trans r₂.1, fun args I w out hQ ho hd => ?_⟩
  obtain ⟨o₂, h₂, e₂⟩ := r₂.2 args I w out hQ ho hd
  obtain ⟨o₁, h₁, e₁⟩ := r₁.2 args I w o₂ hQ ho h₂
  exact ⟨o₁, h₁, e₁.trans e₂⟩

/-- Entry-level refinements of both sections at an account that exists give a step of the object under the conditions of the
    frame. -/
theorem ObjRefinesQ.of_secs {rc ic : ByteArray} {h h' : Object} (ri : SecRefinesQ (QI ic) h.init h'.init)
    (rr : SecRefinesQ (QR rc) h.runtime h'.runtime) : ObjRefinesQ rc ic h h' :=
  ⟨rr, fun _ I w out hQ ho hr => ri I w out hQ ho hr⟩

/-- The runtime bytes refine `h'` for the calls of `CalldataFits`, and `h` refines `h'` under the conditions of the frame: they
    refine `h`.  The bytes' theorem speaks of calls at an account that exists, and `World.init σ` has the accounts `σ`. -/
theorem RefinesOnH.of_frame {p : Profile} {rc : ByteArray} {ic : ByteArray} {h h' : Object}
    (hb : RefinesOnH p rc h' CalldataFits) (r : ObjRefinesQ rc ic h h') : RefinesOnH p rc h CalldataFits := by
  intro σ σ₀ g A I tail hc hs ho ha
  rcases hb σ σ₀ g A I tail hc hs ho ha with hx | ⟨feed, hreal, out, hout, hcase⟩
  · exact .inl hx
  · obtain ⟨out₀, h₀, e⟩ := r.1 I (World.init σ A feed) out ⟨ha, ⟨tail, hc⟩, hs⟩ ho hout
    exact .inr ⟨feed, hreal, out₀, h₀, e.agrees hcase⟩

/-- `RefinesDeployH` on fewer calls: those `admits'` holds of, when `admits` holds of each. -/
theorem RefinesDeployH.mono {p : Profile} {creation : ByteArray} {h : Object} {validArgs : ByteArray → Prop}
    {admits admits' : ExecutionEnv → Prop} (hb : RefinesDeployH p creation h validArgs admits)
    (ha : ∀ I, admits' I → admits I) : RefinesDeployH p creation h validArgs admits' := by
  intro σ σ₀ g A I args hv hc ho hp hI
  exact hb σ σ₀ g A I args hv hc ho hp (ha I hI)

/-- The same for deployments by the creation bytes `ic` whose calldata and code fit. -/
theorem RefinesDeployH.of_frame {p : Profile} {rc : ByteArray} {ic : ByteArray} {h h' : Object}
    {validArgs : ByteArray → Prop}
    (hb : RefinesDeployH p ic h' validArgs (fun I => CalldataFits I ∧ CodeFits I)) (r : ObjRefinesQ rc ic h h') :
    RefinesDeployH p ic h validArgs (fun I => CalldataFits I ∧ CodeFits I) := by
  intro σ σ₀ g A I args hv hc ho hp ha
  rcases hb σ σ₀ g A I args hv hc ho hp ha with hx | ⟨feed, hreal, out, hout, hcase⟩
  · exact .inl hx
  · obtain ⟨out₀, h₀, e⟩ := r.2 args I (World.init σ A feed) out ⟨ha.1, ha.2, args, hc⟩ ho hout
    exact .inr ⟨feed, hreal, out₀, h₀, e.agrees hcase⟩

/-- The excuse of a deployment of the creation bytes `ic` with arguments `args`, a calldata and a code that fit, at an account
    that exists, along a step under the conditions of the frame. -/
theorem ObjRefinesQ.deploy_excuse {rc ic : ByteArray} {h h' : Object} (r : ObjRefinesQ rc ic h h') {args : ByteArray}
    {I : ExecutionEnv} {w : World} (hI : I.code = ic ++ args) (hcf : CalldataFits I) (hcs : CodeFits I)
    (hx : h'.Deploy args I w .ub ∨ h'.Deploy args I w .exhausted) (ho : OwnerExists w.accounts I) :
    h.Deploy args I w .ub ∨ h.Deploy args I w .exhausted := by
  have key : ∀ {o : Outcome}, (o = .ub ∨ o = .exhausted) → h'.Deploy args I w o →
      h.Deploy args I w .ub ∨ h.Deploy args I w .exhausted := by
    intro o hu hd
    obtain ⟨o₀, h₀, e⟩ := r.2 args I w o ⟨hcf, hcs, args, hI⟩ ho hd
    rcases e with rfl | rfl | ⟨r₀, r', rfl, rfl, -⟩
    · exact .inl h₀
    · exact .inr h₀
    · rcases hu with hu | hu <;> cases hu
  rcases hx with hx | hx
  · exact key (.inl rfl) hx
  · exact key (.inr rfl) hx

/-- Entry-level refinements of both sections under conditions give a step of the object under them. -/
theorem ObjRefinesIf.of_secs {Qr Qi : ExecutionEnv → Prop} {h h' : Object} (ri : SecRefinesIf Qi h.init h'.init)
    (rr : SecRefinesIf Qr h.runtime h'.runtime) : ObjRefinesIf Qr Qi h h' :=
  ⟨rr, fun _ I w out hQ hr => ri I w out hQ hr⟩

theorem ObjRefinesQ.refl (rc ic : ByteArray) (h : Object) : ObjRefinesQ rc ic h h := (ObjRefines.refl h).toQ

end Fe.Sonatina.H
