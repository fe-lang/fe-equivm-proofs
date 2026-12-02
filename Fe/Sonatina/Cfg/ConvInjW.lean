import Fe.Sonatina.Cfg.Conv
import Fe.Sonatina.Cfg.InjW

/-!
# Conventions in the injection world with private blocks (`s3/conv/DESIGN.md` §4)

`Rel2.injWWith c' c I env` is `Rel.injWWith` between the output in the context `c'` and the input in
`c`: worlds `InjW` (a block injection with watermarks and the caller's frozen blocks), values
`ValRel`, states `StRelW`, halting outcomes equal.  `Rel2.injWWith c c I env` is
`(Rel.injWWith c I env).toRel2` (`rfl`), so the single-context development is its diagonal.

`injW_call_conv` is the call lemma of `InjW.lean` (`injW_call`) for any convention: the caller
freezes the output blocks `S` it needs to survive, establishes the convention's `pre` at the
frozen world, and gets back the convention's `rv` together with the facts about worlds `CallRes`
holds (the caller's frozen blocks are exactly the caller's, each block of `S` holds what it held
and is unmapped, an unmapped output block or an input block out of the range stays so).
`injW_call_of_conv` is `injW_call`'s statement from it: nothing is lost.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- The injection with private blocks between the output in `c'` and the input in `c`, the
    environment relation a parameter. -/
def Rel2.injWWith (c' c : H.Ctx) (I : ExecutionEnv) (env : InjW → H.HEnv → H.HEnv → Prop) :
    Rel2 (HLang c' I) (HLang c I) where
  W := InjW
  le := InjW.le
  le_refl := InjW.le_refl
  le_trans := InjW.le_trans
  val w := ValRel w.inj
  st := StRelW
  halt := Eq
  env := env
  val_mono hle hv := hv.mono hle.inj

/-- Where the output binds a subset of the input's variables, with related values. -/
abbrev Rel2.injW (c' c : H.Ctx) (I : ExecutionEnv) : Rel2 (HLang c' I) (HLang c I) :=
  Rel2.injWWith c' c I (Rel.envSub (L := HLang c I) fun w => ValRel w.inj)

theorem Rel2.injWWith_self (c : H.Ctx) (I : ExecutionEnv)
    (env : InjW → H.HEnv → H.HEnv → Prop) :
    Rel2.injWWith c c I env = (Rel.injWWith c I env).toRel2 := rfl

/-- The fundamental law in one context: `fundInjW`. -/
theorem fundInjW2 (c : H.Ctx) (I : ExecutionEnv) : (Rel2.injW c c I).Fund :=
  (fundInjW c I).toRel2

/-- What a caller that froze `S` learns of a call through the convention `k` that returned: `rv` at
    the frozen world and the world `ρ₁` the callee returned at; the world the caller goes on in,
    `ρ₁.unfreeze w`, above `w`, with the caller's frozen blocks and the states related; the frames
    of unmapped blocks; and each block of `S` as it was, unmapped. -/
def CallResConv {c' c : H.Ctx} {I : ExecutionEnv} {env : InjW → H.HEnv → H.HEnv → Prop}
    (k : Conv (Rel2.injWWith c' c I env)) (w : InjW) (S : List Nat)
    (cl : Call (HLang c' I) (HLang c I)) :
    FOut H.Val H.State H.Outcome → FOut H.Val H.State H.Outcome → Prop
  | .ret vs₁' st₁', .ret vs₁ st₁ =>
    ∃ ρ₁, InjW.le (w.freeze cl.st' cl.st S) ρ₁ ∧
      k.rv (w.freeze cl.st' cl.st S) ρ₁ cl ⟨vs₁', st₁', vs₁, st₁⟩ ∧
      InjW.le w (ρ₁.unfreeze w) ∧ (ρ₁.unfreeze w).priv = w.priv ∧
      StRelW (ρ₁.unfreeze w) st₁' st₁ ∧
      (∀ b', b' < cl.st'.blocks.size → w.inj.map b' = none → ρ₁.inj.map b' = none) ∧
      (∀ b, b < cl.st.blocks.size → (∀ x', w.inj.map x' ≠ some b) →
        ∀ x', ρ₁.inj.map x' ≠ some b) ∧
      ∀ b' ∈ S, st₁'.blocks[b']? = cl.st'.blocks[b']? ∧ ρ₁.inj.map b' = none
  | .halt x', .halt x => x' = x
  | _, _ => False

/-- A call through the table `K`, for a caller with output blocks `S` to keep: the arguments and
    states establish `pre` at the frozen world; the output's call `C'` is answered by the input's
    `C`, which halts with an excuse, or the call returns as `CallResConv` says. -/
theorem injW_call_conv {c' c : H.Ctx} {I : ExecutionEnv} {env : InjW → H.HEnv → H.HEnv → Prop}
    {K : String → Conv (Rel2.injWWith c' c I env)} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} (hC : CallLeConv K C' C) {w : InjW} {st' st : H.State}
    (hs : StRelW w st' st) {S : List Nat}
    (hS : ∀ b' ∈ S, b' < st'.blocks.size ∧ w.inj.map b' = none ∧ w.priv b' = none)
    {g : String} {vs' vs : List H.Val} (hpre : (K g).pre (w.freeze st' st S) ⟨vs', st', vs, st⟩)
    {o' : (HLang c' I).FO} (hc : C' g vs' st' o') :
    ∃ o, C g vs st o ∧ ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨
      CallResConv (K g) w S ⟨vs', st', vs, st⟩ o' o) := by
  obtain ⟨o, ho, hr⟩ := hC g _ ⟨vs', st', vs, st⟩ o' hpre hc
  refine ⟨o, ho, hr.imp id fun hr => ?_⟩
  cases o' with
  | ret vs₁' st₁' =>
    cases o with
    | ret vs₁ st₁ =>
      obtain ⟨ρ₁, hle₁, hs₁, hrv⟩ := hr
      obtain ⟨hle₂, hs₂, hfin⟩ := hs.unfreeze hS hle₁ hs₁
      exact ⟨ρ₁, hle₁, hrv, hle₂, rfl, hs₂, fun b' hb hn => InjW.le.unmapped_left hle₁ hb hn,
        fun b hb hn => InjW.le.unmapped_right hle₁ hb hn, hfin⟩
    | halt x => exact hr.elim
  | halt x' =>
    cases o with
    | ret vs₁ st₁ => exact hr.elim
    | halt x => exact hr

/-- `injW_call` from `injW_call_conv`: the identity convention everywhere. -/
theorem injW_call_of_conv {c : H.Ctx} {I : ExecutionEnv}
    {env : InjW → H.HEnv → H.HEnv → Prop} {C' C : CallRel (HLang c I)}
    (hC : CallLe (Rel.injWWith c I env) C' C) {w : InjW} {st' st : H.State}
    (hs : StRelW w st' st) {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel w.inj) vs' vs)
    {S : List Nat} (hS : ∀ b' ∈ S, b' < st'.blocks.size ∧ w.inj.map b' = none ∧ w.priv b' = none)
    {g : String} {o' : (HLang c I).FO} (hc : C' g vs' st' o') :
    ∃ o, C g vs st o ∧
      ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ CallRes w S st' st o' o) := by
  obtain ⟨o, ho, hr⟩ := injW_call_conv
    (K := fun _ => Conv.id (Rel.injWWith c I env).toRel2)
    ((callLe_iff (Rel.injWWith c I env) C' C).mpr hC) hs hS (g := g) (vs' := vs') (vs := vs)
    ⟨hv, (hs.freeze hS).2.1⟩ hc
  refine ⟨o, ho, hr.imp id fun hr => ?_⟩
  cases o' with
  | ret vs₁' st₁' =>
    cases o with
    | ret vs₁ st₁ =>
      obtain ⟨ρ₁, -, hrv, hle, hpr, hs₂, h₁, h₂, h₃⟩ := hr
      exact ⟨ρ₁.unfreeze w, hle, hpr, hrv, hs₂, h₁, h₂, h₃⟩
    | halt x => exact hr.elim
  | halt x' =>
    cases o with
    | ret vs₁ st₁ => exact hr.elim
    | halt x => exact hr

end Fe.Sonatina.Cfg
