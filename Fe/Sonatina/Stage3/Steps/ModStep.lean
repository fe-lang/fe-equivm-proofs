import Fe.Sonatina.Cfg.RelValid
import Fe.Sonatina.Stage3.Steps.InlineSound
import Fe.Sonatina.Stage3.Steps.Select
import Fe.Sonatina.Stage3.Steps.SigOptSound
import Fe.Sonatina.Cfg.AdceH
import Fe.Sonatina.Stage3.Steps.AdceNorm
import Fe.Sonatina.Stage3.Steps.BrCanon
import Fe.Sonatina.Stage3.Steps.CleanupX
import Fe.Sonatina.Stage3.Steps.BrCanonX
import Fe.Sonatina.Stage3.Steps.LoadStore

/-!
# Module-level refinement bridges for `slice3g` kernel instances

In `ModOpt`, every pass transforms one `HModule` shared by both `init` and `runtime` sections
(`Object.ofModule M ei er si sr`).  Checking a pass through `checkUpdate` checks every changed
function twice (once per section).

This module provides direct `HModule`-level lifting theorems into `ObjRefinesQ`:
- `FuncsRel` + `modRel_objRefinesQ`: lifts per-function `FuncSimV` proofs (under `CalldataFits`)
  across a balanced-append list of functions, checking each changed function **once** for both
  `init` and `runtime`, with zero `decide +kernel` in Layer 2.
- `modRel_objRefinesQ_syms`: the same for passes (such as `Licm`) that also require
  `AdceH.SymsDeclared` on the section's symbol table.
- `modSub_objRefinesQ`: lifts a single module-level function inclusion check (`dead_func_elim`,
  `inline` drops, or `U → M_0` selection) to both sections simultaneously.
- `modInline_objRefinesQ`: lifts a single `Inline.replay` equality directly to `ObjRefinesQ`.
- `modSigOpt_objRefinesQ`: lifts a single `SigOpt.secCheckUpdate` directly to `ObjRefinesQ`.
-/

namespace Fe.Sonatina.Stage3.Place.ModStep

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

/-! ## Pointwise function-list relation (`FuncsRel`) -/

/-- Pointwise relation on two function lists of the same shape and names: each function is either
    unchanged (`same`, `refl`) or replaced by a same-named function satisfying `R` (`step`),
    composing over balanced-append slices (`append`). -/
inductive FuncsRel (R : HFunc → HFunc → Prop) : List HFunc → List HFunc → Prop
  | nil : FuncsRel R [] []
  | same {f : HFunc} {xs ys : List HFunc} : FuncsRel R xs ys → FuncsRel R (f :: xs) (f :: ys)
  | step {f f' : HFunc} {xs ys : List HFunc} :
      f'.name = f.name → R f f' → FuncsRel R xs ys → FuncsRel R (f :: xs) (f' :: ys)
  | append {xs₁ xs₂ ys₁ ys₂ : List HFunc} :
      FuncsRel R xs₁ ys₁ → FuncsRel R xs₂ ys₂ → FuncsRel R (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | refl (xs : List HFunc) : FuncsRel R xs xs

private theorem FuncsRel.find?_isSome {R : HFunc → HFunc → Prop} {g : String} :
    ∀ {xs ys : List HFunc}, FuncsRel R xs ys →
      (xs.find? (·.name == g)).isSome = true → (ys.find? (·.name == g)).isSome = true
  | _, _, .nil, ha => ha
  | _, _, .refl _, ha => ha
  | _, _, .same hr, ha => by
    simp only [List.find?_cons] at ha ⊢
    split at ha
    · simp
    · exact FuncsRel.find?_isSome hr ha
  | _, _, .step hn _ hr, ha => by
    simp only [List.find?_cons, hn] at ha ⊢
    split at ha
    · simp
    · exact FuncsRel.find?_isSome hr ha
  | _, _, .append (xs₁ := a₁) (ys₁ := b₁) h₁ h₂, ha => by
    rw [List.find?_append] at ha ⊢
    cases h1 : a₁.find? (·.name == g) with
    | some _ =>
      have hb := FuncsRel.find?_isSome (g := g) h₁ (by rw [h1]; rfl)
      cases h2 : b₁.find? (·.name == g) with
      | some _ => simp
      | none => simp [h2] at hb
    | none =>
      rw [h1, Option.none_or] at ha
      have hb := FuncsRel.find?_isSome h₂ ha
      cases h2 : b₁.find? (·.name == g) with
      | some _ => simp
      | none => simpa using hb

/-- `FuncsRel` preserves `find?` by function name: every function found in `ys` is found at the
    same name in `xs` and is either identical or related by `R`. -/
theorem FuncsRel.find? {R : HFunc → HFunc → Prop} {xs ys : List HFunc} (h : FuncsRel R xs ys) :
    ∀ {g : String} {f' : HFunc}, ys.find? (·.name == g) = some f' →
      ∃ f, xs.find? (·.name == g) = some f ∧ (f' = f ∨ R f f') := by
  induction h with
  | nil => intro _ _ hf; cases hf
  | refl xs => intro g f' hf; exact ⟨f', hf, .inl rfl⟩
  | same _ ih =>
    intro g f' hf
    simp only [List.find?_cons] at hf ⊢
    split at hf
    · cases hf; exact ⟨_, rfl, .inl rfl⟩
    · exact ih hf
  | step hname hr _ ih =>
    rename_i f f₀ xs ys _
    intro g f' hf
    simp only [List.find?_cons, hname] at hf ⊢
    split at hf
    · cases hf; exact ⟨f, rfl, .inr hr⟩
    · exact ih hf
  | append h₁ h₂ ih₁ ih₂ =>
    rename_i xs₁ xs₂ ys₁ ys₂
    intro g f' hf
    rw [List.find?_append] at hf ⊢
    cases hy₁ : ys₁.find? (·.name == g) with
    | some f₁ =>
      rw [hy₁, Option.some_or] at hf
      cases hf
      obtain ⟨f, hf₁, hr⟩ := ih₁ hy₁
      rw [hf₁, Option.some_or]
      exact ⟨f, rfl, hr⟩
    | none =>
      rw [hy₁, Option.none_or] at hf
      have hx₁ : xs₁.find? (·.name == g) = none := by
        cases hx : xs₁.find? (·.name == g) with
        | none => rfl
        | some f =>
          have hs := FuncsRel.find?_isSome (g := g) h₁ (by rw [hx]; rfl)
          rw [hy₁] at hs
          cases hs
      rw [hx₁, Option.none_or]
      exact ih₂ hf

/-! ## Lifting `FuncsRel` to `ObjRefinesQ` (once for both `init` and `runtime`) -/

/-- Lift a module-level `FuncsRel` of `FuncSimV` proofs (under `CalldataFits`) to `ObjRefinesQ`
    across both `init` and `runtime` sections simultaneously. -/
theorem modRel_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {structs : List (String × List Ty)} {globals : List HGlobal} {lim : Option Nat}
    {fs₁ fs₂ : List HFunc}
    (hrel : FuncsRel (fun f f' => ∀ (S : HSection) (I : ExecutionEnv),
      S.module.structs = structs → S.module.globals = globals → CalldataFits I → FuncSimV S.ctx I f' f) fs₁ fs₂) :
    ObjRefinesQ rc ic
      (Object.ofModule ⟨structs, fs₁, lim, globals⟩ ei er si sr)
      (Object.ofModule ⟨structs, fs₂, lim, globals⟩ ei er si sr) := by
  have mkSec : ∀ (Q : ExecutionEnv → Prop), (∀ I, Q I → CalldataFits I) →
      ∀ (ent : String) (syms : List (String × Nat × Nat)),
      H.SecRefinesIf Q ⟨⟨structs, fs₁, lim, globals⟩, ent, syms⟩ ⟨⟨structs, fs₂, lim, globals⟩, ent, syms⟩ := by
    intro Q hQ ent syms
    refine secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g f' hg => ?_
    obtain ⟨f, hf, hr⟩ := hrel.find? hg
    refine ⟨f, hf, fun I hQI => ?_⟩
    rcases hr with rfl | hsim
    · exact FuncSim.ofEqSub (FuncSim.refl (fundH _ I) f')
    · exact hsim ⟨⟨structs, fs₁, lim, globals⟩, ent, syms⟩ I rfl rfl (hQ I hQI)
  exact (ObjRefinesIf.of_secs (mkSec (QI ic) (fun _ h => h.1) ei si)
    (mkSec (QR rc) (fun _ h => h.1) er sr)).toQ

/-- Lift a module-level `FuncsRel` of `FuncSimV` proofs that also depend on `AdceH.SymsDeclared`
    (such as `Licm`) to `ObjRefinesQ`, given a symbol list `syms` declared with `< 2 ^ 256` offsets
    by both sections. -/
theorem modRel_objRefinesQ_syms (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {structs : List (String × List Ty)} {globals : List HGlobal} {lim : Option Nat}
    {syms : List String} {fs₁ fs₂ : List HFunc}
    (hsi : syms.all (fun s => match si.lookup s with | some (off, _) => decide (off < 2 ^ 256) | none => false) = true)
    (hsr : syms.all (fun s => match sr.lookup s with | some (off, _) => decide (off < 2 ^ 256) | none => false) = true)
    (hrel : FuncsRel (fun f f' => ∀ (c : H.Ctx) (I : ExecutionEnv),
      c.structs = structs → c.globals = globals → AdceH.SymsDeclared c syms → CalldataFits I →
      FuncSimV c I f' f) fs₁ fs₂) :
    ObjRefinesQ rc ic
      (Object.ofModule ⟨structs, fs₁, lim, globals⟩ ei er si sr)
      (Object.ofModule ⟨structs, fs₂, lim, globals⟩ ei er si sr) := by
  have declOf : ∀ (ent : String) (sp : List (String × Nat × Nat)),
      syms.all (fun s => match sp.lookup s with | some (off, _) => decide (off < 2 ^ 256) | none => false) = true →
      AdceH.SymsDeclared (⟨⟨structs, fs₁, lim, globals⟩, ent, sp⟩ : HSection).ctx syms := by
    intro ent sp hall s hs
    have h1 := List.all_eq_true.mp hall s hs
    cases hl : sp.lookup s with
    | none => simp [hl] at h1
    | some p =>
      simp only [hl, decide_eq_true_eq] at h1
      exact ⟨p.1, p.2, hl, h1⟩
  have mkSec : ∀ (Q : ExecutionEnv → Prop), (∀ I, Q I → CalldataFits I) →
      ∀ (ent : String) (sp : List (String × Nat × Nat)),
      syms.all (fun s => match sp.lookup s with | some (off, _) => decide (off < 2 ^ 256) | none => false) = true →
      H.SecRefinesIf Q ⟨⟨structs, fs₁, lim, globals⟩, ent, sp⟩ ⟨⟨structs, fs₂, lim, globals⟩, ent, sp⟩ := by
    intro Q hQ ent sp hsp
    refine secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g f' hg => ?_
    obtain ⟨f, hf, hr⟩ := hrel.find? hg
    refine ⟨f, hf, fun I hQI => ?_⟩
    rcases hr with rfl | hsim
    · exact FuncSim.ofEqSub (FuncSim.refl (fundH _ I) f')
    · exact hsim _ I rfl rfl (declOf ent sp hsp) (hQ I hQI)
  exact (ObjRefinesIf.of_secs (mkSec (QI ic) (fun _ h => h.1) ei si hsi)
    (mkSec (QR rc) (fun _ h => h.1) er sr hsr)).toQ

/-! ## Whole-module pass bridges (`Select`/`Prune`, `Inline`, `SigOpt`) -/

/-- Lift a function inclusion proof `∀ f ∈ M₂.funcs, M₁.func? f.name = some f` (with equal `structs`
    and `globals`) to `ObjRefinesQ` across both `init` and `runtime` sections simultaneously. -/
theorem modSubFn_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {M₁ M₂ : HModule} (hstr : M₂.structs = M₁.structs) (hglob : M₂.globals = M₁.globals)
    (hf : ∀ f ∈ M₂.funcs, M₁.func? f.name = some f) :
    ObjRefinesQ rc ic (Object.ofModule M₁ ei er si sr) (Object.ofModule M₂ ei er si sr) :=
  (ObjRefines.of_secs
    (Select.secRefines_of_funcs (S := ⟨M₁, ei, si⟩) (S' := ⟨M₂, ei, si⟩) rfl rfl hstr hglob hf)
    (Select.secRefines_of_funcs (S := ⟨M₁, er, sr⟩) (S' := ⟨M₂, er, sr⟩) rfl rfl hstr hglob hf)).toQ

/-- Lift a single `Select.funcsSubB M₁ M₂ = true` check (with equal `structs` and `globals`) to
    `ObjRefinesQ` across both `init` and `runtime` sections simultaneously. -/
theorem modSub_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {M₁ M₂ : HModule} (hstr : M₂.structs = M₁.structs) (hglob : M₂.globals = M₁.globals)
    (hsub : Select.funcsSubB M₁ M₂ = true) :
    ObjRefinesQ rc ic (Object.ofModule M₁ ei er si sr) (Object.ofModule M₂ ei er si sr) := by
  have hf : ∀ f ∈ M₂.funcs, M₁.func? f.name = some f := by
    intro f hfm
    have h1 := List.all_eq_true.mp hsub f hfm
    rw [beq_iff_eq, HModule.funcN_eq] at h1
    exact h1
  exact modSubFn_objRefinesQ rc ic ei er si sr hstr hglob hf

/-- Lift a single `Inline.replay M₁ [] 0 sites = .ok M₂` proof (as produced by `InlineChain.lean`)
    directly to `ObjRefinesQ` across both `init` and `runtime` sections. -/
theorem modInline_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {M₁ M₂ : HModule} {sites : List OptFacts.InlineSite}
    (hrep : Inline.replay M₁ [] 0 sites = .ok M₂) :
    ObjRefinesQ rc ic (Object.ofModule M₁ ei er si sr) (Object.ofModule M₂ ei er si sr) := by
  have hI := (Inline.replay_sound (S := ⟨M₁, ei, si⟩) (fun _ hn => by simp at hn) hrep).1
  have hR := (Inline.replay_sound (S := ⟨M₁, er, sr⟩) (fun _ hn => by simp at hn) hrep).1
  exact (ObjRefines.of_secs hI hR).toQ

/-- Lift an `Inline.ReplaySteps M₁ [] M₂ ok` proof (with per-chunk `DomTree` witnesses) directly to `ObjRefinesQ`. -/
theorem modInlineSteps_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {M₁ M₂ : HModule} {ok : List String}
    (hrep : Inline.ReplaySteps M₁ [] M₂ ok) :
    ObjRefinesQ rc ic (Object.ofModule M₁ ei er si sr) (Object.ofModule M₂ ei er si sr) := by
  have hI := (Inline.replaySteps_sound hrep (S := ⟨M₁, ei, si⟩) rfl (fun _ hn => by simp at hn)).1
  have hR := (Inline.replaySteps_sound hrep (S := ⟨M₁, er, sr⟩) rfl (fun _ hn => by simp at hn)).1
  exact (ObjRefines.of_secs hI hR).toQ

/-- Lift an `Inline.ReplayMaskSteps M₁ ok₀ M₂ ok₁` proof (with positional `List Bool` `ok` mask and
    per-chunk `DomTree` witnesses) directly to `ObjRefinesQ`. -/
theorem modInlineMaskSteps_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {M₁ M₂ : HModule} {ok₀ ok₁ : List Bool}
    (hnd : (M₁.funcs.map (·.name)).Nodup)
    (hok₀ : ∀ i, ok₀.getD i false = false)
    (hrep : Inline.ReplayMaskSteps M₁ ok₀ M₂ ok₁) :
    ObjRefinesQ rc ic (Object.ofModule M₁ ei er si sr) (Object.ofModule M₂ ei er si sr) := by
  have hinv : Inline.OkMask M₁ ok₀ := ⟨hnd, fun i _ _ h => by rw [hok₀ i] at h; cases h⟩
  have hI := (Inline.replayMaskSteps_sound hrep (S := ⟨M₁, ei, si⟩) rfl hinv).1
  have hR := (Inline.replayMaskSteps_sound hrep (S := ⟨M₁, er, sr⟩) rfl hinv).1
  exact (ObjRefines.of_secs hI hR).toQ

/-- Lift `SigOpt.secCheckUpdate` (which does not inspect `symbols`) on `init` and `runtime`
    sections of `M₂` (with `M₁ = M₂.update pre`) to `ObjRefinesQ`. -/
theorem modSigOpt_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {M₂ : HModule} {pre : List HFunc}
    (hI : SigOpt.secCheckUpdate ⟨M₂, ei, []⟩ pre = true)
    (hR : SigOpt.secCheckUpdate ⟨M₂, er, []⟩ pre = true) :
    ObjRefinesQ rc ic
      (Object.ofModule (M₂.update pre) ei er si sr)
      (Object.ofModule M₂ ei er si sr) :=
  (ObjRefines.of_secs
    (SigOpt.secCheckUpdate_sound (S' := ⟨M₂, ei, si⟩) hI)
    (SigOpt.secCheckUpdate_sound (S' := ⟨M₂, er, sr⟩) hR)).toQ

/-- Lift a module-level `FuncsRel` of `Rel.injSub` proofs (e.g., `BrCanon`) to `ObjRefinesQ`. -/
theorem modRel_injSub_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {structs : List (String × List Ty)} {globals : List HGlobal} {lim : Option Nat}
    {fs₁ fs₂ : List HFunc}
    (hrel : FuncsRel (fun f f' => ∀ (c : H.Ctx) (I : ExecutionEnv),
      c.structs = structs → c.globals = globals → FuncSim (HLang c I) (Rel.injSub c I) f' f) fs₁ fs₂) :
    ObjRefinesQ rc ic
      (Object.ofModule ⟨structs, fs₁, lim, globals⟩ ei er si sr)
      (Object.ofModule ⟨structs, fs₂, lim, globals⟩ ei er si sr) := by
  have mkSec : ∀ (ent : String) (sp : List (String × Nat × Nat)),
      H.SecRefines ⟨⟨structs, fs₁, lim, globals⟩, ent, sp⟩ ⟨⟨structs, fs₂, lim, globals⟩, ent, sp⟩ := by
    intro ent sp
    refine secRefinesH_of_funcSim (R := fun I => Rel.injSub (⟨⟨structs, fs₁, lim, globals⟩, ent, sp⟩ : HSection).ctx I)
      (fun _ _ => Inj.empty) (fun _ w => StRel.init w)
      (fun I _ _ hh => Rel.injSub_halt _ I hh) rfl rfl rfl rfl fun g f' hg => ?_
    obtain ⟨f, hf, hr⟩ := hrel.find? hg
    refine ⟨f, hf, fun I => ?_⟩
    rcases hr with rfl | hsim
    · exact FuncSim.refl (fundInjSub _ I) f' _
    · exact hsim _ I rfl rfl _
  exact (ObjRefines.of_secs (mkSec ei si) (mkSec er sr)).toQ

/-- Lift a module-level `FuncsRel` of `Rel.injLeSub` proofs (e.g., `AdceNorm`) to `ObjRefinesQ`. -/
theorem modRel_injLeSub_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {structs : List (String × List Ty)} {globals : List HGlobal} {lim : Option Nat}
    {fs₁ fs₂ : List HFunc}
    (hrel : FuncsRel (fun f f' => ∀ (c : H.Ctx) (I : ExecutionEnv),
      c.structs = structs → c.globals = globals → FuncSim (HLang c I) (Rel.injLeSub c I) f' f) fs₁ fs₂) :
    ObjRefinesQ rc ic
      (Object.ofModule ⟨structs, fs₁, lim, globals⟩ ei er si sr)
      (Object.ofModule ⟨structs, fs₂, lim, globals⟩ ei er si sr) := by
  have mkSec : ∀ (ent : String) (sp : List (String × Nat × Nat)),
      H.SecRefines ⟨⟨structs, fs₁, lim, globals⟩, ent, sp⟩ ⟨⟨structs, fs₂, lim, globals⟩, ent, sp⟩ := by
    intro ent sp
    refine secRefinesH_of_funcSim (R := fun I => Rel.injLeSub (⟨⟨structs, fs₁, lim, globals⟩, ent, sp⟩ : HSection).ctx I)
      (fun _ _ => Inj.empty) (fun _ w => StRelH.init_le w)
      (fun I _ _ hh => Rel.injLeSub_halt _ I hh) rfl rfl rfl rfl fun g f' hg => ?_
    obtain ⟨f, hf, hr⟩ := hrel.find? hg
    refine ⟨f, hf, fun I => ?_⟩
    rcases hr with rfl | hsim
    · exact FuncSim.refl (fundInjLeSub _ I) f' _
    · exact hsim _ I rfl rfl _
  exact (ObjRefines.of_secs (mkSec ei si) (mkSec er sr)).toQ

/-- Lift a module-level `FuncsRel` of `Rel.injW` proofs (dead-store elimination hop) to `ObjRefinesQ`. -/
theorem modRel_injW_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {structs : List (String × List Ty)} {globals : List HGlobal} {lim : Option Nat}
    {fs₁ fs₂ : List HFunc}
    (hrel : FuncsRel (fun f f' => ∀ (c : H.Ctx) (I : ExecutionEnv),
      c.structs = structs → c.globals = globals → FuncSim (HLang c I) (Rel.injW c I) f' f) fs₁ fs₂) :
    ObjRefinesQ rc ic
      (Object.ofModule ⟨structs, fs₁, lim, globals⟩ ei er si sr)
      (Object.ofModule ⟨structs, fs₂, lim, globals⟩ ei er si sr) := by
  have mkSec : ∀ (ent : String) (sp : List (String × Nat × Nat)),
      H.SecRefines ⟨⟨structs, fs₁, lim, globals⟩, ent, sp⟩ ⟨⟨structs, fs₂, lim, globals⟩, ent, sp⟩ := by
    intro ent sp
    refine secRefinesH_of_funcSim (R := fun I => Rel.injW (⟨⟨structs, fs₁, lim, globals⟩, ent, sp⟩ : HSection).ctx I)
      (fun _ _ => InjW.empty) (fun _ w => StRelW.init w)
      (fun I _ _ hh => Rel.injW_halt _ I hh) rfl rfl rfl rfl fun g f' hg => ?_
    obtain ⟨f, hf, hr⟩ := hrel.find? hg
    refine ⟨f, hf, fun I => ?_⟩
    rcases hr with rfl | hsim
    · exact FuncSim.refl (fundInjW _ I) f' _
    · exact hsim _ I rfl rfl _
  exact (ObjRefines.of_secs (mkSec ei si) (mkSec er sr)).toQ

/-- Lift a module-level `FuncsRel` of `FuncSimVO` proofs to `ObjRefinesQ`. -/
theorem modRel_funcSimVO_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {structs : List (String × List Ty)} {globals : List HGlobal} {lim : Option Nat}
    {fs₁ fs₂ : List HFunc}
    (hrel : FuncsRel (fun f f' => ∀ (c : H.Ctx) (I : ExecutionEnv),
      c.structs = structs → c.globals = globals → FuncSimVO c I f' f) fs₁ fs₂) :
    ObjRefinesQ rc ic
      (Object.ofModule ⟨structs, fs₁, lim, globals⟩ ei er si sr)
      (Object.ofModule ⟨structs, fs₂, lim, globals⟩ ei er si sr) := by
  have mkSec : ∀ (Q : ExecutionEnv → Prop) (ent : String) (sp : List (String × Nat × Nat)),
      H.SecRefinesQ Q ⟨⟨structs, fs₁, lim, globals⟩, ent, sp⟩ ⟨⟨structs, fs₂, lim, globals⟩, ent, sp⟩ := by
    intro Q ent sp
    refine secRefinesQH_of_funcSimVO rfl rfl rfl rfl fun g f' hg => ?_
    obtain ⟨f, hf, hr⟩ := hrel.find? hg
    refine ⟨f, hf, fun I _ => ?_⟩
    rcases hr with rfl | hsim
    · exact (FuncSim.ofEqSub (FuncSim.refl (fundH _ I) f')).toVO
    · exact hsim _ I rfl rfl
  exact ObjRefinesQ.of_secs (mkSec (QI ic) ei si) (mkSec (QR rc) er sr)

private theorem FuncsRel.split3 {R₁ R₂ R₃ : HFunc → HFunc → Prop} {xs ys : List HFunc}
    (h : FuncsRel (fun f f' => ∃ g₁ g₂, g₁.name = f.name ∧ g₂.name = f.name ∧
      R₁ f g₁ ∧ R₂ g₁ g₂ ∧ R₃ g₂ f') xs ys) :
    ∃ as bs, FuncsRel R₁ xs as ∧ FuncsRel R₂ as bs ∧ FuncsRel R₃ bs ys := by
  induction h with
  | nil => exact ⟨[], [], .nil, .nil, .nil⟩
  | refl xs => exact ⟨xs, xs, .refl xs, .refl xs, .refl xs⟩
  | same _ ih =>
    obtain ⟨as, bs, h1, h2, h3⟩ := ih
    exact ⟨_ :: as, _ :: bs, .same h1, .same h2, .same h3⟩
  | step hn hr _ ih =>
    obtain ⟨g₁, g₂, hg1, hg2, r1, r2, r3⟩ := hr
    obtain ⟨as, bs, h1, h2, h3⟩ := ih
    exact ⟨g₁ :: as, g₂ :: bs, .step hg1 r1 h1, .step (hg2.trans hg1.symm) r2 h2,
      .step (hn.trans hg2.symm) r3 h3⟩
  | append _ _ ih₁ ih₂ =>
    obtain ⟨a1, b1, h11, h12, h13⟩ := ih₁
    obtain ⟨a2, b2, h21, h22, h23⟩ := ih₂
    exact ⟨a1 ++ a2, b1 ++ b2, .append h11 h21, .append h12 h22, .append h13 h23⟩

/-- Lift a module-level `FuncsRel` of 3-hop (`FuncSimVO` + `Rel.injW` + `Rel.injLeSub`, as in
    `ObjLs` and `LoadStore`) proofs to `ObjRefinesQ` without materializing intermediate modules. -/
theorem modRel_threeHop_objRefinesQ (rc ic : ByteArray) (ei er : String) (si sr : List (String × Nat × Nat))
    {structs : List (String × List Ty)} {globals : List HGlobal} {lim : Option Nat}
    {fs₁ fs₂ : List HFunc}
    (hrel : FuncsRel (fun f f' => ∃ g₁ g₂, g₁.name = f.name ∧ g₂.name = f.name ∧
      (∀ (c : H.Ctx) (I : ExecutionEnv), c.structs = structs → c.globals = globals → FuncSimVO c I g₁ f) ∧
      (∀ (c : H.Ctx) (I : ExecutionEnv), c.structs = structs → c.globals = globals → FuncSim (HLang c I) (Rel.injW c I) g₂ g₁) ∧
      (∀ (c : H.Ctx) (I : ExecutionEnv), c.structs = structs → c.globals = globals → FuncSim (HLang c I) (Rel.injLeSub c I) f' g₂)) fs₁ fs₂) :
    ObjRefinesQ rc ic
      (Object.ofModule ⟨structs, fs₁, lim, globals⟩ ei er si sr)
      (Object.ofModule ⟨structs, fs₂, lim, globals⟩ ei er si sr) := by
  obtain ⟨as, bs, h1, h2, h3⟩ := FuncsRel.split3 hrel
  exact (modRel_funcSimVO_objRefinesQ rc ic ei er si sr h1).trans
    ((modRel_injW_objRefinesQ rc ic ei er si sr h2).trans
      (modRel_injLeSub_objRefinesQ rc ic ei er si sr h3))

/-! ## Section-independent wrappers for `CleanupX` and `BrCanonX` -/

/-- Minimal dummy `HSection` carrying only `structs` and `globals` (for `CleanupX`/`BrCanonX`
    leaf checks without importing the whole module's function list). -/
def declsSec (structs : List (String × List Ty)) (globals : List HGlobal) : HSection :=
  ⟨⟨structs, [], none, globals⟩, "", []⟩

/-- Lift `CleanupX.checkFunc (declsSec structs globals) f f' = true` to `FuncSimV` for any
    section `S` sharing `structs` and `globals`. -/
theorem cleanupX_funcSimV {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' : HFunc} (h : CleanupX.checkFunc (declsSec structs globals) f f' = true)
    (S : HSection) (I : ExecutionEnv) (hs : S.module.structs = structs) (hg : S.module.globals = globals) :
    FuncSimV S.ctx I f' f := by
  have hS : CleanupX.checkFunc S f f' = true :=
    (CleanupX.checkFunc_congr hs hg f f').trans h
  exact FuncSim.ofEqSub (CleanupX.checkFunc_sound hS I)

/-- Lift `BrCanonX.checkFunc (declsSec structs globals) f f' = true` to `FuncSimV` for any
    section `S` sharing `structs` and `globals`. -/
theorem brCanonX_funcSimV {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' : HFunc} (h : BrCanonX.checkFunc (declsSec structs globals) f f' = true)
    (S : HSection) (I : ExecutionEnv) (hs : S.module.structs = structs) (hg : S.module.globals = globals) :
    FuncSimV S.ctx I f' f := by
  have hS : BrCanonX.checkFunc S f f' = true := by
    unfold BrCanonX.checkFunc at h ⊢
    rw [hs, hg]
    exact h
  exact BrCanonX.checkFunc_sound hS I

end Fe.Sonatina.Stage3.Place.ModStep
