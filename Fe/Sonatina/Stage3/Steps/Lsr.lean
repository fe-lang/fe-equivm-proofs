import Fe.Sonatina.Stage3.Steps.LsrAlias
import Fe.Sonatina.Stage3.Steps.LsrPlan
import Fe.Sonatina.Stage3.Steps.OptFacts
import Fe.Sonatina.Cfg.AddArith
import Fe.Sonatina.Cfg.Scope

/-!
# The `loop_strength_reduce` checker (`s3/loops`)

`loop_strength_reduce` replaces the address `base + c + coeff * iv` that a loop computes each iteration (a `gep` of `base` by the
induction variable) by a phi `p` of the loop's header that starts at the address of the first iteration, computed in the preheader,
and adds the stride in the latch.  The accesses read `p` (or an offset add of it).  Nothing else changes: the old address stays.

`Lsr.checkFunc structs fams f f'` checks a pair of a function before and after the pass, given the families `fams` the compiler
recorded (`OptFacts.Strength`, read by `famOf`; they are claims, and each is checked) in two hops (`checkFunc_sound`):

1. `f₁ = LsrPlan.mid f f'`, `f` with the output's new phis and statements added, refines `f`: the additions are fresh, and `ptr_to_int`,
   `add`, `sub`, `mul` never fail (`AddFreshWith`);
2. `f'` is `f₁` with the uses of each old address replaced by its family's phi or offset add (`LsrAlias`, an `AliasGen` client).

The conditions on a family (`LsrAlias.famOk`), on each replacement (`LsrAlias.entryOk`) and on the scope of the replaced uses
(`LsrAlias.coveredB`) are Bool checks; the invariant they give is `LsrAlias.LoopInv`.  No hypothesis on the loop, the calldata or the
code: `checkUpdate_sound` is unconditional.

A loop with no preheader in the input, which the pass creates, is `LsrP`'s: the preheader split first, then this check on the result (the
induction variable's init is then the preheader's phi, an operand `Fam.init`).
-/

namespace Fe.Sonatina.Stage3.Place.Lsr

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Cfg.IntVars (IntVars opOk arithOk intVarsOk)
open Fe.Sonatina.Stage3.Place.LsrSpec (defInst)
open Fe.Sonatina.Stage3.Place.LsrAlias
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)

/-! ## The families -/

/-- The family the compiler recorded for one address recurrence, read off the function `f₁` (the input with the additions): the
    block, the immediates and the statements are those `f₁` has, and `famOk` checks every field. -/
def famOf (f₁ : HFunc) (s : OptFacts.Strength) : Option Fam := do
  let base ← match s.base with
    | some (.val b) => some b
    | _ => none
  let bh ← f₁.block? s.header
  let φi ← bh.phis.find? (·.dst == s.iv)
  let init ← (φi.incoming.find? (·.2 == s.preheader)).map (·.1)
  let ivN ← match φi.incoming.find? (·.2 == s.latch) with
    | some (.var x, _) => some x
    | _ => none
  let step ← match defInst f₁ ivN with
    | some (.base (.bin .add (.var _) (.imm 256 k))) => some k
    | _ => none
  let sb ← match defInst f₁ s.stepValue with
    | some (.base (.bin .add (.var _) (.imm 256 k))) => some k
    | _ => none
  some { hdr := s.header, pre := s.preheader, latch := s.latch, iv := s.iv, ivN, step, init, base, p := s.phi,
         initAddr := s.initAddr, stepValue := s.stepValue, stepBytes := sb,
         coeff := (s.coeffBytes % (2 ^ 256 : Int)).toNat, c := (s.constBytes % (2 ^ 256 : Int)).toNat }

/-- The families of a function step: the recorded recurrences (those that `famOf` reads). -/
def famsOf (f₁ : HFunc) (F : List OptFacts.Strength) : List Fam := F.filterMap (famOf f₁)

/-! ## The integer variables -/

/-- One round of growth of the integer variables: `X` and the results of the phis and the arithmetic statements whose operands are
    integers (variables of `X` or `i256` immediates). -/
def growX (f : HFunc) (X : List Nat) : List Nat :=
  X ++ f.blocks.flatMap fun b =>
    (b.phis.filterMap fun φ => if !X.contains φ.dst && IntVars.phiOk X φ then some φ.dst else none) ++
    b.body.filterMap fun s => match s.dsts with
      | [(x, _)] => if !X.contains x && arithOk X s then some x else none
      | _ => none

/-- The integer variables the checker uses: the induction variables of the families and their steps, and what grows from them. -/
def xOf (f : HFunc) (fams : List Fam) : List Nat :=
  (List.range 6).foldl (fun X _ => growX f X) (fams.flatMap fun F => [F.iv, F.ivN])

/-! ## The check -/

/-- The check of a pair: `f₁`, the input with the output's additions, is a fresh arithmetic addition to `f`, is in strict SSA form, its
    integer variables are integers, each family and each replacement is as `LsrAlias` reads it, the replaced uses are covered, and the output is
    `f₁` with the replacements. -/
def checkFunc (structs : List (String × List Ty)) (fams : List Fam) (f f' : HFunc) : Bool :=
  let f₁ := LsrPlan.mid f f'
  let L := LsrPlan.aliasesOf f₁ f'
  let X := xOf f₁ fams
  let S := DomScope.of f₁
  AddFresh.addOkWithB AddFresh.arithInst f f₁ && hPreWith S.skel S.dom && intVarsOk f₁ X &&
    fams.all (famOk structs f₁ X S.defs S.dom) &&
    L.all (fun q => entryOk structs f₁ X S.defs S.dom fams q.1 q.2) && coveredB f₁ S.defs S.dom L &&
    decide (mapFunc L f₁ = f')

/-- A pair `checkFunc` accepts is a refinement. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {fams : List Fam} {f f' : HFunc}
    (h : checkFunc structs fams f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  unfold checkFunc at h
  simp only [DomScope.hPreWith_of, DomScope.defs_of, DomScope.dom_of, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hadd, hP⟩, hX⟩, hfam⟩, hent⟩, hcov⟩, heq⟩ := h
  subst hc
  have hW : Wf c (LsrPlan.mid f f') (xOf (LsrPlan.mid f f') fams) fams (LsrPlan.aliasesOf (LsrPlan.mid f f') f') :=
    ⟨hP, hX, fun F hF => famWf_of_ok hP (hfam F hF), fun q hq => entryWf_of_ok hP (hent q hq), coveredB_sound hP hcov⟩
  rw [← heq]
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (lsr_sim hW) (AddFresh.addFresh_sim (AddFresh.addOkWithB_sound (fun _ hs => AddFresh.pure_of_arithInst hs) hadd))

/-! ## As a step -/

/-- The recorded recurrences of a function, as the families `famOf` reads. -/
def famsFor (F : List OptFacts.FuncFacts) (f f' : HFunc) : List Fam :=
  famsOf (LsrPlan.mid f f') (((OptFacts.FuncFacts.find? F f.name).map (·.strength)).getD [])

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts, with the recurrences the
    compiler recorded for it in `F`. -/
def secCheckUpdate (S' : HSection) (F : List OptFacts.FuncFacts) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs (famsFor F f f') f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (h' : H.Object) (F : OptFacts.SubFacts) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init F.init init && secCheckUpdate h'.runtime F.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {F : List OptFacts.FuncFacts} {pre : List HFunc}
    (h : secCheckUpdate S' F pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eqSub (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl)
    (fun I out out₀ hh => by
      have : out = out₀ := hh
      subst this
      exact H.OutRefines.refl _) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundH (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundH (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them.  Unconditional: no fact about the calldata or the code, and the facts `F` are claims the check proves. -/
theorem checkUpdate_sound {h' : H.Object} {F : OptFacts.SubFacts} {init runtime : List HFunc}
    (he : checkUpdate h' F init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused

For the tests and the corpus counts; nothing is proved about it (the tests check that it agrees with the check). -/

/-- Why `checkFunc structs fams f f'` refuses the pair, as a short reason. -/
def whyFunc (structs : List (String × List Ty)) (fams : List Fam) (f f' : HFunc) : Option String :=
  let f₁ := LsrPlan.mid f f'
  let L := LsrPlan.aliasesOf f₁ f'
  let X := xOf f₁ fams
  let S := DomScope.of f₁
  if !AddFresh.addOkWithB AddFresh.arithInst f f₁ then
    some "the output is not the input with fresh phis and arithmetic statements added (a created preheader, or another change)"
  else if !hPreWith S.skel S.dom then some "the input with the additions is not in strict SSA form"
  else if !intVarsOk f₁ X then some "the induction variables are not integers"
  else if !fams.all (famOk structs f₁ X S.defs S.dom) then
    some "a recorded recurrence is not a phi at a loop header over an induction variable, a preheader value and a step in the latch"
  else if !L.all (fun q => entryOk structs f₁ X S.defs S.dom fams q.1 q.2) then
    some "an address replaced is not read from the base and the induction variable to the recurrence's address"
  else if !coveredB f₁ S.defs S.dom L then some "the new address is not in scope where the old one is read"
  else if !decide (mapFunc L f₁ = f') then some "an old address is replaced by two different new ones"
  else none

/-- Why `secCheckUpdate S' F pre` fails: the first function of `pre` that `S'` lacks, or whose pair `whyFunc` refuses. -/
def whySec (S' : HSection) (F : List OptFacts.FuncFacts) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else (whyFunc S'.module.structs (famsFor F f f') f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate h' F init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (F : OptFacts.SubFacts) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init F.init init).map fun d => ("init", d)) <|> ((whySec h'.runtime F.runtime runtime).map fun d => ("runtime", d))

end Fe.Sonatina.Stage3.Place.Lsr
