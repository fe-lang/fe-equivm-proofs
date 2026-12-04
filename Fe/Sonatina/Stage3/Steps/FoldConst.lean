import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Steps.UpdateF
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Compose

/-!
# Constant flags: `FoldConst` (`s3/s7c`)

`evm_legalize` folds the overflow flag of a product `umulo x 2^k` whose operand `x` is known to be small
to the immediate `0.i1`: the flag has no variable in the output.  The checker of `EvmLeg` reads that
output through an inferred function `f₁` that names the flag, `z.i1 = ne 0.i256 0.i256` after the `shl`
of the window, and uses `z` where the output has `0.i1`.  This hop is the step from `f₁` to the output:

* `mapFunc f₁` (**hop A**, `constProp_funcSim`): in each block, after a statement `z = ne 0 0`, a use of
  `z` is the immediate `0.i1`.  It needs nothing of `f₁`: the substitution is kept for as long as the
  block has not redefined `z` (`stepZ`), so every substituted use reads `0` in the input, whatever
  the rest of the function is.  The environments and states are equal: a refinement at `Rel.eqSub`
  with the same environment on both sides.
* the removal of the dead `z = ne 0 0` (**hop B**) is `AdceH.checkFunc` (`Rel.eqSub`): nothing reads `z`
  after hop A, and the checker verifies it.

`checkFunc f₁ f₂` is `AdceH.checkFunc structs (mapFunc f₁) f₂`: the output `f₂` is `f₁` with the
constant flags substituted and the dead statements removed.
-/

namespace Fe.Sonatina.Stage3.Place.FoldConst

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.S11a (HInst.mapOps_eq_call)

/-! ## The substitution -/

/-- The statement `z.i1 = ne 0.i256 0.i256`: the constant `0.i1`. -/
def zStmt (z : Nat) : HStmt :=
  ⟨[(z, .int 1)], .base (.cmp .ne (.imm 256 0) (.imm 256 0))⟩

/-- The variable a statement of the form `zStmt z` defines. -/
def isZ (s : HStmt) : Option Nat :=
  match s.dsts with
  | [(z, .int 1)] => if s.inst = (zStmt z).inst then some z else none
  | _ => none

theorem isZ_zStmt (z : Nat) : isZ (zStmt z) = some z := by
  simp [isZ, zStmt]

theorem isZ_spec {s : HStmt} {z : Nat} (h : isZ s = some z) : s = zStmt z := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨z₀, τ⟩, _ | ⟨_, _⟩⟩
  · simp [isZ] at h
  · rcases τ with n | _ | _ | _ | _ <;> simp only [isZ] at h <;> try (simp at h; done)
    by_cases hn : n = 1
    · subst hn
      simp only [zStmt, ↓reduceIte] at h
      by_cases hi : i = (HInst.base (Inst.cmp CmpOp.ne (Operand.imm 256 0) (Operand.imm 256 0)))
      · simp only [hi, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [zStmt, hi]
      · simp [hi] at h
    · simp [hn] at h
  · simp [isZ] at h

/-- The operand with the flags `Z` replaced by `0.i1`. -/
def substZ (Z : List Nat) : Operand → Operand
  | .var x => if x ∈ Z then .imm 1 0 else .var x
  | o => o

/-- The flags known to be `0.i1` after the statement: those before it that it does not redefine, and its
    own if it is a `zStmt`. -/
def stepZ (Z : List Nat) (s : HStmt) : List Nat :=
  let Z' := Z.filter fun z => !(s.dsts.any (·.1 == z))
  match isZ s with
  | some z => z :: Z'
  | none => Z'

/-- The statements with the flags known at each substituted. -/
def mapBody : List Nat → List HStmt → List HStmt
  | _, [] => []
  | Z, s :: rest => s.mapOps (substZ Z) :: mapBody (stepZ Z s) rest

/-- The flags known at the end of the statements. -/
def endZ (Z : List Nat) (ss : List HStmt) : List Nat := ss.foldl stepZ Z

def mapBlock (b : HBlock) : HBlock :=
  { b with body := mapBody [] b.body, term := b.term.mapOps (substZ (endZ [] b.body)) }

/-- `f` with the constant flags of each block substituted (hop A). -/
def mapFunc (f : HFunc) : HFunc := { f with blocks := f.blocks.map mapBlock }

/-! ## A block's statements -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

/-- The flags `Z` are bound to `0.i1`. -/
def ZInv (Z : List Nat) (e : HEnv) : Prop := ∀ z ∈ Z, e[z]? = some (.int 1 0)

theorem substZ_eval {Z : List Nat} {e : HEnv} (h : ZInv Z e) (o : Operand) :
    H.evalOp e (substZ Z o) = H.evalOp e o := by
  cases o with
  | var x =>
    by_cases hx : x ∈ Z
    · simp only [substZ, hx, ↓reduceIte]
      simp [H.evalOp, h x hx]
    · simp [substZ, hx]
  | imm n c₀ => rfl

theorem stepZ_inv {Z : List Nat} {s : HStmt} {e e₁ : HEnv} {vs : List H.Val} {st st₁ : H.State}
    (h : ZInv Z e) (hs : HStep c I e st s (.ok vs st₁))
    (hb : H.bindVals c.structs e s.dsts vs = some e₁) : ZInv (stepZ Z s) e₁ := by
  have hold : ∀ z ∈ Z.filter (fun z => !(s.dsts.any (·.1 == z))), e₁[z]? = some (.int 1 0) := by
    intro z hz
    simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hz
    rw [(DefinedH.bindVals_get hb).1 z (fun hm => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
      exact hz.2 d hd rfl)]
    exact h z hz.1
  intro z hz
  unfold stepZ at hz
  cases hi : isZ s with
  | none => rw [hi] at hz; exact hold z hz
  | some z₀ =>
    rw [hi] at hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · have hs₀ := isZ_spec hi
      subst hs₀
      have hv : vs = [.int 1 0] := by
        cases hs with
        | ok hi' =>
          simp [zStmt, H.stepInst, H.evalOp, H.Val.isScalar, CmpOp.eval] at hi'
          exact hi'.1.symm
        | alloca hs' _ _ _ => simp [zStmt] at hs'
        | objAlloc hs' _ _ _ => simp [zStmt] at hs'
        | malloc hs' _ _ _ _ _ => simp [zStmt] at hs'
      subst hv
      rw [AdceH.bindVals_iff] at hb
      obtain ⟨-, -, rfl⟩ := hb
      simp [zStmt, List.zip, List.foldl, Cfg.insert_get]
    · exact hold z hz'

/-- A block's statements with the known flags substituted run as the original: from every environment
    that has the flags known, and ending with them still known. -/
theorem mapBody_sim {C : CallRel (HLang c I)} :
    ∀ (ss : List HStmt) (Z : List Nat) (e : HEnv) (st : H.State) (o : BOut H.Val H.State H.Outcome),
      ZInv Z e → ExecBodyO (HLang c I) C e (mapBody Z ss) st o →
      ExecBodyO (HLang c I) C e ss st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ → ZInv (endZ Z ss) e₂
  | [], Z, e, st, o, hz, h => by
    simp only [mapBody] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h' => by
      obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'
      exact hz⟩
  | s :: rest, Z, e, st, o, hz, h => by
    simp only [mapBody] at h
    have hag : ∀ o ∈ s.inst.ops, H.evalOp e (substZ Z o) = H.evalOp e o :=
      fun o _ => substZ_eval hz o
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hb, hr⟩ | ⟨x, hs, rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hb, hr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
    · have hs' : HStep c I e st s (.ok vs st₁) := hstep_mapOps hag hs
      obtain ⟨hr', hend⟩ := mapBody_sim rest (stepZ Z s) e₁ st₁ o (stepZ_inv hz hs' hb) hr
      exact ⟨.step hs' hb hr', hend⟩
    · exact ⟨.halt (hstep_mapOps hag hs), fun _ _ h' => by cases h'⟩
    · obtain ⟨as₀, hsi, rfl⟩ := HInst.mapOps_eq_call (g := substZ Z) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (substZ Z) as₀ (fun o _ => substZ_eval hz o)]
        exact ha
      have hbz : ZInv (stepZ Z s) e₁ := by
        have hnc : ∀ z ∈ Z, e₁[z]? = some (.int 1 0) ∨ z ∈ s.dsts.map (·.1) := by
          intro z hzZ
          by_cases hm : z ∈ s.dsts.map (·.1)
          · exact .inr hm
          · exact .inl (by rw [(DefinedH.bindVals_get hb).1 z hm]; exact hz z hzZ)
        have hnz : isZ s = none := by
          cases hq : isZ s with
          | none => rfl
          | some z₀ => have := isZ_spec hq; subst this; simp [zStmt] at hsi
        intro z hzz
        unfold stepZ at hzz
        rw [hnz] at hzz
        simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hzz
        rcases hnc z hzz.1 with h1 | h1
        · exact h1
        · obtain ⟨d, hd, hdz⟩ := List.mem_map.mp h1
          exact absurd hdz (hzz.2 d hd)
      obtain ⟨hr', hend⟩ := mapBody_sim rest (stepZ Z s) e₁ st₁ o hbz hr
      exact ⟨.call (hSyn_call.mpr hsi) ha' hc hb hr', hend⟩
    · obtain ⟨as₀, hsi, rfl⟩ := HInst.mapOps_eq_call (g := substZ Z) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (substZ Z) as₀ (fun o _ => substZ_eval hz o)]
        exact ha
      exact ⟨.callHalt (hSyn_call.mpr hsi) ha' hc, fun _ _ h' => by cases h'⟩

/-! ## The function -/

theorem block_mapFunc {f : HFunc} {id : Nat} {b' : HBlock} (h : hSyn.block? (mapFunc f) id = some b') :
    ∃ b, hSyn.block? f id = some b ∧ b' = mapBlock b := by
  simp only [Syn.block?, hSyn, mapFunc] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none => simp [Function.comp_def, mapBlock, hf] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [Function.comp_def, mapBlock, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

/-- One block of `mapFunc f` is one of `f`, from the same state. -/
theorem oneBlock_map {C : CallRel (HLang c I)} {f : HFunc} {s : (HLang c I).BState}
    {n : Next (HLang c I)} (h : OneBlock (HLang c I) C (mapFunc f) s n) : OneBlock (HLang c I) C f s n := by
  have hz0 : ZInv [] (∅ : HEnv) := fun z hz => by simp at hz
  have hz : ∀ (e : HEnv), ZInv [] e := fun e z hz => by simp at hz
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hbb, rfl⟩ := block_mapFunc hb
    obtain ⟨hbody', hend⟩ := mapBody_sim b.body [] _ _ _ (hz _) hbody
    have hzf := hend _ _ rfl
    refine .goto hbb he hbody' ?_
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (substZ (endZ [] b.body)))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (fun o _ => substZ_eval hzf o)] at ht'
    exact ht'
  | ret hb he hbody ht =>
    obtain ⟨b, hbb, rfl⟩ := block_mapFunc hb
    obtain ⟨hbody', hend⟩ := mapBody_sim b.body [] _ _ _ (hz _) hbody
    have hzf := hend _ _ rfl
    refine .ret hbb he hbody' ?_
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (substZ (endZ [] b.body)))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (fun o _ => substZ_eval hzf o)] at ht'
    exact ht'
  | halt hb he hbody ht =>
    obtain ⟨b, hbb, rfl⟩ := block_mapFunc hb
    obtain ⟨hbody', hend⟩ := mapBody_sim b.body [] _ _ _ (hz _) hbody
    have hzf := hend _ _ rfl
    refine .halt hbb he hbody' ?_
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (substZ (endZ [] b.body)))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (fun o _ => substZ_eval hzf o)] at ht'
    exact ht'
  | bodyHalt hb he hbody =>
    obtain ⟨b, hbb, rfl⟩ := block_mapFunc hb
    exact .bodyHalt hbb he (mapBody_sim b.body [] _ _ _ (hz _) hbody).1

theorem execBlocks_map {C : CallRel (HLang c I)} {f : HFunc} {s : (HLang c I).BState}
    {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C (mapFunc f) s o) :
    ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih => exact .next (oneBlock_map h₁) ih
  | done h₁ => exact .done (oneBlock_map h₁)

/-- The constant flags substituted: the same behaviour, for any calls. -/
theorem constProp_funcSim (c : H.Ctx) (I : ExecutionEnv) (f : HFunc) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc f) f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (mapFunc f) C C' hC ρ args' args st' st
    o' ha hs h
  have he' : (f.blocks.map mapBlock).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = mapBlock b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  exact ⟨og, ⟨b, env, hb, hp, execBlocks_map hr⟩, hog⟩

end sim

/-! ## The check -/

/-- `f₂` is `f₁` with the constant flags substituted and the dead statements removed. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  AdceH.checkFunc structs globals (mapFunc f₁) f₂

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f₂ : HFunc}
    (h : checkFunc structs globals f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ :=
  FuncSim.trans_eqWith (AdceH.checkFunc_sound h c I hc hg) (constProp_funcSim c I f₁)

/-- Why a function of the output section is not the input's with its flags folded: each is the input's
    function of its name, or the substitution and the removal of the dead statements (`checkFunc`). -/
def secWhy (S₁ S₂ : HSection) : Option (String × String) :=
  S₂.module.funcs.findSome? fun f₂ =>
    match S₁.module.funcN f₂.name with
    | none => some (f₂.name, "a function the input does not have")
    | some f₁ =>
      if decide (f₁ = f₂) || checkFunc S₂.module.structs S₂.module.globals f₁ f₂ then none
      else some (f₂.name, (AdceH.whyFunc S₂.module.structs S₂.module.globals (mapFunc f₁) f₂).getD "the flags differ")

theorem secWhy_sound {S₁ S₂ : HSection} (h : secWhy S₁ S₂ = none) (hent : S₂.entry = S₁.entry)
    (hsym : S₂.symbols = S₁.symbols) (hstr : S₂.module.structs = S₁.module.structs)
    (hglob : S₂.module.globals = S₁.module.globals) : H.SecRefines S₁ S₂ := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eqSub (HLang S₁.ctx I)) (fun _ _ => ())
    (fun _ _ => rfl) (fun _ out out₀ hh => ?_) hent hsym hstr hglob fun g f₂ hg => ?_
  · obtain rfl : out = out₀ := hh
    exact OutRefines.refl out
  have hmem := List.mem_of_find?_eq_some hg
  have hname : f₂.name = g := by simpa using List.find?_some hg
  have := List.findSome?_eq_none_iff.mp h f₂ hmem
  simp only [HModule.funcN_eq] at this
  rcases hf : S₁.module.func? f₂.name with _ | f₁
  · simp [hf] at this
  · rw [hf] at this
    refine ⟨f₁, hname ▸ hf, fun I => ?_⟩
    have hc : (decide (f₁ = f₂) || checkFunc S₂.module.structs S₂.module.globals f₁ f₂) = true := by
      by_contra hn
      simp [hn] at this
    rcases Bool.or_eq_true_iff.1 hc with hd | hd
    · obtain rfl := of_decide_eq_true hd
      exact FuncSim.refl (fundH _ I) f₁ _
    · exact checkFunc_sound hd S₁.ctx I (by simp [H.HSection.ctx, ← hstr]) (by simp [H.HSection.ctx, hglob]) _

end Fe.Sonatina.Stage3.Place.FoldConst
