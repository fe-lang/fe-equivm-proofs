import Fe.Sonatina.Cfg.RangeDecide
import Fe.Sonatina.Stage3.Steps.BranchPrune
import Fe.Sonatina.Stage3.Steps.KbAlias

/-!
# Ranges decide a branch (`s3/prune`, `range_branch_simplify`)

The range client of the branch pruning: a comparison `v = lt a b`, `v = is_zero a`, ... whose operands the claims of the range library
(`Cfg/RangeHint.lean`: an interval for some values at each point, derived from the statements, the comparisons of a branch and the phis
by `deriveHint`, checked by `hintOk`, none of it trusted) bound so that the comparison has one value, is that value.  The aliases are
`c ↦ imm 1 k` for the conditions `BranchPrune.decideOf` reads off the pair, each located at the statement that defines `c`
(`WfR`: the claims before that statement decide the comparison it makes, `decidedBy` of `Cfg/RangeDecide.lean`, which `KbAlias` uses for
the comparisons `known_bits_simplify` removes), and the client is `KbAlias.claimsClient`: the claims
along the run.  The hops after the aliases are those of `sccp_prune` (`BranchPrune.tailOk`).  The soundness is under `CalldataFits`
(the size of the calldata is below `2 ^ 64`, one of the claims' rules), so the step is checked as `KbAlias.checkUpdate` is
(`checkUpdate_soundIf`).
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedDef AliasPoint same_stmt mem_of_idx completes_of_idx)
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem)
open Fe.Sonatina.Stage3.Place.KbAlias (ClaimsHid claimsClient)

/-! ## The entries -/

/-- An entry `v ↦ t` of `L`: the statement of `f` that defines `v` makes a comparison that the claims before it decide, and `t` is
    its value. -/
def WfR (f : HFunc) (R : Hint) (L : List (Nat × Operand)) : Prop :=
  ∀ v t, L.lookup v = some t → ∃ b k blk s bb, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    decidedBy (factsTake R blk k) s v = some bb ∧ t = .imm 1 (if bb then 1 else 0)

/-- `WfR` as a check. -/
def wfRB (f : HFunc) (R : Hint) (L : List (Nat × Operand)) : Bool :=
  L.all fun p => f.blocks.any fun b => b.body.zipIdx.any fun q => match decidedBy (factsTake R b q.2) q.1 p.1 with
    | some bb => p.2 == .imm 1 (if bb then 1 else 0)
    | none => false

theorem wfR_of_wfRB {f : HFunc} {R : Hint} (hP : hPre f = true) {L : List (Nat × Operand)} (h : wfRB f R L = true) :
    WfR f R L := by
  intro v t hl
  have hm : (v, t) ∈ L := Steps.mem_of_lookup hl
  have := List.all_eq_true.mp h (v, t) hm
  obtain ⟨b, hbm, he⟩ := List.any_eq_true.mp this
  obtain ⟨⟨s, k⟩, hsk, he⟩ := List.any_eq_true.mp he
  have hs : b.body[k]? = some s := List.mem_zipIdx_iff_getElem?.mp hsk
  cases hd : decidedBy (factsTake R b k) s v with
  | none => simp [hd] at he
  | some bb =>
    simp only [hd, beq_iff_eq] at he
    exact ⟨b.id, k, b, s, bb, hblock?_of_mem hP hbm, hs, hd, he⟩

/-- What `AliasGen` needs of an entry: `v` is the result of its statement. -/
theorem WfR.locatedDef {f : HFunc} {R : Hint} {L : List (Nat × Operand)} (hW : WfR f R L) : LocatedDef f L := fun v t hl => by
  obtain ⟨b, k, blk, s, bb, hb, hs, hd, rfl⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := decidedBy_dsts hd
  exact ⟨b, k, blk, s, hb, hs, by simp [hty], fun x hx => by cases hx⟩

/-! ## The run -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {R : Hint} {L : List (Nat × Operand)}

/-- A statement that is a call defines no value that has an alias: an entry's statement is a comparison. -/
theorem not_call (hP : hPre f = true) (hW : WfR f R L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {v : Nat} {t : Operand} (hl : L.lookup v = some t)
    (hvm : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨ba, ka, bk, sv, bb, hbl, hsv, hd, -⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := decidedBy_dsts hd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs hvm
  exact decidedBy_ne_call hd hsi

/-- The entries are completed by the statements that define them: they give the value the claims say. -/
def rangeHid (hP : hPre f = true) (hW : WfR f R L) (hcf : CalldataFits I) : ClaimsHid f R L c I where
  step hb hr hs _ hF _ hst hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v t hl j hj => by
      obtain ⟨ba, ka, bk, sv, bb, hbl, hsv, hd, rfl⟩ := hW v t hl
      obtain ⟨ty, hty⟩ := decidedBy_dsts hd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
      obtain ⟨-, -, rfl⟩ := decidedBy_sound hcf hF hd hst hbv
      obtain rfl : j = 0 := by
        rw [hty] at hj
        cases j with
        | zero => rfl
        | succ j => simp at hj
      exact ⟨.int 1 (if bb then 1 else 0), rfl, rfl⟩
  call hb hr hs _ hsi hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun _ _ hl _ hj => (not_call hP hW hb hs hsi hl (mem_of_idx hj)).elim

/-- The aliases substituted: the same behaviour, for any calls, where the calldata fits. -/
theorem rangeSim (hP : hPre f = true) (hW : WfR f R L) (hok : hintOk f R = true) (c : H.Ctx) (I : ExecutionEnv)
    (hcf : CalldataFits I) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  AliasGen.aliasSim_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (claimsClient hP (rangeHid hP hW hcf) hok hcf)

end sim

/-! ## The check -/

/-- The compiler's claims as the seed of the check's own: at each block the record names, its claims first, then the derived ones
    (`candidate f []`), so that a recorded claim that is not inductive (or that rests on a bound the proofs lack, as the size of the
    calldata below `2 ^ 62`) is dropped by `deriveHint` and leaves the derived claim for the value, instead of hiding it: a list of
    claims is read at its first entry for a value, and the recorded claim of every value the record names is the first. -/
def seedHint (f : HFunc) (record : Hint) : Hint :=
  record.map fun (b, rf) => (b, rf ++ (candidate f []).get b)

/-- The check of a pair decided by ranges (`range_branch_simplify`): `record` is the compiler's claims for `f`, which the check does
    not trust. -/
def checkFuncR (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f f' : HFunc) : Bool :=
  let R := deriveHint f (seedHint f record)
  hPre f && hintOk f R &&
    match decideOf f f' with
    | none => false
    | some L => wfRB f R L && tailOk structs globals (mapFunc L f) f'

/-- An accepted pair is a refinement, where the calldata fits. -/
theorem checkFuncR_sound {structs : List (String × List Ty)} {globals : List HGlobal} {record : Hint} {f f' : HFunc}
    (h : checkFuncR structs globals record f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  unfold checkFuncR at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hP, hok⟩, h⟩ := h
  rcases hd : decideOf f f' with _ | L
  · rw [hd] at h; cases h
  rw [hd] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, ht⟩ := h
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (tail_sound ht c I hc hg) (rangeSim hP (wfR_of_wfRB hP hw) hok c I hcf)

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFuncR` accepts.  `recs` has the
    compiler's claims of the functions it names. -/
def secCheckUpdateR (S' : HSection) (recs : List (String × Hint)) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) ||
        checkFuncR S'.module.structs S'.module.globals ((recs.lookup f.name).getD []) f f'

def checkUpdateR (h' : H.Object) (recsI recsR : List (String × Hint)) (init runtime : List HFunc) : Bool :=
  secCheckUpdateR h'.init recsI init && secCheckUpdateR h'.runtime recsR runtime

/-- The section `S'`, with the functions `pre` put back, is refined by `S'` for the calls whose execution environment satisfies
    `Q`, when the calldata of those calls fits and `secCheckUpdateR` accepts `pre`. -/
theorem secCheckUpdateR_soundIf {Q : ExecutionEnv → Prop} (hQ : ∀ I, Q I → CalldataFits I) {S' : HSection}
    {recs : List (String × Hint)} {pre : List HFunc} (h : secCheckUpdateR S' recs pre = true) :
    H.SecRefinesIf Q (S'.update pre) S' := by
  refine secRefinesIfH_of_funcSim_conv (R := fun I _ => Rel.eqSub (HLang (S'.update pre).ctx I))
    (fun _ _ _ => ()) (fun _ _ _ => rfl)
    (fun I _ out out₀ hh => by
      have : out = out₀ := hh
      subst this
      exact H.OutRefines.refl _) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I _ => FuncSim.refl (fundH (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I hQI => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundH (S'.update pre).ctx I) f' _
    · exact checkFuncR_sound hc (S'.update pre).ctx I rfl rfl (hQ I hQI) _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'` under the conditions
    of the frame, when `checkUpdateR` accepts them. -/
theorem checkUpdateR_soundIf (rc ic : ByteArray) {h' : H.Object} {recsI recsR : List (String × Hint)}
    {init runtime : List HFunc} (he : checkUpdateR h' recsI recsR init runtime = true) :
    ObjRefinesQ rc ic ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdateR, Bool.and_eq_true] at he
  exact ObjRefinesIf.of_secs (secCheckUpdateR_soundIf (fun _ hI => hI.1) he.1)
    (secCheckUpdateR_soundIf (fun _ hI => hI.1) he.2)

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why `checkFuncR` refuses the pair, as a short reason (nothing is proved about it). -/
def whyFuncR (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f f' : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else
    let R := deriveHint f (seedHint f record)
    if !hintOk f R then some "the range claims are not inductive"
    else match decideOf f f' with
    | none => some "a condition is decided both ways"
    | some L =>
      if !wfRB f R L then
        some "a decided condition is not decided by the range claims before the statement that defines it"
      else
        let f₁ := mapFunc L f
        let f₁j := jumpsOf f₁ f'
        let f₂ := restrictF f₁j f'
        if !BrConst.checkFunc f₁ f₁j then (BrConst.whyFunc f₁ f₁j).map ("a branch on an immediate: " ++ ·)
        else if !checkTunnelH f₁j f₂ then
          some "the output is not the input without the blocks it does not reach (or a phi differs on an edge)"
        else if !foldPhis structs globals (f₂.blocks.foldl (fun n b => n + b.phis.length) 0) f₂ f' then
          some "the output is not the input with the phis left with one operand folded into it (a statement or phi differs)"
        else none

end Fe.Sonatina.Stage3.Place.BranchPrune
