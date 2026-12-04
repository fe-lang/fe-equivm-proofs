import Fe.Sonatina.Stage3.Steps.BranchPrune
import Fe.Sonatina.Stage3.Steps.KbAlias

/-!
# Ranges decide a branch (`s3/prune`, `range_branch_simplify`)

The range client of the branch pruning: a comparison `v = lt a b`, `v = is_zero a`, ... whose operands the claims of the range library
(`Cfg/RangeHint.lean`: an interval for some values at each point, derived from the statements, the comparisons of a branch and the phis
by `deriveHint`, checked by `hintOk`, none of it trusted) bound so that the comparison has one value, is that value.  The aliases are
`c ↦ imm 1 k` for the conditions `BranchPrune.decideOf` reads off the pair, each located at the statement that defines `c`
(`WfR`: the claims before that statement decide the comparison it makes, `decidedBy`), and the client is `KbAlias.claimsClient`: the claims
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

/-! ## What the claims decide -/

/-- The value of the comparison `k` that the claims `F` give, if they give one. -/
def decideCond (F : RangeH.Facts) : RangeH.Cond → Option Bool
  | .cmp _ op a b =>
    match F.opIv a, F.opIv b with
    | some ia, some ib =>
      match op with
      | .lt => if ia.hi < ib.lo then some true else if ib.hi ≤ ia.lo then some false else none
      | .gt => if ib.hi < ia.lo then some true else if ia.hi ≤ ib.lo then some false else none
      | .le => if ia.hi ≤ ib.lo then some true else if ib.hi < ia.lo then some false else none
      | .ge => if ib.hi ≤ ia.lo then some true else if ia.hi < ib.lo then some false else none
      | _ => none
    | _, _ => none
  | .isZero _ a =>
    match F.opIv a with
    | some ia => if 1 ≤ ia.lo then some false else if ia.hi = 0 then some true else none
    | none => none

/-- A comparison that the claims decide has the value they say. -/
theorem decideCond_sound {F : RangeH.Facts} {e : HEnv} {k : RangeH.Cond} {bb : Bool} (hd : decideCond F k = some bb)
    (hF : RangeH.Facts.Holds e F) (hk : RangeH.Cond.Holds e k) : e[k.dst]? = some (.int 1 (if bb then 1 else 0)) := by
  cases k with
  | cmp c op a b =>
    obtain ⟨x, y, ha, hb, hc⟩ := hk
    simp only [decideCond] at hd
    cases hia : F.opIv a with
    | none => simp [hia] at hd
    | some ia =>
      cases hib : F.opIv b with
      | none => simp [hia, hib] at hd
      | some ib =>
        simp only [hia, hib] at hd
        obtain ⟨n, hn, -, hsn⟩ := Facts.holds_opIv hF hia
        obtain ⟨m, hm, -, hsm⟩ := Facts.holds_opIv hF hib
        rw [ha] at hn
        rw [hb] at hm
        obtain rfl : x = n := by simpa using hn
        obtain rfl : y = m := by simpa using hm
        obtain ⟨hl1, hl2⟩ := hsn
        obtain ⟨hl3, hl4⟩ := hsm
        have hev : op.eval 256 x y = bb := by
          cases op
          · by_cases h1 : ia.hi < ib.lo
            · simp [h1] at hd; subst hd; simp [CmpOp.eval]; omega
            · by_cases h2 : ib.hi ≤ ia.lo
              · simp [h1, h2] at hd; subst hd; simp [CmpOp.eval]; omega
              · simp [h1, h2] at hd
          · by_cases h1 : ib.hi < ia.lo
            · simp [h1] at hd; subst hd; simp [CmpOp.eval]; omega
            · by_cases h2 : ia.hi ≤ ib.lo
              · simp [h1, h2] at hd; subst hd; simp [CmpOp.eval]; omega
              · simp [h1, h2] at hd
          · by_cases h1 : ia.hi ≤ ib.lo
            · simp [h1] at hd; subst hd; simp [CmpOp.eval]; omega
            · by_cases h2 : ib.hi < ia.lo
              · simp [h1, h2] at hd; subst hd; simp [CmpOp.eval]; omega
              · simp [h1, h2] at hd
          · by_cases h1 : ib.hi ≤ ia.lo
            · simp [h1] at hd; subst hd; simp [CmpOp.eval]; omega
            · by_cases h2 : ia.hi < ib.lo
              · simp [h1, h2] at hd; subst hd; simp [CmpOp.eval]; omega
              · simp [h1, h2] at hd
          all_goals simp at hd
        simp only [RangeH.Cond.dst]
        rw [hc, hev]
  | isZero c a =>
    obtain ⟨x, ha, hc⟩ := hk
    simp only [decideCond] at hd
    cases hia : F.opIv a with
    | none => simp [hia] at hd
    | some ia =>
      simp only [hia] at hd
      obtain ⟨n, hn, -, hsn⟩ := Facts.holds_opIv hF hia
      rw [ha] at hn
      obtain rfl : x = n := by simpa using hn
      obtain ⟨hl1, hl2⟩ := hsn
      have hev : (x == 0) = bb := by
        by_cases h1 : 1 ≤ ia.lo
        · simp [h1] at hd; subst hd; simp; omega
        · by_cases h2 : ia.hi = 0
          · simp [h1, h2] at hd; subst hd; simp; omega
          · simp [h1, h2] at hd
      simp only [RangeH.Cond.dst]
      rw [hc, hev]


/-! ## The entries -/

/-- The value of the comparison `v` that the claims `F` before the statement `s` give, if `s` makes that comparison and its operands'
    intervals decide it. -/
def decidedBy (F : RangeH.Facts) (s : HStmt) (v : Nat) : Option Bool :=
  match s.dsts, resultCond F s with
  | [(v', _)], some k => if v' == v then decideCond (stepFacts F s) k else none
  | _, _ => none

theorem decidedBy_dsts {F : RangeH.Facts} {s : HStmt} {v : Nat} {bb : Bool} (h : decidedBy F s v = some bb) :
    ∃ ty, s.dsts = [(v, ty)] := by
  unfold decidedBy at h
  rcases hd : s.dsts with _ | ⟨⟨v', ty⟩, _ | ⟨d2, ds⟩⟩ <;> simp only [hd] at h
  · cases h
  · cases hk : resultCond F s with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h
      by_cases hv : v' == v
      · exact ⟨ty, by rw [beq_iff_eq.mp hv]⟩
      · simp [hv] at h
  · cases h

/-- The comparison a statement makes is among the claims after it. -/
theorem cond_mem_stepFacts {F : RangeH.Facts} {s : HStmt} {v : Nat} {ty : Ty} {k : RangeH.Cond}
    (hsd : s.dsts = [(v, ty)]) (hk : resultCond F s = some k) : k ∈ (stepFacts F s).cond := by
  unfold stepFacts
  simp only [hsd, hk]
  cases resultIv F s <;> simp

/-- A statement the claims decide gives that value: a statement that gives values, from claims that hold. -/
theorem decidedBy_sound {c : H.Ctx} {I : ExecutionEnv} {F : RangeH.Facts} {e e₁ : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {v : Nat} {bb : Bool} (hcf : CalldataFits I) (hF : RangeH.Facts.Holds e F)
    (hd : decidedBy F s v = some bb) (h : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  obtain ⟨ty, hsd⟩ := decidedBy_dsts hd
  unfold decidedBy at hd
  simp only [hsd] at hd
  cases hk : resultCond F s with
  | none => simp [hk] at hd
  | some k =>
    simp only [hk, beq_self_eq_true, if_true] at hd
    have hS := stepFacts_holds hcf hF h hbv
    have hkH := hS.2 k (cond_mem_stepFacts hsd hk)
    have hdst : k.dst = v := by
      rcases resultCond_some hsd hk with ⟨op, a, b, -, rfl, -⟩ | ⟨a, -, rfl, -⟩ <;> rfl
    have hval := decideCond_sound hd hS hkH
    rw [hdst] at hval
    refine ⟨ty, hsd, ?_⟩
    rw [hsd] at hbv
    rcases vals with _ | ⟨val, _ | ⟨v2, vs⟩⟩
    · exact absurd (AdceH.bindVals_iff.mp hbv).1 (by simp)
    · have he := bindVals_single_env hbv
      rw [he, insert_get] at hval
      simp only [ite_true] at hval
      rw [Option.some.injEq] at hval
      rw [hval]
    · exact absurd (AdceH.bindVals_iff.mp hbv).1 (by simp)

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
  unfold decidedBy at hd
  simp only [hty] at hd
  cases hk : resultCond (factsTake R blk k) s with
  | none => simp [hk] at hd
  | some kk =>
    rcases resultCond_some hty hk with ⟨op, a, b, hsi', -⟩ | ⟨a, hsi', -⟩ <;> rw [hsi] at hsi' <;> cases hsi'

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

/-- The check of a pair decided by ranges (`range_branch_simplify`): `record` is the compiler's claims for `f`, which the check does
    not trust. -/
def checkFuncR (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f f' : HFunc) : Bool :=
  let R := deriveHint f record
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

def checkUpdateR (h' : H.Object) (recs : List (String × Hint)) (init runtime : List HFunc) : Bool :=
  secCheckUpdateR h'.init recs init && secCheckUpdateR h'.runtime recs runtime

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
theorem checkUpdateR_soundIf (rc ic : ByteArray) {h' : H.Object} {recs : List (String × Hint)}
    {init runtime : List HFunc} (he : checkUpdateR h' recs init runtime = true) :
    ObjRefinesQ rc ic ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdateR, Bool.and_eq_true] at he
  exact ObjRefinesIf.of_secs (secCheckUpdateR_soundIf (fun _ hI => hI.1) he.1)
    (secCheckUpdateR_soundIf (fun _ hI => hI.1) he.2)

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why `checkFuncR` refuses the pair, as a short reason (nothing is proved about it). -/
def whyFuncR (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f f' : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else
    let R := deriveHint f record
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
