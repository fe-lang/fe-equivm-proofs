import Fe.Sonatina.Cfg.RangeDecide
import Fe.Sonatina.Cfg.RangeWord
import Fe.Sonatina.Stage3.Steps.BranchPrune
import Fe.Sonatina.Stage3.Steps.BranchPruneZ
import Fe.Sonatina.Stage3.Steps.KbAlias
import Fe.Sonatina.Stage3.Steps.RangeClientV
import Fe.Sonatina.Stage3.Steps.RangeRel

/-!
# Ranges decide a branch (`s3/prune`, `range_branch_simplify`; word claims `s3/wordclaims`)

The range client of the branch pruning: a comparison `v = lt a b`, `v = is_zero a`, ... whose operands the claims of the range library
bound so that the comparison has one value, is that value.  Two kinds of claims, both derived from the statements, the comparisons of a
branch and the phis, and checked (none of it trusted): the integer claims (`Cfg/RangeHint.lean`, `deriveHint`, `hintOk`: a value is an
integer of 256 bits in an interval) and the claims about the words (`Cfg/RangeWord.lean`, `wordHint`, `hintOkW`: a value is a scalar of 256
bits, an integer or a pointer, whose word is in an interval), which a comparison reads.  A comparison of a value with itself plus an
immediate is decided by that definition where the claims exclude the wrap (`RangeRel.decidedRel`: `lt (x + c) x` is false).  The aliases
are `c ↦ imm 1 k` for the conditions `BranchPrune.decideOf` reads off the pair, each located at the statement that defines `c` (`WfR`: the
claims before that statement, integer or word, or the definitions of its operands, decide the comparison it makes: `decidedR`), and the
client is `RangeClientV.claimsClientV`: both claims and the definitions along the run, at the relation that carries pointer validity
(`Rel.eqSubV`, `FuncSimV`), since a word claim about a pointer holds only of the state and the blocks the run has (`State.Ext.word`).  The hops after the aliases are those of `sccp_prune` (`BranchPrune.tailOk`, at `Rel.eqSub`, lifted
by `FuncSim.ofEqSub`).  Where these claims do not decide the conditions, the claims of `checked_arith_elim` may (`BranchPruneZ.lean`:
the intervals of `Cae.ivAt`, a value against itself, a flag `Cae.flagFalse` excludes; `WfZ`, `zSim`).
The soundness is under `CalldataFits` (the size of the calldata is below `2 ^ 64`, one of the claims' rules), so the
step is checked as `KbAlias.checkUpdate` is (`checkUpdate_soundIf`).
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedDef AliasPoint same_stmt mem_of_idx completes_of_idx)
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem)
open Fe.Sonatina.Stage3.Place.RangeClientV (ClaimsHidV claimsClientV)
open Fe.Sonatina.Stage3.Place.RangeRel (decidedRel decidedRel_sound decidedRel_dsts decidedRel_ne_call decidedAlign
  decidedAlign_sound decidedAlign_spec decidedAlign_ne_call)
open Fe.Sonatina.Stage3.Place.DefFacts (DefPoint)
open Fe.Sonatina.Stage3.Place.Gvn (pureSpec)

/-! ## The entries -/

/-- The value of the comparison `v` that the statement `s` makes, decided by the integer claims of `R` before it, or else by the claims of
    `RW` about the words. -/
def decidedIW (R RW : Hint) (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat) : Option Bool :=
  (decidedBy (factsTake R blk k) s v).or (decidedBy (factsTakeW RW blk k) s v)

theorem decidedIW_cases {R RW : Hint} {blk : HBlock} {k : Nat} {s : HStmt} {v : Nat} {bb : Bool}
    (h : decidedIW R RW blk k s v = some bb) :
    decidedBy (factsTake R blk k) s v = some bb ∨ decidedBy (factsTakeW RW blk k) s v = some bb := by
  unfold decidedIW at h
  cases hd : decidedBy (factsTake R blk k) s v with
  | none => rw [hd, Option.none_or] at h; exact .inr h
  | some b => rw [hd, Option.some_or] at h; exact .inl h

theorem decidedIW_dsts {R RW : Hint} {blk : HBlock} {k : Nat} {s : HStmt} {v : Nat} {bb : Bool}
    (h : decidedIW R RW blk k s v = some bb) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases decidedIW_cases h with h | h <;> exact decidedBy_dsts h

/-- A statement that is a call decides no comparison. -/
theorem decidedIW_ne_call {R RW : Hint} {blk : HBlock} {k : Nat} {s : HStmt} {v : Nat} {bb : Bool}
    (h : decidedIW R RW blk k s v = some bb) {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as)) : False := by
  rcases decidedIW_cases h with h | h <;> exact decidedBy_ne_call h hsi

/-- A statement the integer claims or the claims about the words decide gives that value. -/
theorem decidedIW_sound {c : H.Ctx} {I : ExecutionEnv} {R RW : Hint} {blk : HBlock} {k : Nat} {e e₁ : HEnv}
    {st st' : H.State} {s : HStmt} {vals : List H.Val} {v : Nat} {bb : Bool} (hcf : CalldataFits I)
    (hV : EnvValid st.blocks.size e) (hF : (factsTake R blk k).Holds e) (hW : (factsTakeW RW blk k).WHolds st e)
    (hd : decidedIW R RW blk k s v = some bb) (h : Cfg.HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  rcases decidedIW_cases hd with hd | hd
  · exact decidedBy_sound hcf hF hd h hbv
  · exact decidedBy_wsound hcf hV hW hd h hbv

/-- The value of the comparison `v` that the statement `s` makes, decided by the claims (`decidedIW`), or else by the definitions of its
    operands: one operand the other plus an immediate where the claims exclude the wrap (`RangeRel.decidedRel`), or an `is_zero` of a
    mask below the known low zero bits of its operand (`RangeRel.decidedAlign`). -/
def decidedR (f : HFunc) (R RW : Hint) (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat) : Option Bool :=
  ((decidedIW R RW blk k s v).or (decidedRel f (factsTake R blk k) (factsTakeW RW blk k) s v)).or (decidedAlign f s v)

theorem decidedR_cases {f : HFunc} {R RW : Hint} {blk : HBlock} {k : Nat} {s : HStmt} {v : Nat} {bb : Bool}
    (h : decidedR f R RW blk k s v = some bb) :
    decidedIW R RW blk k s v = some bb ∨ decidedRel f (factsTake R blk k) (factsTakeW RW blk k) s v = some bb ∨
      decidedAlign f s v = some bb := by
  unfold decidedR at h
  cases hd : decidedIW R RW blk k s v with
  | some b => rw [hd, Option.some_or, Option.some_or] at h; exact .inl h
  | none =>
    rw [hd, Option.none_or] at h
    cases hr : decidedRel f (factsTake R blk k) (factsTakeW RW blk k) s v with
    | some b => rw [hr, Option.some_or] at h; exact .inr (.inl h)
    | none => rw [hr, Option.none_or] at h; exact .inr (.inr h)

theorem decidedR_dsts {f : HFunc} {R RW : Hint} {blk : HBlock} {k : Nat} {s : HStmt} {v : Nat} {bb : Bool}
    (h : decidedR f R RW blk k s v = some bb) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases decidedR_cases h with h | h | h
  · exact decidedIW_dsts h
  · obtain ⟨ty, -, -, -, hsd, -⟩ := decidedRel_dsts h
    exact ⟨ty, hsd⟩
  · obtain ⟨ty, -, hsd, -⟩ := decidedAlign_spec h
    exact ⟨ty, hsd⟩

theorem decidedR_ne_call {f : HFunc} {R RW : Hint} {blk : HBlock} {k : Nat} {s : HStmt} {v : Nat} {bb : Bool}
    (h : decidedR f R RW blk k s v = some bb) {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as)) : False := by
  rcases decidedR_cases h with h | h | h
  · exact decidedIW_ne_call h hsi
  · exact decidedRel_ne_call h hsi
  · exact decidedAlign_ne_call h hsi

/-- A statement the claims or the definitions of its operands decide gives that value, at a point where the definitions hold now
    (`DefPoint`) and every value fits its kind. -/
theorem decidedR_sound {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {R RW : Hint} {b k : Nat} {blk : HBlock}
    {e e₁ : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val} {v : Nat} {bb : Bool} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) (hcf : CalldataFits I) (hV : EnvValid st.blocks.size e)
    (hF : (factsTake R blk k).Holds e) (hW : (factsTakeW RW blk k).WHolds st e) (hE : BoundFit e)
    (hD : DefPoint (pureSpec c) f b k e st) (hd : decidedR f R RW blk k s v = some bb) (h : Cfg.HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  rcases decidedR_cases hd with hd | hd | hd
  · exact decidedIW_sound hcf hV hF hW hd h hbv
  · exact decidedRel_sound hP hb hr hs hD hF hW hE hd h
  · exact decidedAlign_sound hP hb hr hs hD hd h

/-- An entry `v ↦ t` of `L`: the statement of `f` that defines `v` makes a comparison that the claims before it, or the definitions of
    its operands, decide, and `t` is its value. -/
def WfR (f : HFunc) (R RW : Hint) (L : List (Nat × Operand)) : Prop :=
  ∀ v t, L.lookup v = some t → ∃ b k blk s bb, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    decidedR f R RW blk k s v = some bb ∧ t = .imm 1 (if bb then 1 else 0)

/-- `decidedR` using a precomputed `defMap`. -/
def decidedRM (dm : Steps.NatMap (Nat × Nat × HStmt)) (R RW : Hint) (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat) :
    Option Bool :=
  ((decidedIW R RW blk k s v).or (RangeRel.decidedRelM dm (factsTake R blk k) (factsTakeW RW blk k) s v)).or
    (RangeRel.decidedAlignM dm s v)

theorem decidedRM_eq (f : HFunc) (R RW : Hint) (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat) :
    decidedRM f.defMap R RW blk k s v = decidedR f R RW blk k s v := by
  simp only [decidedRM, decidedR, RangeRel.decidedRelM_eq, RangeRel.decidedAlignM_eq]

/-- `WfR` as a check using precomputed block and def maps. -/
def wfRBM (bm : Steps.NatMap HBlock) (dm : Steps.NatMap (Nat × Nat × HStmt)) (R RW : Hint)
    (L : List (Nat × Operand)) : Bool :=
  L.all fun p => match dm.find? p.1 with
    | some (bId, k, s) => match bm.find? bId with
      | some blk => s.dsts.map (·.1) == [p.1] &&
          match decidedRM dm R RW blk k s p.1 with
          | some bb => p.2 == .imm 1 (if bb then 1 else 0)
          | none => false
      | none => false
    | none => false

theorem wfR_of_wfRBM {f : HFunc} {R RW : Hint} (hP : hPre f = true) {L : List (Nat × Operand)}
    (h : wfRBM f.blockMap f.defMap R RW L = true) : WfR f R RW L := by
  intro v t hl
  have he := List.all_eq_true.mp h (v, t) (Steps.mem_of_lookup hl)
  cases hdm : f.defMap.find? v with
  | none => simp [hdm] at he
  | some q =>
    obtain ⟨bId, k, s⟩ := q
    simp only [hdm] at he
    cases hbm : f.blockMap.find? bId with
    | none => simp [hbm] at he
    | some blk =>
      simp only [hbm, Bool.and_eq_true, decidedRM_eq] at he
      obtain ⟨-, he⟩ := he
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ hblock?_of_mem hP hbm'
      have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
      rw [hbk] at hs'
      cases hd : decidedR f R RW blk k s v with
      | none => simp [hd] at he
      | some bb =>
        simp only [hd, beq_iff_eq] at he
        exact ⟨bId, k, blk, s, bb, hfb, hs', hd, he⟩

/-- `WfR` as a check.  Only the statement that defines the value is tried: `decidedR` gives `none` elsewhere, and reads the claims
    before the statement, which a fold of the block's start computes. -/
def wfRB (f : HFunc) (R RW : Hint) (L : List (Nat × Operand)) : Bool :=
  wfRBM f.blockMap f.defMap R RW L

theorem wfR_of_wfRB {f : HFunc} {R RW : Hint} (hP : hPre f = true) {L : List (Nat × Operand)} (h : wfRB f R RW L = true) :
    WfR f R RW L :=
  wfR_of_wfRBM hP h

/-- What `AliasGen` needs of an entry: `v` is the result of its statement. -/
theorem WfR.locatedDef {f : HFunc} {R RW : Hint} {L : List (Nat × Operand)} (hW : WfR f R RW L) : LocatedDef f L :=
  fun v t hl => by
  obtain ⟨b, k, blk, s, bb, hb, hs, hd, rfl⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := decidedR_dsts hd
  exact ⟨b, k, blk, s, hb, hs, by simp [hty], fun x hx => by cases hx⟩

/-! ## The run -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {R RW : Hint} {L : List (Nat × Operand)}

/-- A statement that is a call defines no value that has an alias: an entry's statement is a comparison. -/
theorem not_call (hP : hPre f = true) (hW : WfR f R RW L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {v : Nat} {t : Operand} (hl : L.lookup v = some t)
    (hvm : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨ba, ka, bk, sv, bb, hbl, hsv, hd, -⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := decidedR_dsts hd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs hvm
  exact decidedR_ne_call hd hsi

/-- The entries are completed by the statements that define them: they give the value the claims or the definitions say. -/
def rangeHid (hP : hPre f = true) (hW : WfR f R RW L) (hcf : CalldataFits I) : ClaimsHidV f R RW L c I where
  step hb hr hs _ hV hF hFW hE hD hst hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v t hl j hj => by
      obtain ⟨ba, ka, bk, sv, bb, hbl, hsv, hd, rfl⟩ := hW v t hl
      obtain ⟨ty, hty⟩ := decidedR_dsts hd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
      obtain ⟨-, -, rfl⟩ := decidedR_sound hP hb hr hs hcf hV hF hFW hE hD hd hst hbv
      obtain rfl : j = 0 := by
        rw [hty] at hj
        cases j with
        | zero => rfl
        | succ j => simp at hj
      exact ⟨.int 1 (if bb then 1 else 0), rfl, rfl⟩
  call hb hr hs _ hsi hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun _ _ hl _ hj => (not_call hP hW hb hs hsi hl (mem_of_idx hj)).elim

/-- The aliases substituted: the same behaviour at the relation that carries pointer validity, for the call relations that keep
    pointers valid, where the calldata fits. -/
theorem rangeSim (hP : hPre f = true) (hW : WfR f R RW L) (hok : hintOk f R = true) (hokW : hintOkW f RW = true)
    (c : H.Ctx) (I : ExecutionEnv) (hcf : CalldataFits I) : FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_gen hP hW.locatedDef.located (hW.locatedDef.covered hP)
    (claimsClientV hP (rangeHid hP hW hcf) hok hokW hcf)

end sim

/-! ## The check -/

theorem decidedRFM_eq {t1 t2 : Option Nat} {FM FWM : RangeH.FactsM}
    (f : HFunc) (R RW : Hint) (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat)
    (h1 : FM.Equiv t1 (factsTake R blk k))
    (h2 : FWM.Equiv t2 (factsTakeW RW blk k)) :
    decidedRFM f.defMap FM FWM s v = decidedR f R RW blk k s v := by
  unfold decidedRFM decidedR decidedIW
  rw [decidedByM_eq h1, decidedByM_eq h2, RangeRel.decidedRelFM_eq h1 h2, RangeRel.decidedAlignM_eq]
  cases decidedBy (factsTake R blk k) s v with
  | some b => rfl
  | none =>
    cases decidedBy (factsTakeW RW blk k) s v with
    | some b => rfl
    | none =>
      cases decidedRel f (factsTake R blk k) (factsTakeW RW blk k) s v <;> rfl

private theorem wfRWalk_sound {f : HFunc} {R RW : Hint} {blk : HBlock}
    {atK : Steps.NatMap (List (Nat × Operand))} {maxK : Nat} :
    ∀ {k : Nat} {ss : List HStmt} {FM FWM : RangeH.FactsM},
      blk.body.drop k = ss →
      FM.Equiv none (factsTake R blk k) →
      FWM.Equiv none (factsTakeW RW blk k) →
      wfRWalk f.defMap atK maxK k ss FM FWM = true →
      ∀ {k' : Nat} {s : HStmt} {qs : List (Nat × Operand)} {p : Nat × Operand},
        k ≤ k' → k' ≤ maxK → blk.body[k']? = some s → atK.find? k' = some qs → p ∈ qs →
        (s.dsts.map (·.1) == [p.1] &&
          match decidedR f R RW blk k' s p.1 with
          | some bb => p.2 == .imm 1 (if bb then 1 else 0)
          | none => false) = true
  | k, [], FM, FWM, hdrop, _, _, _, k', s, _, _, hk, _, hget, _, _ => by
    have hle : blk.body.length ≤ k := List.drop_eq_nil_iff.mp hdrop
    have hlt : k' < blk.body.length := (List.getElem?_eq_some_iff.mp hget).1
    omega
  | k, s₀ :: ss, FM, FWM, hdrop, h1, h2, hw, k', s, qs, p, hk, hmax, hget, hat, hp => by
    have hnot : ¬ (maxK < k) := by omega
    unfold wfRWalk at hw
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at hw
    obtain ⟨hhere, hrest⟩ := hw
    have hk0 : blk.body[k]? = some s₀ := by
      have h1' := List.getElem?_drop (xs := blk.body) (i := k) (j := 0)
      rw [hdrop, Nat.add_zero] at h1'
      simpa using h1'.symm
    by_cases heq : k' = k
    · rw [heq] at hget hat
      rw [hk0] at hget
      obtain rfl := Option.some.inj hget
      rw [hat] at hhere
      have hp' := List.all_eq_true.mp hhere p hp
      rw [heq]
      rwa [decidedRFM_eq f R RW blk k s₀ p.1 h1 h2] at hp'
    · have hdrop' : blk.body.drop (k + 1) = ss := by
        have hlt := (List.getElem?_eq_some_iff.mp hk0).1
        have := List.drop_eq_getElem_cons hlt
        have hs0 : blk.body[k]'hlt = s₀ := by
          have h := List.getElem?_eq_getElem hlt
          rw [hk0] at h
          exact Option.some.inj h.symm
        rw [hs0, hdrop] at this
        exact (List.cons.inj this).2.symm
      have h1' : (stepFactsM none FM s₀).Equiv none (factsTake R blk (k + 1)) := by
        rw [factsTake_succ hk0]
        exact stepFactsM_equiv h1 s₀
      have h2' : (wstepM none FWM s₀).Equiv none (factsTakeW RW blk (k + 1)) := by
        rw [factsTakeW_succ hk0]
        exact wstepM_sound none FWM _ s₀ h2
      exact wfRWalk_sound hdrop' h1' h2' hrest (by omega) hmax hget hat hp

theorem wfRBM_of_wfRFast {f : HFunc} (hP : hPre f = true) {R RW : Hint} {L : List (Nat × Operand)}
    (h : wfRFast f.blockMap f.defMap R RW L = true) :
    wfRBM f.blockMap f.defMap R RW L = true := by
  unfold wfRFast at h
  cases hg : Cae.groupFlags f.defMap L with
  | none => rw [hg] at h; cases h
  | some p =>
    obtain ⟨bIds, byBlk⟩ := p
    rw [hg] at h
    dsimp only at h
    obtain ⟨hdom, -, hmem⟩ := Cae.groupFlags_mem L (fun _ _ _ hf => by simp at hf) hg
    refine List.all_eq_true.mpr fun q hq => ?_
    obtain ⟨bId, k, s, mx, atK, qs, hdm, hby, hle, hat, hqin⟩ := hmem q hq
    have hbIn := hdom bId mx atK hby
    have hblk := List.all_eq_true.mp h bId hbIn
    rw [hby] at hblk
    cases hbm : f.blockMap.find? bId with
    | none => rw [hbm] at hblk; cases hblk
    | some blk =>
      rw [hbm] at hblk
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ hblock?_of_mem hP hbm'
      have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
      rw [hbk] at hs' hbId
      have h1 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList R).find? bId).getD [])).Equiv none
          (factsTake R blk 0) := by
        rw [Steps.NatMap.find?_ofList, ← hbId]
        exact RangeH.FactsM.ofList_equiv none (R.get blk.id)
      have h2 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList RW).find? bId).getD [])).Equiv none
          (factsTakeW RW blk 0) := by
        rw [Steps.NatMap.find?_ofList, ← hbId]
        exact RangeH.FactsM.ofList_equiv none (RW.get blk.id)
      have hw := wfRWalk_sound (blk := blk) (List.drop_zero) h1 h2 hblk (Nat.zero_le k) hle hs' hat hqin
      simpa only [hdm, hbm, decidedRM_eq] using hw

theorem wfR_of_wfRFast {f : HFunc} (hP : hPre f = true) {R RW : Hint} {L : List (Nat × Operand)}
    (h : wfRFast f.blockMap f.defMap R RW L = true) : WfR f R RW L :=
  wfR_of_wfRBM hP (wfRBM_of_wfRFast hP h)

/-- Check `WfR` (or fallback `WfZ`) with lazy hint escalation: empty hints first, then integer claims `R`, then word claims `RW`,
    then `Cae` claims (`RI`, `RW`, and `RZ`), reusing precomputed maps (`checkHintsR_sound`). -/
def checkHintsR (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (TD : Steps.DomTree)
    (dm : Steps.NatMap (Nat × Nat × HStmt)) (record : Hint) (L : List (Nat × Operand)) : Bool :=
  let okNil := f.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)
  if !okNil then false
  else if wfRFast bm dm [] [] L then true
  else
    let pre := hintPreWith f bm TD.reach
    let R := deriveHintTM stepFactsM .int f pre record
    let okR := hintOkWithM stepFactsM .int f TD.reach pre.preds R
    if okR && wfRFast bm dm R [] L then true
    else
      let RW := wordHintWith f pre record
      if okR && wfRFast bm dm R RW L then true
      else
        let tys := f.tyMap
        let T : Transfer := ⟨Cae.zextStep tys, fun _ => []⟩
        let smT := Cae.zextStepM tys
        let RI := deriveHintTM smT T f pre record
        if !hintOkWithM smT T f TD.reach pre.preds RI then false
        else if wfZFast f bm D TD tys dm RI RW [] L then true
        else wfZFast f bm D TD tys dm RI RW (Cae.zHintWith f tys pre) L

theorem checkHintsR_sound {f : HFunc} (hP : hPre f = true) {record : Hint} {L : List (Nat × Operand)}
    (h : checkHintsR f f.blockMap (Steps.defsOf f.skel) f.dom f.defMap record L = true) (c : H.Ctx)
    (I : ExecutionEnv) (hcf : CalldataFits I) : FuncSimV c I (mapFunc L f) f := by
  unfold checkHintsR at h
  dsimp only at h
  split at h; · cases h
  rename_i hnil
  have hokNil : (f.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)) = true := by simpa using hnil
  split at h
  · rename_i hw0
    exact rangeSim hP (wfR_of_wfRFast hP hw0) (hintOkT_of_phis_nodup hokNil) (hintOkT_of_phis_nodup hokNil) c I hcf
  split at h
  · rename_i hw1
    simp only [Bool.and_eq_true] at hw1
    have hokR := hintOkT_of_hintOkWithM_hPre stepFactsM_sound hP hw1.1
    exact rangeSim hP (wfR_of_wfRFast hP hw1.2) hokR (hintOkT_of_phis_nodup hokNil) c I hcf
  split at h
  · rename_i hw2
    simp only [Bool.and_eq_true] at hw2
    have hokR := hintOkT_of_hintOkWithM_hPre stepFactsM_sound hP hw2.1
    exact rangeSim hP (wfR_of_wfRFast hP hw2.2) hokR (wordHintWith_ok hP rfl rfl hokR) c I hcf
  split at h; · cases h
  rename_i hokI
  have hokI0 : hintOkWithM (Cae.zextStepM f.tyMap) (Cae.zextT f) f f.dom.reach (predMap f)
      (deriveHintTM (Cae.zextStepM f.tyMap) ⟨Cae.zextStep f.tyMap, fun _ => []⟩ f
        (hintPreWith f f.blockMap f.dom.reach) record) = true := by
    have h1 : hintOkWithM (Cae.zextStepM f.tyMap) ⟨Cae.zextStep f.tyMap, fun _ => []⟩ f f.dom.reach
        (hintPreWith f f.blockMap f.dom.reach).preds
        (deriveHintTM (Cae.zextStepM f.tyMap) ⟨Cae.zextStep f.tyMap, fun _ => []⟩ f
          (hintPreWith f f.blockMap f.dom.reach) record) = true := by
      simpa only [Bool.not_eq_true', Bool.not_eq_false] using hokI
    exact h1
  have hokI' : hintOkT (Cae.zextT f) f
      (deriveHintTM (Cae.zextStepM f.tyMap) ⟨Cae.zextStep f.tyMap, fun _ => []⟩ f
        (hintPreWith f f.blockMap f.dom.reach) record) = true :=
    hintOkT_of_hintOkWithM_hPre (Cae.zextStepM_sound f.tyMap) hP hokI0
  split at h
  · rename_i hzw1
    exact zSim hP (wfZ_of_wfZFast hP hzw1) hokI' (wordHintWith_ok hP rfl rfl hokI') (Cae.hintOkT_nil hokI') c I hcf
  · exact zSim hP (wfZ_of_wfZFast hP h) hokI' (wordHintWith_ok hP rfl rfl hokI') (Cae.zHintWith_ok hP rfl rfl hokI') c I hcf

/-- The check of a pair decided by ranges (`range_branch_simplify`): `record` is the compiler's claims for `f`, which the check does
    not trust; it seeds the integer claims and the claims about the words.  The conditions are decided by the integer claims of the
    `.int` transfer (`wfRB`), or else by those of `Cae.zextT` (`wfZB`, with the claims of CAE). -/
def checkFuncR (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f f' : HFunc) : Bool :=
  match decideOf f f' with
  | none => false
  | some L =>
    tailOk structs globals (ImmFold.mapFuncM L f) f' &&
      let S := DomScope.of f
      hPreWith S.skel S.dom &&
      checkHintsR f f.blockMap S.defs S.dom f.defMap record L

/-- An accepted pair is a refinement at `Rel.eqSubV`, where the calldata fits. -/
theorem checkFuncR_sound {structs : List (String × List Ty)} {globals : List HGlobal} {record : Hint} {f f' : HFunc}
    (h : checkFuncR structs globals record f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSimV c I f' f := by
  unfold checkFuncR at h
  rcases hd : decideOf f f' with _ | L
  · rw [hd] at h; cases h
  rw [hd] at h
  simp only [ImmFold.mapFuncM_eq, DomScope.of, Bool.and_eq_true] at h
  obtain ⟨ht, hP, hw⟩ := h
  have hP' : hPre f = true := hP
  exact FuncSimV.trans (FuncSim.ofEqSub (tail_sound ht c I hc hg)) (checkHintsR_sound hP' hw c I hcf)

/-- Soundness of `checkWitnessR`. -/
theorem checkWitnessR_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    {L : List (Nat × Operand)} {R RW : Hint}
    (h : checkWitnessR structs globals f f' L R RW = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSimV c I f' f := by
  unfold checkWitnessR at h
  simp only [ImmFold.mapFuncM_eq, DomScope.of, Bool.and_eq_true] at h
  obtain ⟨ht, hP, ⟨hokR, hokW⟩, hwf⟩ := h
  have hP' : hPre f = true := hP
  exact FuncSimV.trans (FuncSim.ofEqSub (tail_sound ht c I hc hg))
    (rangeSim hP' (wfR_of_wfRFast hP' hwf)
      (hintOkT_of_hintOkWithM_hPre stepFactsM_sound hP' hokR)
      (hintOkT_of_hintOkWithM_hPre wstepM_sound hP' hokW) c I hcf)

/-- Soundness of `checkWitnessZ`. -/
theorem checkWitnessZ_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    {L : List (Nat × Operand)} {RI RW RZ : Hint}
    (h : checkWitnessZ structs globals f f' L RI RW RZ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSimV c I f' f := by
  unfold checkWitnessZ at h
  simp only [ImmFold.mapFuncM_eq, DomScope.of, Bool.and_eq_true] at h
  obtain ⟨ht, hP, ⟨⟨hokI, hokW⟩, hokZ⟩, hwf⟩ := h
  have hP' : hPre f = true := hP
  exact FuncSimV.trans (FuncSim.ofEqSub (tail_sound ht c I hc hg))
    (zSim hP' (wfZ_of_wfZFast hP' hwf)
      (hintOkT_of_hintOkWithM_hPre (Cae.zextStepM_sound f.tyMap) hP' hokI)
      (hintOkT_of_hintOkWithM_hPre wstepM_sound hP' hokW)
      (hintOkT_of_hintOkWithM_hPre (Cae.wzStepM_sound f.tyMap) hP' hokZ) c I hcf)

/-- Soundness of `checkWitnessRWithTailDom`. -/
theorem checkWitnessRWithTailDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {T₂ : Steps.DomTree} {f f' : HFunc} {L : List (Nat × Operand)} {R RW : Hint}
    (h : checkWitnessRWithTailDom structs globals T₂ f f' L R RW = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSimV c I f' f := by
  unfold checkWitnessRWithTailDom at h
  simp only [ImmFold.mapFuncM_eq, DomScope.of, Bool.and_eq_true] at h
  obtain ⟨ht, hP, ⟨hokR, hokW⟩, hwf⟩ := h
  have hP' : hPre f = true := hP
  exact FuncSimV.trans (FuncSim.ofEqSub (tailWithDom_sound ht c I hc hg))
    (rangeSim hP' (wfR_of_wfRFast hP' hwf)
      (hintOkT_of_hintOkWithM_hPre stepFactsM_sound hP' hokR)
      (hintOkT_of_hintOkWithM_hPre wstepM_sound hP' hokW) c I hcf)

/-- Soundness of `checkWitnessZWithTailDom`. -/
theorem checkWitnessZWithTailDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {T₂ : Steps.DomTree} {f f' : HFunc} {L : List (Nat × Operand)} {RI RW RZ : Hint}
    (h : checkWitnessZWithTailDom structs globals T₂ f f' L RI RW RZ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSimV c I f' f := by
  unfold checkWitnessZWithTailDom at h
  simp only [ImmFold.mapFuncM_eq, DomScope.of, Bool.and_eq_true] at h
  obtain ⟨ht, hP, ⟨⟨hokI, hokW⟩, hokZ⟩, hwf⟩ := h
  have hP' : hPre f = true := hP
  exact FuncSimV.trans (FuncSim.ofEqSub (tailWithDom_sound ht c I hc hg))
    (zSim hP' (wfZ_of_wfZFast hP' hwf)
      (hintOkT_of_hintOkWithM_hPre (Cae.zextStepM_sound f.tyMap) hP' hokI)
      (hintOkT_of_hintOkWithM_hPre wstepM_sound hP' hokW)
      (hintOkT_of_hintOkWithM_hPre (Cae.wzStepM_sound f.tyMap) hP' hokZ) c I hcf)

/-- Witness-parameterized `decidedR_sound`. -/
theorem decidedR_soundW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree}
    (hP : hPreWith f.skel TD = true) {R RW : Hint} {b k : Nat} {blk : HBlock}
    {e e₁ : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val} {v : Nat} {bb : Bool}
    (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hcf : CalldataFits I) (hV : EnvValid st.blocks.size e)
    (hF : (factsTake R blk k).Holds e) (hW : (factsTakeW RW blk k).WHolds st e) (hE : BoundFit e)
    (hD : DefFacts.DefPointW (pureSpec c) f TD b k e st) (hd : decidedR f R RW blk k s v = some bb)
    (h : Cfg.HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  rcases decidedR_cases hd with hd | hd | hd
  · exact decidedIW_sound hcf hV hF hW hd h hbv
  · exact RangeRel.decidedRel_soundW hP hb hr hs hD hF hW hE hd h
  · exact RangeRel.decidedAlign_soundW hP hb hr hs hD hd h

/-- Witness-parameterized `wfR_of_wfRBM`. -/
theorem wfR_of_wfRBMW {f : HFunc} {TD : Steps.DomTree} {R RW : Hint} (hP : hPreWith f.skel TD = true)
    {L : List (Nat × Operand)} (h : wfRBM f.blockMap f.defMap R RW L = true) : WfR f R RW L := by
  intro v t hl
  have he := List.all_eq_true.mp h (v, t) (Steps.mem_of_lookup hl)
  cases hdm : f.defMap.find? v with
  | none => simp [hdm] at he
  | some q =>
    obtain ⟨bId, k, s⟩ := q
    simp only [hdm] at he
    cases hbm : f.blockMap.find? bId with
    | none => simp [hbm] at he
    | some blk =>
      simp only [hbm, Bool.and_eq_true, decidedRM_eq] at he
      obtain ⟨-, he⟩ := he
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ MemLeg.hblock?_of_memW hP hbm'
      have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
      rw [hbk] at hs'
      cases hd : decidedR f R RW blk k s v with
      | none => simp [hd] at he
      | some bb =>
        simp only [hd, beq_iff_eq] at he
        exact ⟨bId, k, blk, s, bb, hfb, hs', hd, he⟩

/-- Witness-parameterized `wfRBM_of_wfRFast`. -/
theorem wfRBM_of_wfRFastW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {R RW : Hint} {L : List (Nat × Operand)} (h : wfRFast f.blockMap f.defMap R RW L = true) :
    wfRBM f.blockMap f.defMap R RW L = true := by
  unfold wfRFast at h
  cases hg : Cae.groupFlags f.defMap L with
  | none => rw [hg] at h; cases h
  | some p =>
    obtain ⟨bIds, byBlk⟩ := p
    rw [hg] at h
    dsimp only at h
    obtain ⟨hdom, -, hmem⟩ := Cae.groupFlags_mem L (fun _ _ _ hf => by simp at hf) hg
    refine List.all_eq_true.mpr fun q hq => ?_
    obtain ⟨bId, k, s, mx, atK, qs, hdm, hby, hle, hat, hqin⟩ := hmem q hq
    have hbIn := hdom bId mx atK hby
    have hblk := List.all_eq_true.mp h bId hbIn
    rw [hby] at hblk
    cases hbm : f.blockMap.find? bId with
    | none => rw [hbm] at hblk; cases hblk
    | some blk =>
      rw [hbm] at hblk
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ MemLeg.hblock?_of_memW hP hbm'
      have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
      rw [hbk] at hs' hbId
      have h1 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList R).find? bId).getD [])).Equiv none
          (factsTake R blk 0) := by
        rw [Steps.NatMap.find?_ofList, ← hbId]
        exact RangeH.FactsM.ofList_equiv none (R.get blk.id)
      have h2 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList RW).find? bId).getD [])).Equiv none
          (factsTakeW RW blk 0) := by
        rw [Steps.NatMap.find?_ofList, ← hbId]
        exact RangeH.FactsM.ofList_equiv none (RW.get blk.id)
      have hw := wfRWalk_sound (blk := blk) (List.drop_zero) h1 h2 hblk (Nat.zero_le k) hle hs' hat hqin
      simpa only [hdm, hbm, decidedRM_eq] using hw

/-- Witness-parameterized `wfR_of_wfRFast`. -/
theorem wfR_of_wfRFastW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {R RW : Hint} {L : List (Nat × Operand)} (h : wfRFast f.blockMap f.defMap R RW L = true) : WfR f R RW L :=
  wfR_of_wfRBMW hP (wfRBM_of_wfRFastW hP h)

/-- Witness-parameterized `WfR.locatedDef`. -/
theorem WfR.locatedDefW {f : HFunc} {TD : Steps.DomTree} {R RW : Hint} {L : List (Nat × Operand)}
    (hW : WfR f R RW L) : AliasGen.LocatedDefW f TD L := fun v t hl => by
  obtain ⟨b, k, blk, s, bb, hb, hs, hd, rfl⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := decidedR_dsts hd
  exact ⟨b, k, blk, s, hb, hs, by simp [hty], fun _ x hx => by cases hx⟩

/-- Witness-parameterized `not_call`. -/
theorem not_callW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true) {R RW : Hint}
    {L : List (Nat × Operand)} (hW : WfR f R RW L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {v : Nat} {t : Operand} (hl : L.lookup v = some t)
    (hvm : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨ba, ka, bk, sv, bb, hbl, hsv, hd, -⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := decidedR_dsts hd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hbl hsv (by simp [hty]) hb hs hvm
  exact decidedR_ne_call hd hsi

/-- Witness-parameterized `rangeHid`. -/
def rangeHidW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {R RW : Hint}
    {L : List (Nat × Operand)} (hP : hPreWith f.skel TD = true) (hW : WfR f R RW L) (hcf : CalldataFits I) :
    RangeClientV.ClaimsHidVW f TD R RW L c I where
  step hb hr hs _ hV hF hFW hE hD hst hbv :=
    AliasGen.completes_of_idxW hP (hW.locatedDefW (TD := TD)).mix hb hr hs hbv fun v t hl j hj => by
      obtain ⟨ba, ka, bk, sv, bb, hbl, hsv, hd, rfl⟩ := hW v t hl
      obtain ⟨ty, hty⟩ := decidedR_dsts hd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
      obtain ⟨-, -, rfl⟩ := decidedR_soundW hP hb hr hs hcf hV hF hFW hE hD hd hst hbv
      obtain rfl : j = 0 := by
        rw [hty] at hj
        cases j with
        | zero => rfl
        | succ j => simp at hj
      exact ⟨.int 1 (if bb then 1 else 0), rfl, rfl⟩
  call hb hr hs _ hsi hbv :=
    AliasGen.completes_of_idxW hP (hW.locatedDefW (TD := TD)).mix hb hr hs hbv
      fun _ _ hl _ hj => (not_callW hP hW hb hs hsi hl (mem_of_idx hj)).elim

/-- Witness-parameterized `rangeSim`. -/
theorem rangeSimW {f : HFunc} {TD : Steps.DomTree} {R RW : Hint} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hW : WfR f R RW L) (hok : hintOkTW .int f TD.reach R = true)
    (hokW : hintOkTW .word f TD.reach RW = true) (c : H.Ctx) (I : ExecutionEnv) (hcf : CalldataFits I) :
    FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_genW hP (hW.locatedDefW (TD := TD)).located ((hW.locatedDefW (TD := TD)).covered hP)
    (RangeClientV.claimsClientVW hP (rangeHidW hP hW hcf) hok hokW hcf)

/-- Soundness of `checkWitnessRWithDom`. -/
theorem checkWitnessRWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {T : Steps.DomTree} {f f' : HFunc} {L : List (Nat × Operand)} {R RW : Hint}
    (h : checkWitnessRWithDom structs globals T f f' L R RW = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSimV c I f' f := by
  unfold checkWitnessRWithDom at h
  simp only [ImmFold.mapFuncM_eq, DomScope.ofWithDom, Bool.and_eq_true] at h
  obtain ⟨ht, hP, ⟨hokR, hokW⟩, hwf⟩ := h
  exact FuncSimV.trans (FuncSim.ofEqSub (tail_sound ht c I hc hg))
    (rangeSimW hP (wfR_of_wfRFastW hP hwf)
      (hintOkTW_of_hintOkWithM_hPreWith stepFactsM_sound hP hokR)
      (hintOkTW_of_hintOkWithM_hPreWith wstepM_sound hP hokW) c I hcf)

/-- Soundness of `checkWitnessRWithDoms`. -/
theorem checkWitnessRWithDoms_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {T T₂ : Steps.DomTree} {f f' : HFunc} {L : List (Nat × Operand)} {R RW : Hint}
    (h : checkWitnessRWithDoms structs globals T T₂ f f' L R RW = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSimV c I f' f := by
  unfold checkWitnessRWithDoms at h
  simp only [ImmFold.mapFuncM_eq, DomScope.ofWithDom, Bool.and_eq_true] at h
  obtain ⟨ht, hP, ⟨hokR, hokW⟩, hwf⟩ := h
  exact FuncSimV.trans (FuncSim.ofEqSub (tailWithDom_sound ht c I hc hg))
    (rangeSimW hP (wfR_of_wfRFastW hP hwf)
      (hintOkTW_of_hintOkWithM_hPreWith stepFactsM_sound hP hokR)
      (hintOkTW_of_hintOkWithM_hPreWith wstepM_sound hP hokW) c I hcf)

/-- Soundness of `checkWitnessZWithDom`. -/
theorem checkWitnessZWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {T : Steps.DomTree} {f f' : HFunc} {L : List (Nat × Operand)} {RI RW RZ : Hint}
    (h : checkWitnessZWithDom structs globals T f f' L RI RW RZ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSimV c I f' f := by
  unfold checkWitnessZWithDom at h
  simp only [ImmFold.mapFuncM_eq, DomScope.ofWithDom, Bool.and_eq_true] at h
  obtain ⟨ht, hP, ⟨⟨hokI, hokW⟩, hokZ⟩, hwf⟩ := h
  exact FuncSimV.trans (FuncSim.ofEqSub (tail_sound ht c I hc hg))
    (zSimW hP (wfZW_of_wfZFast hP hwf)
      (hintOkTW_of_hintOkWithM_hPreWith (Cae.zextStepM_sound f.tyMap) hP hokI)
      (hintOkTW_of_hintOkWithM_hPreWith wstepM_sound hP hokW)
      (hintOkTW_of_hintOkWithM_hPreWith (Cae.wzStepM_sound f.tyMap) hP hokZ) c I hcf)

/-- Soundness of `checkWitnessZWithDoms`. -/
theorem checkWitnessZWithDoms_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {T T₂ : Steps.DomTree} {f f' : HFunc} {L : List (Nat × Operand)} {RI RW RZ : Hint}
    (h : checkWitnessZWithDoms structs globals T T₂ f f' L RI RW RZ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSimV c I f' f := by
  unfold checkWitnessZWithDoms at h
  simp only [ImmFold.mapFuncM_eq, DomScope.ofWithDom, Bool.and_eq_true] at h
  obtain ⟨ht, hP, ⟨⟨hokI, hokW⟩, hokZ⟩, hwf⟩ := h
  exact FuncSimV.trans (FuncSim.ofEqSub (tailWithDom_sound ht c I hc hg))
    (zSimW hP (wfZW_of_wfZFast hP hwf)
      (hintOkTW_of_hintOkWithM_hPreWith (Cae.zextStepM_sound f.tyMap) hP hokI)
      (hintOkTW_of_hintOkWithM_hPreWith wstepM_sound hP hokW)
      (hintOkTW_of_hintOkWithM_hPreWith (Cae.wzStepM_sound f.tyMap) hP hokZ) c I hcf)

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
  refine secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I _ => FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')⟩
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
      exact FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')
    · exact checkFuncR_sound hc (S'.update pre).ctx I rfl rfl (hQ I hQI)

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'` under the conditions
    of the frame, when `checkUpdateR` accepts them. -/
theorem checkUpdateR_soundIf (rc ic : ByteArray) {h' : H.Object} {recsI recsR : List (String × Hint)}
    {init runtime : List HFunc} (he : checkUpdateR h' recsI recsR init runtime = true) :
    ObjRefinesQ rc ic ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdateR, Bool.and_eq_true] at he
  exact (ObjRefinesIf.of_secs (secCheckUpdateR_soundIf (fun _ hI => hI.1) he.1)
    (secCheckUpdateR_soundIf (fun _ hI => hI.1) he.2)).toQ

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why `checkFuncR` refuses the pair, as a short reason (nothing is proved about it). -/
def whyFuncR (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f f' : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else
    let pre := hintPre f
    let R := deriveHintT .int f pre record
    let RW := wordHint f pre record
    let RI := deriveHintT (Cae.zextT f) f pre record
    let okZ := hintOkT (Cae.zextT f) f RI
    if !hintOk f R && !okZ then some "the range claims are not inductive"
    else match decideOf f f' with
    | none => some "a condition is decided both ways"
    | some L =>
      if !(hintOk f R && wfRB f R RW L || okZ && wfZB f RI RW (Cae.zHint f pre) L) then
        some ("a decided condition is not decided by the range claims (integer or word) before the statement that defines it, " ++
          "nor by the definitions of its operands, nor by the claims of CAE (the intervals of its operands, a value against " ++
          "itself, a flag `flagFalse` excludes)")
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
