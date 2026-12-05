import Fe.Sonatina.Cfg.RangeWord
import Fe.Sonatina.Stage3.Steps.AliasGenV
import Fe.Sonatina.Stage3.Steps.KbClaims
import Fe.Sonatina.Stage3.Steps.PureSpec

/-!
# The claims of the range library along a run, at the relation that carries pointer validity (`s3/wordclaims`)

`claimsClientV` carries the integer claims `R` of a function along its run (`Facts.Holds`, state-free: `KbAlias.RBlk`,
`KbAlias.holds_enter`) and the claims about the words `RW` (`Facts.WHolds st e`, `Cfg/RangeWord.lean`), whose truth depends on the
state: it is a client of
the alias layer at `SimInv.eqSubV` (`AliasGen.ClientV`), which hands it the validity of the environment at the state's blocks and the
extension of the state (`State.Ext`) at every statement and call, so the words of the values in scope do not change (`Facts.WHolds.ext`).
It also carries the definitions of the pure statements (`DefFacts.DefPoint (Gvn.pureSpec c)`: a statement of one pure result whose result
is in scope holds the value of its instruction now), from which a comparison is decided by the definition of an operand
(`RangeRel.decidedRel`).  A checker of the entries `L` supplies `ClaimsHidV`: each statement completes the entries it is the location of,
from both claims and the definitions.
-/

namespace Fe.Sonatina.Stage3.Place.RangeClientV

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.AliasGen (AliasPoint)
open Fe.Sonatina.Stage3.Place.KbAlias (RBlk holds_enter)
open Fe.Sonatina.Stage3.Place.DefFacts (DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.Gvn (pureSpec pureSpec_not_call)

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {R RW : Hint} {L : List (Nat × Operand)}

/-- What a checker proves of its entries from both claims: a statement that gives values (or a call that returns) completes the
    entries it is the location of, at a point where the aliases, the integer claims, the claims about the words at the state, the fit
    of the environment and the definitions of the pure statements hold, the environment valid at the state's blocks. -/
structure ClaimsHidV (f : HFunc) (R RW : Hint) (L : List (Nat × Operand)) (c : H.Ctx) (I : ExecutionEnv) where
  /-- A statement that gives values. -/
  step : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val},
    f.block? b = some blk → (f.dom.reach.find? b).isSome = true → blk.body[k]? = some s → AliasPoint f L b k e →
    EnvValid st.blocks.size e → (factsTake R blk k).Holds e → (factsTakeW RW blk k).WHolds st e → BoundFit e →
    DefPoint (pureSpec c) f b k e st → HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e₁ →
    AliasGen.Completes f L b k s e₁
  /-- A call that returns, whatever it returns. -/
  call : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {g : String} {as : List Operand} {vals : List H.Val},
    f.block? b = some blk → (f.dom.reach.find? b).isSome = true → blk.body[k]? = some s → AliasPoint f L b k e →
    s.inst = .base (.call g as) → H.bindVals c.structs e s.dsts vals = some e₁ → AliasGen.Completes f L b k s e₁

/-- On entering block `b` from `prev` in `env`, before its phis, at `st`: from no block, the claims of `b` about the words; from `p`,
    the claims about the words at the end of `p`, along the edge to `b`. -/
def RBlkW (f : HFunc) (RW : Hint) (env : HEnv) (st : H.State) (prev : Option Nat) (b : Nat) : Prop :=
  (prev = none → Facts.WHolds st env ⟨RW.get b, []⟩) ∧
    ∀ p pb, prev = some p → f.block? p = some pb → (edgeFacts (exitFactsW RW pb) pb.term b).WHolds st env

/-- Entering a block from no block binds no phi (a phi takes its operand for the predecessor). -/
theorem enter_none {structs : List (String × List Ty)} {env env₁ : HEnv} {blk : HBlock}
    (h : H.enter structs env none blk = some env₁) : env₁ = env := by
  unfold H.enter at h
  cases hp : blk.phis with
  | nil =>
    simp [hp, H.bindVals] at h
    exact h.symm
  | cons φ rest => simp [hp] at h

/-- Entering a block: the claims about the words at its entry hold after its phis (the claims are inductive: `hintOkW`). -/
theorem holds_enter_w (hok : hintOkW f RW = true) {structs : List (String × List Ty)} {env env₁ : HEnv}
    {st : H.State} {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (hR : RBlkW f RW env st prev b) (he : H.enter structs env prev blk = some env₁) :
    (factsTakeW RW blk 0).WHolds st env₁ := by
  have hid : blk.id = b := by simpa using List.find?_some hb
  have h0 : factsTakeW RW blk 0 = ⟨RW.get b, []⟩ := by simp [factsTakeW, factsTakeT, hid]
  rw [h0]
  cases prev with
  | none =>
    rw [enter_none he]
    exact hR.1 rfl
  | some p =>
    obtain ⟨hpr, hedge, -⟩ := hi.2.2
    obtain ⟨pb, hpb, hsucc⟩ := edge_skel.mp hedge
    have hblm : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
    have hpm : pb ∈ f.blocks := List.mem_of_find?_eq_some hpb
    have hpid : pb.id = p := by simpa using List.find?_some hpb
    have hpreds : pb ∈ predsOf f blk.id := by
      simp only [predsOf, List.mem_filter, hid]
      exact ⟨hpm, by simpa using hsucc⟩
    have hG := hR.2 p pb rfl hpb
    have hEF := enterFacts_wholds hG (hintOkW_nodup hok hblm) he
    have himp := hintOkW_pred hok hblm hpreds (by rw [hpid]; exact hpr)
    rw [hid, hpid] at himp
    exact Facts.wholds_mono hEF himp

/-- The parameters bound: each that `wentry` claims is a scalar of 256 bits. -/
theorem wentry_holds {structs : List (String × List Ty)} {args : List H.Val} {env : HEnv} (st : H.State)
    (hp : H.bindVals structs {} f.params args = some env) : Facts.WHolds st env ⟨wentry f, []⟩ := by
  refine ⟨fun v i hl => ?_, fun k hk => by simp at hk⟩
  obtain ⟨q, hq, hf⟩ := List.mem_filterMap.mp (lookup_mem hl)
  split at hf
  · rename_i hall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
    obtain ⟨val, d', hd', hd1, hval, hfit⟩ := (DefinedH.bindVals_get hp).2 q hq
    have hty : d'.2.word256 = true := by
      have := List.all_eq_true.mp hall d' hd'
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
      rcases this with h | h
      · exact absurd hd1 h
      · exact h
    have hb : val.bits = 256 := by
      rcases d' with ⟨u, ty⟩
      cases val <;> cases ty <;> simp_all [H.Val.fitsIn, H.Val.bits, Ty.word256, Ty.fieldTys]
    have hlt : st.word val < 2 ^ 256 := by
      cases val with
      | int bits n =>
        rcases d' with ⟨u, ty⟩
        cases ty <;> simp_all [H.Val.fitsIn, H.Val.bits, Ty.word256, H.State.word, H.Val.word]
      | ptr b o => exact Nat.mod_lt _ (Nat.two_pow_pos 256)
      | agg fs => simp [H.Val.bits] at hb
      | cref ty g p => simp [H.Val.bits] at hb
    exact ⟨val, hval, hb, hlt, Iv.sat_word hlt⟩
  · cases hf

/-- The integer claims `R` and the claims about the words `RW` along the statements of a block, the environment fits, and the
    definitions of the pure statements: the client of the aliases at `SimInv.eqSubV`, where the calldata fits.  Through a statement or a
    call the definitions move to the new state first (`DefFacts.defPoint_stab`), then past the statement.  The entries are completed by
    `hid`. -/
def claimsBodyV (hP : hPre f = true) (hid : ClaimsHidV f R RW L c I) (hcf : CalldataFits I) :
    AliasGen.BodyClientV f L c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := (∀ blk, f.block? b = some blk → (factsTake R blk k).Holds e ∧ (factsTakeW RW blk k).WHolds st e) ∧ BoundFit e ∧
    DefPoint (pureSpec c) f b k e st
  stepOk hb hr hs _ hV hF hst hbv _ hadv := ⟨fun _ hb' => (by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    rw [factsTake_succ hs, factsTakeW_succ hs]
    exact ⟨stepFacts_holds hcf (hF.1 _ hb).1 hst hbv, wstep_wholds hcf hV.1 (hF.1 _ hb).2 hst hbv⟩), hF.2.1.bindVals hbv,
    DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hF.2.2 hV.1 hadv) hbv fun hsupp => by
      obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
      exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩⟩
  stepCall hb hr hs _ hV hF hsi hbv _ hadv := ⟨fun _ hb' => (by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    rw [factsTake_succ hs, factsTakeW_succ hs]
    refine ⟨?_, wstep_wholds_call hV.1 hadv (hF.1 _ hb).2 hsi hbv⟩
    refine stepFacts_erase (hF.1 _ hb).1 hbv (resultIv_none (fun _ _ _ h => ?_) fun h => ?_)
      (resultCond_none (fun _ _ _ h => ?_) fun _ h => ?_) <;> rw [hsi] at h <;> cases h), hF.2.1.bindVals hbv,
    DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hF.2.2 hV.1 hadv) hbv fun hsupp =>
      (pureSpec_not_call hsi hsupp).elim⟩
  hidStep hb hr hs hα hV hF hst hbv := hid.step hb hr hs hα hV.1 (hF.1 _ hb).1 (hF.1 _ hb).2 hF.2.1 hF.2.2 hst hbv
  hidCall hb hr hs hα _ _ hsi hbv := hid.call hb hr hs hα hsi hbv

/-- The integer claims and the claims about the words along a run, the environment fits, and the definitions of the pure statements:
    the client of the aliases at `SimInv.eqSubV`, where both claims are inductive and the calldata fits.  The entries are completed by
    `hid`. -/
def claimsClientV (hP : hPre f = true) (hid : ClaimsHidV f R RW L c I) (hok : hintOk f R = true)
    (hokW : hintOkW f RW = true) (hcf : CalldataFits I) : AliasGen.ClientV f L c I (AliasGen.SimInv.eqSubV c I) where
  toBodyClientV := claimsBodyV hP hid hcf
  Pb env st prev b := RBlk f R env prev b ∧ RBlkW f RW env st prev b ∧ BoundFit env ∧ DefBlk (pureSpec c) f env st prev
  zero hb hi _ _ hR he := ⟨fun _ hb' => by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact ⟨holds_enter hP hok hb hi hR.1 he, holds_enter_w hokW hb hi hR.2.1 he⟩, hR.2.2.1.enter he,
    DefFacts.defPoint_zero hP hb hi hR.2.2.2 he⟩
  edge hb _ _ _ hF ht := ⟨⟨(fun h => by cases h), fun p pb hp hpb => by
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj (hb.symm.trans hpb)
    exact edgeFacts_holds (hF.1 _ hb).1 ht⟩, ⟨(fun h => by cases h), fun p pb hp hpb => by
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj (hb.symm.trans hpb)
    exact edgeFacts_wholds (hF.1 _ hb).2 ht⟩, hF.2.1, DefFacts.defPoint_edge hb hF.2.2⟩
  init hb hp _ := ⟨⟨fun _ => hintOk_entry hok hb, fun _ _ hp => by cases hp⟩,
    ⟨fun _ => Facts.wholds_mono (wentry_holds _ hp) (hintOkW_entry hokW hb), fun _ _ hp => by cases hp⟩,
    BoundFit.empty.bindVals hp, fun _ hp => by cases hp⟩

end sim

end Fe.Sonatina.Stage3.Place.RangeClientV
