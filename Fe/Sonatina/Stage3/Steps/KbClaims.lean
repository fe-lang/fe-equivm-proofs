import Fe.Sonatina.Cfg.RangeHint
import Fe.Sonatina.Stage3.Steps.AliasGen

/-!
# The integer claims on entering a block (`s3/kb3`)

The integer claims `R` of the range library on entering a block, which `KbAlias`'s client and `RangeClientV.claimsClientV` carry:
from no block, the entry block claims nothing; from `p`, the claims at the end of `p` along its edge hold, and after the block's phis
the block's own claims hold (`holds_enterT`: the claims are inductive by the transfer, `hintOkT`).  `RBlk` and `holds_enter` are the
instances of `Transfer.int`; `KbAlias` in a constructor uses `Transfer.code` as well.
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Cfg.RangeH

variable {f : HFunc} {R : Hint}

/-- On entering block `b` from `prev` in `env`, before its phis: the first block claims nothing, and from `p` the claim at the end of
    `p` by the transfer `T`, along the edge to `b`, holds. -/
def RBlkT (T : Transfer) (f : HFunc) (R : Hint) (env : HEnv) (prev : Option Nat) (b : Nat) : Prop :=
  (prev = none → R.get b = []) ∧
    ∀ p pb, prev = some p → f.block? p = some pb → (edgeFacts (exitFactsT T R pb) pb.term b).Holds env

/-- `RBlkT` of the integer claims. -/
def RBlk (f : HFunc) (R : Hint) (env : HEnv) (prev : Option Nat) (b : Nat) : Prop := RBlkT .int f R env prev b

/-- Entering a block: the claim at its entry holds after its phis (the claims are inductive by the transfer `T`: `hintOkT`). -/
theorem holds_enterT {T : Transfer} (hok : hintOkT T f R = true) {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (hR : RBlkT T f R env prev b) (he : H.enter structs env prev blk = some env₁) :
    (factsTakeT T R blk 0).Holds env₁ := by
  have hid : blk.id = b := by simpa using List.find?_some hb
  have h0 : factsTakeT T R blk 0 = ⟨R.get b, []⟩ := by simp [factsTakeT, hid]
  rw [h0]
  cases prev with
  | none =>
    have h : R.get b = [] := hR.1 rfl
    refine ⟨fun v i hl => ?_, fun k hk => by simp at hk⟩
    simp [h] at hl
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
    have hEF := enterFacts_holds hG (hintOkT_nodup hok hblm) he
    have himp := hintOkT_pred hok hblm hpreds (by rw [hpid]; exact hpr)
    rw [hid, hpid] at himp
    exact Facts.holds_mono hEF himp

/-- `holds_enterT` of the integer claims. -/
theorem holds_enter (hP : hPre f = true) (hok : hintOk f R = true) {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hi : BlockInv f structs env prev b)
    (hR : RBlk f R env prev b) (he : H.enter structs env prev blk = some env₁) : (factsTake R blk 0).Holds env₁ :=
  holds_enterT hok hb hi hR he

/-- Witness-parameterized `holds_enterT` using an explicit validated dominator tree `TD`. -/
theorem holds_enterTW {T : Transfer} {TD : Steps.DomTree} (hok : hintOkTW T f TD.reach R = true)
    {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInvW f TD structs env prev b) (hR : RBlkT T f R env prev b) (he : H.enter structs env prev blk = some env₁) :
    (factsTakeT T R blk 0).Holds env₁ := by
  have hid : blk.id = b := by simpa using List.find?_some hb
  have h0 : factsTakeT T R blk 0 = ⟨R.get b, []⟩ := by simp [factsTakeT, hid]
  rw [h0]
  cases prev with
  | none =>
    have h : R.get b = [] := hR.1 rfl
    refine ⟨fun v i hl => ?_, fun k hk => by simp at hk⟩
    simp [h] at hl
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
    have hEF := enterFacts_holds hG (hintOkTW_nodup hok hblm) he
    have himp := hintOkTW_pred hok hblm hpreds (by rw [hpid]; exact hpr)
    rw [hid, hpid] at himp
    exact Facts.holds_mono hEF himp

end Fe.Sonatina.Stage3.Place.KbAlias
