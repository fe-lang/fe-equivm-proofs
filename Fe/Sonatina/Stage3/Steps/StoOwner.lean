import Fe.Sonatina.Stage3.Steps.StoWorld
import Fe.Sonatina.Stage3.Steps.AliasGenV
import Fe.Sonatina.Cfg.RelValidO

/-!
# Storage forwarding from stores, where the code owner's account exists (`load_store`, E2 with `stores = true`)

`StoFwd.fwdSim` proves the facts loads make (`stores = false`).  A fact a store makes, "a load of this kind at this slot reads
the stored value", holds only where the code owner has an account: `Fe.EVM.storeWord` (`StoWorld.sStore`) drops the write
otherwise.  The frame's condition gives that account at the start of the run (`H.ObjRefinesQ`, `H.SecRefinesQ`), and every
statement and call keeps it (`HStep.owner`, `CallOwner`, Lemma K).

- `StoWorld.sWord_sStore_self`: a load after a store of its kind at its slot reads the stored word, where the account exists
  (`slotWord_storeWord`, `tslotWord_tstoreWord`).
- `AliasGen.SimInv.eqSubVO`: the alias simulation's invariant at `Rel.eqSubVO` (`Cfg/RelValidO.lean`): that of
  `SimInv.eqSubV`, and the account exists in the state (`OwnerExists st.world.accounts I`), for the call relations that keep
  pointers valid and the account.  A client (`ClientV`) at it is given the account at every statement, which is what the store
  case of `StoFwd.tr_inv` needs to make a fact from a store.
- `AliasGen.aliasSimVO_gen`: `mapFunc L f` simulates `f` at `Rel.eqSubVO` (`FuncSimVO`), given a client at `SimInv.eqSubVO`.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- A load after a store of its kind at its slot reads the stored word, where the code owner has an account. -/
theorem StoWorld.sWord_sStore_self (t : Bool) {I : ExecutionEnv} {σ : AccountMap} {k v : UInt256}
    (ho : OwnerExists σ I) : StoWorld.sWord t I (StoWorld.sStore t I σ k v) k = v := by
  cases t
  · exact slotWord_storeWord ho
  · exact tslotWord_tstoreWord ho

namespace AliasGen

/-- `SimInv.eqSubV` where the run's state also has the code owner's account: kept by a statement (`HStep.owner`) and a call
    (`CallOwner`), and the state `Rel.eqSubVO` relates has it; a call keeps the blocks it does not reach (`FrameAt`). -/
def SimInv.eqSubVO (c : H.Ctx) (I : ExecutionEnv) : SimInv c I where
  R := Rel.eqSubVO c I
  fund := Rel.eqSubVO_fund c I
  CallOk C := CallValid C ∧ CallOwner C
  V e st := (SimInv.eqSubV c I).V e st ∧ OwnerExists st.world.accounts I
  adv := H.State.Ext
  init hs ha hb := by
    obtain ⟨hs, ho⟩ := hs
    exact ⟨(SimInv.eqSubV c I).init hs ha hb, ho⟩
  step hV hs hb := by
    obtain ⟨hV, ho⟩ := hV
    obtain ⟨hV₁, hadv⟩ := (SimInv.eqSubV c I).step hV hs hb
    exact ⟨⟨hV₁, HStep.owner hs ho⟩, hadv⟩
  call hC hV ha hc hb := by
    obtain ⟨hV, ho⟩ := hV
    obtain ⟨hV₁, hadv⟩ := (SimInv.eqSubV c I).call hC.1 hV ha hc hb
    exact ⟨⟨hV₁, hC.2 _ _ _ _ _ hc ho⟩, hadv⟩
  enter hV he := ⟨(SimInv.eqSubV c I).enter hV.1 he, hV.2⟩
  CallF := FrameAt
  callF hC hV ha hc := (SimInv.eqSubV c I).callF hC.1 hV.1 ha hc

/-- The aliases substituted: the same behaviour at `Rel.eqSubVO`, for the call relations that keep pointers valid and the code
    owner's account, given a client that is given the invariant of the run (`SimInv.eqSubVO`). -/
theorem aliasSimVO_gen {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)} (hP : hPre f = true)
    (hW : Located f L) (hC : Covered f L) (K : ClientV f L c I (SimInv.eqSubVO c I)) :
    FuncSimVO c I (ImmFold.mapFunc L f) f :=
  fun C hv ho => aliasSim_genV (SimInv.eqSubVO c I) hP hW hC K C ⟨hv, ho⟩

end AliasGen

end Fe.Sonatina.Stage3.Place
