import Fe.Sonatina.Stage3.Steps.AliasGen
import Fe.Sonatina.Cfg.RelValid

/-!
# The aliases of a function at the relation that carries pointer validity (`s3/kb3`)

`AliasGen.aliasSim_genV` is stated for any `SimInv`: a relation of the simulation, the call relations it is stated for, an invariant
of the run's environments and states, and how the state advances.  `SimInv.eqSub` is its first instance (`Rel.eqSub`, nothing
carried).  `SimInv.eqSubV` is the second: the relation `Rel.eqSubV` (`Cfg/RelValid.lean`), whose states are the run's states
(`MemValid`) and whose environments and values are valid at the number of blocks of the state, for the call relations that keep
pointers valid (`CallValid`).  The invariant it keeps of a run is `EnvValid` of the environment at the state's blocks and
`MemValid` of the state (`HStep.valid`, `bindVals_valid`, `enter_valid`), the state advancing by `State.Ext` (`HStep.ext`), and
a call keeps the blocks it does not reach (`FrameAt`, from `CallValid`).  A client (`ClientV`) is given the invariant at each
point instead of proving it again.

* `SimInv.eqSubV`: the instance.
* `Client.toVAt` (in `AliasGen`): a state-free client (`Client`) is a `ClientV` at any `SimInv`.
* `aliasSimV_gen`: `mapFunc L f` simulates `f` at `Rel.eqSubV` (`FuncSimV`), given a `ClientV` at `SimInv.eqSubV`.
-/

namespace Fe.Sonatina.Stage3.Place.AliasGen

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.ImmFold

/-- `Rel.eqSubV`: the calls that keep pointers valid (`CallValid`); the environment of a run is valid at the blocks of its state
    and its memory is valid, kept by a statement (`HStep.valid`), a call (`CallValid`) and entering a block (`enter_valid`); the
    state advances by `State.Ext` (`HStep.ext`, `CallValid`); a call keeps the blocks it does not reach (`FrameAt`,
    `CallValid`). -/
def SimInv.eqSubV (c : H.Ctx) (I : ExecutionEnv) : SimInv c I where
  R := Rel.eqSubV c I
  fund := Rel.eqSubV_fund c I
  CallOk := CallValid (c := c) (I := I)
  V e st := EnvValid st.blocks.size e ∧ MemValid st
  adv := H.State.Ext
  init hs ha hb := by
    obtain ⟨-, hvs⟩ := Rel.eqSubV_vals ha
    obtain ⟨-, hsz, hm⟩ := hs
    subst hsz
    exact ⟨bindVals_valid (EnvValid.empty _) hvs hb, hm⟩
  step hV hs hb := by
    obtain ⟨he, hm⟩ := hV
    obtain ⟨hv, hm₁⟩ := HStep.valid hs he hm
    have hext := HStep.ext hs
    exact ⟨⟨bindVals_valid (he.mono hext.size_le) hv hb, hm₁⟩, hext⟩
  call hC hV ha hc hb := by
    obtain ⟨he, hm⟩ := hV
    obtain ⟨hext, hrs, hm₁, -⟩ := hC _ _ _ _ _ hc (mapM_evalOp_valid he ha) hm
    exact ⟨⟨bindVals_valid (he.mono hext.size_le) hrs hb, hm₁⟩, hext⟩
  enter hV he := ⟨enter_valid hV.1 he, hV.2⟩
  CallF := FrameAt
  callF hC hV ha hc := (hC _ _ _ _ _ hc (mapM_evalOp_valid hV.1 ha) hV.2).2.2.2

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}

/-- The aliases substituted: the same behaviour at `Rel.eqSubV`, for the call relations that keep pointers valid, given a client
    that is given the invariant of the run (`SimInv.eqSubV`). -/
theorem aliasSimV_gen (hP : hPre f = true) (hW : Located f L) (hC : Covered f L)
    (K : ClientV f L c I (SimInv.eqSubV c I)) : FuncSimV c I (mapFunc L f) f :=
  fun C hCk => aliasSim_genV (SimInv.eqSubV c I) hP hW hC K C hCk

/-- Witness-parameterized `aliasSimV_gen`: uses an arbitrary validated dominator tree `T`. -/
theorem aliasSimV_genW {T : Steps.DomTree} (hP : hPreWith f.skel T = true) (hW : LocatedW f T L) (hC : CoveredW f T L)
    (K : ClientVW f T L c I (SimInv.eqSubV c I)) : FuncSimV c I (mapFunc L f) f :=
  fun C hCk => aliasSim_genVW (SimInv.eqSubV c I) hP hW hC K C hCk

end sim

end Fe.Sonatina.Stage3.Place.AliasGen
