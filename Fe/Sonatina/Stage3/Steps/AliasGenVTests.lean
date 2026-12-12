import Fe.Sonatina.Stage3.Steps.AliasGenV
import Fe.Sonatina.Stage3.Steps.KbAlias

/-!
# Clients at the relation that carries pointer validity (`s3/kb3`)

Two tests of `AliasGen.aliasSimV_gen`, the aliases at `Rel.eqSubV` (`SimInv.eqSubV`):

* `kbAlias_simV`: `known_bits_simplify`'s alias hop is a `FuncSimV` (`KbAlias.aliasSim`: its client carries the integer claims,
  the claims about the words and the facts of the guarded difference at `SimInv.eqSubV`).
* `stateClient`: a client whose facts read the state (`EnvValid` of the environment at the state's blocks, `MemValid` of the state),
  for the empty list of aliases.  Each field takes the invariant the layer keeps (`S.V e st`, after a statement or a call
  `S.V e₁ st'`, after entering a block by the layer's `enter`) instead of proving it again: `aliasSimV_gen_nil`.
-/

namespace Fe.Sonatina.Stage3.Place.AliasGenVTests

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.AliasGen

/-! ## The checker's client -/

/-- `KbAlias.aliasSim`: the aliases substituted, at `Rel.eqSubV`, for the call relations that keep pointers valid, where the calldata
    fits. -/
theorem kbAlias_simV {f : HFunc} {R : Hint} {L : List (Nat × Operand)} (hP : hPre f = true)
    (hW : KbAlias.Wf .int f R L) (hok : hintOk f R = true) (c : H.Ctx) (I : ExecutionEnv) (hcf : CalldataFits I) :
    FuncSimV c I (mapFunc L f) f :=
  KbAlias.aliasSim hP hW hok c I hcf (Transfer.int_sound hcf)

/-! ## A client that reads the state -/

/-- No entry is in the empty list. -/
theorem lookup_nil {v : Nat} {o : Operand} (h : ([] : List (Nat × Operand)).lookup v = some o) : False := by
  cases h

/-- The client of the empty list of aliases whose facts are the invariant of `SimInv.eqSubV`: the environment is valid at the
    state's blocks and the memory is valid.  A field is given the layer's invariant `S.V e st` and, after a statement or a call,
    `S.V e₁ st'`, which is the fact; entering a block is the layer's `enter`. -/
def stateClient (f : HFunc) (c : H.Ctx) (I : ExecutionEnv) :
    ClientV f ([] : List (Nat × Operand)) c I (SimInv.eqSubV c I) where
  P _ _ e st := EnvValid st.blocks.size e ∧ MemValid st
  stepOk _ _ _ _ _ _ _ _ hV₁ _ := hV₁
  stepCall _ _ _ _ _ _ _ _ hV₁ _ _ := hV₁
  hidStep _ _ _ _ _ _ _ _ _ _ hl := (lookup_nil hl).elim
  hidCall _ _ _ _ _ _ _ _ _ _ hl := (lookup_nil hl).elim
  Pb e st _ _ := EnvValid st.blocks.size e ∧ MemValid st
  zero _ _ _ hV _ he := (SimInv.eqSubV c I).enter hV he
  edge _ _ _ hV _ _ := hV
  init _ _ hV := hV

/-- The empty list of aliases at `Rel.eqSubV`, by the client that reads the state. -/
theorem aliasSimV_gen_nil {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) :
    FuncSimV c I (mapFunc ([] : List (Nat × Operand)) f) f :=
  aliasSimV_gen hP (fun _ _ hl => (lookup_nil hl).elim) (fun _ _ hl => (lookup_nil hl).elim) (stateClient f c I)

end Fe.Sonatina.Stage3.Place.AliasGenVTests
