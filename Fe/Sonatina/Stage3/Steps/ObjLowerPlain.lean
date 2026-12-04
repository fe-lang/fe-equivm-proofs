import Fe.Sonatina.Stage3.Steps.ObjLowerCtx
import Fe.Sonatina.Cfg.ObjPoisonHStep

/-!
# The statements the pass leaves (`s3/enumtier`, step 3)

A statement that names no reference and no enum has the same step in the output's context as in the input's: the two struct
tables agree on its types (`ObjLowerCtx`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- A type of a kept statement: live, with no enum, and not changed by the lowering. -/
structure PlainTy (c : H.Ctx) (em : EnumMap) (dead : List String) (T : Ty) : Prop where
  live : Ty.live c.structs em dead sizeFuel T = true
  enumFree : Ty.enumFree c.structs sizeFuel T = true
  lt : lowerTyE em T = T

theorem stepInst_mload_transfer {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {ty : Ty} (hp : PlainTy c em dead ty) (I : ExecutionEnv)
    (env : HEnv) (st : H.State) (a : Operand) :
    H.stepInst c' I env st (.base (.mload a ty)) = H.stepInst c I env st (.base (.mload a ty)) := by
  have hs := sizeOf_lt_eq hT sizeFuel ty hp.live hp.enumFree
  have hh := hType_lt_eq hT sizeFuel ty hp.live hp.enumFree
  have hz := zeroOf_lt_eq hT sizeFuel ty hp.live hp.enumFree
  rw [hp.lt] at hs hh hz
  have hld : ∀ b o, st.loadTy c'.structs b sizeFuel o ty = st.loadTy c.structs b sizeFuel o ty := fun b o => by
    have := loadTy_lt_eq hT st b sizeFuel o ty hp.live hp.enumFree
    rwa [hp.lt] at this
  simp only [H.stepInst, hs, hh, hz, hld]

theorem stepInst_mstore_transfer {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {ty : Ty} (hp : PlainTy c em dead ty) (I : ExecutionEnv)
    (env : HEnv) (st : H.State) (a v : Operand) :
    H.stepInst c' I env st (.base (.mstore a v ty)) = H.stepInst c I env st (.base (.mstore a v ty)) := by
  have hs := sizeOf_lt_eq hT sizeFuel ty hp.live hp.enumFree
  have hh := hType_lt_eq hT sizeFuel ty hp.live hp.enumFree
  have hf := fun y => fitsIn_lowerTyE hT sizeFuel ty y hp.live hp.enumFree
  rw [hp.lt] at hs hh hf
  simp only [H.stepInst, hs, hh, hf]

/-- The base instructions that name no enum and no reference step alike in the two contexts. -/
theorem stepInst_base_transfer {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) (hsym : c'.symbol = c.symbol) (i : Inst)
    (hty : ∀ T ∈ i.tys, PlainTy c em dead T) (I : ExecutionEnv) (env : HEnv) (st : H.State) :
    H.stepInst c' I env st (.base i) = H.stepInst c I env st (.base i) := by
  cases i <;> first | rfl | skip
  case mload a ty => exact stepInst_mload_transfer hT (hty ty (by simp [Inst.tys])) I env st a
  case mstore a v ty => exact stepInst_mstore_transfer hT (hty ty (by simp [Inst.tys])) I env st a v
  case symAddr s => simp [H.stepInst, hsym]
  case symSize s => simp [H.stepInst, hsym]

end Fe.Sonatina.Stage3.Place.ObjLower
