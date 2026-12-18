import Fe.Sonatina.H.Layout

/-!
# Lightweight `PureSpec` instruction predicates

Pure executable classification of `Gvn` pure instructions (`pureOne`, `aggOne`, `refOne`, `pureCls`),
with zero dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Gvn

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The instructions of `HInst.Pure` that give one value and do not read the execution environment (not `clz`/`ctz`, which read
    the fork, nor `ovf` and the overflowing divisions, which give two values). -/
def pureOne : HInst → Bool
  | .base (.bin ..) | .base (.cmp ..) | .base (.isZero _) | .base (.not _) | .base (.neg _) | .base (.sat ..)
  | .base (.cast ..) | .base (.select ..) | .base (.blackBox _) | .base (.keccakWords _) | .truncNuw .. | .bswap _ => true
  | _ => false

/-- `agg.make` and `extract_value` with an immediate index: one value, a function of the operands' values and the context's struct types
    (`H.stepInst`), so neither the state nor the execution environment. -/
def aggOne : HInst → Bool
  | .aggMake .. | .extractConst .. => true
  | _ => false

/-- The address computations of the module before `obj_lower`: `obj.proj`, `obj.index`, `const.ref`, `const.index`.  One value, from
    the operands' values, the words of the indices (and of the base, for an `obj.index` out of its array) and the context; no state
    change, no execution environment. -/
def refOne : HInst → Bool
  | .objProj .. | .objIndex .. | .constRef .. | .constIndex .. => true
  | _ => false

/-- The instructions GVN numbers: `pureOne`, `aggOne` and `refOne`. -/
def pureCls (i : HInst) : Bool := pureOne i || aggOne i || refOne i

/-- Frame-invariant EVM environment reads: operations that depend only on the call-frame,
    transaction, or block environment (`ExecutionEnv`) and their operands, never memory, storage,
    gas, or world state, so equal operands always give the same word throughout the frame. -/
def frameInvEvmOp : EvmOp → Bool
  | .address | .origin | .caller | .callValue | .calldataSize | .codeSize
  | .gasPrice | .blockHash | .coinbase | .timestamp | .number | .prevRandao
  | .gasLimit | .chainId | .baseFee | .blobHash | .blobBaseFee => true
  | _ => false

/-- A frame-invariant EVM read with the expected operand count. -/
def frameInvOne : HInst → Bool
  | .base (.evm op args) => frameInvEvmOp op && (op.arity.map (·.1) == some args.length)
  | _ => false

/-- `pureCls` or `frameInvOne`: the value-numbered instructions (pure or frame-invariant read). -/
def pureOrFrameInv (i : HInst) : Bool := pureCls i || frameInvOne i

end Fe.Sonatina.Stage3.Place.Gvn
