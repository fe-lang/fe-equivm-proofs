import Fe.Sonatina.Stage3.Steps.ConstRef

/-!
# A real `constref_specialize` step, checked by the kernel (`s3/constref`)

The first pass of the constref group of `feproofs/O1/Precompiles/Bn254Mul` (corpus v20), as the handover reader reads the functions
of its record (the generator is `scripts/ConstRefKernelGen.lean`):

* `add_if_negative` takes its second parameter, a `constref<[i64; 5]>`, and `const.index`es it;
* its clone `add_if_negative__constref_a1_g3` starts with `v53 = const.ref $const_region_3` and reads `v53` where the original reads
  the parameter;
* the caller `to_affine` called `add_if_negative` with a variable it defines by `const.ref $const_region_3`, and now calls the clone.

`ex_check` is `ConstRef.secCheck` decided by the kernel, on the section after the step (`exSec`: the rewritten caller, the original
and the clone; the entry is the caller), the clone `exClone` and the caller as it was; `ex_refines` is what `secCheck_sound` gives from
it, with no hypothesis but that decision.  The mutants at the end are refused by the kernel: the caller is not listed (it then calls
a clone and is not its own rewrite), the clone is named as the original, the clone is for another parameter, and the entry is the
clone.
-/

namespace Fe.Sonatina.Stage3.Place.ConstRef.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- `to_affine` before the step, `add_if_negative` and its clone. -/
def exBefore : List HFunc :=
  [{ name := "to_affine",
     params := [(0, Ty.struct "layout_2")],
     rets := [Ty.struct "layout_12"],
     blocks := [{ id := 0,
                  phis := [],
                  body := [{ dsts := [(3, Ty.struct "layout_1")],
                             inst := HInst.extractConst (Operand.var 0) 2 },
                           { dsts := [(15, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 3) 0 },
                           { dsts := [(16, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 3) 1 },
                           { dsts := [(17, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 3) 2 },
                           { dsts := [(19, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 3) 3 },
                           { dsts := [(20, Ty.constRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.constRef
                                       (Ty.array (Ty.int 64) 5)
                                       "$const_region_3" },
                           { dsts := [(22, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 15)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(24, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 62)
                                         (Operand.var 15)) },
                           { dsts := [(26, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 2)
                                         (Operand.var 16)) },
                           { dsts := [(27, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 24)
                                         (Operand.var 26)) },
                           { dsts := [(28, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 27)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(30, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 60)
                                         (Operand.var 16)) },
                           { dsts := [(32, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 4)
                                         (Operand.var 17)) },
                           { dsts := [(33, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 30)
                                         (Operand.var 32)) },
                           { dsts := [(34, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 33)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(36, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 58)
                                         (Operand.var 17)) },
                           { dsts := [(38, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 6)
                                         (Operand.var 19)) },
                           { dsts := [(39, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 36)
                                         (Operand.var 38)) },
                           { dsts := [(40, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 39)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(42, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 56)
                                         (Operand.var 19)) },
                           { dsts := [(43, Ty.array (Ty.int 64) 5)],
                             inst := HInst.aggMake
                                       (Ty.array (Ty.int 64) 5)
                                       [AggArg.op (Operand.var 22),
                                        AggArg.op (Operand.var 28),
                                        AggArg.op (Operand.var 34),
                                        AggArg.op (Operand.var 40),
                                        AggArg.op (Operand.var 42)] },
                           { dsts := [(44, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(45, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(46, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(47, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(48, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(49, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(50, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(51, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(52, Ty.constRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.constRef
                                       (Ty.array (Ty.int 64) 5)
                                       "$const_region_1" },
                           { dsts := [(53, Ty.array (Ty.int 64) 5)],
                             inst := HInst.constLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 52) },
                           { dsts := [(54, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.imm 256 1) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 54)
                                       (Operand.imm 64 0) },
                           { dsts := [(56, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.imm 256 2) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 56)
                                       (Operand.imm 64 0) },
                           { dsts := [(57, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.imm 256 3) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 57)
                                       (Operand.imm 64 0) },
                           { dsts := [(59, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.imm 256 4) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 59)
                                       (Operand.imm 64 0) },
                           { dsts := [(60, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.imm 256 0) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 60)
                                       (Operand.imm 64 1) },
                           { dsts := [(62, Ty.array (Ty.int 64) 5)],
                             inst := HInst.constLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 20) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 45)
                                       (Operand.var 62) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 46)
                                       (Operand.var 43) },
                           { dsts := [(63, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 45)
                                       (Operand.imm 256 0) },
                           { dsts := [(64, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 46)
                                       (Operand.imm 256 0) }],
                  term := HTerm.base (Term.jump 7) },
                { id := 7,
                  phis := [{ dst := 68,
                             ty := Ty.array (Ty.int 64) 5,
                             incoming := [(Operand.var 53, 0), (Operand.var 244, 24)] },
                           { dst := 70,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 18446744073709551615, 0),
                                          (Operand.var 379, 24)] }],
                  body := [{ dsts := [(71, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 46) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 47)
                                       (Operand.var 71) }],
                  term := HTerm.base (Term.jump 8) },
                { id := 8,
                  phis := [{ dst := 72,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 0, 7), (Operand.var 76, 9)] }],
                  body := [{ dsts := [(73, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 47)
                                       (Operand.var 72) },
                           { dsts := [(74, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 73) },
                           { dsts := [(75, Ty.int 1)],
                             inst := HInst.base (Inst.isZero (Operand.var 74)) }],
                  term := HTerm.base (Term.br (Operand.var 75) 9 10) },
                { id := 9,
                  phis := [],
                  body := [{ dsts := [(76, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 72)
                                         (Operand.imm 256 1)) },
                           { dsts := [(78, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 76)
                                         (Operand.imm 256 5)) }],
                  term := HTerm.base (Term.br (Operand.var 78) 8 25) },
                { id := 10,
                  phis := [],
                  body := [{ dsts := [(123, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 63) },
                           { dsts := [(124, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 64) },
                           { dsts := [(365, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 124)
                                         (Operand.imm 64 13835058055282163712)) },
                           { dsts := [(367, Ty.int 64)],
                             inst := HInst.base (Inst.ctz (Operand.var 365)) },
                           { dsts := [(369, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.var 367)
                                         (Operand.imm 64 1)) },
                           { dsts := [(373, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 70)
                                         (Operand.var 367)) },
                           { dsts := [(375, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 62)
                                         (Operand.var 367)) },
                           { dsts := [(377, Ty.int 1)],
                             inst := HInst.base (Inst.isZero (Operand.var 375)) }],
                  term := HTerm.base (Term.br (Operand.var 377) 12 13) },
                { id := 12,
                  phis := [{ dst := 383,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 1, 10), (Operand.var 351, 20)] },
                           { dst := 382,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 0, 10), (Operand.var 349, 20)] },
                           { dst := 381,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 369, 10), (Operand.var 370, 20)] },
                           { dst := 380,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 0, 10), (Operand.var 372, 20)] },
                           { dst := 379,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 373, 10), (Operand.var 374, 20)] }],
                  body := [{ dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 48)
                                       (Operand.var 68) },
                           { dsts := [(141, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 49)
                                       (Operand.var 141) },
                           { dsts := [(142, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(143, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(352, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 68) 4 },
                           { dsts := [(145, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 64 63)
                                         (Operand.var 352)) },
                           { dsts := [(353, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 141) 4 },
                           { dsts := [(147, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 64 63)
                                         (Operand.var 353)) },
                           { dsts := [(148, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 381)
                                         (Operand.var 145)) },
                           { dsts := [(149, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 380)
                                         (Operand.var 147)) },
                           { dsts := [(150, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 148)
                                         (Operand.var 149)) },
                           { dsts := [(151, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 382)
                                         (Operand.var 145)) },
                           { dsts := [(152, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 383)
                                         (Operand.var 147)) },
                           { dsts := [(153, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 151)
                                         (Operand.var 152)) },
                           { dsts := [(154, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 381)
                                         (Ty.int 128)) },
                           { dsts := [(155, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 68) 0 },
                           { dsts := [(156, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 155)
                                         (Ty.int 128)) },
                           { dsts := [(157, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 154)
                                         (Operand.var 156)) },
                           { dsts := [(158, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 380)
                                         (Ty.int 128)) },
                           { dsts := [(159, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 141) 0 },
                           { dsts := [(160, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 159)
                                         (Ty.int 128)) },
                           { dsts := [(161, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 158)
                                         (Operand.var 160)) },
                           { dsts := [(162, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 157)
                                         (Operand.var 161)) },
                           { dsts := [(163, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 382)
                                         (Ty.int 128)) },
                           { dsts := [(164, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 163)
                                         (Operand.var 156)) },
                           { dsts := [(165, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 383)
                                         (Ty.int 128)) },
                           { dsts := [(166, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 165)
                                         (Operand.var 160)) },
                           { dsts := [(167, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 164)
                                         (Operand.var 166)) },
                           { dsts := [(169, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 162)
                                         (Ty.int 64)) },
                           { dsts := [(171, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 167)
                                         (Ty.int 64)) },
                           { dsts := [(173, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.imm 64 4048164856291499127)
                                         (Operand.var 169)) },
                           { dsts := [(174, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 173)
                                         (Operand.var 150)) },
                           { dsts := [(175, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 174)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(176, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.imm 64 4048164856291499127)
                                         (Operand.var 171)) },
                           { dsts := [(177, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 176)
                                         (Operand.var 153)) },
                           { dsts := [(178, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 177)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(179, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 150)
                                         (Operand.var 175)) },
                           { dsts := [(180, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 153)
                                         (Operand.var 178)) },
                           { dsts := [(181, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 179)
                                         (Ty.int 128)) },
                           { dsts := [(183, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.imm 128 4332616871279656263)
                                         (Operand.var 181)) },
                           { dsts := [(184, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 162)
                                         (Operand.var 183)) },
                           { dsts := [(185, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 180)
                                         (Ty.int 128)) },
                           { dsts := [(186, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.imm 128 4332616871279656263)
                                         (Operand.var 185)) },
                           { dsts := [(187, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 167)
                                         (Operand.var 186)) },
                           { dsts := [(189, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 184)) },
                           { dsts := [(190, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 187)) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 142)
                                       (Operand.var 53) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 143)
                                       (Operand.var 53) }],
                  term := HTerm.base (Term.jump 21) },
                { id := 13,
                  phis := [{ dst := 362,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 123, 10), (Operand.var 322, 20)] },
                           { dst := 361,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 1, 10), (Operand.var 351, 20)] },
                           { dst := 360,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 0, 10), (Operand.var 349, 20)] },
                           { dst := 359,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 124, 10), (Operand.var 347, 20)] },
                           { dst := 358,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 367, 10), (Operand.var 368, 20)] },
                           { dst := 357,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 369, 10), (Operand.var 370, 20)] },
                           { dst := 356,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 0, 10), (Operand.var 372, 20)] },
                           { dst := 355,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 373, 10), (Operand.var 374, 20)] },
                           { dst := 354,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 375, 10), (Operand.var 376, 20)] }],
                  body := [{ dsts := [(308, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.slt)
                                         (Operand.var 355)
                                         (Operand.imm 64 0)) },
                           { dsts := [(309, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.var 358)
                                         (Operand.var 359)) }],
                  term := HTerm.base (Term.br (Operand.var 308) 14 15) },
                { id := 14,
                  phis := [],
                  body := [{ dsts := [(310, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 0)
                                         (Operand.var 355)) },
                           { dsts := [(311, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 0)
                                         (Operand.var 362)) },
                           { dsts := [(312, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 0)
                                         (Operand.var 357)) },
                           { dsts := [(313, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 0)
                                         (Operand.var 356)) }],
                  term := HTerm.base (Term.jump 15) },
                { id := 15,
                  phis := [{ dst := 316,
                             ty := Ty.int 1,
                             incoming := [(Operand.imm 1 0, 13), (Operand.imm 1 1, 14)] },
                           { dst := 317,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 313, 14), (Operand.var 361, 13)] },
                           { dst := 318,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 361, 14), (Operand.var 356, 13)] },
                           { dst := 319,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 312, 14), (Operand.var 360, 13)] },
                           { dst := 320,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 360, 14), (Operand.var 357, 13)] },
                           { dst := 321,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 311, 14), (Operand.var 309, 13)] },
                           { dst := 322,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 309, 14), (Operand.var 362, 13)] },
                           { dst := 324,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 63, 14), (Operand.imm 64 15, 13)] },
                           { dst := 325,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 310, 14), (Operand.var 355, 13)] }],
                  body := [{ dsts := [(326, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 325)
                                         (Operand.imm 64 1)) },
                           { dsts := [(327, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 326)
                                         (Operand.var 354)) }],
                  term := HTerm.base (Term.br (Operand.var 327) 17 16) },
                { id := 16, phis := [], body := [], term := HTerm.base (Term.jump 17) },
                { id := 17,
                  phis := [{ dst := 328,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 326, 15), (Operand.var 354, 16)] }],
                  body := [{ dsts := [(330, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 64)
                                         (Operand.var 328)) },
                           { dsts := [(331, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.var 330)
                                         (Operand.imm 64 18446744073709551615)) },
                           { dsts := [(332, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 331)
                                         (Operand.var 324)) }],
                  term := HTerm.base (Term.br (Operand.var 316) 18 19) },
                { id := 18,
                  phis := [],
                  body := [{ dsts := [(333, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 322)
                                         (Operand.var 321)) },
                           { dsts := [(334, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 322)
                                         (Operand.var 322)) },
                           { dsts := [(335, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 334)
                                         (Operand.imm 64 2)) },
                           { dsts := [(336, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 333)
                                         (Operand.var 335)) },
                           { dsts := [(337, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 336)
                                         (Operand.var 332)) }],
                  term := HTerm.base (Term.jump 20) },
                { id := 19,
                  phis := [],
                  body := [{ dsts := [(338, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 322)
                                         (Operand.imm 64 1)) },
                           { dsts := [(339, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 338)
                                         (Operand.imm 64 4)) },
                           { dsts := [(340, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 1)
                                         (Operand.var 339)) },
                           { dsts := [(341, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 322)
                                         (Operand.var 340)) },
                           { dsts := [(342, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 0)
                                         (Operand.var 341)) },
                           { dsts := [(343, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 342)
                                         (Operand.var 321)) },
                           { dsts := [(344, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 343)
                                         (Operand.var 332)) }],
                  term := HTerm.base (Term.jump 20) },
                { id := 20,
                  phis := [{ dst := 345,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 337, 18), (Operand.var 344, 19)] }],
                  body := [{ dsts := [(346, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 322)
                                         (Operand.var 345)) },
                           { dsts := [(347, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 321)
                                         (Operand.var 346)) },
                           { dsts := [(348, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 320)
                                         (Operand.var 345)) },
                           { dsts := [(349, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 319)
                                         (Operand.var 348)) },
                           { dsts := [(350, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 318)
                                         (Operand.var 345)) },
                           { dsts := [(351, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 317)
                                         (Operand.var 350)) },
                           { dsts := [(364, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.var 354)
                                         (Operand.imm 64 18446744073709551615)) },
                           { dsts := [(366, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 347)
                                         (Operand.var 364)) },
                           { dsts := [(368, Ty.int 64)],
                             inst := HInst.base (Inst.ctz (Operand.var 366)) },
                           { dsts := [(370, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.var 368)
                                         (Operand.var 320)) },
                           { dsts := [(372, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.var 368)
                                         (Operand.var 318)) },
                           { dsts := [(374, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 325)
                                         (Operand.var 368)) },
                           { dsts := [(376, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 354)
                                         (Operand.var 368)) },
                           { dsts := [(378, Ty.int 1)],
                             inst := HInst.base (Inst.isZero (Operand.var 376)) }],
                  term := HTerm.base (Term.br (Operand.var 378) 12 13) },
                { id := 21,
                  phis := [{ dst := 191,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 0, 12), (Operand.var 195, 21)] },
                           { dst := 193,
                             ty := Ty.int 128,
                             incoming := [(Operand.var 190, 12), (Operand.var 233, 21)] },
                           { dst := 194,
                             ty := Ty.int 128,
                             incoming := [(Operand.var 189, 12), (Operand.var 232, 21)] },
                           { dst := 195,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 1, 12), (Operand.var 234, 21)] }],
                  body := [{ dsts := [(196, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 48)
                                       (Operand.var 195) },
                           { dsts := [(197, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 196) },
                           { dsts := [(198, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 197)
                                         (Ty.int 128)) },
                           { dsts := [(199, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 154)
                                         (Operand.var 198)) },
                           { dsts := [(200, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 49)
                                       (Operand.var 195) },
                           { dsts := [(201, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 200) },
                           { dsts := [(202, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 201)
                                         (Ty.int 128)) },
                           { dsts := [(203, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 158)
                                         (Operand.var 202)) },
                           { dsts := [(204, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 199)
                                         (Operand.var 203)) },
                           { dsts := [(205, Ty.constRef (Ty.int 64))],
                             inst := HInst.constIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 20)
                                       (Operand.var 195) },
                           { dsts := [(206, Ty.int 64)],
                             inst := HInst.constLoad
                                       (Ty.int 64)
                                       (Operand.var 205) },
                           { dsts := [(207, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 206)
                                         (Ty.int 128)) },
                           { dsts := [(208, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 207)
                                         (Operand.var 181)) },
                           { dsts := [(209, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 204)
                                         (Operand.var 208)) },
                           { dsts := [(210, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 194)
                                         (Operand.var 209)) },
                           { dsts := [(211, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 196) },
                           { dsts := [(212, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 211)
                                         (Ty.int 128)) },
                           { dsts := [(213, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 163)
                                         (Operand.var 212)) },
                           { dsts := [(214, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 200) },
                           { dsts := [(215, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 214)
                                         (Ty.int 128)) },
                           { dsts := [(216, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 165)
                                         (Operand.var 215)) },
                           { dsts := [(217, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 213)
                                         (Operand.var 216)) },
                           { dsts := [(218, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 207)
                                         (Operand.var 185)) },
                           { dsts := [(219, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 217)
                                         (Operand.var 218)) },
                           { dsts := [(220, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 193)
                                         (Operand.var 219)) },
                           { dsts := [(221, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 210)
                                         (Ty.int 256)) },
                           { dsts := [(223, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 221)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(224, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 223)
                                         (Ty.int 64)) },
                           { dsts := [(225, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 220)
                                         (Ty.int 256)) },
                           { dsts := [(226, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 225)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(227, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 226)
                                         (Ty.int 64)) },
                           { dsts := [(228, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 224)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(229, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 142)
                                       (Operand.var 191) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 229)
                                       (Operand.var 228) },
                           { dsts := [(230, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 227)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(231, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 143)
                                       (Operand.var 191) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 231)
                                       (Operand.var 230) },
                           { dsts := [(232, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 210)) },
                           { dsts := [(233, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 220)) },
                           { dsts := [(234, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 195)
                                         (Operand.imm 256 1)) },
                           { dsts := [(235, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 234)
                                         (Operand.imm 256 5)) }],
                  term := HTerm.base (Term.br (Operand.var 235) 21 22) },
                { id := 22,
                  phis := [],
                  body := [{ dsts := [(236, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 232)
                                         (Ty.int 256)) },
                           { dsts := [(237, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 236)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(238, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 237)
                                         (Ty.int 64)) },
                           { dsts := [(239, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 142)
                                       (Operand.imm 256 4) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 239)
                                       (Operand.var 238) },
                           { dsts := [(240, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 233)
                                         (Ty.int 256)) },
                           { dsts := [(241, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 240)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(242, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 241)
                                         (Ty.int 64)) },
                           { dsts := [(243, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 143)
                                       (Operand.imm 256 4) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 243)
                                       (Operand.var 242) },
                           { dsts := [(244, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 142) },
                           { dsts := [(245, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 143) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.var 245) },
                           { dsts := [(246, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 45) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 50)
                                       (Operand.var 246) },
                           { dsts := [(247, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 46) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 51)
                                       (Operand.var 247) },
                           { dsts := [(248, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(249, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(250, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 246) 0 },
                           { dsts := [(251, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 250)
                                         (Ty.int 128)) },
                           { dsts := [(252, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 154)
                                         (Operand.var 251)) },
                           { dsts := [(253, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 247) 0 },
                           { dsts := [(254, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 253)
                                         (Ty.int 128)) },
                           { dsts := [(255, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 158)
                                         (Operand.var 254)) },
                           { dsts := [(256, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 252)
                                         (Operand.var 255)) },
                           { dsts := [(257, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 163)
                                         (Operand.var 251)) },
                           { dsts := [(258, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 165)
                                         (Operand.var 254)) },
                           { dsts := [(259, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 257)
                                         (Operand.var 258)) },
                           { dsts := [(260, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 256)) },
                           { dsts := [(261, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 259)) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 248)
                                       (Operand.var 53) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 249)
                                       (Operand.var 53) }],
                  term := HTerm.base (Term.jump 23) },
                { id := 23,
                  phis := [{ dst := 262,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 0, 22), (Operand.var 265, 23)] },
                           { dst := 263,
                             ty := Ty.int 128,
                             incoming := [(Operand.var 261, 22), (Operand.var 295, 23)] },
                           { dst := 264,
                             ty := Ty.int 128,
                             incoming := [(Operand.var 260, 22), (Operand.var 294, 23)] },
                           { dst := 265,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 1, 22), (Operand.var 296, 23)] }],
                  body := [{ dsts := [(266, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 50)
                                       (Operand.var 265) },
                           { dsts := [(267, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 266) },
                           { dsts := [(268, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 267)
                                         (Ty.int 128)) },
                           { dsts := [(269, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 154)
                                         (Operand.var 268)) },
                           { dsts := [(270, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 51)
                                       (Operand.var 265) },
                           { dsts := [(271, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 270) },
                           { dsts := [(272, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 271)
                                         (Ty.int 128)) },
                           { dsts := [(273, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 158)
                                         (Operand.var 272)) },
                           { dsts := [(274, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 269)
                                         (Operand.var 273)) },
                           { dsts := [(275, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 264)
                                         (Operand.var 274)) },
                           { dsts := [(276, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 266) },
                           { dsts := [(277, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 276)
                                         (Ty.int 128)) },
                           { dsts := [(278, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 163)
                                         (Operand.var 277)) },
                           { dsts := [(279, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 270) },
                           { dsts := [(280, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 279)
                                         (Ty.int 128)) },
                           { dsts := [(281, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 165)
                                         (Operand.var 280)) },
                           { dsts := [(282, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 278)
                                         (Operand.var 281)) },
                           { dsts := [(283, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 263)
                                         (Operand.var 282)) },
                           { dsts := [(284, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 275)
                                         (Ty.int 256)) },
                           { dsts := [(285, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 284)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(286, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 285)
                                         (Ty.int 64)) },
                           { dsts := [(287, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 283)
                                         (Ty.int 256)) },
                           { dsts := [(288, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 287)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(289, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 288)
                                         (Ty.int 64)) },
                           { dsts := [(290, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 286)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(291, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 248)
                                       (Operand.var 262) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 291)
                                       (Operand.var 290) },
                           { dsts := [(292, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 289)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(293, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 249)
                                       (Operand.var 262) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 293)
                                       (Operand.var 292) },
                           { dsts := [(294, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 275)) },
                           { dsts := [(295, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 283)) },
                           { dsts := [(296, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 265)
                                         (Operand.imm 256 1)) },
                           { dsts := [(297, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 296)
                                         (Operand.imm 256 5)) }],
                  term := HTerm.base (Term.br (Operand.var 297) 23 24) },
                { id := 24,
                  phis := [],
                  body := [{ dsts := [(298, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 294)
                                         (Ty.int 256)) },
                           { dsts := [(299, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 298)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(300, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 299)
                                         (Ty.int 64)) },
                           { dsts := [(301, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 248)
                                       (Operand.imm 256 4) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 301)
                                       (Operand.var 300) },
                           { dsts := [(302, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 295)
                                         (Ty.int 256)) },
                           { dsts := [(303, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 302)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(304, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 303)
                                         (Ty.int 64)) },
                           { dsts := [(305, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 249)
                                       (Operand.imm 256 4) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 305)
                                       (Operand.var 304) },
                           { dsts := [(306, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 248) },
                           { dsts := [(307, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 249) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 45)
                                       (Operand.var 306) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 46)
                                       (Operand.var 307) }],
                  term := HTerm.base (Term.jump 7) },
                { id := 25,
                  phis := [],
                  body := [{ dsts := [(79, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 45)
                                       (Operand.imm 256 4) },
                           { dsts := [(80, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 79) },
                           { dsts := [(81, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(82, Ty.array (Ty.int 64) 5)],
                             inst := HInst.base
                                       (Inst.call
                                         "add_if_negative"
                                         [Operand.var 68, Operand.var 20]) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 81)
                                       (Operand.var 82) },
                           { dsts := [(84, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 64 63)
                                         (Operand.var 80)) }],
                  term := HTerm.base (Term.jump 26) },
                { id := 26,
                  phis := [{ dst := 85,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 0, 25), (Operand.var 90, 26)] }],
                  body := [{ dsts := [(86, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 81)
                                       (Operand.var 85) },
                           { dsts := [(87, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 86) },
                           { dsts := [(88, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.xor)
                                         (Operand.var 87)
                                         (Operand.var 84)) },
                           { dsts := [(89, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 88)
                                         (Operand.var 84)) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 86)
                                       (Operand.var 89) },
                           { dsts := [(90, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 85)
                                         (Operand.imm 256 1)) },
                           { dsts := [(91, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 90)
                                         (Operand.imm 256 5)) }],
                  term := HTerm.base (Term.br (Operand.var 91) 26 27) },
                { id := 27,
                  phis := [],
                  body := [{ dsts := [(92, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 81) },
                           { dsts := [(93, Ty.array (Ty.int 64) 5)],
                             inst := HInst.base
                                       (Inst.call "carry" [Operand.var 92]) },
                           { dsts := [(94, Ty.array (Ty.int 64) 5)],
                             inst := HInst.base
                                       (Inst.call
                                         "add_if_negative"
                                         [Operand.var 93, Operand.var 20]) },
                           { dsts := [(95, Ty.array (Ty.int 64) 5)],
                             inst := HInst.base
                                       (Inst.call "carry" [Operand.var 94]) },
                           { dsts := [(96, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 95) 0 },
                           { dsts := [(97, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 95) 1 },
                           { dsts := [(98, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 95) 2 },
                           { dsts := [(99, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 95) 3 },
                           { dsts := [(100, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 95) 4 },
                           { dsts := [(101, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 62)
                                         (Operand.var 97)) },
                           { dsts := [(102, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 96)
                                         (Operand.var 101)) },
                           { dsts := [(103, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 2)
                                         (Operand.var 97)) },
                           { dsts := [(104, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 60)
                                         (Operand.var 98)) },
                           { dsts := [(105, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 103)
                                         (Operand.var 104)) },
                           { dsts := [(106, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 4)
                                         (Operand.var 98)) },
                           { dsts := [(107, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 58)
                                         (Operand.var 99)) },
                           { dsts := [(108, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 106)
                                         (Operand.var 107)) },
                           { dsts := [(109, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 6)
                                         (Operand.var 99)) },
                           { dsts := [(110, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 56)
                                         (Operand.var 100)) },
                           { dsts := [(111, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 109)
                                         (Operand.var 110)) },
                           { dsts := [(112, Ty.struct "layout_1")],
                             inst := HInst.aggMake
                                       (Ty.struct "layout_1")
                                       [AggArg.op (Operand.var 102),
                                        AggArg.op (Operand.var 105),
                                        AggArg.op (Operand.var 108),
                                        AggArg.op (Operand.var 111)] },
                           { dsts := [(121, Ty.struct "layout_1")],
                             inst := HInst.aggMake
                                       (Ty.struct "layout_1")
                                       [AggArg.op (Operand.imm 64 12812017116984455391),
                                        AggArg.op (Operand.imm 64 7129779742913871286),
                                        AggArg.op (Operand.imm 64 17257524443456604923),
                                        AggArg.op (Operand.imm 64 2377177743836652868)] },
                           { dsts := [(122, Ty.struct "layout_1")],
                             inst := HInst.base
                                       (Inst.call
                                         "mul__g6ad3"
                                         [Operand.var 112, Operand.var 121]) },
                           { dsts := [(14, Ty.struct "layout_1")],
                             inst := HInst.base
                                       (Inst.call
                                         "mul__g6ad3"
                                         [Operand.var 122, Operand.var 122]) },
                           { dsts := [(7, Ty.struct "layout_1")],
                             inst := HInst.extractConst (Operand.var 0) 0 },
                           { dsts := [(8, Ty.struct "layout_1")],
                             inst := HInst.base
                                       (Inst.call
                                         "mul__g6ad3"
                                         [Operand.var 7, Operand.var 14]) },
                           { dsts := [(9, Ty.struct "layout_1")],
                             inst := HInst.base
                                       (Inst.call
                                         "mul__g6ad3"
                                         [Operand.var 14, Operand.var 122]) },
                           { dsts := [(11, Ty.struct "layout_1")],
                             inst := HInst.extractConst (Operand.var 0) 1 },
                           { dsts := [(12, Ty.struct "layout_1")],
                             inst := HInst.base
                                       (Inst.call
                                         "mul__g6ad3"
                                         [Operand.var 11, Operand.var 9]) },
                           { dsts := [(13, Ty.struct "layout_12")],
                             inst := HInst.aggMake
                                       (Ty.struct "layout_12")
                                       [AggArg.op (Operand.var 8),
                                        AggArg.op (Operand.var 12)] }],
                  term := HTerm.base (Term.ret [Operand.var 13]) }] },
   { name := "add_if_negative",
     params := [(0, Ty.array (Ty.int 64) 5),
                (1, Ty.constRef (Ty.array (Ty.int 64) 5))],
     rets := [Ty.array (Ty.int 64) 5],
     blocks := [{ id := 0,
                  phis := [],
                  body := [{ dsts := [(2, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 2)
                                       (Operand.var 0) },
                           { dsts := [(52, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 0) 4 },
                           { dsts := [(14, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 64 63)
                                         (Operand.var 52)) }],
                  term := HTerm.base (Term.jump 3) },
                { id := 3,
                  phis := [{ dst := 45,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 0, 0), (Operand.var 39, 3)] }],
                  body := [{ dsts := [(22, Ty.constRef (Ty.int 64))],
                             inst := HInst.constIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 1)
                                       (Operand.var 45) },
                           { dsts := [(23, Ty.int 64)],
                             inst := HInst.constLoad (Ty.int 64) (Operand.var 22) },
                           { dsts := [(25, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 23)
                                         (Operand.var 14)) },
                           { dsts := [(29, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 2)
                                       (Operand.var 45) },
                           { dsts := [(30, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 29) },
                           { dsts := [(32, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 30)
                                         (Operand.var 25)) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 29)
                                       (Operand.var 32) },
                           { dsts := [(39, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 45)
                                         (Operand.imm 256 1)) },
                           { dsts := [(47, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 39)
                                         (Operand.imm 256 5)) }],
                  term := HTerm.base (Term.br (Operand.var 47) 3 4) },
                { id := 4,
                  phis := [],
                  body := [{ dsts := [(40, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 2) }],
                  term := HTerm.base (Term.ret [Operand.var 40]) }] },
   { name := "add_if_negative__constref_a1_g3",
     params := [(0, Ty.array (Ty.int 64) 5),
                (1, Ty.constRef (Ty.array (Ty.int 64) 5))],
     rets := [Ty.array (Ty.int 64) 5],
     blocks := [{ id := 0,
                  phis := [],
                  body := [{ dsts := [(53, Ty.constRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.constRef
                                       (Ty.array (Ty.int 64) 5)
                                       "$const_region_3" },
                           { dsts := [(2, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 2)
                                       (Operand.var 0) },
                           { dsts := [(52, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 0) 4 },
                           { dsts := [(14, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 64 63)
                                         (Operand.var 52)) }],
                  term := HTerm.base (Term.jump 3) },
                { id := 3,
                  phis := [{ dst := 45,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 0, 0), (Operand.var 39, 3)] }],
                  body := [{ dsts := [(22, Ty.constRef (Ty.int 64))],
                             inst := HInst.constIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 53)
                                       (Operand.var 45) },
                           { dsts := [(23, Ty.int 64)],
                             inst := HInst.constLoad (Ty.int 64) (Operand.var 22) },
                           { dsts := [(25, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 23)
                                         (Operand.var 14)) },
                           { dsts := [(29, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 2)
                                       (Operand.var 45) },
                           { dsts := [(30, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 29) },
                           { dsts := [(32, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 30)
                                         (Operand.var 25)) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 29)
                                       (Operand.var 32) },
                           { dsts := [(39, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 45)
                                         (Operand.imm 256 1)) },
                           { dsts := [(47, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 39)
                                         (Operand.imm 256 5)) }],
                  term := HTerm.base (Term.br (Operand.var 47) 3 4) },
                { id := 4,
                  phis := [],
                  body := [{ dsts := [(40, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 2) }],
                  term := HTerm.base (Term.ret [Operand.var 40]) }] }]

/-- `to_affine` after the step. -/
def exAfter : List HFunc :=
  [{ name := "to_affine",
     params := [(0, Ty.struct "layout_2")],
     rets := [Ty.struct "layout_12"],
     blocks := [{ id := 0,
                  phis := [],
                  body := [{ dsts := [(3, Ty.struct "layout_1")],
                             inst := HInst.extractConst (Operand.var 0) 2 },
                           { dsts := [(15, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 3) 0 },
                           { dsts := [(16, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 3) 1 },
                           { dsts := [(17, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 3) 2 },
                           { dsts := [(19, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 3) 3 },
                           { dsts := [(20, Ty.constRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.constRef
                                       (Ty.array (Ty.int 64) 5)
                                       "$const_region_3" },
                           { dsts := [(22, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 15)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(24, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 62)
                                         (Operand.var 15)) },
                           { dsts := [(26, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 2)
                                         (Operand.var 16)) },
                           { dsts := [(27, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 24)
                                         (Operand.var 26)) },
                           { dsts := [(28, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 27)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(30, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 60)
                                         (Operand.var 16)) },
                           { dsts := [(32, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 4)
                                         (Operand.var 17)) },
                           { dsts := [(33, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 30)
                                         (Operand.var 32)) },
                           { dsts := [(34, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 33)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(36, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 58)
                                         (Operand.var 17)) },
                           { dsts := [(38, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 6)
                                         (Operand.var 19)) },
                           { dsts := [(39, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 36)
                                         (Operand.var 38)) },
                           { dsts := [(40, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 39)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(42, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 56)
                                         (Operand.var 19)) },
                           { dsts := [(43, Ty.array (Ty.int 64) 5)],
                             inst := HInst.aggMake
                                       (Ty.array (Ty.int 64) 5)
                                       [AggArg.op (Operand.var 22),
                                        AggArg.op (Operand.var 28),
                                        AggArg.op (Operand.var 34),
                                        AggArg.op (Operand.var 40),
                                        AggArg.op (Operand.var 42)] },
                           { dsts := [(44, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(45, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(46, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(47, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(48, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(49, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(50, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(51, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(52, Ty.constRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.constRef
                                       (Ty.array (Ty.int 64) 5)
                                       "$const_region_1" },
                           { dsts := [(53, Ty.array (Ty.int 64) 5)],
                             inst := HInst.constLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 52) },
                           { dsts := [(54, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.imm 256 1) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 54)
                                       (Operand.imm 64 0) },
                           { dsts := [(56, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.imm 256 2) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 56)
                                       (Operand.imm 64 0) },
                           { dsts := [(57, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.imm 256 3) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 57)
                                       (Operand.imm 64 0) },
                           { dsts := [(59, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.imm 256 4) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 59)
                                       (Operand.imm 64 0) },
                           { dsts := [(60, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.imm 256 0) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 60)
                                       (Operand.imm 64 1) },
                           { dsts := [(62, Ty.array (Ty.int 64) 5)],
                             inst := HInst.constLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 20) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 45)
                                       (Operand.var 62) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 46)
                                       (Operand.var 43) },
                           { dsts := [(63, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 45)
                                       (Operand.imm 256 0) },
                           { dsts := [(64, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 46)
                                       (Operand.imm 256 0) }],
                  term := HTerm.base (Term.jump 7) },
                { id := 7,
                  phis := [{ dst := 68,
                             ty := Ty.array (Ty.int 64) 5,
                             incoming := [(Operand.var 53, 0), (Operand.var 244, 24)] },
                           { dst := 70,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 18446744073709551615, 0),
                                          (Operand.var 379, 24)] }],
                  body := [{ dsts := [(71, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 46) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 47)
                                       (Operand.var 71) }],
                  term := HTerm.base (Term.jump 8) },
                { id := 8,
                  phis := [{ dst := 72,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 0, 7), (Operand.var 76, 9)] }],
                  body := [{ dsts := [(73, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 47)
                                       (Operand.var 72) },
                           { dsts := [(74, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 73) },
                           { dsts := [(75, Ty.int 1)],
                             inst := HInst.base (Inst.isZero (Operand.var 74)) }],
                  term := HTerm.base (Term.br (Operand.var 75) 9 10) },
                { id := 9,
                  phis := [],
                  body := [{ dsts := [(76, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 72)
                                         (Operand.imm 256 1)) },
                           { dsts := [(78, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 76)
                                         (Operand.imm 256 5)) }],
                  term := HTerm.base (Term.br (Operand.var 78) 8 25) },
                { id := 10,
                  phis := [],
                  body := [{ dsts := [(123, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 63) },
                           { dsts := [(124, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 64) },
                           { dsts := [(365, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 124)
                                         (Operand.imm 64 13835058055282163712)) },
                           { dsts := [(367, Ty.int 64)],
                             inst := HInst.base (Inst.ctz (Operand.var 365)) },
                           { dsts := [(369, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.var 367)
                                         (Operand.imm 64 1)) },
                           { dsts := [(373, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 70)
                                         (Operand.var 367)) },
                           { dsts := [(375, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 62)
                                         (Operand.var 367)) },
                           { dsts := [(377, Ty.int 1)],
                             inst := HInst.base (Inst.isZero (Operand.var 375)) }],
                  term := HTerm.base (Term.br (Operand.var 377) 12 13) },
                { id := 12,
                  phis := [{ dst := 383,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 1, 10), (Operand.var 351, 20)] },
                           { dst := 382,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 0, 10), (Operand.var 349, 20)] },
                           { dst := 381,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 369, 10), (Operand.var 370, 20)] },
                           { dst := 380,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 0, 10), (Operand.var 372, 20)] },
                           { dst := 379,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 373, 10), (Operand.var 374, 20)] }],
                  body := [{ dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 48)
                                       (Operand.var 68) },
                           { dsts := [(141, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 49)
                                       (Operand.var 141) },
                           { dsts := [(142, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(143, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(352, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 68) 4 },
                           { dsts := [(145, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 64 63)
                                         (Operand.var 352)) },
                           { dsts := [(353, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 141) 4 },
                           { dsts := [(147, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 64 63)
                                         (Operand.var 353)) },
                           { dsts := [(148, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 381)
                                         (Operand.var 145)) },
                           { dsts := [(149, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 380)
                                         (Operand.var 147)) },
                           { dsts := [(150, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 148)
                                         (Operand.var 149)) },
                           { dsts := [(151, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 382)
                                         (Operand.var 145)) },
                           { dsts := [(152, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 383)
                                         (Operand.var 147)) },
                           { dsts := [(153, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 151)
                                         (Operand.var 152)) },
                           { dsts := [(154, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 381)
                                         (Ty.int 128)) },
                           { dsts := [(155, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 68) 0 },
                           { dsts := [(156, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 155)
                                         (Ty.int 128)) },
                           { dsts := [(157, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 154)
                                         (Operand.var 156)) },
                           { dsts := [(158, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 380)
                                         (Ty.int 128)) },
                           { dsts := [(159, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 141) 0 },
                           { dsts := [(160, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 159)
                                         (Ty.int 128)) },
                           { dsts := [(161, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 158)
                                         (Operand.var 160)) },
                           { dsts := [(162, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 157)
                                         (Operand.var 161)) },
                           { dsts := [(163, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 382)
                                         (Ty.int 128)) },
                           { dsts := [(164, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 163)
                                         (Operand.var 156)) },
                           { dsts := [(165, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 383)
                                         (Ty.int 128)) },
                           { dsts := [(166, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 165)
                                         (Operand.var 160)) },
                           { dsts := [(167, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 164)
                                         (Operand.var 166)) },
                           { dsts := [(169, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 162)
                                         (Ty.int 64)) },
                           { dsts := [(171, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 167)
                                         (Ty.int 64)) },
                           { dsts := [(173, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.imm 64 4048164856291499127)
                                         (Operand.var 169)) },
                           { dsts := [(174, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 173)
                                         (Operand.var 150)) },
                           { dsts := [(175, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 174)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(176, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.imm 64 4048164856291499127)
                                         (Operand.var 171)) },
                           { dsts := [(177, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 176)
                                         (Operand.var 153)) },
                           { dsts := [(178, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 177)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(179, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 150)
                                         (Operand.var 175)) },
                           { dsts := [(180, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 153)
                                         (Operand.var 178)) },
                           { dsts := [(181, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 179)
                                         (Ty.int 128)) },
                           { dsts := [(183, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.imm 128 4332616871279656263)
                                         (Operand.var 181)) },
                           { dsts := [(184, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 162)
                                         (Operand.var 183)) },
                           { dsts := [(185, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 180)
                                         (Ty.int 128)) },
                           { dsts := [(186, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.imm 128 4332616871279656263)
                                         (Operand.var 185)) },
                           { dsts := [(187, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 167)
                                         (Operand.var 186)) },
                           { dsts := [(189, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 184)) },
                           { dsts := [(190, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 187)) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 142)
                                       (Operand.var 53) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 143)
                                       (Operand.var 53) }],
                  term := HTerm.base (Term.jump 21) },
                { id := 13,
                  phis := [{ dst := 362,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 123, 10), (Operand.var 322, 20)] },
                           { dst := 361,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 1, 10), (Operand.var 351, 20)] },
                           { dst := 360,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 0, 10), (Operand.var 349, 20)] },
                           { dst := 359,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 124, 10), (Operand.var 347, 20)] },
                           { dst := 358,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 367, 10), (Operand.var 368, 20)] },
                           { dst := 357,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 369, 10), (Operand.var 370, 20)] },
                           { dst := 356,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 0, 10), (Operand.var 372, 20)] },
                           { dst := 355,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 373, 10), (Operand.var 374, 20)] },
                           { dst := 354,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 375, 10), (Operand.var 376, 20)] }],
                  body := [{ dsts := [(308, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.slt)
                                         (Operand.var 355)
                                         (Operand.imm 64 0)) },
                           { dsts := [(309, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.var 358)
                                         (Operand.var 359)) }],
                  term := HTerm.base (Term.br (Operand.var 308) 14 15) },
                { id := 14,
                  phis := [],
                  body := [{ dsts := [(310, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 0)
                                         (Operand.var 355)) },
                           { dsts := [(311, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 0)
                                         (Operand.var 362)) },
                           { dsts := [(312, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 0)
                                         (Operand.var 357)) },
                           { dsts := [(313, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 0)
                                         (Operand.var 356)) }],
                  term := HTerm.base (Term.jump 15) },
                { id := 15,
                  phis := [{ dst := 316,
                             ty := Ty.int 1,
                             incoming := [(Operand.imm 1 0, 13), (Operand.imm 1 1, 14)] },
                           { dst := 317,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 313, 14), (Operand.var 361, 13)] },
                           { dst := 318,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 361, 14), (Operand.var 356, 13)] },
                           { dst := 319,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 312, 14), (Operand.var 360, 13)] },
                           { dst := 320,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 360, 14), (Operand.var 357, 13)] },
                           { dst := 321,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 311, 14), (Operand.var 309, 13)] },
                           { dst := 322,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 309, 14), (Operand.var 362, 13)] },
                           { dst := 324,
                             ty := Ty.int 64,
                             incoming := [(Operand.imm 64 63, 14), (Operand.imm 64 15, 13)] },
                           { dst := 325,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 310, 14), (Operand.var 355, 13)] }],
                  body := [{ dsts := [(326, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 325)
                                         (Operand.imm 64 1)) },
                           { dsts := [(327, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 326)
                                         (Operand.var 354)) }],
                  term := HTerm.base (Term.br (Operand.var 327) 17 16) },
                { id := 16, phis := [], body := [], term := HTerm.base (Term.jump 17) },
                { id := 17,
                  phis := [{ dst := 328,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 326, 15), (Operand.var 354, 16)] }],
                  body := [{ dsts := [(330, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 64)
                                         (Operand.var 328)) },
                           { dsts := [(331, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.var 330)
                                         (Operand.imm 64 18446744073709551615)) },
                           { dsts := [(332, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 331)
                                         (Operand.var 324)) }],
                  term := HTerm.base (Term.br (Operand.var 316) 18 19) },
                { id := 18,
                  phis := [],
                  body := [{ dsts := [(333, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 322)
                                         (Operand.var 321)) },
                           { dsts := [(334, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 322)
                                         (Operand.var 322)) },
                           { dsts := [(335, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 334)
                                         (Operand.imm 64 2)) },
                           { dsts := [(336, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 333)
                                         (Operand.var 335)) },
                           { dsts := [(337, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 336)
                                         (Operand.var 332)) }],
                  term := HTerm.base (Term.jump 20) },
                { id := 19,
                  phis := [],
                  body := [{ dsts := [(338, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 322)
                                         (Operand.imm 64 1)) },
                           { dsts := [(339, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 338)
                                         (Operand.imm 64 4)) },
                           { dsts := [(340, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 1)
                                         (Operand.var 339)) },
                           { dsts := [(341, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 322)
                                         (Operand.var 340)) },
                           { dsts := [(342, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.imm 64 0)
                                         (Operand.var 341)) },
                           { dsts := [(343, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 342)
                                         (Operand.var 321)) },
                           { dsts := [(344, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 343)
                                         (Operand.var 332)) }],
                  term := HTerm.base (Term.jump 20) },
                { id := 20,
                  phis := [{ dst := 345,
                             ty := Ty.int 64,
                             incoming := [(Operand.var 337, 18), (Operand.var 344, 19)] }],
                  body := [{ dsts := [(346, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 322)
                                         (Operand.var 345)) },
                           { dsts := [(347, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 321)
                                         (Operand.var 346)) },
                           { dsts := [(348, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 320)
                                         (Operand.var 345)) },
                           { dsts := [(349, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 319)
                                         (Operand.var 348)) },
                           { dsts := [(350, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 318)
                                         (Operand.var 345)) },
                           { dsts := [(351, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 317)
                                         (Operand.var 350)) },
                           { dsts := [(364, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.var 354)
                                         (Operand.imm 64 18446744073709551615)) },
                           { dsts := [(366, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 347)
                                         (Operand.var 364)) },
                           { dsts := [(368, Ty.int 64)],
                             inst := HInst.base (Inst.ctz (Operand.var 366)) },
                           { dsts := [(370, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.var 368)
                                         (Operand.var 320)) },
                           { dsts := [(372, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.var 368)
                                         (Operand.var 318)) },
                           { dsts := [(374, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 325)
                                         (Operand.var 368)) },
                           { dsts := [(376, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 354)
                                         (Operand.var 368)) },
                           { dsts := [(378, Ty.int 1)],
                             inst := HInst.base (Inst.isZero (Operand.var 376)) }],
                  term := HTerm.base (Term.br (Operand.var 378) 12 13) },
                { id := 21,
                  phis := [{ dst := 191,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 0, 12), (Operand.var 195, 21)] },
                           { dst := 193,
                             ty := Ty.int 128,
                             incoming := [(Operand.var 190, 12), (Operand.var 233, 21)] },
                           { dst := 194,
                             ty := Ty.int 128,
                             incoming := [(Operand.var 189, 12), (Operand.var 232, 21)] },
                           { dst := 195,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 1, 12), (Operand.var 234, 21)] }],
                  body := [{ dsts := [(196, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 48)
                                       (Operand.var 195) },
                           { dsts := [(197, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 196) },
                           { dsts := [(198, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 197)
                                         (Ty.int 128)) },
                           { dsts := [(199, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 154)
                                         (Operand.var 198)) },
                           { dsts := [(200, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 49)
                                       (Operand.var 195) },
                           { dsts := [(201, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 200) },
                           { dsts := [(202, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 201)
                                         (Ty.int 128)) },
                           { dsts := [(203, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 158)
                                         (Operand.var 202)) },
                           { dsts := [(204, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 199)
                                         (Operand.var 203)) },
                           { dsts := [(205, Ty.constRef (Ty.int 64))],
                             inst := HInst.constIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 20)
                                       (Operand.var 195) },
                           { dsts := [(206, Ty.int 64)],
                             inst := HInst.constLoad
                                       (Ty.int 64)
                                       (Operand.var 205) },
                           { dsts := [(207, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 206)
                                         (Ty.int 128)) },
                           { dsts := [(208, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 207)
                                         (Operand.var 181)) },
                           { dsts := [(209, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 204)
                                         (Operand.var 208)) },
                           { dsts := [(210, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 194)
                                         (Operand.var 209)) },
                           { dsts := [(211, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 196) },
                           { dsts := [(212, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 211)
                                         (Ty.int 128)) },
                           { dsts := [(213, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 163)
                                         (Operand.var 212)) },
                           { dsts := [(214, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 200) },
                           { dsts := [(215, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 214)
                                         (Ty.int 128)) },
                           { dsts := [(216, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 165)
                                         (Operand.var 215)) },
                           { dsts := [(217, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 213)
                                         (Operand.var 216)) },
                           { dsts := [(218, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 207)
                                         (Operand.var 185)) },
                           { dsts := [(219, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 217)
                                         (Operand.var 218)) },
                           { dsts := [(220, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 193)
                                         (Operand.var 219)) },
                           { dsts := [(221, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 210)
                                         (Ty.int 256)) },
                           { dsts := [(223, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 221)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(224, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 223)
                                         (Ty.int 64)) },
                           { dsts := [(225, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 220)
                                         (Ty.int 256)) },
                           { dsts := [(226, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 225)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(227, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 226)
                                         (Ty.int 64)) },
                           { dsts := [(228, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 224)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(229, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 142)
                                       (Operand.var 191) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 229)
                                       (Operand.var 228) },
                           { dsts := [(230, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 227)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(231, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 143)
                                       (Operand.var 191) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 231)
                                       (Operand.var 230) },
                           { dsts := [(232, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 210)) },
                           { dsts := [(233, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 220)) },
                           { dsts := [(234, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 195)
                                         (Operand.imm 256 1)) },
                           { dsts := [(235, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 234)
                                         (Operand.imm 256 5)) }],
                  term := HTerm.base (Term.br (Operand.var 235) 21 22) },
                { id := 22,
                  phis := [],
                  body := [{ dsts := [(236, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 232)
                                         (Ty.int 256)) },
                           { dsts := [(237, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 236)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(238, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 237)
                                         (Ty.int 64)) },
                           { dsts := [(239, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 142)
                                       (Operand.imm 256 4) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 239)
                                       (Operand.var 238) },
                           { dsts := [(240, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 233)
                                         (Ty.int 256)) },
                           { dsts := [(241, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 240)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(242, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 241)
                                         (Ty.int 64)) },
                           { dsts := [(243, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 143)
                                       (Operand.imm 256 4) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 243)
                                       (Operand.var 242) },
                           { dsts := [(244, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 142) },
                           { dsts := [(245, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 143) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 44)
                                       (Operand.var 245) },
                           { dsts := [(246, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 45) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 50)
                                       (Operand.var 246) },
                           { dsts := [(247, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 46) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 51)
                                       (Operand.var 247) },
                           { dsts := [(248, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(249, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(250, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 246) 0 },
                           { dsts := [(251, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 250)
                                         (Ty.int 128)) },
                           { dsts := [(252, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 154)
                                         (Operand.var 251)) },
                           { dsts := [(253, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 247) 0 },
                           { dsts := [(254, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 253)
                                         (Ty.int 128)) },
                           { dsts := [(255, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 158)
                                         (Operand.var 254)) },
                           { dsts := [(256, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 252)
                                         (Operand.var 255)) },
                           { dsts := [(257, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 163)
                                         (Operand.var 251)) },
                           { dsts := [(258, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 165)
                                         (Operand.var 254)) },
                           { dsts := [(259, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 257)
                                         (Operand.var 258)) },
                           { dsts := [(260, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 256)) },
                           { dsts := [(261, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 259)) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 248)
                                       (Operand.var 53) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 249)
                                       (Operand.var 53) }],
                  term := HTerm.base (Term.jump 23) },
                { id := 23,
                  phis := [{ dst := 262,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 0, 22), (Operand.var 265, 23)] },
                           { dst := 263,
                             ty := Ty.int 128,
                             incoming := [(Operand.var 261, 22), (Operand.var 295, 23)] },
                           { dst := 264,
                             ty := Ty.int 128,
                             incoming := [(Operand.var 260, 22), (Operand.var 294, 23)] },
                           { dst := 265,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 1, 22), (Operand.var 296, 23)] }],
                  body := [{ dsts := [(266, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 50)
                                       (Operand.var 265) },
                           { dsts := [(267, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 266) },
                           { dsts := [(268, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 267)
                                         (Ty.int 128)) },
                           { dsts := [(269, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 154)
                                         (Operand.var 268)) },
                           { dsts := [(270, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 51)
                                       (Operand.var 265) },
                           { dsts := [(271, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 270) },
                           { dsts := [(272, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 271)
                                         (Ty.int 128)) },
                           { dsts := [(273, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 158)
                                         (Operand.var 272)) },
                           { dsts := [(274, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 269)
                                         (Operand.var 273)) },
                           { dsts := [(275, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 264)
                                         (Operand.var 274)) },
                           { dsts := [(276, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 266) },
                           { dsts := [(277, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 276)
                                         (Ty.int 128)) },
                           { dsts := [(278, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 163)
                                         (Operand.var 277)) },
                           { dsts := [(279, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 270) },
                           { dsts := [(280, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 279)
                                         (Ty.int 128)) },
                           { dsts := [(281, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.mul)
                                         (Operand.var 165)
                                         (Operand.var 280)) },
                           { dsts := [(282, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 278)
                                         (Operand.var 281)) },
                           { dsts := [(283, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 263)
                                         (Operand.var 282)) },
                           { dsts := [(284, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 275)
                                         (Ty.int 256)) },
                           { dsts := [(285, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 284)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(286, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 285)
                                         (Ty.int 64)) },
                           { dsts := [(287, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 283)
                                         (Ty.int 256)) },
                           { dsts := [(288, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 287)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(289, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 288)
                                         (Ty.int 64)) },
                           { dsts := [(290, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 286)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(291, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 248)
                                       (Operand.var 262) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 291)
                                       (Operand.var 290) },
                           { dsts := [(292, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 289)
                                         (Operand.imm 64 4611686018427387903)) },
                           { dsts := [(293, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 249)
                                       (Operand.var 262) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 293)
                                       (Operand.var 292) },
                           { dsts := [(294, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 275)) },
                           { dsts := [(295, Ty.int 128)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 128 62)
                                         (Operand.var 283)) },
                           { dsts := [(296, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 265)
                                         (Operand.imm 256 1)) },
                           { dsts := [(297, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 296)
                                         (Operand.imm 256 5)) }],
                  term := HTerm.base (Term.br (Operand.var 297) 23 24) },
                { id := 24,
                  phis := [],
                  body := [{ dsts := [(298, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 294)
                                         (Ty.int 256)) },
                           { dsts := [(299, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 298)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(300, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 299)
                                         (Ty.int 64)) },
                           { dsts := [(301, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 248)
                                       (Operand.imm 256 4) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 301)
                                       (Operand.var 300) },
                           { dsts := [(302, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.sext)
                                         (Operand.var 295)
                                         (Ty.int 256)) },
                           { dsts := [(303, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.and)
                                         (Operand.var 302)
                                         (Operand.imm 256 18446744073709551615)) },
                           { dsts := [(304, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.cast
                                         (CastOp.trunc)
                                         (Operand.var 303)
                                         (Ty.int 64)) },
                           { dsts := [(305, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 249)
                                       (Operand.imm 256 4) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 305)
                                       (Operand.var 304) },
                           { dsts := [(306, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 248) },
                           { dsts := [(307, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 249) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 45)
                                       (Operand.var 306) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 46)
                                       (Operand.var 307) }],
                  term := HTerm.base (Term.jump 7) },
                { id := 25,
                  phis := [],
                  body := [{ dsts := [(79, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 45)
                                       (Operand.imm 256 4) },
                           { dsts := [(80, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 79) },
                           { dsts := [(81, Ty.objRef (Ty.array (Ty.int 64) 5))],
                             inst := HInst.objAlloc (Ty.array (Ty.int 64) 5) },
                           { dsts := [(82, Ty.array (Ty.int 64) 5)],
                             inst := HInst.base
                                       (Inst.call
                                         "add_if_negative__constref_a1_g3"
                                         [Operand.var 68, Operand.var 20]) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 81)
                                       (Operand.var 82) },
                           { dsts := [(84, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sar)
                                         (Operand.imm 64 63)
                                         (Operand.var 80)) }],
                  term := HTerm.base (Term.jump 26) },
                { id := 26,
                  phis := [{ dst := 85,
                             ty := Ty.int 256,
                             incoming := [(Operand.imm 256 0, 25), (Operand.var 90, 26)] }],
                  body := [{ dsts := [(86, Ty.objRef (Ty.int 64))],
                             inst := HInst.objIndex
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 81)
                                       (Operand.var 85) },
                           { dsts := [(87, Ty.int 64)],
                             inst := HInst.objLoad (Ty.int 64) (Operand.var 86) },
                           { dsts := [(88, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.xor)
                                         (Operand.var 87)
                                         (Operand.var 84)) },
                           { dsts := [(89, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.sub)
                                         (Operand.var 88)
                                         (Operand.var 84)) },
                           { dsts := [],
                             inst := HInst.objStore
                                       (Ty.int 64)
                                       (Operand.var 86)
                                       (Operand.var 89) },
                           { dsts := [(90, Ty.int 256)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.add)
                                         (Operand.var 85)
                                         (Operand.imm 256 1)) },
                           { dsts := [(91, Ty.int 1)],
                             inst := HInst.base
                                       (Inst.cmp
                                         (CmpOp.lt)
                                         (Operand.var 90)
                                         (Operand.imm 256 5)) }],
                  term := HTerm.base (Term.br (Operand.var 91) 26 27) },
                { id := 27,
                  phis := [],
                  body := [{ dsts := [(92, Ty.array (Ty.int 64) 5)],
                             inst := HInst.objLoad
                                       (Ty.array (Ty.int 64) 5)
                                       (Operand.var 81) },
                           { dsts := [(93, Ty.array (Ty.int 64) 5)],
                             inst := HInst.base
                                       (Inst.call "carry" [Operand.var 92]) },
                           { dsts := [(94, Ty.array (Ty.int 64) 5)],
                             inst := HInst.base
                                       (Inst.call
                                         "add_if_negative__constref_a1_g3"
                                         [Operand.var 93, Operand.var 20]) },
                           { dsts := [(95, Ty.array (Ty.int 64) 5)],
                             inst := HInst.base
                                       (Inst.call "carry" [Operand.var 94]) },
                           { dsts := [(96, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 95) 0 },
                           { dsts := [(97, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 95) 1 },
                           { dsts := [(98, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 95) 2 },
                           { dsts := [(99, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 95) 3 },
                           { dsts := [(100, Ty.int 64)],
                             inst := HInst.extractConst (Operand.var 95) 4 },
                           { dsts := [(101, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 62)
                                         (Operand.var 97)) },
                           { dsts := [(102, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 96)
                                         (Operand.var 101)) },
                           { dsts := [(103, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 2)
                                         (Operand.var 97)) },
                           { dsts := [(104, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 60)
                                         (Operand.var 98)) },
                           { dsts := [(105, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 103)
                                         (Operand.var 104)) },
                           { dsts := [(106, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 4)
                                         (Operand.var 98)) },
                           { dsts := [(107, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 58)
                                         (Operand.var 99)) },
                           { dsts := [(108, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 106)
                                         (Operand.var 107)) },
                           { dsts := [(109, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shr)
                                         (Operand.imm 64 6)
                                         (Operand.var 99)) },
                           { dsts := [(110, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.shl)
                                         (Operand.imm 64 56)
                                         (Operand.var 100)) },
                           { dsts := [(111, Ty.int 64)],
                             inst := HInst.base
                                       (Inst.bin
                                         (BinOp.or)
                                         (Operand.var 109)
                                         (Operand.var 110)) },
                           { dsts := [(112, Ty.struct "layout_1")],
                             inst := HInst.aggMake
                                       (Ty.struct "layout_1")
                                       [AggArg.op (Operand.var 102),
                                        AggArg.op (Operand.var 105),
                                        AggArg.op (Operand.var 108),
                                        AggArg.op (Operand.var 111)] },
                           { dsts := [(121, Ty.struct "layout_1")],
                             inst := HInst.aggMake
                                       (Ty.struct "layout_1")
                                       [AggArg.op (Operand.imm 64 12812017116984455391),
                                        AggArg.op (Operand.imm 64 7129779742913871286),
                                        AggArg.op (Operand.imm 64 17257524443456604923),
                                        AggArg.op (Operand.imm 64 2377177743836652868)] },
                           { dsts := [(122, Ty.struct "layout_1")],
                             inst := HInst.base
                                       (Inst.call
                                         "mul__g6ad3"
                                         [Operand.var 112, Operand.var 121]) },
                           { dsts := [(14, Ty.struct "layout_1")],
                             inst := HInst.base
                                       (Inst.call
                                         "mul__g6ad3"
                                         [Operand.var 122, Operand.var 122]) },
                           { dsts := [(7, Ty.struct "layout_1")],
                             inst := HInst.extractConst (Operand.var 0) 0 },
                           { dsts := [(8, Ty.struct "layout_1")],
                             inst := HInst.base
                                       (Inst.call
                                         "mul__g6ad3"
                                         [Operand.var 7, Operand.var 14]) },
                           { dsts := [(9, Ty.struct "layout_1")],
                             inst := HInst.base
                                       (Inst.call
                                         "mul__g6ad3"
                                         [Operand.var 14, Operand.var 122]) },
                           { dsts := [(11, Ty.struct "layout_1")],
                             inst := HInst.extractConst (Operand.var 0) 1 },
                           { dsts := [(12, Ty.struct "layout_1")],
                             inst := HInst.base
                                       (Inst.call
                                         "mul__g6ad3"
                                         [Operand.var 11, Operand.var 9]) },
                           { dsts := [(13, Ty.struct "layout_12")],
                             inst := HInst.aggMake
                                       (Ty.struct "layout_12")
                                       [AggArg.op (Operand.var 8),
                                        AggArg.op (Operand.var 12)] }],
                  term := HTerm.base (Term.ret [Operand.var 13]) }] }]

def exCallerBefore : HFunc := exBefore.getD 0 default

def exSec : HSection :=
  { module := { structs := [], funcs := [exAfter.getD 0 default, exBefore.getD 1 default, exBefore.getD 2 default],
                fixedLimit := none, globals := [] }, entry := "to_affine", symbols := [] }

def exClone : Clone.Fn := ⟨"add_if_negative__constref_a1_g3", "add_if_negative", 1⟩

theorem ex_check : ConstRef.secCheck exSec [exClone] [exCallerBefore] = true := by decide +kernel

theorem ex_refines : H.SecRefines (Clone.removeFuncs (exSec.update [exCallerBefore]) [exClone]) exSec :=
  ConstRef.secCheck_sound ex_check

-- the caller not listed: it calls a clone, and is not a caller of the step
theorem ex_unlisted : ConstRef.secCheck exSec [exClone] [] = false := by decide +kernel
-- the clone named as the original
theorem ex_named : ConstRef.secCheck exSec [⟨"add_if_negative", "add_if_negative", 1⟩] [exCallerBefore] = false := by
  decide +kernel
-- the clone of another parameter
theorem ex_param : ConstRef.secCheck exSec [⟨"add_if_negative__constref_a1_g3", "add_if_negative", 0⟩] [exCallerBefore] = false := by
  decide +kernel
-- the clone as the entry
theorem ex_entry : ConstRef.secCheck { exSec with entry := "add_if_negative__constref_a1_g3" } [exClone] [exCallerBefore] = false := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.ConstRef.Kernel
