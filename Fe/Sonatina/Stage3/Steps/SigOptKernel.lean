import Fe.Sonatina.Stage3.Steps.SigOptSound

/-!
# Real signature steps, checked by the kernel (`s3/sigopt`)

Five steps of corpus v20 at `-O1`, as the handover reader reads their functions, and `secCheckUpdate` decided by the kernel on each
(the section of a step is the functions it lists and the callers it leaves unlisted; the entry is the root function):

* `e1`: `uniform_const_arg` of `feproofs/O1/Case44Bank` (place 27): the parameter of `credit` that every call passes `0.i256` is
  read as the immediate; the caller `contract_runtime_root_Case44Bank` is unlisted and passes the immediate;
* `e2`: `dead_arg_elim` of the same sidecar (place 28): `credit` drops that parameter and its caller drops the argument;
* `e3`: `dead_arg_elim` of `top265/long_string_literals/Texts` (place 28): `revert_error` and `encode_error` each drop a parameter,
  the caller `contract_recv_abi_Texts_2` an immediate and the callee's caller a variable;
* `e4`: `dead_ret_elim` of the same sidecar (place 30): `encode_error` drops its third result, which it returns as it does the
  second, and `revert_error` the result it binds;
* `e5`: `forwarded_ret_elim` of `top265/immutable_aggregate_forwarding/Snapshot` (place 29): `prepare` returns its parameter and the
  two functions that call it use their own argument.

Each `*_check` is the check decided by the kernel; each `*_refines` is what `secCheckUpdate_sound` gives from it, with no hypothesis
but that decision; `e2_objRefines` the same for an object; the examples at the end are mutants the kernel refuses.
-/

namespace Fe.Sonatina.Stage3.Place.SigOpt.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def e1Pre : List HFunc :=
    [{ name := "credit",
       params := [(0, Fe.Sonatina.Ty.int 256), (72, Fe.Sonatina.Ty.int 256), (2, Fe.Sonatina.Ty.int 256)],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(64, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                             { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 64)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 65)
                                           (Fe.Sonatina.Operand.var 72)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(26, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 65)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 26)
                                           (Fe.Sonatina.Operand.var 0)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.keccak256)
                                           [Fe.Sonatina.Operand.var 65, Fe.Sonatina.Operand.imm 256 64]) },
                             { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 35]) },
                             { dsts := [(74, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 9)
                                           (Fe.Sonatina.Operand.var 2)) },
                             { dsts := [(75, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 74)
                                           (Fe.Sonatina.Operand.var 9)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 75) 2 115) },
                  { id := 2,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 17) },
                  { id := 115,
                    phis := [],
                    body := [{ dsts := [(68, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                             { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 68)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 69)
                                           (Fe.Sonatina.Operand.var 72)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(44, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 69)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 44)
                                           (Fe.Sonatina.Operand.var 0)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(52, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.keccak256)
                                           [Fe.Sonatina.Operand.var 69, Fe.Sonatina.Operand.imm 256 64]) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.sstore)
                                           [Fe.Sonatina.Operand.var 52, Fe.Sonatina.Operand.var 74]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }]

def e1Post : List HFunc :=
    [{ name := "contract_runtime_root_Case44Bank",
       params := [],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(1, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                             { dsts := [(2, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 1)
                                           (Fe.Sonatina.Operand.imm 256 4)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2) 3 2) },
                  { id := 2,
                    phis := [],
                    body := [{ dsts := [(4, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.calldataLoad)
                                           [Fe.Sonatina.Operand.imm 256 0]) },
                             { dsts := [(6, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.shr)
                                           (Fe.Sonatina.Operand.imm 256 224)
                                           (Fe.Sonatina.Operand.var 4)) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.brTable
                                (Fe.Sonatina.Operand.var 6)
                                (some 3)
                                [(Fe.Sonatina.Operand.imm 256 1, 6)]) },
                  { id := 3,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 6,
                    phis := [],
                    body := [{ dsts := [(11, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                             { dsts := [(12, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 11)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 12) 8 7) },
                  { id := 7,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 8,
                    phis := [],
                    body := [{ dsts := [(13, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                             { dsts := [(16, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.sub)
                                           (Fe.Sonatina.Operand.var 13)
                                           (Fe.Sonatina.Operand.imm 256 4)) },
                             { dsts := [(18, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.slt)
                                           (Fe.Sonatina.Operand.var 16)
                                           (Fe.Sonatina.Operand.imm 256 64)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 18) 9 10) },
                  { id := 9,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 10,
                    phis := [],
                    body := [{ dsts := [(19, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.calldataLoad)
                                           [Fe.Sonatina.Operand.imm 256 4]) },
                             { dsts := [(21, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.shr)
                                           (Fe.Sonatina.Operand.imm 256 160)
                                           (Fe.Sonatina.Operand.var 19)) },
                             { dsts := [(22, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 21)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 22) 12 11) },
                  { id := 11,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 12,
                    phis := [],
                    body := [{ dsts := [(25, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.calldataLoad)
                                           [Fe.Sonatina.Operand.imm 256 36]) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "credit"
                                           [Fe.Sonatina.Operand.imm 256 0,
                                            Fe.Sonatina.Operand.var 19,
                                            Fe.Sonatina.Operand.var 25]) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "credit"
                                           [Fe.Sonatina.Operand.imm 256 0,
                                            Fe.Sonatina.Operand.var 19,
                                            Fe.Sonatina.Operand.var 25]) },
                             { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.imm 256 1]) },
                             { dsts := [(59, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 27)
                                           (Fe.Sonatina.Operand.var 25)) },
                             { dsts := [(60, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 59)
                                           (Fe.Sonatina.Operand.var 27)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 60) 13 14) },
                  { id := 13,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 17) },
                  { id := 14,
                    phis := [],
                    body := [{ dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.sstore)
                                           [Fe.Sonatina.Operand.imm 256 1, Fe.Sonatina.Operand.var 59]) },
                             { dsts := [(34, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                             { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 34)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 35)
                                           (Fe.Sonatina.Operand.var 19)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(39, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 35)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 39)
                                           (Fe.Sonatina.Operand.imm 256 0)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(40, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.keccak256)
                                           [Fe.Sonatina.Operand.var 35, Fe.Sonatina.Operand.imm 256 64]) },
                             { dsts := [(41, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 40]) },
                             { dsts := [(61, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 41)
                                           (Fe.Sonatina.Operand.var 59)) },
                             { dsts := [(62, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 61)
                                           (Fe.Sonatina.Operand.var 41)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 62) 13 19) },
                  { id := 19,
                    phis := [],
                    body := [{ dsts := [(49, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [(50, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 49)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 50)
                                           (Fe.Sonatina.Operand.var 61)
                                           (Fe.Sonatina.Ty.int 256)) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmReturn
                                (Fe.Sonatina.Operand.var 50)
                                (Fe.Sonatina.Operand.imm 256 32)) }] },
     { name := "credit",
       params := [(0, Fe.Sonatina.Ty.int 256), (72, Fe.Sonatina.Ty.int 256), (2, Fe.Sonatina.Ty.int 256)],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(64, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                             { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 64)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 65)
                                           (Fe.Sonatina.Operand.var 72)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(26, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 65)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 26)
                                           (Fe.Sonatina.Operand.imm 256 0)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.keccak256)
                                           [Fe.Sonatina.Operand.var 65, Fe.Sonatina.Operand.imm 256 64]) },
                             { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 35]) },
                             { dsts := [(74, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 9)
                                           (Fe.Sonatina.Operand.var 2)) },
                             { dsts := [(75, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 74)
                                           (Fe.Sonatina.Operand.var 9)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 75) 2 115) },
                  { id := 2,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 17) },
                  { id := 115,
                    phis := [],
                    body := [{ dsts := [(68, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                             { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 68)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 69)
                                           (Fe.Sonatina.Operand.var 72)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(44, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 69)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 44)
                                           (Fe.Sonatina.Operand.imm 256 0)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(52, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.keccak256)
                                           [Fe.Sonatina.Operand.var 69, Fe.Sonatina.Operand.imm 256 64]) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.sstore)
                                           [Fe.Sonatina.Operand.var 52, Fe.Sonatina.Operand.var 74]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }]

def e1Sec : HSection := ⟨⟨[], e1Post, none, []⟩, "contract_runtime_root_Case44Bank", []⟩

theorem e1_check : secCheckUpdate e1Sec e1Pre = true := by decide +kernel

theorem e1_refines : H.SecRefines (e1Sec.update e1Pre) e1Sec := secCheckUpdate_sound e1_check

def e2Pre : List HFunc :=
    [{ name := "contract_runtime_root_Case44Bank",
       params := [],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(1, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                             { dsts := [(2, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 1)
                                           (Fe.Sonatina.Operand.imm 256 4)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2) 3 2) },
                  { id := 2,
                    phis := [],
                    body := [{ dsts := [(4, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.calldataLoad)
                                           [Fe.Sonatina.Operand.imm 256 0]) },
                             { dsts := [(6, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.shr)
                                           (Fe.Sonatina.Operand.imm 256 224)
                                           (Fe.Sonatina.Operand.var 4)) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.brTable
                                (Fe.Sonatina.Operand.var 6)
                                (some 3)
                                [(Fe.Sonatina.Operand.imm 256 1, 6)]) },
                  { id := 3,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 6,
                    phis := [],
                    body := [{ dsts := [(11, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                             { dsts := [(12, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 11)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 12) 8 7) },
                  { id := 7,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 8,
                    phis := [],
                    body := [{ dsts := [(13, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                             { dsts := [(16, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.sub)
                                           (Fe.Sonatina.Operand.var 13)
                                           (Fe.Sonatina.Operand.imm 256 4)) },
                             { dsts := [(18, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.slt)
                                           (Fe.Sonatina.Operand.var 16)
                                           (Fe.Sonatina.Operand.imm 256 64)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 18) 9 10) },
                  { id := 9,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 10,
                    phis := [],
                    body := [{ dsts := [(19, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.calldataLoad)
                                           [Fe.Sonatina.Operand.imm 256 4]) },
                             { dsts := [(21, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.shr)
                                           (Fe.Sonatina.Operand.imm 256 160)
                                           (Fe.Sonatina.Operand.var 19)) },
                             { dsts := [(22, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 21)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 22) 12 11) },
                  { id := 11,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 12,
                    phis := [],
                    body := [{ dsts := [(25, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.calldataLoad)
                                           [Fe.Sonatina.Operand.imm 256 36]) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "credit"
                                           [Fe.Sonatina.Operand.imm 256 0,
                                            Fe.Sonatina.Operand.var 19,
                                            Fe.Sonatina.Operand.var 25]) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "credit"
                                           [Fe.Sonatina.Operand.imm 256 0,
                                            Fe.Sonatina.Operand.var 19,
                                            Fe.Sonatina.Operand.var 25]) },
                             { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.imm 256 1]) },
                             { dsts := [(59, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 27)
                                           (Fe.Sonatina.Operand.var 25)) },
                             { dsts := [(60, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 59)
                                           (Fe.Sonatina.Operand.var 27)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 60) 13 14) },
                  { id := 13,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 17) },
                  { id := 14,
                    phis := [],
                    body := [{ dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.sstore)
                                           [Fe.Sonatina.Operand.imm 256 1, Fe.Sonatina.Operand.var 59]) },
                             { dsts := [(34, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                             { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 34)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 35)
                                           (Fe.Sonatina.Operand.var 19)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(39, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 35)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 39)
                                           (Fe.Sonatina.Operand.imm 256 0)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(40, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.keccak256)
                                           [Fe.Sonatina.Operand.var 35, Fe.Sonatina.Operand.imm 256 64]) },
                             { dsts := [(41, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 40]) },
                             { dsts := [(61, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 41)
                                           (Fe.Sonatina.Operand.var 59)) },
                             { dsts := [(62, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 61)
                                           (Fe.Sonatina.Operand.var 41)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 62) 13 19) },
                  { id := 19,
                    phis := [],
                    body := [{ dsts := [(49, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [(50, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 49)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 50)
                                           (Fe.Sonatina.Operand.var 61)
                                           (Fe.Sonatina.Ty.int 256)) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmReturn
                                (Fe.Sonatina.Operand.var 50)
                                (Fe.Sonatina.Operand.imm 256 32)) }] },
     { name := "credit",
       params := [(0, Fe.Sonatina.Ty.int 256), (72, Fe.Sonatina.Ty.int 256), (2, Fe.Sonatina.Ty.int 256)],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(64, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                             { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 64)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 65)
                                           (Fe.Sonatina.Operand.var 72)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(26, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 65)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 26)
                                           (Fe.Sonatina.Operand.imm 256 0)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.keccak256)
                                           [Fe.Sonatina.Operand.var 65, Fe.Sonatina.Operand.imm 256 64]) },
                             { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 35]) },
                             { dsts := [(74, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 9)
                                           (Fe.Sonatina.Operand.var 2)) },
                             { dsts := [(75, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 74)
                                           (Fe.Sonatina.Operand.var 9)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 75) 2 115) },
                  { id := 2,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 17) },
                  { id := 115,
                    phis := [],
                    body := [{ dsts := [(68, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                             { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 68)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 69)
                                           (Fe.Sonatina.Operand.var 72)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(44, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 69)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 44)
                                           (Fe.Sonatina.Operand.imm 256 0)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(52, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.keccak256)
                                           [Fe.Sonatina.Operand.var 69, Fe.Sonatina.Operand.imm 256 64]) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.sstore)
                                           [Fe.Sonatina.Operand.var 52, Fe.Sonatina.Operand.var 74]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }]

def e2Post : List HFunc :=
    [{ name := "contract_runtime_root_Case44Bank",
       params := [],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(1, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                             { dsts := [(2, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 1)
                                           (Fe.Sonatina.Operand.imm 256 4)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2) 3 2) },
                  { id := 2,
                    phis := [],
                    body := [{ dsts := [(4, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.calldataLoad)
                                           [Fe.Sonatina.Operand.imm 256 0]) },
                             { dsts := [(6, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.shr)
                                           (Fe.Sonatina.Operand.imm 256 224)
                                           (Fe.Sonatina.Operand.var 4)) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.brTable
                                (Fe.Sonatina.Operand.var 6)
                                (some 3)
                                [(Fe.Sonatina.Operand.imm 256 1, 6)]) },
                  { id := 3,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 6,
                    phis := [],
                    body := [{ dsts := [(11, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                             { dsts := [(12, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 11)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 12) 8 7) },
                  { id := 7,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 8,
                    phis := [],
                    body := [{ dsts := [(13, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                             { dsts := [(16, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.sub)
                                           (Fe.Sonatina.Operand.var 13)
                                           (Fe.Sonatina.Operand.imm 256 4)) },
                             { dsts := [(18, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.slt)
                                           (Fe.Sonatina.Operand.var 16)
                                           (Fe.Sonatina.Operand.imm 256 64)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 18) 9 10) },
                  { id := 9,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 10,
                    phis := [],
                    body := [{ dsts := [(19, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.calldataLoad)
                                           [Fe.Sonatina.Operand.imm 256 4]) },
                             { dsts := [(21, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.shr)
                                           (Fe.Sonatina.Operand.imm 256 160)
                                           (Fe.Sonatina.Operand.var 19)) },
                             { dsts := [(22, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 21)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 22) 12 11) },
                  { id := 11,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 12,
                    phis := [],
                    body := [{ dsts := [(25, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.calldataLoad)
                                           [Fe.Sonatina.Operand.imm 256 36]) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "credit"
                                           [Fe.Sonatina.Operand.var 19, Fe.Sonatina.Operand.var 25]) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "credit"
                                           [Fe.Sonatina.Operand.var 19, Fe.Sonatina.Operand.var 25]) },
                             { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.imm 256 1]) },
                             { dsts := [(59, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 27)
                                           (Fe.Sonatina.Operand.var 25)) },
                             { dsts := [(60, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 59)
                                           (Fe.Sonatina.Operand.var 27)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 60) 13 14) },
                  { id := 13,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 17) },
                  { id := 14,
                    phis := [],
                    body := [{ dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.sstore)
                                           [Fe.Sonatina.Operand.imm 256 1, Fe.Sonatina.Operand.var 59]) },
                             { dsts := [(34, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                             { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 34)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 35)
                                           (Fe.Sonatina.Operand.var 19)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(39, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 35)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 39)
                                           (Fe.Sonatina.Operand.imm 256 0)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(40, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.keccak256)
                                           [Fe.Sonatina.Operand.var 35, Fe.Sonatina.Operand.imm 256 64]) },
                             { dsts := [(41, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 40]) },
                             { dsts := [(61, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 41)
                                           (Fe.Sonatina.Operand.var 59)) },
                             { dsts := [(62, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 61)
                                           (Fe.Sonatina.Operand.var 41)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 62) 13 19) },
                  { id := 19,
                    phis := [],
                    body := [{ dsts := [(49, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [(50, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 49)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 50)
                                           (Fe.Sonatina.Operand.var 61)
                                           (Fe.Sonatina.Ty.int 256)) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmReturn
                                (Fe.Sonatina.Operand.var 50)
                                (Fe.Sonatina.Operand.imm 256 32)) }] },
     { name := "credit",
       params := [(72, Fe.Sonatina.Ty.int 256), (2, Fe.Sonatina.Ty.int 256)],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(64, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                             { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 64)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 65)
                                           (Fe.Sonatina.Operand.var 72)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(26, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 65)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 26)
                                           (Fe.Sonatina.Operand.imm 256 0)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.keccak256)
                                           [Fe.Sonatina.Operand.var 65, Fe.Sonatina.Operand.imm 256 64]) },
                             { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 35]) },
                             { dsts := [(74, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 9)
                                           (Fe.Sonatina.Operand.var 2)) },
                             { dsts := [(75, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 74)
                                           (Fe.Sonatina.Operand.var 9)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 75) 2 115) },
                  { id := 2,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 17) },
                  { id := 115,
                    phis := [],
                    body := [{ dsts := [(68, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                             { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 68)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 69)
                                           (Fe.Sonatina.Operand.var 72)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(44, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 69)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 44)
                                           (Fe.Sonatina.Operand.imm 256 0)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(52, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.keccak256)
                                           [Fe.Sonatina.Operand.var 69, Fe.Sonatina.Operand.imm 256 64]) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.sstore)
                                           [Fe.Sonatina.Operand.var 52, Fe.Sonatina.Operand.var 74]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }]

def e2Sec : HSection := ⟨⟨[], e2Post, none, []⟩, "contract_runtime_root_Case44Bank", []⟩

theorem e2_check : secCheckUpdate e2Sec e2Pre = true := by decide +kernel

theorem e2_refines : H.SecRefines (e2Sec.update e2Pre) e2Sec := secCheckUpdate_sound e2_check

def e3Pre : List HFunc :=
    [{ name := "contract_recv_abi_Texts_2",
       params := [],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(1, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                             { dsts := [(36, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 1)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 36) 3 2) },
                  { id := 2,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 3,
                    phis := [],
                    body := [{ dsts := [(26, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 96)) },
                             { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 26)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 27)
                                           (Fe.Sonatina.Operand.imm 256 41)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(31, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 27)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 31)
                                           (Fe.Sonatina.Operand.imm
                                             256
                                             30936431862813084235774854909848323320284611271766964543033894863859622420545)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(33, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 31)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 33)
                                           (Fe.Sonatina.Operand.imm
                                             256
                                             44984654144567415383363988436779250839466627052402024198107015982777802686464)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "revert_error"
                                           [Fe.Sonatina.Operand.var 27,
                                            Fe.Sonatina.Operand.imm 256 41,
                                            Fe.Sonatina.Operand.imm 256 96]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.unreachable) }] },
     { name := "revert_error",
       params := [(9, Fe.Sonatina.Ty.int 256), (10, Fe.Sonatina.Ty.int 256), (11, Fe.Sonatina.Ty.int 256)],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(14, Fe.Sonatina.Ty.int 256),
                                        (15, Fe.Sonatina.Ty.int 256),
                                        (16, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "encode_error"
                                           [Fe.Sonatina.Operand.var 9,
                                            Fe.Sonatina.Operand.var 10,
                                            Fe.Sonatina.Operand.var 11]) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.var 14) (Fe.Sonatina.Operand.var 15)) }] },
     { name := "encode_error",
       params := [(161, Fe.Sonatina.Ty.int 256), (162, Fe.Sonatina.Ty.int 256), (163, Fe.Sonatina.Ty.int 256)],
       rets := [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(166, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.imm 256 32)
                                           (Fe.Sonatina.Operand.var 163)) },
                             { dsts := [(167, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.imm 256 32)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 167) 196 194) },
                  { id := 196,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 17) },
                  { id := 194,
                    phis := [],
                    body := [{ dsts := [(9, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.imm 256 4)
                                           (Fe.Sonatina.Operand.var 166)) },
                             { dsts := [(142, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.var 9)
                                           (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 142) 200 201) },
                  { id := 200,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 65) },
                  { id := 201,
                    phis := [],
                    body := [{ dsts := [(144, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 9)) },
                             { dsts := [(145, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 144)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(18, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 145)
                                           (Fe.Sonatina.Operand.imm 256 4)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 145)
                                           (Fe.Sonatina.Operand.imm
                                             256
                                             3963877391197344453575983046348115674221700746820753546331534351508065746944)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.memzero
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.var 166)) },
                             { dsts := [(28, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.imm 256 32)
                                           (Fe.Sonatina.Operand.var 166)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 28) 26 28) },
                  { id := 26,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 50) },
                  { id := 28,
                    phis := [],
                    body := [{ dsts := [(32, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [(34, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.sub)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [(130, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.sub)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.var 34)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.var 130)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(57, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.var 163)
                                           (Fe.Sonatina.Operand.var 34)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 57) 79 81) },
                  { id := 79,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 50) },
                  { id := 81,
                    phis := [],
                    body := [{ dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.mcopy)
                                           [Fe.Sonatina.Operand.var 32,
                                            Fe.Sonatina.Operand.var 161,
                                            Fe.Sonatina.Operand.var 163]) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.ret
                                [Fe.Sonatina.Operand.var 145, Fe.Sonatina.Operand.var 9, Fe.Sonatina.Operand.var 9]) }] }]

def e3Post : List HFunc :=
    [{ name := "contract_recv_abi_Texts_2",
       params := [],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(1, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                             { dsts := [(36, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 1)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 36) 3 2) },
                  { id := 2,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 3,
                    phis := [],
                    body := [{ dsts := [(26, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 96)) },
                             { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 26)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 27)
                                           (Fe.Sonatina.Operand.imm 256 41)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(31, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 27)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 31)
                                           (Fe.Sonatina.Operand.imm
                                             256
                                             30936431862813084235774854909848323320284611271766964543033894863859622420545)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(33, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 31)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 33)
                                           (Fe.Sonatina.Operand.imm
                                             256
                                             44984654144567415383363988436779250839466627052402024198107015982777802686464)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "revert_error"
                                           [Fe.Sonatina.Operand.var 27, Fe.Sonatina.Operand.imm 256 96]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.unreachable) }] },
     { name := "revert_error",
       params := [(9, Fe.Sonatina.Ty.int 256), (11, Fe.Sonatina.Ty.int 256)],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(14, Fe.Sonatina.Ty.int 256),
                                        (15, Fe.Sonatina.Ty.int 256),
                                        (16, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "encode_error"
                                           [Fe.Sonatina.Operand.var 9, Fe.Sonatina.Operand.var 11]) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.var 14) (Fe.Sonatina.Operand.var 15)) }] },
     { name := "encode_error",
       params := [(161, Fe.Sonatina.Ty.int 256), (163, Fe.Sonatina.Ty.int 256)],
       rets := [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(166, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.imm 256 32)
                                           (Fe.Sonatina.Operand.var 163)) },
                             { dsts := [(167, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.imm 256 32)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 167) 196 194) },
                  { id := 196,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 17) },
                  { id := 194,
                    phis := [],
                    body := [{ dsts := [(9, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.imm 256 4)
                                           (Fe.Sonatina.Operand.var 166)) },
                             { dsts := [(142, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.var 9)
                                           (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 142) 200 201) },
                  { id := 200,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 65) },
                  { id := 201,
                    phis := [],
                    body := [{ dsts := [(144, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 9)) },
                             { dsts := [(145, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 144)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(18, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 145)
                                           (Fe.Sonatina.Operand.imm 256 4)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 145)
                                           (Fe.Sonatina.Operand.imm
                                             256
                                             3963877391197344453575983046348115674221700746820753546331534351508065746944)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.memzero
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.var 166)) },
                             { dsts := [(28, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.imm 256 32)
                                           (Fe.Sonatina.Operand.var 166)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 28) 26 28) },
                  { id := 26,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 50) },
                  { id := 28,
                    phis := [],
                    body := [{ dsts := [(32, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [(34, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.sub)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [(130, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.sub)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.var 34)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.var 130)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(57, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.var 163)
                                           (Fe.Sonatina.Operand.var 34)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 57) 79 81) },
                  { id := 79,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 50) },
                  { id := 81,
                    phis := [],
                    body := [{ dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.mcopy)
                                           [Fe.Sonatina.Operand.var 32,
                                            Fe.Sonatina.Operand.var 161,
                                            Fe.Sonatina.Operand.var 163]) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.ret
                                [Fe.Sonatina.Operand.var 145, Fe.Sonatina.Operand.var 9, Fe.Sonatina.Operand.var 9]) }] }]

def e3Sec : HSection := ⟨⟨[], e3Post, none, []⟩, "contract_recv_abi_Texts_2", []⟩

theorem e3_check : secCheckUpdate e3Sec e3Pre = true := by decide +kernel

theorem e3_refines : H.SecRefines (e3Sec.update e3Pre) e3Sec := secCheckUpdate_sound e3_check

def e4Pre : List HFunc :=
    [{ name := "revert_error",
       params := [(9, Fe.Sonatina.Ty.int 256), (11, Fe.Sonatina.Ty.int 256)],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(14, Fe.Sonatina.Ty.int 256),
                                        (15, Fe.Sonatina.Ty.int 256),
                                        (16, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "encode_error"
                                           [Fe.Sonatina.Operand.var 9, Fe.Sonatina.Operand.var 11]) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.var 14) (Fe.Sonatina.Operand.var 15)) }] },
     { name := "encode_error",
       params := [(161, Fe.Sonatina.Ty.int 256), (163, Fe.Sonatina.Ty.int 256)],
       rets := [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(166, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.imm 256 32)
                                           (Fe.Sonatina.Operand.var 163)) },
                             { dsts := [(167, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.imm 256 32)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 167) 196 194) },
                  { id := 196,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 17) },
                  { id := 194,
                    phis := [],
                    body := [{ dsts := [(9, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.imm 256 4)
                                           (Fe.Sonatina.Operand.var 166)) },
                             { dsts := [(142, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.var 9)
                                           (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 142) 200 201) },
                  { id := 200,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 65) },
                  { id := 201,
                    phis := [],
                    body := [{ dsts := [(144, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 9)) },
                             { dsts := [(145, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 144)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(18, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 145)
                                           (Fe.Sonatina.Operand.imm 256 4)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 145)
                                           (Fe.Sonatina.Operand.imm
                                             256
                                             3963877391197344453575983046348115674221700746820753546331534351508065746944)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.memzero
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.var 166)) },
                             { dsts := [(28, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.imm 256 32)
                                           (Fe.Sonatina.Operand.var 166)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 28) 26 28) },
                  { id := 26,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 50) },
                  { id := 28,
                    phis := [],
                    body := [{ dsts := [(32, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [(34, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.sub)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [(130, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.sub)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.var 34)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.var 130)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(57, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.var 163)
                                           (Fe.Sonatina.Operand.var 34)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 57) 79 81) },
                  { id := 79,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 50) },
                  { id := 81,
                    phis := [],
                    body := [{ dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.mcopy)
                                           [Fe.Sonatina.Operand.var 32,
                                            Fe.Sonatina.Operand.var 161,
                                            Fe.Sonatina.Operand.var 163]) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.ret
                                [Fe.Sonatina.Operand.var 145, Fe.Sonatina.Operand.var 9, Fe.Sonatina.Operand.var 9]) }] }]

def e4Post : List HFunc :=
    [{ name := "contract_recv_abi_Texts_2",
       params := [],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(1, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                             { dsts := [(36, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 1)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 36) 3 2) },
                  { id := 2,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert
                                (Fe.Sonatina.Operand.imm 256 0)
                                (Fe.Sonatina.Operand.imm 256 0)) },
                  { id := 3,
                    phis := [],
                    body := [{ dsts := [(26, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 96)) },
                             { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 26)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 27)
                                           (Fe.Sonatina.Operand.imm 256 41)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(31, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 27)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 31)
                                           (Fe.Sonatina.Operand.imm
                                             256
                                             30936431862813084235774854909848323320284611271766964543033894863859622420545)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(33, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 31)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 33)
                                           (Fe.Sonatina.Operand.imm
                                             256
                                             44984654144567415383363988436779250839466627052402024198107015982777802686464)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "revert_error"
                                           [Fe.Sonatina.Operand.var 27, Fe.Sonatina.Operand.imm 256 96]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.unreachable) }] },
     { name := "revert_error",
       params := [(9, Fe.Sonatina.Ty.int 256), (11, Fe.Sonatina.Ty.int 256)],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(14, Fe.Sonatina.Ty.int 256), (15, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "encode_error"
                                           [Fe.Sonatina.Operand.var 9, Fe.Sonatina.Operand.var 11]) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.var 14) (Fe.Sonatina.Operand.var 15)) }] },
     { name := "encode_error",
       params := [(161, Fe.Sonatina.Ty.int 256), (163, Fe.Sonatina.Ty.int 256)],
       rets := [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(166, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.imm 256 32)
                                           (Fe.Sonatina.Operand.var 163)) },
                             { dsts := [(167, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.lt)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.imm 256 32)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 167) 196 194) },
                  { id := 196,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 17) },
                  { id := 194,
                    phis := [],
                    body := [{ dsts := [(9, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.imm 256 4)
                                           (Fe.Sonatina.Operand.var 166)) },
                             { dsts := [(142, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.var 9)
                                           (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 142) 200 201) },
                  { id := 200,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 65) },
                  { id := 201,
                    phis := [],
                    body := [{ dsts := [(144, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                               inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 9)) },
                             { dsts := [(145, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cast
                                           (Fe.Sonatina.CastOp.ptrToInt)
                                           (Fe.Sonatina.Operand.var 144)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(18, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 145)
                                           (Fe.Sonatina.Operand.imm 256 4)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 145)
                                           (Fe.Sonatina.Operand.imm
                                             256
                                             3963877391197344453575983046348115674221700746820753546331534351508065746944)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.memzero
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.var 166)) },
                             { dsts := [(28, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.imm 256 32)
                                           (Fe.Sonatina.Operand.var 166)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 28) 26 28) },
                  { id := 26,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 50) },
                  { id := 28,
                    phis := [],
                    body := [{ dsts := [(32, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.add)
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [(34, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.sub)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.imm 256 32)) },
                             { dsts := [(130, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.bin
                                           (Fe.Sonatina.BinOp.sub)
                                           (Fe.Sonatina.Operand.var 166)
                                           (Fe.Sonatina.Operand.var 34)) },
                             { dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.mstore
                                           (Fe.Sonatina.Operand.var 18)
                                           (Fe.Sonatina.Operand.var 130)
                                           (Fe.Sonatina.Ty.int 256)) },
                             { dsts := [(57, Fe.Sonatina.Ty.int 1)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.cmp
                                           (Fe.Sonatina.CmpOp.gt)
                                           (Fe.Sonatina.Operand.var 163)
                                           (Fe.Sonatina.Operand.var 34)) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 57) 79 81) },
                  { id := 79,
                    phis := [],
                    body := [],
                    term := Fe.Sonatina.H.HTerm.revertWord
                              (Fe.Sonatina.Operand.imm 256 1313373041)
                              (Fe.Sonatina.Operand.imm 256 50) },
                  { id := 81,
                    phis := [],
                    body := [{ dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.mcopy)
                                           [Fe.Sonatina.Operand.var 32,
                                            Fe.Sonatina.Operand.var 161,
                                            Fe.Sonatina.Operand.var 163]) }],
                    term := Fe.Sonatina.H.HTerm.base
                              (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 145, Fe.Sonatina.Operand.var 9]) }] }]

def e4Sec : HSection := ⟨⟨[], e4Post, none, []⟩, "contract_recv_abi_Texts_2", []⟩

theorem e4_check : secCheckUpdate e4Sec e4Pre = true := by decide +kernel

theorem e4_refines : H.SecRefines (e4Sec.update e4Pre) e4Sec := secCheckUpdate_sound e4_check

def e5Pre : List HFunc :=
    [{ name := "standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__forward_7058",
       params := [(0, Fe.Sonatina.Ty.int 256), (1, Fe.Sonatina.Ty.int 256)],
       rets := [Fe.Sonatina.Ty.int 256],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(3, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call "prepare" [Fe.Sonatina.Operand.var 1]) },
                             { dsts := [(5, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__pick_b331"
                                           [Fe.Sonatina.Operand.var 0, Fe.Sonatina.Operand.var 3]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 5]) }] },
     { name := "prepare",
       params := [(0, Fe.Sonatina.Ty.int 256)],
       rets := [Fe.Sonatina.Ty.int 256],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.sstore)
                                           [Fe.Sonatina.Operand.imm 256 1, Fe.Sonatina.Operand.imm 256 77]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 0]) }] },
     { name := "standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__forward_e35c",
       params := [(6, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1")), (1, Fe.Sonatina.Ty.int 256)],
       rets := [Fe.Sonatina.Ty.int 256],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [(3, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call "prepare" [Fe.Sonatina.Operand.var 1]) },
                             { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__pick_40cd"
                                           [Fe.Sonatina.Operand.var 6, Fe.Sonatina.Operand.var 3]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 9]) }] }]

def e5Post : List HFunc :=
    [{ name := "standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__forward_7058",
       params := [(0, Fe.Sonatina.Ty.int 256), (1, Fe.Sonatina.Ty.int 256)],
       rets := [Fe.Sonatina.Ty.int 256],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call "prepare" [Fe.Sonatina.Operand.var 1]) },
                             { dsts := [(5, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__pick_b331"
                                           [Fe.Sonatina.Operand.var 0, Fe.Sonatina.Operand.var 1]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 5]) }] },
     { name := "prepare",
       params := [(0, Fe.Sonatina.Ty.int 256)],
       rets := [],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.evm
                                           (Fe.Sonatina.EvmOp.sstore)
                                           [Fe.Sonatina.Operand.imm 256 1, Fe.Sonatina.Operand.imm 256 77]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] },
     { name := "standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__forward_e35c",
       params := [(6, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1")), (1, Fe.Sonatina.Ty.int 256)],
       rets := [Fe.Sonatina.Ty.int 256],
       blocks := [{ id := 0,
                    phis := [],
                    body := [{ dsts := [],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call "prepare" [Fe.Sonatina.Operand.var 1]) },
                             { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                               inst := Fe.Sonatina.H.HInst.base
                                         (Fe.Sonatina.Inst.call
                                           "standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__pick_40cd"
                                           [Fe.Sonatina.Operand.var 6, Fe.Sonatina.Operand.var 1]) }],
                    term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 9]) }] }]

def e5Sec : HSection := ⟨⟨[], e5Post, none, []⟩, "standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__forward_7058", []⟩

theorem e5_check : secCheckUpdate e5Sec e5Pre = true := by decide +kernel

theorem e5_refines : H.SecRefines (e5Sec.update e5Pre) e5Sec := secCheckUpdate_sound e5_check

theorem e2_objRefines : ObjRefines ⟨e2Sec.update e2Pre, e2Sec.update e2Pre⟩ ⟨e2Sec, e2Sec⟩ :=
  checkUpdate_sound (h' := ⟨e2Sec, e2Sec⟩) (by decide +kernel)

/-- The plans of `e4`: `encode_error` has two result lanes where it had three, and nothing else changes its signature. -/
example : (inferPlans e4Sec e4Pre).length = 1 := by decide +kernel

/-- A step that does not list the callee refuses the caller. -/
example : secCheckUpdate e2Sec (e2Pre.take 1) = false := by decide +kernel

/-- The other direction of a step is refused. -/
example : secCheckUpdate (⟨⟨[], e2Pre, none, []⟩, "contract_runtime_root_Case44Bank", []⟩ : HSection) e2Post = false := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.SigOpt.Kernel
