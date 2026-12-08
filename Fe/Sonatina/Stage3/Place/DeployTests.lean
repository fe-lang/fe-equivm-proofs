import Fe.Sonatina.Stage3.Place.Deploy
import Fe.Sonatina.H.Parse

/-!
# Tests of `HSection.deployTail`

Init sections written by hand, each read by H's parser.  A constructor that makes message calls and reads the
environment (`evm_call`, `evm_static_call`, `evm_gas`, `evm_return_data_size`, `evm_chain_id`, as corpus v21's
`Case22OwnReservation`, `DepositContract` and `Signer` do) and returns the code at the runtime symbol is accepted with
no bytes after it: no EVM operation of H stops the run (`stepInst_noStop`).  One that ends with `evm_return` of anything
but the append, or `evm_stop`, or returns the code at another symbol, is refused.  A constructor whose two returning
blocks each append 32 bytes (`HBlock.appends`) is accepted with `K = 32`; one whose blocks append 32 and 64 bytes is
refused.  Each `#guard` evaluates when the module builds; each section is checked to parse to one function first, so
that no test holds of an empty module.
-/

namespace Fe.Sonatina.Stage3.Place.DeployTests

open Fe.Sonatina Fe.Sonatina.H

/-- The section of the module text, entered at `%main`, with the runtime symbol `&X_runtime` at 40, 60 bytes. -/
def sec (text : String) : HSection :=
  ⟨(H.Parse.parseModule text).toOption.getD default, "main", [(".", 0, 100), ("&X_runtime", 40, 60)]⟩

/-- A constructor that makes the calls and reads, then ends with `term`. -/
def ctor (term : String) : String :=
  "func private %main() {\n    block0:\n" ++
  "        v1.i256 = evm_gas;\n" ++
  "        v2.i256 = evm_static_call v1 2.i256 0.i256 0.i256 0.i256 0.i256;\n" ++
  "        v3.i256 = evm_return_data_size;\n" ++
  "        v4.i256 = evm_chain_id;\n" ++
  "        v5.i256 = evm_call 100000.i256 1.i256 0.i256 0.i256 0.i256 0.i256 0.i256;\n" ++
  "        v6.i256 = sym_addr &X_runtime;\n" ++
  "        v7.i256 = sym_size &X_runtime;\n" ++
  s!"        {term};\n}\n"

/-- A constructor that branches to two returning blocks, appending `k3` and `k4` bytes. -/
def twoReturns (k3 k4 : Nat) : String :=
  "func private %main() {\n    block0:\n" ++
  "        v36.*i256 = evm_malloc 64.i256;\n" ++
  "        v1.i256 = sym_addr &X_runtime;\n" ++
  "        v2.i256 = sym_size &X_runtime;\n" ++
  s!"        v80.i256 = add v2 {k3}.i256;\n" ++
  s!"        v90.i256 = add v2 {k4}.i256;\n" ++
  "        v81.i256 = evm_call_value;\n" ++
  "        v82.i1 = is_zero v81;\n" ++
  "        br v82 block3 block4;\n\n    block3:\n" ++
  "        v8.*i256 = evm_malloc v80;\n" ++
  "        v9.i256 = ptr_to_int v8 i256;\n" ++
  "        evm_code_copy v9 v1 v2;\n" ++
  "        v13.i256 = add v9 v2;\n" ++
  s!"        evm_mcopy v13 v36 {k3}.i256;\n" ++
  "        evm_return v9 v80;\n\n    block4:\n" ++
  "        v18.*i256 = evm_malloc v90;\n" ++
  "        v19.i256 = ptr_to_int v18 i256;\n" ++
  "        evm_code_copy v19 v1 v2;\n" ++
  "        v23.i256 = add v19 v2;\n" ++
  s!"        evm_mcopy v23 v36 {k4}.i256;\n" ++
  "        evm_return v19 v90;\n}\n"

#guard (sec (ctor "evm_return_code v6 v7")).module.funcs.length == 1
#guard (sec (ctor "evm_return v6 v7")).module.funcs.length == 1
#guard (sec (ctor "evm_stop")).module.funcs.length == 1
#guard (sec (twoReturns 32 32)).module.funcs.length == 1

-- Calls and environment reads, then the code at the runtime symbol: accepted, nothing appended.
#guard (sec (ctor "evm_return_code v6 v7")).deployTail "&X_runtime" == some 0
-- `evm_return` of anything but the append, and `evm_stop`: refused.
#guard (sec (ctor "evm_return v6 v7")).deployTail "&X_runtime" == none
#guard (sec (ctor "evm_stop")).deployTail "&X_runtime" == none
-- The code at another symbol: refused.
#guard (sec (ctor "evm_return_code v6 v7")).deployTail "&Y_runtime" == none
-- Two returning blocks that append 32 bytes each: accepted with `K = 32`; 32 and 64: refused.
#guard (sec (twoReturns 32 32)).deployTail "&X_runtime" == some 32
#guard (sec (twoReturns 32 64)).deployTail "&X_runtime" == none

end Fe.Sonatina.Stage3.Place.DeployTests
