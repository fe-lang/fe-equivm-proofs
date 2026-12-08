import Fe.Sonatina.Stage3.Place.Deploy
import Fe.Sonatina.H.Parse

/-!
# Tests of `HSection.deployReturns`

Init sections written by hand, each read by H's parser: a section whose constructor makes message calls and reads the
environment (`evm_call`, `evm_static_call`, `evm_gas`, `evm_return_data_size`, `evm_chain_id`, as corpus v21's
`Case22OwnReservation`, `DepositContract` and `Signer` do) and returns the code at the runtime symbol is accepted: no EVM
operation of H stops the run (`stepInst_noStop`).  One that ends with `evm_return` or `evm_stop`, or returns the code at
another symbol, is refused.  Each `#guard` evaluates when the module builds; each section is checked to parse to one
function first, so that no test holds of an empty module.
-/

namespace Fe.Sonatina.Stage3.Place.DeployTests

open Fe.Sonatina Fe.Sonatina.H

/-- The section of the module text, entered at `%main`, with the runtime symbol `&X_runtime`. -/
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

#guard (sec (ctor "evm_return_code v6 v7")).module.funcs.length == 1
#guard (sec (ctor "evm_return v6 v7")).module.funcs.length == 1
#guard (sec (ctor "evm_stop")).module.funcs.length == 1

-- Calls and environment reads, then the code at the runtime symbol: accepted.
#guard (sec (ctor "evm_return_code v6 v7")).deployReturns "&X_runtime"
-- `evm_return` and `evm_stop` end the run with data the check does not know: refused.
#guard !(sec (ctor "evm_return v6 v7")).deployReturns "&X_runtime"
#guard !(sec (ctor "evm_stop")).deployReturns "&X_runtime"
-- The code at another symbol: refused.
#guard !(sec (ctor "evm_return_code v6 v7")).deployReturns "&Y_runtime"

end Fe.Sonatina.Stage3.Place.DeployTests
