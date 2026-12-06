import Fe.Sonatina.Stage3.Place.Fixture

/-!
# WETH9 at `-O1`: the sidecar, its handover object, its placement records and its bytes

Corpus v21 (`feproofs/O1/WETH9`, Fe `abfe0f1e9`, Sonatina `8010764598`): the sidecar, its handover object and the
placement records of its two sections (`slice1_fixture`), and the bytes of the `.bin` files beside it (`hex_bytes`).  The
other modules of this directory decide each hypothesis of `slice3f_sound` for them in the kernel, one module per
hypothesis, so that each can be built and timed alone.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

slice1_fixture WETH9 "Fe/Sonatina/Stage3/Steps/O1Examples/Tests/WETH9.O1.sidecar.json"
hex_bytes WETH9.runtimeBin "Fe/Sonatina/Stage3/Steps/O1Examples/Tests/WETH9.O1.runtime.bin"
hex_bytes WETH9.initBin "Fe/Sonatina/Stage3/Steps/O1Examples/Tests/WETH9.O1.bin"

end Fe.Sonatina.Stage3.Place.O1Examples
