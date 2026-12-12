import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.FrontCheckPure

/-! # WETH9 at `-O1`: `constref_specialize` to `obj_lower` (`Early.Front.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

theorem WETH9.front_check :
    Early.Front.check WETH9.front (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before)))) = true :=
  Early.Front.check_of_checkCore WETH9.front_core WETH9.front_cr_len WETH9.front_cr_empty

end Fe.Sonatina.Stage3.Place.O1Examples
