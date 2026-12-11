import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.FrontCheckPure

/-! # FeERC20 at `-O1`: `constref_specialize` to `obj_lower` (`Early.Front.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

theorem FeERC20.front_check :
    Early.Front.check FeERC20.front (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))) = true :=
  Early.Front.check_of_checkCore FeERC20.front_core FeERC20.front_cr_len FeERC20.front_cr_empty

end Fe.Sonatina.Stage3.Place.O1Examples
