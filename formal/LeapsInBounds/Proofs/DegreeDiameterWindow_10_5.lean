module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_5_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_5_2
import Mathlib.Tactic

/-!
# `N(10, 5) ≤ M(10, 5) - 9 = 73802`

Every order from `M(10, 5)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(10, 5) ≤ M(10, 5) - 9 = 73802`. -/
theorem upper_10_5 : DegreeDiameter.UpperBound 10 5 73802 := by
  have ht : 9 ≤ ∑ j ∈ Finset.range 5, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 5 9 73802 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_10_5_0 (h.toDefE (by omega))
  · exact no_defE_10_5_1 (h.toDefE (by omega))
  · exact no_defE_10_5_2 (h.toDefE (by omega))
  · exact no_defE_10_5_3 (h.toDefE (by omega))
  · exact no_defE_10_5_4 (h.toDefE (by omega))
  · exact no_defE_10_5_5 (h.toDefE (by omega))
  · exact no_defE_10_5_6 (h.toDefE (by omega))
  · exact no_defE_10_5_7 (h.toDefE (by omega))
  · exact no_defE_10_5_8 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
