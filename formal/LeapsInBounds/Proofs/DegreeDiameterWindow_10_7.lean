module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_7_2
import Mathlib.Tactic

/-!
# `N(10, 7) ≤ M(10, 7) - 12 = 5978699`

Every order from `M(10, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(10, 7) ≤ M(10, 7) - 12 = 5978699`. -/
theorem upper_10_7 : DegreeDiameter.UpperBound 10 7 5978699 := by
  have ht : 12 ≤ ∑ j ∈ Finset.range 7, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 7 12 5978699 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_10_7_0 (h.toDefE (by omega))
  · exact no_defE_10_7_1 (h.toDefE (by omega))
  · exact no_defE_10_7_2 (h.toDefE (by omega))
  · exact no_defE_10_7_3 (h.toDefE (by omega))
  · exact no_defE_10_7_4 (h.toDefE (by omega))
  · exact no_defE_10_7_5 (h.toDefE (by omega))
  · exact no_defE_10_7_6 (h.toDefE (by omega))
  · exact no_defE_10_7_7 (h.toDefE (by omega))
  · exact no_defE_10_7_8 (h.toDefE (by omega))
  · exact no_defE_10_7_9 (h.toDefE (by omega))
  · exact no_defE_10_7_10 (h.toDefE (by omega))
  · exact no_reg_10_7_11 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
