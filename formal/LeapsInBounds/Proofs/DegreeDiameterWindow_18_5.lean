module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_5_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_5_2
import Mathlib.Tactic

/-!
# `N(18, 5) ≤ M(18, 5) - 9 = 1597330`

Every order from `M(18, 5)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(18, 5) ≤ M(18, 5) - 9 = 1597330`. -/
theorem upper_18_5 : DegreeDiameter.UpperBound 18 5 1597330 := by
  have ht : 9 ≤ ∑ j ∈ Finset.range 5, (18 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 18 5 9 1597330 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_18_5_0 (h.toDefE (by omega))
  · exact no_defE_18_5_1 (h.toDefE (by omega))
  · exact no_defE_18_5_2 (h.toDefE (by omega))
  · exact no_defE_18_5_3 (h.toDefE (by omega))
  · exact no_defE_18_5_4 (h.toDefE (by omega))
  · exact no_defE_18_5_5 (h.toDefE (by omega))
  · exact no_defE_18_5_6 (h.toDefE (by omega))
  · exact no_defE_18_5_7 (h.toDefE (by omega))
  · exact no_defE_18_5_8 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
