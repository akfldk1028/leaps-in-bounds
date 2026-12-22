module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_8_6_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_8_6_2
import Mathlib.Tactic

/-!
# `N(8, 6) ≤ M(8, 6) - 12 = 156853`

Every order from `M(8, 6)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(8, 6) ≤ M(8, 6) - 12 = 156853`. -/
theorem upper_8_6 : DegreeDiameter.UpperBound 8 6 156853 := by
  have ht : 12 ≤ ∑ j ∈ Finset.range 6, (8 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 8 6 12 156853 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_8_6_0 (h.toDefE (by omega))
  · exact no_defE_8_6_1 (h.toDefE (by omega))
  · exact no_defE_8_6_2 (h.toDefE (by omega))
  · exact no_defE_8_6_3 (h.toDefE (by omega))
  · exact no_defE_8_6_4 (h.toDefE (by omega))
  · exact no_defE_8_6_5 (h.toDefE (by omega))
  · exact no_defE_8_6_6 (h.toDefE (by omega))
  · exact no_defE_8_6_7 (h.toDefE (by omega))
  · exact no_defE_8_6_8 (h.toDefE (by omega))
  · exact no_reg_8_6_9 h
  · exact no_reg_8_6_10 h
  · exact no_reg_8_6_11 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
