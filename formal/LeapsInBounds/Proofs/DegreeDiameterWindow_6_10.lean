module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_6_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_6_10_2
import Mathlib.Tactic

/-!
# `N(6, 10) ≤ M(6, 10) - 12 = 14648425`

Every order from `M(6, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(6, 10) ≤ M(6, 10) - 12 = 14648425`. -/
theorem upper_6_10 : DegreeDiameter.UpperBound 6 10 14648425 := by
  have ht : 12 ≤ ∑ j ∈ Finset.range 10, (6 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 6 10 12 14648425 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_6_10_0 (h.toDefE (by omega))
  · exact no_defE_6_10_1 (h.toDefE (by omega))
  · exact no_defE_6_10_2 (h.toDefE (by omega))
  · exact no_defE_6_10_3 (h.toDefE (by omega))
  · exact no_defE_6_10_4 (h.toDefE (by omega))
  · exact no_defE_6_10_5 (h.toDefE (by omega))
  · exact no_defE_6_10_6 (h.toDefE (by omega))
  · exact no_reg_6_10_7 h
  · exact no_reg_6_10_8 h
  · exact no_reg_6_10_9 h
  · exact no_reg_6_10_10 h
  · exact no_reg_6_10_11 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
