module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_7_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_7_3
import Mathlib.Tactic

/-!
# `N(16, 7) ≤ M(16, 7) - 23 = 195267834`

Every order from `M(16, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(16, 7) ≤ M(16, 7) - 23 = 195267834`. -/
theorem upper_16_7 : DegreeDiameter.UpperBound 16 7 195267834 := by
  have ht : 23 ≤ ∑ j ∈ Finset.range 7, (16 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 16 7 23 195267834 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_16_7_0 (h.toDefE (by omega))
  · exact no_defE_16_7_1 (h.toDefE (by omega))
  · exact no_defE_16_7_2 (h.toDefE (by omega))
  · exact no_defE_16_7_3 (h.toDefE (by omega))
  · exact no_defE_16_7_4 (h.toDefE (by omega))
  · exact no_defE_16_7_5 (h.toDefE (by omega))
  · exact no_defE_16_7_6 (h.toDefE (by omega))
  · exact no_defE_16_7_7 (h.toDefE (by omega))
  · exact no_defE_16_7_8 (h.toDefE (by omega))
  · exact no_defE_16_7_9 (h.toDefE (by omega))
  · exact no_defE_16_7_10 (h.toDefE (by omega))
  · exact no_defE_16_7_11 (h.toDefE (by omega))
  · exact no_defE_16_7_12 (h.toDefE (by omega))
  · exact no_defE_16_7_13 (h.toDefE (by omega))
  · exact no_defE_16_7_14 (h.toDefE (by omega))
  · exact no_defE_16_7_15 (h.toDefE (by omega))
  · exact no_defE_16_7_16 (h.toDefE (by omega))
  · exact no_reg_16_7_17 h
  · exact no_reg_16_7_18 h
  · exact no_reg_16_7_19 h
  · exact no_reg_16_7_20 h
  · exact no_reg_16_7_21 h
  · exact no_reg_16_7_22 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
