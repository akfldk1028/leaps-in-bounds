module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_10_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_10_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_10_4
import Mathlib.Tactic

/-!
# `N(14, 10) ≤ M(14, 10) - 28 = 160834907129`

Every order from `M(14, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(14, 10) ≤ M(14, 10) - 28 = 160834907129`. -/
theorem upper_14_10 : DegreeDiameter.UpperBound 14 10 160834907129 := by
  have ht : 28 ≤ ∑ j ∈ Finset.range 10, (14 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 14 10 28 160834907129 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_14_10_0 (h.toDefE (by omega))
  · exact no_defE_14_10_1 (h.toDefE (by omega))
  · exact no_defE_14_10_2 (h.toDefE (by omega))
  · exact no_defE_14_10_3 (h.toDefE (by omega))
  · exact no_defE_14_10_4 (h.toDefE (by omega))
  · exact no_defE_14_10_5 (h.toDefE (by omega))
  · exact no_defE_14_10_6 (h.toDefE (by omega))
  · exact no_defE_14_10_7 (h.toDefE (by omega))
  · exact no_defE_14_10_8 (h.toDefE (by omega))
  · exact no_defE_14_10_9 (h.toDefE (by omega))
  · exact no_defE_14_10_10 (h.toDefE (by omega))
  · exact no_defE_14_10_11 (h.toDefE (by omega))
  · exact no_defE_14_10_12 (h.toDefE (by omega))
  · exact no_defE_14_10_13 (h.toDefE (by omega))
  · exact no_defE_14_10_14 (h.toDefE (by omega))
  · exact no_reg_14_10_15 h
  · exact no_reg_14_10_16 h
  · exact no_reg_14_10_17 h
  · exact no_reg_14_10_18 h
  · exact no_reg_14_10_19 h
  · exact no_reg_14_10_20 h
  · exact no_reg_14_10_21 h
  · exact no_reg_14_10_22 h
  · exact no_reg_14_10_23 h
  · exact no_reg_14_10_24 h
  · exact no_reg_14_10_25 h
  · exact no_reg_14_10_26 h
  · exact no_reg_14_10_27 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
