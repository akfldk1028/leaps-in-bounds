module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_8_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_8_3
import Mathlib.Tactic

/-!
# `N(10, 8) ≤ M(10, 8) - 20 = 53808381`

Every order from `M(10, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(10, 8) ≤ M(10, 8) - 20 = 53808381`. -/
theorem upper_10_8 : DegreeDiameter.UpperBound 10 8 53808381 := by
  have ht : 20 ≤ ∑ j ∈ Finset.range 8, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 8 20 53808381 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_10_8_0 (h.toDefE (by omega))
  · exact no_defE_10_8_1 (h.toDefE (by omega))
  · exact no_defE_10_8_2 (h.toDefE (by omega))
  · exact no_defE_10_8_3 (h.toDefE (by omega))
  · exact no_defE_10_8_4 (h.toDefE (by omega))
  · exact no_defE_10_8_5 (h.toDefE (by omega))
  · exact no_defE_10_8_6 (h.toDefE (by omega))
  · exact no_defE_10_8_7 (h.toDefE (by omega))
  · exact no_defE_10_8_8 (h.toDefE (by omega))
  · exact no_defE_10_8_9 (h.toDefE (by omega))
  · exact no_defE_10_8_10 (h.toDefE (by omega))
  · exact no_reg_10_8_11 h
  · exact no_reg_10_8_12 h
  · exact no_reg_10_8_13 h
  · exact no_reg_10_8_14 h
  · exact no_reg_10_8_15 h
  · exact no_reg_10_8_16 h
  · exact no_reg_10_8_17 h
  · exact no_reg_10_8_18 h
  · exact no_reg_10_8_19 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
