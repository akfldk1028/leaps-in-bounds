module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_8_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_8_9_2
import Mathlib.Tactic

/-!
# `N(8, 9) ≤ M(8, 9) - 16 = 53804793`

Every order from `M(8, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(8, 9) ≤ M(8, 9) - 16 = 53804793`. -/
theorem upper_8_9 : DegreeDiameter.UpperBound 8 9 53804793 := by
  have ht : 16 ≤ ∑ j ∈ Finset.range 9, (8 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 8 9 16 53804793 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_8_9_0 (h.toDefE (by omega))
  · exact no_defE_8_9_1 (h.toDefE (by omega))
  · exact no_defE_8_9_2 (h.toDefE (by omega))
  · exact no_defE_8_9_3 (h.toDefE (by omega))
  · exact no_defE_8_9_4 (h.toDefE (by omega))
  · exact no_defE_8_9_5 (h.toDefE (by omega))
  · exact no_defE_8_9_6 (h.toDefE (by omega))
  · exact no_defE_8_9_7 (h.toDefE (by omega))
  · exact no_defE_8_9_8 (h.toDefE (by omega))
  · exact no_reg_8_9_9 h
  · exact no_reg_8_9_10 h
  · exact no_reg_8_9_11 h
  · exact no_reg_8_9_12 h
  · exact no_reg_8_9_13 h
  · exact no_reg_8_9_14 h
  · exact no_reg_8_9_15 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
