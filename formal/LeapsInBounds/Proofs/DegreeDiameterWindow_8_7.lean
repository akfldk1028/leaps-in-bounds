module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_8_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_8_7_2
import Mathlib.Tactic

/-!
# `N(8, 7) ≤ M(8, 7) - 12 = 1098045`

Every order from `M(8, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(8, 7) ≤ M(8, 7) - 12 = 1098045`. -/
theorem upper_8_7 : DegreeDiameter.UpperBound 8 7 1098045 := by
  have ht : 12 ≤ ∑ j ∈ Finset.range 7, (8 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 8 7 12 1098045 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_8_7_0 (h.toDefE (by omega))
  · exact no_defE_8_7_1 (h.toDefE (by omega))
  · exact no_defE_8_7_2 (h.toDefE (by omega))
  · exact no_defE_8_7_3 (h.toDefE (by omega))
  · exact no_defE_8_7_4 (h.toDefE (by omega))
  · exact no_defE_8_7_5 (h.toDefE (by omega))
  · exact no_defE_8_7_6 (h.toDefE (by omega))
  · exact no_defE_8_7_7 (h.toDefE (by omega))
  · exact no_defE_8_7_8 (h.toDefE (by omega))
  · exact no_reg_8_7_9 h
  · exact no_reg_8_7_10 h
  · exact no_reg_8_7_11 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
