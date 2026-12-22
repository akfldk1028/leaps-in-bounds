module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_8_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_8_10_2
import Mathlib.Tactic

/-!
# `N(8, 10) ≤ M(8, 10) - 16 = 376633649`

Every order from `M(8, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(8, 10) ≤ M(8, 10) - 16 = 376633649`. -/
theorem upper_8_10 : DegreeDiameter.UpperBound 8 10 376633649 := by
  have ht : 16 ≤ ∑ j ∈ Finset.range 10, (8 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 8 10 16 376633649 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_8_10_0 (h.toDefE (by omega))
  · exact no_defE_8_10_1 (h.toDefE (by omega))
  · exact no_defE_8_10_2 (h.toDefE (by omega))
  · exact no_defE_8_10_3 (h.toDefE (by omega))
  · exact no_defE_8_10_4 (h.toDefE (by omega))
  · exact no_defE_8_10_5 (h.toDefE (by omega))
  · exact no_defE_8_10_6 (h.toDefE (by omega))
  · exact no_defE_8_10_7 (h.toDefE (by omega))
  · exact no_defE_8_10_8 (h.toDefE (by omega))
  · exact no_reg_8_10_9 h
  · exact no_reg_8_10_10 h
  · exact no_reg_8_10_11 h
  · exact no_reg_8_10_12 h
  · exact no_reg_8_10_13 h
  · exact no_reg_8_10_14 h
  · exact no_reg_8_10_15 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
