module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_6_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_6_8_2
import Mathlib.Tactic

/-!
# `N(6, 8) ≤ M(6, 8) - 11 = 585926`

Every order from `M(6, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(6, 8) ≤ M(6, 8) - 11 = 585926`. -/
theorem upper_6_8 : DegreeDiameter.UpperBound 6 8 585926 := by
  have ht : 11 ≤ ∑ j ∈ Finset.range 8, (6 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 6 8 11 585926 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_6_8_0 (h.toDefE (by omega))
  · exact no_defE_6_8_1 (h.toDefE (by omega))
  · exact no_defE_6_8_2 (h.toDefE (by omega))
  · exact no_defE_6_8_3 (h.toDefE (by omega))
  · exact no_defE_6_8_4 (h.toDefE (by omega))
  · exact no_defE_6_8_5 (h.toDefE (by omega))
  · exact no_defE_6_8_6 (h.toDefE (by omega))
  · exact no_reg_6_8_7 h
  · exact no_reg_6_8_8 h
  · exact no_reg_6_8_9 h
  · exact no_reg_6_8_10 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
