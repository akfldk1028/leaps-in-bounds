module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_6_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_6_9_2
import Mathlib.Tactic

/-!
# `N(6, 9) ≤ M(6, 9) - 12 = 2929675`

Every order from `M(6, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(6, 9) ≤ M(6, 9) - 12 = 2929675`. -/
theorem upper_6_9 : DegreeDiameter.UpperBound 6 9 2929675 := by
  have ht : 12 ≤ ∑ j ∈ Finset.range 9, (6 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 6 9 12 2929675 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_6_9_0 (h.toDefE (by omega))
  · exact no_defE_6_9_1 (h.toDefE (by omega))
  · exact no_defE_6_9_2 (h.toDefE (by omega))
  · exact no_defE_6_9_3 (h.toDefE (by omega))
  · exact no_defE_6_9_4 (h.toDefE (by omega))
  · exact no_defE_6_9_5 (h.toDefE (by omega))
  · exact no_defE_6_9_6 (h.toDefE (by omega))
  · exact no_reg_6_9_7 h
  · exact no_reg_6_9_8 h
  · exact no_reg_6_9_9 h
  · exact no_reg_6_9_10 h
  · exact no_reg_6_9_11 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
