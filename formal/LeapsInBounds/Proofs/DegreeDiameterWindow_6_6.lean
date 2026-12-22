module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_6_6_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_6_6_2
import Mathlib.Tactic

/-!
# `N(6, 6) ≤ M(6, 6) - 10 = 23427`

Every order from `M(6, 6)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(6, 6) ≤ M(6, 6) - 10 = 23427`. -/
theorem upper_6_6 : DegreeDiameter.UpperBound 6 6 23427 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 6, (6 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 6 6 10 23427 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_6_6_0 (h.toDefE (by omega))
  · exact no_defE_6_6_1 (h.toDefE (by omega))
  · exact no_defE_6_6_2 (h.toDefE (by omega))
  · exact no_defE_6_6_3 (h.toDefE (by omega))
  · exact no_defE_6_6_4 (h.toDefE (by omega))
  · exact no_defE_6_6_5 (h.toDefE (by omega))
  · exact no_defE_6_6_6 (h.toDefE (by omega))
  · exact no_reg_6_6_7 h
  · exact no_reg_6_6_8 h
  · exact no_reg_6_6_9 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
