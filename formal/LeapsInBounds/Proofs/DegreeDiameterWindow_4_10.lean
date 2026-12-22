module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_4_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_4_10_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_4_10_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_4_10_4
import Mathlib.Tactic

/-!
# `N(4, 10) ≤ M(4, 10) - 8 = 118089`

Every order from `M(4, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(4, 10) ≤ M(4, 10) - 8 = 118089`. -/
theorem upper_4_10 : DegreeDiameter.UpperBound 4 10 118089 := by
  have ht : 8 ≤ ∑ j ∈ Finset.range 10, (4 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 4 10 8 118089 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_4_10_0 (h.toDefE (by omega))
  · exact no_defE_4_10_1 (h.toDefE (by omega))
  · exact no_defE_4_10_2 (h.toDefE (by omega))
  · exact no_defE_4_10_3 (h.toDefE (by omega))
  · exact no_defE_4_10_4 (h.toDefE (by omega))
  · exact no_reg_4_10_5 h
  · exact no_reg_4_10_6 h
  · exact no_reg_4_10_7 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
