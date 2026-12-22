module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_6_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_6_2
import Mathlib.Tactic

/-!
# `N(10, 6) ≤ M(10, 6) - 11 = 664290`

Every order from `M(10, 6)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(10, 6) ≤ M(10, 6) - 11 = 664290`. -/
theorem upper_10_6 : DegreeDiameter.UpperBound 10 6 664290 := by
  have ht : 11 ≤ ∑ j ∈ Finset.range 6, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 6 11 664290 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_10_6_0 (h.toDefE (by omega))
  · exact no_defE_10_6_1 (h.toDefE (by omega))
  · exact no_defE_10_6_2 (h.toDefE (by omega))
  · exact no_defE_10_6_3 (h.toDefE (by omega))
  · exact no_defE_10_6_4 (h.toDefE (by omega))
  · exact no_defE_10_6_5 (h.toDefE (by omega))
  · exact no_defE_10_6_6 (h.toDefE (by omega))
  · exact no_defE_10_6_7 (h.toDefE (by omega))
  · exact no_defE_10_6_8 (h.toDefE (by omega))
  · exact no_defE_10_6_9 (h.toDefE (by omega))
  · exact no_defE_10_6_10 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
