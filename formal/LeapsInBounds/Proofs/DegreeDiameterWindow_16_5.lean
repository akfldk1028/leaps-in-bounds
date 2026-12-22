module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_5_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_5_2
import Mathlib.Tactic

/-!
# `N(16, 5) ≤ M(16, 5) - 10 = 867847`

Every order from `M(16, 5)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(16, 5) ≤ M(16, 5) - 10 = 867847`. -/
theorem upper_16_5 : DegreeDiameter.UpperBound 16 5 867847 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 5, (16 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 16 5 10 867847 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_16_5_0 (h.toDefE (by omega))
  · exact no_defE_16_5_1 (h.toDefE (by omega))
  · exact no_defE_16_5_2 (h.toDefE (by omega))
  · exact no_defE_16_5_3 (h.toDefE (by omega))
  · exact no_defE_16_5_4 (h.toDefE (by omega))
  · exact no_defE_16_5_5 (h.toDefE (by omega))
  · exact no_defE_16_5_6 (h.toDefE (by omega))
  · exact no_defE_16_5_7 (h.toDefE (by omega))
  · exact no_defE_16_5_8 (h.toDefE (by omega))
  · exact no_defE_16_5_9 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
