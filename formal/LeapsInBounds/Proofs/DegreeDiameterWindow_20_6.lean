module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_6_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_6_2
import Mathlib.Tactic

/-!
# `N(20, 6) ≤ M(20, 6) - 12 = 52273189`

Every order from `M(20, 6)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(20, 6) ≤ M(20, 6) - 12 = 52273189`. -/
theorem upper_20_6 : DegreeDiameter.UpperBound 20 6 52273189 := by
  have ht : 12 ≤ ∑ j ∈ Finset.range 6, (20 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 20 6 12 52273189 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_20_6_0 (h.toDefE (by omega))
  · exact no_defE_20_6_1 (h.toDefE (by omega))
  · exact no_defE_20_6_2 (h.toDefE (by omega))
  · exact no_defE_20_6_3 (h.toDefE (by omega))
  · exact no_defE_20_6_4 (h.toDefE (by omega))
  · exact no_defE_20_6_5 (h.toDefE (by omega))
  · exact no_defE_20_6_6 (h.toDefE (by omega))
  · exact no_defE_20_6_7 (h.toDefE (by omega))
  · exact no_defE_20_6_8 (h.toDefE (by omega))
  · exact no_defE_20_6_9 (h.toDefE (by omega))
  · exact no_defE_20_6_10 (h.toDefE (by omega))
  · exact no_defE_20_6_11 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
