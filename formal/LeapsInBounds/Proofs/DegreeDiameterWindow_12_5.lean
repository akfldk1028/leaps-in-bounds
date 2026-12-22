module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_5_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_5_2
import Mathlib.Tactic

/-!
# `N(12, 5) ≤ M(12, 5) - 10 = 193251`

Every order from `M(12, 5)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(12, 5) ≤ M(12, 5) - 10 = 193251`. -/
theorem upper_12_5 : DegreeDiameter.UpperBound 12 5 193251 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 5, (12 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 12 5 10 193251 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_12_5_0 (h.toDefE (by omega))
  · exact no_defE_12_5_1 (h.toDefE (by omega))
  · exact no_defE_12_5_2 (h.toDefE (by omega))
  · exact no_defE_12_5_3 (h.toDefE (by omega))
  · exact no_defE_12_5_4 (h.toDefE (by omega))
  · exact no_defE_12_5_5 (h.toDefE (by omega))
  · exact no_defE_12_5_6 (h.toDefE (by omega))
  · exact no_defE_12_5_7 (h.toDefE (by omega))
  · exact no_defE_12_5_8 (h.toDefE (by omega))
  · exact no_defE_12_5_9 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
