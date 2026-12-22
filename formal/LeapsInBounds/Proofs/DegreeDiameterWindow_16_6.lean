module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_6_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_6_2
import Mathlib.Tactic

/-!
# `N(16, 6) ≤ M(16, 6) - 10 = 13017847`

Every order from `M(16, 6)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(16, 6) ≤ M(16, 6) - 10 = 13017847`. -/
theorem upper_16_6 : DegreeDiameter.UpperBound 16 6 13017847 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 6, (16 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 16 6 10 13017847 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_16_6_0 (h.toDefE (by omega))
  · exact no_defE_16_6_1 (h.toDefE (by omega))
  · exact no_defE_16_6_2 (h.toDefE (by omega))
  · exact no_defE_16_6_3 (h.toDefE (by omega))
  · exact no_defE_16_6_4 (h.toDefE (by omega))
  · exact no_defE_16_6_5 (h.toDefE (by omega))
  · exact no_defE_16_6_6 (h.toDefE (by omega))
  · exact no_defE_16_6_7 (h.toDefE (by omega))
  · exact no_defE_16_6_8 (h.toDefE (by omega))
  · exact no_defE_16_6_9 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
