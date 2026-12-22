module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_10_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_10_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_10_4
import Mathlib.Tactic

/-!
# `N(10, 10) ≤ M(10, 10) - 20 = 4358480481`

Every order from `M(10, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(10, 10) ≤ M(10, 10) - 20 = 4358480481`. -/
theorem upper_10_10 : DegreeDiameter.UpperBound 10 10 4358480481 := by
  have ht : 20 ≤ ∑ j ∈ Finset.range 10, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 10 20 4358480481 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_10_10_0 (h.toDefE (by omega))
  · exact no_defE_10_10_1 (h.toDefE (by omega))
  · exact no_defE_10_10_2 (h.toDefE (by omega))
  · exact no_defE_10_10_3 (h.toDefE (by omega))
  · exact no_defE_10_10_4 (h.toDefE (by omega))
  · exact no_defE_10_10_5 (h.toDefE (by omega))
  · exact no_defE_10_10_6 (h.toDefE (by omega))
  · exact no_defE_10_10_7 (h.toDefE (by omega))
  · exact no_defE_10_10_8 (h.toDefE (by omega))
  · exact no_defE_10_10_9 (h.toDefE (by omega))
  · exact no_defE_10_10_10 (h.toDefE (by omega))
  · exact no_reg_10_10_11 h
  · exact no_reg_10_10_12 h
  · exact no_reg_10_10_13 h
  · exact no_reg_10_10_14 h
  · exact no_reg_10_10_15 h
  · exact no_reg_10_10_16 h
  · exact no_reg_10_10_17 h
  · exact no_reg_10_10_18 h
  · exact no_reg_10_10_19 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
