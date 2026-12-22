module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_9_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_9_3
import Mathlib.Tactic

/-!
# `N(10, 9) ≤ M(10, 9) - 20 = 484275591`

Every order from `M(10, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(10, 9) ≤ M(10, 9) - 20 = 484275591`. -/
theorem upper_10_9 : DegreeDiameter.UpperBound 10 9 484275591 := by
  have ht : 20 ≤ ∑ j ∈ Finset.range 9, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 9 20 484275591 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_10_9_0 (h.toDefE (by omega))
  · exact no_defE_10_9_1 (h.toDefE (by omega))
  · exact no_defE_10_9_2 (h.toDefE (by omega))
  · exact no_defE_10_9_3 (h.toDefE (by omega))
  · exact no_defE_10_9_4 (h.toDefE (by omega))
  · exact no_defE_10_9_5 (h.toDefE (by omega))
  · exact no_defE_10_9_6 (h.toDefE (by omega))
  · exact no_defE_10_9_7 (h.toDefE (by omega))
  · exact no_defE_10_9_8 (h.toDefE (by omega))
  · exact no_defE_10_9_9 (h.toDefE (by omega))
  · exact no_defE_10_9_10 (h.toDefE (by omega))
  · exact no_reg_10_9_11 h
  · exact no_reg_10_9_12 h
  · exact no_reg_10_9_13 h
  · exact no_reg_10_9_14 h
  · exact no_reg_10_9_15 h
  · exact no_reg_10_9_16 h
  · exact no_reg_10_9_17 h
  · exact no_reg_10_9_18 h
  · exact no_reg_10_9_19 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
