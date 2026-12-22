module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_9_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_9_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_9_4
import Mathlib.Tactic

/-!
# `N(18, 9) ≤ M(18, 9) - 27 = 133411361032`

Every order from `M(18, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(18, 9) ≤ M(18, 9) - 27 = 133411361032`. -/
theorem upper_18_9 : DegreeDiameter.UpperBound 18 9 133411361032 := by
  have ht : 27 ≤ ∑ j ∈ Finset.range 9, (18 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 18 9 27 133411361032 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_18_9_0 (h.toDefE (by omega))
  · exact no_defE_18_9_1 (h.toDefE (by omega))
  · exact no_defE_18_9_2 (h.toDefE (by omega))
  · exact no_defE_18_9_3 (h.toDefE (by omega))
  · exact no_defE_18_9_4 (h.toDefE (by omega))
  · exact no_defE_18_9_5 (h.toDefE (by omega))
  · exact no_defE_18_9_6 (h.toDefE (by omega))
  · exact no_defE_18_9_7 (h.toDefE (by omega))
  · exact no_defE_18_9_8 (h.toDefE (by omega))
  · exact no_defE_18_9_9 (h.toDefE (by omega))
  · exact no_defE_18_9_10 (h.toDefE (by omega))
  · exact no_defE_18_9_11 (h.toDefE (by omega))
  · exact no_defE_18_9_12 (h.toDefE (by omega))
  · exact no_defE_18_9_13 (h.toDefE (by omega))
  · exact no_defE_18_9_14 (h.toDefE (by omega))
  · exact no_defE_18_9_15 (h.toDefE (by omega))
  · exact no_defE_18_9_16 (h.toDefE (by omega))
  · exact no_defE_18_9_17 (h.toDefE (by omega))
  · exact no_defE_18_9_18 (h.toDefE (by omega))
  · exact no_reg_18_9_19 h
  · exact no_reg_18_9_20 h
  · exact no_reg_18_9_21 h
  · exact no_reg_18_9_22 h
  · exact no_reg_18_9_23 h
  · exact no_reg_18_9_24 h
  · exact no_reg_18_9_25 h
  · exact no_reg_18_9_26 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
