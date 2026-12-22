module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_9_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_9_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_9_4
import Mathlib.Tactic

/-!
# `N(14, 9) ≤ M(14, 9) - 28 = 12371915907`

Every order from `M(14, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(14, 9) ≤ M(14, 9) - 28 = 12371915907`. -/
theorem upper_14_9 : DegreeDiameter.UpperBound 14 9 12371915907 := by
  have ht : 28 ≤ ∑ j ∈ Finset.range 9, (14 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 14 9 28 12371915907 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_14_9_0 (h.toDefE (by omega))
  · exact no_defE_14_9_1 (h.toDefE (by omega))
  · exact no_defE_14_9_2 (h.toDefE (by omega))
  · exact no_defE_14_9_3 (h.toDefE (by omega))
  · exact no_defE_14_9_4 (h.toDefE (by omega))
  · exact no_defE_14_9_5 (h.toDefE (by omega))
  · exact no_defE_14_9_6 (h.toDefE (by omega))
  · exact no_defE_14_9_7 (h.toDefE (by omega))
  · exact no_defE_14_9_8 (h.toDefE (by omega))
  · exact no_defE_14_9_9 (h.toDefE (by omega))
  · exact no_defE_14_9_10 (h.toDefE (by omega))
  · exact no_defE_14_9_11 (h.toDefE (by omega))
  · exact no_defE_14_9_12 (h.toDefE (by omega))
  · exact no_defE_14_9_13 (h.toDefE (by omega))
  · exact no_defE_14_9_14 (h.toDefE (by omega))
  · exact no_reg_14_9_15 h
  · exact no_reg_14_9_16 h
  · exact no_reg_14_9_17 h
  · exact no_reg_14_9_18 h
  · exact no_reg_14_9_19 h
  · exact no_reg_14_9_20 h
  · exact no_reg_14_9_21 h
  · exact no_reg_14_9_22 h
  · exact no_reg_14_9_23 h
  · exact no_reg_14_9_24 h
  · exact no_reg_14_9_25 h
  · exact no_reg_14_9_26 h
  · exact no_reg_14_9_27 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
