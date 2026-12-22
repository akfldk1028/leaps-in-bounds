module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_9_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_9_3
import Mathlib.Tactic

/-!
# `N(12, 9) ≤ M(12, 9) - 24 = 2829537205`

Every order from `M(12, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(12, 9) ≤ M(12, 9) - 24 = 2829537205`. -/
theorem upper_12_9 : DegreeDiameter.UpperBound 12 9 2829537205 := by
  have ht : 24 ≤ ∑ j ∈ Finset.range 9, (12 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 12 9 24 2829537205 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_12_9_0 (h.toDefE (by omega))
  · exact no_defE_12_9_1 (h.toDefE (by omega))
  · exact no_defE_12_9_2 (h.toDefE (by omega))
  · exact no_defE_12_9_3 (h.toDefE (by omega))
  · exact no_defE_12_9_4 (h.toDefE (by omega))
  · exact no_defE_12_9_5 (h.toDefE (by omega))
  · exact no_defE_12_9_6 (h.toDefE (by omega))
  · exact no_defE_12_9_7 (h.toDefE (by omega))
  · exact no_defE_12_9_8 (h.toDefE (by omega))
  · exact no_defE_12_9_9 (h.toDefE (by omega))
  · exact no_defE_12_9_10 (h.toDefE (by omega))
  · exact no_defE_12_9_11 (h.toDefE (by omega))
  · exact no_defE_12_9_12 (h.toDefE (by omega))
  · exact no_reg_12_9_13 h
  · exact no_reg_12_9_14 h
  · exact no_reg_12_9_15 h
  · exact no_reg_12_9_16 h
  · exact no_reg_12_9_17 h
  · exact no_reg_12_9_18 h
  · exact no_reg_12_9_19 h
  · exact no_reg_12_9_20 h
  · exact no_reg_12_9_21 h
  · exact no_reg_12_9_22 h
  · exact no_reg_12_9_23 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
