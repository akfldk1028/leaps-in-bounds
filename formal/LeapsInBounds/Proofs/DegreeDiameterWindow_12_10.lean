module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_10_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_10_3
import Mathlib.Tactic

/-!
# `N(12, 10) ≤ M(12, 10) - 24 = 31124909497`

Every order from `M(12, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(12, 10) ≤ M(12, 10) - 24 = 31124909497`. -/
theorem upper_12_10 : DegreeDiameter.UpperBound 12 10 31124909497 := by
  have ht : 24 ≤ ∑ j ∈ Finset.range 10, (12 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 12 10 24 31124909497 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_12_10_0 (h.toDefE (by omega))
  · exact no_defE_12_10_1 (h.toDefE (by omega))
  · exact no_defE_12_10_2 (h.toDefE (by omega))
  · exact no_defE_12_10_3 (h.toDefE (by omega))
  · exact no_defE_12_10_4 (h.toDefE (by omega))
  · exact no_defE_12_10_5 (h.toDefE (by omega))
  · exact no_defE_12_10_6 (h.toDefE (by omega))
  · exact no_defE_12_10_7 (h.toDefE (by omega))
  · exact no_defE_12_10_8 (h.toDefE (by omega))
  · exact no_defE_12_10_9 (h.toDefE (by omega))
  · exact no_defE_12_10_10 (h.toDefE (by omega))
  · exact no_defE_12_10_11 (h.toDefE (by omega))
  · exact no_defE_12_10_12 (h.toDefE (by omega))
  · exact no_reg_12_10_13 h
  · exact no_reg_12_10_14 h
  · exact no_reg_12_10_15 h
  · exact no_reg_12_10_16 h
  · exact no_reg_12_10_17 h
  · exact no_reg_12_10_18 h
  · exact no_reg_12_10_19 h
  · exact no_reg_12_10_20 h
  · exact no_reg_12_10_21 h
  · exact no_reg_12_10_22 h
  · exact no_reg_12_10_23 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
