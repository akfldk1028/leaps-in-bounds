module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_8_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_8_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_8_4
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_8_5
import Mathlib.Tactic

/-!
# `N(12, 8) ≤ M(12, 8) - 23 = 257230634`

Every order from `M(12, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(12, 8) ≤ M(12, 8) - 23 = 257230634`. -/
theorem upper_12_8 : DegreeDiameter.UpperBound 12 8 257230634 := by
  have ht : 23 ≤ ∑ j ∈ Finset.range 8, (12 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 12 8 23 257230634 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_12_8_0 (h.toDefE (by omega))
  · exact no_defE_12_8_1 (h.toDefE (by omega))
  · exact no_defE_12_8_2 (h.toDefE (by omega))
  · exact no_defE_12_8_3 (h.toDefE (by omega))
  · exact no_defE_12_8_4 (h.toDefE (by omega))
  · exact no_defE_12_8_5 (h.toDefE (by omega))
  · exact no_defE_12_8_6 (h.toDefE (by omega))
  · exact no_defE_12_8_7 (h.toDefE (by omega))
  · exact no_defE_12_8_8 (h.toDefE (by omega))
  · exact no_defE_12_8_9 (h.toDefE (by omega))
  · exact no_defE_12_8_10 (h.toDefE (by omega))
  · exact no_defE_12_8_11 (h.toDefE (by omega))
  · exact no_defE_12_8_12 (h.toDefE (by omega))
  · exact no_reg_12_8_13 h
  · exact no_reg_12_8_14 h
  · exact no_reg_12_8_15 h
  · exact no_reg_12_8_16 h
  · exact no_reg_12_8_17 h
  · exact no_reg_12_8_18 h
  · exact no_reg_12_8_19 h
  · exact no_reg_12_8_20 h
  · exact no_reg_12_8_21 h
  · exact no_reg_12_8_22 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
