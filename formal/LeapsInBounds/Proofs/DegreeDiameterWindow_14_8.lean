module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_8_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_8_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_8_4
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_8_5
import Mathlib.Tactic

/-!
# `N(14, 8) ≤ M(14, 8) - 25 = 951685816`

Every order from `M(14, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(14, 8) ≤ M(14, 8) - 25 = 951685816`. -/
theorem upper_14_8 : DegreeDiameter.UpperBound 14 8 951685816 := by
  have ht : 25 ≤ ∑ j ∈ Finset.range 8, (14 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 14 8 25 951685816 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_14_8_0 (h.toDefE (by omega))
  · exact no_defE_14_8_1 (h.toDefE (by omega))
  · exact no_defE_14_8_2 (h.toDefE (by omega))
  · exact no_defE_14_8_3 (h.toDefE (by omega))
  · exact no_defE_14_8_4 (h.toDefE (by omega))
  · exact no_defE_14_8_5 (h.toDefE (by omega))
  · exact no_defE_14_8_6 (h.toDefE (by omega))
  · exact no_defE_14_8_7 (h.toDefE (by omega))
  · exact no_defE_14_8_8 (h.toDefE (by omega))
  · exact no_defE_14_8_9 (h.toDefE (by omega))
  · exact no_defE_14_8_10 (h.toDefE (by omega))
  · exact no_defE_14_8_11 (h.toDefE (by omega))
  · exact no_defE_14_8_12 (h.toDefE (by omega))
  · exact no_defE_14_8_13 (h.toDefE (by omega))
  · exact no_defE_14_8_14 (h.toDefE (by omega))
  · exact no_reg_14_8_15 h
  · exact no_reg_14_8_16 h
  · exact no_reg_14_8_17 h
  · exact no_reg_14_8_18 h
  · exact no_reg_14_8_19 h
  · exact no_reg_14_8_20 h
  · exact no_reg_14_8_21 h
  · exact no_reg_14_8_22 h
  · exact no_reg_14_8_23 h
  · exact no_reg_14_8_24 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
