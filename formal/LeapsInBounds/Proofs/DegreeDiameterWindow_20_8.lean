module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_8_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_8_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_8_4
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_8_5
import Mathlib.Tactic

/-!
# `N(20, 8) ≤ M(20, 8) - 40 = 18870625561`

Every order from `M(20, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(20, 8) ≤ M(20, 8) - 40 = 18870625561`. -/
theorem upper_20_8 : DegreeDiameter.UpperBound 20 8 18870625561 := by
  have ht : 40 ≤ ∑ j ∈ Finset.range 8, (20 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 20 8 40 18870625561 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_20_8_0 (h.toDefE (by omega))
  · exact no_defE_20_8_1 (h.toDefE (by omega))
  · exact no_defE_20_8_2 (h.toDefE (by omega))
  · exact no_defE_20_8_3 (h.toDefE (by omega))
  · exact no_defE_20_8_4 (h.toDefE (by omega))
  · exact no_defE_20_8_5 (h.toDefE (by omega))
  · exact no_defE_20_8_6 (h.toDefE (by omega))
  · exact no_defE_20_8_7 (h.toDefE (by omega))
  · exact no_defE_20_8_8 (h.toDefE (by omega))
  · exact no_defE_20_8_9 (h.toDefE (by omega))
  · exact no_defE_20_8_10 (h.toDefE (by omega))
  · exact no_defE_20_8_11 (h.toDefE (by omega))
  · exact no_defE_20_8_12 (h.toDefE (by omega))
  · exact no_defE_20_8_13 (h.toDefE (by omega))
  · exact no_defE_20_8_14 (h.toDefE (by omega))
  · exact no_defE_20_8_15 (h.toDefE (by omega))
  · exact no_defE_20_8_16 (h.toDefE (by omega))
  · exact no_defE_20_8_17 (h.toDefE (by omega))
  · exact no_defE_20_8_18 (h.toDefE (by omega))
  · exact no_defE_20_8_19 (h.toDefE (by omega))
  · exact no_defE_20_8_20 (h.toDefE (by omega))
  · exact no_reg_20_8_21 h
  · exact no_reg_20_8_22 h
  · exact no_reg_20_8_23 h
  · exact no_reg_20_8_24 h
  · exact no_reg_20_8_25 h
  · exact no_reg_20_8_26 h
  · exact no_reg_20_8_27 h
  · exact no_reg_20_8_28 h
  · exact no_reg_20_8_29 h
  · exact no_reg_20_8_30 h
  · exact no_reg_20_8_31 h
  · exact no_reg_20_8_32 h
  · exact no_reg_20_8_33 h
  · exact no_reg_20_8_34 h
  · exact no_reg_20_8_35 h
  · exact no_reg_20_8_36 h
  · exact no_reg_20_8_37 h
  · exact no_reg_20_8_38 h
  · exact no_reg_20_8_39 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
