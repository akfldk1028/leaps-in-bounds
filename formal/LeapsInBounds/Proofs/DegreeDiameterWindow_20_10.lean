module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_10_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_10_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_10_4
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_10_5
import Mathlib.Tactic

/-!
# `N(20, 10) ≤ M(20, 10) - 40 = 6812295841961`

Every order from `M(20, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(20, 10) ≤ M(20, 10) - 40 = 6812295841961`. -/
theorem upper_20_10 : DegreeDiameter.UpperBound 20 10 6812295841961 := by
  have ht : 40 ≤ ∑ j ∈ Finset.range 10, (20 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 20 10 40 6812295841961 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_20_10_0 (h.toDefE (by omega))
  · exact no_defE_20_10_1 (h.toDefE (by omega))
  · exact no_defE_20_10_2 (h.toDefE (by omega))
  · exact no_defE_20_10_3 (h.toDefE (by omega))
  · exact no_defE_20_10_4 (h.toDefE (by omega))
  · exact no_defE_20_10_5 (h.toDefE (by omega))
  · exact no_defE_20_10_6 (h.toDefE (by omega))
  · exact no_defE_20_10_7 (h.toDefE (by omega))
  · exact no_defE_20_10_8 (h.toDefE (by omega))
  · exact no_defE_20_10_9 (h.toDefE (by omega))
  · exact no_defE_20_10_10 (h.toDefE (by omega))
  · exact no_defE_20_10_11 (h.toDefE (by omega))
  · exact no_defE_20_10_12 (h.toDefE (by omega))
  · exact no_defE_20_10_13 (h.toDefE (by omega))
  · exact no_defE_20_10_14 (h.toDefE (by omega))
  · exact no_defE_20_10_15 (h.toDefE (by omega))
  · exact no_defE_20_10_16 (h.toDefE (by omega))
  · exact no_defE_20_10_17 (h.toDefE (by omega))
  · exact no_defE_20_10_18 (h.toDefE (by omega))
  · exact no_defE_20_10_19 (h.toDefE (by omega))
  · exact no_defE_20_10_20 (h.toDefE (by omega))
  · exact no_reg_20_10_21 h
  · exact no_reg_20_10_22 h
  · exact no_reg_20_10_23 h
  · exact no_reg_20_10_24 h
  · exact no_reg_20_10_25 h
  · exact no_reg_20_10_26 h
  · exact no_reg_20_10_27 h
  · exact no_reg_20_10_28 h
  · exact no_reg_20_10_29 h
  · exact no_reg_20_10_30 h
  · exact no_reg_20_10_31 h
  · exact no_reg_20_10_32 h
  · exact no_reg_20_10_33 h
  · exact no_reg_20_10_34 h
  · exact no_reg_20_10_35 h
  · exact no_reg_20_10_36 h
  · exact no_reg_20_10_37 h
  · exact no_reg_20_10_38 h
  · exact no_reg_20_10_39 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
