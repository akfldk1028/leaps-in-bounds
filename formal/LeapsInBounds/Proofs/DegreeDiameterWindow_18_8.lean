module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_8_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_8_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_8_4
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_8_5
import Mathlib.Tactic

/-!
# `N(18, 8) ≤ M(18, 8) - 36 = 7847727085`

Every order from `M(18, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(18, 8) ≤ M(18, 8) - 36 = 7847727085`. -/
theorem upper_18_8 : DegreeDiameter.UpperBound 18 8 7847727085 := by
  have ht : 36 ≤ ∑ j ∈ Finset.range 8, (18 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 18 8 36 7847727085 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_18_8_0 (h.toDefE (by omega))
  · exact no_defE_18_8_1 (h.toDefE (by omega))
  · exact no_defE_18_8_2 (h.toDefE (by omega))
  · exact no_defE_18_8_3 (h.toDefE (by omega))
  · exact no_defE_18_8_4 (h.toDefE (by omega))
  · exact no_defE_18_8_5 (h.toDefE (by omega))
  · exact no_defE_18_8_6 (h.toDefE (by omega))
  · exact no_defE_18_8_7 (h.toDefE (by omega))
  · exact no_defE_18_8_8 (h.toDefE (by omega))
  · exact no_defE_18_8_9 (h.toDefE (by omega))
  · exact no_defE_18_8_10 (h.toDefE (by omega))
  · exact no_defE_18_8_11 (h.toDefE (by omega))
  · exact no_defE_18_8_12 (h.toDefE (by omega))
  · exact no_defE_18_8_13 (h.toDefE (by omega))
  · exact no_defE_18_8_14 (h.toDefE (by omega))
  · exact no_defE_18_8_15 (h.toDefE (by omega))
  · exact no_defE_18_8_16 (h.toDefE (by omega))
  · exact no_defE_18_8_17 (h.toDefE (by omega))
  · exact no_defE_18_8_18 (h.toDefE (by omega))
  · exact no_reg_18_8_19 h
  · exact no_reg_18_8_20 h
  · exact no_reg_18_8_21 h
  · exact no_reg_18_8_22 h
  · exact no_reg_18_8_23 h
  · exact no_reg_18_8_24 h
  · exact no_reg_18_8_25 h
  · exact no_reg_18_8_26 h
  · exact no_reg_18_8_27 h
  · exact no_reg_18_8_28 h
  · exact no_reg_18_8_29 h
  · exact no_reg_18_8_30 h
  · exact no_reg_18_8_31 h
  · exact no_reg_18_8_32 h
  · exact no_reg_18_8_33 h
  · exact no_reg_18_8_34 h
  · exact no_reg_18_8_35 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
