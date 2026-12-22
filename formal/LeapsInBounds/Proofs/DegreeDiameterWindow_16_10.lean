module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_10_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_10_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_10_4
import Mathlib.Tactic

/-!
# `N(16, 10) ≤ M(16, 10) - 32 = 659029017825`

Every order from `M(16, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(16, 10) ≤ M(16, 10) - 32 = 659029017825`. -/
theorem upper_16_10 : DegreeDiameter.UpperBound 16 10 659029017825 := by
  have ht : 32 ≤ ∑ j ∈ Finset.range 10, (16 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 16 10 32 659029017825 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_16_10_0 (h.toDefE (by omega))
  · exact no_defE_16_10_1 (h.toDefE (by omega))
  · exact no_defE_16_10_2 (h.toDefE (by omega))
  · exact no_defE_16_10_3 (h.toDefE (by omega))
  · exact no_defE_16_10_4 (h.toDefE (by omega))
  · exact no_defE_16_10_5 (h.toDefE (by omega))
  · exact no_defE_16_10_6 (h.toDefE (by omega))
  · exact no_defE_16_10_7 (h.toDefE (by omega))
  · exact no_defE_16_10_8 (h.toDefE (by omega))
  · exact no_defE_16_10_9 (h.toDefE (by omega))
  · exact no_defE_16_10_10 (h.toDefE (by omega))
  · exact no_defE_16_10_11 (h.toDefE (by omega))
  · exact no_defE_16_10_12 (h.toDefE (by omega))
  · exact no_defE_16_10_13 (h.toDefE (by omega))
  · exact no_defE_16_10_14 (h.toDefE (by omega))
  · exact no_defE_16_10_15 (h.toDefE (by omega))
  · exact no_defE_16_10_16 (h.toDefE (by omega))
  · exact no_reg_16_10_17 h
  · exact no_reg_16_10_18 h
  · exact no_reg_16_10_19 h
  · exact no_reg_16_10_20 h
  · exact no_reg_16_10_21 h
  · exact no_reg_16_10_22 h
  · exact no_reg_16_10_23 h
  · exact no_reg_16_10_24 h
  · exact no_reg_16_10_25 h
  · exact no_reg_16_10_26 h
  · exact no_reg_16_10_27 h
  · exact no_reg_16_10_28 h
  · exact no_reg_16_10_29 h
  · exact no_reg_16_10_30 h
  · exact no_reg_16_10_31 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
