module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_8_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_8_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_8_4
import Mathlib.Tactic

/-!
# `N(16, 8) ≤ M(16, 8) - 32 = 2929017825`

Every order from `M(16, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(16, 8) ≤ M(16, 8) - 32 = 2929017825`. -/
theorem upper_16_8 : DegreeDiameter.UpperBound 16 8 2929017825 := by
  have ht : 32 ≤ ∑ j ∈ Finset.range 8, (16 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 16 8 32 2929017825 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_16_8_0 (h.toDefE (by omega))
  · exact no_defE_16_8_1 (h.toDefE (by omega))
  · exact no_defE_16_8_2 (h.toDefE (by omega))
  · exact no_defE_16_8_3 (h.toDefE (by omega))
  · exact no_defE_16_8_4 (h.toDefE (by omega))
  · exact no_defE_16_8_5 (h.toDefE (by omega))
  · exact no_defE_16_8_6 (h.toDefE (by omega))
  · exact no_defE_16_8_7 (h.toDefE (by omega))
  · exact no_defE_16_8_8 (h.toDefE (by omega))
  · exact no_defE_16_8_9 (h.toDefE (by omega))
  · exact no_defE_16_8_10 (h.toDefE (by omega))
  · exact no_defE_16_8_11 (h.toDefE (by omega))
  · exact no_defE_16_8_12 (h.toDefE (by omega))
  · exact no_defE_16_8_13 (h.toDefE (by omega))
  · exact no_defE_16_8_14 (h.toDefE (by omega))
  · exact no_defE_16_8_15 (h.toDefE (by omega))
  · exact no_defE_16_8_16 (h.toDefE (by omega))
  · exact no_reg_16_8_17 h
  · exact no_reg_16_8_18 h
  · exact no_reg_16_8_19 h
  · exact no_reg_16_8_20 h
  · exact no_reg_16_8_21 h
  · exact no_reg_16_8_22 h
  · exact no_reg_16_8_23 h
  · exact no_reg_16_8_24 h
  · exact no_reg_16_8_25 h
  · exact no_reg_16_8_26 h
  · exact no_reg_16_8_27 h
  · exact no_reg_16_8_28 h
  · exact no_reg_16_8_29 h
  · exact no_reg_16_8_30 h
  · exact no_reg_16_8_31 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
