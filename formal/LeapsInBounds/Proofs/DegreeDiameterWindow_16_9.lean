module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_9_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_9_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_9_4
import Mathlib.Tactic

/-!
# `N(16, 9) ≤ M(16, 9) - 32 = 43935267825`

Every order from `M(16, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(16, 9) ≤ M(16, 9) - 32 = 43935267825`. -/
theorem upper_16_9 : DegreeDiameter.UpperBound 16 9 43935267825 := by
  have ht : 32 ≤ ∑ j ∈ Finset.range 9, (16 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 16 9 32 43935267825 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_16_9_0 (h.toDefE (by omega))
  · exact no_defE_16_9_1 (h.toDefE (by omega))
  · exact no_defE_16_9_2 (h.toDefE (by omega))
  · exact no_defE_16_9_3 (h.toDefE (by omega))
  · exact no_defE_16_9_4 (h.toDefE (by omega))
  · exact no_defE_16_9_5 (h.toDefE (by omega))
  · exact no_defE_16_9_6 (h.toDefE (by omega))
  · exact no_defE_16_9_7 (h.toDefE (by omega))
  · exact no_defE_16_9_8 (h.toDefE (by omega))
  · exact no_defE_16_9_9 (h.toDefE (by omega))
  · exact no_defE_16_9_10 (h.toDefE (by omega))
  · exact no_defE_16_9_11 (h.toDefE (by omega))
  · exact no_defE_16_9_12 (h.toDefE (by omega))
  · exact no_defE_16_9_13 (h.toDefE (by omega))
  · exact no_defE_16_9_14 (h.toDefE (by omega))
  · exact no_defE_16_9_15 (h.toDefE (by omega))
  · exact no_defE_16_9_16 (h.toDefE (by omega))
  · exact no_reg_16_9_17 h
  · exact no_reg_16_9_18 h
  · exact no_reg_16_9_19 h
  · exact no_reg_16_9_20 h
  · exact no_reg_16_9_21 h
  · exact no_reg_16_9_22 h
  · exact no_reg_16_9_23 h
  · exact no_reg_16_9_24 h
  · exact no_reg_16_9_25 h
  · exact no_reg_16_9_26 h
  · exact no_reg_16_9_27 h
  · exact no_reg_16_9_28 h
  · exact no_reg_16_9_29 h
  · exact no_reg_16_9_30 h
  · exact no_reg_16_9_31 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
