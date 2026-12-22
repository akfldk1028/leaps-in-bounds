module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_9_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_9_3
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_9_4
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_9_5
import Mathlib.Tactic

/-!
# `N(20, 9) ≤ M(20, 9) - 40 = 358541886381`

Every order from `M(20, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(20, 9) ≤ M(20, 9) - 40 = 358541886381`. -/
theorem upper_20_9 : DegreeDiameter.UpperBound 20 9 358541886381 := by
  have ht : 40 ≤ ∑ j ∈ Finset.range 9, (20 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 20 9 40 358541886381 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_20_9_0 (h.toDefE (by omega))
  · exact no_defE_20_9_1 (h.toDefE (by omega))
  · exact no_defE_20_9_2 (h.toDefE (by omega))
  · exact no_defE_20_9_3 (h.toDefE (by omega))
  · exact no_defE_20_9_4 (h.toDefE (by omega))
  · exact no_defE_20_9_5 (h.toDefE (by omega))
  · exact no_defE_20_9_6 (h.toDefE (by omega))
  · exact no_defE_20_9_7 (h.toDefE (by omega))
  · exact no_defE_20_9_8 (h.toDefE (by omega))
  · exact no_defE_20_9_9 (h.toDefE (by omega))
  · exact no_defE_20_9_10 (h.toDefE (by omega))
  · exact no_defE_20_9_11 (h.toDefE (by omega))
  · exact no_defE_20_9_12 (h.toDefE (by omega))
  · exact no_defE_20_9_13 (h.toDefE (by omega))
  · exact no_defE_20_9_14 (h.toDefE (by omega))
  · exact no_defE_20_9_15 (h.toDefE (by omega))
  · exact no_defE_20_9_16 (h.toDefE (by omega))
  · exact no_defE_20_9_17 (h.toDefE (by omega))
  · exact no_defE_20_9_18 (h.toDefE (by omega))
  · exact no_defE_20_9_19 (h.toDefE (by omega))
  · exact no_defE_20_9_20 (h.toDefE (by omega))
  · exact no_reg_20_9_21 h
  · exact no_reg_20_9_22 h
  · exact no_reg_20_9_23 h
  · exact no_reg_20_9_24 h
  · exact no_reg_20_9_25 h
  · exact no_reg_20_9_26 h
  · exact no_reg_20_9_27 h
  · exact no_reg_20_9_28 h
  · exact no_reg_20_9_29 h
  · exact no_reg_20_9_30 h
  · exact no_reg_20_9_31 h
  · exact no_reg_20_9_32 h
  · exact no_reg_20_9_33 h
  · exact no_reg_20_9_34 h
  · exact no_reg_20_9_35 h
  · exact no_reg_20_9_36 h
  · exact no_reg_20_9_37 h
  · exact no_reg_20_9_38 h
  · exact no_reg_20_9_39 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
