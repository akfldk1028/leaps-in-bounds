module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_7_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_20_7_3
import Mathlib.Tactic

/-!
# `N(20, 7) ≤ M(20, 7) - 24 = 993190797`

Every order from `M(20, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(20, 7) ≤ M(20, 7) - 24 = 993190797`. -/
theorem upper_20_7 : DegreeDiameter.UpperBound 20 7 993190797 := by
  have ht : 24 ≤ ∑ j ∈ Finset.range 7, (20 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 20 7 24 993190797 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_20_7_0 (h.toDefE (by omega))
  · exact no_defE_20_7_1 (h.toDefE (by omega))
  · exact no_defE_20_7_2 (h.toDefE (by omega))
  · exact no_defE_20_7_3 (h.toDefE (by omega))
  · exact no_defE_20_7_4 (h.toDefE (by omega))
  · exact no_defE_20_7_5 (h.toDefE (by omega))
  · exact no_defE_20_7_6 (h.toDefE (by omega))
  · exact no_defE_20_7_7 (h.toDefE (by omega))
  · exact no_defE_20_7_8 (h.toDefE (by omega))
  · exact no_defE_20_7_9 (h.toDefE (by omega))
  · exact no_defE_20_7_10 (h.toDefE (by omega))
  · exact no_defE_20_7_11 (h.toDefE (by omega))
  · exact no_defE_20_7_12 (h.toDefE (by omega))
  · exact no_defE_20_7_13 (h.toDefE (by omega))
  · exact no_defE_20_7_14 (h.toDefE (by omega))
  · exact no_defE_20_7_15 (h.toDefE (by omega))
  · exact no_defE_20_7_16 (h.toDefE (by omega))
  · exact no_defE_20_7_17 (h.toDefE (by omega))
  · exact no_defE_20_7_18 (h.toDefE (by omega))
  · exact no_defE_20_7_19 (h.toDefE (by omega))
  · exact no_defE_20_7_20 (h.toDefE (by omega))
  · exact no_reg_20_7_21 h
  · exact no_reg_20_7_22 h
  · exact no_reg_20_7_23 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
