module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_7_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_7_3
import Mathlib.Tactic

/-!
# `N(18, 7) ≤ M(18, 7) - 20 = 461630987`

Every order from `M(18, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(18, 7) ≤ M(18, 7) - 20 = 461630987`. -/
theorem upper_18_7 : DegreeDiameter.UpperBound 18 7 461630987 := by
  have ht : 20 ≤ ∑ j ∈ Finset.range 7, (18 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 18 7 20 461630987 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_18_7_0 (h.toDefE (by omega))
  · exact no_defE_18_7_1 (h.toDefE (by omega))
  · exact no_defE_18_7_2 (h.toDefE (by omega))
  · exact no_defE_18_7_3 (h.toDefE (by omega))
  · exact no_defE_18_7_4 (h.toDefE (by omega))
  · exact no_defE_18_7_5 (h.toDefE (by omega))
  · exact no_defE_18_7_6 (h.toDefE (by omega))
  · exact no_defE_18_7_7 (h.toDefE (by omega))
  · exact no_defE_18_7_8 (h.toDefE (by omega))
  · exact no_defE_18_7_9 (h.toDefE (by omega))
  · exact no_defE_18_7_10 (h.toDefE (by omega))
  · exact no_defE_18_7_11 (h.toDefE (by omega))
  · exact no_defE_18_7_12 (h.toDefE (by omega))
  · exact no_defE_18_7_13 (h.toDefE (by omega))
  · exact no_defE_18_7_14 (h.toDefE (by omega))
  · exact no_defE_18_7_15 (h.toDefE (by omega))
  · exact no_defE_18_7_16 (h.toDefE (by omega))
  · exact no_defE_18_7_17 (h.toDefE (by omega))
  · exact no_defE_18_7_18 (h.toDefE (by omega))
  · exact no_reg_18_7_19 h

end LeapsInBounds.Proofs.DegreeDiameterWindow
