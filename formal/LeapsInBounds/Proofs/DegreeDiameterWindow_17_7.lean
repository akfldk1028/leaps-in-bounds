module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_17_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_17_7_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_17_7_3
import Mathlib.Tactic

/-!
# `N(17, 7) ≤ M(17, 7) - 34 = 304226816`

Every order from `M(17, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(17, 7) ≤ M(17, 7) - 34 = 304226816`. -/
theorem upper_17_7 : DegreeDiameter.UpperBound 17 7 304226816 := by
  have ht : 34 ≤ ∑ j ∈ Finset.range 7, (17 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 17 7 34 304226816 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_17_7_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_7_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_7_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_7_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_7_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_7_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_7_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_7_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_7_16 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_17_7_18 h
  · exact absurd even (by decide)
  · exact no_reg_17_7_20 h
  · exact absurd even (by decide)
  · exact no_reg_17_7_22 h
  · exact absurd even (by decide)
  · exact no_reg_17_7_24 h
  · exact absurd even (by decide)
  · exact no_reg_17_7_26 h
  · exact absurd even (by decide)
  · exact no_reg_17_7_28 h
  · exact absurd even (by decide)
  · exact no_reg_17_7_30 h
  · exact absurd even (by decide)
  · exact no_reg_17_7_32 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
