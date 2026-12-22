module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_15_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_15_9_2
import Mathlib.Tactic

/-!
# `N(15, 9) ≤ M(15, 9) - 30 = 23839669336`

Every order from `M(15, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(15, 9) ≤ M(15, 9) - 30 = 23839669336`. -/
theorem upper_15_9 : DegreeDiameter.UpperBound 15 9 23839669336 := by
  have ht : 30 ≤ ∑ j ∈ Finset.range 9, (15 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 15 9 30 23839669336 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_15_9_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_9_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_9_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_9_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_9_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_9_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_9_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_9_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_15_9_16 h
  · exact absurd even (by decide)
  · exact no_reg_15_9_18 h
  · exact absurd even (by decide)
  · exact no_reg_15_9_20 h
  · exact absurd even (by decide)
  · exact no_reg_15_9_22 h
  · exact absurd even (by decide)
  · exact no_reg_15_9_24 h
  · exact absurd even (by decide)
  · exact no_reg_15_9_26 h
  · exact absurd even (by decide)
  · exact no_reg_15_9_28 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
