module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_13_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_13_9_2
import Mathlib.Tactic

/-!
# `N(13, 9) ≤ M(13, 9) - 26 = 6097922208`

Every order from `M(13, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(13, 9) ≤ M(13, 9) - 26 = 6097922208`. -/
theorem upper_13_9 : DegreeDiameter.UpperBound 13 9 6097922208 := by
  have ht : 26 ≤ ∑ j ∈ Finset.range 9, (13 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 13 9 26 6097922208 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_13_9_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_9_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_9_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_9_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_9_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_9_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_9_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_13_9_14 h
  · exact absurd even (by decide)
  · exact no_reg_13_9_16 h
  · exact absurd even (by decide)
  · exact no_reg_13_9_18 h
  · exact absurd even (by decide)
  · exact no_reg_13_9_20 h
  · exact absurd even (by decide)
  · exact no_reg_13_9_22 h
  · exact absurd even (by decide)
  · exact no_reg_13_9_24 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
