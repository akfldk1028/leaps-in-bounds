module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_9_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_9_8_2
import Mathlib.Tactic

/-!
# `N(9, 8) ≤ M(9, 8) - 18 = 21570688`

Every order from `M(9, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(9, 8) ≤ M(9, 8) - 18 = 21570688`. -/
theorem upper_9_8 : DegreeDiameter.UpperBound 9 8 21570688 := by
  have ht : 18 ≤ ∑ j ∈ Finset.range 8, (9 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 9 8 18 21570688 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_9_8_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_9_8_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_9_8_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_9_8_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_9_8_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_9_8_10 h
  · exact absurd even (by decide)
  · exact no_reg_9_8_12 h
  · exact absurd even (by decide)
  · exact no_reg_9_8_14 h
  · exact absurd even (by decide)
  · exact no_reg_9_8_16 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
