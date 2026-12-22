module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_7_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_7_9_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_7_9_3
import Mathlib.Tactic

/-!
# `N(7, 9) ≤ M(7, 9) - 14 = 14108760`

Every order from `M(7, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(7, 9) ≤ M(7, 9) - 14 = 14108760`. -/
theorem upper_7_9 : DegreeDiameter.UpperBound 7 9 14108760 := by
  have ht : 14 ≤ ∑ j ∈ Finset.range 9, (7 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 7 9 14 14108760 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_7_9_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_9_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_9_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_9_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_7_9_8 h
  · exact absurd even (by decide)
  · exact no_reg_7_9_10 h
  · exact absurd even (by decide)
  · exact no_reg_7_9_12 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
