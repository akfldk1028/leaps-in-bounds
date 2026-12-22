module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_5_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_5_10_2
import Mathlib.Tactic

/-!
# `N(5, 10) ≤ M(5, 10) - 10 = 1747616`

Every order from `M(5, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(5, 10) ≤ M(5, 10) - 10 = 1747616`. -/
theorem upper_5_10 : DegreeDiameter.UpperBound 5 10 1747616 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 10, (5 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 5 10 10 1747616 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_5_10_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_5_10_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_5_10_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_5_10_6 h
  · exact absurd even (by decide)
  · exact no_reg_5_10_8 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
