module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_11_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_11_7_2
import Mathlib.Tactic

/-!
# `N(11, 7) ≤ M(11, 7) - 18 = 12222204`

Every order from `M(11, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(11, 7) ≤ M(11, 7) - 18 = 12222204`. -/
theorem upper_11_7 : DegreeDiameter.UpperBound 11 7 12222204 := by
  have ht : 18 ≤ ∑ j ∈ Finset.range 7, (11 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 11 7 18 12222204 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_11_7_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_7_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_7_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_7_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_7_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_7_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_11_7_12 h
  · exact absurd even (by decide)
  · exact no_reg_11_7_14 h
  · exact absurd even (by decide)
  · exact no_reg_11_7_16 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
