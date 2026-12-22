module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_13_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_13_10_2
import Mathlib.Tactic

/-!
# `N(13, 10) ≤ M(13, 10) - 26 = 73175066784`

Every order from `M(13, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(13, 10) ≤ M(13, 10) - 26 = 73175066784`. -/
theorem upper_13_10 : DegreeDiameter.UpperBound 13 10 73175066784 := by
  have ht : 26 ≤ ∑ j ∈ Finset.range 10, (13 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 13 10 26 73175066784 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_13_10_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_10_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_10_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_10_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_10_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_10_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_10_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_13_10_14 h
  · exact absurd even (by decide)
  · exact no_reg_13_10_16 h
  · exact absurd even (by decide)
  · exact no_reg_13_10_18 h
  · exact absurd even (by decide)
  · exact no_reg_13_10_20 h
  · exact absurd even (by decide)
  · exact no_reg_13_10_22 h
  · exact absurd even (by decide)
  · exact no_reg_13_10_24 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
