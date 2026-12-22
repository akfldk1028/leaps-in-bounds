module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_13_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_13_8_2
import Mathlib.Tactic

/-!
# `N(13, 8) ≤ M(13, 8) - 26 = 508160160`

Every order from `M(13, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(13, 8) ≤ M(13, 8) - 26 = 508160160`. -/
theorem upper_13_8 : DegreeDiameter.UpperBound 13 8 508160160 := by
  have ht : 26 ≤ ∑ j ∈ Finset.range 8, (13 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 13 8 26 508160160 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_13_8_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_8_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_8_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_8_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_8_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_8_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_8_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_13_8_14 h
  · exact absurd even (by decide)
  · exact no_reg_13_8_16 h
  · exact absurd even (by decide)
  · exact no_reg_13_8_18 h
  · exact absurd even (by decide)
  · exact no_reg_13_8_20 h
  · exact absurd even (by decide)
  · exact no_reg_13_8_22 h
  · exact absurd even (by decide)
  · exact no_reg_13_8_24 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
