module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_15_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_15_8_2
import Mathlib.Tactic

/-!
# `N(15, 8) ≤ M(15, 8) - 30 = 1702833496`

Every order from `M(15, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(15, 8) ≤ M(15, 8) - 30 = 1702833496`. -/
theorem upper_15_8 : DegreeDiameter.UpperBound 15 8 1702833496 := by
  have ht : 30 ≤ ∑ j ∈ Finset.range 8, (15 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 15 8 30 1702833496 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_15_8_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_8_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_8_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_8_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_8_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_8_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_8_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_8_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_15_8_16 h
  · exact absurd even (by decide)
  · exact no_reg_15_8_18 h
  · exact absurd even (by decide)
  · exact no_reg_15_8_20 h
  · exact absurd even (by decide)
  · exact no_reg_15_8_22 h
  · exact absurd even (by decide)
  · exact no_reg_15_8_24 h
  · exact absurd even (by decide)
  · exact no_reg_15_8_26 h
  · exact absurd even (by decide)
  · exact no_reg_15_8_28 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
