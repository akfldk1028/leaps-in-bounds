module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_15_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_15_10_2
import Mathlib.Tactic

/-!
# `N(15, 10) ≤ M(15, 10) - 30 = 333755371096`

Every order from `M(15, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(15, 10) ≤ M(15, 10) - 30 = 333755371096`. -/
theorem upper_15_10 : DegreeDiameter.UpperBound 15 10 333755371096 := by
  have ht : 30 ≤ ∑ j ∈ Finset.range 10, (15 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 15 10 30 333755371096 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_15_10_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_10_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_10_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_10_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_10_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_10_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_10_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_10_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_15_10_16 h
  · exact absurd even (by decide)
  · exact no_reg_15_10_18 h
  · exact absurd even (by decide)
  · exact no_reg_15_10_20 h
  · exact absurd even (by decide)
  · exact no_reg_15_10_22 h
  · exact absurd even (by decide)
  · exact no_reg_15_10_24 h
  · exact absurd even (by decide)
  · exact no_reg_15_10_26 h
  · exact absurd even (by decide)
  · exact no_reg_15_10_28 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
