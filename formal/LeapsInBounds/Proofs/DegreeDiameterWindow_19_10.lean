module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_19_10_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_19_10_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_19_10_3
import Mathlib.Tactic

/-!
# `N(19, 10) ≤ M(19, 10) - 38 = 3990522194424`

Every order from `M(19, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(19, 10) ≤ M(19, 10) - 38 = 3990522194424`. -/
theorem upper_19_10 : DegreeDiameter.UpperBound 19 10 3990522194424 := by
  have ht : 38 ≤ ∑ j ∈ Finset.range 10, (19 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 19 10 38 3990522194424 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_19_10_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_10_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_10_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_10_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_10_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_10_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_10_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_10_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_10_16 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_10_18 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_19_10_20 h
  · exact absurd even (by decide)
  · exact no_reg_19_10_22 h
  · exact absurd even (by decide)
  · exact no_reg_19_10_24 h
  · exact absurd even (by decide)
  · exact no_reg_19_10_26 h
  · exact absurd even (by decide)
  · exact no_reg_19_10_28 h
  · exact absurd even (by decide)
  · exact no_reg_19_10_30 h
  · exact absurd even (by decide)
  · exact no_reg_19_10_32 h
  · exact absurd even (by decide)
  · exact no_reg_19_10_34 h
  · exact absurd even (by decide)
  · exact no_reg_19_10_36 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
