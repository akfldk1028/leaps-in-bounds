module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_19_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_19_7_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_19_7_3
import Mathlib.Tactic

/-!
# `N(19, 7) ≤ M(19, 7) - 38 = 684245880`

Every order from `M(19, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(19, 7) ≤ M(19, 7) - 38 = 684245880`. -/
theorem upper_19_7 : DegreeDiameter.UpperBound 19 7 684245880 := by
  have ht : 38 ≤ ∑ j ∈ Finset.range 7, (19 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 19 7 38 684245880 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_19_7_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_16 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_18 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_19_7_20 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_22 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_24 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_26 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_28 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_30 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_32 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_34 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_36 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
