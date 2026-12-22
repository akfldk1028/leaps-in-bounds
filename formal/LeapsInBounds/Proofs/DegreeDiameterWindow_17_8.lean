module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_17_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_17_8_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_17_8_3
import Mathlib.Tactic

/-!
# `N(17, 8) ≤ M(17, 8) - 34 = 4867629568`

Every order from `M(17, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(17, 8) ≤ M(17, 8) - 34 = 4867629568`. -/
theorem upper_17_8 : DegreeDiameter.UpperBound 17 8 4867629568 := by
  have ht : 34 ≤ ∑ j ∈ Finset.range 8, (17 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 17 8 34 4867629568 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_17_8_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_8_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_8_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_8_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_8_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_8_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_8_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_8_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_8_16 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_17_8_18 h
  · exact absurd even (by decide)
  · exact no_reg_17_8_20 h
  · exact absurd even (by decide)
  · exact no_reg_17_8_22 h
  · exact absurd even (by decide)
  · exact no_reg_17_8_24 h
  · exact absurd even (by decide)
  · exact no_reg_17_8_26 h
  · exact absurd even (by decide)
  · exact no_reg_17_8_28 h
  · exact absurd even (by decide)
  · exact no_reg_17_8_30 h
  · exact absurd even (by decide)
  · exact no_reg_17_8_32 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
