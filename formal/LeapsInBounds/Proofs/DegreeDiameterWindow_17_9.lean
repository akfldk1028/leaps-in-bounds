module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_17_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_17_9_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_17_9_3
import Mathlib.Tactic

/-!
# `N(17, 9) ≤ M(17, 9) - 34 = 77882073600`

Every order from `M(17, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(17, 9) ≤ M(17, 9) - 34 = 77882073600`. -/
theorem upper_17_9 : DegreeDiameter.UpperBound 17 9 77882073600 := by
  have ht : 34 ≤ ∑ j ∈ Finset.range 9, (17 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 17 9 34 77882073600 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_17_9_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_9_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_9_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_9_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_9_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_9_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_9_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_9_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_9_16 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_17_9_18 h
  · exact absurd even (by decide)
  · exact no_reg_17_9_20 h
  · exact absurd even (by decide)
  · exact no_reg_17_9_22 h
  · exact absurd even (by decide)
  · exact no_reg_17_9_24 h
  · exact absurd even (by decide)
  · exact no_reg_17_9_26 h
  · exact absurd even (by decide)
  · exact no_reg_17_9_28 h
  · exact absurd even (by decide)
  · exact no_reg_17_9_30 h
  · exact absurd even (by decide)
  · exact no_reg_17_9_32 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
