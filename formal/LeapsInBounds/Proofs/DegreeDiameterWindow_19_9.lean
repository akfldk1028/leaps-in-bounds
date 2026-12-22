module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_19_9_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_19_9_2
public import LeapsInBounds.Proofs.DegreeDiameterWindow_19_9_3
import Mathlib.Tactic

/-!
# `N(19, 9) ≤ M(19, 9) - 38 = 221695677432`

Every order from `M(19, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(19, 9) ≤ M(19, 9) - 38 = 221695677432`. -/
theorem upper_19_9 : DegreeDiameter.UpperBound 19 9 221695677432 := by
  have ht : 38 ≤ ∑ j ∈ Finset.range 9, (19 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 19 9 38 221695677432 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_19_9_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_9_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_9_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_9_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_9_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_9_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_9_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_9_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_9_16 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_9_18 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_19_9_20 h
  · exact absurd even (by decide)
  · exact no_reg_19_9_22 h
  · exact absurd even (by decide)
  · exact no_reg_19_9_24 h
  · exact absurd even (by decide)
  · exact no_reg_19_9_26 h
  · exact absurd even (by decide)
  · exact no_reg_19_9_28 h
  · exact absurd even (by decide)
  · exact no_reg_19_9_30 h
  · exact absurd even (by decide)
  · exact no_reg_19_9_32 h
  · exact absurd even (by decide)
  · exact no_reg_19_9_34 h
  · exact absurd even (by decide)
  · exact no_reg_19_9_36 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
