module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_15_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_15_7_2
import Mathlib.Tactic

/-!
# `N(15, 7) ≤ M(15, 7) - 26 = 121630940`

Every order from `M(15, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(15, 7) ≤ M(15, 7) - 26 = 121630940`. -/
theorem upper_15_7 : DegreeDiameter.UpperBound 15 7 121630940 := by
  have ht : 26 ≤ ∑ j ∈ Finset.range 7, (15 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 15 7 26 121630940 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_15_7_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_15_7_16 h
  · exact absurd even (by decide)
  · exact no_reg_15_7_18 h
  · exact absurd even (by decide)
  · exact no_reg_15_7_20 h
  · exact absurd even (by decide)
  · exact no_reg_15_7_22 h
  · exact absurd even (by decide)
  · exact no_reg_15_7_24 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
