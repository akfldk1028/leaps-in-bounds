module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_11_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWindow_11_8_2
import Mathlib.Tactic

/-!
# `N(11, 8) ≤ M(11, 8) - 22 = 122222200`

Every order from `M(11, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(11, 8) ≤ M(11, 8) - 22 = 122222200`. -/
theorem upper_11_8 : DegreeDiameter.UpperBound 11 8 122222200 := by
  have ht : 22 ≤ ∑ j ∈ Finset.range 8, (11 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 11 8 22 122222200 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_11_8_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_8_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_8_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_8_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_8_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_8_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_11_8_12 h
  · exact absurd even (by decide)
  · exact no_reg_11_8_14 h
  · exact absurd even (by decide)
  · exact no_reg_11_8_16 h
  · exact absurd even (by decide)
  · exact no_reg_11_8_18 h
  · exact absurd even (by decide)
  · exact no_reg_11_8_20 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
