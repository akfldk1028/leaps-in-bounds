module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(19, 4) ≤ M(19, 4) - 6 = 117320`

Every order from `M(19, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_19_4_0 : ¬ DefE G 19 4 0 :=
  no_defE_of_cert 1000000000
    [(-7023521748, -7023521743), (-3000000003, -2999999998), (2280374537, 2280374542), (6743147204, 6743147209)]
    ⟨100000000, [0, 1, 0, 0],
      [[33816490, -18467, 0], [-5314010, -13901, 0], [-966184, 1928, 0], [483092, 203, 0]], 39650⟩
    ⟨100000000, [0, -1, 0, 0],
      [[-33816277, 18467, 0], [5314010, 13901, 0], [966184, -1928, 0], [-483092, -203, 0]], -39649⟩
    (by decide +kernel)

theorem no_defE_19_4_2 : ¬ DefE G 19 4 2 :=
  no_defE_of_cert 1000000000
    [(-7027396191, -7019634388), (-3009657834, -2990334049), (2271246317, 2289490648), (6739801574, 6746483922)]
    ⟨1173000000000, [0, 1, 1, 0],
      [[823365914313, -295415664, 555528], [-11402753690, 6449683, 2105], [-28883867815, 35364192, -65786], [316552256, -1171890, 3631]], 82360⟩
    ⟨1173000000000, [0, -1, -1, 0],
      [[-823365507025, 295412828, -559287], [11402753416, -6449578, -1539], [28883867761, -35363956, 65799], [-316552247, 1171875, -3621]], -82359⟩
    (by decide +kernel)

theorem no_defE_19_4_4 : ¬ DefE G 19 4 4 :=
  no_defE_of_cert 100000000
    [(-703125785, -701573399), (-301930787, -298065966), (226210571, 229859491), (673644695, 674981180)]
    ⟨100000000, [2, 0, 2, 0],
      [[99266148, 16979, 13], [-1137211, 35414, 13], [-654732, -961, 2], [-1300319, 40, -5]], 116543⟩
    ⟨10000000000, [-2, 0, -2, 0],
      [[-9926576520, -1697186, 471], [113718272, -3541757, -2389], [65473786, 96217, 30], [130031667, -3991, 471]], -116542⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(19, 4) ≤ M(19, 4) - 6 = 117320`. -/
theorem upper_19_4 : DegreeDiameter.UpperBound 19 4 117320 := by
  have ht : 6 ≤ ∑ j ∈ Finset.range 4, (19 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 19 4 6 117320 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_19_4_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_4_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_4_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
