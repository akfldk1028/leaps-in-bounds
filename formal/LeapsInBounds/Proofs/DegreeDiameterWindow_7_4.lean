module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(7, 4) ≤ M(7, 4) - 6 = 1808`

Every order from `M(7, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_7_4_0 : ¬ DefE G 7 4 0 :=
  no_defE_of_cert 1000000000
    [(-4140260568, -4140260563), (-1899826608, -1899826603), (1188191119, 1188191124), (3851896047, 3851896052)]
    ⟨1000000, [0, 1, 0, 0],
      [[317963, -1688, 0], [-82689, -1981, 0], [-22613, 573, 0], [25130, 65, 0]], 572⟩
    ⟨1000000, [0, -1, 0, 0],
      [[-317825, 1688, 0], [82689, 1981, 0], [22613, -573, 0], [-25130, -65, 0]], -571⟩
    (by decide +kernel)

theorem no_defE_7_4_2 : ¬ DefE G 7 4 2 :=
  no_defE_of_cert 100000000
    [(-416089783, -411895556), (-194997826, -184941529), (114226008, 123355475), (383537906, 386805304)]
    ⟨10000000, [0, 0, 0, 1],
      [[2010360, 5345, -76], [1118123, -6514, 81], [396346, -3701, 50], [81693, -900, 13]], 360⟩
    ⟨10000000, [0, 0, 0, -1],
      [[-2010215, -5348, 63], [-1118115, 6514, -86], [-396345, 3701, -51], [-81693, 900, -13]], -359⟩
    (by decide +kernel)

theorem no_defE_7_4_4 : ¬ DefE G 7 4 4 :=
  no_defE_of_cert 100000000
    [(-418091870, -409692407), (-200000003, -179861174), (109566099, 127844331), (381848079, 388386945)]
    ⟨1000000, [1, 0, 1, 0],
      [[481154, 1175, 2], [-29089, 2635, 2], [-17001, -202, 2], [-33338, 24, -10]], 880⟩
    ⟨10000000, [-1, 0, -1, 0],
      [[-4809186, -11612, 95], [290681, -26446, -97], [170148, 2055, 0], [333332, -250, 95]], -879⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(7, 4) ≤ M(7, 4) - 6 = 1808`. -/
theorem upper_7_4 : DegreeDiameter.UpperBound 7 4 1808 := by
  have ht : 6 ≤ ∑ j ∈ Finset.range 4, (7 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 7 4 6 1808 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_7_4_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_4_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_4_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
