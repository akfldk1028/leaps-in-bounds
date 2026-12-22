module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(18, 4) ≤ M(18, 4) - 5 = 93956`

Every order from `M(18, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_18_4_0 : ¬ DefE G 18 4 0 :=
  no_defE_of_cert 1000000000
    [(-6830775455, -6830775450), (-2926509205, -2926509200), (2207118282, 2207118287), (6550166368, 6550166373)]
    ⟨10000000, [1, 0, 0, 0],
      [[1326785, 1704, 0], [-504670, 376, 0], [123490, -186, 0], [-21179, 40, 0]], 12475⟩
    ⟨10000000, [-1, 0, 0, 0],
      [[-1326758, -1704, 0], [504670, -376, 0], [-123490, 186, 0], [21179, -40, 0]], -12474⟩
    (by decide +kernel)

theorem no_defE_18_4_1 : ¬ DefE G 18 4 1 :=
  no_defE_of_cert 1000000000
    [(-6832891382, -6828655562), (-2931772767, -2921243189), (2202153773, 2212079092), (6548349237, 6551980797)]
    ⟨1000000000, [1, 0, 0, 0],
      [[132676857, 170451, -395], [-50467059, 37587, -77], [12349077, -18609, 43], [-2117915, 3961, -10]], 12475⟩
    ⟨1000000000, [-1, 0, 0, 0],
      [[-132676644, -170451, 390], [50467059, -37587, 77], [-12349077, 18609, -43], [2117915, -3961, 10]], -12474⟩
    (by decide +kernel)

theorem no_defE_18_4_2 : ¬ DefE G 18 4 2 :=
  no_defE_of_cert 1000000000
    [(-6835003368, -6826531693), (-2937033934, -2915974673), (2197185515, 2217036240), (6546529387, 6553792526)]
    ⟨1000000000, [1, 0, 0, 0],
      [[132676469, 170452, -393], [-50467137, 37588, -77], [12349120, -18609, 43], [-2117925, 3961, -10]], 12475⟩
    ⟨1000000000, [-1, 0, 0, 0],
      [[-132676242, -170454, 388], [50467135, -37588, 78], [-12349120, 18609, -43], [2117925, -3961, 10]], -12474⟩
    (by decide +kernel)

theorem no_defE_18_4_3 : ¬ DefE G 18 4 3 :=
  no_defE_of_cert 100000000
    [(-683711146, -682440380), (-294229278, -291070358), (219221344, 222198980), (654470678, 655560159)]
    ⟨1000000000, [1, 1, 1, 0],
      [[833346879, -110322, 0], [-60746635, 44072, -100], [-13709571, 17141, -23], [-1815810, 2707, -2]], 78314⟩
    ⟨1000000000, [-1, -1, -1, 0],
      [[-833343522, 110318, -203], [60746786, -44071, 75], [13709518, -17141, 32], [1815793, -2707, 5]], -78313⟩
    (by decide +kernel)

theorem no_defE_18_4_4 : ¬ DefE G 18 4 4 :=
  no_defE_of_cert 100000000
    [(-683921562, -682227191), (-294754931, -290542990), (218723755, 222693976), (654288147, 655740796)]
    ⟨1000000000, [1, 0, 1, 0],
      [[496004833, 97507, 81], [-6192303, 203978, 81], [-3566713, -5858, 16], [-7080695, 257, -34]], 46641⟩
    ⟨100000000, [-1, 0, -1, 0],
      [[-49599875, -9750, 3], [619194, -20399, -14], [356676, 586, 0], [708069, -26, 3]], -46640⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(18, 4) ≤ M(18, 4) - 5 = 93956`. -/
theorem upper_18_4 : DegreeDiameter.UpperBound 18 4 93956 := by
  have ht : 5 ≤ ∑ j ∈ Finset.range 4, (18 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 18 4 5 93956 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_18_4_0 (h.toDefE (by omega))
  · exact no_defE_18_4_1 (h.toDefE (by omega))
  · exact no_defE_18_4_2 (h.toDefE (by omega))
  · exact no_defE_18_4_3 (h.toDefE (by omega))
  · exact no_defE_18_4_4 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
