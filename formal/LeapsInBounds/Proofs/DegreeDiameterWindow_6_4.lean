module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(6, 4) ≤ M(6, 4) - 4 = 933`

Every order from `M(6, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_6_4_0 : ¬ DefE G 6 4 0 :=
  no_defE_of_cert 1000000000
    [(-3799423292, -3799423287), (-1769219222, -1769219217), (1059984936, 1059984941), (3508657568, 3508657573)]
    ⟨1000000, [0, 0, 0, 1],
      [[211059, 636, 0], [125141, -1048, 0], [47737, -631, 0], [10588, -165, 0]], 194⟩
    ⟨1000000, [0, 0, 0, -1],
      [[-210792, -636, 0], [-125141, 1048, 0], [-47737, 631, 0], [-10588, 165, 0]], -193⟩
    (by decide +kernel)

theorem no_defE_6_4_1 : ¬ DefE G 6 4 1 :=
  no_defE_of_cert 100000000
    [(-381313566, -378538943), (-180215832, -173617047), (103014201, 108956148), (349798627, 351916411)]
    ⟨10000000, [0, 1, 0, 0],
      [[3139235, -23846, 323], [-870905, -30538, -361], [-253855, 10047, -117], [330087, 1097, 226]], 290⟩
    ⟨1000000, [0, -1, 0, 0],
      [[-313902, 2385, -45], [87091, 3054, 37], [25385, -1005, 12], [-33009, -110, -22]], -289⟩
    (by decide +kernel)

theorem no_defE_6_4_2 : ¬ DefE G 6 4 2 :=
  no_defE_of_cert 1000000000
    [(-3826544833, -3771013905), (-1835031919, -1702967409), (999999994, 1118902378), (3487143445, 3529512248)]
    ⟨9000000000, [0, 1, 0, 0],
      [[2825995512, -21518662, 234325], [-784151739, -27551736, -323685], [-228568902, 9067241, -107737], [297263018, 989554, 207998]], 290⟩
    ⟨9000000000, [0, -1, 0, 0],
      [[-2825234683, 21549302, -352273], [784135868, 27518649, 305264], [228580927, -9052769, 109913], [-297287063, -991609, -201136]], -289⟩
    (by decide +kernel)

theorem no_defE_6_4_3 : ¬ DefE G 6 4 3 :=
  no_defE_of_cert 100000000
    [(-383966751, -375627435), (-186788423, -166956426), (96952381, 114803675), (347612182, 353970796)]
    ⟨1000000, [1, 0, 1, 0],
      [[475257, 1783, -7], [-38060, 4108, 4], [-22349, -372, 4], [-43657, 54, -28]], 451⟩
    ⟨1000000, [-1, 0, -1, 0],
      [[-474730, -1759, 26], [38035, -4120, -18], [22367, 377, 0], [43649, -55, 26]], -450⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(6, 4) ≤ M(6, 4) - 4 = 933`. -/
theorem upper_6_4 : DegreeDiameter.UpperBound 6 4 933 := by
  have ht : 4 ≤ ∑ j ∈ Finset.range 4, (6 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 6 4 4 933 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_6_4_0 (h.toDefE (by omega))
  · exact no_defE_6_4_1 (h.toDefE (by omega))
  · exact no_defE_6_4_2 (h.toDefE (by omega))
  · exact no_defE_6_4_3 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
