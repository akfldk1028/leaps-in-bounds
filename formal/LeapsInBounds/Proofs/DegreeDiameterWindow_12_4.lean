module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(12, 4) ≤ M(12, 4) - 6 = 17563`

Every order from `M(12, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_12_4_0 : ¬ DefE G 12 4 0 :=
  no_defE_of_cert 1000000000
    [(-5531779730, -5531779725), (-2431187756, -2431187751), (1714101341, 1714101346), (5248866135, 5248866140)]
    ⟨10000000, [0, 0, 0, 1],
      [[1774553, 2289, 0], [779032, -1351, 0], [213517, -621, 0], [34169, -118, 0]], 3109⟩
    ⟨1000000, [0, 0, 0, -1],
      [[-177441, -229, 0], [-77903, 135, 0], [-21352, 62, 0], [-3417, 12, 0]], -3108⟩
    (by decide +kernel)

theorem no_defE_12_4_1 : ¬ DefE G 12 4 1 :=
  no_defE_of_cert 1000000000
    [(-5535899091, -5527641501), (-2441313456, -2421052009), (1704673965, 1723511629), (5245443328, 5252277135)]
    ⟨100000000, [0, 0, 1, 0],
      [[35811927, -12696, 151], [5037067, 48427, 147], [-2556384, 4232, -39], [-941899, -1709, -23]], 6308⟩
    ⟨100000000, [0, 0, -1, 0],
      [[-35811813, 12696, -164], [-5037067, -48427, -147], [2556384, -4232, 39], [941899, 1709, 23]], -6307⟩
    (by decide +kernel)

theorem no_defE_12_4_2 : ¬ DefE G 12 4 2 :=
  no_defE_of_cert 100000000
    [(-553999981, -552348418), (-245142970, -241090563), (169522902, 173290528), (524200860, 525567643)]
    ⟨1000000000, [0, 1, 0, 0],
      [[330218523, -507145, 1561], [-66059780, -461943, -1444], [-14499354, 88270, -264], [10131204, 10045, 293]], 5789⟩
    ⟨100000000, [0, -1, 0, 0],
      [[-33021722, 50716, -169], [6605978, 46192, 143], [1449936, -8826, 26], [-1013121, -1004, -29]], -5788⟩
    (by decide +kernel)

theorem no_defE_12_4_3 : ¬ DefE G 12 4 3 :=
  no_defE_of_cert 100000000
    [(-554408212, -551930753), (-246153707, -240074803), (168576603, 174228278), (523856183, 525906413)]
    ⟨10000000, [1, 0, 1, 0],
      [[4923471, 2784, -7], [-118435, 5970, 9], [-68528, -261, 0], [-135485, 18, -3]], 8669⟩
    ⟨10000000, [-1, 0, -1, 0],
      [[-4923146, -2783, 3], [118433, -5971, -9], [68528, 261, 0], [135486, -18, 3]], -8668⟩
    (by decide +kernel)

theorem no_defE_12_4_4 : ¬ DefE G 12 4 4 :=
  no_defE_of_cert 100000000
    [(-554814620, -551511135), (-247163611, -239057865), (167628454, 175164452), (523510294, 526244031)]
    ⟨100000000, [2, 1, 3, 0],
      [[167301154, -7735, 180], [-3937256, 121674, 180], [-5377050, 7835, -66], [-2638565, -352, -63]], 29431⟩
    ⟨100000000, [-2, -1, -3, 0],
      [[-167300189, 7768, -160], [3937282, -121657, -184], [5377060, -7833, 66], [2638566, 351, 63]], -29430⟩
    (by decide +kernel)

theorem no_defE_12_4_5 : ¬ DefE G 12 4 5 :=
  no_defE_of_cert 100000000
    [(-555219224, -551089541), (-248172740, -238039689), (166678407, 176099097), (523163184, 526580506)]
    ⟨1000000000, [1, 0, 1, 0],
      [[492337665, 279130, 402], [-11843884, 597051, 402], [-6852081, -26082, 144], [-13549398, 1754, -376]], 8668⟩
    ⟨1000000000, [-1, 0, -1, 0],
      [[-492323004, -278508, 372], [11841746, -597428, -913], [6852999, 26169, -5], [13549162, -1763, 347]], -8667⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(12, 4) ≤ M(12, 4) - 6 = 17563`. -/
theorem upper_12_4 : DegreeDiameter.UpperBound 12 4 17563 := by
  have ht : 6 ≤ ∑ j ∈ Finset.range 4, (12 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 12 4 6 17563 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_12_4_0 (h.toDefE (by omega))
  · exact no_defE_12_4_1 (h.toDefE (by omega))
  · exact no_defE_12_4_2 (h.toDefE (by omega))
  · exact no_defE_12_4_3 (h.toDefE (by omega))
  · exact no_defE_12_4_4 (h.toDefE (by omega))
  · exact no_defE_12_4_5 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
