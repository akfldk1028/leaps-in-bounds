module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowCuts
import Mathlib.Tactic

/-!
# `N(8, 4) ≤ M(8, 4) - 6 = 3195`

Every order from `M(8, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_8_4_0 : ¬ DefE G 8 4 0 :=
  no_defE_of_cert 1000000000
    [(-4454434762, -4454434757), (-2019977177, -2019977172), (1306627379, 1306627384), (4167784550, 4167784555)]
    ⟨1000000, [1, 0, 0, 0],
      [[137605, 979, 0], [-77630, 358, 0], [28566, -262, 0], [-8269, 96, 0]], 443⟩
    ⟨1000000, [-1, 0, 0, 0],
      [[-137527, -979, 0], [77630, -358, 0], [-28566, 262, 0], [8269, -96, 0]], -442⟩
    (by decide +kernel)

theorem no_defE_8_4_1 : ¬ DefE G 8 4 1 :=
  no_defE_of_cert 100000000
    [(-446265679, -444611694), (-203991337, -199999999), (128834798, 132482384), (416120647, 417430880)]
    ⟨10000000, [1, 0, 0, 0],
      [[1375530, 9793, -145], [-776344, 3584, -44], [285700, -2625, 37], [-82709, 958, -14]], 443⟩
    ⟨10000000, [-1, 0, 0, 0],
      [[-1375468, -9793, 134], [776344, -3584, 47], [-285700, 2625, -38], [82709, -958, 14]], -442⟩
    (by decide +kernel)

theorem no_defE_8_4_2 : ¬ DefE G 8 4 2 :=
  no_defE_of_cert 100000000
    [(-447078580, -443770040), (-205981555, -197997481), (126998028, 134294253), (415457342, 418078033)]
    ⟨100000000, [0, 1, 0, 0],
      [[32126877, -125261, 831], [-7863732, -137319, -953], [-2035881, 35676, -236], [1996238, 4102, 356]], 1022⟩
    ⟨10000000, [0, -1, 0, 0],
      [[-3212567, 12530, -101], [786372, 13728, 93], [203589, -3566, 24], [-199626, -410, -35]], -1021⟩
    (by decide +kernel)

theorem no_defE_8_4_3 : ¬ DefE G 8 4 3 :=
  no_defE_of_cert 100000000
    [(-447882449, -442918205), (-207969065, -195989449), (125151874, 136098852), (414788418, 418720024)]
    ⟨10000000, [1, 0, 1, 0],
      [[4849896, 8133, 13], [-231664, 18084, 13], [-134956, -1209, 13], [-265200, 127, -45]], 1562⟩
    ⟨1000000, [-1, 0, -1, 0],
      [[-484822, -810, 4], [23156, -1811, -5], [13500, 122, 0], [26518, -13, 4]], -1561⟩
    (by decide +kernel)

theorem no_defE_8_4_4 : ¬ DefE G 8 4 4 :=
  no_defE_of_cert 100000000
    [(-448677535, -442055868), (-209954553, -193975183), (123295765, 137896665), (414113756, 419356954)]
    ⟨10000000, [2, 1, 3, 0],
      [[16386060, 2034, 97], [-704575, 36982, 97], [-894430, 2558, -61], [-513237, -165, -73]], 5263⟩
    ⟨100000000, [-2, -1, -3, 0],
      [[-163851781, -19283, -351], [7045992, -369740, -1129], [8944557, -25543, 636], [5132359, 1646, 724]], -5262⟩
    (by decide +kernel)

private def c_8_4_5_1 : Cert :=
  ⟨10000000000, [1, 0, 0, 0],
      [[1375055039, 9793885, -134809], [-776551954, 3593446, -58720], [285854930, -2628731, 29385], [-82764788, 959383, -12595], [0, 0, 0], [0, 0, 0], [0, 0, -203], [0, 0, 0], [0, 0, 0]], 443⟩

private def c_8_4_5_2 : Cert :=
  ⟨10000000000, [-1, 0, 0, 0],
      [[-1374680440, -9848335, 15329], [776548754, -3591068, -68760], [-285872454, 2633375, -38127], [82755417, -957106, -2612], [0, 0, -388], [0, 0, -2450], [0, 0, 0], [0, 0, -327], [0, 0, 0]], -440⟩

private def c_8_4_5_3 : Cert :=
  ⟨100000000, [0, 1, 0, 0],
      [[32131588, -128092, 0], [-7863237, -140396, -910], [-2036223, 32633, -606], [1997284, 910, 0], [0, 0, -87], [0, -459, -38], [0, 0, 0], [0, 0, 0], [0, 0, 0]], 1022⟩

private def c_8_4_5_4 : Cert :=
  ⟨10000000, [0, -1, 0, 0],
      [[-3212339, 12556, -40], [786408, 13745, 0], [203756, -3568, 0], [-199754, -409, -33], [0, 0, 0], [0, 0, 0], [0, 0, -1], [0, 0, 0], [0, 0, 0]], -1019⟩

private def c_8_4_5_5 : Cert :=
  ⟨1000000000, [0, 0, 1, 0],
      [[347435791, -169606, 0], [54506753, 1451455, 0], [-42083724, 141469, -3574], [-18250405, -83044, -2482], [0, 0, 0], [0, 0, 0], [0, 0, -30], [0, 0, -28], [0, 0, 0]], 1120⟩

private def c_8_4_5_6 : Cert :=
  ⟨1000000000, [0, 0, -1, 0],
      [[-347410052, 170976, -8034], [-54508977, -1450668, -11856], [42084330, -141281, 2074], [18250544, 83053, 1113], [0, 0, -360], [0, 0, -175], [0, 0, 0], [0, 0, 0], [0, 0, 0]], -1118⟩

private def c_8_4_5_7 : Cert :=
  ⟨1000000000, [0, 0, 0, 1],
      [[193804935, 443428, -4970], [101804724, -435497, 209], [33868347, -235537, 209], [6553124, -53807, 128], [0, 0, -344], [0, 0, -42], [0, 0, -48], [0, 0, 0], [0, 0, 0]], 615⟩

private def c_8_4_5_8 : Cert :=
  ⟨100000000, [0, 0, 0, -1],
      [[-19380219, -47338, 0], [-10178685, 40642, 0], [-3386545, 20554, -252], [-655377, 2370, -68], [0, 0, -11], [0, -432, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]], -613⟩

private def c_8_4_5_9 : Cert :=
  ⟨1000000000, [-1, 1, -1, 1],
      [[30232589, -1605337, 0], [46307136, -3614884, -19955], [27009678, 245190, -8527], [53054271, -25478, 0], [0, 0, -1970], [0, 0, -883], [0, 0, 0], [0, 0, 0], [0, 0, 0]], 75⟩

private def c_8_4_5_10 : Cert :=
  ⟨1000000000, [1, -1, 0, 1],
      [[-300218923, -41639719, -33766], [-207399519, -6089449, 2424], [-227403801, 6531244, 2424], [30007682, 1078, -3417], [0, 0, -50], [0, 0, 0], [-7386232, 0, -147], [0, 0, 0], [0, 0, 0]], 36⟩

theorem no_defE_8_4_5 : ¬ DefE G 8 4 5 := by
  intro h
  have hm : moore 8 4 = 3201 := by decide +kernel
  have n : Fintype.card V = 3196 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 100000000)
    (win := [(-449464081, -441182688), (-211938710, -191953947), (121429107, 139688172), (413433226, 419988922)]) (by decide +kernel)
  rw [n] at total H
  have Hc : ∀ c ∈ [c_8_4_5_1, c_8_4_5_2, c_8_4_5_3, c_8_4_5_4, c_8_4_5_5, c_8_4_5_6, c_8_4_5_7, c_8_4_5_8, c_8_4_5_9, c_8_4_5_10],
      ∑ s ∈ Finset.range 4, c.wt s * (N s : ℤ) < c.limit := by
    simp only [List.forall_mem_cons]
    exact ⟨H c_8_4_5_1 (by decide +kernel),
      H c_8_4_5_2 (by decide +kernel),
      H c_8_4_5_3 (by decide +kernel),
      H c_8_4_5_4 (by decide +kernel),
      H c_8_4_5_5 (by decide +kernel),
      H c_8_4_5_6 (by decide +kernel),
      H c_8_4_5_7 (by decide +kernel),
      H c_8_4_5_8 (by decide +kernel),
      H c_8_4_5_9 (by decide +kernel),
      H c_8_4_5_10 (by decide +kernel),
      fun _ h => nomatch h⟩
  exact cuts_exclude _ N total Hc (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(8, 4) ≤ M(8, 4) - 6 = 3195`. -/
theorem upper_8_4 : DegreeDiameter.UpperBound 8 4 3195 := by
  have ht : 6 ≤ ∑ j ∈ Finset.range 4, (8 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 8 4 6 3195 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_8_4_0 (h.toDefE (by omega))
  · exact no_defE_8_4_1 (h.toDefE (by omega))
  · exact no_defE_8_4_2 (h.toDefE (by omega))
  · exact no_defE_8_4_3 (h.toDefE (by omega))
  · exact no_defE_8_4_4 (h.toDefE (by omega))
  · exact no_defE_8_4_5 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
