module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowCuts
import Mathlib.Tactic

/-!
# `N(4, 4) ≤ M(4, 4) - 5 = 156`

Every order from `M(4, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_4_4_0 : ¬ DefE G 4 4 0 :=
  no_defE_of_cert 1000000000
    [(-3000000003, -2999999998), (-1460504873, -1460504868), (760876719, 760876724), (2699628146, 2699628151)]
    ⟨1000000, [0, 0, 0, 1],
      [[250235, 427, 0], [173757, -4014, 0], [80479, -2789, 0], [21753, -882, 0]], 38⟩
    ⟨1000000, [0, 0, 0, -1],
      [[-248682, -427, 0], [-173757, 4014, 0], [-80479, 2789, 0], [-21753, 882, 0]], -37⟩
    (by decide +kernel)

theorem no_defE_4_4_1 : ¬ DefE G 4 4 1 :=
  no_defE_of_cert 100000000
    [(-302935456, -296863395), (-153071199, -138989280), (69829219, 82192779), (267741815, 272095517)]
    ⟨100000, [0, 1, 0, 0],
      [[30404, -581, 17], [-9352, -1009, -20], [-3249, 479, -13], [7065, 40, 38]], 47⟩
    ⟨1000000, [0, -1, 0, 0],
      [[-303916, 5810, -443], [93516, 10090, 226], [32492, -4788, 120], [-70651, -405, -344]], -46⟩
    (by decide +kernel)

theorem no_defE_4_4_2 : ¬ DefE G 4 4 2 :=
  no_defE_of_cert 100000000
    [(-305699969, -293485601), (-160124876, -131814185), (63365787, 88187967), (265422509, 274148367)]
    ⟨1000000, [0, 1, 0, 0],
      [[304652, -5859, 358], [-93759, -10197, -214], [-32618, 4835, -140], [70983, 394, 358]], 47⟩
    ⟨100000, [0, -1, 0, 0],
      [[-30388, 600, -30], [9369, 1019, 14], [3265, -483, 14], [-7107, -42, -38]], -46⟩
    (by decide +kernel)

private def c_4_4_3_1 : Cert :=
  ⟨1000000, [1, 0, 0, 0],
      [[150627, 4792, -361, 12], [-122013, 3591, -283, 12], [61432, -3204, 262, -24], [-30830, 2085, -177, 12]], 26⟩

private def c_4_4_3_2 : Cert :=
  ⟨1000000, [-1, 0, 0, 0],
      [[-148822, -4675, 182, -86], [122611, -3359, 182, -71], [-61084, 3313, -328, 0], [30884, -2066, 182, -23]], -23⟩

private def c_4_4_3_3 : Cert :=
  ⟨1000000, [0, 1, 0, 0],
      [[304981, -6029, 374, -34], [-94044, -10312, -230, -55], [-32755, 4921, -131, 24], [71416, 386, 374, 4]], 47⟩

private def c_4_4_3_4 : Cert :=
  ⟨1000000, [0, -1, 0, 0],
      [[-303531, 6372, -336, 0], [94348, 10468, 99, 0], [33013, -4866, 99, -59], [-71320, -353, -375, 0]], -45⟩

private def c_4_4_3_5 : Cert :=
  ⟨1000000, [0, 0, 1, 0],
      [[296694, 988, 157, 0], [41726, 10918, 157, 0], [-109293, 1164, -271, -7], [-62476, -1585, -266, -19]], 51⟩

private def c_4_4_3_6 : Cert :=
  ⟨10000000, [0, 0, -1, 0],
      [[-2953946, -6262, -119, 75], [-416300, -108437, -2900, -443], [1094822, -11371, 2553, -28], [624564, 15654, 2389, 75]], -49⟩

private def c_4_4_3_7 : Cert :=
  ⟨1000000, [0, 0, 0, 1],
      [[249522, 377, 17, -7], [174240, -4011, 161, -2], [80960, -2859, 161, -13], [21866, -878, 38, 0]], 38⟩

private def c_4_4_3_8 : Cert :=
  ⟨1000000, [0, 0, 0, -1],
      [[-249091, -448, 0, 2], [-174327, 4085, -198, 5], [-80899, 2838, -146, 5], [-21866, 889, -51, 4]], -36⟩

private def c_4_4_3_9 : Cert :=
  ⟨1000000, [0, 1, -2, 2],
      [[212344, -6337, 214, -4], [171456, -40207, -410, -182], [348060, -2987, 681, 13], [240115, 1771, 948, 13]], 22⟩

private def c_4_4_3_10 : Cert :=
  ⟨10000000, [0, 2, 1, 5],
      [[21522252, -92040, 7333, -1295], [7251858, -300044, 7333, -959], [2296078, -32232, 2270, 0], [1897748, -52251, 7333, -171]], 327⟩

theorem no_defE_4_4_3 : ¬ DefE G 4 4 3 := by
  intro h
  have hm : moore 4 4 = 161 := by decide +kernel
  have n : Fintype.card V = 158 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 10000000)
    (win := [(-30831699, -28981161), (-16729300, -12444430), (5663271, 9411172), (26299289, 27612858)]) (by decide +kernel)
  rw [n] at total H
  have Hc : ∀ c ∈ [c_4_4_3_1, c_4_4_3_2, c_4_4_3_3, c_4_4_3_4, c_4_4_3_5, c_4_4_3_6, c_4_4_3_7, c_4_4_3_8, c_4_4_3_9, c_4_4_3_10],
      ∑ s ∈ Finset.range 4, c.wt s * (N s : ℤ) < c.limit := by
    simp only [List.forall_mem_cons]
    exact ⟨H c_4_4_3_1 (by decide +kernel),
      H c_4_4_3_2 (by decide +kernel),
      H c_4_4_3_3 (by decide +kernel),
      H c_4_4_3_4 (by decide +kernel),
      H c_4_4_3_5 (by decide +kernel),
      H c_4_4_3_6 (by decide +kernel),
      H c_4_4_3_7 (by decide +kernel),
      H c_4_4_3_8 (by decide +kernel),
      H c_4_4_3_9 (by decide +kernel),
      H c_4_4_3_10 (by decide +kernel),
      fun _ h => nomatch h⟩
  exact cuts_exclude _ N total Hc (by decide +kernel) (by decide +kernel)

private def c_4_4_4_1 : Cert :=
  ⟨10000000, [1, 0, 0, 0],
      [[1516343, 44842, -3133], [-1223804, 37744, -5678], [616500, -30679, 168], [-307450, 19776, -1548], [0, 0, -933], [0, 0, 0], [0, 0, -202], [0, 0, 0], [0, 0, 0]], 26⟩

private def c_4_4_4_2 : Cert :=
  ⟨10000000, [-1, 0, 0, 0],
      [[-1487950, -52629, 1259], [1212185, -41878, 1259], [-611329, 28898, -2387], [310817, -19711, 1259], [0, 0, -569], [0, 0, 0], [0, -821, 0], [0, 0, -18], [0, 0, 0]], -23⟩

private def c_4_4_4_3 : Cert :=
  ⟨10000000, [0, 1, 0, 0],
      [[3067018, -60644, 2529], [-946022, -104800, -4256], [-329970, 51330, -2496], [715873, 4420, 2529], [0, 0, -691], [0, 0, -242], [0, 0, 0], [0, 0, 0], [0, 0, 0]], 47⟩

private def c_4_4_4_4 : Cert :=
  ⟨1000000, [0, -1, 0, 0],
      [[-303731, 6118, -286], [93976, 10478, 0], [33030, -4951, 0], [-71903, -383, -324], [0, 0, 0], [0, 0, 0], [0, 0, -25], [0, 0, 0], [0, 0, 0]], -45⟩

private def c_4_4_4_5 : Cert :=
  ⟨10000000, [0, 0, 1, 0],
      [[2968896, 9158, 0], [420012, 109042, 0], [-1097570, 11428, -3572], [-626226, -15347, -1752], [0, 0, 0], [0, 0, 0], [0, 0, -188], [0, 0, -62], [0, 0, 0]], 51⟩

private def c_4_4_4_6 : Cert :=
  ⟨1000000, [0, 0, -1, 0],
      [[-294733, -624, -28], [-42095, -10826, -516], [109707, -1109, 67], [62732, 1545, 67], [0, 0, -37], [0, 0, -48], [0, 0, 0], [0, 0, 0], [0, 0, 0]], -48⟩

private def c_4_4_4_7 : Cert :=
  ⟨10000000, [0, 0, 0, 1],
      [[2498086, 5598, -608], [1743529, -41098, 91], [810729, -28244, 91], [219934, -8655, -306], [0, 0, -192], [0, 0, -294], [0, 0, -55], [0, 0, 0], [0, 0, 0]], 38⟩

private def c_4_4_4_8 : Cert :=
  ⟨1000000, [0, 0, 0, -1],
      [[-249172, -646, 0], [-174135, 3860, -111], [-81042, 2629, -143], [-21946, 670, -49], [0, 0, 0], [0, -77, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]], -36⟩

private def c_4_4_4_9 : Cert :=
  ⟨10000000, [-1, 0, -1, 1],
      [[-1955498, -50979, 1752], [2544748, -183324, -2216], [1293699, -7834, -874], [1156329, -13494, 1752], [0, 0, -1214], [0, 0, -553], [0, 0, 0], [0, 0, 0], [0, 0, 0]], -36⟩

theorem no_defE_4_4_4 : ¬ DefE G 4 4 4 := by
  intro h
  have hm : moore 4 4 = 161 := by decide +kernel
  have n : Fintype.card V = 157 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 10000000)
    (win := [(-31080511, -28576236), (-17467604, -11678177), (4954454, 10000001), (26043839, 27804234)]) (by decide +kernel)
  rw [n] at total H
  have Hc : ∀ c ∈ [c_4_4_4_1, c_4_4_4_2, c_4_4_4_3, c_4_4_4_4, c_4_4_4_5, c_4_4_4_6, c_4_4_4_7, c_4_4_4_8, c_4_4_4_9],
      ∑ s ∈ Finset.range 4, c.wt s * (N s : ℤ) < c.limit := by
    simp only [List.forall_mem_cons]
    exact ⟨H c_4_4_4_1 (by decide +kernel),
      H c_4_4_4_2 (by decide +kernel),
      H c_4_4_4_3 (by decide +kernel),
      H c_4_4_4_4 (by decide +kernel),
      H c_4_4_4_5 (by decide +kernel),
      H c_4_4_4_6 (by decide +kernel),
      H c_4_4_4_7 (by decide +kernel),
      H c_4_4_4_8 (by decide +kernel),
      H c_4_4_4_9 (by decide +kernel),
      fun _ h => nomatch h⟩
  exact cuts_exclude _ N total Hc (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(4, 4) ≤ M(4, 4) - 5 = 156`. -/
theorem upper_4_4 : DegreeDiameter.UpperBound 4 4 156 := by
  have ht : 5 ≤ ∑ j ∈ Finset.range 4, (4 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 4 4 5 156 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_4_4_0 (h.toDefE (by omega))
  · exact no_defE_4_4_1 (h.toDefE (by omega))
  · exact no_defE_4_4_2 (h.toDefE (by omega))
  · exact no_defE_4_4_3 (h.toDefE (by omega))
  · exact no_defE_4_4_4 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
