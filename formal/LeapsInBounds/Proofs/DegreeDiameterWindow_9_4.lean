module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowCuts
import Mathlib.Tactic

/-!
# `N(9, 4) ≤ M(9, 4) - 6 = 5260`

Every order from `M(9, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_9_4_0 : ¬ DefE G 9 4 0 :=
  no_defE_of_cert 1000000000
    [(-4747347558, -4747347553), (-2131867004, -2131866999), (1417232097, 1417232102), (4461982455, 4461982460)]
    ⟨1000000, [0, 0, 1, 0],
      [[351346, -165, 0], [53655, 1050, 0], [-36286, 99, 0], [-15012, -52, 0]], 1861⟩
    ⟨1000000, [0, 0, -1, 0],
      [[-351299, 165, 0], [-53655, -1050, 0], [36286, -99, 0], [15012, 52, 0]], -1860⟩
    (by decide +kernel)

theorem no_defE_9_4_2 : ¬ DefE G 9 4 2 :=
  no_defE_of_cert 100000000
    [(-476070018, -473375787), (-216449236, -209913254), (138710129, 144715453), (445109570, 447273143)]
    ⟨100000000, [1, 0, 0, 0],
      [[13632908, 75640, -818], [-7267197, 25410, -245], [2524103, -17674, 191], [-673602, 5927, -67]], 721⟩
    ⟨100000000, [-1, 0, 0, 0],
      [[-13632376, -75655, 768], [7267165, -25411, 257], [-2524100, 17676, -193], [673603, -5928, 67]], -720⟩
    (by decide +kernel)

private def c_9_4_4_1 : Cert :=
  ⟨100000000, [1, 0, 0, 0],
      [[13631326, 75681, -801, 1], [-7267658, 25421, -243, 1], [2524483, -17681, 191, -2], [-673739, 5931, -68, 1]], 722⟩

private def c_9_4_4_2 : Cert :=
  ⟨100000000, [-1, 0, 0, 0],
      [[-13629893, -75702, 742, -8], [7267360, -25445, 273, 0], [-2524439, 17704, -196, 0], [673734, -5938, 68, 0]], -719⟩

private def c_9_4_4_3 : Cert :=
  ⟨1000000000, [0, 1, 0, 0],
      [[324075471, -963867, 5146, 15], [-74965951, -996944, -5314, -147], [-18497219, 236432, -1219, 15], [16344732, 27205, 1658, 15]], 1699⟩

private def c_9_4_4_4 : Cert :=
  ⟨1000000000, [0, -1, 0, 0],
      [[-324033859, 963819, -103, 0], [74952561, 997930, 2311, 0], [18502014, -236172, 2311, -58], [-16345493, -27243, -1973, -12]], -1697⟩

private def c_9_4_4_5 : Cert :=
  ⟨1000000000, [0, 0, 1, 0],
      [[351348439, -163386, 5439, 6], [53678049, 1051098, 5439, 6], [-36293581, 99719, -1893, 6], [-15016753, -52156, -1313, -18]], 1860⟩

private def c_9_4_4_6 : Cert :=
  ⟨100000000, [0, 0, -1, 0],
      [[-35134024, 16488, -513, 0], [-5367764, -105104, -573, -12], [3629425, -9949, 194, 0], [1501674, 5215, 129, 1]], -1858⟩

private def c_9_4_4_7 : Cert :=
  ⟨100000000, [0, 0, 0, 1],
      [[18829155, 37028, -155, 0], [9395953, -30789, 151, 0], [2954749, -15902, 151, -2], [540940, -3443, 21, 0]], 985⟩

private def c_9_4_4_8 : Cert :=
  ⟨1000000000, [0, 0, 0, -1],
      [[-188277413, -370902, 2558, 7], [-93963282, 308216, -2198, 7], [-29546629, 158971, -1240, 7], [-5409588, 34415, -289, 7]], -983⟩

private def c_9_4_4_9 : Cert :=
  ⟨100000000, [7, -3, 20, -20],
      [[324352205, -245347, 5575, -721], [-108938899, 3198354, 5575, 0], [-108456992, 322901, -5005, -79], [-50471722, -1957, -4170, -22]], 17445⟩

theorem no_defE_9_4_4 : ¬ DefE G 9 4 4 := by
  intro h
  have hm : moore 9 4 = 5266 := by decide +kernel
  have n : Fintype.card V = 5262 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 100000000)
    (win := [(-477382610, -471991998), (-219703527, -206626186), (135674098, 147688870), (444006656, 448334699)]) (by decide +kernel)
  rw [n] at total H
  have Hc : ∀ c ∈ [c_9_4_4_1, c_9_4_4_2, c_9_4_4_3, c_9_4_4_4, c_9_4_4_5, c_9_4_4_6, c_9_4_4_7, c_9_4_4_8, c_9_4_4_9],
      ∑ s ∈ Finset.range 4, c.wt s * (N s : ℤ) < c.limit := by
    simp only [List.forall_mem_cons]
    exact ⟨H c_9_4_4_1 (by decide +kernel),
      H c_9_4_4_2 (by decide +kernel),
      H c_9_4_4_3 (by decide +kernel),
      H c_9_4_4_4 (by decide +kernel),
      H c_9_4_4_5 (by decide +kernel),
      H c_9_4_4_6 (by decide +kernel),
      H c_9_4_4_7 (by decide +kernel),
      H c_9_4_4_8 (by decide +kernel),
      H c_9_4_4_9 (by decide +kernel),
      fun _ h => nomatch h⟩
  exact cuts_exclude _ N total Hc (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(9, 4) ≤ M(9, 4) - 6 = 5260`. -/
theorem upper_9_4 : DegreeDiameter.UpperBound 9 4 5260 := by
  have ht : 6 ≤ ∑ j ∈ Finset.range 4, (9 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 9 4 6 5260 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_9_4_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_9_4_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_9_4_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
