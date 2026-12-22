module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowCuts
import Mathlib.Tactic

/-!
# `N(5, 4) ≤ M(5, 4) - 6 = 420`

Every order from `M(5, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_5_4_0 : ¬ DefE G 5 4 0 :=
  no_defE_of_cert 1000000000
    [(-3423777341, -3423777336), (-1624741920, -1624741915), (919110687, 919110692), (3129408564, 3129408569)]
    ⟨1000000, [0, 0, 1, 0],
      [[320195, 73, 0], [50622, 5469, 0], [-78592, 577, 0], [-40952, -573, 0]], 141⟩
    ⟨1000000, [0, 0, -1, 0],
      [[-319608, -73, 0], [-50622, -5469, 0], [78592, -577, 0], [40952, 573, 0]], -140⟩
    (by decide +kernel)

theorem no_defE_5_4_2 : ¬ DefE G 5 4 2 := by
  intro h
  have hm : moore 5 4 = 426 := by decide +kernel
  have n : Fintype.card V = 424 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 100000000)
    (win := [(-346149126, -338318467), (-171646306, -153221435), (83591454, 100000001), (309964772, 315779106)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000, [0, 1, 0, 0],
      [[30929709, -359766, 7740], [-9140188, -518792, -8243], [-2877858, 200269, -3467], [4610749, 20182, 7740]], 129⟩
    (by decide +kernel)
  have b2 := H ⟨100000000, [0, -1, 0, 0],
      [[-30917879, 361401, -9515], [9139409, 517636, 7284], [2878427, -199671, 3578], [-4611781, -20370, -7658]], -128⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

private def c_5_4_4_1 : Cert :=
  ⟨10000000, [1, 0, 0, 0],
      [[1450064, 28368, -1187, 14], [-1037350, 15970, -667, 14], [475987, -13737, 627, -34], [-196675, 7289, -345, 14]], 64⟩

private def c_5_4_4_2 : Cert :=
  ⟨10000000, [-1, 0, 0, 0],
      [[-1442002, -27280, 759, -199], [1040882, -15113, 389, -117], [-474122, 14061, -790, 0], [197025, -7220, 330, -26]], -61⟩

private def c_5_4_4_3 : Cert :=
  ⟨10000000, [0, 1, 0, 0],
      [[3097727, -35933, 797, -130], [-917182, -52568, -767, -59], [-287970, 20408, -378, 17], [462477, 1915, 797, 17]], 129⟩

private def c_5_4_4_4 : Cert :=
  ⟨10000000, [0, -1, 0, 0],
      [[-3089364, 37448, -589, 0], [916168, 52780, 427, 0], [289744, -19998, 427, -78], [-462683, -1935, -820, -8]], -127⟩

private def c_5_4_4_5 : Cert :=
  ⟨100000000, [0, 0, 1, 0],
      [[32050517, 17891, 6951, 0], [5107288, 555119, 6951, 0], [-7876583, 59515, -6147, -24], [-4116403, -58477, -5718, -265]], 140⟩

private def c_5_4_4_6 : Cert :=
  ⟨10000000, [0, 0, -1, 0],
      [[-3200620, -631, -356, 11], [-510136, -55245, -979, -79], [788390, -5795, 617, -4], [411615, 5815, 523, 11]], -138⟩

private def c_5_4_4_7 : Cert :=
  ⟨10000000, [0, 0, 0, 1],
      [[2255932, 6870, -50, -8], [1442603, -18796, 413, -3], [601316, -12243, 413, -19], [145553, -3432, 84, 0]], 93⟩

private def c_5_4_4_8 : Cert :=
  ⟨10000000, [0, 0, 0, -1],
      [[-2252557, -6619, 28, -52], [-1441662, 19178, -646, -10], [-600530, 12270, -410, 1], [-145500, 3485, -118, 1]], -91⟩

private def c_5_4_4_9 : Cert :=
  ⟨10000000, [-14, 20, -20, 17],
      [[15944056, -1023263, 31820, -3800], [10520363, -2689474, -22873, -2925], [13563058, 271708, 5086, 312], [22712474, -2564, 31820, 312]], 475⟩

theorem no_defE_5_4_4 : ¬ DefE G 5 4 4 := by
  intro h
  have hm : moore 5 4 = 426 := by decide +kernel
  have n : Fintype.card V = 422 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 10000000)
    (win := [(-34967997, -33390660), (-18086030, -14376297), (7494819, 10793461), (30683229, 31849474)]) (by decide +kernel)
  rw [n] at total H
  have Hc : ∀ c ∈ [c_5_4_4_1, c_5_4_4_2, c_5_4_4_3, c_5_4_4_4, c_5_4_4_5, c_5_4_4_6, c_5_4_4_7, c_5_4_4_8, c_5_4_4_9],
      ∑ s ∈ Finset.range 4, c.wt s * (N s : ℤ) < c.limit := by
    simp only [List.forall_mem_cons]
    exact ⟨H c_5_4_4_1 (by decide +kernel),
      H c_5_4_4_2 (by decide +kernel),
      H c_5_4_4_3 (by decide +kernel),
      H c_5_4_4_4 (by decide +kernel),
      H c_5_4_4_5 (by decide +kernel),
      H c_5_4_4_6 (by decide +kernel),
      H c_5_4_4_7 (by decide +kernel),
      H c_5_4_4_8 (by decide +kernel),
      H c_5_4_4_9 (by decide +kernel),
      fun _ h => nomatch h⟩
  exact cuts_exclude _ N total Hc (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(5, 4) ≤ M(5, 4) - 6 = 420`. -/
theorem upper_5_4 : DegreeDiameter.UpperBound 5 4 420 := by
  have ht : 6 ≤ ∑ j ∈ Finset.range 4, (5 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 5 4 6 420 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_5_4_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_5_4_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_5_4_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
