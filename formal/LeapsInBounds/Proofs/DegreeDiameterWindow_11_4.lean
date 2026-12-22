module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowCuts
import Mathlib.Tactic

/-!
# `N(11, 4) ≤ M(11, 4) - 8 = 12214`

Every order from `M(11, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_11_4_0 : ¬ DefE G 11 4 0 :=
  no_defE_of_cert 1000000000
    [(-5283567057, -5283567052), (-2336508806, -2336508801), (1620075856, 1620075861), (4999999997, 5000000002)]
    ⟨10000000, [1, 0, 0, 0],
      [[1347593, 4888, 0], [-651576, 1436, 0], [204736, -909, 0], [-47796, 266, 0]], 1651⟩
    ⟨10000000, [-1, 0, 0, 0],
      [[-1347388, -4888, 0], [651576, -1436, 0], [-204736, 909, 0], [47796, -266, 0]], -1650⟩
    (by decide +kernel)

theorem no_defE_11_4_2 : ¬ DefE G 11 4 2 :=
  no_defE_of_cert 100000000
    [(-529307358, -527395426), (-235986223, -231310101), (159836379, 164169243), (499212406, 500781080)]
    ⟨100000000, [1, 0, 0, 0],
      [[13474249, 48889, -334], [-6515938, 14360, -88], [2047487, -9096, 62], [-477995, 2657, -19]], 1651⟩
    ⟨1000000000, [-1, 0, 0, 0],
      [[-134741525, -488922, 3216], [65159311, -143606, 901], [-20474867, 90964, -626], [4779954, -26570, 190]], -1650⟩
    (by decide +kernel)

theorem no_defE_11_4_4 : ¬ DefE G 11 4 4 :=
  no_defE_of_cert 100000000
    [(-530247682, -526423207), (-238316912, -228963092), (157654990, 166321963), (498418156, 501555785)]
    ⟨100000000, [1, 0, 1, 0],
      [[49116724, 35019, 54], [-1364754, 75470, 54], [-790512, -3612, 23], [-1561376, 267, -64]], 6019⟩
    ⟨10000000, [-1, 0, -1, 0],
      [[-4911271, -3495, 6], [136453, -7551, -14], [79064, 362, 0], [156135, -27, 6]], -6018⟩
    (by decide +kernel)

private def c_11_4_6_1 : Cert :=
  ⟨100000000000, [1, 0, 0, 0],
      [[13473086381, 48889889, -330085], [-6516320329, 14368965, -107716], [2047742352, -9097946, 48101], [-478070334, 2657616, -17160], [0, 0, 0], [0, 0, 0], [0, 0, -164], [0, 0, 0], [0, 0, 0]], 1652⟩

private def c_11_4_6_2 : Cert :=
  ⟨100000000000, [-1, 0, 0, 0],
      [[-13472256315, -48826501, 249413], [6516065847, -14400223, 27243], [-2047669338, 9109537, -61926], [478053223, -2659615, 15364], [0, 0, -4286], [0, 0, 0], [0, 0, 0], [0, 0, -71], [0, 0, 0]], -1648⟩

private def c_11_4_6_3 : Cert :=
  ⟨100000000000, [0, 1, 0, 0],
      [[32846486520, -62520224, 35017], [-6870526313, -59272353, -184070], [-1562479607, 10728015, -112012], [1169276208, 219087, -18201], [0, 0, -13457], [0, -114353, -5345], [0, 0, 0], [0, 0, -2], [0, 0, 0]], 4003⟩

private def c_11_4_6_4 : Cert :=
  ⟨100000000000, [0, -1, 0, 0],
      [[-32844330092, 61566079, -35900], [6870799914, 58209741, 0], [1562832190, -11851062, 0], [-1169311747, -1358203, -48923], [0, 0, 0], [0, 0, 0], [0, 0, -914], [0, 0, 0], [0, 0, 0]], -4001⟩

private def c_11_4_6_5 : Cert :=
  ⟨100000000000, [0, 0, 1, 0],
      [[35642786855, -13931096, 0], [5152151072, 61134707, 0], [-2838330512, 5482791, -70213], [-1083393791, -2387755, -38328], [0, 0, -2224], [0, 0, 0], [0, 0, -287], [0, 0, -213], [0, 0, 0]], 4370⟩

private def c_11_4_6_6 : Cert :=
  ⟨10000000000, [0, 0, -1, 0],
      [[-3564224737, 1396929, -21907], [-515209983, -6111535, -24775], [283833925, -547811, 3898], [108340040, 238819, 1708], [0, 0, -424], [0, 0, -181], [0, 0, 0], [0, 0, 0], [0, 0, 0]], -4366⟩

private def c_11_4_6_7 : Cert :=
  ⟨100000000000, [0, 0, 0, 1],
      [[18038805058, 26592598, -122248], [8235605907, -17276107, 4373], [2353252829, -8235291, 4373], [392195388, -1628217, 3274], [0, 0, -4362], [0, 0, -323], [0, 0, -444], [0, 0, 0], [0, 0, 0]], 2196⟩

private def c_11_4_6_8 : Cert :=
  ⟨10000000000, [0, 0, 0, -1],
      [[-1803876095, -2763794, 1540], [-823504827, 1621625, 1540], [-235316955, 715001, -5157], [-39220482, 53942, -1737], [0, 0, -320], [0, -10905, -54], [0, 0, 0], [0, 0, 0], [0, 0, 0]], -2194⟩

private def c_11_4_6_9 : Cert :=
  ⟨100000000000, [0, 0, 1, -1],
      [[17604759902, -40555294, 133621], [-3083634054, 78433246, -74169], [-5191479627, 13716348, -89392], [-1475603937, -757136, -47063], [0, 0, 0], [0, 0, 0], [0, 0, -54], [0, 0, -230], [0, 0, 0]], 2174⟩

private def c_11_4_6_10 : Cert :=
  ⟨100000000000, [5, -3, 12, -12],
      [[180081776728, -57907807, 0], [-48970289498, 1187843071, 0], [-47371596323, 83487167, -1078839], [-23605309820, 0, -771251], [0, 0, 0], [0, -10029, 0], [0, 0, -4481], [0, 0, -1601], [0, 0, 0]], 22320⟩

private def c_11_4_6_11 : Cert :=
  ⟨100000000000, [3, -3, -1, 3],
      [[-39647111254, 425019008, -2659378], [20621082799, 104735858, 92547], [20728925086, -93032017, 199328], [-2681975501, 1396936, -110692], [0, 0, -3862], [0, 0, 0], [0, 0, -3372], [0, 0, 0], [0, 0, 0]], -4835⟩

theorem no_defE_11_4_6 : ¬ DefE G 11 4 6 := by
  intro h
  have hm : moore 11 4 = 12222 := by decide +kernel
  have n : Fintype.card V = 12216 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 100000000)
    (win := [(-531177956, -525439728), (-240643717, -226609056), (155462774, 168466336), (497617109, 502324239)]) (by decide +kernel)
  rw [n] at total H
  have Hc : ∀ c ∈ [c_11_4_6_1, c_11_4_6_2, c_11_4_6_3, c_11_4_6_4, c_11_4_6_5, c_11_4_6_6, c_11_4_6_7, c_11_4_6_8, c_11_4_6_9, c_11_4_6_10, c_11_4_6_11],
      ∑ s ∈ Finset.range 4, c.wt s * (N s : ℤ) < c.limit := by
    simp only [List.forall_mem_cons]
    exact ⟨H c_11_4_6_1 (by decide +kernel),
      H c_11_4_6_2 (by decide +kernel),
      H c_11_4_6_3 (by decide +kernel),
      H c_11_4_6_4 (by decide +kernel),
      H c_11_4_6_5 (by decide +kernel),
      H c_11_4_6_6 (by decide +kernel),
      H c_11_4_6_7 (by decide +kernel),
      H c_11_4_6_8 (by decide +kernel),
      H c_11_4_6_9 (by decide +kernel),
      H c_11_4_6_10 (by decide +kernel),
      H c_11_4_6_11 (by decide +kernel),
      fun _ h => nomatch h⟩
  exact cuts_exclude _ N total Hc (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(11, 4) ≤ M(11, 4) - 8 = 12214`. -/
theorem upper_11_4 : DegreeDiameter.UpperBound 11 4 12214 := by
  have ht : 8 ≤ ∑ j ∈ Finset.range 4, (11 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 11 4 8 12214 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_11_4_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_4_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_4_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_4_6 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
