module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
import Mathlib.Tactic

/-!
# `N(5, 8) ≤ M(5, 8) - 10 = 109216`

Every order from `M(5, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_5_8_0 : ¬ DefE G 5 8 0 :=
  no_defE_of_cert 1000000000
    [(-3800704369, -3800704364), (-3192777165, -3192777160), (-2197662061, -2197662056), (-913328577, -913328572), (502727459, 502727464), (1866038073, 1866038078), (2995544410, 2995544415), (3740162210, 3740162215)]
    ⟨100000000, [0, 0, 0, 0, 0, 0, 0, 1],
      [[5277990, 3800, 0], [3951093, -63, 0], [2378792, -861, 0], [1240324, -701, 0], [568886, -396, 0], [225681, -177, 0], [72630, -61, 0], [15322, -13, 0]], 5752⟩
    ⟨100000000, [0, 0, 0, 0, 0, 0, 0, -1],
      [[-5277761, -3800, 0], [-3951093, 63, 0], [-2378792, 861, 0], [-1240324, 701, 0], [-568886, 396, 0], [-225681, 177, 0], [-72630, 61, 0], [-15322, 13, 0]], -5751⟩
    (by decide +kernel)

theorem no_defE_5_8_2 : ¬ DefE G 5 8 2 :=
  no_defE_of_cert 10000000000
    [(-38012720118, -38001345842), (-31945835710, -31909670079), (-22005458748, -21947761237), (-9166338298, -9100239081), (4997370721, 5057154225), (18638962982, 18681771529), (29944261874, 29966608884), (37398554997, 37404683903)]
    ⟨10000000000, [1, 0, 0, 0, 0, 0, 0, 0],
      [[377325161, 859589, -1816], [-287390485, -105081, 281], [178029589, -93284, 171], [-98022695, 103586, -217], [47920502, -66800, 147], [-21738120, 35504, -80], [7964014, -14154, 33], [-2843577, 5343, -12]], 4125⟩
    ⟨10000000000, [-1, 0, 0, 0, 0, 0, 0, 0],
      [[-377319992, -859596, 166], [287389865, 105083, 18], [-178030254, 93285, 166], [98023001, -103588, 63], [-47920396, 66801, -199], [21738026, -35505, 127], [-7964012, 14155, -34], [2843607, -5343, -3]], -4124⟩
    (by decide +kernel)

theorem no_defE_5_8_4 : ¬ DefE G 5 8 4 :=
  no_defE_of_cert 1000000000
    [(-3801837540, -3799562644), (-3196386323, -3189153017), (-2203427740, -2191887903), (-919939854, -906719650), (496744123, 508701083), (1861751758, 1870313594), (2993306194, 2997775633), (3739548250, 3740774037)]
    ⟨10000000000, [1, 0, 0, 0, 0, 0, 0, 0],
      [[377321932, 859597, -1718], [-287390195, -105079, 211], [178030093, -93283, 211], [-98023214, 103585, -239], [47920836, -66800, 157], [-21738299, 35504, -85], [7964086, -14154, 34], [-2843604, 5343, -13]], 4125⟩
    ⟨100000000000, [-1, 0, 0, 0, 0, 0, 0, 0],
      [[-3773192681, -8596487, 17912], [2873897280, 1050923, -2721], [-1780298552, 932898, -1744], [980231047, -1035942, 2185], [-479207890, 668057, -1471], [217382796, -355075, 804], [-79640794, 141557, -326], [28436021, -53431, 124]], -4124⟩
    (by decide +kernel)

theorem no_reg_5_8_6 : ¬ Reg G 5 8 6 := by
  intro h
  have hm : moore 5 8 = 109226 := by decide +kernel
  have n : Fintype.card V = 109220 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 1000000000)
    (win := [(-3802400970, -3798988528), (-3198185506, -3187335099), (-2206307819, -2188997230), (-923246828, -903415623), (493748485, 511684571), (1859604394, 1872447459), (2992184414, 2998888665), (3739240462, 3741079153)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000000, [0, 0, 0, 0, 0, 1, -1, 0],
      [[4126908922, 16664348, 1384], [-1270977525, -19375352, 1384], [-3710431629, -11738864, -5210], [-2072368965, -1887044, -7942], [13012471, 943857, -2247], [752380292, 557684, 919], [529957884, 64647, 1384], [162891703, -23755, 472]], 4440⟩
    (by decide +kernel)
  have b2 := H ⟨100000000000, [0, 0, 0, 0, 0, -1, 1, 0],
      [[-4126627164, -16664685, -1653], [1271113147, 19374243, -11140], [3710541697, 11737993, 4795], [2072407986, 1887029, 4795], [-12985971, -943696, 2269], [-752373773, -557617, -1544], [-529954513, -64659, -1356], [-162891442, 23746, -538]], -4439⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

theorem no_reg_5_8_8 : ¬ Reg G 5 8 8 := by
  intro h
  have hm : moore 5 8 = 109226 := by decide +kernel
  have n : Fintype.card V = 109218 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 1000000000)
    (win := [(-3802962322, -3798412212), (-3199981208, -3185513162), (-2209186279, -2186103934), (-926554932, -900111646), (490750027, 514666015), (1857454139, 1874578810), (2991060830, 3000000001), (3738932132, 3741383741)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨10000000000, [0, 1, 0, 1, 0, 1, 0, 1],
      [[5023413870, -1780959, 209], [30801535, -4396440, -216], [22914770, 502657, 194], [31531859, -90203, -149], [21908357, 18263, 127], [32990347, -3928, -64], [19542177, 830, 4], [37801972, -191, 209]], 54772⟩
    (by decide +kernel)
  have b2 := H ⟨100000000000, [0, -1, 0, -1, 0, -1, 0, -1],
      [[-50233936331, 17806882, 772], [-308029792, 43958940, 579], [-229130042, -5024074, -996], [-315325393, 901986, 772], [-219081399, -182291, -1020], [-329903637, 39202, 526], [-195421588, -8334, 5], [-378019813, 1915, -2103]], -54771⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(5, 8) ≤ M(5, 8) - 10 = 109216`. -/
theorem upper_5_8 : DegreeDiameter.UpperBound 5 8 109216 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 8, (5 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 5 8 10 109216 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_5_8_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_5_8_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_5_8_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_5_8_6 h
  · exact absurd even (by decide)
  · exact no_reg_5_8_8 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
