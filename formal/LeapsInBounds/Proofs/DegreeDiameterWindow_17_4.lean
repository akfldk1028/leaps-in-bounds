module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowCuts
import Mathlib.Tactic

/-!
# `N(17, 4) ≤ M(17, 4) - 8 = 74266`

Every order from `M(17, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_17_4_0 : ¬ DefE G 17 4 0 :=
  no_defE_of_cert 1000000000
    [(-6632318047, -6632318042), (-2850841410, -2850841405), (2131714388, 2131714393), (6351445059, 6351445064)]
    ⟨100000000, [0, 0, 0, 1],
      [[16793741, 12255, 0], [6285976, -5149, 0], [1458115, -2051, 0], [198344, -333, 0]], 12460⟩
    ⟨100000000, [0, 0, 0, -1],
      [[-16793405, -12255, 0], [-6285976, 5149, 0], [-1458115, 2051, 0], [-198344, 333, 0]], -12459⟩
    (by decide +kernel)

theorem no_defE_17_4_2 : ¬ DefE G 17 4 2 :=
  no_defE_of_cert 1000000000
    [(-6636956216, -6627660189), (-2862370610, -2839300251), (2120851158, 2142559287), (6347471512, 6355405309)]
    ⟨1000000000, [1, 0, 1, 0],
      [[495622257, 112931, -127], [-6778438, 236952, 189], [-3906343, -7219, 0], [-7751068, 337, -44]], 36846⟩
    ⟨1000000000, [-1, 0, -1, 0],
      [[-495621805, -112929, 43], [6778414, -236954, -178], [3906339, 7220, 2], [7751070, -337, 43]], -36845⟩
    (by decide +kernel)

theorem no_defE_17_4_4 : ¬ DefE G 17 4 4 :=
  no_defE_of_cert 100000000
    [(-664157494, -662298241), (-287388847, -282774652), (210996907, 215338636), (634348452, 635935239)]
    ⟨100000000, [1, 0, 1, 0],
      [[49562683, 11300, 10], [-677840, 23694, 10], [-390626, -722, 2], [-775117, 34, -5]], 36845⟩
    ⟨1000000000, [-1, 0, -1, 0],
      [[-495619837, -112944, 43], [6777911, -236975, -177], [3906323, 7221, 2], [7751169, -337, 43]], -36844⟩
    (by decide +kernel)

private def c_17_4_6_1 : Cert :=
  ⟨100000000000, [1, 0, 0, 0],
      [[13281439450, 19242280, -50578], [-5195414692, 4377391, -11813], [1308979557, -2231691, 4425], [-232406886, 492135, -1240], [0, 0, 0], [0, 0, 0], [0, 0, -6], [0, 0, 0], [0, 0, 0]], 9874⟩

private def c_17_4_6_2 : Cert :=
  ⟨100000000000, [-1, 0, 0, 0],
      [[-13281337022, -19248512, 46118], [5195410465, -4374742, 8470], [-1308979637, 2232175, -7612], [232407984, -492241, -485], [0, 0, -50], [0, 0, -109], [0, 0, 0], [0, 0, 0], [0, 0, 0]], -9869⟩

private def c_17_4_6_3 : Cert :=
  ⟨1000000000000, [0, 1, 0, 0],
      [[336444133684, -238058056, 145566], [-56081503713, -188098147, -182760], [-10675019041, 25080172, -99044], [5767767025, 328327, -12202], [0, 0, -7817], [0, -166349, -2593], [0, 0, -25], [0, 0, 0], [0, 0, 0]], 24967⟩

private def c_17_4_6_4 : Cert :=
  ⟨1000000000000, [0, -1, 0, 0],
      [[-336441434413, 235485396, 2733], [56081565871, 185485381, 2733], [10675339230, -27734366, 2733], [-5767809362, -2988344, -39178], [0, 0, 0], [0, 0, 0], [0, 0, -361], [0, 0, -3], [0, 0, 0]], -24964⟩

private def c_17_4_6_5 : Cert :=
  ⟨10000000000000, [0, 0, 1, 0],
      [[3628077075683, -794680292, 783206], [451765078652, 1931951940, -14446], [-169961249791, 150989218, -656455], [-54271730188, -45840514, -305547], [0, 0, -14182], [0, 0, 0], [0, 0, -960], [0, 0, -694], [0, 0, 0]], 26974⟩

private def c_17_4_6_6 : Cert :=
  ⟨100000000000, [0, 0, -1, 0],
      [[-36280716811, 7949229, -37499], [-4517646457, -19318691, -30986], [1699613384, -1509667, 4113], [542717593, 458446, 1396], [0, 0, -253], [0, 0, -89], [0, 0, 0], [0, 0, 0], [0, 0, 0]], -26970⟩

private def c_17_4_6_7 : Cert :=
  ⟨1000000000000, [0, 0, 0, 1],
      [[167934675521, 122545854, -190684], [62860078334, -51485297, 4625], [14581468737, -20515568, 4625], [1983470252, -3325494, 3825], [0, 0, -2853], [0, 0, -91], [0, 0, -187], [0, 0, 0], [0, 0, 0]], 12459⟩

private def c_17_4_6_8 : Cert :=
  ⟨100000000000, [0, 0, 0, -1],
      [[-16793466648, -12534475, 7015], [-6285924858, 4868070, 7015], [-1458139149, 1769571, -4942], [-198348101, 50463, -1380], [0, 0, -202], [0, -17634, -29], [0, 0, 0], [0, 0, 0], [0, 0, 0]], -12456⟩

private def c_17_4_6_9 : Cert :=
  ⟨1000000000000, [-1, 0, 1, 1],
      [[397927226815, -149361347, 161763], [159990930484, 97925057, 32777], [-15504529628, 16898978, -57488], [-1119623542, -12831258, -23017], [0, 0, -131], [0, 0, -801], [0, 0, 0], [0, 0, -116], [0, 0, 0]], 29561⟩

private def c_17_4_6_10 : Cert :=
  ⟨10000000000000, [1, -1, 1, -1],
      [[-87537129103, 2260137799, 0], [-135563520969, 4739029201, 0], [-78124167393, -144239601, -697498], [-155025301453, 6723790, -875840], [0, 0, 0], [0, 0, 0], [0, 0, -4910], [0, 0, -223], [0, 0, 0]], -579⟩

private def c_17_4_6_11 : Cert :=
  ⟨100000000000, [-2, 3, -3, 3],
      [[15908473733, -48603776, 9034], [-1128769369, -137881774, -134076], [3652784989, 2016284, -10146], [4418339148, 205755, 9034], [0, 0, -800], [0, -5271, -949], [0, 0, 0], [0, 0, 0], [0, 0, 0]], 11614⟩

theorem no_defE_17_4_6 : ¬ DefE G 17 4 6 := by
  intro h
  have hm : moore 17 4 = 74274 := by decide +kernel
  have n : Fintype.card V = 74268 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 100000000)
    (win := [(-664617436, -661828455), (-288539550, -281617970), (209906770, 216419602), (633948404, 636328635)]) (by decide +kernel)
  rw [n] at total H
  have Hc : ∀ c ∈ [c_17_4_6_1, c_17_4_6_2, c_17_4_6_3, c_17_4_6_4, c_17_4_6_5, c_17_4_6_6, c_17_4_6_7, c_17_4_6_8, c_17_4_6_9, c_17_4_6_10, c_17_4_6_11],
      ∑ s ∈ Finset.range 4, c.wt s * (N s : ℤ) < c.limit := by
    simp only [List.forall_mem_cons]
    exact ⟨H c_17_4_6_1 (by decide +kernel),
      H c_17_4_6_2 (by decide +kernel),
      H c_17_4_6_3 (by decide +kernel),
      H c_17_4_6_4 (by decide +kernel),
      H c_17_4_6_5 (by decide +kernel),
      H c_17_4_6_6 (by decide +kernel),
      H c_17_4_6_7 (by decide +kernel),
      H c_17_4_6_8 (by decide +kernel),
      H c_17_4_6_9 (by decide +kernel),
      H c_17_4_6_10 (by decide +kernel),
      H c_17_4_6_11 (by decide +kernel),
      fun _ h => nomatch h⟩
  exact cuts_exclude _ N total Hc (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(17, 4) ≤ M(17, 4) - 8 = 74266`. -/
theorem upper_17_4 : DegreeDiameter.UpperBound 17 4 74266 := by
  have ht : 8 ≤ ∑ j ∈ Finset.range 4, (17 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 17 4 8 74266 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_17_4_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_4_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_4_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_17_4_6 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
