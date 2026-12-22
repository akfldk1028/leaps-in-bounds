module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(7, 6) ≤ M(7, 6) - 8 = 65310`

Every order from `M(7, 6)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_7_6_0 : ¬ DefE G 7 6 0 :=
  no_defE_of_cert 1000000000
    [(-4488488213, -4488488208), (-3266132481, -3266132476), (-1372281326, -1372281321), (843563766, 843563771), (2911056917, 2911056922), (4372281321, 4372281326)]
    ⟨100000000, [0, 1, 0, 0, 0, 0],
      [[17001129, -30191, 0], [-7900649, -12292, 0], [1504400, 8830, 0], [534975, -2159, 0], [-504822, -57, 0], [222768, 244, 0]], 11091⟩
    ⟨100000000, [0, -1, 0, 0, 0, 0],
      [[-17000746, 30191, 0], [7900649, 12292, 0], [-1504400, -8830, 0], [-534975, 2159, 0], [504822, 57, 0], [-222768, -244, 0]], -11090⟩
    (by decide +kernel)

theorem no_defE_7_6_2 : ¬ DefE G 7 6 2 :=
  no_defE_of_cert 1000000000
    [(-4489986553, -4486982764), (-3270583008, -3261672180), (-1378496565, -1366065316), (837914240, 849205960), (2907671772, 2914434525), (4371282322, 4373277567)]
    ⟨1000000000, [1, 0, 0, 0, 0, 0],
      [[62296910, 149978, -411], [-40053266, 4682, 1], [19455138, -23190, 60], [-8003629, 14429, -40], [2619678, -5631, 16], [-750951, 1776, -5]], 4074⟩
    ⟨1000000000, [-1, 0, 0, 0, 0, 0],
      [[-62296588, -149980, 406], [40053261, -4682, 1], [-19455137, 23190, -61], [8003629, -14429, 41], [-2619678, 5631, -16], [750951, -1776, 5]], -4073⟩
    (by decide +kernel)

theorem no_defE_7_6_4 : ¬ DefE G 7 6 4 :=
  no_defE_of_cert 1000000000
    [(-4491477876, -4485470130), (-3275024093, -3257201783), (-1384711525, -1359848060), (832257020, 854841162), (2904278951, 2917804718), (4370280544, 4374271070)]
    ⟨10000000000, [0, 0, 1, 0, 0, 0],
      [[2362180071, 1894164, 3388], [-467525434, 3020503, -1845], [-291952337, -764020, -1831], [139515984, -177117, 1077], [11570058, 95890, 104], [-31078893, 1913, -305]], 15453⟩
    ⟨10000000000, [0, 0, -1, 0, 0, 0],
      [[-2362170640, -1894104, -3581], [467525052, -3020187, 1828], [291952381, 763906, 1828], [-139516074, 177097, -1074], [-11570071, -95875, -104], [31078936, -1914, 304]], -15452⟩
    (by decide +kernel)

theorem no_defE_7_6_6 : ¬ DefE G 7 6 6 :=
  no_defE_of_cert 1000000000
    [(-4492962260, -4483950221), (-3279456055, -3252720955), (-1390926686, -1353629073), (826591752, 860469724), (2900878323, 2921167628), (4369275969, 4375261854)]
    ⟨100000000000, [0, 0, 0, 0, 0, 1],
      [[8529985078, 7887008, -12499], [5335103543, -1601707, 2127], [2474411637, -2049628, 3213], [922265121, -1032436, 1699], [267977939, -345561, 584], [49881648, -68955, 118]], 5559⟩
    ⟨10000000000, [0, 0, 0, 0, 0, -1],
      [[-852994223, -788784, 1235], [-533509966, 160166, -219], [-247441070, 204973, -324], [-92226498, 103249, -171], [-26797793, 34558, -59], [-4988165, 6896, -12]], -5558⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(7, 6) ≤ M(7, 6) - 8 = 65310`. -/
theorem upper_7_6 : DegreeDiameter.UpperBound 7 6 65310 := by
  have ht : 8 ≤ ∑ j ∈ Finset.range 6, (7 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 7 6 8 65310 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_7_6_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_6_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_6_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_6_6 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
