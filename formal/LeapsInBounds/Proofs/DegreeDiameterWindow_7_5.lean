module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(7, 5) ≤ M(7, 5) - 8 = 10878`

Every order from `M(7, 5)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_7_5_0 : ¬ DefE G 7 5 0 :=
  no_defE_of_cert 1000000000
    [(-4354381921, -4354381916), (-2735759082, -2735759077), (-323483834, -323483829), (2236491112, 2236491117), (4177133712, 4177133717)]
    ⟨1000000, [0, 1, 0, 0, 0],
      [[228019, 769, 0], [-90174, 524, 0], [1873, -252, 0], [12933, 28, 0], [-7451, 16, 0]], 2491⟩
    ⟨1000000, [0, -1, 0, 0, 0],
      [[-227996, -769, 0], [90174, -524, 0], [-1873, 252, 0], [-12933, -28, 0], [7451, -16, 0]], -2490⟩
    (by decide +kernel)

theorem no_defE_7_5_2 : ¬ DefE G 7 5 2 :=
  no_defE_of_cert 1000000000
    [(-4359800008, -4348896369), (-2750630548, -2720824302), (-341353244, -305646179), (2224171717, 2248741636), (4173235918, 4181001380)]
    ⟨100000000, [1, 0, 0, 0, 0],
      [[9133750, -44776, -329], [-5643181, -7294, -41], [2618562, 10473, 75], [-914390, -4914, -37], [272600, 1687, 13]], 992⟩
    ⟨100000000, [-1, 0, 0, 0, 0],
      [[-9133529, 44780, 316], [5643170, 7294, 45], [-2618560, -10474, -76], [914390, 4915, 37], [-272600, -1687, -13]], -991⟩
    (by decide +kernel)

theorem no_defE_7_5_4 : ¬ DefE G 7 5 4 :=
  no_defE_of_cert 100000000
    [(-436515270, -434334119), (-276544535, -270581942), (-35926204, -28783278), (221177983, 226092677), (416930739, 418483950)]
    ⟨1000000000, [0, 0, 0, 0, 1],
      [[127659544, 223959, -982], [76459510, -109392, 423], [32277235, -90005, 423], [10051113, -35240, 163], [1941469, -7535, 38]], 1382⟩
    ⟨1000000000, [0, 0, 0, 0, -1],
      [[-127656452, -224039, 971], [-76459306, 109398, -474], [-32277121, 90014, -416], [-10051125, 35242, -168], [-1941464, 7536, -37]], -1381⟩
    (by decide +kernel)

theorem no_defE_7_5_6 : ¬ DefE G 7 5 6 :=
  no_defE_of_cert 100000000
    [(-437044195, -433771411), (-278020999, -269073746), (-37721800, -27003621), (219931170, 227304988), (416534752, 418864861)]
    ⟨10000000000, [0, 1, 0, 1, 0],
      [[4886336060, 4709961, 5914], [-77944116, 10765204, -6023], [-118707691, -846724, 5914], [-69463445, 100310, 25], [-135970487, -13828, -6426]], 5339⟩
    ⟨1000000000, [0, -1, 0, -1, 0],
      [[-488606625, -470168, -508], [7793663, -1075012, 609], [11871961, 84421, -598], [6945942, -10066, -5], [13597034, 1385, 640]], -5338⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(7, 5) ≤ M(7, 5) - 8 = 10878`. -/
theorem upper_7_5 : DegreeDiameter.UpperBound 7 5 10878 := by
  have ht : 8 ≤ ∑ j ∈ Finset.range 5, (7 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 7 5 8 10878 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_7_5_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_5_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_5_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_5_6 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
