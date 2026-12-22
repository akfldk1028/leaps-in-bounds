module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(15, 4) ≤ M(15, 4) - 8 = 44318`

Every order from `M(15, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_15_4_0 : ¬ DefE G 15 4 0 :=
  no_defE_of_cert 1000000000
    [(-6216021962, -6216021957), (-2692114163, -2692114158), (1973628220, 1973628225), (5934507895, 5934507900)]
    ⟨100000000, [0, 0, 0, 1],
      [[17099314, 15394, 0], [6781025, -7256, 0], [1670275, -3046, 0], [240864, -523, 0]], 7568⟩
    ⟨100000000, [0, 0, 0, -1],
      [[-17098750, -15394, 0], [-6781025, 7256, 0], [-1670275, 3046, 0], [-240864, 523, 0]], -7567⟩
    (by decide +kernel)

theorem no_defE_15_4_2 : ¬ DefE G 15 4 2 :=
  no_defE_of_cert 1000000000
    [(-6221709700, -6210302457), (-2706205931, -2678003908), (1960398845, 1986828274), (5929680114, 5939314763)]
    ⟨1000000000, [0, 1, 0, 0],
      [[334356516, -309898, 619], [-59539110, -256962, -513], [-11930249, 41893, -81], [7050556, 4621, 77]], 14803⟩
    ⟨1000000000, [0, -1, 0, 0],
      [[-334355971, 309901, -649], [59539110, 256957, 512], [11930250, -41892, 82], [-7050557, -4620, -77]], -14802⟩
    (by decide +kernel)

theorem no_defE_15_4_4 : ¬ DefE G 15 4 4 :=
  no_defE_of_cert 100000000
    [(-622736615, -620455071), (-272028047, -266387391), (194713910, 200000003), (592483115, 594410096)]
    ⟨100000000, [1, 0, 1, 0],
      [[49465877, 15611, 17], [-827146, 32949, 17], [-477249, -1142, 4], [-945944, 61, -10]], 21953⟩
    ⟨100000000, [-1, 0, -1, 0],
      [[-49464725, -15599, 9], [827127, -32958, -37], [477278, 1143, -1], [945942, -61, 9]], -21952⟩
    (by decide +kernel)

theorem no_defE_15_4_6 : ¬ DefE G 15 4 6 :=
  no_defE_of_cert 100000000
    [(-623299168, -619876631), (-273433893, -264972300), (193384803, 201314439), (591996085, 594886666)]
    ⟨10000000000, [1, 0, 1, 0],
      [[4946561669, 1562514, 1702], [-82710351, 3295352, 1702], [-47724018, -114167, 420], [-94596455, 6055, -999]], 21952⟩
    ⟨10000000000, [-1, 0, -1, 0],
      [[-4946499766, -1560436, 1388], [82701828, -3296566, -3344], [47727182, 114405, -12], [94595777, -6075, 921]], -21951⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(15, 4) ≤ M(15, 4) - 8 = 44318`. -/
theorem upper_15_4 : DegreeDiameter.UpperBound 15 4 44318 := by
  have ht : 8 ≤ ∑ j ∈ Finset.range 4, (15 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 15 4 8 44318 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_15_4_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_4_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_4_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_4_6 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
