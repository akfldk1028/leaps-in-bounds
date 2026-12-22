module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(5, 5) ≤ M(5, 5) - 6 = 1700`

Every order from `M(5, 5)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_5_5_0 : ¬ DefE G 5 5 0 :=
  no_defE_of_cert 1000000000
    [(-3584416359, -3584416354), (-2293053553, -2293053548), (-318867996, -318867991), (1794669039, 1794669044), (3401668857, 3401668862)]
    ⟨1000000, [0, 0, 0, 1, 0],
      [[252321, -555, 0], [87859, 1783, 0], [-26988, 619, 0], [-37421, -103, 0], [-13390, -101, 0]], 438⟩
    ⟨1000000, [0, 0, 0, -1, 0],
      [[-252174, 555, 0], [-87859, -1783, 0], [26988, -619, 0], [37421, 103, 0], [13390, 101, 0]], -437⟩
    (by decide +kernel)

theorem no_defE_5_5_2 : ¬ DefE G 5 5 2 :=
  no_defE_of_cert 100000000
    [(-359681903, -357156412), (-232660047, -225915996), (-35845099, -27950604), (176767770, 182125632), (339317366, 340999294)]
    ⟨10000000, [1, 0, 0, 0, 0],
      [[995489, -11686, -248], [-701422, -2776, -45], [395451, 4583, 94], [-163196, -2508, -54], [63154, 1125, 25]], 169⟩
    ⟨10000000, [-1, 0, 0, 0, 0],
      [[-995281, 11697, 217], [701390, 2775, 57], [-395442, -4585, -98], [163195, 2509, 55], [-63154, -1125, -25]], -168⟩
    (by decide +kernel)

theorem no_defE_5_5_4 : ¬ DefE G 5 5 4 :=
  no_defE_of_cert 100000000
    [(-360880992, -355821857), (-235991539, -222479898), (-39838086, -24024541), (174022507, 184749155), (338449821, 341815430)]
    ⟨100000000, [1, 0, 0, 1, 0],
      [[35180078, -172029, -1174], [1777537, 151060, 1048], [1258107, 107807, 1048], [-5378223, -35321, -1322], [-708271, 1078, -75]], 605⟩
    ⟨100000000, [-1, 0, 0, -1, 0],
      [[-35163175, 173406, 1294], [-1780326, -151344, -1386], [-1257742, -108312, -963], [5378285, 35649, 1294], [708356, -1149, 84]], -604⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(5, 5) ≤ M(5, 5) - 6 = 1700`. -/
theorem upper_5_5 : DegreeDiameter.UpperBound 5 5 1700 := by
  have ht : 6 ≤ ∑ j ∈ Finset.range 5, (5 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 5 5 6 1700 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_5_5_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_5_5_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_5_5_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
